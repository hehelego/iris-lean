/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.BI.Lib.MonoList
public import Iris.Examples.FirstOrderProcesses

/-!
# Trace-aware partial safety

A caller owns the current trace and supplies it to the step rule of the precondition.
Each labeled edge extends that trace and checks the monitor on the new history.
An unlabeled tick only guards the continuation. A return checks the value
postcondition at the current history, leaving trace ownership with the caller.
-/

@[expose] public section

namespace Iris.Examples.FirstOrderProcesses

open Iris BI OFE COFE

section GhostState

variable {GF : BundledGFunctors} {Label : Type} [MonoListG GF Label]
local bi (IProp GF)

/-- Full authority over a newest-first trace. The underlying log is chronological. -/
def TraceOwn (γ : GName) (tr : List Label) : IProp GF :=
  MonoList.auth_own γ (.own 1) tr.reverse

/-- A persistent snapshot of the trace at an earlier point in the run. -/
def TraceSeen (γ : GName) (tr : List Label) : IProp GF :=
  MonoList.lb_own γ tr.reverse

instance (γ : GName) (tr : List Label) : Persistent (TraceSeen (GF := GF) γ tr) := by
  unfold TraceSeen
  infer_instance

theorem trace_alloc :
    ⊢ |==> (∃ γ, TraceOwn (GF := GF) γ ([] : List Label) ∗ TraceSeen γ ([] : List Label)) :=
  MonoList.own_alloc []

theorem trace_seen (γ : GName) (tr : List Label) :
    TraceOwn (GF := GF) γ tr ⊢ TraceSeen γ tr := by
  unfold TraceOwn TraceSeen
  iintro H
  iapply MonoList.lb_own_get $$ H

theorem trace_exclusive (γ : GName) (tr₁ tr₂ : List Label) :
    TraceOwn (GF := GF) γ tr₁ ∗ TraceOwn γ tr₂ ⊢ False := by
  unfold TraceOwn
  iintro ⟨H₁, H₂⟩
  iapply MonoList.auth_own_exclusive $$ H₁ H₂

theorem trace_seen_suffix (γ : GName) (tr old : List Label) :
    TraceOwn (GF := GF) γ tr ∗ TraceSeen γ old ⊢ ⌜∃ newer, tr = newer ++ old⌝ := by
  unfold TraceOwn TraceSeen
  iintro ⟨Hown, Hseen⟩
  ihave %h := MonoList.auth_lb_own_valid γ (.own 1) tr.reverse old.reverse $$ Hown Hseen
  obtain ⟨more, hmore⟩ := h.2
  ipureintro
  exact ⟨more.reverse, by simpa using (congrArg List.reverse hmore).symm⟩

theorem trace_push (γ : GName) (tr : List Label) (a : Label) :
    ⊢ TraceOwn (GF := GF) γ tr ==∗ (TraceOwn γ (a :: tr) ∗ TraceSeen γ (a :: tr)) := by
  simpa only [TraceOwn, TraceSeen, List.reverse_cons] using
    (MonoList.auth_own_update_app (GF := GF) γ (l := tr.reverse) [a])

end GhostState

section WeakestPre

variable {GF : BundledGFunctors} {Value Label : Type}
variable [COFE Value] [COFE Label] [Inhabited Label] [MonoListG GF Label]
local bi (IProp GF)

/-- Which runs must satisfy the partial safety specification. -/
inductive TraceChoice where
  | demonic
  | angelic

variable (γ : GName) (Mon : List Label -n> IProp GF)
variable (VP : List Label -n> (Value → IProp GF))

/-- The state transition and monitor obligation of a single labeled edge. -/
def traceStep (R : List Label → Proc Value Label → IProp GF)
    (tr : List Label) (a : Label) (q : Proc Value Label) : IProp GF :=
  iprop(TraceOwn γ tr -∗ |==> (TraceOwn γ (a :: tr) ∗ Mon (a :: tr) ∗ ▷ R (a :: tr) q))

noncomputable def traceWPPre (choice : TraceChoice)
    (R : List Label → Proc Value Label → IProp GF)
    (tr : List Label) (p : Proc Value Label) : IProp GF :=
  match unfold p with
  | .inl v => VP tr v
  | .inr (.inl q) => iprop(▷ R tr q.car)
  | .inr (.inr s) =>
    match choice with
    | .demonic => iprop(∀ (a : Label) (q : Later (Proc _ _)),
        ⌜(a, q) ∈ s⌝ -∗ traceStep γ Mon R tr a q.car)
    | .angelic => iprop(∃ (a : Label) (q : Later (Proc _ _)),
        ⌜(a, q) ∈ s⌝ ∗ traceStep γ Mon R tr a q.car)

instance : Contractive (traceWPPre γ Mon VP choice) where
  distLater_dist := by
    intro n R R' h tr p
    have hstep (a : Label) (q : Proc Value Label) :
        traceStep γ Mon R tr a q ≡{n}≡ traceStep γ Mon R' tr a q := by
      unfold traceStep
      exact wand_ne.ne .rfl (bupd_ne.ne (sep_ne.ne .rfl (sep_ne.ne .rfl
        (Contractive.distLater_dist (fun m hm => h m hm _ _)))))
    unfold traceWPPre
    split
    · exact .rfl
    · exact Contractive.distLater_dist (fun m hm => h m hm _ _)
    · split
      · exact forall_ne fun a => forall_ne fun q => wand_ne.ne .rfl (hstep a q.car)
      · exact exists_ne fun a => exists_ne fun q => sep_ne.ne .rfl (hstep a q.car)

noncomputable def traceWP (choice : TraceChoice) : List Label → Proc Value Label → IProp GF :=
  fixpoint (traceWPPre γ Mon VP choice)

/-- Every run must pass the monitor after each label and satisfy the postcondition if it returns.
A run that diverges while passing the monitor is safe. -/
noncomputable abbrev wpaTrace := traceWP γ Mon VP .demonic

/-- An angelic run must pass the monitor after each label and satisfy the postcondition if it
returns. Guarded existential choice permits safe divergence. -/
noncomputable abbrev wpeTrace := traceWP γ Mon VP .angelic

theorem traceWP_unfold (choice : TraceChoice) (tr : List Label) (p : Proc Value Label) :
    traceWP γ Mon VP choice tr p = traceWPPre γ Mon VP choice (traceWP γ Mon VP choice) tr p := by
  unfold traceWP
  exact congrArg (fun R => R tr p)
    (fixpoint_unfold (traceWPPre γ Mon VP choice).toContractiveHom)

theorem traceWP_ret (choice : TraceChoice) (tr : List Label) (v : Value) :
    traceWP γ Mon VP choice tr (Proc.Ret (Label := Label) v) = VP tr v := by
  conv => lhs; rw [traceWP_unfold]
  simp [traceWPPre, Proc.Ret, unfold_fold]

theorem traceWP_tick (choice : TraceChoice) (tr : List Label) (q : Proc Value Label) :
    traceWP γ Mon VP choice tr (Proc.Tick q) = iprop(▷ traceWP γ Mon VP choice tr q) := by
  conv => lhs; rw [traceWP_unfold]
  simp [traceWPPre, Proc.Tick, Proc.Tau, unfold_fold]

theorem wpaTrace_branch (tr : List Label) (s : Hyperspace (Label × Later (Proc Value Label))) :
    wpaTrace γ Mon VP tr (Proc.Branch s) =
      iprop(∀ (a : Label) (q : Later (Proc Value Label)),
        ⌜(a, q) ∈ s⌝ -∗ traceStep γ Mon (wpaTrace γ Mon VP) tr a q.car) := by
  conv => lhs; unfold wpaTrace; rw [traceWP_unfold]
  simp [traceWPPre, Proc.Branch, unfold_fold]

theorem wpeTrace_branch (tr : List Label) (s : Hyperspace (Label × Later (Proc Value Label))) :
    wpeTrace γ Mon VP tr (Proc.Branch s) =
      iprop(∃ (a : Label) (q : Later (Proc Value Label)),
        ⌜(a, q) ∈ s⌝ ∗ traceStep γ Mon (wpeTrace γ Mon VP) tr a q.car) := by
  conv => lhs; unfold wpeTrace; rw [traceWP_unfold]
  simp [traceWPPre, Proc.Branch, unfold_fold]

theorem traceStep_intro {R : List Label → Proc Value Label → IProp GF}
    (tr : List Label) (a : Label) (q : Proc Value Label) :
    (TraceSeen γ (a :: tr) -∗ Mon (a :: tr) ∗ ▷ R (a :: tr) q) ⊢ traceStep γ Mon R tr a q := by
  apply wand_intro_left
  apply (sep_mono_left (sep_emp.mpr.trans (wand_elim_swap (trace_push γ tr a)))).trans
  apply bupd_frame_right.trans
  apply bupd_mono
  iintro ⟨⟨Hown, Hseen⟩, H⟩
  ihave ⟨HM, HR⟩ := H $$ Hseen
  iframe

theorem traceStep_elim {R : List Label → Proc Value Label → IProp GF}
    (tr : List Label) (a : Label) (q : Proc Value Label) :
    TraceOwn γ tr ∗ traceStep γ Mon R tr a q ⊢
      |==> (TraceOwn γ (a :: tr) ∗ TraceSeen γ (a :: tr) ∗ Mon (a :: tr) ∗ ▷ R (a :: tr) q) := by
  apply (wand_elim_right (P := TraceOwn γ tr)).trans
  apply bupd_mono
  iintro ⟨Hown, HM, HR⟩
  ihave #Hseen := trace_seen γ (a :: tr) $$ Hown
  iframe Hown Hseen HM HR

/-- A fresh run starts with an empty trace and its initial snapshot. -/
theorem traceWP_start (choice : TraceChoice) (p : Proc Value Label)
    (h : ∀ γ', TraceSeen γ' ([] : List Label) ⊢ traceWP γ' Mon VP choice [] p) :
    ⊢ |==> (∃ γ', TraceOwn γ' ([] : List Label) ∗ TraceSeen γ' ([] : List Label) ∗ traceWP γ' Mon VP choice [] p) := by
  apply (trace_alloc (Label := Label)).trans
  apply bupd_mono
  iintro ⟨%γ', Hown, #Hseen⟩
  iexists γ'
  iframe Hown Hseen
  iapply h γ' $$ Hseen

theorem wpaTrace_branch_intro (tr : List Label)
    (s : Hyperspace (Label × Later (Proc Value Label))) :
    (∀ (a : Label) (q : Later (Proc Value Label)), ⌜(a, q) ∈ s⌝ -∗
      TraceSeen γ (a :: tr) -∗ Mon (a :: tr) ∗ ▷ wpaTrace γ Mon VP (a :: tr) q.car) ⊢
      wpaTrace γ Mon VP tr (Proc.Branch s) := by
  rw [wpaTrace_branch]
  iintro H %a %q %h
  iapply traceStep_intro
  ispecialize H $$ %a %q %h
  iexact H

theorem wpeTrace_branch_intro (tr : List Label) {a : Label} {q : Later (Proc Value Label)}
    {s : Hyperspace (Label × Later (Proc Value Label))} (h : (a, q) ∈ s) :
    (TraceSeen γ (a :: tr) -∗ Mon (a :: tr) ∗ ▷ wpeTrace γ Mon VP (a :: tr) q.car) ⊢
      wpeTrace γ Mon VP tr (Proc.Branch s) := by
  rw [wpeTrace_branch]
  iintro H
  iexists a, q
  iframe %h
  iapply traceStep_intro $$ H

theorem traceWP_act (choice : TraceChoice) (tr : List Label) (a : Label) (q : Proc Value Label) :
    traceWP γ Mon VP choice tr (act a q) =
      traceStep γ Mon (traceWP γ Mon VP choice) tr a q := by
  apply BIBase.BiEntails.to_eq
  cases choice
  · change wpaTrace γ Mon VP tr (Proc.Branch (one_succ a q)) ⊣⊢ _
    rw [wpaTrace_branch]
    constructor
    · iintro H
      ispecialize H $$ %a %(Later.next q) %(Hyperspace.mem_singleton _ _ |>.mpr rfl)
      iexact H
    · iintro H %b %r %hmem
      have h := (Hyperspace.mem_singleton _ _).mp hmem
      cases h
      iexact H
  · change wpeTrace γ Mon VP tr (Proc.Branch (one_succ a q)) ⊣⊢ _
    rw [wpeTrace_branch]
    constructor
    · iintro ⟨%b, %r, %hmem, H⟩
      have h := (Hyperspace.mem_singleton _ _).mp hmem
      cases h
      iexact H
    · iintro H
      iexists a, Later.next q
      iframe H
      ipureintro
      exact (Hyperspace.mem_singleton _ _).mpr rfl

theorem traceWP_act_intro (choice : TraceChoice) (tr : List Label) (a : Label)
    (q : Proc Value Label) :
    (TraceSeen γ (a :: tr) -∗ Mon (a :: tr) ∗ ▷ traceWP γ Mon VP choice (a :: tr) q) ⊢
      traceWP γ Mon VP choice tr (act a q) := by
  rw [traceWP_act]
  exact traceStep_intro γ Mon tr a q

theorem wpaTrace_step_elim {p q : Proc Value Label} {a : Label} (tr : List Label)
    (h : ⊢ trans unfold p a (Later.next q)) :
    TraceOwn γ tr ∗ wpaTrace γ Mon VP tr p ⊢
      |==> (TraceOwn γ (a :: tr) ∗ TraceSeen γ (a :: tr) ∗ Mon (a :: tr) ∗
        ▷ wpaTrace γ Mon VP (a :: tr) q) := by
  obtain ⟨s, hunf, hmem⟩ := (trans_valid_iff unfold p a (Later.next q)).mp h
  have hp : p = Proc.Branch s := by
    apply unfold_inj
    simpa [Proc.Branch, unfold_fold] using hunf
  rw [hp, wpaTrace_branch]
  iintro ⟨Hown, H⟩
  ispecialize H $$ %a %(Later.next q) %hmem
  iapply traceStep_elim $$ [$Hown $H]

theorem wpeTrace_step_intro {p q : Proc Value Label} {a : Label} (tr : List Label)
    (h : ⊢ trans unfold p a (Later.next q)) :
    (TraceSeen γ (a :: tr) -∗ Mon (a :: tr) ∗ ▷ wpeTrace γ Mon VP (a :: tr) q) ⊢
      wpeTrace γ Mon VP tr p := by
  obtain ⟨s, hunf, hmem⟩ := (trans_valid_iff unfold p a (Later.next q)).mp h
  have hp : p = Proc.Branch s := by
    apply unfold_inj
    simpa [Proc.Branch, unfold_fold] using hunf
  rw [hp]
  exact wpeTrace_branch_intro γ Mon VP tr hmem

theorem wpeTrace_branch_elim (tr : List Label)
    (s : Hyperspace (Label × Later (Proc Value Label))) :
    TraceOwn γ tr ∗ wpeTrace γ Mon VP tr (Proc.Branch s) ⊢
      ∃ (a : Label) (q : Later (Proc Value Label)), ⌜(a, q) ∈ s⌝ ∗
        |==> (TraceOwn γ (a :: tr) ∗ TraceSeen γ (a :: tr) ∗ Mon (a :: tr) ∗
          ▷ wpeTrace γ Mon VP (a :: tr) q.car) := by
  rw [wpeTrace_branch]
  iintro ⟨Hown, %a, %q, %hmem, Hstep⟩
  iexists a, q
  iframe %hmem
  iapply traceStep_elim $$ [$Hown $Hstep]

end WeakestPre

/-! ## Four-state safety example -/

namespace NoFourB

inductive Label where
  | a | b
  deriving DecidableEq, Inhabited

inductive State where
  | s | zero | one | two
  deriving DecidableEq, Inhabited

instance : COFE Label := COFE.ofDiscrete _
instance : COFE State := COFE.ofDiscrete _

private noncomputable def successors {X : Type} [OFE X] (f : State -n> X) :
    State → Hyperspace (Label × Later X)
  | .s => Hyperspace.singleton (.a, Later.next (f .zero)) ∪
      (Hyperspace.singleton (.a, Later.next (f .one)) ∪
        Hyperspace.singleton (.a, Later.next (f .two)))
  | .zero => Hyperspace.singleton (.b, Later.next (f .s))
  | .one => Hyperspace.singleton (.b, Later.next (f .zero))
  | .two => Hyperspace.singleton (.b, Later.next (f .one))

private noncomputable def coalgebra : State -n> ProcF Unit Label State State where
  f state := .inr (.inr (successors Hom.id state))
  ne := ⟨fun _ x y h => (show x = y from h) ▸ Dist.rfl⟩

/-- The state graph interpreted in the first-order process domain. -/
@[no_expose] noncomputable def process : State -n> Proc Unit Label :=
  final_homo coalgebra

private theorem map_singleton {α β : Type} [OFE α] [OFE β] (f : α -n> β) (x : α) :
    Hyperspace.map f (Hyperspace.singleton x) = Hyperspace.singleton (f x) := by
  simp only [Hyperspace.singleton_mk, Hyperspace.map_mk]
  apply Completion.sound
  intro n
  exact Agree.map_toAgree.dist

private theorem map_union {α β : Type} [OFE α] [OFE β] (f : α -n> β)
    (s t : Hyperspace α) :
    Hyperspace.map f (s ∪ t) = Hyperspace.map f s ∪ Hyperspace.map f t := by
  induction s using Completion.ind with
  | mk s =>
    induction t using Completion.ind with
    | mk t =>
      change Hyperspace.map f (Hyperspace.union (.mk s) (.mk t)) =
        Hyperspace.union (Hyperspace.map f (.mk s)) (Hyperspace.map f (.mk t))
      simp only [Hyperspace.union_mk, Hyperspace.map_mk]
      apply Completion.sound
      intro n
      exact ((Agree.map (f := (f : α → β))).op (s n) (t n)).dist

private theorem process_eq (state : State) : process state = Proc.Branch (successors process state) := by
  apply unfold_inj
  have h := congrArg (fun f => f state) (final_homo_square coalgebra)
  change unfold (process state) =
    .inr (.inr (Hyperspace.map (Prod.mapO Hom.id (laterMap process)) (successors Hom.id state))) at h
  rw [h]
  simp only [Proc.Branch, unfold_fold]
  cases state <;> simp only [successors, map_union, map_singleton] <;> rfl

/-- Edges of the state graph. -/
inductive Edge : State → Label → State → Prop where
  | toZero : Edge .s .a .zero
  | toOne : Edge .s .a .one
  | toTwo : Edge .s .a .two
  | fromZero : Edge .zero .b .s
  | fromOne : Edge .one .b .zero
  | fromTwo : Edge .two .b .one

private theorem successors_edge {state : State} {label : Label} {q : Later (Proc Unit Label)}
    (h : (label, q) ∈ successors process state) :
    ∃ t, Edge state label t ∧ q = Later.next (process t) := by
  cases state
  · simp only [successors, Hyperspace.mem_union] at h
    rcases h with h | h | h <;> cases (Hyperspace.mem_singleton ..).mp h
    · exact ⟨.zero, .toZero, rfl⟩
    · exact ⟨.one, .toOne, rfl⟩
    · exact ⟨.two, .toTwo, rfl⟩
  · change (label, q) ∈ ({(.b, Later.next (process .s))} : Hyperspace _) at h
    cases (Hyperspace.mem_singleton ..).mp h
    exact ⟨.s, .fromZero, rfl⟩
  · change (label, q) ∈ ({(.b, Later.next (process .zero))} : Hyperspace _) at h
    cases (Hyperspace.mem_singleton ..).mp h
    exact ⟨.zero, .fromOne, rfl⟩
  · change (label, q) ∈ ({(.b, Later.next (process .one))} : Hyperspace _) at h
    cases (Hyperspace.mem_singleton ..).mp h
    exact ⟨.one, .fromTwo, rfl⟩

/-- There are no four consecutive `b` labels anywhere in the trace. -/
def Safe (tr : List Label) : Prop :=
  ¬ ∃ before after, tr = before ++ [.b, .b, .b, .b] ++ after

private def recentBs : List Label → Nat
  | .b :: tr => recentBs tr + 1
  | _ => 0

private def bound : State → Nat
  | .s => 3
  | .zero => 2
  | .one => 1
  | .two => 0

private def SafeAt (state : State) (tr : List Label) : Prop :=
  Safe tr ∧ recentBs tr ≤ bound state

private theorem safeAt_start : SafeAt .s [] := by
  refine ⟨?_, by decide⟩
  rintro ⟨before, after, h⟩
  have := congrArg List.length h
  simp at this

private theorem safeAt_step {state t : State} {label : Label} {tr : List Label}
    (edge : Edge state label t) (h : SafeAt state tr) : SafeAt t (label :: tr) := by
  have hbound : recentBs (label :: tr) ≤ bound t := by
    have := h.2
    cases edge <;> simp only [recentBs, bound] at * <;> omega
  refine ⟨?_, hbound⟩
  rintro ⟨before, after, heq⟩
  cases before with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.nil_append] at heq
    have hmax : bound t ≤ 3 := by cases t <;> decide
    rw [heq] at hbound
    simp only [recentBs] at hbound
    omega
  | cons head before =>
    simp only [List.cons_append, List.cons.injEq] at heq
    exact h.1 ⟨before, after, heq.2⟩

/-- Finite paths starting in `s`, with labels listed newest first. -/
inductive Run : State → List Label → Prop where
  | start : Run .s []
  | step : Run state tr → Edge state label t → Run t (label :: tr)

theorem run_safe {state : State} {tr : List Label} (run : Run state tr) : Safe tr := by
  suffices h : SafeAt state tr from h.1
  induction run with
  | start => exact safeAt_start
  | step _ edge ih => exact safeAt_step edge ih

section Logic

variable {GF : BundledGFunctors} [MonoListG GF Label]
local bi (IProp GF)

/-- The no-four-`b` monitor for the state graph. -/
def monitor : List Label -n> IProp GF where
  f tr := iprop(⌜Safe tr⌝)
  ne := ⟨by
    intro n tr tr' h
    have heq : tr = tr' :=
      forall₂_eq_of_forall₂_dist fun _ => h.imp fun hab => .of_eq hab
    exact heq ▸ Dist.rfl⟩

private theorem safeAt_wpa (γ : GName) (VP : List Label -n> (Unit → IProp GF)) :
    ⊢ ∀ (state : State) (tr : List Label), ⌜SafeAt state tr⌝ -∗
      wpaTrace γ monitor VP tr (process state) := by
  iloeb as IH
  iintro %state %tr %hs
  rw [process_eq state]
  iapply wpaTrace_branch_intro
  iintro %label %q %hmem _
  obtain ⟨t, edge, rfl⟩ := successors_edge hmem
  have ht := safeAt_step edge hs
  isplitl []
  · ieval (change _ ⊢@{IProp GF} ⌜Safe (label :: tr)⌝)
    ipureintro
    exact ht.1
  · inext
    iapply IH $$ %t %(label :: tr) %ht

/-- Starting in `s` with an empty trace, every run passes the monitor. -/
theorem wpa (γ : GName) (VP : List Label -n> (Unit → IProp GF)) :
    ⊢ wpaTrace γ monitor VP [] (process .s) := by
  iapply safeAt_wpa γ VP $$ %State.s %([] : List Label) %safeAt_start

end Logic

end NoFourB

section GccsTraceWP

abbrev Label := GCCS.StepLabel

variable {GF : BundledGFunctors} [MonoListG GF Label]
local bi (IProp GF)

def send : Label := GCCS.StepLabel.visible (.Send "c")
def silent : Label := GCCS.StepLabel.tau

def allTraces : List Label -n> IProp GF :=
  ⟨fun _ => iprop(True), inferInstance⟩

def noReturn : List Label -n> (Unit → IProp GF) :=
  ⟨fun _ _ => iprop(False), inferInstance⟩

def finalTrace : List Label -n> (Unit → IProp GF) where
  f tr _ := iprop(⌜tr = [silent, send]⌝)
  ne := ⟨fun _ _ _ h => Discrete.discrete h ▸ Dist.rfl⟩

noncomputable def twoActions : Proc Unit Label :=
  act send (Proc.Tick (act silent (Proc.Ret ())))

-- The two labels are captured in newest-first order, with no entry for the tick.
theorem twoActions_safe (γ : GName) (choice : TraceChoice) :
    ⊢ traceWP γ allTraces finalTrace choice [] twoActions := by
  unfold twoActions
  iapply traceWP_act_intro
  iintro _
  isplitl []
  · exact true_intro
  · inext
    rw [traceWP_tick]
    inext
    iapply traceWP_act_intro
    iintro _
    isplitl []
    · exact true_intro
    · inext
      rw [traceWP_ret]
      ieval (change _ ⊢@{IProp GF} ⌜[silent, send] = [silent, send]⌝)
      ipureintro
      rfl

example (choice : TraceChoice) :
    ⊢ |==> (∃ γ, TraceOwn γ ([] : List Label) ∗ TraceSeen γ ([] : List Label) ∗
      traceWP γ allTraces finalTrace choice [] twoActions) :=
  traceWP_start allTraces finalTrace choice twoActions fun γ =>
    Affine.affine.trans (twoActions_safe γ choice)

def allowSend : List Label -n> IProp GF where
  f tr := iprop(⌜tr = [send]⌝)
  ne := ⟨fun _ _ _ h => Discrete.discrete h ▸ Dist.rfl⟩

def anyReturn : List Label -n> (Unit → IProp GF) :=
  ⟨fun _ _ => iprop(True), inferInstance⟩

noncomputable def alternatives : Hyperspace (Label × Later (Proc Unit Label)) :=
  one_succ send (Proc.Ret ()) ∪ one_succ silent (Proc.Ret ())

-- Angelic choice can select the permitted transition.
example (γ : GName) : ⊢ wpeTrace γ allowSend anyReturn [] (Proc.Branch alternatives) := by
  have h : (send, Later.next (Proc.Ret ())) ∈ alternatives :=
    Hyperspace.mem_union_left _ _ _ ((Hyperspace.mem_singleton ..).mpr rfl)
  iapply wpeTrace_branch_intro γ allowSend anyReturn [] h
  iintro _
  isplitl []
  · ieval (change _ ⊢@{IProp GF} ⌜[send] = [send]⌝)
    ipureintro
    rfl
  · inext
    ieval (change _ ⊢@{IProp GF} traceWP γ allowSend anyReturn .angelic [send] (Proc.Ret ()))
    rw [traceWP_ret]
    exact true_intro

-- Demonic safety fails when the rejected transition is available.
example (γ : GName) :
    TraceOwn γ ([] : List Label) ∗ wpaTrace γ allowSend anyReturn [] (Proc.Branch alternatives) ⊢
      False := by
  have h : ⊢@{IProp GF} trans unfold (Proc.Branch alternatives) silent (Later.next (Proc.Ret ())) :=
    (trans_valid_iff ..).mpr ⟨alternatives, unfold_fold _, Hyperspace.mem_union_right _ _ _
      ((Hyperspace.mem_singleton ..).mpr rfl)⟩
  apply (wpaTrace_step_elim γ allowSend anyReturn [] h).trans
  apply (bupd_mono ?_).trans bupd_elim
  iintro ⟨_, _, HM, _⟩
  ieval (unfold allowSend OFE.Hom.f) at HM
  icases HM with %heq
  cases heq

-- An earlier snapshot remains available after another append.
example (γ : GName) :
    TraceOwn (GF := GF) γ [send] ∗ TraceSeen γ [send] ⊢
      |==> (TraceOwn γ [silent, send] ∗ TraceSeen γ [silent, send] ∗ TraceSeen γ [send]) := by
  apply (sep_mono_left (wand_entails (trace_push γ [send] silent))).trans
  apply bupd_frame_right.trans
  exact bupd_mono sep_assoc.mp

-- Partial safety permits a monitor-safe loop in both choice modes.
example (γ : GName) (choice : TraceChoice) :
    ⊢ ∀ (tr : List Label), traceWP γ allTraces noReturn choice tr (loop send) := by
  iloeb as IH
  iintro %tr
  conv => rhs; rw [loop_unfold]
  iapply traceWP_act_intro
  iintro _
  isplitl []
  · exact true_intro
  · inext
    iapply IH $$ %(send :: tr)

end GccsTraceWP

end Iris.Examples.FirstOrderProcesses
