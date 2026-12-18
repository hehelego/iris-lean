/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.BI.Lib.MonoList
public import Iris.Examples.FirstOrderProcesses

/-!
# First-order weakest preconditions

A caller owns the current trace and supplies it to the step rule of the precondition.
Each labeled edge extends that trace and checks the monitor on the new history.
An unlabeled tick only guards the continuation. A return checks the value
postcondition at the current history, leaving trace ownership with the caller.
-/

public section

namespace Iris.Examples.FirstOrderProcesses

open Iris BI OFE COFE

section GhostState

variable {GF : BundledGFunctors} {Label : Type} [MonoListG GF Label]
local bi (IProp GF)

/-- Full authority over a newest-first trace. The underlying log is chronological. -/
@[expose] def TraceOwn (γ : GName) (tr : List Label) : IProp GF :=
  MonoList.auth_own γ (.own 1) tr.reverse

/-- A persistent snapshot of the trace at an earlier point in the run. -/
@[expose] def TraceSeen (γ : GName) (tr : List Label) : IProp GF :=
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
@[expose] def traceStep (R : List Label → Proc Value Label → IProp GF)
    (tr : List Label) (a : Label) (q : Proc Value Label) : IProp GF :=
  iprop(TraceOwn γ tr -∗ |==> (TraceOwn γ (a :: tr) ∗ Mon (a :: tr) ∗ ▷ R (a :: tr) q))

@[expose] noncomputable def traceWPPre (choice : TraceChoice)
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

@[expose] noncomputable def traceWP (choice : TraceChoice) : List Label → Proc Value Label → IProp GF :=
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

/-! ## Trace runs -/

section Runs

variable {Value Label : Type} [COFE Value] [COFE Label] [Inhabited Label]

/-- A process and its newest-first trace. -/
abbrev TraceConfig (Value Label : Type) [COFE Value] [COFE Label] [Inhabited Label] := Proc Value Label × List Label

/-- An unlabeled tick leaves the trace alone. A branch records its selected label. -/
inductive TraceTransition : TraceConfig Value Label →
    Option Label → TraceConfig Value Label → Prop where
  | tick (q : Proc Value Label) (tr : List Label) :
      TraceTransition (Proc.Tick q, tr) none (q, tr)
  | action (tr : List Label) {s : Hyperspace (Label × Later (Proc Value Label))}
      {a : Label} {q : Later (Proc Value Label)} (h : (a, q) ∈ s) :
      TraceTransition (Proc.Branch s, tr) (some a) (q.car, a :: tr)

/-- Finite executions, counting both ticks and labeled steps. The check is evaluated
on the selected event and the trace after that step. -/
inductive TraceRun (check : Option Label → List Label → Prop) :
    Nat → TraceConfig Value Label → TraceConfig Value Label → Prop where
  | nil (c) : TraceRun check 0 c c
  | cons {c d e obs n} : TraceTransition c obs d → check obs d.2 → TraceRun check n d e →
      TraceRun check (n + 1) c e

abbrev TraceSteps := TraceRun (Value := Value) (Label := Label) (fun _ _ => True)

@[expose] def traceCheck (safe : List Label → Prop) (obs : Option Label) (tr : List Label) : Prop :=
  obs.elim True (fun _ => safe tr)

abbrev SafeTraceSteps (safe : List Label → Prop) :=
  TraceRun (Value := Value) (Label := Label) (traceCheck safe)

theorem TraceRun.mono {check check' : Option Label → List Label → Prop} {n : Nat}
    {c d : TraceConfig Value Label} (run : TraceRun check n c d)
    (entails : ∀ obs tr, check obs tr → check' obs tr) : TraceRun check' n c d := by
  induction run with
  | nil c => exact .nil c
  | cons step h _ ih => exact .cons step (entails _ _ h) ih

omit [COFE Label] [Inhabited Label] in
private theorem traceCheck_mono {safe safe' : List Label → Prop}
    (h : ∀ tr, safe tr → safe' tr) (obs : Option Label) (tr : List Label) :
    traceCheck safe obs tr → traceCheck safe' obs tr := by
  cases obs
  · exact id
  · exact h tr

/-- A finite execution can record this trace and stop at any reached process. -/
@[expose] def HasTrace (p : Proc Value Label) (tr : List Label) : Prop :=
  ∃ n q, TraceSteps n (p, []) (q, tr)

/-- A finite execution records this trace and returns the given value. -/
@[expose] def ReturnsWithTrace (p : Proc Value Label) (tr : List Label) (v : Value) : Prop :=
  ∃ n, TraceSteps n (p, []) (Proc.Ret v, tr)

/-- An angelic execution meets the monitor for the given horizon, or returns safely
before the horizon. Ticks consume a step of the horizon. -/
inductive SafeThrough (safe : List Label → Prop) (post : List Label → Value → Prop) :
    Nat → TraceConfig Value Label → Prop where
  | zero (c) : SafeThrough safe post 0 c
  | ret {n tr v} : post tr v → SafeThrough safe post (n + 1) (Proc.Ret v, tr)
  | step {n c d obs} : TraceTransition c obs d → traceCheck safe obs d.2 →
      SafeThrough safe post n d → SafeThrough safe post (n + 1) c

theorem SafeThrough.runs {safe : List Label → Prop} {post : List Label → Value → Prop}
    {n : Nat} {c : TraceConfig Value Label} (h : SafeThrough safe post n c) :
    (∃ d, SafeTraceSteps safe n c d) ∨
      ∃ k < n, ∃ tr v, SafeTraceSteps safe k c (Proc.Ret v, tr) ∧ post tr v := by
  induction h with
  | zero c => exact .inl ⟨c, .nil c⟩
  | @ret n tr v hp => exact .inr ⟨0, Nat.zero_lt_succ n, tr, v, .nil _, hp⟩
  | @step n c d obs hstep hsafe _ ih =>
    rcases ih with ⟨e, he⟩ | ⟨k, hk, tr, v, hr, hp⟩
    · exact .inl ⟨e, .cons hstep hsafe he⟩
    · exact .inr ⟨k + 1, Nat.succ_lt_succ hk, tr, v, .cons hstep hsafe hr, hp⟩

/-- The monitor holds at the end of a safe run whenever the final trace is nonempty
and the starting trace already satisfies the same invariant. -/
theorem SafeTraceSteps.monitor {safe : List Label → Prop} {n : Nat}
    {c d : TraceConfig Value Label} (run : SafeTraceSteps safe n c d)
    (initial : c.2 ≠ [] → safe c.2) : d.2 ≠ [] → safe d.2 := by
  induction run with
  | nil => exact initial
  | cons step hsafe _ ih =>
    apply ih
    cases step with
    | tick => exact initial
    | action => exact fun _ => hsafe

/-- An infinite execution with one selected, monitor-safe transition at each step. -/
@[expose] def SafeInfiniteRun (safe : List Label → Prop) (c : TraceConfig Value Label) : Prop :=
  ∃ run : Nat → TraceConfig Value Label, run 0 = c ∧
    ∀ n, ∃ obs, TraceTransition (run n) obs (run (n + 1)) ∧ traceCheck safe obs (run (n + 1)).2

private def HasSafePrefix (safe : List Label → Prop) (n : Nat) (c : TraceConfig Value Label) : Prop :=
  ∃ d, SafeTraceSteps safe n c d

private theorem HasSafePrefix.shorten {safe : List Label → Prop} {m n : Nat}
    {c : TraceConfig Value Label} (hle : m ≤ n) (h : HasSafePrefix safe n c) :
    HasSafePrefix safe m c := by
  obtain ⟨d, run⟩ := h
  induction run generalizing m with
  | nil c => cases Nat.eq_zero_of_le_zero hle; exact ⟨c, .nil c⟩
  | @cons c d e obs n step hs _ ih =>
    cases m with
    | zero => exact ⟨c, .nil c⟩
    | succ m =>
      obtain ⟨endConfig, rest⟩ := ih (Nat.le_of_succ_le_succ hle)
      exact ⟨endConfig, .cons step hs rest⟩

private theorem HasSafePrefix.transfer {safe : List Label → Prop}
    (stable : ∀ {tr tr' : List Label}, tr ≡{0}≡ tr' → safe tr → safe tr')
    {n : Nat} {c c' : TraceConfig Value Label}
    (h : HasSafePrefix safe n c) (hd : c ≡{n}≡ c') : HasSafePrefix safe n c' := by
  obtain ⟨d, run⟩ := h
  induction run generalizing c' with
  | nil => exact ⟨c', .nil c'⟩
  | @cons c d e obs n step hs _ ih =>
    obtain ⟨p', tr'⟩ := c'
    have htr := dist_snd hd
    have hu := unfold.ne.ne (dist_fst hd)
    cases step with
    | tick q tr =>
      change unfold (Proc.Tick q) ≡{n + 1}≡ unfold p' at hu
      simp only [Proc.Tick, Proc.Tau, Hom.comp_apply, unfold_fold] at hu
      rcases hp' : unfold p' with v | d' | s' <;> rw [hp'] at hu
      · cases hu
      · have dists : DistLater (n + 1) q d'.car := dist_ext_left (dist_ext_right hu)
        have eq : p' = Proc.Tick d'.car := by
          apply unfold_inj
          simpa [Proc.Tick, Proc.Tau, unfold_fold] using hp'
        obtain ⟨result, tail⟩ := ih (c' := (d'.car, tr'))
          (dist_prod_ext (dists.dist_lt (Nat.lt_succ_self n)) (htr.lt (Nat.lt_succ_self n)))
        exact ⟨result, eq ▸ .cons (.tick d'.car tr') trivial tail⟩
      · cases (dist_ext_right hu : (Sum.inl (Later.next q) ≡{n + 1}≡ Sum.inr s'))
    | action tr hmem =>
      rename_i s a q tail
      change unfold (Proc.Branch s) ≡{n + 1}≡ unfold p' at hu
      simp only [Proc.Branch, unfold_fold] at hu
      rcases hp' : unfold p' with v | d' | s' <;> rw [hp'] at hu
      · cases hu
      · cases (dist_ext_right hu : (Sum.inr s ≡{n + 1}≡ Sum.inl d'))
      · have hss' : s ≡{n + 1}≡ s' := dist_ext_right (dist_ext_right hu)
        have hm : Hyperspace.mem (a, q) s' (n + 1) :=
          (Hyperspace.internalMem_ne2.ne (.rfl : (a, q) ≡{n + 1}≡ (a, q)) hss'
            (Nat.le_refl _)).mp (hmem (n + 1))
        obtain ⟨⟨a', q'⟩, hm', hedge⟩ := Hyperspace.exists_mem_of_memN hm
        have htrace : a :: tr ≡{n + 1}≡ a' :: tr' := .cons (dist_fst hedge) htr
        have htarget : (q.car, a :: tr) ≡{n}≡ (q'.car, a' :: tr') :=
          dist_prod_ext ((dist_snd hedge).dist_lt (Nat.lt_succ_self n)) (htrace.lt (Nat.lt_succ_self n))
        have eq : p' = Proc.Branch s' := by
          apply unfold_inj
          simpa [Proc.Branch, unfold_fold] using hp'
        obtain ⟨result, tail⟩ := ih (c' := (q'.car, a' :: tr')) htarget
        exact ⟨result, eq ▸ .cons (.action tr' hm') (stable (htrace.le (Nat.zero_le _)) hs) tail⟩

private theorem unbounded_step {safe : List Label → Prop}
    (stable : ∀ {tr tr' : List Label}, tr ≡{0}≡ tr' → safe tr → safe tr')
    {c : TraceConfig Value Label} (h : ∀ n, HasSafePrefix safe n c) :
    ∃ d obs, TraceTransition c obs d ∧ traceCheck safe obs d.2 ∧ ∀ n, HasSafePrefix safe n d := by
  obtain ⟨p, tr⟩ := c
  rcases hu : unfold p with v | q | s
  · obtain ⟨d, run⟩ := h 1
    cases run with
    | cons step _ _ =>
      cases step <;> simp [Proc.Tick, Proc.Tau, Proc.Branch, unfold_fold] at hu
  · have hp : p = Proc.Tick q.car := by
      apply unfold_inj
      simpa [Proc.Tick, Proc.Tau, unfold_fold] using hu
    refine ⟨(q.car, tr), none, hp ▸ .tick q.car tr, trivial, fun n => ?_⟩
    obtain ⟨d, run⟩ := h (n + 1)
    cases run with
    | cons step _ tail =>
      cases step with
      | tick q' _ =>
        have heq : Later.next q' = q := by
          simpa [Proc.Tick, Proc.Tau, unfold_fold] using hu
        exact ⟨d, (congrArg Later.car heq) ▸ tail⟩
      | action => simp [Proc.Branch, unfold_fold] at hu
  · let P (n : Nat) (edge : Label × Later (Proc Value Label)) :=
      safe (edge.1 :: tr) ∧ HasSafePrefix safe (n - 1) (edge.2.car, edge.1 :: tr)
    have hanti {i j edge} (hle : i ≤ j) (hp : P j edge) : P i edge :=
      ⟨hp.1, hp.2.shorten (by omega)⟩
    have hstable {n x y} (hd : x ≡{n}≡ y) (hx : P n x) : P n y := by
      have htrace : x.1 :: tr ≡{n}≡ y.1 :: tr := .cons (dist_fst hd) (Dist.rfl : tr ≡{n}≡ tr)
      refine ⟨stable (htrace.le (Nat.zero_le n)) hx.1, ?_⟩
      cases n with
      | zero => exact ⟨_, .nil _⟩
      | succ n =>
        exact hx.2.transfer stable
          (dist_prod_ext ((dist_snd hd).dist_lt (Nat.lt_succ_self n))
            (htrace.lt (Nat.lt_succ_self n)))
    have hex (n : Nat) : ∃ edge, Hyperspace.mem edge s n ∧ P n edge := by
      obtain ⟨d, run⟩ := h (n + 1)
      cases run with
      | cons step hs tail =>
        cases step with
        | tick => simp [Proc.Tick, Proc.Tau, unfold_fold] at hu
        | action _ hmem =>
          rename_i s' a q
          have heq : s' = s := by simpa [Proc.Branch, unfold_fold] using hu
          subst s'
          exact ⟨(a, q), hmem n, hs, (show HasSafePrefix safe n _ from ⟨d, tail⟩).shorten
            (Nat.sub_le ..)⟩
    obtain ⟨⟨a, q⟩, hm, hall⟩ := Hyperspace.exists_mem_of_approx s P hanti hstable hex
    have hp : p = Proc.Branch s := by
      apply unfold_inj
      simpa [Proc.Branch, unfold_fold] using hu
    exact ⟨(q.car, a :: tr), some a, hp ▸ .action tr hm, (hall 0).1, fun n => (hall (n + 1)).2⟩

private theorem safeInfiniteRun_of_prefixes {safe : List Label → Prop}
    (stable : ∀ {tr tr' : List Label}, tr ≡{0}≡ tr' → safe tr → safe tr')
    {c : TraceConfig Value Label} (h : ∀ n, HasSafePrefix safe n c) : SafeInfiniteRun safe c := by
  let next (cfg : {d : TraceConfig Value Label // ∀ n, HasSafePrefix safe n d}) :
      {d : TraceConfig Value Label // ∀ n, HasSafePrefix safe n d} :=
    ⟨Classical.choose (unbounded_step stable cfg.2), by
      obtain ⟨_, _, _, hall⟩ := Classical.choose_spec (unbounded_step stable cfg.2)
      exact hall⟩
  let path : Nat → {d : TraceConfig Value Label // ∀ n, HasSafePrefix safe n d} :=
    Nat.rec ⟨c, h⟩ (fun _ cfg => next cfg)
  refine ⟨fun n => (path n).1, rfl, fun n => ?_⟩
  obtain ⟨obs, hstep, hs, _⟩ := Classical.choose_spec (unbounded_step stable (path n).2)
  exact ⟨obs, hstep, hs⟩

end Runs

/-! ## Adequacy -/

section Adequacy

variable {Value Label : Type} [COFE Value] [COFE Label] [Inhabited Label]
variable {GF : BundledGFunctors} [MonoListG GF Label]
local bi (IProp GF)

variable (Mon : List Label -n> IProp GF) (VP : List Label -n> (Value → IProp GF))
variable (safe : List Label → Prop) (post : List Label → Value → Prop)

private theorem pure_after (n : Nat) {P Q : Prop} (h : P → Q) :
    ▷^[n] (⌜P⌝ : IProp GF) ⊢ ▷^[n] ⌜Q⌝ :=
  laterN_mono n (pure_mono h)

private theorem traceWP_sound {P : Prop} {choice : TraceChoice} {p : Proc Value Label} {n : Nat}
    (hwp : ∀ γ, TraceSeen γ ([] : List Label) ⊢ traceWP γ Mon VP choice [] p)
    (hresult : ∀ γ, TraceOwn γ ([] : List Label) ∗ traceWP γ Mon VP choice [] p ⊢ ▷^[n] ⌜P⌝) :
    P := by
  apply pure_soundness (PROP := IProp GF)
  apply laterN_soundness (n := n)
  apply (traceWP_start Mon VP choice p hwp).trans
  apply (bupd_mono ?_).trans bupd_elim
  iintro ⟨%γ, Hown, _, Hwp⟩
  iapply hresult γ $$ [$Hown $Hwp]

private theorem wpaTrace_follow (γ : GName)
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) {P : Prop}
    {n : Nat} {c d : TraceConfig Value Label} (run : TraceSteps n c d)
    (finish : TraceOwn γ d.2 ∗ wpaTrace γ Mon VP d.2 d.1 ⊢ ⌜P⌝) :
    TraceOwn γ c.2 ∗ wpaTrace γ Mon VP c.2 c.1 ⊢
      ▷^[n] ⌜SafeTraceSteps safe n c d ∧ P⌝ := by
  induction run with
  | nil c =>
    exact finish.trans (pure_mono fun hp => ⟨.nil c, hp⟩)
  | @cons c d e obs n step _ _ ih =>
    cases step with
    | tick q tr =>
      change TraceOwn γ tr ∗ traceWP γ Mon VP .demonic tr (Proc.Tick q) ⊢ ▷^[n + 1] ⌜_⌝
      rw [traceWP_tick]
      iintro ⟨Hown, Hwp⟩
      iapply (laterN_succ_left n).mpr
      imodintro (▷^[1] _)
      iapply pure_after n (P := SafeTraceSteps safe n (q, tr) e ∧ P)
        (fun ⟨hr, hp⟩ => ⟨.cons (.tick q tr) trivial hr, hp⟩)
      iapply ih finish $$ [$Hown $Hwp]
    | action tr hmem =>
      rename_i s a q tail
      rw [wpaTrace_branch]
      iintro ⟨Hown, Hwp⟩
      ispecialize Hwp $$ %a %q %hmem
      ihave >Hstep := traceStep_elim γ Mon tr a q.car $$ [$Hown $Hwp]
      icases Hstep with ⟨Hown, _, Hmon, Hwp⟩
      icases hmon (a :: tr) $$ Hmon with %hs
      iapply (laterN_succ_left n).mpr
      imodintro (▷^[1] _)
      iapply pure_after n (P := SafeTraceSteps safe n (q.car, a :: tr) e ∧ P)
        (fun ⟨hr, hp⟩ => ⟨.cons (.action tr hmem) hs hr, hp⟩)
      iapply ih finish $$ [$Hown $Hwp]

/-- Every finite execution from a provable demonic WP passes the monitor at every
recorded label. A tick preserves the current history. -/
theorem wpaTrace_adequate
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) {p q : Proc Value Label} {tr : List Label} {n : Nat}
    (hwp : ∀ γ, TraceSeen γ ([] : List Label) ⊢ wpaTrace γ Mon VP [] p)
    (run : TraceSteps n (p, []) (q, tr)) : SafeTraceSteps safe n (p, []) (q, tr) := by
  have result : SafeTraceSteps safe n (p, []) (q, tr) ∧ True := by
    apply traceWP_sound Mon VP (n := n) hwp
    intro γ
    apply wpaTrace_follow Mon VP safe γ hmon run
    exact pure_intro trivial
  exact result.1

/-- A demonic execution that returns also validates the postcondition at its final trace. -/
theorem wpaTrace_adequate_return
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    {p : Proc Value Label} {tr : List Label} {v : Value} {n : Nat}
    (hwp : ∀ γ, TraceSeen γ ([] : List Label) ⊢ wpaTrace γ Mon VP [] p)
    (run : TraceSteps n (p, []) (Proc.Ret v, tr)) :
    SafeTraceSteps safe n (p, []) (Proc.Ret v, tr) ∧ post tr v := by
  apply traceWP_sound Mon VP hwp
  intro γ
  apply wpaTrace_follow Mon VP safe γ hmon run
  change TraceOwn γ tr ∗ traceWP γ Mon VP .demonic tr (Proc.Ret v) ⊢ ⌜post tr v⌝
  rw [traceWP_ret]
  iintro ⟨_, H⟩
  iapply hpost tr v $$ H

/-- The return postcondition for any trace the process can terminate with. -/
theorem wpaTrace_adequate_returnsWithTrace
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    {p : Proc Value Label} {tr : List Label} {v : Value}
    (hwp : ∀ γ, TraceSeen γ ([] : List Label) ⊢ wpaTrace γ Mon VP [] p)
    (run : ReturnsWithTrace p tr v) : post tr v := by
  obtain ⟨n, run⟩ := run
  exact (wpaTrace_adequate_return Mon VP safe post hmon hpost hwp run).2

private theorem wpeTrace_through (γ : GName)
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    (n : Nat) (c : TraceConfig Value Label) :
    TraceOwn γ c.2 ∗ wpeTrace γ Mon VP c.2 c.1 ⊢ ▷^[n] ⌜SafeThrough safe post n c⌝ := by
  induction n generalizing c with
  | zero => exact pure_intro (.zero c)
  | succ n ih =>
    obtain ⟨p, tr⟩ := c
    rcases hu : unfold p with v | q | s
    · have hp : p = Proc.Ret v := by
        apply unfold_inj
        simpa [Proc.Ret, unfold_fold] using hu
      subst p
      change TraceOwn γ tr ∗ traceWP γ Mon VP .angelic tr (Proc.Ret v) ⊢ ▷^[n + 1] ⌜_⌝
      rw [traceWP_ret]
      iintro ⟨_, H⟩
      icases hpost tr v $$ H with %hp
      iapply laterN_intro
      ipureintro
      exact .ret hp
    · have hp : p = Proc.Tick q.car := by
        apply unfold_inj
        simpa [Proc.Tick, Proc.Tau, unfold_fold] using hu
      subst p
      change TraceOwn γ tr ∗ traceWP γ Mon VP .angelic tr (Proc.Tick q.car) ⊢ ▷^[n + 1] ⌜_⌝
      rw [traceWP_tick]
      iintro ⟨Hown, Hwp⟩
      iapply (laterN_succ_left n).mpr
      imodintro (▷^[1] _)
      iapply pure_after n (SafeThrough.step (.tick q.car tr) trivial (safe := safe) (post := post))
      iapply ih (q.car, tr) $$ [$Hown $Hwp]
    · have hp : p = Proc.Branch s := by
        apply unfold_inj
        simpa [Proc.Branch, unfold_fold] using hu
      subst p
      iintro H
      icases wpeTrace_branch_elim γ Mon VP tr s $$ H with ⟨%a, %q, %hmem, >Hstep⟩
      icases Hstep with ⟨Hown, _, Hmon, Hwp⟩
      icases hmon (a :: tr) $$ Hmon with %hs
      iapply (laterN_succ_left n).mpr
      imodintro (▷^[1] _)
      iapply pure_after n (SafeThrough.step (.action tr hmem) hs (safe := safe) (post := post))
      iapply ih (q.car, a :: tr) $$ [$Hown $Hwp]

/-- A provable angelic WP supplies a safe execution through every finite horizon,
or a safe return before that horizon. -/
theorem wpeTrace_adequate_through
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    {p : Proc Value Label} (hwp : ∀ γ, TraceSeen γ ([] : List Label) ⊢ wpeTrace γ Mon VP [] p)
    (n : Nat) : SafeThrough safe post n (p, []) :=
  traceWP_sound Mon VP hwp fun γ => wpeTrace_through Mon VP safe post γ hmon hpost n (p, [])

/-- Any nonempty trace admitted by demonic WP satisfies the monitor. -/
theorem wpaTrace_adequate_trace
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) {p : Proc Value Label} {tr : List Label}
    (hwp : ∀ γ, TraceSeen γ ([] : List Label) ⊢ wpaTrace γ Mon VP [] p)
    (run : HasTrace p tr) (hne : tr ≠ []) : safe tr := by
  obtain ⟨n, q, run⟩ := run
  exact (wpaTrace_adequate Mon VP safe hmon hwp run).monitor (fun h => (h rfl).elim) hne

private theorem wpeTrace_adequate_stable
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    (stable : ∀ {tr tr' : List Label}, tr ≡{0}≡ tr' → safe tr → safe tr')
    {p : Proc Value Label} (hwp : ∀ γ, TraceSeen γ ([] : List Label) ⊢ wpeTrace γ Mon VP [] p) :
    (∃ n tr v, SafeTraceSteps safe n (p, []) (Proc.Ret v, tr) ∧ post tr v) ∨
      SafeInfiniteRun safe (p, []) := by
  classical
  by_cases hr : ∃ n tr v, SafeTraceSteps safe n (p, []) (Proc.Ret v, tr) ∧ post tr v
  · exact .inl hr
  · apply Or.inr
    apply safeInfiniteRun_of_prefixes stable
    intro n
    rcases (wpeTrace_adequate_through Mon VP safe post hmon hpost hwp n).runs with
      ⟨d, hd⟩ | ⟨k, _, tr, v, run, hp⟩
    · exact ⟨d, hd⟩
    · exact (hr ⟨k, tr, v, run, hp⟩).elim

omit [Inhabited Label] [MonoListG GF Label] in
/-- An Iris monitor entails a pure observation uniformly over all traces that
agree at index zero. Downward closure lets us apply the observation at that index. -/
private theorem monitor_at_zero (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (tr : List Label) :
    Mon tr ⊢ ⌜∀ tr', tr ≡{0}≡ tr' → safe tr'⌝ := by
  intro n r h tr' hd
  let r₀ := r.le (Nat.zero_le n)
  apply hmon tr' 0 r₀
  exact uPred_holds_ne (Mon.ne.ne hd).symm (Nat.zero_le n) r₀.property r.property h

/-- Angelic adequacy gives either a safe return or a single infinite execution
whose recorded steps pass the monitor. -/
theorem wpeTrace_adequate
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    {p : Proc Value Label} (hwp : ∀ γ, TraceSeen γ ([] : List Label) ⊢ wpeTrace γ Mon VP [] p) :
    (∃ n tr v, SafeTraceSteps safe n (p, []) (Proc.Ret v, tr) ∧ post tr v) ∨
      SafeInfiniteRun safe (p, []) := by
  let stableSafe (tr : List Label) := ∀ tr', tr ≡{0}≡ tr' → safe tr'
  have forget : ∀ tr, stableSafe tr → safe tr := fun tr h => h tr .rfl
  have stable {tr tr'} (he : tr ≡{0}≡ tr') (hs : stableSafe tr) : stableSafe tr' :=
    fun other he' => hs other (he.trans he')
  rcases wpeTrace_adequate_stable Mon VP stableSafe post (monitor_at_zero Mon safe hmon)
    hpost stable hwp with ⟨n, tr, v, run, hp⟩ | ⟨run, hstart, hsteps⟩
  · exact .inl ⟨n, tr, v, run.mono (traceCheck_mono forget), hp⟩
  · refine .inr ⟨run, hstart, fun n => ?_⟩
    obtain ⟨obs, step, hs⟩ := hsteps n
    exact ⟨obs, step, traceCheck_mono forget _ _ hs⟩

end Adequacy

/-! ## Looping, waiting, and binary choice -/

section ProcessExamples

variable {GF : BundledGFunctors} {Value Label : Type}
variable [COFE Value] [COFE Label] [Inhabited Label] [MonoListG GF Label]
variable (γ : GName) (Mon : List Label -n> IProp GF)
variable (VP : List Label -n> (Value → IProp GF))
local bi (IProp GF)

/-- In both choice modes, a loop is safe as long as the monitor accepts each extension. -/
theorem traceWP_loop (choice : TraceChoice) (a : Label)
    (hmon : ∀ tr, ⊢ Mon (a :: tr)) :
    ⊢ ∀ (tr : List Label), traceWP γ Mon VP choice tr (loop a) := by
  iloeb as IH
  iintro %tr
  conv => rhs; rw [loop_unfold]
  iapply traceWP_act_intro
  iintro _
  isplitl []
  · iapply hmon tr
  · inext
    iapply IH $$ %(a :: tr)

/-- Waiting adds one copy of the label per step before checking the return postcondition. -/
theorem traceWP_wait (choice : TraceChoice) (a : Label) (k : Nat) (v : Value)
    (hmon : ∀ tr, ⊢ Mon (a :: tr)) (tr : List Label)
    (hpost : ⊢ VP (List.replicate k a ++ tr) v) :
    ⊢ traceWP γ Mon VP choice tr (wait a k v) := by
  induction k generalizing tr with
  | zero =>
    rw [wait, traceWP_ret]
    exact hpost
  | succ k ih =>
    have hnext : ⊢ VP (List.replicate k a ++ a :: tr) v := by
      simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using hpost
    rw [wait]
    iapply traceWP_act_intro
    iintro _
    isplitl []
    · exact hmon tr
    · inext
      iapply ih (a :: tr) hnext

/-- A demonic binary choice requires safety of both labeled alternatives. -/
theorem wpaTrace_choose (tr : List Label) (a : Label) (p q : Proc Value Label) :
    wpaTrace γ Mon VP tr (choose a p q) ⊣⊢
      wpaTrace γ Mon VP tr (act a p) ∧ wpaTrace γ Mon VP tr (act a q) := by
  unfold wpaTrace
  rw [traceWP_act, traceWP_act]
  change wpaTrace γ Mon VP tr (Proc.Branch (one_succ a p ∪ one_succ a q)) ⊣⊢ _
  rw [wpaTrace_branch]
  constructor
  · iintro H
    isplit
    · iapply H $$ %a %(Later.next p)
      ipureintro
      exact Hyperspace.mem_union_left _ _ _ ((Hyperspace.mem_singleton ..).mpr rfl)
    · iapply H $$ %a %(Later.next q)
      ipureintro
      exact Hyperspace.mem_union_right _ _ _ ((Hyperspace.mem_singleton ..).mpr rfl)
  · iintro H %b %r %hmem
    rcases (Hyperspace.mem_union ..).mp hmem with hp | hq
    · cases (Hyperspace.mem_singleton ..).mp hp
      icases H with ⟨$, -⟩
    · cases (Hyperspace.mem_singleton ..).mp hq
      icases H with ⟨-, $⟩

/-- An angelic binary choice requires safety of either labeled alternative. -/
theorem wpeTrace_choose (tr : List Label) (a : Label) (p q : Proc Value Label) :
    wpeTrace γ Mon VP tr (choose a p q) ⊣⊢
      wpeTrace γ Mon VP tr (act a p) ∨ wpeTrace γ Mon VP tr (act a q) := by
  unfold wpeTrace
  rw [traceWP_act, traceWP_act]
  change wpeTrace γ Mon VP tr (Proc.Branch (one_succ a p ∪ one_succ a q)) ⊣⊢ _
  rw [wpeTrace_branch]
  constructor
  · iintro ⟨%b, %r, %hmem, H⟩
    rcases (Hyperspace.mem_union ..).mp hmem with hp | hq
    · cases (Hyperspace.mem_singleton ..).mp hp
      ileft
      iexact H
    · cases (Hyperspace.mem_singleton ..).mp hq
      iright
      iexact H
  · iintro (Hp | Hq)
    · iexists a, Later.next p
      iframe Hp
      ipureintro
      exact Hyperspace.mem_union_left _ _ _ ((Hyperspace.mem_singleton ..).mpr rfl)
    · iexists a, Later.next q
      iframe Hq
      ipureintro
      exact Hyperspace.mem_union_right _ _ _ ((Hyperspace.mem_singleton ..).mpr rfl)

end ProcessExamples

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
noncomputable def process : State -n> Proc Unit Label :=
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
@[expose] def Safe (tr : List Label) : Prop :=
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
@[expose] def monitor : List Label -n> IProp GF where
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

end Iris.Examples.FirstOrderProcesses

/- TODO:
  For finite-memory trace monitors, derive proof rules using only the k most
  recent labels when safety of a trace is equivalent to safety of that window.

  Some other examples form classical model checking books.
  See how much regular and LTL safety properties we can express


  Reflection: we are not using hyperspace as a resource algebra...
  This is very bad.
-/
