/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Examples.ProcessTraces

@[expose] public section

namespace Iris.Examples.FirstOrderProcesses.CountableChoice

open Iris BI OFE COFE ORA

/-! A convergent family of alternatives in the completed finite hyperspace. -/

section ConvergentChoice

variable {α : Type} [OFE α] (point : Nat → α) (limit : α)

private def approximants : Nat → Agree α
  | 0 => toAgree limit
  | n + 1 => approximants n • toAgree (point n)

private theorem mem_approximants (x : α) (n : Nat) :
    x ∈ approximants point limit n ↔ x = limit ∨ ∃ k < n, x = point k := by
  induction n with
  | zero => simp [approximants]
  | succ n ih =>
    rw [approximants, Agree.mem_op, ih, mem_toAgree]
    constructor
    · rintro ((h | ⟨k, hk, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨k, by omega, h⟩
      · exact Or.inr ⟨n, by omega, h⟩
    · rintro (h | ⟨k, hk, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
        · exact Or.inl (Or.inr ⟨k, hk, h⟩)
        · exact Or.inr h

private theorem agree_dist_of_mem {n : Nat} {s t : Agree α}
    (hst : ∀ x ∈ s, ∃ y ∈ t, x ≡{n}≡ y)
    (hts : ∀ y ∈ t, ∃ x ∈ s, x ≡{n}≡ y) : s ≡{n}≡ t := by
  induction s, t using Agree.ind₂ with
  | _ s t =>
    simpa only [Agree.dist_mk, Agree.Raw.dist, Agree.mem_mk] using And.intro hst hts

private def approxChain (converges : ∀ k, point k ≡{k}≡ limit) : Chain (Agree α) where
  chain := approximants point limit
  cauchy {n i} hni := by
    apply agree_dist_of_mem
    · intro x hx
      rcases (mem_approximants point limit x i).1 hx with hlim | ⟨k, hk, rfl⟩
      · subst x
        exact ⟨limit, (mem_approximants point limit limit n).2 (.inl rfl), .rfl⟩
      · by_cases hkn : k < n
        · exact ⟨point k, (mem_approximants point limit _ _).2 (.inr ⟨k, hkn, rfl⟩), .rfl⟩
        · exact ⟨limit, (mem_approximants point limit limit n).2 (.inl rfl),
            (converges k).le (by omega)⟩
    · intro x hx
      refine ⟨x, (mem_approximants point limit x i).2 ?_, .rfl⟩
      rcases (mem_approximants point limit x n).1 hx with h | ⟨k, hk, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨k, by omega, h⟩

/-- Countable choice of a convergent sequence together with its limit. -/
@[no_expose] def convergentChoice (converges : ∀ k, point k ≡{k}≡ limit) : Hyperspace α :=
  Completion.mk (approxChain point limit converges)

private theorem mem_convergentChoice_at (converges : ∀ k, point k ≡{k}≡ limit)
    (x : α) (n : Nat) :
    Hyperspace.mem x (convergentChoice point limit converges) n ↔
      x ≡{n}≡ limit ∨ ∃ k < n, x ≡{n}≡ point k := by
  rw [convergentChoice, Hyperspace.mem_mk]
  constructor
  · rintro ⟨z, hz, hxz⟩
    rcases (mem_approximants point limit z n).1 hz with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl hxz
    · exact Or.inr ⟨k, hk, hxz⟩
  · rintro (h | ⟨k, hk, h⟩)
    · exact ⟨limit, (mem_approximants point limit _ _).2 (.inl rfl), h⟩
    · exact ⟨point k, (mem_approximants point limit _ _).2 (.inr ⟨k, hk, rfl⟩), h⟩

private theorem eq_of_finitely_many_approximants (x : α) (N : Nat)
    (h : ∀ n, N ≤ n → ∃ k < N, x ≡{n}≡ point k) :
    ∃ k < N, x = point k := by
  induction N with
  | zero => obtain ⟨_, hk, _⟩ := h 0 (Nat.le_refl _); omega
  | succ N ih =>
    by_cases heq : x = point N
    · exact ⟨N, Nat.lt_succ_self _, heq⟩
    · have hnot : ∃ m, ¬ x ≡{m}≡ point N :=
        Classical.not_forall.mp (fun hdist => heq (eq_dist_2 hdist))
      obtain ⟨m, hm⟩ := hnot
      obtain ⟨k, hk, hkx⟩ := ih (fun n hn => by
        let j := max (N + 1) (max m n)
        obtain ⟨k, hk, hkj⟩ := h j (by dsimp [j]; omega)
        have hne : k ≠ N := by
          rintro rfl
          exact hm (hkj.le (by dsimp [j]; omega))
        exact ⟨k, by omega, hkj.le (by dsimp [j]; omega)⟩)
      exact ⟨k, by omega, hkx⟩

/-- The limit is the only possible additional member of the countable choice. -/
theorem mem_convergentChoice (converges : ∀ k, point k ≡{k}≡ limit) (x : α) :
    x ∈ convergentChoice point limit converges ↔ x = limit ∨ ∃ k, x = point k := by
  constructor
  · intro hx
    by_cases heq : x = limit
    · exact Or.inl heq
    · have hnot : ∃ m, ¬ x ≡{m}≡ limit :=
        Classical.not_forall.mp (fun hdist => heq (eq_dist_2 hdist))
      obtain ⟨m, hm⟩ := hnot
      obtain ⟨k, _, hk⟩ := eq_of_finitely_many_approximants point x m (fun n hmn => by
        rcases (mem_convergentChoice_at point limit converges x n).1 (hx n) with
          hlim | ⟨k, _, hkn⟩
        · exact False.elim (hm (hlim.le hmn))
        · have hk : k < m := by
            exact Nat.lt_of_not_ge (fun hmk => hm ((hkn.le hmn).trans ((converges k).le hmk)))
          exact ⟨k, hk, hkn⟩)
      exact Or.inr ⟨k, hk⟩
  · intro h n
    apply (mem_convergentChoice_at point limit converges x n).2
    rcases h with rfl | ⟨k, rfl⟩
    · exact Or.inl .rfl
    · by_cases hkn : k < n
      · exact Or.inr ⟨k, hkn, .rfl⟩
      · exact Or.inl ((converges k).le (by omega))

end ConvergentChoice

inductive Label where
  | a | b | c
  deriving DecidableEq, Inhabited

instance : COFE Label := COFE.ofDiscrete _
instance : Discrete Label := ⟨fun h => h⟩
scoped instance : COFE Nat := COFE.ofDiscrete _

section Processes

variable {Value : Type} [COFE Value]

/-- Perform `n` copies of `a` before continuing as `p`. -/
noncomputable def prefixA : Nat → Proc Value Label → Proc Value Label
  | 0, p => p
  | n + 1, p => act .a (prefixA n p)

private theorem prefixA_dist_loop (n : Nat) (p : Proc Value Label) :
    DistLater n (prefixA n p) (loop Label.a) := by
  induction n with
  | zero => exact distLater_zero
  | succ n ih =>
    apply distLater_succ.mpr
    change act Label.a (prefixA n p) ≡{n}≡ loop Label.a
    rw [show loop (Value := Value) Label.a = act Label.a (loop Label.a) from loop_unfold _]
    exact Contractive.distLater_dist ih

/-- The transition reached by choosing `n` copies of `a` followed by `b`. -/
noncomputable def edge (exit : Nat → Proc Value Label) :
    Nat → Label × Later (Proc Value Label)
  | 0 => (.b, Later.next (exit 0))
  | n + 1 => (.a, Later.next (prefixA n (act .b (exit (n + 1)))))

/-- The limit transition follows the infinite `a` run. -/
noncomputable def limitEdge : Label × Later (Proc Value Label) :=
  (.a, Later.next (loop .a))

theorem branch_edge (exit : Nat → Proc Value Label) (n : Nat) :
    Proc.Branch (Hyperspace.singleton (edge exit n)) = prefixA n (act .b (exit n)) := by
  cases n <;> rfl

private theorem act_inj {label other : Label} {p q : Proc Value Label}
    (h : act label p = act other q) : label = other ∧ p = q := by
  have heq : one_succ label p = one_succ other q := by
    simpa only [act, Proc.Branch, unfold_fold, Sum.inr.injEq] using
      congrArg (fun r => unfold r) h
  have hmem : (label, Later.next p) ∈ one_succ other q :=
    heq ▸ (Hyperspace.mem_singleton _ _).2 rfl
  have hpair := (Hyperspace.mem_singleton _ _).1 hmem
  exact ⟨congrArg Prod.fst hpair, congrArg (fun edge => edge.2.car) hpair⟩

private theorem prefixA_index {n m : Nat} {p q : Proc Value Label}
    (h : prefixA n (act .b p) = prefixA m (act .b q)) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => cases (act_inj h).1
  | succ n ih =>
    cases m with
    | zero => cases (act_inj h).1
    | succ m => exact congrArg Nat.succ (ih (act_inj h).2)

private theorem prefixA_ne_loop (n : Nat) (p : Proc Value Label) :
    prefixA n (act .b p) ≠ loop .a := by
  induction n with
  | zero =>
    intro h
    rw [loop_unfold] at h
    cases (act_inj h).1
  | succ n ih =>
    intro h
    rw [loop_unfold] at h
    exact ih (act_inj h).2

theorem edge_ne_limit (exit : Nat → Proc Value Label) (n : Nat) : edge exit n ≠ limitEdge := by
  intro h
  apply prefixA_ne_loop n (exit n)
  rw [← branch_edge exit n, h, loop_unfold]
  rfl

private theorem edge_converges (exit : Nat → Proc Value Label) (n : Nat) :
    edge exit (n + 1) ≡{n}≡ limitEdge := by
  exact ⟨.rfl, prefixA_dist_loop n _⟩

/-- The single root choice among all finite alternatives and the limit transition. -/
@[no_expose] noncomputable def choices (exit : Nat → Proc Value Label) :
    Hyperspace (Label × Later (Proc Value Label)) :=
  ({edge exit 0} : Hyperspace _) ∪
    convergentChoice (fun n => edge exit (n + 1)) limitEdge (edge_converges exit)

theorem mem_choices (exit : Nat → Proc Value Label) (x : Label × Later (Proc Value Label)) :
    x ∈ choices exit ↔ x = limitEdge ∨ ∃ n, x = edge exit n := by
  rw [choices, Hyperspace.mem_union, Hyperspace.mem_singleton, mem_convergentChoice]
  constructor
  · rintro (h | h | ⟨n, h⟩)
    · exact .inr ⟨0, h⟩
    · exact .inl h
    · exact .inr ⟨n + 1, h⟩
  · rintro (h | ⟨(_ | n), h⟩)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨n, h⟩)

end Processes

/-- Countable choice of `a^n . b . halt n`, with its infinite `a` limit. -/
noncomputable def haltChoice : Proc Nat Label :=
  Proc.Branch (choices fun n => Proc.Ret n)

/-- Countable choice of `a^n . b . loop c`, with its infinite `a` limit. -/
noncomputable def loopChoice : Proc Unit Label :=
  Proc.Branch (choices fun _ => loop .c)

section Logic

variable {GF : BundledGFunctors} [MonoListG GF Label]
variable {Value : Type} [COFE Value]
local bi (IProp GF)

private abbrev aTrace (n : Nat) : List Label := List.replicate n .a

private theorem traceWP_act_of (γ : GName) (Mon : List Label -n> IProp GF)
    (VP : List Label -n> (Value → IProp GF)) (choice : TraceChoice)
    (label : Label) (tr : List Label) (q : Proc Value Label)
    (hm : ⊢ Mon (label :: tr)) (hq : ⊢ traceWP γ Mon VP choice (label :: tr) q) :
    ⊢ traceWP γ Mon VP choice tr (act label q) := by
  iapply traceWP_act_intro
  iintro _
  isplitl []
  · exact hm
  · inext
    iapply hq

private theorem traceWP_prefixA (γ : GName) (Mon : List Label -n> IProp GF)
    (VP : List Label -n> (Value → IProp GF)) (choice : TraceChoice)
    (n k : Nat) (q : Proc Value Label)
    (hm : ∀ j, k < j → j ≤ k + n → ⊢ Mon (aTrace j))
    (hq : ⊢ traceWP γ Mon VP choice (aTrace (k + n)) q) :
    ⊢ traceWP γ Mon VP choice (aTrace k) (prefixA n q) := by
  induction n generalizing k with
  | zero => exact hq
  | succ n ih =>
    apply traceWP_act_of
    · exact hm (k + 1) (by omega) (by omega)
    · apply ih (k + 1)
      · intro j hlo hhi
        exact hm j (by omega) (by omega)
      · simpa only [show k + 1 + n = k + (n + 1) by omega] using hq

private theorem traceWP_repeat (γ : GName) (Mon : List Label -n> IProp GF)
    (VP : List Label -n> (Value → IProp GF)) (choice : TraceChoice)
    (label : Label) (tr : List Label)
    (hm : ∀ k, ⊢ Mon (List.replicate (k + 1) label ++ tr)) :
    ⊢ ∀ k, traceWP γ Mon VP choice (List.replicate k label ++ tr) (loop label) := by
  iloeb as IH
  iintro %k
  conv => rhs; rw [loop_unfold]
  iapply traceWP_act_intro
  iintro _
  isplitl []
  · rw [← List.cons_append, ← List.replicate_succ]
    iapply hm k
  · inext
    rw [← List.cons_append, ← List.replicate_succ]
    iapply IH $$ %(k + 1)

private theorem wpa_choices (γ : GName) (Mon : List Label -n> IProp GF)
    (VP : List Label -n> (Value → IProp GF)) (exit : Nat → Proc Value Label)
    (ha : ∀ n, ⊢ Mon (aTrace (n + 1))) (hb : ∀ n, ⊢ Mon (.b :: aTrace n))
    (he : ∀ n, ⊢ wpaTrace γ Mon VP (.b :: aTrace n) (exit n)) :
    ⊢ wpaTrace γ Mon VP [] (Proc.Branch (choices exit)) := by
  iapply wpaTrace_branch_intro
  iintro %label %q %hmem #Hseen
  iclear Hseen
  rcases (mem_choices exit (label, q)).mp hmem with hlimit | ⟨n, hn⟩
  · change (label, q) = (.a, Later.next (loop .a)) at hlimit
    cases hlimit
    isplitl []
    · exact ha 0
    · inext
      have h := traceWP_repeat γ Mon VP .demonic .a []
        (fun k => by simpa only [List.append_nil] using ha k)
      ieval (change _ ⊢@{IProp GF} traceWP γ Mon VP .demonic (List.replicate 1 .a ++ []) (loop .a))
      iapply h $$ %1
  · cases n with
    | zero =>
      change (label, q) = (.b, Later.next (exit 0)) at hn
      cases hn
      isplitl []
      · exact hb 0
      · inext
        exact he 0
    | succ n =>
      change (label, q) = (.a, Later.next (prefixA n (act .b (exit (n + 1))))) at hn
      cases hn
      isplitl []
      · exact ha 0
      · inext
        apply traceWP_prefixA γ Mon VP .demonic n 1
        · intro j hlo _
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          exact ha j
        · rw [Nat.add_comm 1 n]
          exact traceWP_act_of γ Mon VP .demonic .b (aTrace (n + 1)) _ (hb _) (he _)

private theorem wpe_choice (γ : GName) (Mon : List Label -n> IProp GF)
    (VP : List Label -n> (Value → IProp GF)) (exit : Nat → Proc Value Label) (n : Nat)
    (ha : ∀ k < n, ⊢ Mon (aTrace (k + 1))) (hb : ⊢ Mon (.b :: aTrace n))
    (he : ⊢ wpeTrace γ Mon VP (.b :: aTrace n) (exit n)) :
    ⊢ wpeTrace γ Mon VP [] (Proc.Branch (choices exit)) := by
  have hn := (mem_choices exit (edge exit n)).2 (.inr ⟨n, rfl⟩)
  cases n with
  | zero =>
    iapply wpeTrace_branch_intro γ Mon VP [] hn
    iintro #Hseen
    iclear Hseen
    isplitl []
    · exact hb
    · inext
      exact he
  | succ n =>
    iapply wpeTrace_branch_intro γ Mon VP [] hn
    iintro #Hseen
    iclear Hseen
    isplitl []
    · exact ha 0 (Nat.zero_lt_succ n)
    · inext
      apply traceWP_prefixA γ Mon VP .angelic n 1
      · intro j hlo hhi
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        exact ha j (by omega)
      · rw [Nat.add_comm 1 n]
        exact traceWP_act_of γ Mon VP .angelic .b (aTrace (n + 1)) _ hb he

private def pureMonitor (P : List Label → Prop) : List Label -n> IProp GF where
  f tr := iprop(⌜P tr⌝)
  ne := ⟨fun _ _ _ h => Discrete.discrete h ▸ Dist.rfl⟩

/-- The trace either consists of `a` labels or has just taken its final `b` step. -/
@[no_expose] def haltMonitor : List Label -n> IProp GF :=
  pureMonitor fun tr => (∃ n, tr = List.replicate n .a) ∨ ∃ n, tr = .b :: List.replicate n .a

/-- A return of `n` certifies that the trace consists of `n` copies of `a` followed by `b`. -/
def haltPost : List Label -n> (Nat → IProp GF) where
  f tr n := iprop(⌜tr = .b :: List.replicate n .a⌝)
  ne := ⟨fun _ _ _ h => Discrete.discrete h ▸ Dist.rfl⟩

/-- The angelic postcondition demanding a particular returned count. -/
def haltAtPost (wanted : Nat) : List Label -n> (Nat → IProp GF) where
  f tr n := iprop(⌜n = wanted ∧ tr = .b :: List.replicate n .a⌝)
  ne := ⟨fun _ _ _ h => Discrete.discrete h ▸ Dist.rfl⟩

/-- A trace stays in the `a` phase or has crossed `b` and taken only `c` steps since. -/
@[no_expose] def loopMonitor : List Label -n> IProp GF :=
  pureMonitor fun tr => (∃ n, tr = List.replicate n .a) ∨
    ∃ k n, tr = List.replicate k .c ++ (.b :: List.replicate n .a)

/-- A `b` must be the first label, followed by any number of `c` labels. -/
@[no_expose] def bFirstMonitor : List Label -n> IProp GF :=
  pureMonitor fun tr => ∃ k, tr = List.replicate k .c ++ [.b]

/-- Partial safety permits only non-returning runs under this postcondition. -/
def noReturn : List Label -n> (Value → IProp GF) :=
  ⟨fun _ _ => iprop(False), inferInstance⟩

/-- Every finite return reports exactly the number of preceding `a` labels.
The limit run passes the monitor indefinitely. -/
theorem haltChoice_wpa (γ : GName) : ⊢ wpaTrace γ haltMonitor haltPost [] haltChoice := by
  apply wpa_choices
  · intro n
    exact pure_intro (Or.inl ⟨n + 1, rfl⟩)
  · intro n
    exact pure_intro (Or.inr ⟨n, rfl⟩)
  · intro n
    change ⊢ traceWP γ haltMonitor haltPost .demonic (.b :: aTrace n) (Proc.Ret n)
    rw [traceWP_ret]
    exact pure_intro rfl

/-- An angelic run can return any requested natural number with its matching trace. -/
theorem haltChoice_wpe_at (γ : GName) (wanted : Nat) :
    ⊢ wpeTrace γ haltMonitor (haltAtPost wanted) [] haltChoice := by
  apply wpe_choice (n := wanted)
  · intro k _
    exact pure_intro (Or.inl ⟨k + 1, rfl⟩)
  · exact pure_intro (Or.inr ⟨wanted, rfl⟩)
  · change ⊢ traceWP γ haltMonitor (haltAtPost wanted) .angelic
        (.b :: aTrace wanted) (Proc.Ret wanted)
    rw [traceWP_ret]
    exact pure_intro ⟨rfl, rfl⟩

/-- The angelic logic can also choose the safe infinite `a` limit in the halting family. -/
theorem haltChoice_wpe_limit (γ : GName) :
    ⊢ wpeTrace γ haltMonitor noReturn [] haltChoice := by
  have hm (n : Nat) : ⊢@{IProp GF} haltMonitor (List.replicate (n + 1) .a ++ []) := by
    rw [List.append_nil]
    exact pure_intro (Or.inl ⟨n + 1, rfl⟩)
  have he := (mem_choices (fun n => Proc.Ret n) (limitEdge (Value := Nat))).2 (.inl rfl)
  unfold haltChoice
  iapply wpeTrace_branch_intro γ haltMonitor noReturn [] he
  iintro #Hseen
  iclear Hseen
  isplitl []
  · exact pure_intro (Or.inl ⟨1, rfl⟩)
  · inext
    ieval (change _ ⊢@{IProp GF}
      traceWP γ haltMonitor noReturn .angelic (List.replicate 1 .a ++ []) (loop .a : Proc Nat Label))
    iapply traceWP_repeat γ haltMonitor noReturn .angelic .a [] hm $$ %1

/-- All runs stay in the monitor's allowed phases, including both forms of divergence. -/
theorem loopChoice_wpa (γ : GName) : ⊢ wpaTrace γ loopMonitor noReturn [] loopChoice := by
  apply wpa_choices
  · intro n
    exact pure_intro (Or.inl ⟨n + 1, rfl⟩)
  · intro n
    exact pure_intro (Or.inr ⟨0, n, rfl⟩)
  · intro n
    have hm (k : Nat) : ⊢@{IProp GF} loopMonitor (List.replicate (k + 1) .c ++ (.b :: aTrace n)) :=
      pure_intro (Or.inr ⟨k + 1, n, rfl⟩)
    have h := traceWP_repeat (Value := Unit) γ loopMonitor noReturn .demonic .c (.b :: aTrace n) hm
    exact (h.trans (forall_elim 0))

/-- WPE can meet the stricter monitor by choosing the `n = 0` branch `b . loop c`. -/
theorem loopChoice_wpe_b_first (γ : GName) : ⊢ wpeTrace γ bFirstMonitor noReturn [] loopChoice := by
  apply wpe_choice (n := 0)
  · intro k hk
    omega
  · exact pure_intro ⟨0, rfl⟩
  · have hm (k : Nat) : ⊢@{IProp GF} bFirstMonitor (List.replicate (k + 1) .c ++ [.b]) :=
      pure_intro ⟨k + 1, rfl⟩
    have h := traceWP_repeat (Value := Unit) γ bFirstMonitor noReturn .angelic .c [.b] hm
    exact (h.trans (forall_elim 0))

/-- The same monitor refutes WPA, since the limit starts with `a`. -/
theorem loopChoice_wpa_reject_b_first (γ : GName) :
    TraceOwn γ ([] : List Label) ∗ wpaTrace γ bFirstMonitor noReturn [] loopChoice ⊢ False := by
  let exit : Nat → Proc Unit Label := fun _ => loop .c
  have h : ⊢@{IProp GF} trans unfold loopChoice .a (Later.next (loop .a)) :=
    (trans_valid_iff ..).2 ⟨choices exit, unfold_fold _,
      (mem_choices exit limitEdge).2 (.inl rfl)⟩
  apply (wpaTrace_step_elim γ bFirstMonitor noReturn [] h).trans
  apply (bupd_mono ?_).trans bupd_elim
  iintro ⟨_, _, HM, _⟩
  ieval (unfold bFirstMonitor pureMonitor OFE.Hom.f) at HM
  icases HM with %heq
  obtain ⟨k, hk⟩ := heq
  cases k <;> cases hk

end Logic

end Iris.Examples.FirstOrderProcesses.CountableChoice
