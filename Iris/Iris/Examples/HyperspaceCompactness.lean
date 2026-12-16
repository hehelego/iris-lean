/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Examples.HyperspaceMembership

@[expose] public section

namespace Iris.Hyperspace

open OFE COFE Examples.HyperspaceMembership

variable {A : Type _} [OFE A]

omit [OFE A] in
private theorem find_in_list (xs : List A) (P : Nat → A → Prop)
    (anti : ∀ {i j a}, i ≤ j → P j a → P i a)
    (h : ∀ j, ∃ a ∈ xs, P j a) : ∃ a ∈ xs, ∀ j, P j a := by
  classical
  induction xs with
  | nil => obtain ⟨_, hx, _⟩ := h 0; cases hx
  | cons a xs ih =>
    by_cases ha : ∀ j, P j a
    · exact ⟨a, .head _, ha⟩
    · obtain ⟨m, hm⟩ := Classical.not_forall.mp ha
      obtain ⟨b, hb, hP⟩ := ih (fun j => by
        obtain ⟨b, hb, hP⟩ := h (max j m)
        rcases List.mem_cons.mp hb with rfl | hb
        · exact (hm (anti (Nat.le_max_right ..) hP)).elim
        · exact ⟨b, hb, anti (Nat.le_max_left ..) hP⟩)
      exact ⟨b, .tail _ hb, hP⟩

private theorem refine_approx (s : Hyperspace A) (n : Nat) (P : Nat → A → Prop)
    (anti : ∀ {i j a}, i ≤ j → P j a → P i a)
    (h : ∀ j, ∃ a, mem a s j ∧ P j a) :
    ∃ z, ∀ j, ∃ a, mem a s j ∧ P j a ∧ a ≡{n}≡ z := by
  induction s using Completion.ind with
  | mk c =>
    obtain ⟨r, hr⟩ := Quotient.exists_rep (c n)
    have hrep : Agree.mk r = c n := hr
    let R (j : Nat) (z : A) :=
      ∃ a, mem a (Completion.mk c) j ∧ P j a ∧ a ≡{n}≡ z
    have hranti {i j z} (hle : i ≤ j) (hz : R j z) : R i z := by
      obtain ⟨a, ha, hp, haz⟩ := hz
      exact ⟨a, mem_antitone hle ha, anti hle hp, haz⟩
    have hall (j : Nat) : ∃ z ∈ r.car, R j z := by
      let k := max j n
      obtain ⟨a, ha, hp⟩ := h k
      have han := mem_antitone (Nat.le_max_right j n) ha
      obtain ⟨z, hz, haz⟩ := (mem_mk a c n).mp han
      rw [← hrep, Agree.mem_mk] at hz
      exact ⟨z, hz, a, mem_antitone (Nat.le_max_left j n) ha, anti (Nat.le_max_left j n) hp, haz⟩
    obtain ⟨z, _, hz⟩ := find_in_list r.car R hranti hall
    exact ⟨z, hz⟩

/-- A descending sequence of conditions with progressively finer step-index tests
has a common member when each condition has an approximate witness in the hyperspace. -/
theorem exists_mem_of_approx [IsCOFE A] (s : Hyperspace A) (P : Nat → A → Prop)
    (anti : ∀ {i j a}, i ≤ j → P j a → P i a)
    (stable : ∀ {n a b}, a ≡{n}≡ b → P n a → P n b)
    (h : ∀ n, ∃ a, mem a s n ∧ P n a) : ∃ a ∈ s, ∀ n, P n a := by
  let Good (n : Nat) (z : A) := ∀ j, ∃ a, mem a s j ∧ P j a ∧ a ≡{n}≡ z
  have next (n : Nat) (z : A) (hz : Good n z) : ∃ y, Good (n + 1) y ∧ y ≡{n}≡ z := by
    obtain ⟨y, hy⟩ := refine_approx s (n + 1) (fun j a => P j a ∧ a ≡{n}≡ z)
      (fun hle hp => ⟨anti hle hp.1, hp.2⟩) hz
    refine ⟨y, fun j => ?_, ?_⟩
    · obtain ⟨a, ha, hp, hay⟩ := hy j
      exact ⟨a, ha, hp.1, hay⟩
    · obtain ⟨a, _, hp, hay⟩ := hy 0
      exact (hay.lt (Nat.lt_succ_self n)).symm.trans hp.2
  let points : (n : Nat) → {z // Good n z} := Nat.rec
    ⟨Classical.choose (refine_approx s 0 P anti h),
      Classical.choose_spec (refine_approx s 0 P anti h)⟩
    (fun n point => ⟨Classical.choose (next n point.1 point.2),
      (Classical.choose_spec (next n point.1 point.2)).1⟩)
  have hstep (n : Nat) : (points (n + 1)).1 ≡{n}≡ (points n).1 :=
    (Classical.choose_spec (next n (points n).1 (points n).2)).2
  let c : Chain A := ⟨fun n => (points n).1, by
    intro n i hi
    induction hi with
    | refl => exact .rfl
    | @step i hn ih => exact ((hstep i).le hn).trans ih⟩
  have witness (n : Nat) : ∃ a, mem a s n ∧ P n a ∧ a ≡{n}≡ compl c := by
    obtain ⟨a, ha, hp, haz⟩ := (points n).2 n
    exact ⟨a, ha, hp, haz.trans (conv_compl (c := c) (n := n)).symm⟩
  refine ⟨compl c, fun n => ?_, fun n => ?_⟩
  · obtain ⟨a, ha, _, hz⟩ := witness n
    exact (internalMem_ne2.ne hz (.rfl : s ≡{n}≡ s) (Nat.le_refl n)).mp ha
  · obtain ⟨a, _, hp, hz⟩ := witness n
    exact stable hz hp

/-- Every approximate member of a hyperspace over a COFE agrees at that index
with some exact member. -/
theorem exists_mem_of_memN [IsCOFE A] {s : Hyperspace A} {a : A} {n : Nat}
    (h : mem a s n) : ∃ b ∈ s, a ≡{n}≡ b := by
  have happrox : ∀ j, ∃ b, mem b s j ∧ a ≡{min j n}≡ b := by
    induction s using Completion.ind with
    | mk c =>
      intro j
      let k := min j n
      obtain ⟨x, hx, hax⟩ := (mem_mk a c k).mp (mem_antitone (Nat.min_le_right ..) h)
      obtain ⟨b, hb, hxb⟩ := Agree.exists_mem_of_dist
        (c.cauchy (Nat.min_le_left j n)).symm hx
      exact ⟨b, (mem_mk b c j).mpr ⟨b, hb, .rfl⟩, hax.trans hxb⟩
  obtain ⟨b, hb, hd⟩ := exists_mem_of_approx s (fun j b => a ≡{min j n}≡ b)
    (fun hle h => h.le (by omega))
    (fun h hp => hp.trans (h.le (Nat.min_le_left ..))) happrox
  exact ⟨b, hb, by simpa using hd n⟩

end Iris.Hyperspace
