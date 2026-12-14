/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Examples.CountableProcessChoice

@[expose] public section

namespace Iris.Examples.BinaryStreamHyperspace

open OFE COFE FirstOrderProcesses.CountableChoice

/-- A binary stream, with its own OFE instance for prefix agreement. -/
@[ext] structure Stream where
  bit : Nat → Bool

instance : OFE Stream where
  Dist n f g := ∀ i < n, f.bit i = g.bit i
  dist_eqv := ⟨fun _ _ _ => rfl, fun h i hi => (h i hi).symm,
    fun hfg hgh i hi => (hfg i hi).trans (hgh i hi)⟩
  eq_dist' := ⟨fun h _ => h ▸ (fun _ _ => rfl), fun h => by
    ext i
    exact h (i + 1) i (Nat.lt_succ_self i)⟩
  dist_lt h hmn i hi := h i (Nat.lt_trans hi hmn)

theorem dist_iff (n : Nat) (f g : Stream) :
    f ≡{n}≡ g ↔ ∀ i < n, f.bit i = g.bit i := Iff.rfl

/-- Bit `i` has stabilized by stage `i + 1` of a Cauchy chain. -/
instance : IsCOFE Stream where
  compl c := ⟨fun i => (c (i + 1)).bit i⟩
  conv_compl {n c} := by
    intro i hi
    exact (c.cauchy (Nat.succ_le_of_lt hi) i (Nat.lt_succ_self i)).symm

/-- The stream `0^ω`. -/
def zeros : Stream := ⟨fun _ => false⟩

/-- The stream `0^n 1^ω`. -/
def zerosThenOnes (n : Nat) : Stream := ⟨fun i => decide (n ≤ i)⟩

theorem zerosThenOnes_converges (n : Nat) : zerosThenOnes n ≡{n}≡ zeros := by
  intro i hi
  simp [zerosThenOnes, zeros, Nat.not_le.mpr hi]

theorem zerosThenOnes_ne_zeros (n : Nat) : zerosThenOnes n ≠ zeros := by
  intro h
  have hn := congrArg (fun s : Stream => s.bit n) h
  simp [zerosThenOnes, zeros] at hn

/-- At stage `n`, the stream `0^n 1^ω` agrees with the limit on the first `n` bits. -/
def zeroPrefixChain : Chain Stream where
  chain := zerosThenOnes
  cauchy h := ((zerosThenOnes_converges _).le h).trans (zerosThenOnes_converges _).symm

theorem zeroPrefixChain_limit : compl zeroPrefixChain = zeros :=
  eq_dist_2 fun n => conv_compl.trans (zerosThenOnes_converges n)

/-- The hyperspace obtained by completing the finite approximations to this family. -/
def hyperspace : Hyperspace Stream :=
  convergentChoice zerosThenOnes zeros zerosThenOnes_converges

theorem mem_hyperspace (s : Stream) :
    s ∈ hyperspace ↔ s = zeros ∨ ∃ n, s = zerosThenOnes n :=
  mem_convergentChoice zerosThenOnes zeros zerosThenOnes_converges s

theorem zeros_mem : zeros ∈ hyperspace := (mem_hyperspace zeros).2 (.inl rfl)

theorem zerosThenOnes_mem (n : Nat) : zerosThenOnes n ∈ hyperspace :=
  (mem_hyperspace _).2 (.inr ⟨n, rfl⟩)

theorem ones_mem : (⟨fun _ => true⟩ : Stream) ∈ hyperspace :=
  zerosThenOnes_mem 0

/-- The stream `1010…` cannot be obtained by switching from zeros to ones once. -/
theorem alternating_not_mem : (⟨fun i => decide (i % 2 = 0)⟩ : Stream) ∉ hyperspace := by
  intro h
  rcases (mem_hyperspace _).1 h with h | ⟨n, h⟩
  · have h₀ := congrArg (fun s : Stream => s.bit 0) h
    simp [zeros] at h₀
  · cases n with
    | zero =>
      have h₁ := congrArg (fun s : Stream => s.bit 1) h
      simp [zerosThenOnes] at h₁
    | succ n =>
      have h₀ := congrArg (fun s : Stream => s.bit 0) h
      simp [zerosThenOnes] at h₀

end Iris.Examples.BinaryStreamHyperspace
