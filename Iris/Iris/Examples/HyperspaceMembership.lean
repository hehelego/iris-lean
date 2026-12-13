/- Internal hyperspace membership shared by the process examples. -/
module

public import Iris.Algebra.Hyperspace
public import Iris.BI.InternalEq
public import Iris.BI.Sbi

import Iris.BI.SbiUnfold

@[expose] public section

namespace Iris.Examples.FirstOrderProcesses

scoped notation:50 x " ∈{" n "} " s:51 => Hyperspace.mem x s n

end Iris.Examples.FirstOrderProcesses

namespace Iris.Examples.HyperspaceMembership

open Iris BI OFE COFE
open scoped Iris.Examples.FirstOrderProcesses

def internalMem [OFE A] (a : A) (s : Hyperspace A) : SiProp where
  holds := Hyperspace.mem a s
  closed := flip Hyperspace.mem_antitone

@[simp] theorem internalMem_holds [OFE A] {a : A} {s : Hyperspace A} {n : Nat} :
    (internalMem a s).holds n ↔ Hyperspace.mem a s n := .rfl

instance internalMem_ne2 [OFE A] : NonExpansive₂ (internalMem (A := A)) where
  ne n a b hab s t hst m hle := by
    simp [internalMem_holds]
    induction s, t using Completion.ind₂ with
    | mk s t =>
      simp only [Hyperspace.mem_mk]
      replace hst := Completion.dist_mk.mp hst m hle
      replace hab := hab.le hle
      constructor
      · rintro ⟨x, hx, hax⟩
        obtain ⟨y, hy, hxy⟩ := Agree.exists_mem_of_dist hst hx
        obtain hby := hab.symm.trans (hax.trans hxy)
        exact ⟨y, hy, hby⟩
      · rintro ⟨y, hy, hby⟩
        obtain ⟨x, hx, hyx⟩ := Agree.exists_mem_of_dist hst.symm hy
        obtain hax := hab.trans (hby.trans hyx)
        exact ⟨x, hx, hax⟩

def internalMem' [Sbi PROP] [OFE A] (a : A) (s : Hyperspace A) : PROP
  := siPure (internalMem a s)

instance internalMem'_persistent [Sbi PROP] [OFE A] (a : A) (s : Hyperspace A) :
    Persistent (internalMem' (PROP := PROP) a s) := by
  unfold internalMem'
  infer_instance

instance internalMem'_absorbing [Sbi PROP] [OFE A] (a : A) (s : Hyperspace A) :
    Absorbing (internalMem' (PROP := PROP) a s) := by
  unfold internalMem'
  infer_instance

instance internalMem'_ne2 [Sbi PROP] [OFE A]
  : NonExpansive₂ (internalMem' (A := A) (PROP := PROP)) where
  ne _ _ _ h₁ _ _ h₂ := Sbi.siPure_ne.ne (internalMem_ne2.ne h₁ h₂)

/-- y ∈ₙ map f s ↔ ∃ x ∈ₙ s ∧ y ≡ₙ f x  -/
theorem Hyperspace.mem_map [OFE A] [OFE B] {f : A -n> B} {s : Hyperspace A} {n : Nat} {y : B} :
  y ∈{n} Hyperspace.map f s → ∃ x, x ∈{n} s ∧ y ≡{n}≡ f x := by
    intro H
    induction s using Completion.ind with
    | mk s =>
      simp [Hyperspace.map_mk, Hyperspace.mem_mk, Hyperspace.agreeHom] at *
      obtain ⟨ b, Hmem, Hby ⟩ := H
      generalize s.chain n = a at *
      induction a using Agree.ind with
      | mk ag =>
        simp at Hmem
        obtain ⟨a, Hmem, rfl⟩ := Hmem
        exists a
        constructor
        · exists a
        · assumption

/-- x ∈ₙ s → f x ∈ₙ map f s -/
theorem Hyperspace.map_mem [OFE A] [OFE B] {f : A -n> B} {s : Hyperspace A} {n : Nat} {x : A} :
  x ∈{n} s → f x ∈{n} Hyperspace.map f s := by
    intro H
    induction s using Completion.ind with
    | mk s =>
      simp [Hyperspace.map_mk, Hyperspace.mem_mk, Hyperspace.agreeHom] at *
      obtain ⟨ b, Hmem, Hby ⟩ := H
      generalize s.chain n = a at *
      induction a using Agree.ind with
      | mk ag =>
        exists f b
        simp [Agree.map_mk, Agree.mem_mk]
        constructor
        · exists b
        · apply f.ne.ne
          assumption

-- TODO: place this lemma into Chain.lean
theorem completion_of_chain_dist [OFE A] {s t : Chain A} {n : Nat} :
  Completion.mk s ≡{n}≡ Completion.mk t ↔ s n ≡{n}≡ t n := by
    constructor
    · intro h
      exact h n (Nat.le_refl _)
    · intro h m hm
      calc
        s m ≡{m}≡ s n := (s.cauchy hm).symm
        _ ≡{m}≡ t n := h.le hm
        _ ≡{m}≡ t m := t.cauchy hm

/-- s ≡ₙ t ↔ (∀ x ∈ s, ∃ y ∈ t, x ≡ₙ y) ∧ (∀ y ∈ t, ∃ x ∈ s, x ≡ₙ y) -/
theorem Hyperspace.dist_iff_mem2 [OFE A] {s t : Hyperspace A} {n : Nat} :
    s ≡{n}≡ t ↔
      (∀ x, x ∈{n} s → ∃ y, y ∈{n} t ∧ x ≡{n}≡ y) ∧
      (∀ y, y ∈{n} t → ∃ x, x ∈{n} s ∧ x ≡{n}≡ y) := by
  induction s, t using Completion.ind₂ with
  | mk s t =>
    rw [completion_of_chain_dist]
    simp only [Hyperspace.mem_mk]
    generalize s n = sn
    generalize t n = tn
    constructor
    · intro h
      constructor
      · rintro x ⟨a, ha, hxa⟩
        obtain ⟨b, hb, hab⟩ := Agree.exists_mem_of_dist h ha
        exact ⟨b, ⟨b, hb, .rfl⟩, hxa.trans hab⟩
      · rintro y ⟨b, hb, hyb⟩
        obtain ⟨a, ha, hba⟩ := Agree.exists_mem_of_dist h.symm hb
        exact ⟨a, ⟨a, ha, .rfl⟩, (hyb.trans hba).symm⟩
    · intro ⟨hst, hts⟩
      induction sn, tn using Agree.ind₂ with
      | _ a b =>
        simp only [Agree.mem_mk] at hst hts
        constructor
        · intro x hx
          obtain ⟨y, ⟨z, hz, hyz⟩, hxy⟩ := hst x ⟨x, hx, .rfl⟩
          exact ⟨z, hz, hxy.trans hyz⟩
        · intro y hy
          obtain ⟨x, ⟨z, hz, hxz⟩, hxy⟩ := hts y ⟨y, hy, .rfl⟩
          exact ⟨z, hz, hxz.symm.trans hxy⟩

macro_rules
  | `(iprop($x ∈%$tk $s)) => ``($(wrapIprop tk ``internalMem') $x $s)

theorem mem_mapI [Sbi PROP] [OFE A] [OFE B] {f : A -n> B} {s : Hyperspace A} {y : B} :
    y ∈ Hyperspace.map f s ⊢@{PROP} ∃ x, x ∈ s ∗ y ≡ f x := by
  simp only [internalMem']
  sbi_unfold
  exact fun _ => Hyperspace.mem_map

theorem map_memI [Sbi PROP] [OFE A] [OFE B] {f : A -n> B} {s : Hyperspace A} {x : A} :
    x ∈ s ⊢@{PROP} f x ∈ Hyperspace.map f s := by
  simp only [internalMem']
  sbi_unfold
  exact fun _ => Hyperspace.map_mem

theorem dist_iff_mem2I [Sbi PROP] [OFE A] {s t : Hyperspace A} :
    s ≡ t ⊣⊢@{PROP} (∀ x, x ∈ s → ∃ y, y ∈ t ∧ x ≡ y) ∧ (∀ y, y ∈ t → ∃ x, x ∈ s ∧ x ≡ y) := by
  simp only [internalMem']
  sbi_unfold
  intro n
  constructor
  · intro h
    exact ⟨fun x _ hm hx => (Hyperspace.dist_iff_mem2.mp (h.le hm)).1 x hx,
      fun y _ hm hy => (Hyperspace.dist_iff_mem2.mp (h.le hm)).2 y hy⟩
  · rintro ⟨hst, hts⟩
    exact Hyperspace.dist_iff_mem2.mpr ⟨fun x => hst x n .refl, fun y => hts y n .refl⟩

end Iris.Examples.HyperspaceMembership
