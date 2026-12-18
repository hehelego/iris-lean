/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.Hyperspace
public import Iris.BI.InternalEq
public import Iris.BI.Sbi

import Iris.BI.SbiUnfold

public section

/-!
# Hyperspace extensions

Step-indexed and internal membership, monadic bind, an adjoining empty element,
and compactness lemmas for extracting coherent witnesses.
-/

namespace Iris.Hyperspace

open BI OFE COFE

/-! ## Internal membership -/

scoped notation:50 x " ∈{" n "} " s:51 => Hyperspace.mem x s n

@[expose] def internalMem [OFE A] (a : A) (s : Hyperspace A) : SiProp where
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

@[expose] def internalMem' [Sbi PROP] [OFE A] (a : A) (s : Hyperspace A) : PROP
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
theorem mem_map [OFE A] [OFE B] {f : A -n> B} {s : Hyperspace A} {n : Nat} {y : B} :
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
theorem map_mem [OFE A] [OFE B] {f : A -n> B} {s : Hyperspace A} {n : Nat} {x : A} :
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
private theorem completion_of_chain_dist [OFE A] {s t : Chain A} {n : Nat} :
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
theorem dist_iff_mem2 [OFE A] {s t : Hyperspace A} {n : Nat} :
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

/-! ## Bind -/

section Bind

variable {A B C : Type _} [OFE A] [OFE B] [OFE C]

private noncomputable def rep (s : Agree A) : Agree.Raw A :=
  Classical.choose (Quotient.exists_rep s)

omit [OFE A] in
private theorem mk_rep (s : Agree A) : Agree.mk (rep s) = s :=
  Classical.choose_spec (Quotient.exists_rep s)

private theorem memN_at (s : Hyperspace A) (a : A) (m n : Nat) (hmn : m ≤ n) :
    Hyperspace.mem a s m ↔ ∃ x ∈ (rep (s.out n)).car, a ≡{m}≡ x := by
  have he : s.out m ≡{m}≡ Agree.mk (rep (s.out n)) := by
    rw [mk_rep]
    exact ((s.out).cauchy hmn).symm
  have hmem : Hyperspace.mem a s m ↔ ∃ b ∈ s.out m, a ≡{m}≡ b := by
    conv => lhs; rw [← Completion.mk_out s]
    exact Hyperspace.mem_mk ..
  rw [hmem]
  constructor
  · rintro ⟨b, hb, hab⟩
    obtain ⟨x, hx, hbx⟩ := Agree.exists_mem_of_dist he hb
    exact ⟨x, Agree.mem_mk.mp hx, hab.trans hbx⟩
  · rintro ⟨x, hx, hax⟩
    obtain ⟨b, hb, hxb⟩ := Agree.exists_mem_of_dist he.symm (Agree.mem_mk.mpr hx)
    exact ⟨b, hb, hax.trans hxb⟩

private theorem dist_iff_memAt {s t : Hyperspace A} :
    s ≡{n}≡ t ↔ ∀ a, mem a s n ↔ mem a t n :=
  ⟨fun h a => (Hyperspace.internalMem_ne2.ne (.rfl : a ≡{n}≡ a) h)
      (Nat.le_refl n),
    fun h => Hyperspace.dist_iff_mem2.mpr
      ⟨fun a ha => ⟨a, (h a).mp ha, .rfl⟩, fun a ha => ⟨a, (h a).mpr ha, .rfl⟩⟩⟩

private def unionImages (f : A -n> Hyperspace B) (seed : Hyperspace B) :
    List A → Hyperspace B
  | [] => seed
  | a :: xs => f a ∪ unionImages f seed xs

private theorem mem_unionImages (f : A -n> Hyperspace B) (seed : Hyperspace B)
    (xs : List A) (b : B) (n : Nat) :
    mem b (unionImages f seed xs) n ↔ mem b seed n ∨ ∃ a ∈ xs, mem b (f a) n := by
  induction xs with
  | nil => simp [unionImages]
  | cons a xs ih =>
    simp only [unionImages, mem_union_iff, ih, List.mem_cons, or_and_right, exists_or,
      exists_eq_left]
    exact ⟨fun h => h.elim (fun h => .inr (.inl h))
      (fun h => h.elim .inl (fun h => .inr (.inr h))),
      fun h => h.elim (fun h => .inr (.inl h)) (fun h => h.elim .inl (fun h => .inr (.inr h)))⟩

private def bindApprox (f : A -n> Hyperspace B) (r : Agree.Raw A) : Hyperspace B :=
  match h : r.car with
  | [] => False.elim (r.not_nil h)
  | a :: xs => unionImages f (f a) xs

private theorem mem_bindApprox (f : A -n> Hyperspace B) (r : Agree.Raw A) (b : B) (n : Nat) :
    mem b (bindApprox f r) n ↔ ∃ a ∈ r.car, mem b (f a) n := by
  obtain ⟨car, hne⟩ := r
  obtain ⟨a, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp [bindApprox, mem_unionImages, List.mem_cons, or_and_right, exists_or]

private theorem mem_bindStage (s : Hyperspace A) (f : A -n> Hyperspace B)
    (b : B) (hmn : m ≤ n) :
    mem b (bindApprox f (rep (s.out n))) m ↔ ∃ a, mem a s m ∧ mem b (f a) m := by
  rw [mem_bindApprox]
  constructor
  · rintro ⟨a, ha, hb⟩
    exact ⟨a, (memN_at s a m n hmn).mpr ⟨a, ha, .rfl⟩, hb⟩
  · rintro ⟨a, ha, hb⟩
    obtain ⟨x, hx, hax⟩ := (memN_at s a m n hmn).mp ha
    exact ⟨x, hx, (dist_iff_memAt.mp (f.ne.ne hax) b).mp hb⟩

private noncomputable def bindChain (s : Hyperspace A) (f : A -n> Hyperspace B) :
    Chain (Hyperspace B) where
  chain n := bindApprox f (rep (s.out n))
  cauchy hmn := dist_iff_memAt.mpr fun b =>
    (mem_bindStage s f b hmn).trans (mem_bindStage s f b (Nat.le_refl _)).symm

/-- Kleisli extension for nonempty hyperspaces and non-expansive functions. -/
noncomputable def bind (s : Hyperspace A) (f : A -n> Hyperspace B) : Hyperspace B :=
  compl (bindChain s f)

@[simp] theorem mem_bind (s : Hyperspace A) (f : A -n> Hyperspace B) (b : B) (n : Nat) :
    mem b (bind s f) n ↔ ∃ a, mem a s n ∧ mem b (f a) n :=
  (dist_iff_memAt.mp (conv_compl (c := bindChain s f)) b).trans
    (mem_bindStage s f b (Nat.le_refl n))

theorem bind_dist {s t : Hyperspace A} {f g : A -n> Hyperspace B}
    (hs : s ≡{n}≡ t) (hf : f ≡{n}≡ g) : bind s f ≡{n}≡ bind t g :=
  dist_iff_memAt.mpr fun b => by
    simp only [mem_bind, dist_iff_memAt.mp hs, dist_iff_memAt.mp (hf _)]

/-- The hyperspace monad unit as a non-expansive map. -/
@[expose] def singletonHom : A -n> Hyperspace A := ⟨singleton, inferInstance⟩

@[expose] noncomputable def bindHom (f : A -n> Hyperspace B) : Hyperspace A -n> Hyperspace B :=
  ⟨fun s => bind s f, ⟨fun {_ _ _} h => bind_dist h (fun _ => .rfl)⟩⟩

/-- Left identity for hyperspace bind. -/
@[simp] theorem bind_singleton (a : A) (f : A -n> Hyperspace B) :
    bind (singleton a) f = f a := by
  apply eq_dist_2
  intro n
  apply dist_iff_memAt.mpr
  intro b
  simp only [mem_bind, singleton_mk, mem_mk, Chain.const_apply, mem_toAgree, exists_eq_left]
  exact ⟨fun ⟨x, hx, hb⟩ => (dist_iff_memAt.mp (f.ne.ne hx) b).mp hb,
    fun hb => ⟨a, .rfl, hb⟩⟩

/-- Right identity for hyperspace bind. Binding with the unit returns the original hyperspace. -/
@[simp] theorem bind_singletonHom (s : Hyperspace A) : bind s singletonHom = s := by
  apply eq_dist_2
  intro n
  apply dist_iff_memAt.mpr
  intro b
  simp only [mem_bind, singletonHom, singleton_mk, mem_mk, Chain.const_apply,
    mem_toAgree, exists_eq_left]
  exact ⟨fun ⟨a, ha, hba⟩ =>
    (Hyperspace.internalMem_ne2.ne hba (.rfl : s ≡{n}≡ s)
      (Nat.le_refl n)).mpr ha, fun hb => ⟨b, hb, .rfl⟩⟩

/-- Associativity of hyperspace bind. -/
theorem bind_assoc (s : Hyperspace A) (f : A -n> Hyperspace B) (g : B -n> Hyperspace C) :
    bind (bind s f) g = bind s ((bindHom g).comp f) := by
  apply eq_dist_2
  intro n
  apply dist_iff_memAt.mpr
  intro c
  simp only [mem_bind, Hom.comp_apply, bindHom]
  exact ⟨fun ⟨b, ⟨a, ha, hb⟩, hc⟩ => ⟨a, ha, b, hb, hc⟩,
    fun ⟨a, ha, b, hb, hc⟩ => ⟨b, ⟨a, ha, hb⟩, hc⟩⟩

theorem bind_union (s t : Hyperspace A) (f : A -n> Hyperspace B) :
    bind (s ∪ t) f = bind s f ∪ bind t f := by
  apply eq_dist_2
  intro n
  apply dist_iff_memAt.mpr
  intro b
  simp [or_and_right, exists_or]

end Bind

/-! ## Possibly empty hyperspaces -/

/-- A hyperspace with an empty element adjoined as a separate OFE component. -/
abbrev WithEmpty (A : Type _) [OFE A] := Option (Hyperspace A)

namespace WithEmpty

variable {A B C : Type _} [OFE A] [OFE B] [OFE C]

@[expose] def single (a : A) : WithEmpty A := some (Hyperspace.singleton a)

@[expose] def union : WithEmpty A → WithEmpty A → WithEmpty A
  | none, t => t
  | s, none => s
  | some s, some t => some (s ∪ t)

/-- Build a possibly empty hyperspace from the entries of a list. -/
@[expose] def fromList : List A → WithEmpty A
  | [] => none
  | x :: xs => union (single x) (fromList xs)

@[expose] noncomputable def memN (a : A) (s : WithEmpty A) (n : Nat) : Prop :=
  match s with
  | none => False
  | some s => Hyperspace.mem a s n

@[expose] noncomputable def mem (a : A) (s : WithEmpty A) : Prop := ∀ n, memN a s n

@[simp] theorem memN_none (a : A) (n : Nat) : ¬ memN a none n := id

@[simp] theorem mem_none (a : A) : ¬ mem a none := fun h => h 0

@[simp] theorem memN_single (a b : A) (n : Nat) : memN a (single b) n ↔ a ≡{n}≡ b := by
  simp [memN, single, mem_toAgree]

@[simp] theorem mem_single (a b : A) : mem a (single b) ↔ a = b :=
  Hyperspace.mem_singleton a b

@[simp] theorem memN_union (a : A) (s t : WithEmpty A) (n : Nat) :
    memN a (union s t) n ↔ memN a s n ∨ memN a t n := by
  cases s <;> cases t <;> simp [union, memN]

@[simp] theorem mem_union (a : A) (s t : WithEmpty A) :
    mem a (union s t) ↔ mem a s ∨ mem a t := by
  cases s <;> cases t <;> simp [union, mem_none]
  exact Hyperspace.mem_union ..

theorem mem_fromList (a : A) (l : List A) :
    mem a (fromList l) ↔ a ∈ l := by
  induction l with
  | nil => simp [fromList]
  | cons _ _ ih => simp [fromList, ih]

theorem memN_congr {a b : A} {s t : WithEmpty A} (h : a ≡{n}≡ b) (hs : s ≡{n}≡ t) :
    memN a s n ↔ memN b t n := by
  cases s <;> cases t
  · exact Iff.rfl
  · cases hs
  · cases hs
  · exact (internalMem_ne2.ne h hs) (Nat.le_refl n)

private theorem exists_memN (s : Hyperspace A) (n : Nat) :
    ∃ a : A, Hyperspace.mem a s n := by
  induction s using Completion.ind with
  | mk c =>
    simp only [Hyperspace.mem_mk]
    generalize c n = a
    induction a using Agree.ind with
    | mk r =>
      obtain ⟨a, ha⟩ := r.mem
      exact ⟨a, a, Agree.mem_mk.mpr ha, .rfl⟩

/-- Equality of possibly empty hyperspaces at one index is mutual inclusion at that index. -/
theorem dist_iff_memN {s t : WithEmpty A} :
    s ≡{n}≡ t ↔ ∀ a, memN a s n ↔ memN a t n := by
  constructor
  · intro h a
    exact memN_congr .rfl h
  · intro h
    cases s with
    | none =>
      cases t with
      | none => exact .rfl
      | some t =>
        obtain ⟨a, ha⟩ := exists_memN t n
        exact ((h a).mpr ha).elim
    | some s =>
      cases t with
      | none =>
        obtain ⟨a, ha⟩ := exists_memN s n
        exact ((h a).mp ha).elim
      | some t =>
        exact Hyperspace.dist_iff_mem2.mpr
          ⟨fun a ha => ⟨a, (h a).mp ha, .rfl⟩, fun a ha => ⟨a, (h a).mpr ha, .rfl⟩⟩

theorem union_dist {s s' t t' : WithEmpty A} (hs : s ≡{n}≡ s') (ht : t ≡{n}≡ t') :
    union s t ≡{n}≡ union s' t' :=
  dist_iff_memN.mpr fun a => by
    simp only [memN_union, dist_iff_memN.mp hs a, dist_iff_memN.mp ht a]

private def projectList : List (Option B) → WithEmpty B
  | [] => none
  | none :: xs => projectList xs
  | some b :: xs => union (single b) (projectList xs)

private theorem memN_projectList (xs : List (Option B)) (b : B) (n : Nat) :
    memN b (projectList xs) n ↔ ∃ a ∈ xs, some b ≡{n}≡ a := by
  induction xs with
  | nil => simp [projectList]
  | cons a xs ih =>
    cases a <;> simp [projectList, ih, List.mem_cons, or_and_right, exists_or]

private theorem memN_projectStage (s : Hyperspace (Option B)) (b : B) (hmn : m ≤ n) :
    memN b (projectList (rep (s.out n)).car) m ↔ Hyperspace.mem (some b) s m := by
  rw [memN_projectList, memN_at s (some b) m n hmn]

private noncomputable def projectChain (s : Hyperspace (Option B)) : Chain (WithEmpty B) where
  chain n := projectList (rep (s.out n)).car
  cauchy hmn := dist_iff_memN.mpr fun b =>
    (memN_projectStage s b hmn).trans (memN_projectStage s b (Nat.le_refl _)).symm

/-- Keep the successful alternatives, yielding the empty hyperspace if there are none. -/
noncomputable def projectSome (s : Hyperspace (Option B)) : WithEmpty B :=
  compl (projectChain s)

@[simp] theorem memN_projectSome (s : Hyperspace (Option B)) (b : B) (n : Nat) :
    memN b (projectSome s) n ↔ Hyperspace.mem (some b) s n :=
  (dist_iff_memN.mp (conv_compl (c := projectChain s)) b).trans
    (memN_projectStage s b (Nat.le_refl n))

private abbrev someHom : B -n> Option B := ⟨Option.some, Option.some.ne⟩

private noncomputable def liftHead : WithEmpty B -n> Hyperspace (Option B) :=
  ⟨fun s => match s with
    | some s => Hyperspace.map someHom s
    | none => Hyperspace.singleton none,
    ⟨by
      intro n x y h
      cases x <;> cases y
      · exact .rfl
      · cases h
      · cases h
      · exact (Hyperspace.map someHom).ne.ne h⟩⟩

private theorem memN_liftHead (s : WithEmpty B) (b : B) (n : Nat) :
    Hyperspace.mem (some b) (liftHead s) n ↔ memN b s n := by
  cases s with
  | none => simp [liftHead, mem_toAgree]
  | some s =>
    change Hyperspace.mem (some b) (Hyperspace.map someHom s) n ↔ Hyperspace.mem b s n
    constructor
    · intro h
      obtain ⟨a, ha, hba⟩ := Hyperspace.mem_map h
      simp [some_dist_some] at hba
      exact (internalMem_ne2.ne hba .rfl (Nat.le_refl _)).mpr ha
    · exact Hyperspace.map_mem (f := someHom)

/-- Sequence the outer option, bind the hyperspace, then keep the successful alternatives. -/
noncomputable def bind (s : WithEmpty A) (f : A -n> WithEmpty B) : WithEmpty B :=
  Option.bind s fun s => projectSome (Hyperspace.bind s (liftHead.comp f))

@[simp] theorem memN_bind (s : WithEmpty A) (f : A -n> WithEmpty B) (b : B) (n : Nat) :
    memN b (bind s f) n ↔ ∃ a, memN a s n ∧ memN b (f a) n := by
  cases s with
  | none => simp [bind]
  | some s =>
    change memN b (projectSome (Hyperspace.bind s (liftHead.comp f))) n ↔ _
    simp only [memN_projectSome, Hyperspace.mem_bind, Hom.comp_apply, memN_liftHead]
    rfl

theorem bind_dist {s t : WithEmpty A} {f g : A -n> WithEmpty B}
    (hs : s ≡{n}≡ t) (hf : f ≡{n}≡ g) : bind s f ≡{n}≡ bind t g :=
  dist_iff_memN.mpr fun b => by
    simp only [memN_bind, dist_iff_memN.mp hs, dist_iff_memN.mp (hf _)]

@[expose] def singleHom : A -n> WithEmpty A :=
  ⟨single, ⟨fun {_ _ _} h => Hyperspace.singleton_ne.ne h⟩⟩

@[expose] noncomputable def bindHom (f : A -n> WithEmpty B) : WithEmpty A -n> WithEmpty B :=
  ⟨fun s => bind s f, ⟨fun {_ _ _} h => bind_dist h fun _ => .rfl⟩⟩

@[simp] theorem bind_none (f : A -n> WithEmpty B) : bind none f = none := by simp [bind]

@[simp] theorem bind_single (a : A) (f : A -n> WithEmpty B) : bind (single a) f = f a := by
  apply eq_dist_2
  intro n
  apply dist_iff_memN.mpr
  intro b
  simp only [memN_bind, memN_single]
  exact ⟨fun ⟨x, hx, hb⟩ => (memN_congr .rfl (f.ne.ne hx)).mp hb, fun h => ⟨a, .rfl, h⟩⟩

@[simp] theorem bind_singleHom (s : WithEmpty A) : bind s singleHom = s := by
  apply eq_dist_2
  intro n
  apply dist_iff_memN.mpr
  intro a
  simp only [memN_bind, singleHom, memN_single]
  exact ⟨fun ⟨x, hx, he⟩ => (memN_congr he .rfl).mpr hx, fun ha => ⟨a, ha, .rfl⟩⟩

theorem bind_assoc (s : WithEmpty A) (f : A -n> WithEmpty B) (g : B -n> WithEmpty C) :
    bind (bind s f) g = bind s ((bindHom g).comp f) := by
  apply eq_dist_2
  intro n
  apply dist_iff_memN.mpr
  intro c
  simp only [memN_bind, Hom.comp_apply, bindHom]
  exact ⟨fun ⟨b, ⟨a, ha, hb⟩, hc⟩ => ⟨a, ha, b, hb, hc⟩,
    fun ⟨a, ha, b, hb, hc⟩ => ⟨b, ⟨a, ha, hb⟩, hc⟩⟩

theorem bind_union (s t : WithEmpty A) (f : A -n> WithEmpty B) :
    bind (union s t) f = union (bind s f) (bind t f) := by
  apply eq_dist_2
  intro n
  apply dist_iff_memN.mpr
  intro b
  simp [or_and_right, exists_or]

theorem map_fromList (f : A -n> B) (l : List A) :
    optionMap (Hyperspace.map f) (fromList l) = fromList (l.map f) := by
  have map_eq_bind (s : WithEmpty A) :
      optionMap (Hyperspace.map f) s = bind s (singleHom.comp f) := by
    cases s with
    | none => simp [optionMap]
    | some s =>
      apply eq_dist_2
      intro n
      apply dist_iff_memN.mpr
      intro b
      simp only [memN_bind, Hom.comp_apply, singleHom, memN_single]
      change Hyperspace.mem b (Hyperspace.map f s) n ↔
        ∃ a, Hyperspace.mem a s n ∧ b ≡{n}≡ f a
      refine ⟨Hyperspace.mem_map, ?_⟩
      rintro ⟨a, ha, hab⟩
      have hm : memN (f a) (some (Hyperspace.map f s)) n := Hyperspace.map_mem ha
      exact (memN_congr hab .rfl).mpr hm
  rw [map_eq_bind]
  induction l with
  | nil => simp [fromList]
  | cons a l ih =>
    simp only [fromList, WithEmpty.bind_union, WithEmpty.bind_single, Hom.comp_apply, List.map_cons, ih]
    rfl

/-- Possibly empty hyperspaces generated by finitely many members. -/
inductive Finite : WithEmpty A → Prop
  | empty : Finite none
  | singleton (a : A) : Finite (single a)
  | union : Finite s → Finite t → Finite (union s t)

theorem finite_fromList (l : List A) : Finite (fromList l) := by
  induction l with
  | nil => exact .empty
  | cons a _ ih => exact .union (.singleton a) ih

theorem Finite.bind {s : WithEmpty A} (hs : Finite s) (f : A -n> WithEmpty B)
    (hf : ∀ a, mem a s → Finite (f a)) : Finite (bind s f) := by
  induction hs with
  | empty => exact .empty
  | singleton a =>
    rw [bind_single]
    exact hf a ((mem_single ..).mpr rfl)
  | @union s t _ _ ih ih' =>
    rw [bind_union]
    exact .union (ih fun a ha => hf a ((mem_union ..).mpr (Or.inl ha)))
      (ih' fun a ha => hf a ((mem_union ..).mpr (Or.inr ha)))

theorem Finite.mem_bind {s : WithEmpty A} (hs : Finite s) (f : A -n> WithEmpty B) (b : B) :
    mem b (WithEmpty.bind s f) ↔ ∃ a, mem a s ∧ mem b (f a) := by
  induction hs with
  | empty => simp
  | singleton a => simp
  | union _ _ ih ih' => simp [bind_union, ih, ih', or_and_right, exists_or]

theorem Finite.memN_iff {s : WithEmpty A} (hs : Finite s) (a : A) (n : Nat) :
    memN a s n ↔ ∃ b, mem b s ∧ a ≡{n}≡ b := by
  induction hs with
  | empty => simp
  | singleton b => simp
  | union _ _ ih ih' => simp [ih, ih', or_and_right, exists_or]

theorem eq_of_mem_iff {s t : WithEmpty A} (hs : Finite s) (ht : Finite t)
    (h : ∀ a, mem a s ↔ mem a t) : s = t := by
  apply eq_dist_2
  intro n
  apply dist_iff_memN.mpr
  intro a
  simp only [hs.memN_iff, ht.memN_iff, h]

/-- Finite hyperspaces agree at an index if their members match at that index in both directions. -/
theorem dist_of_mem_match {n} {s t : WithEmpty A} (hs : Finite s) (ht : Finite t)
    (hl : ∀ a, mem a s → ∃ b, mem b t ∧ a ≡{n}≡ b)
    (hr : ∀ b, mem b t → ∃ a, mem a s ∧ a ≡{n}≡ b) : s ≡{n}≡ t := by
  apply dist_iff_memN.mpr
  intro e
  rw [hs.memN_iff, ht.memN_iff]
  constructor
  · rintro ⟨a, ha, hea⟩
    obtain ⟨b, hb, hab⟩ := hl a ha
    exact ⟨b, hb, hea.trans hab⟩
  · rintro ⟨b, hb, heb⟩
    obtain ⟨a, ha, hab⟩ := hr b hb
    exact ⟨a, ha, heb.trans hab.symm⟩

theorem Finite.list {s : WithEmpty A} (hs : Finite s) : ∃ xs : List A, ∀ a, mem a s ↔ a ∈ xs := by
  induction hs with
  | empty => exact ⟨[], by simp⟩
  | singleton a => exact ⟨[a], by simp⟩
  | union _ _ ih ih' =>
    obtain ⟨xs, hx⟩ := ih
    obtain ⟨ys, hy⟩ := ih'
    exact ⟨xs ++ ys, by simp [hx, hy]⟩

end WithEmpty

/-! ## Compactness -/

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
