/- Hyperspace manadic bind. -/
module

public import Iris.Examples.HyperspaceMembership

@[expose] public section

namespace Iris.Examples.HyperspaceBind

open Iris OFE COFE
open HyperspaceMembership

/-- A hyperspace with an empty element adjoined as a separate OFE component. -/
abbrev Head (A : Type _) [OFE A] := Option (Hyperspace A)

variable {A B C : Type _} [OFE A] [OFE B] [OFE C]

def single (a : A) : Head A := some (Hyperspace.singleton a)

def union : Head A → Head A → Head A
  | none, t => t
  | s, none => s
  | some s, some t => some (s ∪ t)

noncomputable def memN (a : A) (s : Head A) (n : Nat) : Prop :=
  match s with
  | none => False
  | some s => Hyperspace.mem a s n

noncomputable def mem (a : A) (s : Head A) : Prop := ∀ n, memN a s n

@[simp] theorem memN_none (a : A) (n : Nat) : ¬ memN a none n := id

@[simp] theorem mem_none (a : A) : ¬ mem a none := fun h => h 0

@[simp] theorem memN_single (a b : A) (n : Nat) : memN a (single b) n ↔ a ≡{n}≡ b := by
  simp [memN, single, mem_toAgree]

@[simp] theorem mem_single (a b : A) : mem a (single b) ↔ a = b :=
  Hyperspace.mem_singleton a b

@[simp] theorem memN_union (a : A) (s t : Head A) (n : Nat) :
    memN a (union s t) n ↔ memN a s n ∨ memN a t n := by
  cases s <;> cases t <;> simp [union, memN]

@[simp] theorem mem_union (a : A) (s t : Head A) :
    mem a (union s t) ↔ mem a s ∨ mem a t := by
  cases s <;> cases t <;> simp [union, mem_none]
  exact Hyperspace.mem_union ..

theorem memN_congr {a b : A} {s t : Head A} (h : a ≡{n}≡ b) (hs : s ≡{n}≡ t) :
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
theorem dist_iff_memN {s t : Head A} :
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
        exact HyperspaceMembership.Hyperspace.dist_iff_mem2.mpr
          ⟨fun a ha => ⟨a, (h a).mp ha, .rfl⟩, fun a ha => ⟨a, (h a).mpr ha, .rfl⟩⟩

theorem union_dist {s s' t t' : Head A} (hs : s ≡{n}≡ s') (ht : t ≡{n}≡ t') :
    union s t ≡{n}≡ union s' t' :=
  dist_iff_memN.mpr fun a => by
    simp only [memN_union, dist_iff_memN.mp hs a, dist_iff_memN.mp ht a]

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

end Iris.Examples.HyperspaceBind

namespace Iris.Hyperspace

open OFE COFE Examples.HyperspaceBind

variable {A B C : Type _} [OFE A] [OFE B] [OFE C]

private theorem dist_iff_memAt {s t : Hyperspace A} :
    s ≡{n}≡ t ↔ ∀ a, mem a s n ↔ mem a t n :=
  ⟨fun h a => (Examples.HyperspaceMembership.internalMem_ne2.ne (.rfl : a ≡{n}≡ a) h)
      (Nat.le_refl n),
    fun h => Examples.HyperspaceMembership.Hyperspace.dist_iff_mem2.mpr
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
@[no_expose] noncomputable def bind (s : Hyperspace A) (f : A -n> Hyperspace B) : Hyperspace B :=
  compl (bindChain s f)

@[simp] theorem mem_bind (s : Hyperspace A) (f : A -n> Hyperspace B) (b : B) (n : Nat) :
    mem b (bind s f) n ↔ ∃ a, mem a s n ∧ mem b (f a) n :=
  (dist_iff_memAt.mp (conv_compl (c := bindChain s f)) b).trans
    (mem_bindStage s f b (Nat.le_refl n))

theorem bind_dist {s t : Hyperspace A} {f g : A -n> Hyperspace B}
    (hs : s ≡{n}≡ t) (hf : ∀ a, f a ≡{n}≡ g a) : bind s f ≡{n}≡ bind t g :=
  dist_iff_memAt.mpr fun b => by
    simp only [mem_bind, dist_iff_memAt.mp hs, dist_iff_memAt.mp (hf _)]

/-- The hyperspace monad unit as a non-expansive map. -/
def singletonHom : A -n> Hyperspace A := ⟨singleton, inferInstance⟩

noncomputable def bindHom (f : A -n> Hyperspace B) : Hyperspace A -n> Hyperspace B :=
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
    (Examples.HyperspaceMembership.internalMem_ne2.ne hba (.rfl : s ≡{n}≡ s)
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

end Iris.Hyperspace

namespace Iris.Examples.HyperspaceBind

open Iris OFE COFE HyperspaceMembership

variable {A B C : Type _} [OFE A] [OFE B] [OFE C]

private def projectList : List (Option B) → Head B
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

private noncomputable def projectChain (s : Hyperspace (Option B)) : Chain (Head B) where
  chain n := projectList (rep (s.out n)).car
  cauchy hmn := dist_iff_memN.mpr fun b =>
    (memN_projectStage s b hmn).trans (memN_projectStage s b (Nat.le_refl _)).symm

/-- Keep the successful alternatives, yielding an empty head if there are none. -/
@[no_expose] noncomputable def projectSome (s : Hyperspace (Option B)) : Head B :=
  compl (projectChain s)

@[simp] theorem memN_projectSome (s : Hyperspace (Option B)) (b : B) (n : Nat) :
    memN b (projectSome s) n ↔ Hyperspace.mem (some b) s n :=
  (dist_iff_memN.mp (conv_compl (c := projectChain s)) b).trans
    (memN_projectStage s b (Nat.le_refl n))

private abbrev someHom : B -n> Option B := ⟨Option.some, Option.some.ne⟩

private noncomputable def liftHead : Head B -n> Hyperspace (Option B) :=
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

private theorem memN_liftHead (s : Head B) (b : B) (n : Nat) :
    Hyperspace.mem (some b) (liftHead s) n ↔ memN b s n := by
  cases s with
  | none => simp [liftHead, mem_toAgree]
  | some s =>
    change Hyperspace.mem (some b) (Hyperspace.map someHom s) n ↔ Hyperspace.mem b s n
    constructor
    · intro h
      obtain ⟨a, ha, hba⟩ := HyperspaceMembership.Hyperspace.mem_map h
      simp [some_dist_some] at hba
      exact (internalMem_ne2.ne hba .rfl (Nat.le_refl _)).mpr ha
    · exact HyperspaceMembership.Hyperspace.map_mem (f := someHom)

/-- Sequence the outer option, bind the hyperspace, then keep the successful alternatives. -/
@[no_expose] noncomputable def bind (s : Head A) (f : A -n> Head B) : Head B :=
  s.bind fun s => projectSome (Hyperspace.bind s (liftHead.comp f))

@[simp] theorem memN_bind (s : Head A) (f : A -n> Head B) (b : B) (n : Nat) :
    memN b (bind s f) n ↔ ∃ a, memN a s n ∧ memN b (f a) n := by
  cases s with
  | none => simp [bind]
  | some s =>
    change memN b (projectSome (Hyperspace.bind s (liftHead.comp f))) n ↔ _
    simp only [memN_projectSome, Hyperspace.mem_bind, Hom.comp_apply, memN_liftHead]
    rfl

theorem bind_dist {s t : Head A} {f g : A -n> Head B}
    (hs : s ≡{n}≡ t) (hf : ∀ a, f a ≡{n}≡ g a) : bind s f ≡{n}≡ bind t g :=
  dist_iff_memN.mpr fun b => by
    simp only [memN_bind, dist_iff_memN.mp hs, dist_iff_memN.mp (hf _)]

def singleHom : A -n> Head A :=
  ⟨single, ⟨fun {_ _ _} h => Hyperspace.singleton_ne.ne h⟩⟩

noncomputable def bindHom (f : A -n> Head B) : Head A -n> Head B :=
  ⟨fun s => bind s f, ⟨fun {_ _ _} h => bind_dist h fun _ => .rfl⟩⟩

@[simp] theorem bind_none (f : A -n> Head B) : bind none f = none := by simp [bind]

@[simp] theorem bind_single (a : A) (f : A -n> Head B) : bind (single a) f = f a := by
  apply eq_dist_2
  intro n
  apply dist_iff_memN.mpr
  intro b
  simp only [memN_bind, memN_single]
  exact ⟨fun ⟨x, hx, hb⟩ => (memN_congr .rfl (f.ne.ne hx)).mp hb, fun h => ⟨a, .rfl, h⟩⟩

@[simp] theorem bind_singleHom (s : Head A) : bind s singleHom = s := by
  apply eq_dist_2
  intro n
  apply dist_iff_memN.mpr
  intro a
  simp only [memN_bind, singleHom, memN_single]
  exact ⟨fun ⟨x, hx, he⟩ => (memN_congr he .rfl).mpr hx, fun ha => ⟨a, ha, .rfl⟩⟩

theorem bind_assoc (s : Head A) (f : A -n> Head B) (g : B -n> Head C) :
    bind (bind s f) g = bind s ((bindHom g).comp f) := by
  apply eq_dist_2
  intro n
  apply dist_iff_memN.mpr
  intro c
  simp only [memN_bind, Hom.comp_apply, bindHom]
  exact ⟨fun ⟨b, ⟨a, ha, hb⟩, hc⟩ => ⟨a, ha, b, hb, hc⟩,
    fun ⟨a, ha, b, hb, hc⟩ => ⟨b, ⟨a, ha, hb⟩, hc⟩⟩

theorem bind_union (s t : Head A) (f : A -n> Head B) :
    bind (union s t) f = union (bind s f) (bind t f) := by
  apply eq_dist_2
  intro n
  apply dist_iff_memN.mpr
  intro b
  simp [or_and_right, exists_or]

/-- Heads generated by finitely many exact edges. -/
inductive Finite : Head A → Prop
  | empty : Finite none
  | singleton (a : A) : Finite (single a)
  | union : Finite s → Finite t → Finite (union s t)

theorem Finite.bind {s : Head A} (hs : Finite s) (f : A -n> Head B)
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

theorem Finite.mem_bind {s : Head A} (hs : Finite s) (f : A -n> Head B) (b : B) :
    mem b (HyperspaceBind.bind s f) ↔ ∃ a, mem a s ∧ mem b (f a) := by
  induction hs with
  | empty => simp
  | singleton a => simp
  | union _ _ ih ih' => simp [bind_union, ih, ih', or_and_right, exists_or]

theorem Finite.memN_iff {s : Head A} (hs : Finite s) (a : A) (n : Nat) :
    memN a s n ↔ ∃ b, mem b s ∧ a ≡{n}≡ b := by
  induction hs with
  | empty => simp
  | singleton b => simp
  | union _ _ ih ih' => simp [ih, ih', or_and_right, exists_or]

theorem Finite.list {s : Head A} (hs : Finite s) : ∃ xs : List A, ∀ a, mem a s ↔ a ∈ xs := by
  induction hs with
  | empty => exact ⟨[], by simp⟩
  | singleton a => exact ⟨[a], by simp⟩
  | union _ _ ih ih' =>
    obtain ⟨xs, hx⟩ := ih
    obtain ⟨ys, hy⟩ := ih'
    exact ⟨xs ++ ys, by simp [hx, hy]⟩

end Iris.Examples.HyperspaceBind
