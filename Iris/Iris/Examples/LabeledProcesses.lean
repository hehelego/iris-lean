/- Domain equation for processes with labeled steps and deadlock. -/
module

public import Iris.Examples.FirstOrderProcesses

@[expose] public section

namespace Iris.Examples.LabeledProcesses

open BI OFE COFE

abbrev ProcF (Label : Type) [COFE Label] : OFunctorPre :=
  OptionOF (HyperspaceOF (ProdOF (constOF Label) (LaterOF IdOF)))

abbrev ProcF' (Label : Type) [COFE Label] : OFunctorPre :=
  OptionOF (HyperspaceOF (ProdOF (constOF Label) IdOF))

abbrev Proc (Label : Type) [COFE Label] := OFunctor.Fix (ProcF Label)

abbrev Proc1 (Label : Type) [COFE Label] := Hyperspace.WithEmpty (Label × Later (Proc Label))

variable {Label : Type} [COFE Label]

noncomputable def fold : Proc1 Label -n> Proc Label :=
  OFunctor.Fix.fold (F := ProcF Label)

noncomputable def unfold : Proc Label -n> Proc1 Label :=
  OFunctor.Fix.unfold (F := ProcF Label)

@[simp] theorem fold_unfold (x : Proc Label) : fold (unfold x) = x :=
  OFunctor.Fix.fold_unfold (F := ProcF Label) x

@[simp] theorem unfold_fold (x : Proc1 Label) : unfold (fold x) = x :=
  OFunctor.Fix.unfold_fold (F := ProcF Label) x

section Coalgebra

variable {X : Type} [COFE X]
variable (g : X -n> ProcF Label X X) (k : X -n> Proc Label)

noncomputable abbrev mix_coalg : X -n> Proc Label :=
  fold.comp <| (OFunctor.map (F := ProcF _) k k).comp <| g

instance : Contractive (mix_coalg g) where
  distLater_dist H x := fold.ne.ne (OFunctorContractive.map_distLater (F := ProcF _) H H (g x))

/-- The unique coalgebra homomorphism (X, g) → (D, unfold) -/
noncomputable abbrev final_homo : X -n> Proc Label :=
  fixpoint (mix_coalg g)

/-- [k = mix g k = fold ∘ Fk ∘ g] -/
theorem final_homo_unfold : have k := final_homo g;
  k = mix_coalg g k := fixpoint_unfold (mix_coalg g).toContractiveHom

/-- commuting square of the final homomorphism. unfold ∘ k = Fk ∘ g -/
theorem final_homo_square :
  have k := final_homo g;
  have Fk := OFunctor.map (F := ProcF _) k k;
  unfold.comp k = Fk.comp g := by
    intro k Fk
    ext x
    have H : k = fold.comp (Fk.comp g) := by apply final_homo_unfold
    rw [H]
    simp

/-- [fixpoint (mix g)] is the unique homomorphism [g → unfold] -/
theorem final_homo_unique (H : have Fk := OFunctor.map (F := ProcF _) k k; unfold.comp k = Fk.comp g) :
  k = final_homo g := by
    apply fixpoint_unique (f := (mix_coalg g).toContractiveHom)
    ext x
    simp
    have Hx : (unfold.comp k) x = ((OFunctor.map (F := ProcF _) k k).comp g) x := by rw [H]
    simp at Hx
    rw [← fold_unfold (k x), Hx]

private theorem final_homo_uniqueI' [Sbi PROP] :
  k ≡ mix_coalg g k ⊢@{PROP} k ≡ final_homo g := by
    iloeb as IH
    iintro #H
    irewrite [H]
    { exact (internalEq.ne_l _) }
    conv => rhs; rw [final_homo_unfold g]
    iapply f_equivI_contractive (mix_coalg g)
    inext
    iapply IH $$ H

/-- A map into the final coalgebra that commutes internally agrees with the final homomorphism. -/
theorem final_homo_uniqueI [Sbi PROP] :
  unfold.comp k ≡ (OFunctor.map (F := ProcF _) k k).comp g ⊢@{PROP} k ≡ final_homo g := by
  iintro #Hsquare
  iapply final_homo_uniqueI'
  iunfold mix_coalg
  irewrite [← Hsquare]
  { exact (internalEq.ne_r _).comp (Hom.comp_ne _) }
  ipureintro
  symm
  ext x
  apply fold_unfold

/-- Put the successor of each labeled transition under one guard. -/
noncomputable def proc_later_embed (g' : X -n> ProcF' Label X X) :
    X -n> ProcF Label X X :=
  (optionMap (Hyperspace.map (Prod.mapO Hom.id ⟨Later.next, inferInstance⟩))).comp g'

end Coalgebra

section Bisimulation

variable {X Y : Type} [COFE X] [COFE Y] [Sbi PROP]
variable (g1 : X -n> ProcF Label X X) (g2 : Y -n> ProcF Label Y Y)

/-- A common transition coalgebra whose projections are coalgebra morphisms. -/
noncomputable def coalgebraic_bisimulation {R} [COFE R] (p1 : R -n> X) (p2 : R -n> Y)
  (gR : R -n> ProcF Label R R) : PROP := iprop(
    g1.comp p1 ≡ (OFunctor.map (F := ProcF _) p1 p1).comp gR
    ∗ g2.comp p2 ≡ (OFunctor.map (F := ProcF _) p2 p2).comp gR)

/-- "Take the coalgebra homomorphism first then do final semantics".
  Direct take the final semantics. -/
theorem final_comp_coalg_homo (p : X -n> Y) :
    g2.comp p ≡ (OFunctor.map (F := ProcF _) p p).comp g1
      ⊢@{PROP} (final_homo g2).comp p ≡ final_homo g1 := by
  let k := final_homo g2
  let Fk := OFunctor.map (F := ProcF Label) k k
  let Fp := OFunctor.map (F := ProcF Label) p p
  have map_comp : OFunctor.map (F := ProcF _) (k.comp p) (k.comp p) = Fk.comp Fp :=
    OFunctor.map_comp_eq (F := ProcF _) Hom.id Hom.id p k
  iintro Hp
  iapply final_homo_uniqueI
  iapply ofeMorO_equivI_mpr
  iintro %x
  isimp
  iapply internalEq.trans (b := Fk (g2 (p x)))
  isplit
  · ihave Hsquare := internalEq.of_equiv (final_homo_square g2) $$ [$]
    ihave Hsquare := ofeMorO_equivI_mp $$ Hsquare %(p x)
    isimp at Hsquare
    iexact Hsquare
  · ihave Hr := ofeMorO_equivI_mp $$ Hp %x
    ieval (rewrite [map_comp])
    ihave Hr := (internalEq.of_internalEquiv_ne Fk) $$ Hr
    subst Fk Fp k; isimp at Hr; isimp; iexact Hr

-- co-algebraic bisimulation implies final semantics equality
theorem coalgebraic_bisimulation_final_equal {R} [COFE R] (p1 : R -n> X) (p2 : R -n> Y)
  (gR : R -n> ProcF Label R R) :
  coalgebraic_bisimulation g1 g2 p1 p2 gR
  ⊢@{PROP} ∀ r : R, final_homo g1 (p1 r) ≡ final_homo g2 (p2 r) := by
    unfold coalgebraic_bisimulation
    change _ ⊢ ∀ r, ((final_homo g1).comp p1) r ≡ ((final_homo g2).comp p2) r
    iintro ⟨Hsquare1, Hsquare2⟩
    iapply ofeMorO_equivI_mp
    ihave Heq1 := (final_comp_coalg_homo gR g1 p1) $$ Hsquare1
    ihave Heq2 := (final_comp_coalg_homo gR g2 p2) $$ Hsquare2
    iapply internalEq.trans
    isplit
    · iexact Heq1
    · iapply internalEq.symm $$ Heq2

end Bisimulation

section LabeledBisimilarity

variable {X Y : Type} [COFE X] [COFE Y] [Discrete Label]
variable (g1 : X -n> ProcF Label X X) (g2 : Y -n> ProcF Label Y Y)

/-- At index `n`, both processes must agree on deadlock and match each other's
labeled steps at that index. Successors are compared at strictly smaller indices. -/
def BisimAt (n : Nat) (x : X) (y : Y) : Prop :=
  match g1 x, g2 y with
  | none, none => True
  | some s, some t =>
      (∀ a u, Hyperspace.mem (a, u) s n → ∃ v, Hyperspace.mem (a, v) t n ∧
        ∀ m, m < n → BisimAt m u.car v.car) ∧
      (∀ a v, Hyperspace.mem (a, v) t n → ∃ u, Hyperspace.mem (a, u) s n ∧
        ∀ m, m < n → BisimAt m u.car v.car)
  | _, _ => False
termination_by n

/-- Bisimilarity means agreement at every observation depth. -/
def Bisimilar (x : X) (y : Y) : Prop := ∀ n, BisimAt g1 g2 n x y

private theorem map_dist_iff {A B C : Type} [OFE A] [OFE B] [OFE C]
    (f : A -n> C) (g : B -n> C) (s : Hyperspace A) (t : Hyperspace B) (n : Nat) :
    Hyperspace.map f s ≡{n}≡ Hyperspace.map g t ↔
      (∀ x, Hyperspace.mem x s n → ∃ y, Hyperspace.mem y t n ∧ f x ≡{n}≡ g y) ∧
      (∀ y, Hyperspace.mem y t n → ∃ x, Hyperspace.mem x s n ∧ f x ≡{n}≡ g y) := by
  rw [Hyperspace.dist_iff_mem2]
  constructor
  · intro ⟨hl, hr⟩
    constructor
    · intro x hx
      obtain ⟨z, hz, hxz⟩ := hl (f x) (Hyperspace.map_mem hx)
      obtain ⟨y, hy, hzy⟩ := Hyperspace.mem_map hz
      exact ⟨y, hy, hxz.trans hzy⟩
    · intro y hy
      obtain ⟨z, hz, hzy⟩ := hr (g y) (Hyperspace.map_mem hy)
      obtain ⟨x, hx, hzx⟩ := Hyperspace.mem_map hz
      exact ⟨x, hx, hzx.symm.trans hzy⟩
  · intro ⟨hl, hr⟩
    constructor
    · intro z hz
      obtain ⟨x, hx, hzx⟩ := Hyperspace.mem_map hz
      obtain ⟨y, hy, hxy⟩ := hl x hx
      exact ⟨g y, Hyperspace.map_mem hy, hzx.trans hxy⟩
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := Hyperspace.mem_map hz
      obtain ⟨x, hx, hxy⟩ := hr y hy
      exact ⟨f x, Hyperspace.map_mem hx, hxy.trans hzy.symm⟩

private theorem labeled_map_dist_iff {Z : Type} [COFE Z]
    (f : X -n> Z) (g : Y -n> Z) (s : Hyperspace (Label × Later X))
    (t : Hyperspace (Label × Later Y)) (n : Nat) :
    Hyperspace.map (Prod.mapO Hom.id (laterMap f)) s ≡{n}≡
        Hyperspace.map (Prod.mapO Hom.id (laterMap g)) t ↔
      (∀ a u, Hyperspace.mem (a, u) s n → ∃ v, Hyperspace.mem (a, v) t n ∧
        DistLater n (f u.car) (g v.car)) ∧
      (∀ a v, Hyperspace.mem (a, v) t n → ∃ u, Hyperspace.mem (a, u) s n ∧
        DistLater n (f u.car) (g v.car)) := by
  rw [map_dist_iff]
  constructor
  · intro ⟨hl, hr⟩
    constructor
    · intro a u h
      obtain ⟨⟨b, v⟩, hv, hd⟩ := hl (a, u) h
      have he : a = b := Discrete.discrete (dist_fst hd)
      exact ⟨v, he.symm ▸ hv, dist_snd hd⟩
    · intro a v h
      obtain ⟨⟨b, u⟩, hu, hd⟩ := hr (a, v) h
      have he : b = a := Discrete.discrete (dist_fst hd)
      exact ⟨u, he ▸ hu, dist_snd hd⟩
  · intro ⟨hl, hr⟩
    constructor
    · rintro ⟨a, u⟩ h
      obtain ⟨v, hv, hd⟩ := hl a u h
      exact ⟨(a, v), hv, dist_prod_ext .rfl hd⟩
    · rintro ⟨a, v⟩ h
      obtain ⟨u, hu, hd⟩ := hr a v h
      exact ⟨(a, u), hu, dist_prod_ext .rfl hd⟩

theorem bisimAt_iff_final_dist (n : Nat) (x : X) (y : Y) :
    BisimAt g1 g2 n x y ↔ final_homo g1 x ≡{n}≡ final_homo g2 y := by
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    have h1 := congrArg (· x) (final_homo_square g1)
    have h2 := congrArg (· y) (final_homo_square g2)
    change unfold (final_homo g1 x) =
      optionMap (Hyperspace.map (Prod.mapO Hom.id (laterMap (final_homo g1)))) (g1 x) at h1
    change unfold (final_homo g2 y) =
      optionMap (Hyperspace.map (Prod.mapO Hom.id (laterMap (final_homo g2)))) (g2 y) at h2
    have hu : (unfold (final_homo g1 x) ≡{n}≡ unfold (final_homo g2 y)) ↔
        final_homo g1 x ≡{n}≡ final_homo g2 y :=
      ⟨fun h => by simpa using fold.ne.ne h, fun h => unfold.ne.ne h⟩
    rw [← hu, h1, h2, BisimAt]
    cases g1 x <;> cases g2 y
    · exact iff_of_true trivial .rfl
    · exact ⟨False.elim, fun h => nomatch h⟩
    · exact ⟨False.elim, fun h => nomatch h⟩
    · simp (config := { contextual := true }) only
        [optionMap, Option.map_some, some_dist_some, labeled_map_dist_iff, DistLater, ih]

theorem final_fully_abstract (x : X) (y : Y) :
    Bisimilar g1 g2 x y ↔ final_homo g1 x = final_homo g2 y :=
  ⟨fun h => eq_dist_2 fun n => (bisimAt_iff_final_dist g1 g2 n x y).mp (h n),
    fun h n => (bisimAt_iff_final_dist g1 g2 n x y).mpr h.dist⟩

end LabeledBisimilarity

end Iris.Examples.LabeledProcesses
