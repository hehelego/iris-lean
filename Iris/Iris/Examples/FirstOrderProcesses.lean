/- Domain equation for first-order non-deterministic processes. -/
module

public import Iris.Algebra.COFESolver
public import Iris.Algebra.Hyperspace
public import Iris.Instances.IProp
public import Iris.BI.DerivedLaws
public import Iris.BI.Plainly
public import Iris.Examples.HyperspaceBind

@[expose] public section

open Iris BI OFE COFE

-- TODO: the instance to OFE.lean
namespace Iris.OFE

/-- Postcomposition by a fixed OFE morphism is non-expansive. -/
instance Hom.comp_ne [OFE α] [OFE β] [OFE γ] (g : β -n> γ) :
    NonExpansive (g.comp : (α -n> β) → α -n> γ) where
  ne _ _ _ h x := g.ne.ne (h x)

end Iris.OFE

namespace Iris.Examples.FirstOrderProcesses

variable (Value Label : Type) [Inhabited Label] [COFE Value] [COFE Label]

/-- The functor `X |-> Value + Later X + D(Label × Later X)`. -/
abbrev ProcF : OFunctorPre :=
  SumOF (constOF Value) <|
  SumOF (LaterOF IdOF)  <|
    (HyperspaceOF (ProdOF (constOF Label) (LaterOF IdOF)))
abbrev ProcF' : OFunctorPre :=
  SumOF (constOF Value) <|
  SumOF (LaterOF IdOF)  <|
    (HyperspaceOF (ProdOF (constOF Label) IdOF))

instance : Inhabited (ProcF Value Label (ULift Unit) (ULift Unit)) where
  default := Sum.inr <| Sum.inr <| Hyperspace.singleton <| ⟨ Inhabited.default, Later.next (ULift.up ()) ⟩

instance : Inhabited (ProcF' Value Label (ULift Unit) (ULift Unit)) where
  default := Sum.inr <| Sum.inr <| Hyperspace.singleton <| ⟨ Inhabited.default, ULift.up () ⟩

noncomputable instance : OFunctorContractive (ProcF Value Label) := inferInstance

abbrev Proc := OFunctor.Fix (ProcF Value Label)

abbrev Proc1 (Value Label : Type) [Inhabited Label] [COFE Value] [COFE Label] : Type := Value ⊕ Later (Proc Value Label) ⊕ Hyperspace (Label × Later (Proc Value Label))

variable {Value Label : Type} [Inhabited Label] [COFE Value] [COFE Label]

noncomputable def fold : Proc1 Value Label -n> Proc Value Label :=
  OFunctor.Fix.fold (F := ProcF _ _)

noncomputable def unfold : Proc Value Label -n> Proc1 Value Label :=
  OFunctor.Fix.unfold (F := ProcF _ _)

theorem fold_unfold (x : Proc Value Label) : fold (unfold x) = x :=
  OFunctor.Fix.fold_unfold (F := ProcF _ _) x

theorem unfold_fold (x : Proc1 Value Label) : unfold (fold x) = x :=
  OFunctor.Fix.unfold_fold (F := ProcF _ _) x

theorem fold_inj {x y : Proc1 Value Label} (H : fold x = fold y) : x = y := by
  rw [← unfold_fold x, ← unfold_fold y]
  rw [H]

theorem unfold_inj {x y : Proc Value Label} (H : unfold x = unfold y) : x = y := by
  rw [← fold_unfold x, ← fold_unfold y]
  rw [H]

section constructors

/-- Build an element of a nested sum type by trying `Sum.inl`/`Sum.inr` and
finally using an assumption from the context. -/
syntax "solve_sum" : tactic
macro_rules
  | `(tactic| solve_sum) =>
    `(tactic|
      (first
       | assumption
       | (apply Sum.inl; solve_sum)
       | (apply Sum.inr; solve_sum)))

macro "solve_ne_inj" fold:term : tactic =>
  `(tactic|
    (constructor
     case f =>
       intro
       apply ($fold).f
       solve_sum
     case ne =>
       constructor
       intros
       apply ($fold).ne.ne
       repeat (first | apply dist_inl | apply dist_inr | assumption)))

noncomputable def Proc.Ret : Value -n> Proc Value Label := by solve_ne_inj fold
noncomputable def Proc.Tau : Later (Proc Value Label) -n> Proc Value Label := by solve_ne_inj fold
noncomputable def Proc.Tick : Proc Value Label -n> Proc Value Label := Proc.Tau.comp ⟨ Later.next, inferInstance ⟩
noncomputable def Proc.Branch : Hyperspace (Label × Later (Proc Value Label))-n> Proc Value Label := by solve_ne_inj fold

end constructors

/- fold : F D → D, unfold : D → F D

   F-algebra. A morphism g : F X → X
   F-algebra homomorphism
   (D, fold) is the initial algebra

   F-coalgebra. A morphism f : X → F X
   F-coalgebra homomorphism
   (D, unfold) is the final coalgebra

   We are only interested in non-empty objects.
-/
section InitialFinal
variable {X : Type} [COFE X]
variable (f : ProcF Value Label X X -n> X) (g : X -n> ProcF Value Label X X)
variable (h : Proc Value Label -n> X) (k : X -n> Proc Value Label) 

/-- mix [g] once into the coalgebra homomorphism [k = fold ∘ Fk ∘ g] -/
noncomputable abbrev mix_coalg : X -n> Proc Value Label :=
  fold.comp <| (OFunctor.map (F := ProcF _ _) k k).comp <| g

instance : Contractive (mix_coalg g) where
  distLater_dist H x := fold.ne.ne (OFunctorContractive.map_distLater (F := ProcF _ _) H H (g x))

/-- The unique coalgebra homomorphism (X, g) → (D, unfold) -/
noncomputable abbrev final_homo : X -n> Proc Value Label :=
  fixpoint (mix_coalg g)

/-- [k = mix g k = fold ∘ Fk ∘ g] -/
theorem final_homo_unfold : have k := final_homo g;
  k = mix_coalg g k := fixpoint_unfold (mix_coalg g).toContractiveHom

/-- commuting square of the final homomorphism. unfold ∘ k = Fk ∘ g -/
theorem final_homo_square :
  have k := final_homo g;
  have Fk := OFunctor.map (F := ProcF _ _) k k;
  unfold.comp k = Fk.comp g := by
    intro k Fk
    ext x
    have H : k = fold.comp (Fk.comp g) := by apply final_homo_unfold
    rw [H]
    simp
    rw [unfold_fold]

/-- [fixpoint (mix g)] is the unique homomorphism [g → unfold] -/
theorem final_homo_unique (H : have Fk := OFunctor.map (F := ProcF _ _) k k; unfold.comp k = Fk.comp g) :
  k = final_homo g := by
    apply fixpoint_unique (f := (mix_coalg g).toContractiveHom)
    ext x
    simp
    have Hx : (unfold.comp k) x = ((OFunctor.map (F := ProcF _ _) k k).comp g) x := by rw [H]
    simp at Hx
    rw [← fold_unfold (k x), Hx]

/-- On the RDE solution domain [D].
    [1 : D → D] is a co-algebra homomorphism [unfold → unfold].
    Therefore it is the final homomorphism for the final co-algebra [unfold]
  -/
theorem final_homo_of_unfold : final_homo (Value := Value) (Label := Label) unfold = Hom.id := by
  symm
  apply final_homo_unique
  simp [OFunctor.map_id_eq]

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
  unfold.comp k ≡ (OFunctor.map (F := ProcF _ _) k k).comp g ⊢@{PROP} k ≡ final_homo g := by
  iintro #Hsquare
  iapply final_homo_uniqueI'
  iunfold mix_coalg
  irewrite [← Hsquare]
  { exact (internalEq.ne_r _).comp (Hom.comp_ne _) }
  ipureintro
  symm
  ext x
  apply fold_unfold

/-- mix [f] once into the algebra homomorphism [h = f ∘ Fh ∘ unfold] -/
noncomputable abbrev mix_alg : (Proc Value Label -n> X) :=
  f.comp <| (OFunctor.map (F := ProcF _ _) h h).comp <| unfold

instance : Contractive (mix_alg f) where
  distLater_dist H x := f.ne.ne (OFunctorContractive.map_distLater (F := ProcF _ _) H H (unfold x))

variable [Inhabited X]

/-- The unique algebra homomorphism (D, fold) → (X, f) -/
noncomputable abbrev init_homo : Proc Value Label -n> X :=
  fixpoint (mix_alg f)

/-- [h = mix f h = f ∘ Fh ∘ unfold] -/
theorem init_homo_unfold :
  have h := init_homo f;
  h = mix_alg f h
  := fixpoint_unfold (mix_alg f).toContractiveHom

/-- commuting square of the initial homomorphism. h ∘ fold = f ∘ Fh -/
theorem init_homo_square :
  have h := init_homo f;
  have Fh := OFunctor.map (F := ProcF _ _) h h;
  h.comp fold = f.comp Fh := by
    intro h Fh
    ext x
    have H : h = f.comp (Fh.comp unfold) := by apply init_homo_unfold
    rw [H]
    simp
    rw [unfold_fold]

/-- [fixpoint (mix f)] is the unique homomorphism [fold → f] -/
theorem init_homo_unique (H : have Fh := (OFunctor.map (F := ProcF _ _) h h); h.comp fold = f.comp Fh) :
  h = init_homo f := by
    apply fixpoint_unique (f := (mix_alg f).toContractiveHom)
    ext x
    rw [← fold_unfold x]
    generalize (unfold x) = y
    simp
    let Fh := (OFunctor.map (F := ProcF Value Label) h h);
    have Hy : (h.comp fold) y = (f.comp Fh) y := by rw [H]
    simp at Hy
    rw [Hy, unfold_fold]

/-- On the RDE solution domain [D].
    [1 : D → D] is a algebra homomorphism [fold → fold].
    Therefore it is the initial homomorphism for the initial-algebra [fold]
  -/
theorem init_homo_of_fold : init_homo (Value := Value) (Label := Label) fold = Hom.id := by
  symm
  apply final_homo_unique
  simp [OFunctor.map_id_eq]

end InitialFinal

export HyperspaceMembership (internalMem internalMem_holds internalMem_ne2
  internalMem' internalMem'_persistent internalMem'_absorbing internalMem'_ne2
  completion_of_chain_dist mem_mapI map_memI dist_iff_mem2I)

namespace Hyperspace
export HyperspaceMembership.Hyperspace (mem_map map_mem dist_iff_mem2)
end Hyperspace

-- Discharge the goal with a `Sum.inl x ≡ Sum.inr y` hypothesis
syntax "isum_contra " ident : tactic
macro_rules
  | `(tactic| isum_contra $h:ident) => do
    let hyp ← `(specPat| $h:ident)
    `(tactic|
      (ihave hSum := sum_equivI $$ $hyp
       first
       | solve | iexfalso; iexact hSum
       | isum_contra hSum))

/- 
   An operational semantics of a F-coalgebra
   ⬝ halt
   ⬝ delay
   · transition
-/
section InternalHaltTrans

variable {X : Type} [COFE X]
variable (g : X -n> ProcF Value Label X X)
variable (g' : X -n> ProcF' Value Label X X)
variable [Sbi PROP] [BILaterContractive PROP]

/-- NOTE: Injective and naturality is not proved.
    Embedding a F-coalgebra into a (F ∘ ▸)-coalgebra.
-/
noncomputable def proc_later_embed : X -n> ProcF Value Label X X :=
  (Sum.mapO Hom.id
  (Sum.mapO Hom.id
    (Hyperspace.map (Prod.mapO Hom.id ⟨Later.next, inferInstance⟩)))).comp g'

def halt (x : X) (v : Value) : PROP := iprop(g x ≡ Sum.inl v)
def halt' (x : X) (v : Value) : PROP := iprop(g' x ≡ Sum.inl v)

omit [Inhabited Label] [BILaterContractive PROP] in
private theorem halt_later_embed (x : X) (v : Value) :
    halt (proc_later_embed g') x v ⊣⊢@{PROP} halt' g' x v := by
  cases h : g' x <;> simp [proc_later_embed, Sum.mapO, halt, halt', h] <;> exact BIBase.BiEntails.rfl


instance halt_persistent x v :
    Persistent (halt g x v : PROP) := by
      unfold halt
      infer_instance
instance halt'_persistent x v :
    Persistent (halt' g' x v : PROP) := by
      unfold halt'
      infer_instance

instance halt_absorbing x v :
    Absorbing (halt g x v : PROP) := by
      unfold halt
      infer_instance
instance halt'_absorbing x v :
    Absorbing (halt' g' x v : PROP) := by
      unfold halt'
      infer_instance

instance halt_plain x v :
    Plain (halt g x v : PROP) := by
      unfold halt
      infer_instance
instance halt'_plain x v :
    Plain (halt' g' x v : PROP) := by
      unfold halt'
      infer_instance

instance halt_ne2 : NonExpansive₂ (halt g : X → Value → PROP) where
  ne _ _ _ hx _ _ hv := by
    refine NonExpansive₂.ne (f := internalEq) ?_ ?_
    · exact g.ne.ne hx
    · exact dist_inl hv
instance halt'_ne2 : NonExpansive₂ (halt' g' : X → Value → PROP) where
  ne _ _ _ hx _ _ hv := by
    refine NonExpansive₂.ne (f := internalEq) ?_ ?_
    · exact g'.ne.ne hx
    · exact dist_inl hv

def delay (x : X) (x' : Later X) : PROP := iprop(g x ≡ Sum.inr (Sum.inl x'))
def delay' (x : X) (x' : Later X) : PROP := iprop(g' x ≡ Sum.inr (Sum.inl x'))

instance delay_ne2 : NonExpansive₂ (delay g : X → Later X → PROP) where
  ne _ _ _ hx _ _ hx' :=
    NonExpansive₂.ne (f := internalEq) (g.ne.ne hx) (dist_inr (dist_inl hx'))

instance : Plain (delay g x x' : PROP) := by unfold delay; infer_instance
instance : Plain (delay' g' x x' : PROP) := by unfold delay'; infer_instance
instance : Persistent (delay g x x' : PROP) := plain_persistent
instance : Persistent (delay' g' x x' : PROP) := plain_persistent
instance : Absorbing (delay g x x' : PROP) := by unfold delay; infer_instance
instance : Absorbing (delay' g' x x' : PROP) := by unfold delay'; infer_instance

omit [Inhabited Label] [BILaterContractive PROP] in
private theorem delay_later_embed (x : X) (x' : Later X) :
    delay (proc_later_embed g') x x' ⊣⊢@{PROP} delay' g' x x' := by
  rcases h : g' x with v | d | s <;>
    simp [delay, delay', proc_later_embed, Sum.mapO, h]
  · exact BIBase.BiEntails.rfl
  · exact BIBase.BiEntails.rfl
  · isplit <;> iintro H <;> isum_contra H

def trans (x : X) (a : Label) (x' : Later X) : PROP := iprop(
  match g x with
  | .inr (.inr s) => (a, x') ∈ s
  | _ => False)
def trans' (x : X) (a : Label) (x' : X) : PROP := iprop(
  match g' x with
  | .inr (.inr s) => (a, x') ∈ s
  | _ => False)

omit [Inhabited Label] [BILaterContractive PROP] in
/-- Validity of an internal transition gives membership at every step index. -/
theorem trans_valid_iff (x : X) (a : Label) (x' : Later X) :
    (⊢@{PROP} trans g x a x') ↔
      ∃ s, g x = Sum.inr (Sum.inr s) ∧ (a, x') ∈ s := by
  have false_valid : (⊢@{PROP} False) ↔ False :=
    (SbiUnfold.empValid_iff (Qi := fun _ => False)).trans
      ⟨fun h => h 0, fun h _ => h⟩
  rcases h : g x with v | d | s
  · simp [trans, h, false_valid]
  · simp [trans, h, false_valid]
  · simp [trans, h, internalMem']
    exact SbiUnfold.empValid_iff (Qi := fun n => Hyperspace.mem (a, x') s n)

omit [Inhabited Label] [BILaterContractive PROP] in
private theorem trans_later_embed (x : X) (a : Label) (x' : Later X) :
    trans (proc_later_embed g') x a x' ⊣⊢@{PROP}
      ∃ z, trans' g' x a z ∧ x' ≡ Later.next z := by
  rcases h : g' x with v | d | s
  · simp [proc_later_embed, Sum.mapO, trans, trans', h]
    isplit
    · iintro H
      iexfalso
      iexact H
    · iintro ⟨%-, $, -⟩
  · simp [proc_later_embed, Sum.mapO, trans, trans', h]
    isplit
    · iintro H
      iexfalso
      iexact H
    · iintro ⟨%-, $, -⟩
  · simp [proc_later_embed, Sum.mapO, trans, trans', h]
    isplit
    · iintro #H
      icases mem_mapI $$ H with ⟨ %⟨a', z⟩, #Hm, #Hax ⟩
      isimp [Prod.mapO] at Hax
      icases prod_equivI $$ Hax with ⟨ #Hax1, #Hax2 ⟩
      isimp at Hax1 Hax2
      iexists z
      isplit
      · irewrite [Hax1]
        { exact (NonExpansive₂.ne_left internalMem' _).comp (prod_mk_ne_left z) }
        iassumption
      · iassumption
    · iintro ⟨ %z, #Hm, #Hax ⟩
      irewrite [Hax]
      { exact (NonExpansive₂.ne_left internalMem' _).comp (prod_mk_ne_right a) }
      let f : Label × X -n> Label × Later X :=
        Prod.mapO Hom.id ⟨Later.next, inferInstance⟩
      ieval (change _ ⊢@{PROP} f (a, z) ∈ Hyperspace.map f s)
      iapply map_memI $$ Hm


instance trans_plain : Plain (trans g x a x' : PROP) := by
  unfold trans
  unfold internalMem'
  split <;> infer_instance
instance trans'_plain : Plain (trans' g' x a x' : PROP) := by
  unfold trans'
  unfold internalMem'
  split <;> infer_instance

instance trans_persistent : Persistent (trans g x a x' : PROP) := plain_persistent
instance trans'_persistent : Persistent (trans' g' x a x' : PROP) := plain_persistent

instance trans_absorbing : Absorbing (trans g x a x' : PROP) := by
  unfold trans
  split <;> infer_instance
instance trans'_absorbing : Absorbing (trans' g' x a x' : PROP) := by
  unfold trans'
  split <;> infer_instance


instance trans_ne3 : NonExpansive₃ (trans g : X → Label → Later X → PROP) where
  ne n x1 x2 hx a1 a2 ha x'1 x'2 hx' := by
    unfold trans
    have hgx : g x1 ≡{n}≡ g x2 := g.ne.ne hx
    rcases H1 : g x1 with v1 | d1 | s1 <;> rcases H2 : g x2 with v2 | d2 | s2
      <;> rw [H1, H2] at hgx <;> first | exact .rfl | exact hgx.elim | skip
    exact internalMem'_ne2.ne (Prod.mk_ne.ne ha hx') (dist_ext_right (dist_ext_right hgx))
instance trans'_ne3 : NonExpansive₃ (trans' g' : X → Label → X → PROP) where
  ne n x1 x2 hx a1 a2 ha x'1 x'2 hx' := by
    unfold trans'
    have hgx : g' x1 ≡{n}≡ g' x2 := g'.ne.ne hx
    rcases H1 : g' x1 with v1 | d1 | s1 <;> rcases H2 : g' x2 with v2 | d2 | s2
      <;> rw [H1, H2] at hgx <;> first | exact .rfl | exact hgx.elim | skip
    exact internalMem'_ne2.ne (Prod.mk_ne.ne ha hx') (dist_ext_right (dist_ext_right hgx))

end InternalHaltTrans

/- This part is a formalization of section 4 of
   On the foundations of final coalgebra semantics: non-well-founded sets, partial orders, metric spaces.
   Daniele Turi and Jan Rutten. MSCS'98.
-/
/-- The bundled-relation version of the plain and absorbing Banach fixed-point rule. -/
theorem fixpoint_relation_plain_absorbing {A B : Type _} [OFE A] [OFE B] [Sbi PROP]
    (F : (A -n> B -n> PROP) → A -n> B -n> PROP) [Contractive F]
    (preserves : ∀ R, (∀ x y, Plain (R x y)) → (∀ x y, Absorbing (R x y)) →
      ∀ x y, Plain (F R x y) ∧ Absorbing (F R x y)) :
    ∀ x y, Plain (fixpoint F x y) ∧ Absorbing (fixpoint F x y) := by
  let base : A -n> B -n> PROP := Hom.const (Hom.const iprop(True))
  refine F.toContractiveHom.fixpoint_ind
    (fun R => ∀ x y, Plain (R x y) ∧ Absorbing (R x y))
    (fun _ _ h hR => h ▸ hR) base ?_
    (fun R hR => preserves R (fun x y => (hR x y).1) (fun x y => (hR x y).2)) ?_
  · intro x y
    change Plain (iprop(True) : PROP) ∧ Absorbing (iprop(True) : PROP)
    exact ⟨inferInstance, inferInstance⟩
  · refine LimitPreserving.forall _ fun x => LimitPreserving.forall _ fun y => ?_
    letI : NonExpansive (fun R : A -n> B -n> PROP => R x y) := ⟨fun _ _ _ h => h x y⟩
    exact LimitPreserving.and (limitPreserving_plain _) (limitPreserving_absorbing _)

section bisim

variable {X : Type} [COFE X]
variable (g1 : X -n> ProcF Value Label X X)
variable (g1' : X -n> ProcF' Value Label X X)
variable {Y : Type} [COFE Y]
variable (g2 : Y -n> ProcF Value Label Y Y)
variable (g2' : Y -n> ProcF' Value Label Y Y)

variable [Sbi PROP] [BILaterContractive PROP]

/- NOTE: This definition is highly restrictive.
   We will focus on relation [R] that is pointwise plain and absorbing relations,
   which makes [IsBisimulation R] intuitionistic (enabling contracition + weakening)

   For example, final semantics equality is a relation satisfying the requirement.
   The pointwise requirement is only explictly required in [bisimulation_entails_bisimilar].

   In the future, we want to lift the limination and allow [R] to hold resources,
   which may enable reasoning of conditional bisimulation.
-/
def IsBisimulation (R : X -n> Y -n> PROP) : PROP := iprop(
  ∀ x y, R x y -∗
      (∀ a x', trans g1 x a x' → ∃ y', trans g2 y a y' ∧ ▷ R x'.car y'.car)
    ∧ (∀ a y', trans g2 y a y' → ∃ x', trans g1 x a x' ∧ ▷ R x'.car y'.car)
    ∧ (∀ v, halt g1 x v → halt g2 y v)
    ∧ (∀ v, halt g2 y v → halt g1 x v)
    ∧ (∀ x', delay g1 x x' → ∃ y', delay g2 y y' ∧ ▷ R x'.car y'.car)
    ∧ (∀ y', delay g2 y y' → ∃ x', delay g1 x x' ∧ ▷ R x'.car y'.car))
def IsBisimulation' (R : X -n> Y -n> PROP) : PROP := iprop(
  ∀ x y, R x y -∗
      (∀ a x', trans' g1' x a x' → ∃ y', trans' g2' y a y' ∧ R x' y')
    ∧ (∀ a y', trans' g2' y a y' → ∃ x', trans' g1' x a x' ∧ R x' y')
    ∧ (∀ v, halt' g1' x v → halt' g2' y v)
    ∧ (∀ v, halt' g2' y v → halt' g1' x v)
    ∧ (∀ x', delay' g1' x x' → ∃ y', delay' g2' y y' ∧ ▷ R x'.car y'.car)
    ∧ (∀ y', delay' g2' y y' → ∃ x', delay' g1' x x' ∧ ▷ R x'.car y'.car))

omit [Inhabited Label] [BILaterContractive PROP] in
/-- NOTE: The converse may fail in at step index zero.
  Consider X = {s,t} with s -a> {t}, t -a> {t} and R x y ≡ (x = s).
  We have `R s s` so we should have `R t t`.
  However, we only have `▷ R t t` but not.
-/
theorem bisimulation_later_embed (R : X -n> Y -n> PROP) :
  IsBisimulation' g1' g2' R ⊢@{PROP}
    IsBisimulation (proc_later_embed g1') (proc_later_embed g2') R := by
  isimp [IsBisimulation', IsBisimulation]
  iintro H %x %y Hr
  ihave Hclauses := H $$ %x %y Hr
  repeat' isplit
  · icases Hclauses with ⟨Hstep, -⟩
    iintro %a %x' #Hx
    icases ((affinely_mono (trans_later_embed g1' x a x').mp).trans affinely_exists.mp) $$
      Hx with ⟨%z, #⟨Hz, Heq⟩⟩
    icases Hstep $$ %a %z Hz with ⟨%w, Hw⟩
    iexists Later.next w
    isplit
    · icases Hw with ⟨Hw, -⟩
      iapply (trans_later_embed g2' y a (Later.next w)).mpr
      iexists w
      isplit
      · iexact Hw
      · exact internalEq.refl
    · icases Hw with ⟨-, Hr⟩
      ihave Heq' := later_equivI_mp x'.car z $$ Heq
      inext
      irewrite [Heq']
      · exact ⟨fun _ _ _ h => (R.ne.ne h) w⟩
      · iexact Hr
  · icases Hclauses with ⟨-, Hstep, -⟩
    iintro %a %y' #Hy
    icases ((affinely_mono (trans_later_embed g2' y a y').mp).trans affinely_exists.mp) $$
      Hy with ⟨%w, #⟨Hw, Heq⟩⟩
    icases Hstep $$ %a %w Hw with ⟨%z, Hz⟩
    iexists Later.next z
    isplit
    · icases Hz with ⟨Hz, -⟩
      iapply (trans_later_embed g1' x a (Later.next z)).mpr
      iexists z
      isplit
      · iexact Hz
      · exact internalEq.refl
    · icases Hz with ⟨-, Hr⟩
      ihave Heq' := later_equivI_mp y'.car w $$ Heq
      inext
      irewrite [Heq']
      iexact Hr
  · icases Hclauses with ⟨-, -, Hhalt, -⟩
    iintro %v #Hv
    iapply (halt_later_embed g2' y v).mpr
    iapply Hhalt
    iapply (halt_later_embed g1' x v).mp $$ Hv
  · icases Hclauses with ⟨-, -, -, Hhalt⟩
    iintro %v #Hv
    iapply (halt_later_embed g1' x v).mpr
    iapply Hhalt
    iapply (halt_later_embed g2' y v).mp $$ Hv
  · icases Hclauses with ⟨-, -, -, -, Hdelay, -⟩
    iintro %x' #Hx
    ihave #Hx := (delay_later_embed g1' x x').mp $$ Hx
    icases Hdelay $$ %x' Hx with ⟨%y', Hy⟩
    iexists y'
    isplit
    · icases Hy with ⟨Hy, -⟩
      iapply (delay_later_embed g2' y y').mpr $$ Hy
    · icases Hy with ⟨-, $⟩
  · icases Hclauses with ⟨-, -, -, -, -, Hdelay⟩
    iintro %y' #Hy
    ihave #Hy := (delay_later_embed g2' y y').mp $$ Hy
    icases Hdelay $$ %y' Hy with ⟨%x', Hx⟩
    iexists x'
    isplit
    · icases Hx with ⟨Hx, -⟩
      iapply (delay_later_embed g1' x x').mpr $$ Hx
    · icases Hx with ⟨-, $⟩

instance IsBisimulation_ne : NonExpansive (IsBisimulation (PROP := PROP) g1 g2) where
  ne n r1 r2 hr := by
    simp [IsBisimulation]
    refine forall_ne (fun x => forall_ne (fun y => ?_))
    refine wand_ne.ne (hr x y) ?_
    refine and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ ?_))))
    · refine forall_ne (fun a => forall_ne (fun x' => ?_))
      refine imp_ne.ne ((trans_ne3 g1).ne .rfl .rfl .rfl) ?_
      refine exists_ne (fun y' => ?_)
      refine and_ne.ne ((trans_ne3 g2).ne .rfl .rfl .rfl) ?_
      apply later_ne.ne; apply hr
    · refine forall_ne (fun a => forall_ne (fun y' => ?_))
      refine imp_ne.ne ((trans_ne3 g2).ne .rfl .rfl .rfl) ?_
      refine exists_ne (fun x' => ?_)
      refine and_ne.ne ((trans_ne3 g1).ne .rfl .rfl .rfl) ?_
      apply later_ne.ne; apply hr
    · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
      exact (halt_ne2 _).ne .rfl .rfl
      exact (halt_ne2 _).ne .rfl .rfl
    · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
      exact (halt_ne2 _).ne .rfl .rfl
      exact (halt_ne2 _).ne .rfl .rfl
    · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
      apply later_ne.ne; apply hr
    · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
      apply later_ne.ne; apply hr

instance IsBisimulation'_ne : NonExpansive (IsBisimulation' (PROP := PROP) g1' g2') where
  ne n r1 r2 hr := by
    simp [IsBisimulation']
    refine forall_ne (fun x => forall_ne (fun y => ?_))
    refine wand_ne.ne (hr x y) ?_
    refine and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ ?_))))
    · refine forall_ne (fun a => forall_ne (fun x' => ?_))
      refine imp_ne.ne ((trans'_ne3 g1').ne .rfl .rfl .rfl) ?_
      refine exists_ne (fun y' => ?_)
      refine and_ne.ne ((trans'_ne3 g2').ne .rfl .rfl .rfl) ?_
      apply hr
    · refine forall_ne (fun a => forall_ne (fun y' => ?_))
      refine imp_ne.ne ((trans'_ne3 g2').ne .rfl .rfl .rfl) ?_
      refine exists_ne (fun x' => ?_)
      refine and_ne.ne ((trans'_ne3 g1').ne .rfl .rfl .rfl) ?_
      apply hr
    · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
      exact (halt'_ne2 _).ne .rfl .rfl
      exact (halt'_ne2 _).ne .rfl .rfl
    · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
      exact (halt'_ne2 _).ne .rfl .rfl
      exact (halt'_ne2 _).ne .rfl .rfl
    · refine forall_ne (fun _ => imp_ne.ne (Dist.rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne (Dist.rfl) ?_)
      apply later_ne.ne; apply hr
    · refine forall_ne (fun _ => imp_ne.ne (Dist.rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne (Dist.rfl) ?_)
      apply later_ne.ne; apply hr

set_option synthInstance.maxSize 256 in
instance IsBisimulation_plain {R : X -n> Y -n> PROP}
  [∀ x y, Plain (R x y)] [∀ x y, Absorbing (R x y)]
  : Plain (IsBisimulation g1 g2 R) := by
    unfold IsBisimulation
    infer_instance
set_option synthInstance.maxSize 256 in
instance IsBisimulation'_plain {R : X -n> Y -n> PROP}
  [∀ x y, Plain (R x y)] [∀ x y, Absorbing (R x y)]
  : Plain (IsBisimulation' g1' g2' R) := by
    unfold IsBisimulation'
    infer_instance

/-- Pointwise plain + absorbing: bisimulation resource is persistent -/
instance IsBisimulation_persistent {R : X -n> Y -n> PROP}
  [∀ x y, Plain (R x y)] [∀ x y, Absorbing (R x y)]
  : Persistent (IsBisimulation g1 g2 R) := plain_persistent
instance IsBisimulation'_persistent {R : X -n> Y -n> PROP}
  [∀ x y, Plain (R x y)] [∀ x y, Absorbing (R x y)]
  : Persistent (IsBisimulation' g1' g2' R) := plain_persistent

instance IsBisimulation_absorbing {R : X -n> Y -n> PROP} [∀ x y, Absorbing (R x y)]
  : Absorbing (IsBisimulation g1 g2 R) := by
    unfold IsBisimulation
    infer_instance
instance IsBisimulation'_absorbing {R : X -n> Y -n> PROP} [∀ x y, Absorbing (R x y)]
  : Absorbing (IsBisimulation' g1' g2' R) := by
    unfold IsBisimulation'
    infer_instance

def bisimilar.pre
  (R : X -n> Y -n> PROP) : X -n> Y -n> PROP := by
    refine ⟨ fun x => ⟨ fun y => ?_, ⟨ ?ne1 ⟩ ⟩, ⟨ ?ne2 ⟩ ⟩
    exact iprop((∀ a x', trans g1 x a x' → ∃ y', trans g2 y a y' ∧ ▷ R x'.car y'.car)
              ∧ (∀ a y', trans g2 y a y' → ∃ x', trans g1 x a x' ∧ ▷ R x'.car y'.car)
              ∧ (∀ v, halt g1 x v → halt g2 y v)
              ∧ (∀ v, halt g2 y v → halt g1 x v)
              ∧ (∀ x', delay g1 x x' → ∃ y', delay g2 y y' ∧ ▷ R x'.car y'.car)
              ∧ (∀ y', delay g2 y y' → ∃ x', delay g1 x x' ∧ ▷ R x'.car y'.car))
    case ne1 =>
      intro n y1 hy Hy
      repeat' refine and_ne.ne ?_ ?_
      · refine forall_ne (fun a => forall_ne (fun x' => ?_))
        refine imp_ne.ne ((trans_ne3 _).ne .rfl .rfl .rfl) ?_
        refine exists_ne (fun y' => ?_)
        refine and_ne.ne ((trans_ne3 _).ne Hy .rfl .rfl) ?_
        apply later_ne.ne; apply R.ne.ne; apply Dist.rfl
      · refine forall_ne (fun a => forall_ne (fun y' => ?_))
        refine imp_ne.ne ((trans_ne3 _).ne Hy .rfl .rfl) ?_
        refine exists_ne (fun x' => ?_)
        refine and_ne.ne ((trans_ne3 _).ne .rfl .rfl .rfl) ?_
        apply later_ne.ne; apply R.ne.ne; apply Dist.rfl
      · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
        exact (halt_ne2 _).ne .rfl .rfl
        exact (halt_ne2 _).ne Hy .rfl
      · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
        exact (halt_ne2 _).ne Hy .rfl
        exact (halt_ne2 _).ne .rfl .rfl
      · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
        refine exists_ne (fun _ => and_ne.ne ((delay_ne2 _).ne Hy .rfl) ?_)
        exact .rfl
      · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 _).ne Hy .rfl) ?_)
        refine exists_ne (fun _ => and_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
        exact .rfl
    case ne2 =>
      intro n x1 x2 hx y
      simp
      repeat' refine and_ne.ne ?_ ?_
      · refine forall_ne (fun a => forall_ne (fun x' => ?_))
        refine imp_ne.ne ((trans_ne3 _).ne hx .rfl .rfl) ?_
        refine exists_ne (fun y' => ?_)
        refine and_ne.ne ((trans_ne3 _).ne .rfl .rfl .rfl) ?_
        apply later_ne.ne; apply R.ne.ne; apply Dist.rfl
      · refine forall_ne (fun a => forall_ne (fun y' => ?_))
        refine imp_ne.ne ((trans_ne3 _).ne .rfl .rfl .rfl) ?_
        refine exists_ne (fun x' => ?_)
        refine and_ne.ne ((trans_ne3 _).ne hx .rfl .rfl) ?_
        apply later_ne.ne; apply R.ne.ne; apply Dist.rfl
      · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
        exact (halt_ne2 _).ne hx .rfl
        exact (halt_ne2 _).ne .rfl .rfl
      · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
        exact (halt_ne2 _).ne .rfl .rfl
        exact (halt_ne2 _).ne hx .rfl
      · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 _).ne hx .rfl) ?_)
        exact exists_ne (fun _ => and_ne.ne ((delay_ne2 _).ne .rfl .rfl) .rfl)
      · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
        exact exists_ne (fun _ => and_ne.ne ((delay_ne2 _).ne hx .rfl) .rfl)

instance bisimilar.pre.contractive : Contractive (bisimilar.pre g1 g2 (PROP := PROP)) where
  distLater_dist hr := by
    intro x y
    simp [pre]
    repeat' refine and_ne.ne ?_ ?_
    · refine forall_ne (fun a => forall_ne (fun x' => ?_))
      refine imp_ne.ne ((trans_ne3 _).ne .rfl .rfl .rfl) ?_
      refine exists_ne (fun y' => ?_)
      refine and_ne.ne ((trans_ne3 g2).ne .rfl .rfl .rfl) ?_
      apply Contractive.distLater_dist
      intro m hle; apply hr m hle
    · refine forall_ne (fun a => forall_ne (fun y' => ?_))
      refine imp_ne.ne ((trans_ne3 g2).ne .rfl .rfl .rfl) ?_
      refine exists_ne (fun x' => ?_)
      refine and_ne.ne ((trans_ne3 _).ne .rfl .rfl .rfl) ?_
      apply Contractive.distLater_dist
      intro m hle; apply hr m hle
    · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
      exact (halt_ne2 _).ne .rfl .rfl
      exact (halt_ne2 _).ne .rfl .rfl
    · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
      exact (halt_ne2 _).ne .rfl .rfl
      exact (halt_ne2 _).ne .rfl .rfl
    · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
      exact Contractive.distLater_dist (fun m hm => hr m hm _ _)
    · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
      exact Contractive.distLater_dist (fun m hm => hr m hm _ _)

def bisimilar : X -n> Y -n> PROP := fixpoint (bisimilar.pre g1 g2)

set_option synthInstance.maxSize 256 in
instance bisimilar.pre.plain {R : X -n> Y -n> PROP} [∀ x y, Plain (R x y)] (x : X) (y : Y) :
    Plain (bisimilar.pre g1 g2 R x y) := by
  unfold bisimilar.pre
  infer_instance

instance bisimilar.pre.absorbing {R : X -n> Y -n> PROP} [∀ x y, Absorbing (R x y)]
    (x : X) (y : Y) : Absorbing (bisimilar.pre g1 g2 R x y) := by
  unfold bisimilar.pre
  infer_instance

omit [Inhabited Label] in
private theorem bisimilar_plain_absorbing :
    ∀ (x : X) (y : Y), Plain (bisimilar g1 g2 x y : PROP) ∧
      Absorbing (bisimilar g1 g2 x y : PROP) := by
  apply fixpoint_relation_plain_absorbing (bisimilar.pre g1 g2)
  intro R hPlain hAbsorbing x y
  letI := hPlain
  letI := hAbsorbing
  exact ⟨inferInstance, inferInstance⟩

instance bisimilar_plain (x : X) (y : Y) : Plain (bisimilar g1 g2 x y : PROP) :=
  (bisimilar_plain_absorbing g1 g2 x y).1

instance bisimilar_absorbing (x : X) (y : Y) : Absorbing (bisimilar g1 g2 x y : PROP) :=
  (bisimilar_plain_absorbing g1 g2 x y).2

omit [Inhabited Label] in
theorem bisimilar_plainly (x : X) (y : Y) :
    ■ (bisimilar g1 g2 x y) ⊣⊢@{PROP} bisimilar g1 g2 x y :=
  plain_plainly

omit [Inhabited Label] in
theorem bisimilar_unfold (x : X) (y : Y) :
  bisimilar g1 g2 x y ⊣⊢@{PROP} bisimilar.pre g1 g2 (bisimilar g1 g2) x y := by
    rw [← BI.equiv_iff]
    unfold bisimilar
    have h := fixpoint_unfold (bisimilar.pre g1 g2 (PROP := PROP)).toContractiveHom
    exact congrArg (fun R => R x y) h

omit [Inhabited Label] in
theorem bisimulation_entails_bisimilar (R : X -n> Y -n> PROP)
  [∀ x y, Plain (R x y)] [∀ x y, Absorbing (R x y)]
  : IsBisimulation g1 g2 R ⊢ ∀ x y, R x y -∗ bisimilar g1 g2 x y := by
    iloeb as IH
    iintro #Hbi %x %y Hxy
    ihave #Hbi' := Hbi
    isimp [IsBisimulation] at Hbi'
    ihave Hclauses := Hbi' $$ %x %y Hxy
    iapply bisimilar_unfold g1 g2 x y
    isimp [bisimilar.pre]
    repeat' isplit
    · icases Hclauses with ⟨Htrans1, -⟩
      iintro %a %x' #H1
      icases Htrans1 $$ H1 with ⟨%y', Hstep⟩
      iexists y'
      isplit
      · icases Hstep with ⟨$, -⟩
      · icases Hstep with ⟨-, Hr⟩
        inext
        iapply IH $$ Hbi Hr
    · icases Hclauses with ⟨-, Htrans2, -⟩
      iintro %a %y' #H2
      icases Htrans2 $$ H2 with ⟨%x', Hstep⟩
      iexists x'
      isplit
      · icases Hstep with ⟨$, -⟩
      · icases Hstep with ⟨-, Hr⟩
        inext
        iapply IH $$ Hbi Hr
    · icases Hclauses with ⟨-, -, $, -⟩
    · icases Hclauses with ⟨-, -, -, $, -⟩
    · icases Hclauses with ⟨-, -, -, -, Hdelay, -⟩
      iintro %x' #Hx
      icases Hdelay $$ %x' Hx with ⟨%y', Hstep⟩
      iexists y'
      isplit
      · icases Hstep with ⟨$, -⟩
      · icases Hstep with ⟨-, Hr⟩
        inext
        iapply IH $$ Hbi Hr
    · icases Hclauses with ⟨-, -, -, -, -, Hdelay⟩
      iintro %y' #Hy
      icases Hdelay $$ %y' Hy with ⟨%x', Hstep⟩
      iexists x'
      isplit
      · icases Hstep with ⟨$, -⟩
      · icases Hstep with ⟨-, Hr⟩
        inext
        iapply IH $$ Hbi Hr

omit [Inhabited Label] in
theorem bisimilar_is_bisimulation
  : ⊢@{PROP} IsBisimulation g1 g2 (bisimilar g1 g2) := by
    isimp [IsBisimulation]
    iintro %x %y Hr
    ieval (change _ ⊢@{PROP} bisimilar.pre g1 g2 (bisimilar g1 g2) x y)
    iapply (bisimilar_unfold g1 g2 x y).mp $$ Hr


-- (x : X) and (y : Y) have identical behavior are identify by their image in the final co-algebra
noncomputable def final_equal (x : X) (y : Y) : PROP := iprop(final_homo g1 x ≡ final_homo g2 y)

instance final_equal_ne : NonExpansive₂ (final_equal g1 g2 : X -> Y -> PROP) where
  ne _ _ _ hx _ _ hy := by 
    refine NonExpansive₂.ne (f := internalEq) ?_ ?_
    · exact (final_homo g1).ne.ne hx
    · exact (final_homo g2).ne.ne hy

instance final_equal_plain : Plain (final_equal g1 g2 x y : PROP) := by
  unfold final_equal
  infer_instance

instance final_equal_persistent : Persistent (final_equal g1 g2 x y : PROP) := plain_persistent

instance final_equal_absorbing : Absorbing (final_equal g1 g2 x y : PROP) := by
  unfold final_equal
  infer_instance

theorem bisimilar_final_equal :
  ⊢@{PROP} ∀ x y, bisimilar g1 g2 x y -∗ final_equal g1 g2 x y := by
  iloeb as IH
  iintro %x %y Hr
  isimp [final_equal]
  have H1 := final_homo_unfold g1
  have H2 := final_homo_unfold g2
  simp at H1 H2
  ihave Hr := (bisimilar_unfold g1 g2 x y).mp $$ Hr
  isimp [bisimilar.pre] at Hr
  ieval (rewrite [H1, H2])
  simp [mix_coalg]
  rcases Hg1 : g1 x with v1 | d | s
  · icases Hr with ⟨-, -, H, -⟩
    ihave #Hh1 : halt g1 x v1 $$ []
    { exact internalEq.of_equiv Hg1 }
    ihave #Hh2 := H $$ %v1 Hh1
    isimp [halt] at Hh2
    irewrite [Hh2]
    { exact (internalEq.ne_r _).comp (fold.comp _).ne }
    exact internalEq.refl
  · icases Hr with ⟨-, -, -, -, Hdelay, -⟩
    ihave #Hd : delay g1 x d $$ []
    { exact internalEq.of_equiv Hg1 }
    icases Hdelay $$ %d Hd with ⟨%e, Hstep⟩
    iapply internalEq.of_internalEquiv_ne
    iapply internalEq.trans
      (b := Sum.inr (Sum.inl (laterMap (final_homo g2) e)))
    isplit
    · ieval (change _ ⊢@{PROP}
        (Sum.inr (Sum.inl (laterMap (final_homo g1) d)) : Proc1 Value Label) ≡
          Sum.inr (Sum.inl (laterMap (final_homo g2) e)))
      iapply (sum_equivI _ _).mpr
      iapply (sum_equivI _ _).mpr
      iapply later_equivI_mpr
      icases Hstep with ⟨-, Hrec⟩
      inext
      ihave H := IH $$ Hrec
      isimp [final_equal] at H
      isimp [laterMap]
      iexact H
    · icases Hstep with ⟨#He, -⟩
      isimp [delay] at He
      irewrite [He]
      { exact (internalEq.ne_r _).comp (OFunctor.map _ _).ne }
      exact internalEq.refl
  · rcases Hg2 : g2 y with v2 | e | t
    {
      icases Hr with ⟨-, -, -, H, -⟩
      ihave #Hh2 : halt g2 y v2 $$ []
      { exact internalEq.of_equiv Hg2 }
      ihave Hh1 := H $$ %v2 Hh2
      isimp [halt, Hg1] at Hh1
      isum_contra Hh1
    }
    {
      icases Hr with ⟨-, -, -, -, -, Hdelay⟩
      ihave #He : delay g2 y e $$ []
      { exact internalEq.of_equiv Hg2 }
      icases Hdelay $$ %e He with ⟨%d, Hstep⟩
      icases Hstep with ⟨Hd, -⟩
      isimp [delay, Hg1] at Hd
      isum_contra Hd
    }
    iapply internalEq.of_internalEquiv_ne
    let f := Prod.mapO (Hom.id (α := Label)) (laterMap (final_homo g1))
    let g := Prod.mapO (Hom.id (α := Label)) (laterMap (final_homo g2))
    have laterEq_mapEq (a : Label) (x' : Later X) (y' : Later Y) :
        ▷ final_equal g1 g2 x'.car y'.car ⊢@{PROP} f (a, x') ≡ g (a, y') := by
      iintro H
      iapply (prod_equivI _ _).mpr
      isplit
      · exact internalEq.refl
      · isimp [f, g, Prod.mapO, laterMap]
        iapply later_equivI_mpr
        isimp [final_equal] at H
        iexact H
    isimp [trans, Hg1, Hg2] at Hr
    ieval (change _ ⊢@{PROP} (Sum.inr (Sum.inr (Hyperspace.map f s))) ≡ Sum.inr (Sum.inr (Hyperspace.map g t)))
    iapply internalEq.of_internalEquiv_ne
    iapply internalEq.of_internalEquiv_ne
    iapply dist_iff_mem2I.mpr
    isplit
    · iintro %z #Hz
      icases mem_mapI $$ Hz with ⟨%⟨a, x'⟩, #Hx, #Hzx⟩
      icases Hr with ⟨Htrans, -⟩
      icases Htrans $$ Hx with ⟨%y', Hstep⟩
      iexists g (a, y')
      isplit
      · icases Hstep with ⟨Hy, -⟩
        iapply map_memI $$ Hy
      · icases Hstep with ⟨-, Hr⟩
        iapply internalEq.trans (b := f (a, x'))
        isplit
        · iexact Hzx
        · iapply laterEq_mapEq
          inext
          iapply IH $$ Hr
    · iintro %z #Hz
      icases mem_mapI $$ Hz with ⟨%⟨a, y'⟩, #Hy, #Hzy⟩
      icases Hr with ⟨-, Htrans, -⟩
      icases Htrans $$ Hy with ⟨%x', Hstep⟩
      iexists f (a, x')
      isplit
      · icases Hstep with ⟨Hx, -⟩
        iapply map_memI $$ Hx
      · icases Hstep with ⟨-, Hr⟩
        iapply internalEq.trans (b := g (a, y'))
        isplit
        · iapply laterEq_mapEq
          inext
          iapply IH $$ Hr
        · iapply internalEq.symm $$ Hzy

theorem final_equal_bisimilar :
  ⊢@{PROP} ∀ x y, final_equal g1 g2 x y -∗ bisimilar g1 g2 x y := by
  let R : X -n> Y -n> PROP :=
    ⟨fun x => ⟨final_equal g1 g2 x, NonExpansive₂.ne_right (final_equal g1 g2) x⟩,
      ⟨fun _ _ _ h y => (final_equal_ne g1 g2).ne h .rfl⟩⟩
  iapply bisimulation_entails_bisimilar g1 g2 R
  isimp [IsBisimulation, R, final_equal]
  iintro %x %y #Hr
  ihave #Hr := (internalEq.of_internalEquiv_ne unfold) $$ Hr
  have square1 := congrArg (· x) (final_homo_square g1)
  have square2 := congrArg (· y) (final_homo_square g2)
  simp at square1 square2
  ieval (rewrite [square1, square2]) at Hr
  let f := Prod.mapO (Hom.id (α := Label)) (laterMap (final_homo g1))
  let g := Prod.mapO (Hom.id (α := Label)) (laterMap (final_homo g2))
  rcases Hg1 : g1 x with v | d | s <;> rcases Hg2 : g2 y with w | e | t
  all_goals isimp [OFunctor.map, Sum.mapO, Prod.mapO] at Hr
  all_goals try isum_contra Hr
  · ihave #Hvalues := sum_equivI $$ Hr
    isimp [trans, halt, Hg1, Hg2]
    repeat' isplit
    · iintro %a %x' H
      iexfalso
      iexact H
    · iintro %a %y' H
      iexfalso
      iexact H
    · iintro %u #H
      iapply (sum_equivI _ _).mpr
      iapply internalEq.trans (b := v)
      isplit
      · iapply internalEq.symm $$ Hvalues
      · iapply sum_equivI $$ H
    · iintro %u #H
      iapply (sum_equivI _ _).mpr
      iapply internalEq.trans (b := w)
      isplit
      · iexact Hvalues
      · iapply sum_equivI $$ H
    all_goals
      iintro %u H
      isimp [delay, Hg1, Hg2] at H
      isum_contra H
  · ihave #Hinner := sum_equivI $$ Hr
    ihave #Hdelay := sum_equivI $$ Hinner
    isimp [trans, halt, delay, Hg1, Hg2]
    repeat' isplit
    · iintro %a %x' H
      iexfalso
      iexact H
    · iintro %a %y' H
      iexfalso
      iexact H
    · iintro %v H
      isum_contra H
    · iintro %v H
      isum_contra H
    · iintro %x' #Hx
      ihave #Hdx := sum_equivI $$ Hx
      ihave #Hdx := sum_equivI $$ Hdx
      iexists e
      isplit
      · exact internalEq.refl
      · iapply later_equivI_mp
          ((final_homo g1) x'.car) ((final_homo g2) e.car)
        ieval (change _ ⊢@{PROP} laterMap (final_homo g1) x' ≡ laterMap (final_homo g2) e)
        iapply internalEq.trans (b := laterMap (final_homo g1) d)
        isplit
        · iapply internalEq.of_internalEquiv_ne (laterMap (final_homo g1))
          iapply internalEq.symm $$ Hdx
        · iexact Hdelay
    · iintro %y' #Hy
      ihave #Hey := sum_equivI $$ Hy
      ihave #Hey := sum_equivI $$ Hey
      iexists d
      isplit
      · exact internalEq.refl
      · iapply later_equivI_mp
          ((final_homo g1) d.car) ((final_homo g2) y'.car)
        ieval (change _ ⊢@{PROP} laterMap (final_homo g1) d ≡ laterMap (final_homo g2) y')
        iapply internalEq.trans (b := laterMap (final_homo g2) e)
        isplit
        · iexact Hdelay
        · iapply internalEq.of_internalEquiv_ne (laterMap (final_homo g2))
          iexact Hey
  · ieval (change (Sum.inr (Sum.inr (Hyperspace.map f s)) : Proc1 Value Label) ≡
      Sum.inr (Sum.inr (Hyperspace.map g t)) ⊢@{PROP} _) at Hr
    ihave #Hinner := sum_equivI $$ Hr
    ihave #Hmaps := sum_equivI $$ Hinner
    ihave #⟨H1, H2⟩ := dist_iff_mem2I.mp $$ Hmaps
    isimp [trans, halt, Hg1, Hg2]
    repeat' isplit
    · iintro %a %x' #Hx
      ihave #Hfx := map_memI (f := f) $$ Hx
      icases H1 $$ %(f (a, x')) Hfx with ⟨%q, #⟨Hq, Hfq⟩⟩
      icases mem_mapI $$ Hq with ⟨%⟨b, y'⟩, #Hy, #Hqg⟩
      ihave #Heq : f (a, x') ≡ g (b, y') $$ []
      · iapply internalEq.trans (b := q)
        isplit
        · iexact Hfq
        · iexact Hqg
      icases prod_equivI $$ Heq with ⟨#Hlabel, #Hstep⟩
      isimp [f, g, Prod.mapO, laterMap] at Hlabel Hstep
      iexists y'
      isplit
      · irewrite [Hlabel]
        { exact (NonExpansive₂.ne_left internalMem' t).comp (prod_mk_ne_left y') }
        iexact Hy
      · iapply later_equivI_mp $$ Hstep
    · iintro %a %y' #Hy
      ihave #Hgy := map_memI (f := g) $$ Hy
      icases H2 $$ %(g (a, y')) Hgy with ⟨%q, #⟨Hq, Hqg⟩⟩
      icases mem_mapI $$ Hq with ⟨%⟨b, x'⟩, #Hx, #Hqf⟩
      ihave #Hfq := internalEq.symm $$ Hqf
      ihave #Heq : f (b, x') ≡ g (a, y') $$ []
      · iapply internalEq.trans (b := q)
        isplit
        · iexact Hfq
        · iexact Hqg
      icases prod_equivI $$ Heq with ⟨#Hlabel, #Hstep⟩
      isimp [f, g, Prod.mapO, laterMap] at Hlabel Hstep
      iexists x'
      isplit
      · irewrite [← Hlabel]
        { exact (NonExpansive₂.ne_left internalMem' s).comp (prod_mk_ne_left x') }
        iexact Hx
      · iapply later_equivI_mp $$ Hstep
    · iintro %u #H
      isum_contra H
    · iintro %u #H
      isum_contra H
    all_goals
      iintro %u H
      isimp [delay, Hg1, Hg2] at H
      isum_contra H

/-- [final_homo] is fully abstract with respect to bisimilarity.
  In deed, it captures all unfolding behavoir. -/
theorem final_fully_abstract :
  ⊢@{PROP} ∀ x y, final_equal g1 g2 x y ∗-∗ bisimilar g1 g2 x y := by
  iintro %x %y
  isplit
  · iapply final_equal_bisimilar
  · iapply bisimilar_final_equal

/-- endo-bisimilarity on the semantic domain coincide with equality. -/
theorem proc_bisimilar_equal (p q : Proc Value Label) :
    bisimilar unfold unfold p q ⊣⊢@{PROP} p ≡ q := by
  have h : final_equal unfold unfold p q = (iprop(p ≡ q) : PROP) := by
    simp only [final_equal, final_homo_of_unfold, Hom.id_apply]
  rw [← h]
  constructor
  · iintro Hr
    iapply bisimilar_final_equal $$ Hr
  · iintro Hr
    iapply final_equal_bisimilar $$ Hr

/-- bisimilar relation with one system -/
def endo_bisismilar : X -n> X -n> PROP := bisimilar g1 g1

theorem endo_bisimilar_refl :
  ⊢@{PROP} ∀ x, endo_bisismilar g1 x x := by 
  iunfold endo_bisismilar
  iintro %x
  iapply final_equal_bisimilar
  exact internalEq.refl

/-- Affineness of a reflexive bisimilarity assertion forces the ambient BI to be affine. -/
theorem bisimilar_self_affine_iff (x : X) :
    Affine (bisimilar g1 g1 x x : PROP) ↔ BIAffine PROP := by
  constructor
  · intro h
    have hrefl : ⊢@{PROP} bisimilar g1 g1 x x :=
      (endo_bisimilar_refl (PROP := PROP) g1).trans (forall_elim x)
    exact biaffine_iff_true_emp.mpr
      ((sep_intro_emp_valid_right .rfl hrefl).trans (Absorbing.absorbing.trans h.affine))
  · intro h
    exact inferInstance

theorem endo_bisimilar_symm :
  ⊢@{PROP} ∀ x y, endo_bisismilar g1 x y -∗ endo_bisismilar g1 y x := by
  iunfold endo_bisismilar
  iintro %x %y H
  iapply final_equal_bisimilar
  ihave H := bisimilar_final_equal $$ H
  apply internalEq.symm

theorem endo_bisimilar_trans :
  ⊢@{PROP} ∀ x y z,
    endo_bisismilar g1 x y -∗
    endo_bisismilar g1 y z -∗
    endo_bisismilar g1 x z := by
  iunfold endo_bisismilar
  iintro %x %y %z H1 H2
  iapply final_equal_bisimilar
  ihave H1 := bisimilar_final_equal $$ H1
  ihave H2 := bisimilar_final_equal $$ H2
  iunfold final_equal; iunfold final_equal at H1 H2
  iapply internalEq.trans (b := final_homo g1 y)
  isplit <;> iassumption

-- g₁ ∘ π₁ : R → X → F X
-- g₂ ∘ π₂ : R → Y → F Y
-- F π₁ ∘ step : R → F R → F X
-- F π₂ ∘ step : R → F R → F Y
noncomputable def coalgebraic_bisimulation {R} [COFE R] (p1 : R -n> X) (p2 : R -n> Y)
  (gR : R -n> ProcF Value Label R R) : PROP := iprop(
    g1.comp p1 ≡ (OFunctor.map (F := ProcF _ _) p1 p1).comp gR
    ∗ g2.comp p2 ≡ (OFunctor.map (F := ProcF _ _) p2 p2).comp gR)

-- TODO: an explict bisimulation can be turned into a coalgebraic bisimulation.
--
-- NOTE: In general it is not possible to turn a bisimulation [R : X -n> Y -n> PROP] into a subobject of [R ⊆ X × Y].
-- Example: [R x y] holds at step 0 but not step 1.
-- Then we cannot determine whether [(x,y)] should be an element of [R].
-- Remember, the carrier [{(x,y) ∣ R x y}] of an OFE must be a fixed type. It cannot be a step-index family.
--
-- Pure and limit-preserving relations are what we can do for now. See [sigCOFE] in OFE.lean
-- In the future, we might be able to define subtype COFE given a predicate in the coherent/regular logic fragment.

omit [BILaterContractive PROP] in
/-- "Take the coalgebra homomorphism first then do final semantics".
  Direct take the final semantics. -/
theorem final_comp_coalg_homo (p : X -n> Y) :
    g2.comp p ≡ (OFunctor.map (F := ProcF _ _) p p).comp g1
      ⊢@{PROP} (final_homo g2).comp p ≡ final_homo g1 := by
  let k := final_homo g2
  let Fk := OFunctor.map (F := ProcF Value Label) k k
  let Fp := OFunctor.map (F := ProcF Value Label) p p
  have map_comp : OFunctor.map (F := ProcF _ _) (k.comp p) (k.comp p) = Fk.comp Fp :=
    OFunctor.map_comp_eq (F := ProcF _ _) Hom.id Hom.id p k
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
omit [BILaterContractive PROP] in
theorem coalgebraic_bisimulation_final_equal {R} [COFE R] (p1 : R -n> X) (p2 : R -n> Y)
  (gR : R -n> ProcF Value Label R R) :
  coalgebraic_bisimulation g1 g2 p1 p2 gR
  ⊢@{PROP} ∀ r : R, final_equal g1 g2 (p1 r) (p2 r) := by
    unfold final_equal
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

end bisim

/-! ## CCS case study following the JFP'25 Choice Trees paper
  https://github.com/vellvm/ctrees/tree/v2.0/examples/CCS
-/
namespace GCCS

def chan := String

instance : DecidableEq chan := inferInstanceAs (DecidableEq String)

inductive action where
  | Send (c : chan)
  | Rcv (c : chan)
  deriving DecidableEq

def action.op : action → action
  | .Send c => .Rcv c
  | .Rcv c => .Send c

@[simp] theorem action.op_op (a : action) : a.op.op = a := by
  cases a <;> rfl

def action.channel : action → chan
  | .Send c | .Rcv c => c

def action.areOpposite (a b : action) : Bool := decide (a = b.op)

/-- FOND process labels: `1 + action` 1 for CCS silent tau steps. -/
abbrev StepLabel := Option action
def StepLabel.tau : StepLabel := none
def StepLabel.visible (a : action) : StepLabel := some a

instance : COFE StepLabel := COFE.ofDiscrete _
instance : Inhabited StepLabel := inferInstance
instance : OFE.Discrete StepLabel := ⟨fun h => h⟩

/-- Whether a label exposes a communication on the given channel. -/
def StepLabel.usesChannel (c : chan) (l : StepLabel) : Bool :=
  match l with
  | some a => decide (a.channel = c)
  | none => false

inductive Term where
  | nil
  | tau (p : Term)
  | actThen (a : action) (p : Term)
  | parallel (p q : Term)
  | choice (p q : Term)
  | restrict (c : chan) (p : Term)
  | replicate (p : Term)

/-! CCS constructor notation from the Choice Trees Rocq development.
Activate it with `open scoped Iris.Examples.FirstOrderProcesses.GCCS.CCSNotations`. -/
namespace CCSNotations

scoped notation "nil" => Term.nil
scoped notation:80 (priority := high) a:81 " · " p:80 => Term.actThen a p
scoped notation:80 "τ" " ⋅ " p:80 => Term.tau p
scoped infixl:65 " ∥ " => Term.parallel
scoped infixl:66 " ⊕ " => Term.choice
scoped notation:80 p:81 " ∖ " c:81 => Term.restrict c p
scoped prefix:75 "!" => Term.replicate
scoped prefix:max "↑" => action.Send
scoped prefix:max "↓" => action.Rcv

end CCSNotations

instance : COFE Term := COFE.ofDiscrete _
instance : OFE.Discrete Term := ⟨fun h => h⟩

section Operational

open scoped CCSNotations

/-- The one-step labeled operational semantics of CCS. -/
inductive Step : Term → StepLabel → Term → Prop where
  | act : Step (l · p) l p
  | silent : Step (τ ⋅ p) .tau p
  | choiceLeft : Step p l p' → Step (p ⊕ q) l p'
  | choiceRight : Step q l q' → Step (p ⊕ q) l q'
  | parallelLeft : Step p l p' → Step (p ∥ q) l (p' ∥ q)
  | parallelRight : Step q l q' → Step (p ∥ q) l (p ∥ q')
  | synchronize : Step p (.visible a) p' → Step q (.visible a.op) q' →
      Step (p ∥ q) .tau (p' ∥ q')
  | restrict : Step p l p' → l.usesChannel c = false →
      Step (p ∖ c) l (p' ∖ c)
  | replicate : Step (p ∥ !p) l p' → Step (!p) l p'

def ex (p q : Term) : Term :=
  ((↑"a" · p ⊕ ↑"b" · nil) ∥ ↓"a" · q) ∖ "a"

theorem ex_tau (p q : Term) :
    Step (ex p q) .tau ((p ∥ q) ∖ "a") :=
  .restrict (.synchronize (.choiceLeft .act) .act) rfl

theorem ex_send (p q : Term) :
    Step (ex p q) (.visible (.Send "b"))
      ((nil ∥ (↓ "a" · q)) ∖ "a") :=
  .restrict (.parallelLeft (.choiceRight .act)) (by decide)

theorem ex_step (p q r : Term) (l : StepLabel) :
    Step (ex p q) l r →
    (l = .tau ∧ r = (p ∥ q) ∖ "a")
    ∨ (l = .visible (↑ "b") ∧
        r = (nil ∥ (↓ "a" · q)) ∖ "a") := by
  intro h
  unfold ex at h
  cases h with
  | restrict h hchannel =>
    cases h with
    | parallelLeft h =>
      cases h with
      | choiceLeft h =>
        cases h
        contradiction
      | choiceRight h =>
        cases h
        exact Or.inr ⟨rfl, rfl⟩
    | parallelRight h =>
      cases h
      contradiction
    | synchronize hleft hright =>
      cases hleft with
      | choiceLeft h =>
        cases h
        cases hright
        exact Or.inl ⟨rfl, rfl⟩
      | choiceRight h =>
        cases h
        generalize heq : StepLabel.visible (↑ "b").op = l at hright
        cases hright
        have hne : ("b" : chan) ≠ "a" := by decide
        replace heq := Option.some.inj heq
        contradiction

end Operational

def StrongSimulation (R : Term → Term → Prop) : Prop :=
  ∀ ⦃p q⦄, R p q → ∀ ⦃l p'⦄, Step p l p' → ∃ q', Step q l q' ∧ R p' q'

def StrongBisimulation (R : Term → Term → Prop) : Prop :=
  StrongSimulation R ∧ StrongSimulation (flip R)

def StrongBisimilar (p q : Term) : Prop :=
  ∃ R, StrongBisimulation R ∧ R p q

theorem strongBisimilar_isBisimulation : StrongBisimulation StrongBisimilar := by
  constructor
  · intro p q hpq l p' hstep
    obtain ⟨R, hR, hrel⟩ := hpq
    obtain ⟨q', hstep', hrel'⟩ := hR.1 hrel hstep
    exact ⟨q', hstep', R, hR, hrel'⟩
  · intro p q hqp l p' hstep
    obtain ⟨R, hR, hrel⟩ := hqp
    obtain ⟨q', hstep', hrel'⟩ := hR.2 hrel hstep
    exact ⟨q', hstep', R, hR, hrel'⟩

/-! ### Denotational semantics

The CCS fragment uses the return node for deadlock and a branch edge labeled
`none` for a silent step. Operators transform the outgoing hyperspaces directly.
An empty result is represented by the return node.
-/

open HyperspaceBind

abbrev Process := Proc Unit StepLabel

noncomputable def inactive : Process := Proc.Ret ()

private abbrev Transition := StepLabel × Later Process
private abbrev Transitions := Head Transition

private noncomputable def readHead : Process -n> Transitions where
  f p := match unfold p with
    | .inr (.inr s) => some s
    | _ => none
  ne.ne n p q h := by
    have hu := unfold.ne.ne h
    rcases hp : unfold p with v | d | s <;> rcases hq : unfold q with w | e | t <;>
      rw [hp, hq] at hu <;> first | exact .rfl | exact hu.elim | skip
    have hu' : (Sum.inr s : Later Process ⊕ Hyperspace Transition) ≡{n}≡ Sum.inr t :=
      dist_ext_right hu
    exact (dist_ext_right hu' : s ≡{n}≡ t)

private noncomputable def fromHead : Transitions -n> Process where
  f
    | none => inactive
    | some s => Proc.Branch s
  ne.ne n s t h := by
    cases s <;> cases t
    · exact .rfl
    · cases h
    · cases h
    · exact Proc.Branch.ne.ne h

private theorem read_fromHead (s : Transitions) : readHead (fromHead s) = s := by
  cases s with
  | none =>
    have h : unfold inactive = Sum.inl () := unfold_fold _
    change (match unfold inactive with | .inr (.inr s) => some s | _ => none) = none
    rw [h]
  | some s =>
    have h : unfold (Proc.Branch s) = Sum.inr (Sum.inr s) := unfold_fold _
    change (match unfold (Proc.Branch s) with | .inr (.inr s) => some s | _ => none) = some s
    rw [h]

private noncomputable def emit (keep : Bool) (e : Transition) : Transitions :=
  if keep then single e else none

private theorem emit_dist (keep : Bool) (h : e ≡{n}≡ e') :
    emit keep e ≡{n}≡ emit keep e' := by
  cases keep
  · exact .rfl
  · exact Hyperspace.singleton_ne.ne h

private theorem emit_finite (keep : Bool) (e : Transition) : Finite (emit keep e) := by
  cases keep
  · exact .empty
  · exact .singleton e

private noncomputable def transform (keep : StepLabel → Bool)
    (f : Later Process -n> Later Process) : Transition -n> Transitions where
  f e := emit (keep e.1) (e.1, f e.2)
  ne.ne _ _ _ h := by
    rw [OFE.Discrete.discrete (dist_fst h)]
    exact emit_dist _ (dist_prod_ext .rfl (f.ne.ne (dist_snd h)))

private theorem transform_dist (keep : StepLabel → Bool)
    {f g : Later Process -n> Later Process} (h : ∀ x, f x ≡{n}≡ g x) (e : Transition) :
    transform keep f e ≡{n}≡ transform keep g e :=
  emit_dist _ (dist_prod_ext .rfl (h _))

private noncomputable def image (s : Transitions) (f : Later Process -n> Later Process) :
    Transitions :=
  bind s (transform (fun _ => true) f)

private theorem image_dist {f g : Later Process -n> Later Process}
    (hs : s ≡{n}≡ t) (hf : ∀ x, f x ≡{n}≡ g x) : image s f ≡{n}≡ image t g :=
  bind_dist hs (transform_dist _ hf)

private def canSync (l k : StepLabel) : Bool :=
  match l, k with
  | some a, some b => a.areOpposite b
  | _, _ => false

private theorem canSync_true (l k : StepLabel) :
    canSync l k = true ↔ ∃ a, l = .visible a ∧ k = .visible a.op := by
  cases l <;> cases k <;> simp [canSync, StepLabel.visible, action.areOpposite]
  rename_i a b
  exact ⟨fun h => by rw [h, action.op_op], fun h => by rw [h, action.op_op]⟩

private abbrev Target := Later Process
private abbrev TargetMap : Type := Target × Target -n> Target

private noncomputable def syncRight (f : TargetMap) (a : Transition) : Transition -n> Transitions where
  f b := emit (canSync a.1 b.1) (.tau, f (a.2, b.2))
  ne.ne _ _ _ h := by
    rw [OFE.Discrete.discrete (dist_fst h)]
    exact emit_dist _ (dist_prod_ext .rfl (f.ne.ne (dist_prod_ext .rfl (dist_snd h))))

private theorem syncRight_dist {f g : TargetMap} (hf : ∀ xy, f xy ≡{n}≡ g xy)
    (ha : a ≡{n}≡ a') (b : Transition) : syncRight f a b ≡{n}≡ syncRight g a' b := by
  change emit (canSync a.1 b.1) (.tau, f (a.2, b.2)) ≡{n}≡
    emit (canSync a'.1 b.1) (.tau, g (a'.2, b.2))
  rw [OFE.Discrete.discrete (dist_fst ha)]
  exact emit_dist _ (dist_prod_ext .rfl ((hf _).trans (g.ne.ne (dist_prod_ext (dist_snd ha) .rfl))))

private noncomputable def syncLeft (f : TargetMap) (t : Transitions) : Transition -n> Transitions where
  f a := bind t (syncRight f a)
  ne.ne _ _ _ h := bind_dist .rfl (syncRight_dist (fun _ => .rfl) h)

private noncomputable def syncs (f : TargetMap) (s t : Transitions) : Transitions :=
  bind s (syncLeft f t)

private theorem syncs_dist {f g : TargetMap} (hf : ∀ xy, f xy ≡{n}≡ g xy)
    (hs : s ≡{n}≡ s') (ht : t ≡{n}≡ t') : syncs f s t ≡{n}≡ syncs g s' t' :=
  bind_dist hs fun _ => bind_dist ht (syncRight_dist hf .rfl)

private noncomputable def withRight [OFE A] [OFE B] [OFE C] (f : A × B -n> C) (q : B) :
    A -n> C :=
  ⟨fun p => f (p, q), ⟨fun {_ _ _} h => f.ne.ne (dist_prod_ext h .rfl)⟩⟩

private noncomputable def withLeft [OFE A] [OFE B] [OFE C] (f : A × B -n> C) (p : A) :
    B -n> C :=
  ⟨fun q => f (p, q), ⟨fun {_ _ _} h => f.ne.ne (dist_prod_ext .rfl h)⟩⟩

private noncomputable def laterPair (f : Process × Process -n> Process) : TargetMap where
  f xy := Later.next (f (xy.1.car, xy.2.car))
  ne.ne _ _ _ h := fun m hm => f.ne.ne
    (dist_prod_ext (dist_fst h m hm) (dist_snd h m hm))

private theorem laterPair_dist {f g : Process × Process -n> Process} (hf : DistLater n f g)
    (hp : p ≡{n}≡ p') (hq : q ≡{n}≡ q') :
    laterPair f (p, q) ≡{n}≡ laterPair g (p', q') := by
  intro m hm
  exact (hf m hm _).trans (g.ne.ne (dist_prod_ext (hp m hm) (hq m hm)))

@[no_expose] noncomputable def actionPrefix (l : StepLabel) (p : Process) : Process :=
  fromHead (single (l, Later.next p))

@[no_expose] noncomputable def choice : Process × Process -n> Process where
  f pq := fromHead (union (readHead pq.1) (readHead pq.2))
  ne.ne _ _ _ h := fromHead.ne.ne (union_dist
    (readHead.ne.ne (dist_fst h)) (readHead.ne.ne (dist_snd h)))

private def allowed (c : chan) (l : StepLabel) : Bool := !l.usesChannel c

private noncomputable def restrictedHead (c : chan) (f : Process -n> Process) (s : Transitions) :
    Transitions :=
  bind s (transform (allowed c) (laterMap f))

private noncomputable def restrictBody (c : chan) (f : Process -n> Process) : Process -n> Process where
  f p := fromHead (restrictedHead c f (readHead p))
  ne.ne _ _ _ h := fromHead.ne.ne (bind_dist (readHead.ne.ne h) fun _ => .rfl)

private instance (c : chan) : Contractive (restrictBody c) where
  distLater_dist hf _ := fromHead.ne.ne (bind_dist .rfl
    (transform_dist _ fun _ m hm => hf m hm _))

/-- Block visible communications on the channel and keep the restriction on every continuation. -/
@[no_expose] noncomputable def restrict (c : chan) : Process -n> Process :=
  fixpoint (restrictBody c)

private theorem restrict_eq (c : chan) (p : Process) :
    restrict c p = fromHead (restrictedHead c (restrict c) (readHead p)) :=
  congrArg (· p) (fixpoint_unfold (restrictBody c).toContractiveHom)

private noncomputable def parallelHead (f : Process × Process -n> Process) (pq : Process × Process)
    (s t : Transitions) : Transitions :=
  let step := laterPair f
  union (image s (withRight step (Later.next pq.2)))
    (union (image t (withLeft step (Later.next pq.1))) (syncs step s t))

private theorem parallelHead_dist {f g : Process × Process -n> Process}
    (hf : DistLater n f g) (h : pq ≡{n}≡ pq')
    (hs : s ≡{n}≡ s') (ht : t ≡{n}≡ t') :
    parallelHead f pq s t ≡{n}≡ parallelHead g pq' s' t' :=
  union_dist (image_dist hs fun _ => laterPair_dist hf .rfl (dist_snd h).distLater)
    (union_dist (image_dist ht fun _ => laterPair_dist hf (dist_fst h).distLater .rfl)
      (syncs_dist (fun _ => laterPair_dist hf .rfl .rfl) hs ht))

private noncomputable def parallelBody (f : Process × Process -n> Process) :
    Process × Process -n> Process where
  f pq := fromHead (parallelHead f pq (readHead pq.1) (readHead pq.2))
  ne.ne _ _ _ h := fromHead.ne.ne (parallelHead_dist .rfl h
    (readHead.ne.ne (dist_fst h)) (readHead.ne.ne (dist_snd h)))

private instance : Contractive parallelBody where
  distLater_dist hf _ := fromHead.ne.ne (parallelHead_dist hf .rfl .rfl .rfl)

/-- Interleave either process, or synchronize a pair of complementary communications. -/
@[no_expose] noncomputable def parallel : Process × Process -n> Process := fixpoint parallelBody

private theorem parallel_eq (p q : Process) :
    parallel (p, q) = fromHead (parallelHead parallel (p, q) (readHead p) (readHead q)) :=
  congrArg (· (p, q)) (fixpoint_unfold parallelBody.toContractiveHom)

private noncomputable def replicationHead (f : Process × Process -n> Process)
    (pq : Process × Process) (s t : Transitions) : Transitions :=
  let par := laterPair parallel
  let next := withRight (laterPair f) (Later.next pq.2)
  let current := withLeft par (Later.next pq.1)
  union (image s next) (union (image t (next.comp current))
    (union (syncs (next.comp par) s t) (syncs (next.comp (current.comp par)) t t)))

private theorem replicationHead_dist {f g : Process × Process -n> Process}
    (hf : DistLater n f g) (h : pq ≡{n}≡ pq')
    (hs : s ≡{n}≡ s') (ht : t ≡{n}≡ t') :
    replicationHead f pq s t ≡{n}≡ replicationHead g pq' s' t' := by
  have hp := (dist_fst h).distLater
  have hq := (dist_snd h).distLater
  exact union_dist (image_dist hs fun _ => laterPair_dist hf .rfl hq)
    (union_dist (image_dist ht fun _ => laterPair_dist hf (laterPair_dist .rfl hp .rfl) hq)
      (union_dist (syncs_dist (fun _ => laterPair_dist hf .rfl hq) hs ht)
        (syncs_dist (fun _ => laterPair_dist hf (laterPair_dist .rfl hp .rfl) hq) ht ht)))

private noncomputable def replicationBody (f : Process × Process -n> Process) :
    Process × Process -n> Process where
  f pq := fromHead (replicationHead f pq (readHead pq.1) (readHead pq.2))
  ne.ne _ _ _ h := fromHead.ne.ne (replicationHead_dist .rfl h
    (readHead.ne.ne (dist_fst h)) (readHead.ne.ne (dist_snd h)))

private instance : Contractive replicationBody where
  distLater_dist hf _ := fromHead.ne.ne (replicationHead_dist hf .rfl .rfl .rfl)

/-- Run a process alongside a persistent server. A step can involve the current
process, one fresh copy, the current process and a copy, or two fresh copies. -/
@[no_expose] noncomputable def parallelReplicate : Process × Process -n> Process :=
  fixpoint replicationBody

private theorem parallelReplicate_eq (p q : Process) :
    parallelReplicate (p, q) =
      fromHead (replicationHead parallelReplicate (p, q) (readHead p) (readHead q)) :=
  congrArg (· (p, q)) (fixpoint_unfold replicationBody.toContractiveHom)

noncomputable def replicate (p : Process) : Process := parallelReplicate (p, p)

/-- Interpret CCS compositionally in the first-order process domain. -/
noncomputable def denote : Term → Process
  | .nil => inactive
  | .tau p => actionPrefix .tau (denote p)
  | .actThen l p => actionPrefix (.visible l) (denote p)
  | .choice p q => choice (denote p, denote q)
  | .parallel p q => parallel (denote p, denote q)
  | .restrict c p => restrict c (denote p)
  | .replicate p => replicate (denote p)

local notation:65 p:66 " ∥ " q:65 => parallel (p, q)
local notation "server(" p ", " r ")" => parallelReplicate (p, r)

private theorem choice_complete (p q : Process) :
    fromHead (readHead (choice (p, q))) = choice (p, q) := by
  change fromHead (readHead (fromHead _)) = fromHead _
  rw [read_fromHead]

private theorem parallel_complete (p q : Process) :
    fromHead (readHead (p ∥ q)) = p ∥ q := by
  rw [parallel_eq p q, read_fromHead]

private theorem replication_complete (p q : Process) :
    fromHead (readHead (server(p, q))) = server(p, q) := by
  rw [parallelReplicate_eq p q, read_fromHead]

private theorem image_finite (hs : Finite s) (f : Target -n> Target) : Finite (image s f) :=
  hs.bind _ fun a _ => emit_finite true (a.1, f a.2)

private theorem syncs_finite (hs : Finite s) (ht : Finite t) (f : TargetMap) :
    Finite (syncs f s t) :=
  hs.bind _ fun _ _ => ht.bind _ fun _ _ => emit_finite _ _

private theorem parallelHead_finite (hs : Finite s) (ht : Finite t) (f) (pq) :
    Finite (parallelHead f pq s t) :=
  .union (image_finite hs _) (.union (image_finite ht _) (syncs_finite hs ht _))

private theorem replicationHead_finite (hs : Finite s) (ht : Finite t) (f) (pq) :
    Finite (replicationHead f pq s t) :=
  .union (image_finite hs _) (.union (image_finite ht _)
    (.union (syncs_finite hs ht _) (syncs_finite ht ht _)))

private theorem denote_head (p : Term) :
    ∃ s : Transitions, Finite s ∧ denote p = fromHead s := by
  induction p with
  | nil => exact ⟨none, .empty, rfl⟩
  | tau p _ => exact ⟨_, .singleton _, rfl⟩
  | actThen l p _ => exact ⟨_, .singleton _, rfl⟩
  | choice p q ihp ihq =>
    obtain ⟨s, hs, hp⟩ := ihp
    obtain ⟨t, ht, hq⟩ := ihq
    refine ⟨union s t, .union hs ht, ?_⟩
    change fromHead (union (readHead (denote p)) (readHead (denote q))) = _
    rw [hp, hq, read_fromHead, read_fromHead]
  | parallel p q ihp ihq =>
    obtain ⟨s, hs, hp⟩ := ihp
    obtain ⟨t, ht, hq⟩ := ihq
    refine ⟨parallelHead parallel (denote p, denote q) s t, parallelHead_finite hs ht _ _, ?_⟩
    change denote p ∥ denote q = _
    rw [parallel_eq, hp, hq, read_fromHead, read_fromHead]
  | restrict c p ih =>
    obtain ⟨s, hs, hp⟩ := ih
    refine ⟨restrictedHead c (restrict c) s, hs.bind _ (fun a _ => emit_finite _ _), ?_⟩
    change restrict c (denote p) = _
    rw [restrict_eq, hp, read_fromHead]
  | replicate p ih =>
    obtain ⟨s, hs, hp⟩ := ih
    refine ⟨replicationHead parallelReplicate (denote p, denote p) s s,
      replicationHead_finite hs hs _ _, ?_⟩
    change server(denote p, denote p) = _
    rw [parallelReplicate_eq, hp, read_fromHead]

private theorem denote_finite (p : Term) : Finite (readHead (denote p)) := by
  obtain ⟨s, hs, hp⟩ := denote_head p
  rwa [hp, read_fromHead]

/-- Observe a labeled transition in the first-order process domain. -/
def HasStep (p : Process) (l : StepLabel) (q : Process) : Prop :=
  match unfold p with
  | .inr (.inr s) => (l, Later.next q) ∈ s
  | _ => False

private theorem hasStep_readHead (p : Process) (l : StepLabel) (q : Process) :
    HasStep p l q ↔ mem (l, Later.next q) (readHead p) := by
  rcases h : unfold p with v | d | s <;> simp [HasStep, readHead, h]
  rfl

theorem hasStep_iff_trans [Sbi PROP] (p q : Process) (l : StepLabel) :
    HasStep p l q ↔ (⊢@{PROP} trans unfold p l (Later.next q)) := by
  rw [trans_valid_iff]
  rcases h : unfold p with v | d | s <;> simp [HasStep, h]

/-- Every CCS denotation, including one with replication, has a finite set of immediate
semantic transitions. -/
theorem denote_finite_steps (p : Term) :
    ∃ successors : List (StepLabel × Process),
      ∀ l q, HasStep (denote p) l q ↔ (l, q) ∈ successors := by
  obtain ⟨xs, hx⟩ := (denote_finite p).list
  refine ⟨xs.map fun e => (e.1, e.2.car), fun l q => ?_⟩
  rw [hasStep_readHead, hx, List.mem_map]
  constructor
  · intro hm
    exact ⟨(l, Later.next q), hm, rfl⟩
  · rintro ⟨⟨k, ⟨r⟩⟩, hm, he⟩
    cases he
    exact hm

@[simp] theorem hasStep_actionPrefix (l k : StepLabel) (p q : Process) :
    HasStep (actionPrefix l p) k q ↔ k = l ∧ q = p := by
  rw [hasStep_readHead, actionPrefix, read_fromHead]
  simp

@[simp] theorem noStep_inactive (l : StepLabel) (p : Process) : ¬ HasStep inactive l p := by
  rw [hasStep_readHead]
  change ¬ mem _ (readHead (fromHead none))
  simp [read_fromHead]

private theorem memN_emit (a e : Transition) (keep : Bool) (n : Nat) :
    memN a (emit keep e) n ↔ keep = true ∧ a ≡{n}≡ e := by
  cases keep <;> simp [emit]

private theorem mem_emit (a e : Transition) (keep : Bool) :
    mem a (emit keep e) ↔ keep = true ∧ a = e := by
  cases keep <;> simp [emit]

/-- An observation at index `n` fixes the label and compares the continuation below `n`. -/
private abbrev OffersAt (n : Nat) (p : Process) (l : StepLabel) (q : Process) : Prop :=
  memN (l, Later.next q) (readHead p) n

private theorem memN_image (f : Target -n> Target) (l : StepLabel) (q : Process) :
    memN (l, Later.next q) (image s f) n ↔
      ∃ r : Process, memN (l, Later.next r) s n ∧ DistLater n (f (Later.next r)).car q := by
  simp only [image, memN_bind, transform, emit, ite_true, memN_single]
  constructor
  · rintro ⟨⟨k, ⟨r⟩⟩, hr, h⟩
    have hk : l = k := OFE.Discrete.discrete (dist_fst h)
    subst k
    exact ⟨r, hr, DistLater.symm (dist_snd h)⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨(l, Later.next r), hr, dist_prod_ext .rfl (DistLater.symm h)⟩

private theorem memN_syncs (f : TargetMap) (l : StepLabel) (q : Process) :
    memN (l, Later.next q) (syncs f s t) n ↔
      l = .tau ∧ ∃ a b c, memN (.visible a, Later.next b) s n ∧
        memN (.visible a.op, Later.next c) t n ∧
        DistLater n (f (Later.next b, Later.next c)).car q := by
  simp only [syncs, memN_bind, syncLeft, syncRight, memN_emit]
  constructor
  · rintro ⟨⟨k, ⟨b⟩⟩, hb, ⟨j, ⟨c⟩⟩, hc, hsync, h⟩
    obtain ⟨a, rfl, rfl⟩ := (canSync_true k j).mp hsync
    exact ⟨OFE.Discrete.discrete (dist_fst h), a, b, c, hb, hc, DistLater.symm (dist_snd h)⟩
  · rintro ⟨rfl, a, b, c, hb, hc, h⟩
    exact ⟨_, hb, _, hc, (canSync_true _ _).mpr ⟨a, rfl, rfl⟩, dist_prod_ext .rfl (DistLater.symm h)⟩

private theorem offers_parallel (n : Nat) (p q : Process) (l : StepLabel) (t : Process) :
    OffersAt n (p ∥ q) l t ↔
      (∃ p', OffersAt n p l p' ∧ DistLater n (p' ∥ q) t) ∨
      (∃ q', OffersAt n q l q' ∧ DistLater n (p ∥ q') t) ∨
      (l = .tau ∧ ∃ a p' q', OffersAt n p (.visible a) p' ∧
        OffersAt n q (.visible a.op) q' ∧ DistLater n (p' ∥ q') t) := by
  have he := congrArg (fun x => readHead x) (parallel_eq p q)
  rw [read_fromHead] at he
  simp only [OffersAt, he, parallelHead, memN_union, memN_image, memN_syncs]
  rfl

private theorem offers_replication (n : Nat) (p r : Process) (l : StepLabel) (t : Process) :
    OffersAt n (server(p, r)) l t ↔
      (∃ p', OffersAt n p l p' ∧ DistLater n (server(p', r)) t) ∨
      (∃ r', OffersAt n r l r' ∧ DistLater n (server(p ∥ r', r)) t) ∨
      (l = .tau ∧ ∃ a p' r', OffersAt n p (.visible a) p' ∧ OffersAt n r (.visible a.op) r' ∧
        DistLater n (server(p' ∥ r', r)) t) ∨
      (l = .tau ∧ ∃ a r' r'', OffersAt n r (.visible a) r' ∧ OffersAt n r (.visible a.op) r'' ∧
        DistLater n (server(p ∥ (r' ∥ r''), r)) t) := by
  have he := congrArg (fun x => readHead x) (parallelReplicate_eq p r)
  rw [read_fromHead] at he
  simp only [OffersAt, he, replicationHead, memN_union, memN_image, memN_syncs]
  rfl

private theorem dist_of_offers {p q : Process}
    (hp : fromHead (readHead p) = p) (hq : fromHead (readHead q) = q)
    (h : ∀ l t, OffersAt n p l t ↔ OffersAt n q l t) : p ≡{n}≡ q := by
  rw [← hp, ← hq]
  apply fromHead.ne.ne
  apply dist_iff_memN.mpr
  rintro ⟨l, ⟨t⟩⟩
  exact h l t

section Algebra

private theorem below_of_later {P : Nat → Prop} (mono : ∀ {i j}, i ≤ j → P j → P i)
    (h : match n with | 0 => True | m + 1 => P m) (hm : m < n) : P m := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hm).elim
  | succ n => exact mono (Nat.le_of_lt_succ hm) h

private theorem parallel_commI [Sbi PROP] (p q : Process) :
    ⊢@{PROP} (p ∥ q) ≡ (q ∥ p) := by
  revert p q
  suffices h : ⊢@{PROP} ∀ (p q : Process), (p ∥ q) ≡ (q ∥ p) by
    intro p q
    iapply h $$ %p %q
  refine (entails_imp ?_).trans loeb
  sbi_unfold
  intro n ih p q
  have swap (x y : Process) : DistLater n (x ∥ y) (y ∥ x) :=
    fun m hm => below_of_later (fun hle h x y => (h x y).le hle) ih hm x y
  apply dist_of_offers (parallel_complete p q) (parallel_complete q p)
  have forward (p q : Process) (l : StepLabel) (t : Process) :
      OffersAt n (p ∥ q) l t → OffersAt n (q ∥ p) l t := by
    rw [offers_parallel, offers_parallel]
    rintro (⟨p', hp, ht⟩ | ⟨q', hq, ht⟩ | ⟨rfl, a, p', q', hp, hq, ht⟩)
    · exact Or.inr (Or.inl ⟨p', hp, DistLater.trans (swap q p') ht⟩)
    · exact Or.inl ⟨q', hq, DistLater.trans (swap q' p) ht⟩
    · exact Or.inr (Or.inr ⟨rfl, a.op, q', p', hq, by simpa using hp,
        DistLater.trans (swap q' p') ht⟩)
  exact fun l t => ⟨forward p q l t, forward q p l t⟩

theorem parallel_comm (p q : Process) : p ∥ q = q ∥ p :=
  internalEq_soundness (PROP := SiProp) _ _ (parallel_commI p q)

private theorem distLater_par {n : Nat} {p q r s : Process}
    (h₁ : DistLater n p q) (h₂ : DistLater n r s) : DistLater n (p ∥ r) (q ∥ s) :=
  fun m hm => parallel.ne.ne (dist_prod_ext (h₁ m hm) (h₂ m hm))

private theorem parallel_assocI [Sbi PROP] :
    ⊢@{PROP} ∀ (p q r : Process), ((p ∥ q) ∥ r) ≡ (p ∥ (q ∥ r)) := by
  refine (entails_imp ?_).trans loeb
  sbi_unfold
  intro n ih p q r
  have assoc (x y z : Process) : DistLater n ((x ∥ y) ∥ z) (x ∥ (y ∥ z)) :=
    fun m hm => below_of_later (fun hle h x y z => (h x y z).le hle) ih hm x y z
  apply dist_of_offers (parallel_complete (p ∥ q) r) (parallel_complete p (q ∥ r))
  intro l t
  rw [offers_parallel, offers_parallel]
  constructor
  · rintro (⟨u, hu, ht⟩ | ⟨r', hr, ht⟩ | ⟨rfl, a, u, r', hu, hr, ht⟩)
    · rcases (offers_parallel ..).mp hu with
        ⟨p', hp, he⟩ | ⟨q', hq, he⟩ | ⟨rfl, a, p', q', hp, hq, he⟩
      · exact Or.inl ⟨p', hp, DistLater.trans (DistLater.symm (assoc _ _ _)) (DistLater.trans (distLater_par he .rfl) ht)⟩
      · exact Or.inr (Or.inl ⟨q' ∥ r, (offers_parallel ..).mpr (Or.inl ⟨q', hq, .rfl⟩),
          DistLater.trans (DistLater.symm (assoc _ _ _)) (DistLater.trans (distLater_par he .rfl) ht)⟩)
      · exact Or.inr (Or.inr ⟨rfl, a, p', q' ∥ r, hp,
          (offers_parallel ..).mpr (Or.inl ⟨q', hq, .rfl⟩),
          DistLater.trans (DistLater.symm (assoc _ _ _)) (DistLater.trans (distLater_par he .rfl) ht)⟩)
    · exact Or.inr (Or.inl ⟨q ∥ r', (offers_parallel ..).mpr (Or.inr (Or.inl ⟨r', hr, .rfl⟩)),
        DistLater.trans (DistLater.symm (assoc _ _ _)) ht⟩)
    · rcases (offers_parallel ..).mp hu with
        ⟨p', hp, he⟩ | ⟨q', hq, he⟩ | ⟨hn, _⟩
      · exact Or.inr (Or.inr ⟨rfl, a, p', q ∥ r', hp,
          (offers_parallel ..).mpr (Or.inr (Or.inl ⟨r', hr, .rfl⟩)),
          DistLater.trans (DistLater.symm (assoc _ _ _)) (DistLater.trans (distLater_par he .rfl) ht)⟩)
      · exact Or.inr (Or.inl ⟨q' ∥ r', (offers_parallel ..).mpr (Or.inr (Or.inr
          ⟨rfl, a, q', r', hq, hr, .rfl⟩)),
          DistLater.trans (DistLater.symm (assoc _ _ _)) (DistLater.trans (distLater_par he .rfl) ht)⟩)
      · cases hn
  · rintro (⟨p', hp, ht⟩ | ⟨u, hu, ht⟩ | ⟨rfl, a, p', u, hp, hu, ht⟩)
    · exact Or.inl ⟨p' ∥ q, (offers_parallel ..).mpr (Or.inl ⟨p', hp, .rfl⟩),
        DistLater.trans (assoc _ _ _) ht⟩
    · rcases (offers_parallel ..).mp hu with
        ⟨q', hq, he⟩ | ⟨r', hr, he⟩ | ⟨rfl, a, q', r', hq, hr, he⟩
      · exact Or.inl ⟨p ∥ q', (offers_parallel ..).mpr (Or.inr (Or.inl ⟨q', hq, .rfl⟩)),
          DistLater.trans (assoc _ _ _) (DistLater.trans (distLater_par .rfl he) ht)⟩
      · exact Or.inr (Or.inl ⟨r', hr,
          DistLater.trans (assoc _ _ _) (DistLater.trans (distLater_par .rfl he) ht)⟩)
      · exact Or.inr (Or.inr ⟨rfl, a, p ∥ q', r',
          (offers_parallel ..).mpr (Or.inr (Or.inl ⟨q', hq, .rfl⟩)), hr,
          DistLater.trans (assoc _ _ _) (DistLater.trans (distLater_par .rfl he) ht)⟩)
    · rcases (offers_parallel ..).mp hu with
        ⟨q', hq, he⟩ | ⟨r', hr, he⟩ | ⟨hn, _⟩
      · exact Or.inl ⟨p' ∥ q', (offers_parallel ..).mpr (Or.inr (Or.inr
          ⟨rfl, a, p', q', hp, hq, .rfl⟩)),
          DistLater.trans (assoc _ _ _) (DistLater.trans (distLater_par .rfl he) ht)⟩
      · exact Or.inr (Or.inr ⟨rfl, a, p' ∥ q, r', (offers_parallel ..).mpr (Or.inl ⟨p', hp, .rfl⟩), hr,
          DistLater.trans (assoc _ _ _) (DistLater.trans (distLater_par .rfl he) ht)⟩)
      · cases hn

theorem parallel_assoc (p q r : Process) : (p ∥ q) ∥ r = p ∥ (q ∥ r) :=
  internalEq_soundness (PROP := SiProp) _ _ (by iapply parallel_assocI $$ %p %q %r)

private theorem distLater_server {p q r : Process} (h : DistLater n p q) :
    DistLater n (server(p, r)) (server(q, r)) :=
  fun m hm => parallelReplicate.ne.ne (dist_prod_ext (h m hm) .rfl)

-- Moving a process inside the persistent server gives the same guarded continuations.
private theorem parallel_serverI [Sbi PROP] :
    ⊢@{PROP} ∀ (p q r : Process), (p ∥ server(q, r)) ≡ server(p ∥ q, r) := by
  refine (entails_imp ?_).trans loeb
  sbi_unfold
  intro n ih p q r
  have move (x y : Process) : DistLater n (x ∥ server(y, r)) (server(x ∥ y, r)) :=
    fun m hm => below_of_later (fun hle h x y z => (h x y z).le hle) ih hm x y r
  apply dist_of_offers (parallel_complete p (server(q, r))) (replication_complete (p ∥ q) r)
  intro l t
  rw [offers_parallel, offers_replication]
  constructor
  · rintro (⟨p', hp, ht⟩ | ⟨u, hu, ht⟩ | ⟨rfl, a, p', u, hp, hu, ht⟩)
    · exact Or.inl ⟨p' ∥ q, (offers_parallel ..).mpr (Or.inl ⟨p', hp, .rfl⟩),
        DistLater.trans (DistLater.symm (move _ _)) ht⟩
    · rcases (offers_replication ..).mp hu with
        ⟨q', hq, he⟩ | ⟨r', hr, he⟩ | ⟨rfl, a, q', r', hq, hr, he⟩ |
        ⟨rfl, a, r', r'', hr, hr', he⟩
      · exact Or.inl ⟨p ∥ q', (offers_parallel ..).mpr (Or.inr (Or.inl ⟨q', hq, .rfl⟩)),
          DistLater.trans (DistLater.symm (move _ _)) (DistLater.trans (distLater_par .rfl he) ht)⟩
      · refine Or.inr (Or.inl ⟨r', hr, ?_⟩)
        rw [parallel_assoc]
        exact DistLater.trans (DistLater.symm (move _ _)) (DistLater.trans (distLater_par .rfl he) ht)
      · refine Or.inr (Or.inr (Or.inl ⟨rfl, a, p ∥ q', r',
          (offers_parallel ..).mpr (Or.inr (Or.inl ⟨q', hq, .rfl⟩)), hr, ?_⟩))
        rw [parallel_assoc]
        exact DistLater.trans (DistLater.symm (move _ _)) (DistLater.trans (distLater_par .rfl he) ht)
      · refine Or.inr (Or.inr (Or.inr ⟨rfl, a, r', r'', hr, hr', ?_⟩))
        rw [parallel_assoc]
        exact DistLater.trans (DistLater.symm (move _ _)) (DistLater.trans (distLater_par .rfl he) ht)
    · rcases (offers_replication ..).mp hu with
        ⟨q', hq, he⟩ | ⟨r', hr, he⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
      · exact Or.inl ⟨p' ∥ q', (offers_parallel ..).mpr (Or.inr (Or.inr ⟨rfl, a, p', q', hp, hq, .rfl⟩)),
          DistLater.trans (DistLater.symm (move _ _)) (DistLater.trans (distLater_par .rfl he) ht)⟩
      · refine Or.inr (Or.inr (Or.inl ⟨rfl, a, p' ∥ q, r',
          (offers_parallel ..).mpr (Or.inl ⟨p', hp, .rfl⟩), hr, ?_⟩))
        rw [parallel_assoc]
        exact DistLater.trans (DistLater.symm (move _ _)) (DistLater.trans (distLater_par .rfl he) ht)
      · cases hn
      · cases hn
  · rintro (⟨u, hu, ht⟩ | ⟨r', hr, ht⟩ | ⟨rfl, a, u, r', hu, hr, ht⟩ |
      ⟨rfl, a, r', r'', hr, hr', ht⟩)
    · rcases (offers_parallel ..).mp hu with
        ⟨p', hp, he⟩ | ⟨q', hq, he⟩ | ⟨rfl, a, p', q', hp, hq, he⟩
      · exact Or.inl ⟨p', hp, DistLater.trans (move _ _) (DistLater.trans (distLater_server he) ht)⟩
      · exact Or.inr (Or.inl ⟨server(q', r), (offers_replication ..).mpr (Or.inl ⟨q', hq, .rfl⟩),
          DistLater.trans (move _ _) (DistLater.trans (distLater_server he) ht)⟩)
      · exact Or.inr (Or.inr ⟨rfl, a, p', server(q', r), hp,
          (offers_replication ..).mpr (Or.inl ⟨q', hq, .rfl⟩),
          DistLater.trans (move _ _) (DistLater.trans (distLater_server he) ht)⟩)
    · refine Or.inr (Or.inl ⟨server(q ∥ r', r),
        (offers_replication ..).mpr (Or.inr (Or.inl ⟨r', hr, .rfl⟩)), ?_⟩)
      rw [parallel_assoc] at ht
      exact DistLater.trans (move _ _) ht
    · rcases (offers_parallel ..).mp hu with
        ⟨p', hp, he⟩ | ⟨q', hq, he⟩ | ⟨hn, _⟩
      · refine Or.inr (Or.inr ⟨rfl, a, p', server(q ∥ r', r), hp,
          (offers_replication ..).mpr (Or.inr (Or.inl ⟨r', hr, .rfl⟩)), ?_⟩)
        exact DistLater.trans (move _ _) (by
          rw [← parallel_assoc]
          exact DistLater.trans (distLater_server (distLater_par he .rfl)) ht)
      · refine Or.inr (Or.inl ⟨server(q' ∥ r', r),
          (offers_replication ..).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, a, q', r', hq, hr, .rfl⟩))), ?_⟩)
        exact DistLater.trans (move _ _) (by
          rw [← parallel_assoc]
          exact DistLater.trans (distLater_server (distLater_par he .rfl)) ht)
      · cases hn
    · refine Or.inr (Or.inl ⟨server(q ∥ (r' ∥ r''), r),
        (offers_replication ..).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, a, r', r'', hr, hr', .rfl⟩))), ?_⟩)
      rw [parallel_assoc] at ht
      exact DistLater.trans (move _ _) ht

private theorem parallel_server (p q r : Process) : p ∥ server(q, r) = server(p ∥ q, r) :=
  internalEq_soundness (PROP := SiProp) _ _ (by iapply parallel_serverI $$ %p %q %r)

-- A copy supplied by the server can also be taken from the ordinary parallel component.
private theorem server_absorbI [Sbi PROP] :
    ⊢@{PROP} ∀ (p r : Process), server(p ∥ r, r) ≡ server(p, r) := by
  refine (entails_imp ?_).trans loeb
  sbi_unfold
  intro n ih p r
  have absorb (x : Process) : DistLater n (server(x ∥ r, r)) (server(x, r)) :=
    fun m hm => below_of_later (fun hle h x y => (h x y).le hle) ih hm x r
  have rotate (x y : Process) : (x ∥ r) ∥ y = (x ∥ y) ∥ r := by
    rw [parallel_assoc x r y, parallel_comm r y, ← parallel_assoc]
  apply dist_of_offers (replication_complete (p ∥ r) r) (replication_complete p r)
  intro l t
  rw [offers_replication, offers_replication]
  constructor
  · rintro (⟨u, hu, ht⟩ | ⟨r', hr, ht⟩ | ⟨rfl, a, u, r', hu, hr, ht⟩ |
      ⟨rfl, a, r', r'', hr, hr', ht⟩)
    · rcases (offers_parallel ..).mp hu with
        ⟨p', hp, he⟩ | ⟨r', hr, he⟩ | ⟨rfl, a, p', r', hp, hr, he⟩
      · exact Or.inl ⟨p', hp, DistLater.trans (DistLater.symm (absorb _))
          (DistLater.trans (distLater_server he) ht)⟩
      · exact Or.inr (Or.inl ⟨r', hr, DistLater.trans (distLater_server he) ht⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, a, p', r', hp, hr, DistLater.trans (distLater_server he) ht⟩))
    · rw [rotate] at ht
      exact Or.inr (Or.inl ⟨r', hr, DistLater.trans (DistLater.symm (absorb _)) ht⟩)
    · rcases (offers_parallel ..).mp hu with
        ⟨p', hp, he⟩ | ⟨r'', hr', he⟩ | ⟨hn, _⟩
      · refine Or.inr (Or.inr (Or.inl ⟨rfl, a, p', r', hp, hr, DistLater.trans
          (DistLater.symm (absorb _)) ?_⟩))
        rw [← rotate]
        exact DistLater.trans (distLater_server (distLater_par he .rfl)) ht
      · refine Or.inr (Or.inr (Or.inr ⟨rfl, a, r'', r', hr', hr, ?_⟩))
        rw [← parallel_assoc]
        exact DistLater.trans (distLater_server (distLater_par he .rfl)) ht
      · cases hn
    · rw [rotate] at ht
      exact Or.inr (Or.inr (Or.inr ⟨rfl, a, r', r'', hr, hr',
        DistLater.trans (DistLater.symm (absorb _)) ht⟩))
  · rintro (⟨p', hp, ht⟩ | ⟨r', hr, ht⟩ | ⟨rfl, a, p', r', hp, hr, ht⟩ |
      ⟨rfl, a, r', r'', hr, hr', ht⟩)
    · exact Or.inl ⟨p' ∥ r, (offers_parallel ..).mpr (Or.inl ⟨p', hp, .rfl⟩),
        DistLater.trans (absorb _) ht⟩
    · exact Or.inl ⟨p ∥ r', (offers_parallel ..).mpr (Or.inr (Or.inl ⟨r', hr, .rfl⟩)), ht⟩
    · exact Or.inl ⟨p' ∥ r', (offers_parallel ..).mpr (Or.inr (Or.inr
        ⟨rfl, a, p', r', hp, hr, .rfl⟩)), ht⟩
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, a, p ∥ r', r'',
        (offers_parallel ..).mpr (Or.inr (Or.inl ⟨r', hr, .rfl⟩)), hr', ?_⟩))
      rw [parallel_assoc]
      exact ht

private theorem server_absorb (p r : Process) : server(p ∥ r, r) = server(p, r) :=
  internalEq_soundness (PROP := SiProp) _ _ (by iapply server_absorbI $$ %p %r)

/-- Running alongside a replica agrees with the mixed process-server operator. -/
theorem parallel_replicate (p r : Process) : p ∥ replicate r = parallelReplicate (p, r) := by
  rw [replicate, parallel_server, server_absorb]

/-- Replication is equal to itself in parallel with a fresh copy. -/
theorem replicate_unfold (p : Process) : replicate p = replicate p ∥ p := by
  rw [parallel_comm, parallel_replicate]
  rfl

private theorem read_choice (p q : Process) :
    readHead (choice (p, q)) = union (readHead p) (readHead q) := read_fromHead _

private theorem choice_commI [Sbi PROP] (p q : Process) :
    ⊢@{PROP} choice (p, q) ≡ choice (q, p) := by
  sbi_unfold
  intro n
  apply dist_of_offers (choice_complete p q) (choice_complete q p)
  intro l t
  simp only [OffersAt, read_choice, memN_union]
  exact or_comm

theorem choice_comm (p q : Process) : choice (p, q) = choice (q, p) :=
  internalEq_soundness (PROP := SiProp) _ _ (choice_commI p q)

private theorem choice_assocI [Sbi PROP] (p q r : Process) :
    ⊢@{PROP} choice (choice (p, q), r) ≡ choice (p, choice (q, r)) := by
  sbi_unfold
  intro n
  apply dist_of_offers (choice_complete (choice (p, q)) r) (choice_complete p (choice (q, r)))
  intro l t
  simp only [OffersAt, read_choice, memN_union]
  exact or_assoc

theorem choice_assoc (p q r : Process) :
    choice (choice (p, q), r) = choice (p, choice (q, r)) :=
  internalEq_soundness (PROP := SiProp) _ _ (choice_assocI p q r)

theorem denote_choice_comm (p q : Term) : denote (.choice p q) = denote (.choice q p) :=
  choice_comm (denote p) (denote q)

theorem denote_choice_assoc (p q r : Term) :
    denote (.choice (.choice p q) r) = denote (.choice p (.choice q r)) :=
  choice_assoc (denote p) (denote q) (denote r)

private theorem denote_complete (p : Term) : fromHead (readHead (denote p)) = denote p := by
  obtain ⟨s, _, h⟩ := denote_head p
  rw [h, read_fromHead]

private theorem denote_choice_nilI [Sbi PROP] (p : Term) :
    ⊢@{PROP} denote (.choice p .nil) ≡ denote p := by
  sbi_unfold
  intro n
  apply dist_of_offers (choice_complete (denote p) inactive) (denote_complete p)
  intro l t
  have hnil : readHead inactive = none := read_fromHead (none : Transitions)
  simp [OffersAt, read_choice, hnil]

theorem denote_choice_nil (p : Term) : denote (.choice p .nil) = denote p :=
  internalEq_soundness (PROP := SiProp) _ _ (denote_choice_nilI p)

private theorem denote_choice_idemI [Sbi PROP] (p : Term) :
    ⊢@{PROP} denote (.choice p p) ≡ denote p := by
  sbi_unfold
  intro n
  apply dist_of_offers (choice_complete (denote p) (denote p)) (denote_complete p)
  intro l t
  simp [OffersAt, read_choice]

theorem denote_choice_idem (p : Term) : denote (.choice p p) = denote p :=
  internalEq_soundness (PROP := SiProp) _ _ (denote_choice_idemI p)

end Algebra

section FullAbstraction

private theorem mem_image (hs : Finite s) (f : Target -n> Target) (l : StepLabel) (q : Process) :
    mem (l, Later.next q) (image s f) ↔
      ∃ r : Process, mem (l, Later.next r) s ∧ q = (f (Later.next r)).car := by
  rw [image, hs.mem_bind]
  simp only [transform, emit, ite_true, mem_single, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨k, ⟨r⟩⟩, hr, rfl, he⟩
    exact ⟨r, hr, congrArg Later.car he⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨(l, Later.next r), hr, rfl, by cases f (Later.next r); rfl⟩

private theorem mem_syncs (hs : Finite s) (ht : Finite t) (f : TargetMap) (l : StepLabel) (q : Process) :
    mem (l, Later.next q) (syncs f s t) ↔
      l = .tau ∧ ∃ a b c, mem (.visible a, Later.next b) s ∧
        mem (.visible a.op, Later.next c) t ∧ q = (f (Later.next b, Later.next c)).car := by
  rw [syncs, hs.mem_bind]
  simp only [syncLeft, ht.mem_bind, syncRight, mem_emit, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨k, ⟨b⟩⟩, hb, ⟨j, ⟨c⟩⟩, hc, hsync, rfl, h⟩
    obtain ⟨a, rfl, rfl⟩ := (canSync_true k j).mp hsync
    exact ⟨rfl, a, b, c, hb, hc, congrArg Later.car h⟩
  · rintro ⟨rfl, a, b, c, hb, hc, rfl⟩
    exact ⟨_, hb, _, hc, (canSync_true _ _).mpr ⟨a, rfl, rfl⟩, rfl, by
      cases f (Later.next b, Later.next c); rfl⟩

private theorem hasStep_choice (p q : Process) (l : StepLabel) (t : Process) :
    HasStep (choice (p, q)) l t ↔ HasStep p l t ∨ HasStep q l t := by
  simp only [hasStep_readHead, read_choice, mem_union]

private theorem hasStep_parallel {p q : Process} (hp : Finite (readHead p))
    (hq : Finite (readHead q)) (l : StepLabel) (t : Process) :
    HasStep (p ∥ q) l t ↔
      (∃ p', HasStep p l p' ∧ t = p' ∥ q) ∨
      (∃ q', HasStep q l q' ∧ t = p ∥ q') ∨
      (l = .tau ∧ ∃ a p' q', HasStep p (.visible a) p' ∧
        HasStep q (.visible a.op) q' ∧ t = p' ∥ q') := by
  have he := congrArg (fun x => readHead x) (parallel_eq p q)
  rw [read_fromHead] at he
  simp only [hasStep_readHead, he, parallelHead, mem_union, mem_image hp, mem_image hq,
    mem_syncs hp hq]
  rfl

private theorem hasStep_restrict {p : Process} (hp : Finite (readHead p))
    (c : chan) (l : StepLabel) (t : Process) :
    HasStep (restrict c p) l t ↔ l.usesChannel c = false ∧
      ∃ p', HasStep p l p' ∧ t = restrict c p' := by
  have he := congrArg (fun x => readHead x) (restrict_eq c p)
  rw [read_fromHead] at he
  simp only [hasStep_readHead, he, restrictedHead, hp.mem_bind, transform, mem_emit,
    Prod.mk.injEq, allowed]
  constructor
  · rintro ⟨⟨k, ⟨r⟩⟩, hr, hk, rfl, he⟩
    exact ⟨by simpa using hk, r, hr, congrArg Later.car he⟩
  · rintro ⟨h, r, hr, rfl⟩
    exact ⟨(l, Later.next r), hr, by simpa using h, rfl, rfl⟩

private theorem hasStep_server {p q : Process} (hp : Finite (readHead p))
    (hq : Finite (readHead q)) (l : StepLabel) (t : Process) :
    HasStep (server(p, q)) l t ↔
      (∃ p', HasStep p l p' ∧ t = server(p', q)) ∨
      (∃ q', HasStep q l q' ∧ t = server(p ∥ q', q)) ∨
      (l = .tau ∧ ∃ a p' q', HasStep p (.visible a) p' ∧ HasStep q (.visible a.op) q' ∧
        t = server(p' ∥ q', q)) ∨
      (l = .tau ∧ ∃ a q' q'', HasStep q (.visible a) q' ∧ HasStep q (.visible a.op) q'' ∧
        t = server(p ∥ (q' ∥ q''), q)) := by
  have he := congrArg (fun x => readHead x) (parallelReplicate_eq p q)
  rw [read_fromHead] at he
  simp only [hasStep_readHead, he, replicationHead, mem_union, mem_image hp, mem_image hq,
    mem_syncs hp hq, mem_syncs hq hq]
  rfl

/-- Every operational step is a semantic transition with the denotation of its target. -/
theorem denote_preserves_step (h : Step p l q) : HasStep (denote p) l (denote q) := by
  induction h with
  | act => exact (hasStep_actionPrefix ..).mpr ⟨rfl, rfl⟩
  | silent => exact (hasStep_actionPrefix ..).mpr ⟨rfl, rfl⟩
  | choiceLeft _ ih => exact (hasStep_choice ..).mpr (Or.inl ih)
  | choiceRight _ ih => exact (hasStep_choice ..).mpr (Or.inr ih)
  | parallelLeft _ ih =>
    exact (hasStep_parallel (denote_finite _) (denote_finite _) ..).mpr (Or.inl ⟨_, ih, rfl⟩)
  | parallelRight _ ih =>
    exact (hasStep_parallel (denote_finite _) (denote_finite _) ..).mpr (Or.inr (Or.inl ⟨_, ih, rfl⟩))
  | synchronize _ _ ih ih' =>
    exact (hasStep_parallel (denote_finite _) (denote_finite _) ..).mpr
      (Or.inr (Or.inr ⟨rfl, _, _, _, ih, ih', rfl⟩))
  | restrict _ h ih => exact (hasStep_restrict (denote_finite _) ..).mpr ⟨h, _, ih, rfl⟩
  | replicate h ih =>
    rename_i p l q
    change HasStep (denote p ∥ replicate (denote p)) l (denote q) at ih
    change HasStep (replicate (denote p)) l (denote q)
    rwa [parallel_replicate, ← replicate] at ih

/-- Each semantic transition of a CCS denotation comes from a CCS derivation. -/
theorem denote_reflects_step (p : Term) (h : HasStep (denote p) l t) :
    ∃ q, Step p l q ∧ t = denote q := by
  induction p generalizing l t with
  | nil => exact (noStep_inactive l t h).elim
  | tau p _ =>
    obtain ⟨rfl, rfl⟩ := (hasStep_actionPrefix ..).mp h
    exact ⟨p, .silent, rfl⟩
  | actThen a p _ =>
    obtain ⟨rfl, rfl⟩ := (hasStep_actionPrefix ..).mp h
    exact ⟨p, .act, rfl⟩
  | choice p q ihp ihq =>
    rcases (hasStep_choice (denote p) (denote q) ..).mp h with hp | hq
    · obtain ⟨p', hp', rfl⟩ := ihp hp
      exact ⟨p', .choiceLeft hp', rfl⟩
    · obtain ⟨q', hq', rfl⟩ := ihq hq
      exact ⟨q', .choiceRight hq', rfl⟩
  | parallel p q ihp ihq =>
    rcases (hasStep_parallel (denote_finite p) (denote_finite q) ..).mp h with
      ⟨u, hp, rfl⟩ | ⟨v, hq, rfl⟩ | ⟨rfl, a, u, v, hp, hq, rfl⟩
    · obtain ⟨p', hp', rfl⟩ := ihp hp
      exact ⟨_, .parallelLeft hp', rfl⟩
    · obtain ⟨q', hq', rfl⟩ := ihq hq
      exact ⟨_, .parallelRight hq', rfl⟩
    · obtain ⟨p', hp', rfl⟩ := ihp hp
      obtain ⟨q', hq', rfl⟩ := ihq hq
      exact ⟨_, .synchronize hp' hq', rfl⟩
  | restrict c p ih =>
    obtain ⟨hc, r, hr, rfl⟩ := (hasStep_restrict (denote_finite p) ..).mp h
    obtain ⟨q, hq, rfl⟩ := ih hr
    exact ⟨_, .restrict hq hc, rfl⟩
  | replicate p ih =>
    rcases (hasStep_server (denote_finite p) (denote_finite p) ..).mp h with
      ⟨u, hp, rfl⟩ | ⟨u, hp, rfl⟩ | ⟨rfl, a, u, v, hp, hq, rfl⟩ |
      ⟨rfl, a, u, v, hp, hq, rfl⟩
    · obtain ⟨p', hp', rfl⟩ := ih hp
      exact ⟨_, .replicate (.parallelLeft hp'), (parallel_replicate ..).symm⟩
    · obtain ⟨p', hp', rfl⟩ := ih hp
      refine ⟨_, .replicate (.parallelRight (.replicate (.parallelLeft hp'))), ?_⟩
      simp only [denote, ← parallel_replicate, parallel_assoc]
    · obtain ⟨p', hp', rfl⟩ := ih hp
      obtain ⟨q', hq', rfl⟩ := ih hq
      refine ⟨_, .replicate (.synchronize hp' (.replicate (.parallelLeft hq'))), ?_⟩
      simp only [denote, ← parallel_replicate, parallel_assoc]
    · obtain ⟨p', hp', rfl⟩ := ih hp
      obtain ⟨q', hq', rfl⟩ := ih hq
      refine ⟨_, .replicate (.parallelRight (.replicate (.synchronize hp'
        (.replicate (.parallelLeft hq'))))), ?_⟩
      simp only [denote, ← parallel_replicate, parallel_assoc]

theorem denote_step_iff (p : Term) (l : StepLabel) (r : Process) :
    HasStep (denote p) l r ↔ ∃ q, Step p l q ∧ r = denote q :=
  ⟨denote_reflects_step p, fun ⟨_, h, hr⟩ => hr ▸ denote_preserves_step h⟩

private theorem match_offer {R : Term → Term → Prop}
    (hR : StrongSimulation R) (hpq : R p q)
    (ih : ∀ p' q', R p' q' → DistLater n (denote p') (denote q'))
    (h : OffersAt n (denote p) l r) : OffersAt n (denote q) l r := by
  obtain ⟨⟨k, ⟨s⟩⟩, hs, hrs⟩ := ((denote_finite p).memN_iff ..).mp h
  have hl : l = k := OFE.Discrete.discrete (dist_fst hrs)
  subst k
  obtain ⟨p', hp', rfl⟩ := denote_reflects_step p ((hasStep_readHead ..).mpr hs)
  obtain ⟨q', hq', hrel⟩ := hR hpq hp'
  have ht := (hasStep_readHead ..).mp (denote_preserves_step hq') n
  exact (memN_congr (dist_prod_ext .rfl
    (DistLater.trans (dist_snd hrs) (ih p' q' hrel))) .rfl).mpr ht

/-- Löb induction on the matching continuations of related CCS terms. -/
theorem denote_eq_of_bisimulationI [Sbi PROP] (R : Term → Term → Prop)
    (hR : StrongBisimulation R) :
    ⊢@{PROP} ∀ (p q : Term), ⌜R p q⌝ → denote p ≡ denote q := by
  refine (entails_imp ?_).trans loeb
  sbi_unfold
  intro n ih p q hpq
  have hnext (p' q' : Term) (h : R p' q') : DistLater n (denote p') (denote q') :=
    fun k hk => below_of_later (fun hle h p q j hj hrel => h p q j (Nat.le_trans hj hle) hrel)
      ih hk p' q' k (Nat.le_refl k) h
  apply dist_of_offers (denote_complete p) (denote_complete q)
  intro l t
  exact ⟨match_offer hR.1 hpq hnext,
    match_offer hR.2 hpq (fun q' p' h => DistLater.symm (hnext p' q' h))⟩

theorem denote_eq_of_strongBisimilar {p q : Term} (h : StrongBisimilar p q) : denote p = denote q := by
  obtain ⟨R, hR, hpq⟩ := h
  apply internalEq_soundness (PROP := SiProp)
  iapply denote_eq_of_bisimulationI R hR $$ %p %q %hpq

/-- Equality in the process COFE is fully abstract for operational strong bisimilarity. -/
theorem denote_eq_iff_strongBisimilar (p q : Term) :
    denote p = denote q ↔ StrongBisimilar p q := by
  refine ⟨fun h => ⟨fun p q => denote p = denote q, ⟨?_, ?_⟩, h⟩, denote_eq_of_strongBisimilar⟩
  · intro p q hpq l p' hp'
    have h := denote_preserves_step hp'
    rw [hpq] at h
    obtain ⟨q', hq', he⟩ := denote_reflects_step q h
    exact ⟨q', hq', he⟩
  · intro p q hqp l p' hp'
    have h := denote_preserves_step hp'
    rw [← hqp] at h
    obtain ⟨q', hq', he⟩ := denote_reflects_step q h
    exact ⟨q', hq', he.symm⟩

/-- The internal bisimulation on processes agrees with the operational one at validity. -/
theorem denote_bisimilar_iff [Sbi PROP] [BILaterContractive PROP] (p q : Term) :
    (⊢@{PROP} bisimilar unfold unfold (denote p) (denote q)) ↔ StrongBisimilar p q := by
  constructor
  · intro h
    exact (denote_eq_iff_strongBisimilar p q).mp
      (internalEq_soundness (PROP := PROP) _ _ (h.trans (proc_bisimilar_equal _ _).mp))
  · intro h
    exact (internalEq.of_equiv (denote_eq_of_strongBisimilar h)).trans
      (proc_bisimilar_equal _ _).mpr

/-- Parallel composition with the inactive CCS term is a right unit on CCS denotations. -/
theorem denote_parallel_nil (p : Term) : denote (.parallel p .nil) = denote p := by
  apply denote_eq_of_strongBisimilar
  refine ⟨fun s t => s = .parallel t .nil, ⟨?_, ?_⟩, rfl⟩
  · rintro _ q rfl l s hs
    cases hs with
    | parallelLeft h => exact ⟨_, h, rfl⟩
    | parallelRight h => cases h
    | synchronize _ h => cases h
  · rintro p _ rfl l p' hp'
    exact ⟨_, .parallelLeft hp', rfl⟩

/-- In the reference example restriction leaves exactly the synchronization and the
send on the other channel. -/
theorem denote_ex_step (p q : Term) (l : StepLabel) (r : Process) :
    HasStep (denote (ex p q)) l r ↔
      (l = .tau ∧ r = denote (.restrict "a" (.parallel p q))) ∨
      (l = .visible (.Send "b") ∧
        r = denote (.restrict "a" (.parallel .nil (.actThen (.Rcv "a") q)))) := by
  rw [denote_step_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases ex_step p q s l hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, ex_tau p q, rfl⟩
    · exact ⟨_, ex_send p q, rfl⟩

theorem denote_ex_correspondence (p q : Term) (l : StepLabel) (r : Process) :
    HasStep (denote (ex p q)) l r ↔ ∃ t, Step (ex p q) l t ∧ r = denote t :=
  denote_step_iff (ex p q) l r

/-- Two fresh copies can synchronize even when the process accompanying the server is inactive. -/
theorem parallelReplicate_fresh_sync (c : chan) :
    let server := choice (actionPrefix (.visible (.Send c)) inactive,
      actionPrefix (.visible (.Rcv c)) inactive)
    HasStep (parallelReplicate (inactive, server)) .tau (parallelReplicate (inactive, server)) := by
  let q := choice (actionPrefix (.visible (.Send c)) inactive,
    actionPrefix (.visible (.Rcv c)) inactive)
  have he : readHead inactive = none := read_fromHead (none : Transitions)
  have hq : Finite (readHead q) := by
    simp only [q, read_choice, actionPrefix, read_fromHead]
    exact .union (.singleton _) (.singleton _)
  have hp : Finite (readHead inactive) := he ▸ .empty
  have par_nil : inactive ∥ inactive = inactive := by
    simp [parallel_eq inactive inactive, he, parallelHead, image, syncs, union, fromHead]
  change HasStep (server(inactive, q)) .tau (server(inactive, q))
  apply (hasStep_server hp hq ..).mpr
  refine Or.inr (Or.inr (Or.inr ⟨rfl, .Send c, inactive, inactive, ?_, ?_, ?_⟩))
  · exact (hasStep_choice ..).mpr (Or.inl ((hasStep_actionPrefix ..).mpr ⟨rfl, rfl⟩))
  · exact (hasStep_choice ..).mpr (Or.inr ((hasStep_actionPrefix ..).mpr ⟨rfl, rfl⟩))
  · simp only [par_nil]

end FullAbstraction


end GCCS

section WeakestPre

noncomputable abbrev one_succ (a : Label) (p : Proc Value Label) :=
  Hyperspace.singleton (a, Later.next p)

noncomputable def act (a : Label) (p : Proc Value Label) : Proc Value Label :=
  Proc.Branch (one_succ a p)

noncomputable def choose (a : Label) (p q : Proc Value Label) : Proc Value Label :=
  Proc.Branch (one_succ a p ∪ one_succ a q)

noncomputable def branch (a b : Label) (p q : Proc Value Label) : Proc Value Label :=
  Proc.Branch (one_succ a p ∪ one_succ b q)

/-- `act` is contractive: the recursive occurrence is guarded by `Later`. -/
instance act_contractive (a : Label) :
    Contractive (act (Value := Value) a) where
  distLater_dist := by
    intro n p q H
    apply fold.ne.ne
    apply dist_inr
    apply dist_inr
    apply Hyperspace.singleton_ne.ne
    constructor
    · exact Dist.rfl
    · exact NextContractive.distLater_dist H

/-- A process that loops forever, repeatedly performing action `a`. -/
noncomputable def loop (a : Label) : Proc Value Label :=
  fixpoint (act a)

theorem loop_unfold (a : Label) :
    loop (Value := Value) a = act a (loop a) := by
  unfold loop
  exact fixpoint_unfold (f := (act a).toContractiveHom)

/-- Wait `k` steps (performing `a` each time), then terminate with `v`. -/
noncomputable def wait (a : Label) : Nat → Value → Proc Value Label
  | 0, v => Proc.Ret v
  | k + 1, v => act a (wait a k v)

/-! ## Weakest precondition -/

variable {GF : BundledGFunctors}
local bi (IProp GF)

/- TODO:: record the transition labels prefix and test it after transition -/

/-- The guarded functional defining the weakest precondition.  A value satisfies the
postcondition, and every possible step must satisfy the precondition of its target. -/
noncomputable def wpa_pre (P : Value → IProp GF) (wp : Proc Value Label → IProp GF)
    (p : Proc Value Label) : IProp GF :=
  match unfold p with
  | .inl v => P v
  | .inr (.inl q) => iprop(▷ wp q.car)
  | .inr (.inr s) => iprop(∀ (a : Label) (q : Later (Proc Value Label)),
      ⌜(a, q) ∈ s⌝ -∗ ▷ wp q.car)

/-- `wp_F P` is contractive because the recursive call is under `▷`. -/
instance wpa_pre_contractive (P : Value → IProp GF) :
    Contractive (wpa_pre (Label := Label) P) where
  distLater_dist := by
    intro n wp wp' H p
    unfold wpa_pre
    split
    · exact .rfl
    · exact Contractive.distLater_dist (fun m hm => H m hm _)
    · refine forall_ne fun a => ?_
      refine forall_ne fun q => ?_
      refine wand_ne.ne .rfl ?_
      exact Contractive.distLater_dist (fun m hm => H m hm q.car)

/-- The weakest precondition: if a run of `p` ends in a value `v`, then `P v` holds. -/
noncomputable def wpa (p : Proc Value Label) (P : Value → IProp GF) : IProp GF :=
  fixpoint (wpa_pre P) p

/-- The weakest precondition specialized to a pure postcondition. -/
noncomputable abbrev wpaPure (p : Proc Value Label) (P : Value → Prop) : IProp GF :=
  wpa p (fun v => iprop(⌜P v⌝))

theorem wpa_unfold (p : Proc Value Label) (P : Value → IProp GF) :
    wpa p P = wpa_pre P (fun q => wpa q P) p := by
  unfold wpa
  exact congrArg (fun f => f p) (fixpoint_unfold (f := (wpa_pre P).toContractiveHom))

/-- A value satisfies its postcondition immediately. -/
theorem wpa_tick (p : Proc Value Label) (P : Value → IProp GF) :
    wpa (Proc.Tick p) P = iprop(▷ wpa p P) := by
  conv => lhs; rw [wpa_unfold]
  simp [wpa_pre, Proc.Tick, Proc.Tau, unfold_fold]

theorem wpa_ret (v : Value) (P : Value → IProp GF) :
    wpa (Proc.Ret (Label := Label) v) P = P v := by
  conv => lhs; rw [wpa_unfold]
  simp [wpa_pre, Proc.Ret, unfold_fold]

/-- The unfolding of the weakest precondition of a prefixed process. -/
theorem wpa_act (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    wpa (act a p) P =
      iprop(∀ (b : Label) (q : Later (Proc Value Label)),
        ⌜(b, q) ∈ Hyperspace.singleton (a, Later.next p)⌝ -∗ ▷ wpa q.car P) := by
  conv => lhs; rw [wpa_unfold]
  simp [wpa_pre, act, Proc.Branch, unfold_fold]

/-- The universal precondition of a process with visible successors `s`. -/
theorem wpa_branch (s : Hyperspace (Label × Later (Proc Value Label)))
    (P : Value → IProp GF) :
    wpa (Proc.Branch s) P =
      iprop(∀ a (q : Later (Proc Value Label)),
        ⌜(a, q) ∈ s⌝ -∗ ▷ wpa q.car P) := by
  conv => lhs; rw [wpa_unfold]
  simp [wpa_pre, Proc.Branch, unfold_fold]

/-- Eliminating the weakest precondition of `act a p`. -/
theorem wpa_act_elim (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    wpa (act a p) P ⊢ ▷ wpa p P := by
  rw [wpa_act]
  iintro H
  have hmem : (a, Later.next p) ∈ Hyperspace.singleton (a, Later.next p) :=
    Hyperspace.mem_singleton _ _ |>.mpr rfl
  ispecialize H $$ %a %(Later.next p) %hmem
  iexact H

/-- Introducing the weakest precondition of `act a p`. -/
theorem wpa_act_intro (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    ▷ wpa p P ⊢
      wpa (act a p) P := by
  rw [wpa_act]
  iintro H %b %q %Hmem
  have hq : q = Later.next p := by
    have hpair : (b, q) = (a, Later.next p) :=
      (Hyperspace.mem_singleton (b, q) (a, Later.next p)).mp Hmem
    exact Prod.ext_iff.mp hpair |>.2
  rw [hq]
  dsimp only
  iexact H

/-- A valid transition yields the universal precondition of its target. -/
theorem wpa_step_elim {p : Proc Value Label} {a : Label} {q : Proc Value Label}
    {P : Value → IProp GF} (h : ⊢ trans unfold p a (Later.next q)) :
    wpa p P ⊢ ▷ wpa q P := by
  obtain ⟨s, hunf, hmem⟩ := (trans_valid_iff unfold p a (Later.next q)).mp h
  rw [wpa_unfold]
  unfold wpa_pre
  rw [hunf]
  iintro H
  ispecialize H $$ %a %(Later.next q) %hmem
  dsimp only
  iexact H

/-- A looping process satisfies every safety precondition: it never terminates. -/
theorem wpa_loop (a : Label) (P : Value → IProp GF) :
    ⊢ wpa (loop a) P := by
  iloeb as IH
  conv => rhs; rw [loop_unfold]
  iapply wpa_act_intro
  iexact IH

theorem wpa_wait_zero (a : Label) (v : Value) (P : Value → IProp GF) :
    wpa (wait a 0 v) P = P v := wpa_ret v P

/-- Waiting finitely many steps preserves a pure postcondition. -/
theorem wpa_wait_of (a : Label) (k : Nat) (v : Value) (P : Value → Prop) (h : P v) :
    ⊢ wpa (wait a k v) (fun v => iprop(⌜P v⌝)) := by
  induction k with
  | zero =>
    rw [wpa_wait_zero]
    exact pure_intro h
  | succ k IH =>
    change ⊢ wpa (act a (wait a k v)) (fun v => iprop(⌜P v⌝))
    iapply wpa_act_intro
    iapply later_intro
    exact IH

/-! ## Existential weakest precondition -/

/-- The guarded functional defining the existential weakest precondition: either the
process is already a value satisfying `P`, or there is a step to a target satisfying the
recursive precondition. -/
noncomputable def wpe_pre (P : Value → IProp GF) (wpe : Proc Value Label → IProp GF)
    (p : Proc Value Label) : IProp GF :=
  match unfold p with
  | .inl v => P v
  | .inr (.inl q) => iprop(▷ wpe q.car)
  | .inr (.inr s) => iprop(∃ (a : Label) (q : Later (Proc Value Label)),
      ⌜(a, q) ∈ s⌝ ∗ ▷ wpe q.car)

/-- `wpe_pre P` is contractive because the recursive call is under `▷`. -/
instance wpe_pre_contractive (P : Value → IProp GF) :
    Contractive (wpe_pre (Label := Label) P) where
  distLater_dist := by
    intro n wpe wpe' H p
    unfold wpe_pre
    split
    · exact .rfl
    · exact Contractive.distLater_dist (fun m hm => H m hm _)
    · refine exists_ne fun a => ?_
      refine exists_ne fun q => ?_
      refine sep_ne.ne .rfl ?_
      exact Contractive.distLater_dist
        (fun m hm => H m hm q.car)

/-- Existential weakest precondition: some run of `p` terminates in a value satisfying `P`. -/
noncomputable def wpe (p : Proc Value Label) (P : Value → IProp GF) : IProp GF :=
  fixpoint (wpe_pre P) p

/-- The existential weakest precondition specialized to a pure postcondition. -/
noncomputable abbrev wpePure (p : Proc Value Label) (P : Value → Prop) : IProp GF :=
  wpe p (fun v => iprop(⌜P v⌝))

theorem wpe_unfold (p : Proc Value Label) (P : Value → IProp GF) :
    wpe p P = wpe_pre P (fun q => wpe q P) p := by
  unfold wpe
  exact congrArg (fun f => f p) (fixpoint_unfold (f := (wpe_pre P).toContractiveHom))

/-- A value satisfies its existential postcondition immediately. -/
theorem wpe_tick (p : Proc Value Label) (P : Value → IProp GF) :
    wpe (Proc.Tick p) P = iprop(▷ wpe p P) := by
  conv => lhs; rw [wpe_unfold]
  simp [wpe_pre, Proc.Tick, Proc.Tau, unfold_fold]

theorem wpe_ret (v : Value) (P : Value → IProp GF) :
    wpe (Proc.Ret (Label := Label) v) P = P v := by
  conv => lhs; rw [wpe_unfold]
  simp [wpe_pre, Proc.Ret, unfold_fold]

/-- The unfolding of the existential precondition of a prefixed process. -/
theorem wpe_act (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    wpe (act a p) P =
      iprop(∃ (b : Label) (q : Later (Proc Value Label)),
        ⌜(b, q) ∈ Hyperspace.singleton (a, Later.next p)⌝ ∗
          ▷ wpe q.car P) := by
  conv => lhs; rw [wpe_unfold]
  simp [wpe_pre, act, Proc.Branch, unfold_fold]

/-- The existential precondition of a process with visible successors `s`. -/
theorem wpe_branch (s : Hyperspace (Label × Later (Proc Value Label))) (P : Value → IProp GF) :
    wpe (Proc.Branch s) P =
      iprop(∃ (a : Label) (q : Later (Proc Value Label)),
        ⌜(a, q) ∈ s⌝ ∗ ▷ wpe q.car P) := by
  conv => lhs; rw [wpe_unfold]
  simp [wpe_pre, Proc.Branch, unfold_fold]

/-- Introducing the existential precondition of `act a p`. -/
theorem wpe_act_intro (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    ▷ wpe p P ⊢ wpe (act a p) P := by
  rw [wpe_act]
  iintro H
  iexists a, Later.next p
  isplit
  · ipureintro
    exact (Hyperspace.mem_singleton _ _).mpr rfl
  · dsimp only
    iexact H

/-- Eliminating the existential precondition of `act a p`: the only step is the one
labelled `a`. -/
theorem wpe_act_elim (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    wpe (act a p) P ⊢ ▷ wpe p P := by
  rw [wpe_act]
  iintro ⟨%b, %q, %Hmem, Hrec⟩
  have hq : q = Later.next p := by
    have hpair : (b, q) = (a, Later.next p) :=
      (Hyperspace.mem_singleton (b, q) (a, Later.next p)).mp Hmem
    exact Prod.ext_iff.mp hpair |>.2
  rw [hq]
  dsimp only
  iexact Hrec

/-- A valid transition introduces the existential precondition of its source. -/
theorem wpe_step_intro {p : Proc Value Label} {a : Label} {q : Proc Value Label}
    {P : Value → IProp GF} (h : ⊢ trans unfold p a (Later.next q)) :
    ▷ wpe q P ⊢ wpe p P := by
  obtain ⟨s, hunf, hmem⟩ := (trans_valid_iff unfold p a (Later.next q)).mp h
  conv => rhs; rw [wpe_unfold]
  unfold wpe_pre
  rw [hunf]
  iintro H
  iexists a, Later.next q
  isplit
  · ipureintro
    exact hmem
  · dsimp only
    iexact H

theorem wpe_wait_zero (a : Label) (v : Value) (P : Value → IProp GF) :
    wpe (wait a 0 v) P = P v := wpe_ret v P

/-- Waiting finitely many steps preserves a pure existential postcondition. -/
theorem wpe_wait_of (a : Label) (k : Nat) (v : Value) (P : Value → Prop) (h : P v) :
    ⊢ wpe 
      (wait a k v) (fun v => iprop(⌜P v⌝)) := by
  induction k with
  | zero =>
    rw [wpe_wait_zero]
    exact pure_intro h
  | succ k IH =>
    change ⊢ wpe 
      (act a (wait a k v)) (fun v => iprop(⌜P v⌝))
    iapply wpe_act_intro
    iapply later_intro
    exact IH

/-! ## Nondeterministic choice -/

/-- Safety of a binary branch requires safety of both branches. -/
theorem wpa_branch_intro (a : Label) (p q : Proc Value Label) (P : Value → IProp GF) :
    (▷ wpa p P) ∗ (▷ wpa q P) ⊢ wpa (choose a p q) P := by
  unfold choose
  rw [wpa_branch]
  iintro ⟨Hp, Hq⟩
  iintro %b %r %Hmem
  rcases (Hyperspace.mem_union _ _ _).mp Hmem with Hmem | Hmem
  · have hr : r = Later.next p := by
      have hpair : (b, r) = (a, Later.next p) :=
        (Hyperspace.mem_singleton _ _).mp Hmem
      exact Prod.ext_iff.mp hpair |>.2
    rw [hr]
    dsimp only
    iexact Hp
  · have hr : r = Later.next q := by
      have hpair : (b, r) = (a, Later.next q) :=
        (Hyperspace.mem_singleton _ _).mp Hmem
      exact Prod.ext_iff.mp hpair |>.2
    rw [hr]
    dsimp only
    iexact Hq

/-- Eliminating the left branch of a nondeterministic choice (safety). -/
theorem wpa_branch_elim_left (a : Label) (p q : Proc Value Label) (P : Value → IProp GF) :
    wpa (choose a p q) P ⊢ ▷ wpa p P := by
  unfold choose
  rw [wpa_branch]
  iintro H
  have hmem : (a, Later.next p) ∈
      (Hyperspace.singleton (a, Later.next p) ∪
        Hyperspace.singleton (a, Later.next q)) :=
    (Hyperspace.mem_union _ _ _).mpr
      (Or.inl ((Hyperspace.mem_singleton _ _).mpr rfl))
  ispecialize H $$ %a %(Later.next p) %hmem
  dsimp only
  iexact H

/-- Eliminating the right branch of a nondeterministic choice (safety). -/
theorem wpa_branch_elim_right (a : Label) (p q : Proc Value Label) (P : Value → IProp GF) :
    wpa (choose a p q) P ⊢ ▷ wpa q P := by
  unfold choose
  rw [wpa_branch]
  iintro H
  have hmem : (a, Later.next q) ∈
      (Hyperspace.singleton (a, Later.next p) ∪
        Hyperspace.singleton (a, Later.next q)) :=
    (Hyperspace.mem_union _ _ _).mpr
      (Or.inr ((Hyperspace.mem_singleton _ _).mpr rfl))
  ispecialize H $$ %a %(Later.next q) %hmem
  dsimp only
  iexact H

/-- Liveness of a branch can choose the left alternative. -/
theorem wpe_branch_intro_left (a : Label) (p q : Proc Value Label) (P : Value → IProp GF) :
    ▷ wpe p P ⊢ wpe (choose a p q) P := by
  unfold choose
  rw [wpe_branch]
  iintro H
  iexists a, Later.next p
  isplit
  · ipureintro
    exact (Hyperspace.mem_union _ _ _).mpr
      (Or.inl ((Hyperspace.mem_singleton _ _).mpr rfl))
  · dsimp only
    iexact H

/-- Liveness of a branch can choose the right alternative. -/
theorem wpe_branch_intro_right (a : Label) (p q : Proc Value Label) (P : Value → IProp GF) :
    ▷ wpe q P ⊢ wpe (choose a p q) P := by
  unfold choose
  rw [wpe_branch]
  iintro H
  iexists a, Later.next q
  isplit
  · ipureintro
    exact (Hyperspace.mem_union _ _ _).mpr
      (Or.inr ((Hyperspace.mem_singleton _ _).mpr rfl))
  · dsimp only
    iexact H

/-- Any terminating run of a branch goes through one of the two alternatives. -/
theorem wpe_branch_elim (a : Label) (p q : Proc Value Label) (P : Value → IProp GF) :
    wpe (choose a p q) P ⊢ (▷ wpe p P) ∨ (▷ wpe q P) := by
  unfold choose
  rw [wpe_branch]
  iintro ⟨%b, %r, %Hmem, Hrec⟩
  rcases (Hyperspace.mem_union _ _ _).mp Hmem with Hmem | Hmem
  · ileft
    have hr : r = Later.next p := by
      have hpair : (b, r) = (a, Later.next p) :=
        (Hyperspace.mem_singleton _ _).mp Hmem
      exact Prod.ext_iff.mp hpair |>.2
    subst r
    dsimp only
    iexact Hrec
  · iright
    have hr : r = Later.next q := by
      have hpair : (b, r) = (a, Later.next q) :=
        (Hyperspace.mem_singleton _ _).mp Hmem
      exact Prod.ext_iff.mp hpair |>.2
    subst r
    dsimp only
    iexact Hrec

end WeakestPre

/- Note: we do not prove a loop rule for `wpe`.  A looping process has no terminating
run, so `wpe loop P` should not be provable.  Both `wpa` and `wpe` use the Banach fixed
point above; a true least-fixpoint treatment of liveness would use `bi_least_fixpoint`
instead. -/

end Iris.Examples.FirstOrderProcesses

/- TODO:
  new WP and program logics.

  1. WP accumulate the transition labels observed so far.
  2. WP should be paramterized by 2 predicate:
      one safe trace predicate.
      In trans step, [PSafe (new-label : old-trace)] must be given
      one value predicate.
      In halt step, [PVal v] must be given.
  3. Derive some resource algebra for recording the trace as a logical/ghost state
  4. Make two variants. forall/exists quantification
  5. Make local/partial view (trace suffix) of the global state (entire trace)
  6. For the finite memory class of PSafe predicates, that is, those
     Safe tr <==> Safe tr[-k:] for some k : Nat
     Derive some useful proof rules.

  7. Do some useful examples.

  A transition system with 4 states.

  s -a> {0,1,2}
  0 -b> {s}
  1 -b> {0}
  2 -b> {1}

  Show the safety property: start at s, we will never observe the substring bbbb.

  Some other examples form classical model checking books.
  See how much regular and LTL safety properties we can express


  Reflection: we are not using hyperspace as a resource algebra...
  This is very bad.
-/
