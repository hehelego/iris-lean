/- Domain equation for first-order non-deterministic processes. -/
module

public import Iris.Algebra.COFESolver
public import Iris.Algebra.Hyperspace
public import Iris.Instances.IProp
public import Iris.BI.DerivedLaws
public import Iris.BI.Plainly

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

-- TODO: lemmas move to Hyperspace.lean
section HyperspaceMembership

scoped notation:50 x " ∈{" n "} " s:51 => Hyperspace.mem x s n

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

end HyperspaceMembership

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
  (Sum.mapO Hom.id (Sum.mapO Hom.id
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
  · isplit <;> iintro H
    all_goals
      ihave H := sum_equivI $$ H
      iexfalso
      iapply sum_equivI $$ H

def trans (x : X) (a : Label) (x' : Later X) : PROP := iprop(
  match g x with
  | .inr (.inr s) => (a, x') ∈ s
  | _ => False)
def trans' (x : X) (a : Label) (x' : X) : PROP := iprop(
  match g' x with
  | .inr (.inr s) => (a, x') ∈ s
  | _ => False)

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

omit [Inhabited Label] [BILaterContractive PROP] in
theorem halt_trans_contradict (x : X) (v : Value) (a : Label) (x' : Later X) :
  ⊢@{PROP} halt g x v -∗ trans g x a x' -∗ False := by
    iintro Hhalt Htrans
    rcases h : g x with v | s
    · isimp [trans, h] at Htrans
      iexact Htrans
    · isimp [halt, h] at Hhalt
      iapply sum_equivI $$ Hhalt
omit [Inhabited Label] [BILaterContractive PROP] in
theorem halt'_trans'_contradict (x : X) (v : Value) (a : Label) (x' : X) :
  ⊢@{PROP} halt' g' x v -∗ trans' g' x a x' -∗ False := by
    iintro Hhalt Htrans
    rcases h : g' x with v | s
    · isimp [trans', h] at Htrans
      iexact Htrans
    · isimp [halt', h] at Hhalt
      iapply sum_equivI $$ Hhalt

end InternalHaltTrans

/- This part is a formalization of section 4 of
   On the foundations of final coalgebra semantics: non-well-founded sets, partial orders, metric spaces.
   Daniele Turi and Jan Rutten. MSCS'98.
-/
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
  · icases Hclauses with ⟨-, -, -, Hhalt, -⟩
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
      exact (halt_ne2 g1).ne .rfl .rfl
      exact (halt_ne2 g2).ne .rfl .rfl
    · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
      exact (halt_ne2 g2).ne .rfl .rfl
      exact (halt_ne2 g1).ne .rfl .rfl
    · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 g1).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((delay_ne2 g2).ne .rfl .rfl) ?_)
      apply later_ne.ne; apply hr
    · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 g2).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((delay_ne2 g1).ne .rfl .rfl) ?_)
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
      exact (halt'_ne2 g1').ne .rfl .rfl
      exact (halt'_ne2 g2').ne .rfl .rfl
    · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
      exact (halt'_ne2 g2').ne .rfl .rfl
      exact (halt'_ne2 g1').ne .rfl .rfl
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
  (g1 : X -n> ProcF Value Label X X)
  (g2 : Y -n> ProcF Value Label Y Y)
  (R : X -n> Y -n> PROP) : X -n> Y -n> PROP := by
    refine ⟨ fun x => ⟨ fun y => ?_, ⟨ ?ne1 ⟩ ⟩, ⟨ ?ne2 ⟩ ⟩
    exact iprop((∀ a x', trans g1 x a x' → ∃ y', trans g2 y a y' ∧ ▷ R x'.car y'.car)
              ∧ (∀ a y', trans g2 y a y' → ∃ x', trans g1 x a x' ∧ ▷ R x'.car y'.car)
              ∧ (∀ v, halt g1 x v → halt g2 y v)
              ∧ (∀ v, halt g2 y v → halt g1 x v)
              ∧ (∀ x', delay g1 x x' → ∃ y', delay g2 y y' ∧ ▷ R x'.car y'.car)
              ∧ (∀ y', delay g2 y y' → ∃ x', delay g1 x x' ∧ ▷ R x'.car y'.car))
    case ne1 =>
      intro n y1 y2 Hy
      refine and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ ?_))))
      · refine forall_ne (fun a => forall_ne (fun x' => ?_))
        refine imp_ne.ne ((trans_ne3 g1).ne .rfl .rfl .rfl) ?_
        refine exists_ne (fun y' => ?_)
        refine and_ne.ne ((trans_ne3 g2).ne Hy .rfl .rfl) ?_
        apply later_ne.ne; apply R.ne.ne; apply Dist.rfl
      · refine forall_ne (fun a => forall_ne (fun y' => ?_))
        refine imp_ne.ne ((trans_ne3 g2).ne Hy .rfl .rfl) ?_
        refine exists_ne (fun x' => ?_)
        refine and_ne.ne ((trans_ne3 g1).ne .rfl .rfl .rfl) ?_
        apply later_ne.ne; apply R.ne.ne; apply Dist.rfl
      · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
        exact (halt_ne2 g1).ne .rfl .rfl
        exact (halt_ne2 g2).ne Hy .rfl
      · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
        exact (halt_ne2 g2).ne Hy .rfl
        exact (halt_ne2 g1).ne .rfl .rfl
      · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 g1).ne .rfl .rfl) ?_)
        refine exists_ne (fun _ => and_ne.ne ((delay_ne2 g2).ne Hy .rfl) ?_)
        exact .rfl
      · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 g2).ne Hy .rfl) ?_)
        refine exists_ne (fun _ => and_ne.ne ((delay_ne2 g1).ne .rfl .rfl) ?_)
        exact .rfl
    case ne2 =>
      intro n x1 x2 Hx y
      simp
      refine and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ ?_))))
      · refine forall_ne (fun a => forall_ne (fun x' => ?_))
        refine imp_ne.ne ((trans_ne3 g1).ne Hx .rfl .rfl) ?_
        refine exists_ne (fun y' => ?_)
        refine and_ne.ne ((trans_ne3 g2).ne .rfl .rfl .rfl) ?_
        apply later_ne.ne; apply R.ne.ne; apply Dist.rfl
      · refine forall_ne (fun a => forall_ne (fun y' => ?_))
        refine imp_ne.ne ((trans_ne3 g2).ne .rfl .rfl .rfl) ?_
        refine exists_ne (fun x' => ?_)
        refine and_ne.ne ((trans_ne3 g1).ne Hx .rfl .rfl) ?_
        apply later_ne.ne; apply R.ne.ne; apply Dist.rfl
      · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
        exact (halt_ne2 g1).ne Hx .rfl
        exact (halt_ne2 g2).ne .rfl .rfl
      · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
        exact (halt_ne2 g2).ne .rfl .rfl
        exact (halt_ne2 g1).ne Hx .rfl
      · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 g1).ne Hx .rfl) ?_)
        refine exists_ne (fun _ => and_ne.ne ((delay_ne2 g2).ne .rfl .rfl) ?_)
        exact .rfl
      · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 g2).ne .rfl .rfl) ?_)
        refine exists_ne (fun _ => and_ne.ne ((delay_ne2 g1).ne Hx .rfl) ?_)
        exact .rfl

instance bisimilar.pre.contractive : Contractive (bisimilar.pre g1 g2 (PROP := PROP)) where
  distLater_dist {n r1 r2} hr := by
    intro x y
    simp [pre]
    refine and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ (and_ne.ne ?_ ?_))))
    · refine forall_ne (fun a => forall_ne (fun x' => ?_))
      refine imp_ne.ne ((trans_ne3 g1).ne .rfl .rfl .rfl) ?_
      refine exists_ne (fun y' => ?_)
      refine and_ne.ne ((trans_ne3 g2).ne .rfl .rfl .rfl) ?_
      apply Contractive.distLater_dist (f := later)
      intro m hle; apply hr m hle
    · refine forall_ne (fun a => forall_ne (fun y' => ?_))
      refine imp_ne.ne ((trans_ne3 g2).ne .rfl .rfl .rfl) ?_
      refine exists_ne (fun x' => ?_)
      refine and_ne.ne ((trans_ne3 g1).ne .rfl .rfl .rfl) ?_
      apply Contractive.distLater_dist (f := later)
      intro m hle; apply hr m hle
    · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
      exact (halt_ne2 g1).ne .rfl .rfl
      exact (halt_ne2 g2).ne .rfl .rfl
    · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
      exact (halt_ne2 g2).ne .rfl .rfl
      exact (halt_ne2 g1).ne .rfl .rfl
    · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 g1).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((delay_ne2 g2).ne .rfl .rfl) ?_)
      exact Contractive.distLater_dist (f := later) (fun m hm => hr m hm _ _)
    · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 g2).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((delay_ne2 g1).ne .rfl .rfl) ?_)
      exact Contractive.distLater_dist (f := later) (fun m hm => hr m hm _ _)

def bisimilar : X -n> Y -n> PROP := fixpoint (bisimilar.pre g1 g2)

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
    iapply internalEq.trans
      (b := fold (Sum.inr (Sum.inl (laterMap (final_homo g2) e))))
    isplit
    · iapply internalEq.of_internalEquiv_ne
      ieval (change _ ⊢@{PROP}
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
      { exact (internalEq.ne_r _).comp (fold.comp _).ne }
      exact internalEq.refl
  · rcases Hg2 : g2 y with v2 | e | t
    {
      icases Hr with ⟨-, -, -, H, -⟩
      ihave #Hh2 : halt g2 y v2 $$ []
      { exact internalEq.of_equiv Hg2 }
      ihave Hh1 := H $$ %v2 Hh2
      isimp [halt, Hg1] at Hh1
      iexfalso
      iapply sum_equivI $$ Hh1
    }
    {
      icases Hr with ⟨-, -, -, -, -, Hdelay⟩
      ihave #He : delay g2 y e $$ []
      { exact internalEq.of_equiv Hg2 }
      icases Hdelay $$ %e He with ⟨%d, Hstep⟩
      icases Hstep with ⟨Hd, -⟩
      isimp [delay, Hg1] at Hd
      ihave Hd := sum_equivI $$ Hd
      iexfalso
      iapply sum_equivI $$ Hd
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
  all_goals first
    | solve | iexfalso; iapply sum_equivI $$ Hr
    | solve | ihave #Hinner := sum_equivI $$ Hr; iexfalso; iapply sum_equivI $$ Hinner
    | skip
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
      iexfalso
      iapply sum_equivI $$ H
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
      iexfalso
      iapply sum_equivI $$ H
    · iintro %v H
      iexfalso
      iapply sum_equivI $$ H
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
      iexfalso
      iapply sum_equivI $$ H
    · iintro %u #H
      iexfalso
      iapply sum_equivI $$ H
    all_goals
      iintro %u H
      isimp [delay, Hg1, Hg2] at H
      ihave H := sum_equivI $$ H
      iexfalso
      iapply sum_equivI $$ H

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

section TraceSemantics

/-- `Step p a q`: the process `p` may take a step labelled `a` to the process `q`. -/
def Step (p : Proc Value Label) (a : Label) (q : Proc Value Label) : Prop :=
  ∃ s , unfold p = Sum.inr (Sum.inr s) ∧ (a, Later.next q) ∈ s

/-- A silent step consumes one delay constructor. -/
def TauStep (p q : Proc Value Label) : Prop :=
  unfold p = Sum.inr (Sum.inl (Later.next q))

/-- Finite runs record visible labels and can take silent steps anywhere. -/
inductive Runs : Proc Value Label → List Label → Proc Value Label → Prop
  | nil : Runs p [] p
  | step : Step p a r → Runs r labs q → Runs p (a :: labs) q
  | tau : TauStep p r → Runs r labs q → Runs p labs q

/-- The set of all endpoints of runs of `p` with labels `labs`. -/
def traces (p : Proc Value Label) (labs : List Label) : Proc Value Label → Prop :=
  fun q => Runs p labs q

end TraceSemantics

section WeakestPre

noncomputable def stop (v : Value) : Proc Value Label :=
  fold (Sum.inl v)

noncomputable def tau (p : Proc Value Label) : Proc Value Label :=
  fold (Sum.inr (Sum.inl (Later.next p)))

noncomputable abbrev one_succ (a : Label) (p : Proc Value Label) :=
  Hyperspace.singleton (a, Later.next p)

noncomputable def act (a : Label) (p : Proc Value Label) : Proc Value Label :=
  fold (Sum.inr (Sum.inr (one_succ a p)))

noncomputable def choose (a : Label) (p q : Proc Value Label) : Proc Value Label :=
  fold (Sum.inr (Sum.inr (one_succ a p ∪ one_succ a q)))

noncomputable def branch (a b : Label) (p q : Proc Value Label) : Proc Value Label :=
  fold (Sum.inr (Sum.inr (one_succ a p ∪ one_succ b q)))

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
  | 0, v => stop v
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
    · exact Contractive.distLater_dist (f := BI.later) (fun m hm => H m hm _)
    · refine forall_ne fun a => ?_
      refine forall_ne fun q => ?_
      refine wand_ne.ne .rfl ?_
      exact Contractive.distLater_dist (f := BI.later)
        (fun m hm => H m hm q.car)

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
theorem wpa_tau (p : Proc Value Label) (P : Value → IProp GF) :
    wpa (tau p) P = iprop(▷ wpa p P) := by
  conv => lhs; rw [wpa_unfold]
  simp [wpa_pre, tau, unfold_fold]

theorem wpa_stop (v : Value) (P : Value → IProp GF) :
    wpa (stop (Label := Label) v) P = P v := by
  rw [wpa_unfold]
  unfold wpa_pre
  rw [show unfold (stop v) = Sum.inl v from unfold_fold (Sum.inl v)]

/-- The unfolding of the weakest precondition of a prefixed process. -/
theorem wpa_act (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    wpa (act a p) P =
      iprop(∀ (b : Label) (q : Later (Proc Value Label)),
        ⌜(b, q) ∈ Hyperspace.singleton (a, Later.next p)⌝ -∗ ▷ wpa q.car P) := by
  rw [wpa_unfold]
  unfold wpa_pre
  rw [show unfold (act a p) = Sum.inr (Sum.inr (Hyperspace.singleton (a, Later.next p))) from unfold_fold (Sum.inr _)]

/-- The universal precondition of a process with visible successors `s`. -/
theorem wpa_fold_inr (s : Hyperspace (Label × Later (Proc Value Label)))
    (P : Value → IProp GF) :
    wpa (fold (Sum.inr (Sum.inr s))) P =
      iprop(∀ (a : Label) (q : Later (Proc Value Label)),
        ⌜(a, q) ∈ s⌝ -∗ ▷ wpa q.car P) := by
  rw [wpa_unfold]
  unfold wpa_pre
  rw [unfold_fold (Sum.inr (Sum.inr s))]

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

/-- The general step rule: a step takes the precondition of the target. -/
theorem wpa_step_elim {p : Proc Value Label} {a : Label} {q : Proc Value Label}
    {P : Value → IProp GF} (h : Step p a q) :
    wpa p P ⊢ ▷ wpa q P := by
  obtain ⟨s, hunf, hmem⟩ := h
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
  iapply loeb_weak
  iintro HLöb
  conv => rhs; rw [loop_unfold]
  iapply wpa_act_intro
  iexact HLöb
  itrivial

theorem wpa_wait_zero (a : Label) (v : Value) (P : Value → IProp GF) :
    wpa (wait a 0 v) P = P v := wpa_stop v P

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
    · exact Contractive.distLater_dist (f := BI.later) (fun m hm => H m hm _)
    · refine exists_ne fun a => ?_
      refine exists_ne fun q => ?_
      refine sep_ne.ne .rfl ?_
      exact Contractive.distLater_dist (f := BI.later)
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
theorem wpe_tau (p : Proc Value Label) (P : Value → IProp GF) :
    wpe (tau p) P = iprop(▷ wpe p P) := by
  conv => lhs; rw [wpe_unfold]
  simp [wpe_pre, tau, unfold_fold]

theorem wpe_stop (v : Value) (P : Value → IProp GF) :
    wpe (stop (Label := Label) v) P = P v := by
  rw [wpe_unfold]
  unfold wpe_pre
  rw [show unfold (stop v) = Sum.inl v from unfold_fold (Sum.inl v)]

/-- The unfolding of the existential precondition of a prefixed process. -/
theorem wpe_act (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    wpe (act a p) P =
      iprop(∃ (b : Label) (q : Later (Proc Value Label)),
        ⌜(b, q) ∈ Hyperspace.singleton (a, Later.next p)⌝ ∗
          ▷ wpe q.car P) := by
  rw [wpe_unfold]
  unfold wpe_pre
  rw [show unfold (act a p) = Sum.inr (Sum.inr (Hyperspace.singleton (a, Later.next p))) from unfold_fold (Sum.inr _)]

/-- The existential precondition of a process with visible successors `s`. -/
theorem wpe_fold_inr (s : Hyperspace (Label × Later (Proc Value Label))) (P : Value → IProp GF) :
    wpe (fold (Sum.inr (Sum.inr s))) P =
      iprop(∃ (a : Label) (q : Later (Proc Value Label)),
        ⌜(a, q) ∈ s⌝ ∗ ▷ wpe q.car P) := by
  rw [wpe_unfold]
  unfold wpe_pre
  rw [unfold_fold (Sum.inr (Sum.inr s))]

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

/-- A concrete step introduces the existential precondition of its source. -/
theorem wpe_step_intro {p : Proc Value Label} {a : Label} {q : Proc Value Label}
    {P : Value → IProp GF} (h : Step p a q) :
    ▷ wpe q P ⊢ wpe p P := by
  obtain ⟨s, hunf, hmem⟩ := h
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
    wpe (wait a 0 v) P = P v := wpe_stop v P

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
  rw [wpa_fold_inr]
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
  rw [wpa_fold_inr]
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
  rw [wpa_fold_inr]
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
  rw [wpe_fold_inr]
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
  rw [wpe_fold_inr]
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
  rw [wpe_fold_inr]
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
