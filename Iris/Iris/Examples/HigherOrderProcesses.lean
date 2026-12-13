/- Domain equation for higher-order non-deterministic processes. -/
module

public import Iris.Algebra.COFESolver
public import Iris.Algebra.Hyperspace
public import Iris.Instances.IProp
public import Iris.BI.DerivedLaws
public import Iris.BI.Plainly
public import Iris.Examples.HyperspaceMembership

import Iris.Examples.FirstOrderProcesses

@[expose] public section

open Iris BI OFE COFE

namespace Iris.Examples.HigherOrderProcesses

open HyperspaceMembership (internalMem' internalMem'_ne2)

variable (Value Label : Type _) [COFE Value] [COFE Label] [Inhabited Label]

/-- the functor `X ↦ Value ⊕ ▸X ⊕ ▸[X → X] ⊕ D(Label × ▸X)`. -/
abbrev ProcF : OFunctorPre :=
  SumOF (constOF Value) <|
  SumOF (LaterOF IdOF)  <|
  SumOF (LaterOF (HomOF IdOF IdOF))  <|
    (HyperspaceOF (ProdOF (constOF Label) (LaterOF IdOF)))
abbrev ProcF' : OFunctorPre :=
  SumOF (constOF Value) <|
  SumOF (LaterOF IdOF)  <|
  SumOF (HomOF IdOF IdOF)  <|
    (HyperspaceOF (ProdOF (constOF Label) IdOF))

instance : Inhabited (ProcF Value Label (ULift Unit) (ULift Unit)) where
  default := .inr <| .inr <| .inr <|
              Hyperspace.singleton <| ⟨ Inhabited.default, Later.next <| ULift.up () ⟩

instance : Inhabited (ProcF' Value Label (ULift Unit) (ULift Unit)) where
  default := .inr <| .inr <| .inr <|
              Hyperspace.singleton <| ⟨ Inhabited.default, ULift.up () ⟩

noncomputable instance : OFunctorContractive (ProcF Value Label) := inferInstance

abbrev Proc := OFunctor.Fix (ProcF Value Label)

abbrev Proc1 := let D := Proc Value Label;
  Value ⊕ Later D ⊕ Later (D -n> D) ⊕ Hyperspace (Label × Later D)

variable {Value Label : Type _} [Inhabited Label] [COFE Value] [COFE Label]

noncomputable def fold : Proc1 Value Label -n> Proc Value Label :=
  OFunctor.Fix.fold (F := ProcF _ _)

noncomputable def unfold : Proc Value Label -n> Proc1 Value Label :=
  OFunctor.Fix.unfold (F := ProcF _ _)

theorem fold_unfold (x : Proc Value Label) : fold (unfold x) = x :=
  OFunctor.Fix.fold_unfold (F := ProcF _ _) x

theorem unfold_fold (x : Proc1 Value Label) : unfold (fold x) = x :=
  OFunctor.Fix.unfold_fold (F := ProcF _ _) x

noncomputable def Proc.Ret : Value -n> Proc Value Label := by solve_ne_inj fold
noncomputable def Proc.Tau : Later (Proc Value Label) -n> Proc Value Label := by solve_ne_inj fold
noncomputable def Proc.Tick : Proc Value Label -n> Proc Value Label := Proc.Tau.comp ⟨ Later.next, inferInstance ⟩
noncomputable def Proc.Fun : Later (Proc Value Label -n> Proc Value Label) -n> Proc Value Label := by solve_ne_inj fold
noncomputable def Proc.Branch : Hyperspace (Label × Later (Proc Value Label))-n> Proc Value Label := by solve_ne_inj fold

section InitialFinal

variable [COFE X] [Inhabited X]

/-- We need [Inhabited X] for Banach fixed point.
  In practice, this is almost always the case. -/
instance : Inhabited (Proc Value Label -n> X) where
  default := ⟨ fun _ => Inhabited.default, ⟨ fun _ _ _ _ => Dist.rfl ⟩ ⟩
/-- We need [Inhabited X] for Banach fixed point.
  In practice, this is almost always the case. -/
noncomputable instance : Inhabited (X -n> Proc Value Label) where
  default := ⟨ fun _ => Inhabited.default, ⟨ fun _ _ _ _ => Dist.rfl ⟩ ⟩

variable (f : ProcF Value Label X X -n> X) (g : X -n> ProcF Value Label X X)
variable (h : Proc Value Label -n> X) (k : X -n> Proc Value Label)

/-- mix [f,g] once into the bialgebra homomorphism [h = f ∘ F(k,h) ∘ unfold] and [k = fold ∘ F(h,k) ∘ g] -/
noncomputable abbrev mix_bialg :
  (Proc Value Label -n> X) × (X -n> Proc Value Label)
  -> (Proc Value Label -n> X) × (X -n> Proc Value Label)
  := fun (h, k) =>
  let Fkh := OFunctor.map (F := ProcF _ _) k h;
  let Fhk := OFunctor.map (F := ProcF _ _) h k;
  let h' := f.comp <| Fkh.comp <| unfold;
  let k' := fold.comp <| Fhk.comp <| g;
  (h', k')

instance : Contractive (mix_bialg f g) where
  distLater_dist H :=
    let H1 x := f.ne.ne <|
        OFunctorContractive.map_distLater (F := ProcF _ _)
          (fun m hm => (H m hm).2) (fun m hm => (H m hm).1) (unfold x);
    let H2 x := fold.ne.ne <|
        OFunctorContractive.map_distLater (F := ProcF _ _)
          (fun m hm => (H m hm).1) (fun m hm => (H m hm).2) (g x);
    ⟨H1 , H2⟩

/-- The unique bialgebra homomorphism for [f,g]: fix (mix f g) -/
noncomputable abbrev bialg_homo : (Proc Value Label -n> X) × (X -n> Proc Value Label)
  := fixpoint (mix_bialg f g)

/-- [h = f ∘ F(k,h) ∘ unfold] and [k = fold ∘ F(h,k) ∘ g] -/
theorem bialg_homo_unfold :
  have (h, k) := bialg_homo f g;
  have Fkh := OFunctor.map (F := ProcF _ _) k h;
  have Fhk := OFunctor.map (F := ProcF _ _) h k;
  h = (f.comp <| Fkh.comp <| unfold) ∧ k = (fold.comp <| Fhk.comp <| g) := by
    cases H : bialg_homo f g with
    | mk h k =>
      simp
      have Hfix : (h, k) = mix_bialg f g (h, k) := by
        rw [← H]
        exact fixpoint_unfold (f:= (mix_bialg f g).toContractiveHom)
      injection Hfix with Hh Hk
      exact ⟨Hh, Hk⟩

/-- The two commuting squares [h ∘ fold = f ∘ F(k,h)] and [unfold ∘ k = F(h,k) ∘ g] -/
theorem bialg_homo_squares :
  have (h, k) := bialg_homo f g;
  have Fkh := OFunctor.map (F := ProcF Value Label) k h;
  have Fhk := OFunctor.map (F := ProcF Value Label) h k;
  h.comp fold = f.comp Fkh ∧ unfold.comp k = Fhk.comp g := by
    cases H : bialg_homo f g with
    | mk h k =>
      simp
      have E := bialg_homo_unfold f g
      rw [H] at E
      simp only at E
      obtain ⟨Hh, Hk⟩ := E
      constructor
      · ext x
        conv => lhs; rw [Hh]
        simp
        rw [unfold_fold]
      · ext x
        conv => lhs; rw [Hk]
        simp
        rw [unfold_fold]

theorem bialg_homo_unique
  (Hh : have Fkh := (OFunctor.map (F := ProcF _ _) k h); h.comp fold = f.comp Fkh)
  (Hk : have Fkh := (OFunctor.map (F := ProcF _ _) h k); unfold.comp k = Fkh.comp g) :
  (h, k) = bialg_homo f g := by
    simp at Hh Hk
    apply fixpoint_unique (f := (mix_bialg f g).toContractiveHom)
    apply equiv_prod_ext
    · change h = f.comp ((OFunctor.map k h).comp unfold)
      ext x
      conv => lhs; rw [← fold_unfold x]
      simp
      apply congrFun (congrArg Hom.f Hh)
    · change k = fold.comp ((OFunctor.map h k).comp g)
      ext x
      rw [← fold_unfold (k x)]
      simp
      have Hkx := congrFun (congrArg Hom.f Hk) x
      simp at Hkx
      rw [Hkx]

end InitialFinal

section InternalOpSem

variable [COFE X] [Sbi PROP]
variable (g : X -n> ProcF Value Label X X)
variable (g' : X -n> ProcF' Value Label X X)

def lat_mor : X -n> Later X := ⟨Later.next, inferInstance⟩

/-- Guard the visible successors, leaving delays and functions already guarded. -/
noncomputable def proc_later_embed : X -n> ProcF Value Label X X :=
  (Sum.mapO Hom.id
  (Sum.mapO Hom.id
  (Sum.mapO lat_mor
    (Hyperspace.map (Prod.mapO Hom.id lat_mor))))).comp g'

def halt (x : X) (v : Value) : PROP := iprop(g x ≡ .inl v)
def delay (x : X) (q : Later X) : PROP := iprop(g x ≡ .inr (.inl q))
def func (x : X) (f : Later (X -n> X)) : PROP := iprop(g x ≡ .inr (.inr (.inl f)))
def trans (x : X) (a : Label) (q : Later X) : PROP := iprop(
  match g x with
  | .inr (.inr (.inr s)) => (a, q) ∈ s
  | _ => False)

def halt' (x : X) (v : Value) : PROP := iprop(g' x ≡ .inl v)
def delay' (x : X) (q : Later X) : PROP := iprop(g' x ≡ .inr (.inl q))
def func' (x : X) (f : X -n> X) : PROP := iprop(g' x ≡ .inr (.inr (.inl f)))
def trans' (x : X) (a : Label) (q : X) : PROP := iprop(
  match g' x with
  | .inr (.inr (.inr s)) => (a, q) ∈ s
  | _ => False)

/-- Testing a guarded function with an argument produces a guarded result. -/
def applyLater (u : X) : Later (X -n> X) -n> Later X := laterMap (OFE.applyNe u)

instance : Plain (halt g x v : PROP) := by unfold halt; infer_instance
instance : Plain (delay g x q : PROP) := by unfold delay; infer_instance
instance : Plain (func g x f : PROP) := by unfold func; infer_instance
instance : Plain (trans g x a q : PROP) := by
  unfold trans internalMem'
  split <;> infer_instance
instance : Plain (halt' g' x v : PROP) := by unfold halt'; infer_instance
instance : Plain (delay' g' x q : PROP) := by unfold delay'; infer_instance
instance : Plain (func' g' x f : PROP) := by unfold func'; infer_instance
instance : Plain (trans' g' x a q : PROP) := by
  unfold trans' internalMem'
  split <;> infer_instance

instance : Persistent (halt g x v : PROP) := plain_persistent
instance : Persistent (delay g x q : PROP) := plain_persistent
instance : Persistent (func g x f : PROP) := plain_persistent
instance : Persistent (trans g x a q : PROP) := plain_persistent
instance : Persistent (halt' g' x v : PROP) := plain_persistent
instance : Persistent (delay' g' x q : PROP) := plain_persistent
instance : Persistent (func' g' x f : PROP) := plain_persistent
instance : Persistent (trans' g' x a q : PROP) := plain_persistent

instance : Absorbing (halt g x v : PROP) := by unfold halt; infer_instance
instance : Absorbing (delay g x q : PROP) := by unfold delay; infer_instance
instance : Absorbing (func g x f : PROP) := by unfold func; infer_instance
instance : Absorbing (trans g x a q : PROP) := by unfold trans; split <;> infer_instance
instance : Absorbing (halt' g' x v : PROP) := by unfold halt'; infer_instance
instance : Absorbing (delay' g' x q : PROP) := by unfold delay'; infer_instance
instance : Absorbing (func' g' x f : PROP) := by unfold func'; infer_instance
instance : Absorbing (trans' g' x a q : PROP) := by unfold trans'; split <;> infer_instance

instance halt_ne2 : NonExpansive₂ (halt g : X → Value → PROP) where
  ne _ _ _ hx _ _ hv := NonExpansive₂.ne (f := internalEq) (g.ne.ne hx) (dist_inl hv)
instance halt'_ne2 : NonExpansive₂ (halt' g' : X → Value → PROP) where
  ne _ _ _ hx _ _ hv := NonExpansive₂.ne (f := internalEq) (g'.ne.ne hx) (dist_inl hv)

instance delay_ne2 : NonExpansive₂ (delay g : X → Later X → PROP) where
  ne _ _ _ hx _ _ hq := NonExpansive₂.ne (f := internalEq) (g.ne.ne hx) (dist_inr (dist_inl hq))
instance delay'_ne2 : NonExpansive₂ (delay' g' : X → Later X → PROP) where
  ne _ _ _ hx _ _ hq := NonExpansive₂.ne (f := internalEq) (g'.ne.ne hx) (dist_inr (dist_inl hq))

instance func_ne2 : NonExpansive₂ (func g : X → Later (X -n> X) → PROP) where
  ne _ _ _ hx _ _ hf :=
    NonExpansive₂.ne (f := internalEq) (g.ne.ne hx) (dist_inr (dist_inr (dist_inl hf)))
instance func'_ne2 : NonExpansive₂ (func' g' : X → (X -n> X) → PROP) where
  ne _ _ _ hx _ _ hf :=
    NonExpansive₂.ne (f := internalEq) (g'.ne.ne hx) (dist_inr (dist_inr (dist_inl hf)))

instance trans_ne3 : NonExpansive₃ (trans g : X → Label → Later X → PROP) where
  ne n x y h a b hab q r hqr := by
    unfold trans
    have hg := g.ne.ne h
    rcases hx : g x with v | d | f | s <;> rcases hy : g y with w | e | k | t <;>
      rw [hx, hy] at hg <;> first | exact .rfl | exact hg.elim | skip
    exact internalMem'_ne2.ne (Prod.mk_ne.ne hab hqr)
      (dist_ext_right (dist_ext_right (dist_ext_right hg)))

instance trans'_ne3 : NonExpansive₃ (trans' g' : X → Label → X → PROP) where
  ne n x y h a b hab q r hqr := by
    unfold trans'
    have hg := g'.ne.ne h
    rcases hx : g' x with v | d | f | s <;> rcases hy : g' y with w | e | k | t <;>
      rw [hx, hy] at hg <;> first | exact .rfl | exact hg.elim | skip
    exact internalMem'_ne2.ne (Prod.mk_ne.ne hab hqr)
      (dist_ext_right (dist_ext_right (dist_ext_right hg)))

end InternalOpSem

section ApplicativeBisimulation

def laterAp [OFE X] [OFE Y] :
    Later (X -n> Y) -n> (Later X -n> Later Y) where
  f f := laterMap f.car
  ne := ⟨fun _ _ _ h x m hm => h m hm x.car⟩

scoped infixl:60 " <*> " => laterAp


variable [COFE X] [COFE Y] [Sbi PROP] [BILaterContractive PROP]
  (g1 : X -n> ProcF Value Label X X)
  (g2 : Y -n> ProcF Value Label Y Y)
  (g1' : X -n> ProcF' Value Label X X)
  (g2' : Y -n> ProcF' Value Label Y Y)

def IsBisimulation (R : X -n> Y -n> PROP) : PROP := iprop(
  ∀ x y, R x y -∗
      (∀ a x', trans g1 x a x' → ∃ y', trans g2 y a y' ∧ ▷ R x'.car y'.car)
    ∧ (∀ a y', trans g2 y a y' → ∃ x', trans g1 x a x' ∧ ▷ R x'.car y'.car)
    ∧ (∀ v, halt g1 x v → halt g2 y v)
    ∧ (∀ v, halt g2 y v → halt g1 x v)
    ∧ (∀ x', delay g1 x x' → ∃ y', delay g2 y y' ∧ ▷ R x'.car y'.car)
    ∧ (∀ y', delay g2 y y' → ∃ x', delay g1 x x' ∧ ▷ R x'.car y'.car)
    ∧ (∀ fx, func g1 x fx → ∃ fy, func g2 y fy ∧ ∀ x' y',
            ▷ R x'.car y'.car -∗ ▷ R (fx <*> x').car (fy <*> y').car)
    ∧ (∀ fy, func g2 y fy → ∃ fx, func g1 x fx ∧ ∀ x' y',
            ▷ R x'.car y'.car -∗ ▷ R (fx <*> x').car (fy <*> y').car))
def IsBisimulation' (R : X -n> Y -n> PROP) : PROP := iprop(
  ∀ x y, R x y -∗
      (∀ a x', trans' g1' x a x' → ∃ y', trans' g2' y a y' ∧ R x' y')
    ∧ (∀ a y', trans' g2' y a y' → ∃ x', trans' g1' x a x' ∧ R x' y')
    ∧ (∀ v, halt' g1' x v → halt' g2' y v)
    ∧ (∀ v, halt' g2' y v → halt' g1' x v)
    ∧ (∀ x', delay' g1' x x' → ∃ y', delay' g2' y y' ∧ ▷ R x'.car y'.car)
    ∧ (∀ y', delay' g2' y y' → ∃ x', delay' g1' x x' ∧ ▷ R x'.car y'.car)
    ∧ (∀ fx, func' g1' x fx → ∃ fy, func' g2' y fy ∧ ∀ x' y',
            R x' y' -∗ R (fx x') (fy y'))
    ∧ (∀ fy, func' g2' y fy → ∃ fx, func' g1' x fx ∧ ∀ x' y',
            R x' y' -∗ R (fx x') (fy y')))

instance IsBisimulation_ne : NonExpansive (IsBisimulation (PROP := PROP) g1 g2) where
  ne n r1 r2 hr := by
    simp [IsBisimulation]
    refine forall_ne (fun _ => forall_ne (fun _ => ?_))
    refine wand_ne.ne (hr _ _) ?_
    repeat' refine and_ne.ne ?_ ?_
    · refine forall_ne (fun _ => forall_ne (fun _ => ?_))
      refine imp_ne.ne ((trans_ne3 _).ne .rfl .rfl .rfl) ?_
      refine exists_ne (fun _ => ?_)
      refine and_ne.ne ((trans_ne3 _).ne .rfl .rfl .rfl) ?_
      exact later_ne.ne (hr _ _)
    · refine forall_ne (fun _ => forall_ne (fun _ => ?_))
      refine imp_ne.ne ((trans_ne3 _).ne .rfl .rfl .rfl) ?_
      refine exists_ne (fun _ => ?_)
      refine and_ne.ne ((trans_ne3 _).ne .rfl .rfl .rfl) ?_
      exact later_ne.ne (hr _ _)
    · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
      exact (halt_ne2 _).ne .rfl .rfl
      exact (halt_ne2 _).ne .rfl .rfl
    · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
      exact (halt_ne2 _).ne .rfl .rfl
      exact (halt_ne2 _).ne .rfl .rfl
    · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
      exact later_ne.ne (hr _ _)
    · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
      exact later_ne.ne (hr _ _)
    · refine forall_ne (fun _ => imp_ne.ne ((func_ne2 _).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((func_ne2 _).ne .rfl .rfl) ?_)
      refine forall_ne (fun _ => forall_ne (fun _ => ?_))
      exact wand_ne.ne (later_ne.ne (hr _ _)) (later_ne.ne (hr _ _))
    · refine forall_ne (fun _ => imp_ne.ne ((func_ne2 _).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((func_ne2 _).ne .rfl .rfl) ?_)
      refine forall_ne (fun _ => forall_ne (fun _ => ?_))
      exact wand_ne.ne (later_ne.ne (hr _ _)) (later_ne.ne (hr _ _))

instance IsBisimulation'_ne : NonExpansive (IsBisimulation' (PROP := PROP) g1' g2') where
  ne n r1 r2 hr := by
    simp [IsBisimulation']
    refine forall_ne (fun _ => forall_ne (fun _ => ?_))
    refine wand_ne.ne (hr _ _) ?_
    repeat' refine and_ne.ne ?_ ?_
    · refine forall_ne (fun _ => forall_ne (fun x' => ?_))
      refine imp_ne.ne ((trans'_ne3 _).ne .rfl .rfl .rfl) ?_
      refine exists_ne (fun _ => ?_)
      exact and_ne.ne ((trans'_ne3 g2').ne .rfl .rfl .rfl) (hr _ _)
    · refine forall_ne (fun _ => forall_ne (fun y' => ?_))
      refine imp_ne.ne ((trans'_ne3 g2').ne .rfl .rfl .rfl) ?_
      refine exists_ne (fun _ => ?_)
      exact and_ne.ne ((trans'_ne3 _).ne .rfl .rfl .rfl) (hr _ _)
    · refine forall_ne (fun _ => imp_ne.ne ?_ ?_)
      exact (halt'_ne2 _).ne .rfl .rfl
      exact (halt'_ne2 _).ne .rfl .rfl
    · refine forall_ne (fun _ => imp_ne.ne ?_ ?_)
      exact (halt'_ne2 _).ne .rfl .rfl
      exact (halt'_ne2 _).ne .rfl .rfl
    · refine forall_ne (fun _ => imp_ne.ne .rfl ?_)
      refine exists_ne (fun _ => and_ne.ne .rfl ?_)
      exact later_ne.ne (hr _ _)
    · refine forall_ne (fun _ => imp_ne.ne .rfl ?_)
      refine exists_ne (fun _ => and_ne.ne .rfl ?_)
      exact later_ne.ne (hr _ _)
    · refine forall_ne (fun _ => imp_ne.ne ((func'_ne2 _).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((func'_ne2 _).ne .rfl .rfl) ?_)
      refine forall_ne (fun _ => forall_ne (fun _ => ?_))
      exact wand_ne.ne (hr _ _) (hr _ _)
    · refine forall_ne (fun _ => imp_ne.ne ((func'_ne2 _).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((func'_ne2 _).ne .rfl .rfl) ?_)
      refine forall_ne (fun _ => forall_ne (fun _ => ?_))
      exact wand_ne.ne (hr _ _) (hr _ _)

set_option synthInstance.maxSize 512 in
instance IsBisimulation_plain {R : X -n> Y -n> PROP}
  [∀ x y, Plain (R x y)] [∀ x y, Absorbing (R x y)]
  : Plain (IsBisimulation g1 g2 R) := by
    unfold IsBisimulation
    infer_instance
set_option synthInstance.maxSize 512 in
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

theorem bisimulation_later_embed (R : X -n> Y -n> PROP) :
  IsBisimulation' g1' g2' R ⊢@{PROP}
    IsBisimulation (proc_later_embed g1') (proc_later_embed g2') R := by sorry

def bisimilar.pre
  (R : X -n> Y -n> PROP) : X -n> Y -n> PROP := by
    refine ⟨ fun x => ⟨ fun y => ?_, ⟨ ?ne1 ⟩ ⟩, ⟨ ?ne2 ⟩ ⟩
    exact iprop(
      (∀ a x', trans g1 x a x' → ∃ y', trans g2 y a y' ∧ ▷ R x'.car y'.car)
    ∧ (∀ a y', trans g2 y a y' → ∃ x', trans g1 x a x' ∧ ▷ R x'.car y'.car)
    ∧ (∀ v, halt g1 x v → halt g2 y v)
    ∧ (∀ v, halt g2 y v → halt g1 x v)
    ∧ (∀ x', delay g1 x x' → ∃ y', delay g2 y y' ∧ ▷ R x'.car y'.car)
    ∧ (∀ y', delay g2 y y' → ∃ x', delay g1 x x' ∧ ▷ R x'.car y'.car)
    ∧ (∀ fx, func g1 x fx → ∃ fy, func g2 y fy ∧ ∀ x' y',
            ▷ R x'.car y'.car -∗ ▷ R (fx <*> x').car (fy <*> y').car)
    ∧ (∀ fy, func g2 y fy → ∃ fx, func g1 x fx ∧ ∀ x' y',
            ▷ R x'.car y'.car -∗ ▷ R (fx <*> x').car (fy <*> y').car))
    case ne1 =>
      intro n y1 y2 hy
      repeat' refine and_ne.ne ?_ ?_
      · refine forall_ne (fun a => forall_ne (fun x' => ?_))
        refine imp_ne.ne ((trans_ne3 _).ne .rfl .rfl .rfl) ?_
        refine exists_ne (fun y' => ?_)
        refine and_ne.ne ((trans_ne3 _).ne hy .rfl .rfl) ?_
        apply later_ne.ne; apply R.ne.ne; apply Dist.rfl
      · refine forall_ne (fun a => forall_ne (fun y' => ?_))
        refine imp_ne.ne ((trans_ne3 _).ne hy .rfl .rfl) ?_
        refine exists_ne (fun x' => ?_)
        refine and_ne.ne ((trans_ne3 _).ne .rfl .rfl .rfl) ?_
        apply later_ne.ne; apply R.ne.ne; apply Dist.rfl
      · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
        exact (halt_ne2 _).ne .rfl .rfl
        exact (halt_ne2 _).ne hy .rfl
      · refine forall_ne (fun v => imp_ne.ne ?_ ?_)
        exact (halt_ne2 _).ne hy .rfl
        exact (halt_ne2 _).ne .rfl .rfl
      · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 _).ne .rfl .rfl) ?_)
        exact exists_ne (fun _ => and_ne.ne ((delay_ne2 _).ne hy .rfl) .rfl)
      · refine forall_ne (fun _ => imp_ne.ne ((delay_ne2 _).ne hy .rfl) ?_)
        exact exists_ne (fun _ => and_ne.ne ((delay_ne2 _).ne .rfl .rfl) .rfl)
      · refine forall_ne (fun _ => imp_ne.ne ((func_ne2 _).ne .rfl .rfl) ?_)
        exact exists_ne (fun _ => and_ne.ne ((func_ne2 _).ne hy .rfl) .rfl)
      · refine forall_ne (fun _ => imp_ne.ne ((func_ne2 _).ne hy .rfl) ?_)
        exact exists_ne (fun _ => and_ne.ne ((func_ne2 _).ne .rfl .rfl) .rfl)
    case ne2 =>
      intro n x1 x2 hx y
      simp
      repeat' refine and_ne.ne ?_ ?_
      · refine forall_ne (fun a => forall_ne (fun x' => ?_))
        refine imp_ne.ne ((trans_ne3 g1).ne hx .rfl .rfl) ?_
        refine exists_ne (fun y' => ?_)
        refine and_ne.ne ((trans_ne3 g2).ne .rfl .rfl .rfl) ?_
        apply later_ne.ne; apply R.ne.ne; apply Dist.rfl
      · refine forall_ne (fun a => forall_ne (fun y' => ?_))
        refine imp_ne.ne ((trans_ne3 g2).ne .rfl .rfl .rfl) ?_
        refine exists_ne (fun x' => ?_)
        refine and_ne.ne ((trans_ne3 g1).ne hx .rfl .rfl) ?_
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
      · refine forall_ne (fun _ => imp_ne.ne ((func_ne2 _).ne hx .rfl) ?_)
        exact exists_ne (fun _ => and_ne.ne ((func_ne2 _).ne .rfl .rfl) .rfl)
      · refine forall_ne (fun _ => imp_ne.ne ((func_ne2 _).ne .rfl .rfl) ?_)
        exact exists_ne (fun _ => and_ne.ne ((func_ne2 _).ne hx .rfl) .rfl)

instance bisimilar.pre.contractive : Contractive (bisimilar.pre g1 g2 (PROP := PROP)) where
  distLater_dist hr := by
    intro x y
    simp [pre]
    repeat' refine and_ne.ne ?_ ?_
    · refine forall_ne (fun a => forall_ne (fun x' => ?_))
      refine imp_ne.ne ((trans_ne3 g1).ne .rfl .rfl .rfl) ?_
      refine exists_ne (fun y' => ?_)
      refine and_ne.ne ((trans_ne3 g2).ne .rfl .rfl .rfl) ?_
      apply Contractive.distLater_dist
      intro m hle; apply hr m hle
    · refine forall_ne (fun a => forall_ne (fun y' => ?_))
      refine imp_ne.ne ((trans_ne3 g2).ne .rfl .rfl .rfl) ?_
      refine exists_ne (fun x' => ?_)
      refine and_ne.ne ((trans_ne3 g1).ne .rfl .rfl .rfl) ?_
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
    · refine forall_ne (fun _ => imp_ne.ne ((func_ne2 _).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((func_ne2 _).ne .rfl .rfl) ?_)
      refine forall_ne (fun _ => forall_ne (fun _ => ?_))
      refine wand_ne.ne ?_ ?_
        <;> apply Contractive.distLater_dist
        <;> intro m hle
        <;> apply hr m hle
    · refine forall_ne (fun _ => imp_ne.ne ((func_ne2 _).ne .rfl .rfl) ?_)
      refine exists_ne (fun _ => and_ne.ne ((func_ne2 _).ne .rfl .rfl) ?_)
      refine forall_ne (fun _ => forall_ne (fun _ => ?_))
      refine wand_ne.ne ?_ ?_
        <;> apply Contractive.distLater_dist
        <;> intro m hle
        <;> apply hr m hle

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
    iclear Hbi'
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
      icases Hdelay $$ Hx with ⟨%y', Hstep⟩
      iexists y'
      isplit
      · icases Hstep with ⟨$, -⟩
      · icases Hstep with ⟨-, Hr⟩
        inext
        iapply IH $$ Hbi Hr
    · icases Hclauses with ⟨-, -, -, -, -, Hdelay, -⟩
      iintro %y' #Hy
      icases Hdelay $$ Hy with ⟨%x', Hstep⟩
      iexists x'
      isplit
      · icases Hstep with ⟨$, -⟩
      · icases Hstep with ⟨-, Hr⟩
        inext
        iapply IH $$ Hbi Hr
    · icases Hclauses with ⟨-, -, -, -, -, -, Hfunc⟩
      iintro %fx #Hfx
      icases Hfunc $$ Hfx with ⟨%fy, Hstep⟩
      iexists fy
      isplit
      · icases Hstep with ⟨$, -⟩
      · icases Hstep with ⟨-, Hr⟩
        iintro %x' %y' Hrf
        ispecialize Hr $$ %x' %y'
        inext
        iapply IH $$ Hbi
        -- FIXME: this theorem does not hold
        sorry
    · sorry

omit [Inhabited Label] in
theorem bisimilar_is_bisimulation
  : ⊢@{PROP} IsBisimulation g1 g2 (bisimilar g1 g2) := by
    isimp [IsBisimulation]
    iintro %x %y Hr
    ieval (change _ ⊢@{PROP} bisimilar.pre g1 g2 (bisimilar g1 g2) x y)
    iapply (bisimilar_unfold g1 g2 x y).mp $$ Hr

end ApplicativeBisimulation

section WeakestPre
end WeakestPre

end Iris.Examples.HigherOrderProcesses
