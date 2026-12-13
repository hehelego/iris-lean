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
  SumOF (LaterOF (HomOF IdOF IdOF))  <|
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

/-- Guard the visible successors, leaving delays and functions already guarded. -/
noncomputable def proc_later_embed : X -n> ProcF Value Label X X :=
  (Sum.mapO Hom.id (Sum.mapO Hom.id (Sum.mapO Hom.id
    (Hyperspace.map (Prod.mapO Hom.id ⟨Later.next, inferInstance⟩))))).comp g'

def halt (x : X) (v : Value) : PROP := iprop(g x ≡ .inl v)
def delay (x : X) (q : Later X) : PROP := iprop(g x ≡ .inr (.inl q))
def function (x : X) (f : Later (X -n> X)) : PROP := iprop(g x ≡ .inr (.inr (.inl f)))
def trans (x : X) (a : Label) (q : Later X) : PROP := iprop(
  match g x with
  | .inr (.inr (.inr s)) => (a, q) ∈ s
  | _ => False)

def halt' (x : X) (v : Value) : PROP := iprop(g' x ≡ .inl v)
def delay' (x : X) (q : Later X) : PROP := iprop(g' x ≡ .inr (.inl q))
def function' (x : X) (f : Later (X -n> X)) : PROP := iprop(g' x ≡ .inr (.inr (.inl f)))
def trans' (x : X) (a : Label) (q : X) : PROP := iprop(
  match g' x with
  | .inr (.inr (.inr s)) => (a, q) ∈ s
  | _ => False)

/-- Testing a guarded function with an argument produces a guarded result. -/
def applyLater (u : X) : Later (X -n> X) -n> Later X := laterMap (OFE.applyNe u)

instance : Plain (halt g x v : PROP) := by unfold halt; infer_instance
instance : Plain (delay g x q : PROP) := by unfold delay; infer_instance
instance : Plain (function g x f : PROP) := by unfold function; infer_instance
instance : Plain (trans g x a q : PROP) := by
  unfold trans internalMem'
  split <;> infer_instance
instance : Plain (halt' g' x v : PROP) := by unfold halt'; infer_instance
instance : Plain (delay' g' x q : PROP) := by unfold delay'; infer_instance
instance : Plain (function' g' x f : PROP) := by unfold function'; infer_instance
instance : Plain (trans' g' x a q : PROP) := by
  unfold trans' internalMem'
  split <;> infer_instance

instance : Persistent (halt g x v : PROP) := plain_persistent
instance : Persistent (delay g x q : PROP) := plain_persistent
instance : Persistent (function g x f : PROP) := plain_persistent
instance : Persistent (trans g x a q : PROP) := plain_persistent
instance : Persistent (halt' g' x v : PROP) := plain_persistent
instance : Persistent (delay' g' x q : PROP) := plain_persistent
instance : Persistent (function' g' x f : PROP) := plain_persistent
instance : Persistent (trans' g' x a q : PROP) := plain_persistent

instance : Absorbing (halt g x v : PROP) := by unfold halt; infer_instance
instance : Absorbing (delay g x q : PROP) := by unfold delay; infer_instance
instance : Absorbing (function g x f : PROP) := by unfold function; infer_instance
instance : Absorbing (trans g x a q : PROP) := by unfold trans; split <;> infer_instance
instance : Absorbing (halt' g' x v : PROP) := by unfold halt'; infer_instance
instance : Absorbing (delay' g' x q : PROP) := by unfold delay'; infer_instance
instance : Absorbing (function' g' x f : PROP) := by unfold function'; infer_instance
instance : Absorbing (trans' g' x a q : PROP) := by unfold trans'; split <;> infer_instance

instance halt_ne2 : NonExpansive₂ (halt g : X → Value → PROP) where
  ne _ _ _ hx _ _ hv := NonExpansive₂.ne (f := internalEq) (g.ne.ne hx) (dist_inl hv)

instance delay_ne2 : NonExpansive₂ (delay g : X → Later X → PROP) where
  ne _ _ _ hx _ _ hq := NonExpansive₂.ne (f := internalEq) (g.ne.ne hx) (dist_inr (dist_inl hq))

instance function_ne2 : NonExpansive₂ (function g : X → Later (X -n> X) → PROP) where
  ne _ _ _ hx _ _ hf :=
    NonExpansive₂.ne (f := internalEq) (g.ne.ne hx) (dist_inr (dist_inr (dist_inl hf)))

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

section WeakestPre
end WeakestPre

end Iris.Examples.HigherOrderProcesses
