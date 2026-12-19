/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Examples.LabeledProcesses

public section

namespace Iris.Examples.GCSS

open Iris BI OFE COFE LabeledProcesses Hyperspace WithEmpty

section LaterMapPair

variable [OFE A] [OFE B] [OFE C] (f : A × B -n> C)

private noncomputable def pairFix1 (b : B) : A -n> C :=
  ⟨fun a => f (a, b), ⟨fun {_ _ _} h => f.ne.ne (dist_prod_ext h .rfl)⟩⟩

private noncomputable def pairFix2 (a : A) : B -n> C :=
  ⟨fun b => f (a, b), ⟨fun {_ _ _} h => f.ne.ne (dist_prod_ext .rfl h)⟩⟩

private noncomputable def laterMapPair : Later A × Later B -n> Later C where
  f xy := .next (f (xy.1.car, xy.2.car))
  ne.ne _ _ _ h := fun m hm => f.ne.ne (dist_prod_ext (dist_fst h m hm) (dist_snd h m hm))

private theorem laterMapPair_dist {f g : A × B -n> C}
    (hf : DistLater n f g) (hp : p ≡{n}≡ p') (hq : q ≡{n}≡ q') :
    laterMapPair f (p, q) ≡{n}≡ laterMapPair g (p', q') := by
  intro m hm
  exact (hf m hm _).trans (g.ne.ne (dist_prod_ext (hp m hm) (hq m hm)))

end LaterMapPair

/-! # CCS case study.
  A mix and match of the JFP 2025 choice tree CCS example
  and the MSCS 2000 probabilistic tree PGCCS example -/

abbrev Chan := String
abbrev Relabel := Chan → Chan

inductive Act where
  | tau
  | send (c : Chan)
  | recv (c : Chan)
  deriving DecidableEq

def Act.op : Act → Act
  | .tau => .tau
  | .send c => .recv c
  | .recv c => .send c

theorem Act.op_op (a : Act) : a.op.op = a := by cases a <;> rfl

def Act.pair (a b : Act) : Bool := decide (a = b.op)

def Act.useCh (ch : Chan) : Act → Bool
  | .tau => false
  | .send c | recv c => decide (c = ch)

def Act.relabel (r : Chan → Chan) : Act → Act
  | .tau => .tau
  | .send c => .send (r c)
  | .recv c => .recv (r c)

abbrev Var N := Fin N

inductive Stmt (N : Nat) where
  | nil
  | var (x : Var N)
  | act (a : Act) (p : Stmt N)
  | sum (p q : Stmt N)
  | par (p q : Stmt N)
  | restrict (c : Chan) (p : Stmt N)
  | relabel (r : Relabel) (p : Stmt N)

variable {N : Nat}

scoped notation "nil" => Stmt.nil
scoped notation:80 (priority := high) a:81 " ·· " p:80 => Stmt.act a p
scoped infixl:65 " ∥ " => Stmt.par
scoped infixl:66 " ⊕ " => Stmt.sum
scoped notation:80 p:81 " \\ " c:81 => Stmt.restrict c p
scoped notation:80 p:81 "[" r:81 "]" => Stmt.relabel r p
scoped prefix:max "#" => Stmt.var
scoped prefix:max "τ" => Act.tau
scoped prefix:max "↑" => Act.send
scoped prefix:max "↓" => Act.recv

inductive Guarded : Stmt N → Type where
  | nil : Guarded nil
  | act : Guarded (a ·· p)
  | par : Guarded p → Guarded q → Guarded (p ∥ q)
  | sum : Guarded p → Guarded q → Guarded (p ⊕ q)
  | restrict : Guarded p → Guarded (p [r])
  | relabel : Guarded p → Guarded (p \ c)

abbrev Decl N := Var N → Stmt N

class GuardedDecl (σ : Decl N) where
  guardedDecl : ∀ x, Guarded (σ x)

variable {σ : Decl N}

inductive Step (σ : Decl N) : Stmt N → Act → Stmt N → Prop where
  | act : Step σ (a ·· p) a p
  | sumL : Step σ p a p' → Step σ (p ⊕ q) a p'
  | sumR : Step σ q a q' → Step σ (p ⊕ q) a q'
  | parL : Step σ p a p' → Step σ (p ∥ q) a (p' ∥ q)
  | parR : Step σ q a q' → Step σ (p ∥ q) a (p ∥ q')
  | parLR : Step σ p a p' → Step σ q a.op q' → Step σ (p ∥ q) .tau (p' ∥ q')
  | restrict : Step σ p a p' → a.useCh c = false → Step σ (p \ c) a (p' \ c)
  | relabel : Step σ p a p' → Step σ (p [r]) (a.relabel r) (p' [r])
  | lookup : Step σ (σ x) a p → Step σ (# x) a p

abbrev SynStep N := Act × Stmt N
abbrev SynSteps N := List (SynStep N)

/-- Compute the steps a CCS process can based its AST. -/
private def syn_steps.pre (declSteps : Var N → SynSteps N) : Stmt N → SynSteps N
  | .nil => []
  | .var x => declSteps x
  | .act a p => [(a, p)]
  | .sum p q => syn_steps.pre declSteps p ++ syn_steps.pre declSteps q
  | .par p q =>
    let ps := syn_steps.pre declSteps p
    let qs := syn_steps.pre declSteps q
    let pFst := ps.map fun (a, p') => (a, p' ∥ q)
    let qFst := qs.map fun (a, q') => (a, p ∥ q')
    let pqSync := ps.flatMap fun (a, p') => qs.filterMap fun (b, q') =>
      if decide (b = a.op) then some (.tau, p' ∥ q') else none
    pFst ++ qFst ++ pqSync
  | .restrict c p => (syn_steps.pre declSteps p).filterMap fun (a, p') =>
      if a.useCh c then none else some (a, p' \ c)
  | .relabel r p => (syn_steps.pre declSteps p).map fun (a, p') => (a.relabel r, p' [r])

/-- For guarded CCS, we always take a step before having a variable lookup
    So the `declSteps` part is actually not used. -/
private theorem syn_steps.pre_guarded {p} (h : Guarded p) (ds ds' : Var N → SynSteps N)
  : syn_steps.pre ds p = syn_steps.pre ds' p := by
  induction h <;> simp_all [syn_steps.pre]

private theorem syn_steps.pre_sound {declSteps : Var N → SynSteps N}
    (dsSound : ∀ x a q, (a, q) ∈ declSteps x → Step σ (σ x) a q)
    {p a q} (h : (a, q) ∈ syn_steps.pre declSteps p) : Step σ p a q := by
  induction p generalizing a q with
  | «nil» => simp only [syn_steps.pre, List.not_mem_nil] at h
  | var x => exact .lookup (dsSound x a q h)
  | act b p _ =>
    simp only [syn_steps.pre, List.mem_singleton] at h
    cases h
    exact .act
  | sum p q ihp ihq =>
    simp only [syn_steps.pre] at h
    rcases List.mem_append.mp h with h | h
    · exact .sumL (ihp h)
    · exact .sumR (ihq h)
  | par p q ihp ihq =>
    simp only [syn_steps.pre, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨⟨b, q'⟩, hm, heq⟩ := List.mem_map.mp h
      cases heq
      obtain s := ihp hm
      exact .parL s
    · obtain ⟨⟨b, q'⟩, hm, heq⟩ := List.mem_map.mp h
      cases heq
      obtain s := ihq hm
      exact .parR s
    · obtain ⟨⟨a, p'⟩, hp, h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨b, q'⟩, hq, heq⟩ := List.mem_filterMap.mp h
      simp at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact .parLR (ihp hp) (ihq hq)
  | restrict p c ih =>
    simp only [syn_steps.pre] at h
    obtain ⟨⟨a, p'⟩, hp, heq⟩ := List.mem_filterMap.mp h
    simp at heq
    obtain ⟨hc, rfl, rfl⟩ := heq
    exact .restrict (ih hp) hc
  | relabel p r ih =>
    obtain ⟨⟨a, p'⟩, hp, heq⟩ := List.mem_map.mp h
    simp at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact .relabel (ih hp)

private theorem syn_steps.pre_complete {declSteps : Var N → SynSteps N}
    (dsComp : ∀ x, declSteps x = syn_steps.pre declSteps (σ x))
    {p a q} (h : Step σ p a q) :
    (a, q) ∈ syn_steps.pre declSteps p := by
  induction h with
  | act => simp only [syn_steps.pre, List.mem_singleton]
  | sumL _ ih => exact List.mem_append_left _ ih
  | sumR _ ih => exact List.mem_append_right _ ih
  | parL _ ih =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ih))
  | parR _ ih =>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ih))
  | parLR _ _ ihp ihq =>
    apply List.mem_append_right
    apply List.mem_flatMap_of_mem ihp
    simp
    exact ihq
  | restrict _ hc ih =>
    apply List.mem_filterMap.mpr
    simp
    exact ⟨_, _, ih, hc, rfl, rfl⟩
  | relabel _ ih => exact List.mem_map_of_mem ih
  | lookup _ ih => simpa only [syn_steps.pre, dsComp]


variable [hGD : GuardedDecl σ]

/-- Compute steps correctly, provided that all declarations are guarded.
    When analysing a guarded declaration, no further variable lookup will is necessary.
    Therefore, we just give dummy constant list. -/
def syn_steps (σ : Decl N) : Stmt N → SynSteps N :=
  syn_steps.pre (fun x => syn_steps.pre (fun _ => []) (σ x))

theorem syn_steps_iff_step {p a q} : (a, q) ∈ syn_steps σ p ↔ Step σ p a q := by
  constructor
  case mp =>
    intro h
    apply syn_steps.pre_sound _ h
    intro x b r hr
    exact syn_steps.pre_sound (declSteps := fun _ => [])
      (fun _ _ _ hn => by simp only [List.not_mem_nil] at hn) hr
  case mpr =>
    rintro s
    apply syn_steps.pre_complete _ s
    intro x
    exact syn_steps.pre_guarded (hGD.guardedDecl x) _ _

-- OFE instances before using the recursive domain

instance : COFE Act := ofDiscrete _
instance : Inhabited Act := ⟨ .tau ⟩
instance : Discrete Act := ⟨fun h => h⟩
instance : COFE (Var N) := ofDiscrete _
instance : Discrete (Var N) := ⟨fun h => h⟩
instance : COFE (Stmt N) := ofDiscrete _
instance : Discrete (Stmt N) := ⟨fun h => h⟩
instance : COFE (Decl N) := ofDiscrete _
instance : Discrete (Decl N) := ⟨fun h => funext fun x => Discrete.discrete (h x)⟩

/-- The AST analysis based next step computation is a co-algebra on CSS syntax -/
def steps_coalg' (σ : Decl N) : Stmt N -n> ProcF' Act (Stmt N) (Stmt N) where
  f p := WithEmpty.fromList (syn_steps σ p)
  ne.ne _ _ _ h := Discrete.discrete h ▸ .rfl

theorem steps_coalg_mem_iff_step (p : Stmt N) (a : Act) (q : Stmt N) :
  mem (a, q) (steps_coalg' σ p) ↔ Step σ p a q := by
    simp only [steps_coalg', WithEmpty.mem_fromList, syn_steps_iff_step]

/-- Guarded CCS program reduction as a coalgebra. -/
noncomputable def step_coalg (σ : Decl N) : Stmt N -n> ProcF Act (Stmt N) (Stmt N) :=
  proc_later_embed (steps_coalg' σ)

abbrev Equiv (σ : Decl N) (p q : Stmt N) := Bisimilar (step_coalg σ) (step_coalg σ) p q

scoped notation:50 p:51 " ~<" σ ">~ " q:51 => Equiv σ p q

/-- semantic domain for CCS. `D ≅ Option(Hyperspace (Act × Later D))` -/
abbrev D := Proc Act
abbrev SemDecl N := Var N → D
abbrev SemStep := Act × Later D
abbrev D1 := Proc1 Act

/-- The final coalgebra semantics of the step coalgebra -/
noncomputable def final_sem (σ : Decl N) : Stmt N -n> D := final_homo (step_coalg σ)
omit hGD in
/-- This is automatically fully abstract with respect to the bisimilarity on step co-algebras -/
theorem final_sem_eq_iff (p q : Stmt N)
  : p ~<σ>~ q ↔ final_sem σ p = final_sem σ q :=
    final_fully_abstract (step_coalg σ) (step_coalg σ) p q

noncomputable def nilD : D := fold none

noncomputable def actD : Act -n> D -n> D where
  f a := {
    f p := fold (single (a, .next p)),
    ne.ne _ _ _ h := fold.ne.ne (singleton_ne.ne (dist_prod_ext .rfl h.distLater))
  }
  ne.ne _ _ _ h _ := fold.ne.ne (singleton_ne.ne (dist_prod_ext h .rfl))

instance : Contractive (actD a) where
  distLater_dist h := fold.ne.ne (singleton_ne.ne (dist_prod_ext .rfl h))

noncomputable def sumD : D × D -n> D where
  f pq := fold (union (unfold pq.1) (unfold pq.2))
  ne.ne _ _ _ h := fold.ne.ne (union_dist (unfold.ne.ne (dist_fst h)) (unfold.ne.ne (dist_snd h)))

/-- Keep a semantic step as a singleton head when the test succeeds. -/
private noncomputable def emit (keep : Bool) : SemStep -n> D1 where
  f e := if keep then single e else none
  ne.ne _ _ _ h := by
    cases keep
    · exact .rfl
    · exact singleton_ne.ne h

/-- unfold, apply a function on all successive processes, fold back.
    The actions label are kept. -/
private noncomputable def mapSucc (s : D1) (f : Later D -n> Later D) : D1 :=
  bind s (singleHom.comp (Prod.mapO Hom.id f))

private theorem mapSucc_dist {f g : Later D -n> Later D}
    (hs : s ≡{n}≡ t) (hf : f ≡{n}≡ g) : mapSucc s f ≡{n}≡ mapSucc t g :=
  bind_dist hs fun step => singleHom.ne.ne (dist_prod_ext .rfl (hf step.2))

private abbrev delayPar : Type := Later D × Later D -n> Later D

-- this is a definition by guarded recursion / unique fixed point.
-- `par: delayPar` is basically the inductive hypothesis that can be used under a later.

/-- force two transition to synchronize
  "one" in the sense of a pair of two *single* transition steps.
-/
private noncomputable def syncOne (par : delayPar) : SemStep -n> SemStep -n> D1 where
  f a := {
    f b := emit (b.1.pair a.1) (.tau, par (a.2, b.2))
    ne.ne _ _ _ h := by
      rw [Discrete.discrete (dist_fst h)]
      exact (emit _).ne.ne <| dist_prod_ext .rfl <| par.ne.ne (dist_prod_ext .rfl (dist_snd h))
  }
  ne.ne _ _ _ h := by
    intro b
    rw [Discrete.discrete (dist_fst h)]
    exact (emit _).ne.ne <| dist_prod_ext .rfl <| par.ne.ne (dist_prod_ext (dist_snd h) .rfl)

private instance syncOne_ne : NonExpansive syncOne where
  ne _ _ _ hf a b := (emit _).ne.ne <| dist_prod_ext .rfl (hf (a.2, b.2))

/-- force synchronization across 2 collections of transitions -/
private noncomputable def syncs (par : delayPar) (s t : D1) : D1 :=
  bind s {
    f a := bind t (syncOne par a)
    ne.ne _ _ _ h := bind_dist .rfl ((syncOne par).ne.ne h)
  }

private instance syncs_ne : NonExpansive syncs where
  ne _ _ _ hf _ _ := bind_dist .rfl fun a => bind_dist .rfl (syncOne_ne.ne hf a)

/-- Combine steps by the left process, steps by the right process, and synchronized steps. -/
noncomputable def parD.pre (self : D × D -n> D) : D × D -n> D where
  f pq :=
    let s := unfold pq.1
    let t := unfold pq.2
    let laterPar := laterMapPair self
    fold <| union (mapSucc s (pairFix1 laterPar (.next pq.2)))
         <| union (mapSucc t (pairFix2 laterPar (.next pq.1)))
         <| syncs laterPar s t
  ne.ne _ _ _ h := by
    have hp := dist_fst h
    have hq := dist_snd h
    have hs := unfold.ne.ne hp
    have ht := unfold.ne.ne hq
    exact fold.ne.ne <| union_dist (mapSucc_dist hs fun _ => laterMapPair_dist .rfl .rfl hq.distLater)
      (union_dist (mapSucc_dist ht fun _ => laterMapPair_dist .rfl hp.distLater .rfl)
        (bind_dist hs fun _ => bind_dist ht .rfl))

instance : Contractive parD.pre where
  distLater_dist hf pq := fold.ne.ne <|
    union_dist (mapSucc_dist .rfl fun _ => laterMapPair_dist hf .rfl .rfl)
      (union_dist (mapSucc_dist .rfl fun _ => laterMapPair_dist hf .rfl .rfl)
        (syncs_ne.ne (fun _ => laterMapPair_dist hf .rfl .rfl) (unfold pq.1) (unfold pq.2)))

/-- Drop steps on the restricted channel -/
noncomputable def restrictD.pre (c : Chan) (self : D -n> D) : D -n> D where
  f p :=
    let self' := laterMap self
    let emitRestricted : SemStep -n> D1 := {
      f step := emit (!step.1.useCh c) (step.1, self' step.2)
      ne.ne _ _ _ h := by
        rw [OFE.Discrete.discrete (dist_fst h)]
        exact (emit _).ne.ne (dist_prod_ext .rfl (self'.ne.ne (dist_snd h)))
    }
    fold (bind (unfold p) emitRestricted)
  ne.ne _ _ _ h := fold.ne.ne
    (bind_dist (unfold.ne.ne h) .rfl)

instance : Contractive (restrictD.pre c) where
  distLater_dist hf _ := fold.ne.ne (bind_dist .rfl fun step =>
    (emit _).ne.ne (dist_prod_ext .rfl ((Contractive.distLater_dist (f := laterMap) hf) step.2)))

/-- Relabel each semantic step and map its continuation. -/
noncomputable def relabelD.pre (r : Relabel) (self : D -n> D) : D -n> D where
  f p :=
    let mapLabel : Act -n> Act := ⟨Act.relabel r, ⟨fun _ _ _ h => Discrete.discrete h ▸ .rfl⟩⟩
    fold (bind (unfold p) (singleHom.comp (Prod.mapO mapLabel (laterMap self))))
  ne.ne _ _ _ h := fold.ne.ne
    (bind_dist (unfold.ne.ne h) .rfl)

instance : Contractive (relabelD.pre r) where
  distLater_dist hf _ := fold.ne.ne (bind_dist .rfl fun step =>
    singleHom.ne.ne (dist_prod_ext .rfl ((Contractive.distLater_dist (f := laterMap) hf) step.2)))

noncomputable def parD : D × D -n> D := fixpoint parD.pre

noncomputable def restrictD (c : Chan) : D -n> D := fixpoint (restrictD.pre c)

noncomputable def relabelD (r : Relabel) : D -n> D := fixpoint (relabelD.pre r)

/-! ## Algebraic laws of the semantic combinators -/

theorem sumD_comm (p q : D) : sumD (p, q) = sumD (q, p) := by
  apply congrArg fold
  apply eq_dist_2
  intro n
  exact WithEmpty.dist_iff_memN.mpr fun _ => by simp only [WithEmpty.memN_union, or_comm]

theorem sumD_assoc (p q r : D) : sumD (sumD (p, q), r) = sumD (p, sumD (q, r)) := by
  simp only [sumD, unfold_fold]
  apply congrArg fold
  apply eq_dist_2
  intro n
  exact WithEmpty.dist_iff_memN.mpr fun _ => by simp only [WithEmpty.memN_union, or_assoc]

theorem sumD_idem (p : D) : sumD (p, p) = p := by
  refine Eq.trans ?_ (fold_unfold p)
  apply congrArg fold
  apply eq_dist_2
  intro n
  exact WithEmpty.dist_iff_memN.mpr fun _ => by simp only [WithEmpty.memN_union, or_self]

theorem sumD_nil (p : D) : sumD (p, nilD) = p := by
  refine Eq.trans ?_ (fold_unfold p)
  simp only [sumD, nilD, unfold_fold]
  apply congrArg fold
  apply eq_dist_2
  intro n
  exact WithEmpty.dist_iff_memN.mpr fun _ => by simp

private theorem parD_unfold (p q : D) : parD (p, q) = parD.pre parD (p, q) :=
  congrArg (· (p, q)) (fixpoint_unfold parD.pre.toContractiveHom)

private theorem syncs_swap_dist {f g : delayPar}
    (h : ∀ x y, f (x, y) ≡{n}≡ g (y, x)) (s t : D1) :
    syncs f s t ≡{n}≡ syncs g t s := by
  have hstep (a b : SemStep) : syncOne f a b ≡{n}≡ syncOne g b a := by
    change emit (b.1.pair a.1) (.tau, f (a.2, b.2)) ≡{n}≡
      emit (a.1.pair b.1) (.tau, g (b.2, a.2))
    have hpair : b.1.pair a.1 = a.1.pair b.1 := by
      simp only [Act.pair, decide_eq_decide]
      constructor <;> intro heq <;> rw [heq, Act.op_op]
    rw [hpair]
    exact (emit _).ne.ne (dist_prod_ext .rfl (h a.2 b.2))
  apply WithEmpty.dist_iff_memN.mpr
  intro e
  simp only [syncs, WithEmpty.memN_bind]
  constructor
  · rintro ⟨a, ha, b, hb, he⟩
    exact ⟨b, hb, a, ha, (WithEmpty.memN_congr .rfl (hstep a b)).mp he⟩
  · rintro ⟨b, hb, a, ha, he⟩
    exact ⟨a, ha, b, hb, (WithEmpty.memN_congr .rfl (hstep a b)).mpr he⟩

theorem parD_comm (p q : D) : parD (p, q) = parD (q, p) := by
  apply eq_dist_2
  intro n
  induction n using Nat.strongRecOn generalizing p q with
  | ind n ih =>
    have hswap (x y : Later D) :
        laterMapPair parD (x, y) ≡{n}≡ laterMapPair parD (y, x) :=
      fun m hm => ih m hm x.car y.car
    have hleft : mapSucc (unfold p) (pairFix1 (laterMapPair parD) (.next q)) ≡{n}≡
        mapSucc (unfold p) (pairFix2 (laterMapPair parD) (.next q)) :=
      mapSucc_dist .rfl fun x => hswap x (.next q)
    have hright : mapSucc (unfold q) (pairFix2 (laterMapPair parD) (.next p)) ≡{n}≡
        mapSucc (unfold q) (pairFix1 (laterMapPair parD) (.next p)) :=
      mapSucc_dist .rfl fun y => hswap (.next p) y
    have hsync := syncs_swap_dist hswap (unfold p) (unfold q)
    rw [parD_unfold p q, parD_unfold q p]
    apply fold.ne.ne
    apply WithEmpty.dist_iff_memN.mpr
    intro e
    simp only [WithEmpty.memN_union, WithEmpty.dist_iff_memN.mp hleft e,
      WithEmpty.dist_iff_memN.mp hright e, WithEmpty.dist_iff_memN.mp hsync e, or_left_comm]

theorem parD_nil (p : D) : parD (p, nilD) = p := by
  apply eq_dist_2
  intro n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    let f := pairFix1 (laterMapPair parD) (.next nilD)
    have hfix : f ≡{n}≡ Hom.id := fun x m hm => ih m hm x.car
    have hmap : mapSucc (unfold p) f ≡{n}≡ unfold p := calc
      mapSucc (unfold p) f ≡{n}≡ mapSucc (unfold p) Hom.id := mapSucc_dist .rfl hfix
      _ = unfold p := WithEmpty.bind_singleHom _
    rw [parD_unfold]
    refine OFE.Dist.trans ?_ (OFE.Dist.of_eq (fold_unfold p))
    apply fold.ne.ne
    apply WithEmpty.dist_iff_memN.mpr
    intro e
    simp only [WithEmpty.memN_union]
    rw [WithEmpty.dist_iff_memN.mp hmap e]
    simp only [nilD, unfold_fold, mapSucc, syncs, WithEmpty.bind_none,
      WithEmpty.memN_bind, WithEmpty.memN_none, and_false, exists_false, or_false]

/-- interpret CCS provided that we know how to interpret the declarations -/
noncomputable def interp (ρ : SemDecl N) : Stmt N → D
  | .nil => nilD
  | .var x => ρ x
  | .act a p => actD a (interp ρ p)
  | .sum p q => sumD (interp ρ p, interp ρ q)
  | .par p q => parD (interp ρ p, interp ρ q)
  | .restrict c p => restrictD c (interp ρ p)
  | .relabel r p => relabelD r (interp ρ p)

private theorem interp_dist {ρ ρ' : SemDecl N} (h : ρ ≡{n}≡ ρ') (p : Stmt N) :
    interp ρ p ≡{n}≡ interp ρ' p := by
  induction p with
  | «nil» => exact .rfl
  | var x => exact h x
  | act a p ih => exact (actD a).ne.ne ih
  | sum p q ihp ihq => exact sumD.ne.ne (dist_prod_ext ihp ihq)
  | par p q ihp ihq => exact parD.ne.ne (dist_prod_ext ihp ihq)
  | restrict c p ih => exact (restrictD c).ne.ne ih
  | relabel r p ih => exact (relabelD r).ne.ne ih

/-- interpreting guarded CCS create more equivalence -/
private theorem interp_guarded_distLater {ρ ρ' : SemDecl N} (h : DistLater n ρ ρ')
    {p : Stmt N} (hp : Guarded p) : interp ρ p ≡{n}≡ interp ρ' p := by
  induction hp with
  | «nil» => exact .rfl
  | act => exact (Contractive.distLater_dist fun m hm => interp_dist (h m hm) _)
  | par _ _ ihp ihq => exact parD.ne.ne (dist_prod_ext ihp ihq)
  | sum _ _ ihp ihq => exact sumD.ne.ne (dist_prod_ext ihp ihq)
  | restrict _ ih => exact (relabelD _).ne.ne ih
  | relabel _ ih => exact (restrictD _).ne.ne ih

private noncomputable def interp_env.pre (σ : Decl N) (ρ : SemDecl N) : SemDecl N :=
  fun x => interp ρ (σ x)

private instance : Contractive (interp_env.pre σ) :=
  ⟨fun h x => interp_guarded_distLater h (hGD.guardedDecl x)⟩

private noncomputable def interp_env (σ : Decl N) [GuardedDecl σ] : SemDecl N :=
  fixpoint (interp_env.pre σ)

/-- Denotational semantics of guarded CCS:
    1. Compute the denotation of the guarded declarations by guarded recursion.
    2. Using the semantic environment computed in step 1,
       Compute the denotation of a CCS AST by structural recursion -/
noncomputable def denote (σ : Decl N) [GuardedDecl σ] : Stmt N -n> D where
  f := interp (interp_env σ)
  ne.ne _ _ _ h := Discrete.discrete h ▸ .rfl

theorem denote_var (x : Var N) :
    denote σ (.var x) = denote σ (σ x) := by
  exact congrFun (fixpoint_unfold (interp_env.pre σ).toContractiveHom) x

theorem denote_unfold (p : Stmt N) :
    denote σ p = interp (fun x => denote σ (σ x)) p := by
  change interp (interp_env σ) p = _
  exact congrArg (interp · p) (funext (denote_var (σ := σ)))

/-- this denotational semantics is the unique solution of
    [f = interp (f ∘ σ)]
    "to interpret <p,σ> under f"
    "to interpret p where (x ↦ σ x) is interpreted according to f"
-/
theorem denote_unique (f : Stmt N -n> D)
    (hf : ∀ p, f p = interp (fun x => f (σ x)) p) : f = denote σ := by
  have hEnv : (fun x => f (σ x)) = interp_env σ :=
    fixpoint_unique (f := (interp_env.pre σ).toContractiveHom) (funext fun x => hf (σ x))
  ext p
  rw [hf p, hEnv]
  rfl

omit hGD in
/-- The final morphism maps each syntactic step to a semantic step with a delayed continuation. -/
private theorem final_sem_head (p : Stmt N) :
    unfold (final_sem σ p) =
      WithEmpty.fromList ((syn_steps σ p).map fun (a, q) => (a, .next (final_sem σ q))) := by
  have h := congrArg (· p) (final_homo_square (step_coalg σ))
  change unfold (final_sem σ p) =
    optionMap (Hyperspace.map (Prod.mapO Hom.id (laterMap (final_sem σ))))
      (optionMap (Hyperspace.map (Prod.mapO Hom.id ⟨.next, inferInstance⟩))
        (WithEmpty.fromList (syn_steps σ p))) at h
  rw [h, WithEmpty.map_fromList, WithEmpty.map_fromList, List.map_map]
  rfl

omit hGD in
private theorem final_sem_finite (p : Stmt N) : Finite (unfold (final_sem σ p)) := by
  rw [final_sem_head]
  exact WithEmpty.finite_fromList _

private theorem final_sem_mem_iff_step (p : Stmt N) (e : SemStep) :
    mem e (unfold (final_sem σ p)) ↔
      ∃ a q, Step σ p a q ∧ (a, .next (final_sem σ q)) = e := by
  rw [final_sem_head, WithEmpty.mem_fromList, List.mem_map]
  constructor
  · rintro ⟨⟨a, q⟩, h, rfl⟩
    exact ⟨a, q, syn_steps_iff_step.mp h, rfl⟩
  · rintro ⟨a, q, h, rfl⟩
    exact ⟨(a, q), syn_steps_iff_step.mpr h, rfl⟩

private theorem emit_finite (keep : Bool) (e : SemStep) : Finite (emit keep e) := by
  cases keep
  · exact .empty
  · exact .singleton e

private theorem mem_emit (keep : Bool) (a e : SemStep) :
    mem e (emit keep a) ↔ keep = true ∧ e = a := by
  cases keep <;> simp [emit]

private theorem final_sem_var (x : Var N) :
    final_sem σ (.var x) = final_sem σ (σ x) := by
  rw [← fold_unfold (final_sem σ (.var x)), ← fold_unfold (final_sem σ (σ x)),
    final_sem_head, final_sem_head]
  change fold (WithEmpty.fromList ((syn_steps.pre (fun _ => []) (σ x)).map _)) =
    fold (WithEmpty.fromList ((syn_steps.pre (fun y => syn_steps.pre (fun _ => []) (σ y)) (σ x)).map _))
  rw [syn_steps.pre_guarded (hGD.guardedDecl x) (fun _ => [])]

private theorem final_sem_sum (p q : Stmt N) :
    final_sem σ (.sum p q) = sumD (final_sem σ p, final_sem σ q) := by
  rw [← fold_unfold (final_sem σ (.sum p q))]
  apply congrArg fold
  change unfold (final_sem σ (.sum p q)) =
    union (unfold (final_sem σ p)) (unfold (final_sem σ q))
  apply WithEmpty.eq_of_mem_iff (final_sem_finite _) (.union (final_sem_finite _) (final_sem_finite _))
  intro e
  simp only [WithEmpty.mem_union, final_sem_mem_iff_step, ← syn_steps_iff_step, syn_steps, syn_steps.pre,
    List.mem_append, _root_.or_and_right, exists_or]

private theorem mem_restrictD_pre_final (c : Chan) (p : Stmt N)
    (self : D -n> D) (e : SemStep) :
    mem e (unfold (restrictD.pre c self (final_sem σ p))) ↔
      ∃ a q, Step σ p a q ∧ a.useCh c = false ∧ e = (a, .next (self (final_sem σ q))) := by
  simp only [restrictD.pre, unfold_fold]
  rw [(final_sem_finite p (σ := σ)).mem_bind]
  simp only [final_sem_mem_iff_step, mem_emit]
  constructor
  · rintro ⟨_, ⟨a, q, hs, rfl⟩, hc, rfl⟩
    exact ⟨a, q, hs, by simpa using hc, rfl⟩
  · rintro ⟨a, q, hs, hc, rfl⟩
    exact ⟨(a, .next (final_sem σ q)), ⟨a, q, hs, rfl⟩, by simpa using hc, rfl⟩

private theorem mem_mapStep_final (p : Stmt N) (f : SemStep -n> SemStep) (e : SemStep) :
    mem e (bind (unfold (final_sem σ p)) (singleHom.comp f)) ↔
      ∃ a q, Step σ p a q ∧ e = f (a, .next (final_sem σ q)) := by
  rw [(final_sem_finite p (σ := σ)).mem_bind]
  simp only [final_sem_mem_iff_step, Hom.comp_apply, singleHom, WithEmpty.mem_single]
  constructor
  · rintro ⟨_, ⟨a, q, hs, rfl⟩, rfl⟩
    exact ⟨a, q, hs, rfl⟩
  · rintro ⟨a, q, hs, rfl⟩
    exact ⟨(a, .next (final_sem σ q)), ⟨a, q, hs, rfl⟩, rfl⟩

private theorem mem_relabelD_pre_final (r : Relabel) (p : Stmt N)
    (self : D -n> D) (e : SemStep) :
    mem e (unfold (relabelD.pre r self (final_sem σ p))) ↔
      ∃ a q, Step σ p a q ∧ e = (a.relabel r, .next (self (final_sem σ q))) := by
  simp only [relabelD.pre, unfold_fold]
  exact mem_mapStep_final p _ e

private theorem syncs_finite (f : delayPar) {s t : D1} (hs : Finite s) (ht : Finite t) :
    Finite (syncs f s t) :=
  hs.bind _ fun a _ => ht.bind (syncOne f a) fun _ _ => emit_finite _ _

private theorem mem_syncs_final (p q : Stmt N) (f : delayPar) (e : SemStep) :
    mem e (syncs f (unfold (final_sem σ p)) (unfold (final_sem σ q))) ↔
      ∃ a p' q', Step σ p a p' ∧ Step σ q a.op q' ∧
        e = (.tau, f (.next (final_sem σ p'), .next (final_sem σ q'))) := by
  simp only [syncs, (final_sem_finite (σ := σ) _).mem_bind, final_sem_mem_iff_step, syncOne, mem_emit]
  constructor
  · rintro ⟨_, ⟨a, p', hp, rfl⟩, _, ⟨b, q', hq, rfl⟩, heq, rfl⟩
    have hab : b = a.op := of_decide_eq_true heq
    subst b
    exact ⟨a, p', q', hp, hq, rfl⟩
  · rintro ⟨a, p', q', hp, hq, rfl⟩
    exact ⟨_, ⟨a, p', hp, rfl⟩, _, ⟨a.op, q', hq, rfl⟩, by simp [Act.pair], rfl⟩

private theorem parD_pre_finite (f : D × D -n> D) (pq : D × D)
    (hs : Finite (unfold pq.1)) (ht : Finite (unfold pq.2)) :
    Finite (unfold (parD.pre f pq)) := by
  simp only [parD.pre, unfold_fold]
  exact .union (hs.bind _ fun _ _ => .singleton _)
    (.union (ht.bind _ fun _ _ => .singleton _) (syncs_finite _ hs ht))

private theorem mem_parD_pre_final (p q : Stmt N) (f : D × D -n> D) (e : SemStep) :
    mem e (unfold (parD.pre f (final_sem σ p, final_sem σ q))) ↔
      (∃ a p', Step σ p a p' ∧ e = (a, .next (f (final_sem σ p', final_sem σ q)))) ∨
      (∃ a q', Step σ q a q' ∧ e = (a, .next (f (final_sem σ p, final_sem σ q')))) ∨
      (∃ a p' q', Step σ p a p' ∧ Step σ q a.op q' ∧
        e = (.tau, .next (f (final_sem σ p', final_sem σ q')))) := by
  simp only [parD.pre, unfold_fold, WithEmpty.mem_union, mapSucc, mem_mapStep_final, mem_syncs_final]
  rfl

private theorem final_sem_restrict (c : Chan) (p : Stmt N) :
    final_sem σ (.restrict c p) = restrictD c (final_sem σ p) := by
  apply eq_dist_2
  intro n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have h : restrictD c (final_sem σ p) = restrictD.pre c (restrictD c) (final_sem σ p) :=
      congrArg (· (final_sem σ p)) (fixpoint_unfold (restrictD.pre c).toContractiveHom)
    rw [h, ← fold_unfold (final_sem σ (.restrict c p)),
      ← fold_unfold (restrictD.pre c (restrictD c) (final_sem σ p))]
    apply fold.ne.ne
    have hFinite : Finite (unfold (restrictD.pre c (restrictD c) (final_sem σ p))) := by
      simp only [restrictD.pre, unfold_fold]
      exact (final_sem_finite p (σ := σ)).bind _ fun _ _ => emit_finite _ _
    apply WithEmpty.dist_of_mem_match (final_sem_finite _) hFinite
    · intro e he
      obtain ⟨a, q, hs, rfl⟩ := (final_sem_mem_iff_step _ _).mp he
      cases hs with
      | restrict hs hc =>
        refine ⟨_, (mem_restrictD_pre_final c p _ _).mpr ⟨_, _, hs, hc, rfl⟩, ?_⟩
        exact dist_prod_ext .rfl (fun m hm => ih m hm _)
    · intro e he
      obtain ⟨a, q, hs, hc, rfl⟩ := (mem_restrictD_pre_final c p _ _).mp he
      refine ⟨_, (final_sem_mem_iff_step _ _).mpr ⟨a, .restrict c q, .restrict hs hc, rfl⟩, ?_⟩
      exact dist_prod_ext .rfl (fun m hm => ih m hm q)

private theorem final_sem_relabel (r : Relabel) (p : Stmt N) :
    final_sem σ (.relabel r p) = relabelD r (final_sem σ p) := by
  apply eq_dist_2
  intro n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have h : relabelD r (final_sem σ p) = relabelD.pre r (relabelD r) (final_sem σ p) :=
      congrArg (· (final_sem σ p)) (fixpoint_unfold (relabelD.pre r).toContractiveHom)
    rw [h, ← fold_unfold (final_sem σ (.relabel r p)),
      ← fold_unfold (relabelD.pre r (relabelD r) (final_sem σ p))]
    apply fold.ne.ne
    have hFinite : Finite (unfold (relabelD.pre r (relabelD r) (final_sem σ p))) := by
      simp only [relabelD.pre, unfold_fold]
      exact (final_sem_finite p (σ := σ)).bind _ fun _ _ => .singleton _
    apply WithEmpty.dist_of_mem_match (final_sem_finite _) hFinite
    · intro e he
      obtain ⟨a, q, hs, rfl⟩ := (final_sem_mem_iff_step _ _).mp he
      cases hs with
      | relabel hs =>
        refine ⟨_, (mem_relabelD_pre_final r p _ _).mpr ⟨_, _, hs, rfl⟩, ?_⟩
        exact dist_prod_ext .rfl (fun m hm => ih m hm _)
    · intro e he
      obtain ⟨a, q, hs, rfl⟩ := (mem_relabelD_pre_final r p _ _).mp he
      refine ⟨_, (final_sem_mem_iff_step _ _).mpr ⟨a.relabel r, .relabel r q, .relabel hs, rfl⟩, ?_⟩
      exact dist_prod_ext .rfl (fun m hm => ih m hm q)

private theorem final_sem_par (p q : Stmt N) :
    final_sem σ (.par p q) = parD (final_sem σ p, final_sem σ q) := by
  apply eq_dist_2
  intro n
  induction n using Nat.strongRecOn generalizing p q with
  | ind n ih =>
    rw [parD_unfold, ← fold_unfold (final_sem σ (.par p q)),
      ← fold_unfold (parD.pre parD (final_sem σ p, final_sem σ q))]
    apply fold.ne.ne
    apply WithEmpty.dist_of_mem_match (final_sem_finite _)
      (parD_pre_finite _ _ (final_sem_finite _) (final_sem_finite _))
    · intro e he
      obtain ⟨a, t, hs, rfl⟩ := (final_sem_mem_iff_step _ _).mp he
      cases hs with
      | parL hp =>
        refine ⟨_, (mem_parD_pre_final p q parD _).mpr (.inl ⟨_, _, hp, rfl⟩), ?_⟩
        exact dist_prod_ext .rfl (fun m hm => ih m hm _ _)
      | parR hq =>
        refine ⟨_, (mem_parD_pre_final p q parD _).mpr (.inr (.inl ⟨_, _, hq, rfl⟩)), ?_⟩
        exact dist_prod_ext .rfl (fun m hm => ih m hm _ _)
      | parLR hp hq =>
        refine ⟨_, (mem_parD_pre_final p q parD _).mpr (.inr (.inr ⟨_, _, _, hp, hq, rfl⟩)), ?_⟩
        exact dist_prod_ext .rfl (fun m hm => ih m hm _ _)
    · intro e he
      rcases (mem_parD_pre_final p q parD _).mp he with
        ⟨a, p', hp, rfl⟩ | ⟨a, q', hq, rfl⟩ | ⟨a, p', q', hp, hq, rfl⟩
      · refine ⟨_, (final_sem_mem_iff_step _ _).mpr ⟨a, .par p' q, .parL hp, rfl⟩, ?_⟩
        exact dist_prod_ext .rfl (fun m hm => ih m hm p' q)
      · refine ⟨_, (final_sem_mem_iff_step _ _).mpr ⟨a, .par p q', .parR hq, rfl⟩, ?_⟩
        exact dist_prod_ext .rfl (fun m hm => ih m hm p q')
      · refine ⟨_, (final_sem_mem_iff_step _ _).mpr ⟨.tau, .par p' q', .parLR hp hq, rfl⟩, ?_⟩
        exact dist_prod_ext .rfl (fun m hm => ih m hm p' q')

/-- the denotational semantics is the final semantics (at least for guarded declarations) -/
theorem denote_is_final (σ : Decl N) [hGD : GuardedDecl σ] :
    final_sem σ = denote σ := by
  apply denote_unique
  intro p
  induction p with
  | «nil» => rw' [interp, ← fold_unfold (final_sem σ .nil), final_sem_head]
  | var x => exact final_sem_var x
  | act a p ih => rw' [interp, ← ih, ← fold_unfold (final_sem σ (a ·· p)), final_sem_head]
  | sum p q ihp ihq => simp only [interp, ← ihp, ← ihq, final_sem_sum]
  | par p q ihp ihq => simp only [interp, ← ihp, ← ihq, final_sem_par]
  | restrict c p ih => simp only [interp, ← ih, final_sem_restrict]
  | relabel r p ih => simp only [interp, ← ih, final_sem_relabel]

/-! ## guarded CCS algebraic laws up to bisimilarity -/

theorem denote_eq_iff (p q : Stmt N) :
    p ~<σ>~ q ↔ denote σ p = denote σ q := by
  simp only [denote_is_final σ, final_sem_eq_iff]

theorem sum_comm (p q : Stmt N) :
    (p ⊕ q) ~<σ>~ (q ⊕ p) :=
  (denote_eq_iff _ _).mpr (sumD_comm (denote σ p) (denote σ q))

theorem sum_assoc (p q r : Stmt N) :
    ((p ⊕ q) ⊕ r) ~<σ>~ (p ⊕ (q ⊕ r)) :=
  (denote_eq_iff _ _).mpr (sumD_assoc (denote σ p) (denote σ q) (denote σ r))

theorem sum_idem (p : Stmt N) :
    (p ⊕ p) ~<σ>~ p :=
  (denote_eq_iff _ _).mpr (sumD_idem (denote σ p))

theorem sum_nil (p : Stmt N) :
    (p ⊕ nil) ~<σ>~ p :=
  (denote_eq_iff _ _).mpr (sumD_nil (denote σ p))

theorem par_comm (p q : Stmt N) :
    p ∥ q ~<σ>~ q ∥ p :=
  (denote_eq_iff _ _).mpr (parD_comm (denote σ p) (denote σ q))

theorem par_nil (p : Stmt N) :
    p ∥ nil ~<σ>~ p :=
  (denote_eq_iff _ _).mpr (parD_nil (denote σ p))

/-! ## Congruence of guarded CCS operators -/

theorem sum_congr {p p' q q' : Stmt N}
    (hp : p ~<σ>~ p') (hq : q ~<σ>~ q') : (p ⊕ q) ~<σ>~ (p' ⊕ q') :=
  (denote_eq_iff _ _).mpr <|
    congrArg sumD (Prod.ext ((denote_eq_iff _ _).mp hp) ((denote_eq_iff _ _).mp hq))

theorem par_congr {p p' q q' : Stmt N}
    (hp : p ~<σ>~ p') (hq : q ~<σ>~ q') : p ∥ q ~<σ>~ p' ∥ q' :=
  (denote_eq_iff _ _).mpr <|
    congrArg parD (Prod.ext ((denote_eq_iff _ _).mp hp) ((denote_eq_iff _ _).mp hq))

theorem act_congr (a : Act) {p q : Stmt N}
    (h : p ~<σ>~ q) : a ·· p ~<σ>~ a ·· q :=
  (denote_eq_iff _ _).mpr (congrArg (actD a) ((denote_eq_iff _ _).mp h))

theorem restrict_congr (c : Chan) {p q : Stmt N}
    (h : p ~<σ>~ q) : p \ c ~<σ>~ q \ c :=
  (denote_eq_iff _ _).mpr (congrArg (restrictD c) ((denote_eq_iff _ _).mp h))

theorem relabel_congr (r : Relabel) {p q : Stmt N}
    (h : p ~<σ>~ q) : p [r] ~<σ>~ q [r] :=
  (denote_eq_iff _ _).mpr (congrArg (relabelD r) ((denote_eq_iff _ _).mp h))

end Iris.Examples.GCSS
