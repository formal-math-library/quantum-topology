import Canon.RepresentationTheory.Categorification.KLR.NilHecke
import Canon.CategoryTheory.Abelian.LocallyFinite.ProjectiveCover
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.HahnSeries.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits QuiverHecke

namespace CategoryTheory.ObjectProperty

universe w

def piFiniteSupport {ι : Type*} (C : ι → Type*) [∀ i, Category.{w} (C i)] :
    ObjectProperty (∀ i, C i) := fun X => {i | ¬IsZero (X i)}.Finite

end CategoryTheory.ObjectProperty

namespace KLR

variable {I : Type*}

def seqd (ν : I →₀ ℕ) : Set (List (I × ℕ)) :=
  {i | (∀ p ∈ i, 0 < p.2) ∧ (i.map fun p => Finsupp.single p.1 p.2).sum = ν}

def expand (i : List (I × ℕ)) : Fin (i.map Prod.snd).sum → I := fun a =>
  (i.flatMap fun p => List.replicate p.2 p.1).get
    (Fin.cast (by simp only [List.length_flatMap, List.length_replicate]) a)

def youngLongestWord : List ℕ → List ℕ
  | [] => []
  | n :: ns => ((List.range n).flatMap fun j => (List.range j).reverse) ++
      (youngLongestWord ns).map (n + ·)

end KLR

namespace SimpleGraph

universe v

variable {I : Type*} (G : SimpleGraph I) (k : Type*) [CommRing k]

abbrev KlrHull (m : ℕ) : Type _ := Hull (G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) m ∅

open scoped Classical in
def klrDegree {m : ℕ} : Gen I m → ℤ
  | .idem _ => 0
  | .dot _ _ => 2
  | .cross i ν =>
    -if ν (lft i) = ν (rgt i) then 2 else if G.Adj (ν (lft i)) (ν (rgt i)) then -1 else 0

def klrGradedPart (m : ℕ) (d : ℤ) : Submodule k (G.KlrHull k m) :=
  Submodule.span k {x | ∃ l : List (Gen I m), (l.map G.klrDegree).sum = d ∧
    x = (l.map (Hull.gen _ m ∅)).prod}

def klrUnit (ν : I →₀ ℕ) : G.KlrHull k ν.degree :=
  ∑ᶠ i ∈ KLR.seq ν.degree ν, Hull.gen _ _ ∅ (.idem i)

structure GradedKlrModule (ν : I →₀ ℕ) where
  carrier : Type v
  [instAddCommGroup : AddCommGroup carrier]
  [instModule : Module (G.KlrHull k ν.degree) carrier]
  [instModuleK : Module k carrier]
  [instTower : IsScalarTower k (G.KlrHull k ν.degree) carrier]
  grading : ℤ → Submodule k carrier
  isInternal : DirectSum.IsInternal grading
  gen_smul_mem (g : Gen I ν.degree) (d : ℤ) (x : carrier) :
    x ∈ grading d →
      (Hull.gen _ _ ∅ g : G.KlrHull k ν.degree) • x ∈ grading (d + G.klrDegree g)
  klrUnit_smul (x : carrier) : G.klrUnit k ν • x = x

attribute [instance] GradedKlrModule.instAddCommGroup GradedKlrModule.instModule
  GradedKlrModule.instModuleK GradedKlrModule.instTower

variable {G k} {ν : I →₀ ℕ}

@[ext] structure GradedKlrModule.Hom (M N : G.GradedKlrModule.{v} k ν) where
  hom : M.carrier →ₗ[G.KlrHull k ν.degree] N.carrier
  map_mem (d : ℤ) (x : M.carrier) : x ∈ M.grading d → hom x ∈ N.grading d

instance : Category.{v} (G.GradedKlrModule.{v} k ν) where
  Hom := GradedKlrModule.Hom
  id _ := ⟨LinearMap.id, fun _ _ h => h⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun d x h => g.map_mem d _ (f.map_mem d x h)⟩

instance : HasZeroMorphisms (G.GradedKlrModule.{v} k ν) where
  zero _ N := ⟨⟨0, fun d _ _ => (N.grading d).zero_mem⟩⟩
  comp_zero f _ := GradedKlrModule.Hom.ext (LinearMap.zero_comp f.hom)
  zero_comp _ _ _ f := GradedKlrModule.Hom.ext (LinearMap.comp_zero f.hom)

variable (G k ν) in
abbrev KlrMod : Type _ := ObjectProperty.FullSubcategory
  fun M : G.GradedKlrModule.{v} k ν => Module.Finite (G.KlrHull k ν.degree) M.carrier

variable (G k ν) in
@[inherit_doc KlrMod] abbrev KlrFMod : Type _ := ObjectProperty.FullSubcategory
  fun M : G.GradedKlrModule.{v} k ν => Module.Finite k M.carrier

variable (G k ν) in
@[inherit_doc KlrMod] abbrev KlrPMod : Type _ :=
  ObjectProperty.FullSubcategory fun P : G.KlrMod.{v} k ν => Projective P

variable (G k) in
abbrev KlrModSum : Type _ :=
  (ObjectProperty.piFiniteSupport fun ν => G.KlrMod.{v} k ν).FullSubcategory

variable (G k) in
@[inherit_doc KlrModSum] abbrev KlrFModSum : Type _ :=
  (ObjectProperty.piFiniteSupport fun ν => G.KlrFMod.{v} k ν).FullSubcategory

variable (G k) in
@[inherit_doc KlrModSum] abbrev KlrPModSum : Type _ :=
  (ObjectProperty.piFiniteSupport fun ν => G.KlrPMod.{v} k ν).FullSubcategory

def GradedKlrModule.shift (a : ℤ) (M : G.GradedKlrModule.{v} k ν) : G.GradedKlrModule.{v} k ν where
  carrier := M.carrier
  grading d := M.grading (d - a)
  isInternal := by
    obtain ⟨h₁, h₂⟩ :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
    exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨h₁.comp (Equiv.subRight a).injective,
        ((Equiv.subRight a).surjective.iSup_comp M.grading).trans h₂⟩
  gen_smul_mem g d x hx := by rw [add_sub_right_comm]; exact M.gen_smul_mem g _ x hx
  klrUnit_smul := M.klrUnit_smul

def GradedKlrModule.shiftFunctor (a : ℤ) :
    G.GradedKlrModule.{v} k ν ⥤ G.GradedKlrModule.{v} k ν where
  obj := shift a
  map f := ⟨f.hom, fun d => f.map_mem (d - a)⟩

def GradedKlrModule.gradedHom (M N : G.GradedKlrModule.{v} k ν) (a : ℤ) :
    Submodule k (M.carrier →ₗ[G.KlrHull k ν.degree] N.carrier) where
  carrier := {f | ∀ d x, x ∈ M.grading d → f x ∈ N.grading (d - a)}
  add_mem' hf hg d x hx := add_mem (hf d x hx) (hg d x hx)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' c _ hf d x hx := Submodule.smul_mem _ c (hf d x hx)

abbrev GradedKlrModule.GradedHomSpace (M N : G.GradedKlrModule.{v} k ν) : Type _ :=
  DirectSum ℤ fun a => M.gradedHom N (-a)

def GradedKlrModule.projDual (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ)
    (P : G.GradedKlrModule.{v} k ν) : ModuleCat (G.KlrHull k ν.degree) :=
  (ModuleCat.restrictScalars ψ).obj (ModuleCat.of _
    (P.carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree))

def GradedKlrModule.projDualGradedPart (P : G.GradedKlrModule.{v} k ν) (a : ℤ) :
    Submodule k (P.carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree) where
  carrier := {f | ∀ d x, x ∈ P.grading d → f x ∈ G.klrGradedPart k ν.degree (d + a)}
  add_mem' hf hg d x hx := add_mem (hf d x hx) (hg d x hx)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' c _ hf d x hx := Submodule.smul_mem _ c (hf d x hx)

def GradedKlrModule.projDualFunctor (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) :
    (G.GradedKlrModule.{v} k ν)ᵒᵖ ⥤ ModuleCat (G.KlrHull k ν.degree) where
  obj P := (ModuleCat.restrictScalars ψ).obj (ModuleCat.of _
    (P.unop.carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree))
  map f := (ModuleCat.restrictScalars ψ).map (ModuleCat.ofHom
    { toFun := fun g => g ∘ₗ f.unop.hom
      map_add' := fun _ _ => LinearMap.add_comp _ _ _
      map_smul' := fun _ _ => rfl })

def GradedKlrModule.finDual (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ)
    (M : G.GradedKlrModule.{v} k ν) : ModuleCat (G.KlrHull k ν.degree) :=
  (ModuleCat.restrictScalars (show G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵈᵐᵃ from ψ)).obj
    (ModuleCat.of _ (Module.Dual k M.carrier))

def GradedKlrModule.finDualFunctor (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) :
    (G.GradedKlrModule.{v} k ν)ᵒᵖ ⥤ ModuleCat (G.KlrHull k ν.degree) where
  obj M := (ModuleCat.restrictScalars
    (show G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵈᵐᵃ from ψ)).obj
      (ModuleCat.of _ (Module.Dual k M.unop.carrier))
  map f := (ModuleCat.restrictScalars
      (show G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵈᵐᵃ from ψ)).map (ModuleCat.ofHom
    { toFun := fun φ => (f.unop.hom.restrictScalars k).dualMap φ
      map_add' := fun _ _ => rfl
      map_smul' := fun b φ => LinearMap.ext fun x => show φ _ = φ _ from
        (congrArg φ (f.unop.hom.map_smul (DomMulAct.mk.symm b) x)).symm })

def GradedKlrModule.finDualGradedPart (M : G.GradedKlrModule.{v} k ν) (d : ℤ) :
    Submodule k (Module.Dual k M.carrier) :=
  (⨆ (e : ℤ) (_ : e ≠ -d), M.grading e).dualAnnihilator

variable (G k) in
def IsKlrPsi {m : ℕ} (ψ : G.KlrHull k m →+* (G.KlrHull k m)ᵐᵒᵖ) : Prop :=
  (∀ (c : k) (a : G.KlrHull k m), ψ (c • a) = c • ψ a) ∧
    (∀ i : Fin m → I,
      ψ (Hull.gen _ _ ∅ (.idem i)) = MulOpposite.op (Hull.gen _ _ ∅ (.idem i))) ∧
    (∀ (c : Fin (m - 1)) (i : Fin m → I),
      ψ (Hull.gen _ _ ∅ (.cross c i)) = MulOpposite.op (Hull.gen _ _ ∅ (.cross c (i ∘ sw c)))) ∧
    ∀ (a : Fin m) (i : Fin m → I),
      ψ (Hull.gen _ _ ∅ (.dot a i)) = MulOpposite.op (Hull.gen _ _ ∅ (.dot a i))

section FinDualGraded

variable {K : Type v} [Field K]

def GradedKlrModule.finDualGraded (ψ : G.KlrHull K ν.degree →+* (G.KlrHull K ν.degree)ᵐᵒᵖ)
    (hψ : G.IsKlrPsi K ψ) (M : G.GradedKlrModule.{v} K ν) (hM : Module.Finite K M.carrier) :
    G.GradedKlrModule.{v} K ν :=
  letI : Module (G.KlrHull K ν.degree) (Module.Dual K M.carrier) :=
    Module.compHom _ (show G.KlrHull K ν.degree →+* (G.KlrHull K ν.degree)ᵈᵐᵃ from ψ)
  have hact (b : G.KlrHull K ν.degree) (φ : Module.Dual K M.carrier) (x : M.carrier) :
      (b • φ) x = φ ((ψ b).unop • x) := rfl
  have hmem (d : ℤ) (φ : Module.Dual K M.carrier) :
      φ ∈ M.finDualGradedPart d ↔ ∀ e, e ≠ -d → ∀ x ∈ M.grading e, φ x = 0 := by
    simp only [GradedKlrModule.finDualGradedPart, Submodule.dualAnnihilator_iSup_eq,
      Submodule.mem_iInf, Submodule.mem_dualAnnihilator]
  have htop : (⨆ e, M.grading e) = ⊤ :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal).2
  { carrier := Module.Dual K M.carrier
    instTower := ⟨fun c a φ => LinearMap.ext fun x => by
      change φ ((ψ (c • a)).unop • x) = c • φ ((ψ a).unop • x)
      rw [hψ.1, MulOpposite.unop_smul, smul_assoc, map_smul]⟩
    grading := M.finDualGradedPart
    isInternal := by
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      refine ⟨fun d => Submodule.disjoint_def.2 fun φ h₁ h₂ => ?_, ?_⟩
      · have h₃ : φ ∈ (M.grading (-d)).dualAnnihilator := by
          refine (iSup₂_le fun j (hj : j ≠ d) => ?_ : _ ≤ (M.grading (-d)).dualAnnihilator) h₂
          refine Submodule.dualAnnihilator_anti (le_iSup₂_of_le (f := fun (e : ℤ)
            (_ : e ≠ -j) => M.grading e) (-d) (fun h => hj (neg_inj.1 h).symm) le_rfl)
        have h₄ : φ ∈ (⨆ e, M.grading e).dualAnnihilator := by
          rw [Submodule.dualAnnihilator_iSup_eq, Submodule.mem_iInf]
          intro e
          rw [Submodule.mem_dualAnnihilator]
          by_cases he : e = -d
          · subst he
            exact (Submodule.mem_dualAnnihilator _).1 h₃
          · exact (hmem d φ).1 h₁ e he
        rwa [htop, Submodule.dualAnnihilator_top, Submodule.mem_bot] at h₄
      · classical
        let _ : DirectSum.Decomposition M.grading :=
          DirectSum.IsInternal.chooseDecomposition M.grading M.isInternal
        suffices hbot : (⨅ d, (M.finDualGradedPart d).dualCoannihilator) = ⊥ by
          rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
            (W := (⨆ d, M.finDualGradedPart d : Submodule K (Module.Dual K M.carrier))),
            Submodule.dualCoannihilator_iSup_eq, hbot, Submodule.dualAnnihilator_bot]
        refine eq_bot_iff.2 fun x hx => ?_
        have hcomp (e : ℤ) : DirectSum.decompose M.grading x e = 0 := by
          have hx' : x ∈ ⨆ (e' : ℤ) (_ : e' ≠ e), M.grading e' := by
            have := (Submodule.mem_iInf _).1 hx (-e)
            rwa [GradedKlrModule.finDualGradedPart,
              Subspace.dualAnnihilator_dualCoannihilator_eq, neg_neg] at this
          refine Submodule.iSup_induction _ (motive := fun y => DirectSum.decompose M.grading y e
            = 0) hx' (fun e' y hy => ?_) (by rw [DirectSum.decompose_zero]; rfl)
            (fun y z hy hz => by rw [DirectSum.decompose_add, DirectSum.add_apply, hy, hz,
              add_zero])
          refine Submodule.iSup_induction _ (motive := fun y => DirectSum.decompose M.grading y e
            = 0) hy (fun he y hy => ?_) (by rw [DirectSum.decompose_zero]; rfl)
            (fun y z hy hz => by rw [DirectSum.decompose_add, DirectSum.add_apply, hy, hz,
              add_zero])
          exact Subtype.ext (DirectSum.decompose_of_mem_ne M.grading hy he)
        rw [Submodule.mem_bot]
        refine (DirectSum.decompose M.grading).injective ?_
        rw [DirectSum.decompose_zero]
        exact DFinsupp.ext fun e => by rw [hcomp e]; rfl
    gen_smul_mem := fun g d φ hφ => by
      obtain ⟨g', hg', hdeg⟩ : ∃ g' : QuiverHecke.Gen I ν.degree,
          (ψ (Hull.gen _ _ ∅ g)).unop = Hull.gen _ _ ∅ g' ∧ G.klrDegree g' = G.klrDegree g := by
        cases g with
        | idem i => exact ⟨.idem i, by rw [hψ.2.1, MulOpposite.unop_op], rfl⟩
        | dot a i => exact ⟨.dot a i, by rw [hψ.2.2.2, MulOpposite.unop_op], rfl⟩
        | cross c i =>
          refine ⟨.cross c (i ∘ sw c), by rw [hψ.2.2.1, MulOpposite.unop_op], ?_⟩
          have e₁ : (i ∘ sw c) (lft c) = i (rgt c) := congrArg i (Equiv.swap_apply_left _ _)
          have e₂ : (i ∘ sw c) (rgt c) = i (lft c) := congrArg i (Equiv.swap_apply_right _ _)
          simp only [klrDegree]
          rw [e₁, e₂]
          by_cases h : i (lft c) = i (rgt c)
          · rw [if_pos h, if_pos h.symm]
          · rw [if_neg h, if_neg (Ne.symm h), G.adj_comm]
      rw [hmem] at hφ ⊢
      intro e he x hx
      change φ ((ψ (Hull.gen _ _ ∅ g)).unop • x) = 0
      rw [hg']
      refine hφ _ (fun h => he ?_) _ (M.gen_smul_mem g' e x hx)
      rw [hdeg] at h
      linarith
    klrUnit_smul := fun φ => LinearMap.ext fun x => by
      classical
      have hfin : (KLR.seq ν.degree ν).Finite :=
        (Set.Finite.pi (t := fun _ : Fin ν.degree => (ν.support : Set I))
          fun _ => ν.support.finite_toSet).subset fun i (hi : Finset.univ.val.map i = _) b _ => by
            have : i b ∈ Finset.univ.val.map i := Multiset.mem_map_of_mem _ (Finset.mem_univ_val b)
            rw [hi, Finsupp.mem_toMultiset] at this
            exact this
      have hψ₁ : (ψ (G.klrUnit K ν)).unop = G.klrUnit K ν := by
        rw [klrUnit, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum,
          ← MulOpposite.opAddEquiv_symm_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [hψ.2.1, MulOpposite.opAddEquiv_symm_apply, MulOpposite.unop_op]
      change φ ((ψ (G.klrUnit K ν)).unop • x) = φ x
      rw [hψ₁, M.klrUnit_smul] }

def GradedKlrModule.finDualFunctorPinned
    (ψ : G.KlrHull K ν.degree →+* (G.KlrHull K ν.degree)ᵐᵒᵖ) (hψ : G.IsKlrPsi K ψ) :
    (G.KlrFMod.{v} K ν)ᵒᵖ ⥤ G.KlrFMod.{v} K ν where
  obj M := ⟨M.unop.obj.finDualGraded ψ hψ M.unop.property,
    show Module.Finite K (Module.Dual K M.unop.obj.carrier) from
      haveI := M.unop.property; inferInstance⟩
  map f := ObjectProperty.homMk
    { hom :=
        { toFun := fun φ => (show Module.Dual K _ from φ) ∘ₗ f.unop.hom.hom.restrictScalars K
          map_add' := fun _ _ => rfl
          map_smul' := fun b φ => LinearMap.ext fun x =>
            (congrArg (show Module.Dual K _ from φ) (f.unop.hom.hom.map_smul (ψ b).unop x)).symm }
      map_mem := fun d (φ : Module.Dual K _) (hφ : φ ∈ GradedKlrModule.finDualGradedPart _ d) =>
        show φ ∘ₗ _ ∈ GradedKlrModule.finDualGradedPart _ d by
          simp only [GradedKlrModule.finDualGradedPart, Submodule.dualAnnihilator_iSup_eq,
            Submodule.mem_iInf, Submodule.mem_dualAnnihilator] at hφ ⊢
          exact fun e he x hx => hφ e he _ (f.unop.hom.map_mem e x hx) }

end FinDualGraded

def GradedKlrModule.projDualPinned (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ)
    (_hψ : G.IsKlrPsi k ψ) (P : G.GradedKlrModule.{v} k ν) : ModuleCat (G.KlrHull k ν.degree) :=
  P.projDual ψ

def GradedKlrModule.finDualPinned (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ)
    (_hψ : G.IsKlrPsi k ψ) (M : G.GradedKlrModule.{v} k ν) : ModuleCat (G.KlrHull k ν.degree) :=
  M.finDual ψ

variable (G k)

def klrDividedDots (i : List (I × ℕ)) : G.KlrHull k (i.map Prod.snd).sum :=
  (List.ofFn fun a => (Hull.gen _ _ ∅ (.dot a (KLR.expand i)) : G.KlrHull k _) ^
    ((i.flatMap fun p => (List.range p.2).reverse).getD a 0)).prod

def klrDividedCrossings (i : List (I × ℕ)) (w : List ℕ) : G.KlrHull k (i.map Prod.snd).sum :=
  (w.map fun c => if h : c < (i.map Prod.snd).sum - 1 then
    -(Hull.gen _ _ ∅ (.cross ⟨c, h⟩ (KLR.expand i)) : G.KlrHull k _) else 1).prod

def klrDividedIdempotentFlip (i : List (I × ℕ)) : G.KlrHull k (i.map Prod.snd).sum :=
  G.klrDividedCrossings k i (KLR.youngLongestWord (i.map Prod.snd)).reverse *
    G.klrDividedDots k i * Hull.gen _ _ ∅ (.idem (KLR.expand i))

theorem klrMap_evalMul {A B : Type*} [Ring A] [Algebra ℤ A] [Ring B] [Algebra k B] (φ : A →+* B)
    {n : ℕ} (f : MvPolynomial (Fin n) ℤ) (y : Fin n → A) (e : A) :
    φ (evalMul (k := ℤ) f y e) =
      evalMul (k := k) (MvPolynomial.map (Int.castRingHom k) f) (fun a => φ (y a)) (φ e) := by
  simp only [evalMul, map_sum]
  rw [Finset.sum_subset (MvPolynomial.support_map_subset (Int.castRingHom k) f)]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Algebra.smul_def, map_mul, map_list_prod, List.map_ofFn, MvPolynomial.coeff_map,
      eq_intCast, map_intCast, Function.comp_def, map_pow]
  · intro s _ hs
    rw [MvPolynomial.notMem_support_iff.1 hs, zero_smul]

theorem klrMap_braidRHS {A B : Type*} [Ring A] [Algebra ℤ A] [Ring B] [Algebra k B] (φ : A →+* B)
    (f : MvPolynomial (Fin 2) ℤ) (x₀ x₁ x₂ e : A) :
    φ (braidRHS (k := ℤ) f x₀ x₁ x₂ e) =
      braidRHS (k := k) (MvPolynomial.map (Int.castRingHom k) f) (φ x₀) (φ x₁) (φ x₂) (φ e) := by
  simp only [braidRHS, map_sum]
  rw [Finset.sum_subset (MvPolynomial.support_map_subset (Int.castRingHom k) f)]
  · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_
    simp only [Algebra.smul_def, map_mul, MvPolynomial.coeff_map, eq_intCast, map_intCast,
      map_pow]
  · intro s _ hs
    rw [MvPolynomial.notMem_support_iff.1 hs]
    exact Finset.sum_eq_zero fun _ _ => zero_smul _ _

abbrev klrWordCast (m : ℕ) : FreeAlgebra ℤ (Gen I m) →ₐ[ℤ] FreeAlgebra k (Gen I m) :=
  FreeAlgebra.lift ℤ (FreeAlgebra.ι k)

open scoped Classical in
theorem klrRel_wordCast {m : ℕ} {x y : FreeAlgebra ℤ (Gen I m)} (h : Rel G.klrQ x y) :
    Rel (G.klrQ.map (MvPolynomial.map (Int.castRingHom k)))
      (klrWordCast k m x) (klrWordCast k m y) := by
  have hv (x y : FreeAlgebra ℤ (Gen I m)) :
      (fun a => (klrWordCast (I := I) k m).toRingHom (![x, y] a)) =
        ![klrWordCast k m x, klrWordCast k m y] := by
    funext a; fin_cases a <;> rfl
  cases h with
  | idem ν ν' =>
    simp only [map_mul, apply_ite (klrWordCast k m), map_zero, FreeAlgebra.lift_ι_apply]
    exact Rel.idem ν ν'
  | dot a ν =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    exact Rel.dot a ν
  | cross c ν =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    exact Rel.cross c ν
  | dot_comm a b ν =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    exact Rel.dot_comm a b ν
  | quad c ν =>
    have := klrMap_evalMul k (klrWordCast k m).toRingHom (G.klrQ (ν (lft c)) (ν (rgt c)))
      ![FreeAlgebra.ι ℤ (Gen.dot (lft c) ν), FreeAlgebra.ι ℤ (Gen.dot (rgt c) ν)]
      (FreeAlgebra.ι ℤ (Gen.idem ν))
    rw [hv] at this
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, FreeAlgebra.lift_ι_apply] at this
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [this]
    exact Rel.quad c ν
  | far c d ν h =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    exact Rel.far c d ν h
  | braid c d ν h =>
    have := klrMap_braidRHS k (klrWordCast k m).toRingHom (G.klrQ (ν (lft c)) (ν (rgt c)))
      (FreeAlgebra.ι ℤ (Gen.dot (lft c) ν)) (FreeAlgebra.ι ℤ (Gen.dot (rgt c) ν))
      (FreeAlgebra.ι ℤ (Gen.dot (rgt d) ν)) (FreeAlgebra.ι ℤ (Gen.idem ν))
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, FreeAlgebra.lift_ι_apply] at this
    simp only [map_mul, map_sub, apply_ite (klrWordCast k m), map_zero]
    simp only [FreeAlgebra.lift_ι_apply]
    rw [this]
    exact Rel.braid c d ν h
  | mixed c a ν =>
    simp only [map_mul, map_sub, map_neg, apply_ite (klrWordCast k m), map_zero]
    simp only [FreeAlgebra.lift_ι_apply]
    exact Rel.mixed c a ν

open scoped Classical in
theorem klrRel_wordCast_surj {m : ℕ} {x y : FreeAlgebra k (Gen I m)}
    (h : Rel (G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) x y) :
    ∃ x' y', Rel G.klrQ x' y' ∧ klrWordCast k m x' = x ∧ klrWordCast k m y' = y := by
  have hv (x y : FreeAlgebra ℤ (Gen I m)) :
      (fun a => (klrWordCast (I := I) k m).toRingHom (![x, y] a)) =
        ![klrWordCast k m x, klrWordCast k m y] := by
    funext a; fin_cases a <;> rfl
  cases h with
  | idem ν ν' =>
    refine ⟨_, _, Rel.idem ν ν', ?_, ?_⟩
    · simp only [map_mul, FreeAlgebra.lift_ι_apply]
    · simp only [apply_ite (klrWordCast k m), map_zero, FreeAlgebra.lift_ι_apply]
  | dot a ν =>
    exact ⟨_, _, Rel.dot a ν, by simp only [FreeAlgebra.lift_ι_apply],
      by simp only [map_mul, FreeAlgebra.lift_ι_apply]⟩
  | cross c ν =>
    exact ⟨_, _, Rel.cross c ν, by simp only [FreeAlgebra.lift_ι_apply],
      by simp only [map_mul, FreeAlgebra.lift_ι_apply]⟩
  | dot_comm a b ν =>
    exact ⟨_, _, Rel.dot_comm a b ν, by simp only [map_mul, FreeAlgebra.lift_ι_apply],
      by simp only [map_mul, FreeAlgebra.lift_ι_apply]⟩
  | quad c ν =>
    refine ⟨_, _, Rel.quad c ν, by simp only [map_mul, FreeAlgebra.lift_ι_apply], ?_⟩
    have := klrMap_evalMul k (klrWordCast k m).toRingHom (G.klrQ (ν (lft c)) (ν (rgt c)))
      ![FreeAlgebra.ι ℤ (Gen.dot (lft c) ν), FreeAlgebra.ι ℤ (Gen.dot (rgt c) ν)]
      (FreeAlgebra.ι ℤ (Gen.idem ν))
    rw [hv] at this
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, FreeAlgebra.lift_ι_apply] at this
    exact this
  | far c d ν h =>
    exact ⟨_, _, Rel.far c d ν h, by simp only [map_mul, FreeAlgebra.lift_ι_apply],
      by simp only [map_mul, FreeAlgebra.lift_ι_apply]⟩
  | braid c d ν h =>
    refine ⟨_, _, Rel.braid c d ν h,
      by simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply], ?_⟩
    have := klrMap_braidRHS k (klrWordCast k m).toRingHom (G.klrQ (ν (lft c)) (ν (rgt c)))
      (FreeAlgebra.ι ℤ (Gen.dot (lft c) ν)) (FreeAlgebra.ι ℤ (Gen.dot (rgt c) ν))
      (FreeAlgebra.ι ℤ (Gen.dot (rgt d) ν)) (FreeAlgebra.ι ℤ (Gen.idem ν))
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, FreeAlgebra.lift_ι_apply] at this
    simp only [apply_ite (klrWordCast k m), map_zero]
    rw [this]
    rfl
  | mixed c a ν =>
    refine ⟨_, _, Rel.mixed c a ν,
      by simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply], ?_⟩
    simp only [map_neg, apply_ite (klrWordCast k m), map_zero, FreeAlgebra.lift_ι_apply]

def klrHullCast (m : ℕ) : Hull G.klrQ m ∅ →ₐ[ℤ] G.KlrHull k m :=
  RingQuot.liftAlgHom ℤ ⟨((RingQuot.mkAlgHom k _).restrictScalars ℤ).comp (klrWordCast k m),
    fun _ _ h => by
      rcases h with h | ⟨h, -⟩
      · exact RingQuot.mkAlgHom_rel k (Or.inl (G.klrRel_wordCast k h))
      · exact absurd h (Set.notMem_empty _)⟩

theorem klrHullCast_gen {m : ℕ} (g : Gen I m) :
    G.klrHullCast k m (Hull.gen _ m ∅ g) = Hull.gen _ m ∅ g := by
  rw [Hull.gen, klrHullCast, RingQuot.liftAlgHom_mkAlgHom_apply]
  simp only [AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
  rfl

def klrPsiWord (m : ℕ) : FreeAlgebra k (Gen I m) →ₐ[k] (G.KlrHull k m)ᵐᵒᵖ :=
  FreeAlgebra.lift k fun
    | .idem i => .op (Hull.gen _ m ∅ (.idem i))
    | .dot a i => .op (Hull.gen _ m ∅ (.dot a i))
    | .cross c i => .op (Hull.gen _ m ∅ (.cross c (i ∘ sw c)))

theorem klrPsiWord_wordCast (m : ℕ) :
    ((G.klrPsiWord k m).restrictScalars ℤ).comp (klrWordCast k m) =
      (AlgHom.op (G.klrHullCast k m)).comp ((G.klrHullPsiHom m).comp (RingQuot.mkAlgHom ℤ _)) := by
  refine FreeAlgebra.hom_ext (funext fun g => ?_)
  simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    FreeAlgebra.lift_ι_apply]
  change G.klrPsiWord k m (FreeAlgebra.ι k g) =
    AlgHom.op (G.klrHullCast k m) (G.klrHullPsiHom m (Hull.gen _ m ∅ g))
  cases g with
  | idem i => rw [klrHullPsiHom_idem, AlgHom.op_apply_apply, MulOpposite.unop_op,
      klrHullCast_gen, klrPsiWord, FreeAlgebra.lift_ι_apply]
  | dot a i => rw [klrHullPsiHom_dot, AlgHom.op_apply_apply, MulOpposite.unop_op,
      klrHullCast_gen, klrPsiWord, FreeAlgebra.lift_ι_apply]
  | cross c i => rw [klrHullPsiHom_cross, AlgHom.op_apply_apply, MulOpposite.unop_op,
      klrHullCast_gen, klrPsiWord, FreeAlgebra.lift_ι_apply]

def klrPsi (m : ℕ) : G.KlrHull k m →ₐ[k] (G.KlrHull k m)ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨G.klrPsiWord k m, fun _ _ h => by
    rcases h with h | ⟨h, -⟩
    · obtain ⟨x', y', h', rfl, rfl⟩ := G.klrRel_wordCast_surj k h
      have e := G.klrPsiWord_wordCast k m
      change (((G.klrPsiWord k m).restrictScalars ℤ).comp (klrWordCast k m)) x' =
        (((G.klrPsiWord k m).restrictScalars ℤ).comp (klrWordCast k m)) y'
      rw [e, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply]
      congr 2
      exact RingQuot.mkAlgHom_rel ℤ (Or.inl h')
    · exact absurd h (Set.notMem_empty _)⟩

variable {G k}

def GradedKlrModule.characterCoeff (M : G.GradedKlrModule.{v} k ν) (i : Fin ν.degree → I)
    (d : ℤ) : ℤ :=
  Module.finrank k ((M.grading d).map (DistribSMul.toLinearMap k M.carrier
    (Hull.gen _ _ ∅ (.idem i) : G.KlrHull k ν.degree)))

open scoped Classical in
def GradedKlrModule.characterAt (M : G.GradedKlrModule.{v} k ν) (i : Fin ν.degree → I) :
    HahnSeries ℤ ℤ :=
  if h : BddBelow (Function.support (M.characterCoeff i)) then .ofSuppBddBelow _ h else 0

def GradedKlrModule.character (M : G.GradedKlrModule.{v} k ν) :
    KLR.seq ν.degree ν → HahnSeries ℤ ℤ := fun i => M.characterAt i.1

variable (G k) in
def KlrSimpleLabels : Type _ :=
  Σ ν : I →₀ ℕ, Quot fun M N : {M : G.KlrMod.{v} k ν // Simple M} =>
    ∃ a : ℤ, Nonempty (M.1 ≅ ⟨N.1.obj.shift a, N.1.property⟩)

end SimpleGraph
