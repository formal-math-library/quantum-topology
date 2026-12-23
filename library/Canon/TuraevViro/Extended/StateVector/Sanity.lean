import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.StringNet.SphericalFusion
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.TuraevViro.Extended.StateVector

/-!
# Tests for the vectors of the states of a triangle

* The dual family of a basis of a state space of the model pairs with it to the identity matrix.
* On a triangle of either orientation the vectors of the states form a basis of the space of the
  triangle: every vector is determined by its coordinates and every state has the coordinate
  vector of one entry.
-/

namespace TuraevViro.StateVectorSanity

universe w v u

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum PreAbstractSimplicialComplex
open StringNet (boundaryWord pivotalCoevaluation)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [hC : IsFusion k C]

/-- Combinations commute with linear maps. -/
theorem linearCombination_comp (K : Type*) [Semiring K] {ι V W : Type*} [Fintype ι]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] (F : V →ₗ[K] W) (v : ι → V) :
    Fintype.linearCombination K (F ∘ v) = F ∘ₗ Fintype.linearCombination K v :=
  LinearMap.ext fun x => by simp [Fintype.linearCombination_apply]

section Model

variable (a b c : {X : C // IsSimpleObject k X})

/-- The basis of the state space of the model, as a basis of a space of morphisms. -/
noncomputable abbrev homBasis :
    Module.Basis (Fin (Module.finrank k ((categoryModel k C).H a b c))) k (b.1 ⟶ a.1 ⊗ c.1) :=
  modelBasis k a b c

/-- The trace pairing from `a ⊗ c ⟶ b` to the linear forms on `b ⟶ a ⊗ c` is bijective, and
the dual family has the coordinates as values. -/
theorem modelDualBasis_spec :
    Function.Bijective (tracePairing (sphericalTrace k) (a.1 ⊗ c.1) b.1) ∧
      ∀ i, tracePairing (sphericalTrace k) (a.1 ⊗ c.1) b.1 (modelDualBasis k a b c i) =
        (homBasis k a b c).coord i := by
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  obtain ⟨B, B', hB⟩ := TensorCat.exists_isDualPair_scalarTraceForm k hC b.1 (a.1 ⊗ c.1)
  obtain ⟨d, hd, hd'⟩ := hB.exists_dual_of_basis (homBasis k a b c)
  have hcomm : ∀ (g : a.1 ⊗ c.1 ⟶ b.1) (f : b.1 ⟶ a.1 ⊗ c.1),
      tracePairing (sphericalTrace k) (a.1 ⊗ c.1) b.1 g f =
        tracePairing (scalarTraceForm k) b.1 (a.1 ⊗ c.1) f g := fun g f => by
    rw [sphericalTrace_eq_scalarTraceForm]
    exact scalarTraceForm_comp_comm k g f
  have hbij : Function.Bijective (tracePairing (sphericalTrace k) (a.1 ⊗ c.1) b.1) := by
    constructor
    · intro g g' h
      refine (hd.2 g).symm.trans (Eq.trans ?_ (hd.2 g'))
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hcomm g, ← hcomm g', h]
    · intro φ
      refine ⟨∑ i, φ (homBasis k a b c i) • d i, (homBasis k a b c).ext fun j => ?_⟩
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hcomm,
        hd', Module.Basis.repr_self]
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [Finsupp.single_eq_of_ne hi]; simp)
        (by simp)]
      simp
  refine ⟨hbij, fun i => ?_⟩
  unfold modelDualBasis inverseOrZero
  rw [dif_pos hbij]
  exact (LinearEquiv.ofBijective _ hbij).apply_symm_apply _

/-- A basis vector and a member of the dual family have trace one when they have the same index
and zero otherwise. -/
theorem sphericalTrace_modelDualBasis_comp (i j) :
    sphericalTrace k (a.1 ⊗ c.1) (modelDualBasis k a b c i ≫ homBasis k a b c j) =
      if i = j then 1 else 0 := by
  have h := LinearMap.congr_fun ((modelDualBasis_spec k a b c).2 i) (homBasis k a b c j)
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at h
  rw [if_congr (eq_comm (a := i) (b := j)) rfl rfl]
  exact h

/-- The dual family is a basis of `a ⊗ c ⟶ b`: it spans, and is linearly independent. -/
theorem modelDualBasis_bijective :
    Function.Bijective (Fintype.linearCombination k (modelDualBasis k a b c)) := by
  obtain ⟨hbij, hval⟩ := modelDualBasis_spec k a b c
  have hcomp : ⇑(tracePairing (sphericalTrace k) (a.1 ⊗ c.1) b.1) ∘
      ⇑(Fintype.linearCombination k (modelDualBasis k a b c)) =
        ⇑((homBasis k a b c).constr k : (_ → k) ≃ₗ[k] _) := by
    funext x
    refine (homBasis k a b c).ext fun j => ?_
    rw [Module.Basis.constr_basis]
    simp only [Function.comp_apply, Fintype.linearCombination_apply, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, hval, Module.Basis.coord_apply,
      Module.Basis.repr_self, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Finsupp.single_eq_of_ne hi]; simp) (by simp)]
    simp
  exact (Function.Bijective.of_comp_iff' hbij _).1 (hcomp ▸ LinearEquiv.bijective _)

end Model

section Triangle

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) (l : K.OrdEdge → SimpleClass C) (t : K.OrdTriangle)

open Classical in
/-- The vectors of the states form a basis of the space of the triangle. -/
theorem triangleVector_bijective :
    Function.Bijective (Fintype.linearCombination k (S.triangleStateVector k l t)) := by
  let A := (l t.edge0).out
  let B := (l t.edge1).out
  let Cc := (l t.edge2).out
  by_cases h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P
  · let _ := PivotalCategoryB.leftDualPairing A
    let _ := PivotalCategoryB.leftDualPairing Cc
    have he := (S.boundaryWord_of_mem (fun e => (l e).out) t h).symm
    let F : (A ⊗ Cc ⟶ B) →ₗ[k]
        (𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inl t)) :=
      { toFun := fun g => (pivotalCoevaluation Cc ≫ (Ccᘁ : C) ◁ ((λ_ Cc).inv ≫
          pivotalCoevaluation A ▷ Cc ≫ (α_ (Aᘁ : C) A Cc).hom ≫ (Aᘁ : C) ◁ g ≫
          (Aᘁ : C) ◁ (ρ_ B).inv)) ≫ eqToHom he
        map_add' := fun g g' => by
          simp [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
        map_smul' := fun a g => by
          simp [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul] }
    have hF : Function.Bijective F := by
      let e1 : (A ⊗ Cc ⟶ B) ≃ (Cc ⟶ (Aᘁ : C) ⊗ B) := tensorLeftHomEquiv Cc (Aᘁ : C) A B
      let e2 : (Cc ⊗ 𝟙_ C ⟶ (Aᘁ : C) ⊗ B) ≃ (𝟙_ C ⟶ (Ccᘁ : C) ⊗ (Aᘁ : C) ⊗ B) :=
        tensorLeftHomEquiv (𝟙_ C) (Ccᘁ : C) Cc ((Aᘁ : C) ⊗ B)
      have hrw : ⇑F = fun g => e2 ((ρ_ Cc).hom ≫ e1 g) ≫
          (Ccᘁ : C) ◁ (Aᘁ : C) ◁ (ρ_ B).inv ≫ eqToHom he := by
        funext g
        simp only [F, e1, e2, tensorLeftHomEquiv, Equiv.coe_fn_mk, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [PivotalCategoryB.leftDualPairing_coevaluation,
          PivotalCategoryB.leftDualPairing_coevaluation]
        simp [pivotalCoevaluation, ← unitors_equal]
      rw [hrw]
      exact (congrArg Function.Bijective (funext fun g => by simp [Iso.homCongr])).mp
        ((((e1.trans ((ρ_ Cc).symm.homCongr (Iso.refl _))).trans e2).trans
          ((Iso.refl _).homCongr
            (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ B).symm) ≪≫ eqToIso he))).bijective)
    have hv : S.triangleStateVector k l t = F ∘ modelDualBasis k _ _ _ := by
      funext i
      exact dif_pos h
    have hc : Fintype.linearCombination k (S.triangleStateVector k l t) =
        F ∘ₗ Fintype.linearCombination k (modelDualBasis k (label k (l t.edge0))
          (label k (l t.edge1)) (label k (l t.edge2))) := by
      rw [hv]
      exact linearCombination_comp k F _
    rw [hc]
    exact hF.comp (modelDualBasis_bijective k _ _ _)
  · have he := (S.boundaryWord_of_notMem (fun e => (l e).out) t h).symm
    let F : (B ⟶ A ⊗ Cc) →ₗ[k]
        (𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inl t)) :=
      { toFun := fun f => (η_ B (Bᘁ : C) ≫ f ▷ (Bᘁ : C) ≫ (α_ A Cc (Bᘁ : C)).hom ≫
          A ◁ Cc ◁ (ρ_ (Bᘁ : C)).inv) ≫ eqToHom he
        map_add' := fun g g' => by
          simp [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
        map_smul' := fun a g => by
          simp [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul] }
    have hF : Function.Bijective F :=
      (congrArg Function.Bijective (funext fun f => by
          simp [F, Iso.homCongr, tensorRightHomEquiv, MonoidalCategory.id_whiskerLeft]
          rw [unitors_equal, Iso.inv_hom_id_assoc])).mp
        ((((λ_ B).symm.homCongr (Iso.refl _)).trans
          (tensorRightHomEquiv (𝟙_ C) B (Bᘁ : C) (A ⊗ Cc))).trans
          ((Iso.refl _).homCongr
            (α_ A Cc (Bᘁ : C) ≪≫ whiskerLeftIso A (whiskerLeftIso Cc (ρ_ (Bᘁ : C)).symm) ≪≫
              eqToIso he))).bijective
    have hv : S.triangleStateVector k l t = F ∘ modelBasis k _ _ _ := by
      funext i
      exact dif_neg h
    have hc : Fintype.linearCombination k (S.triangleStateVector k l t) =
        F ∘ₗ ((homBasis k (label k (l t.edge0)) (label k (l t.edge1))
          (label k (l t.edge2))).equivFun.symm).toLinearMap := by
      rw [hv]
      refine (linearCombination_comp k F (homBasis k (label k (l t.edge0)) (label k (l t.edge1))
        (label k (l t.edge2)))).trans (congrArg (F ∘ₗ ·) (LinearMap.ext fun x => ?_))
      exact (Fintype.linearCombination_apply k _ x).trans (Module.Basis.equivFun_symm_apply _ x).symm
    rw [hc]
    exact hF.comp (LinearEquiv.bijective _)

/-- The coordinates of the vector of a state are one at that state and zero elsewhere. -/
theorem triangleCoordinates_triangleVector (i : DiscClosure.State k l t) :
    S.triangleCoordinates k l t (S.triangleStateVector k l t i) = Pi.single i 1 := by
  classical
  have hbij := triangleVector_bijective k S l t
  unfold DiscClosure.triangleCoordinates inverseOrZero
  rw [dif_pos hbij]
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  exact ((Fintype.linearCombination_apply_single k _ i 1).trans (one_smul k _)).symm

end Triangle

end TuraevViro.StateVectorSanity
