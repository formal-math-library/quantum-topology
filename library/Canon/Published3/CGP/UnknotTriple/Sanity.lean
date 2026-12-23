/-
Tests for the triple of the coloured unknot and for surgery diagrams without surgery components.
-/
import Canon.Lemmas.CGP.RoundAnnulusValue
import Canon.Lemmas.CGP.SphereCompatible
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Published3.CGP.UnknotTriple

/-!
# Tests for the coloured unknot of the 3-sphere

* For every `g` there is a class with the value `g` on all meridians of the unknot, and the triple
  with this class is compatible exactly when the colour is homogeneous of degree `g`.
* A class is determined by its value on one meridian, so that exactly one class makes the triple of
  the unknot with the colour `V_α` compatible.
* The invariant of Costantino, Geer and Patureau-Mirand takes the value `d(α)` on the unknot
  coloured by `V_α`, with the class that makes the triple compatible.
* A ribbon graph of space, as a surgery diagram without surgery components, presents itself in the
  3-sphere.
-/

namespace Published3.UnknotTripleSanity

open CategoryTheory AlgebraicTopology RibbonGraphB Set
open QuantumGroup.UnrolledSl2 (WeightModuleB typicalModule hasDegree_typicalModule_iff)
open scoped Manifold

variable {r : ℕ} [NeZero r]

/-- Every `g` is the value of a class on the meridians of the unknot. -/
theorem exists_class (X : WeightModuleB r) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ w : singularCohomologyB ℤ ↥((RibbonGraph.toSphere (RibbonGraph.unknot X)).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      ∀ (e : Set _) μ, (RibbonGraph.toSphere (RibbonGraph.unknot X)).IsMeridian e μ →
        singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w = g := by
  refine ⟨sphereRoundClass X true _ g, fun e μ hμ => ?_⟩
  have h := evalLoop_sphereRoundClass_of_isMeridian X true g e μ hμ
  simp only [roundSign, if_true, one_smul] at h
  exact h

/-- The triple of the unknot is compatible exactly when its colour is homogeneous of the degree
given by the value of the class on the meridians. -/
theorem isCompatible_unknot_iff (X : WeightModuleB r) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (w : singularCohomologyB ℤ ↥((RibbonGraph.toSphere (RibbonGraph.unknot X)).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hw : ∀ (e : Set _) μ, (RibbonGraph.toSphere (RibbonGraph.unknot X)).IsMeridian e μ →
      singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w = g) :
    CGP.IsCompatible r (ColouredTriple.unknot r X w).graph
      (ColouredTriple.unknot r X w).cohomologyClass ↔ WeightModuleB.hasDegree r g X := by
  constructor
  · intro hc
    obtain ⟨μ, hμ, -⟩ := (sphereDrawing (Diagram.roundAnnulus X true)
      ).exists_isMeridian_of_isMeridianDisc (Diagram.isMeridianDisc_roundAnnulus X true (0 : Fin 1))
      (fun _ _ _ => mem_univ _)
    have h1 := hc _ _ ((sphereDrawing (Diagram.roundAnnulus X true)).isEdge (0 : Fin 1)) μ hμ
    have h2 := hw _ μ hμ
    exact h2 ▸ h1
  · intro h e Y he μ hμ
    obtain ⟨ρ, rfl⟩ := he.exists_ribbon (P := sphereDrawing (Diagram.roundAnnulus X true))
    have h2 := hw _ μ hμ
    exact h2.symm ▸ h

/-- A class on the complement of the unknot is determined by its value on one meridian. -/
theorem eq_of_evalLoop_eq {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    (X : C) {A : Type*} [AddCommGroup A] {e : Set _}
    {μ : C(Circle, ↥((sphereGraph (Diagram.roundAnnulus X true)).support)ᶜ)}
    (hμ : (sphereGraph (Diagram.roundAnnulus X true)).IsMeridian e μ)
    {c c' : singularCohomologyB ℤ ↥((sphereGraph (Diagram.roundAnnulus X true)).support)ᶜ A 1}
    (h : singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) c =
      singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) c') : c = c' := by
  let F : ↥((sphereGraph (Diagram.roundAnnulus X true)).support)ᶜ ≃ₜ
      ↥((roundGraph X true).support)ᶜ :=
    roundHomeomorph.subtype fun y => ⟨roundHomeomorph_mem_compl X true, fun hy hy' => by
      rw [sphereGraph_support] at hy'
      obtain ⟨q, hq, rfl⟩ := hy'
      rw [roundGraph_support_eq_image] at hy
      exact hy ⟨q, hq, (roundHomeomorph_stereoInv q).symm⟩⟩
  have : PathConnectedSpace ↥((sphereGraph (Diagram.roundAnnulus X true)).support)ᶜ :=
    F.symm.surjective.pathConnectedSpace F.symm.continuous
  let W := (Sphere3.groupEquivOfEq (roundGraph_support X true)
    (roundComplMap X true (μ 1))).toMonoidHom.comp (FundamentalGroup.map (roundComplMap X true) _)
  have hW : Function.Injective W := (Sphere3.groupEquivOfEq _ _).injective.comp
    (FundamentalGroup.map_homeomorph_bijective F (μ 1)).1
  have hγ : W (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl (μ 1))
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop μ)))) =
      Multiplicative.ofAdd 1 := by
    have h1 := evalLoop_sphereRoundClass_of_isMeridian X true (1 : ℤ) e μ hμ
    rw [sphereRoundClass, singularCohomologyB.evalLoop_map, evalLoop_roundClass, smul_eq_mul,
      mul_one] at h1
    refine Eq.trans ?_ (Multiplicative.toAdd.injective h1)
    show Sphere3.groupEquivOfEq (roundGraph_support X true) _ (FundamentalGroup.map _ _ _) = _
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, Sphere3.groupEquivOfEq_transport]
    rfl
  rw [singularCohomologyB.evalLoop_eq_equivHom (μ 1) c _ (Path.refl (μ 1)),
    singularCohomologyB.evalLoop_eq_equivHom (μ 1) c' _ (Path.refl (μ 1))] at h
  refine (singularCohomologyOneEquivHom ℤ _ A (μ 1)).injective (AddMonoidHom.ext fun g => ?_)
  generalize FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl (μ 1)) _ = g₀ at h hγ
  have hg : g = Multiplicative.toAdd (W (Additive.toMul g)) • Additive.ofMul g₀ := by
    apply Additive.toMul.injective
    apply hW
    rw [toMul_zsmul, map_zpow, toMul_ofMul, hγ, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]
  rw [hg, map_zsmul, map_zsmul, h]

/-- Exactly one class makes the triple of the unknot with the colour `V_α` compatible. -/
theorem existsUnique_isCompatible_unknot (α : ℂ) :
    ∃! w, CGP.IsCompatible r (ColouredTriple.unknot r (typicalModule r α) w).graph
      (ColouredTriple.unknot r (typicalModule r α) w).cohomologyClass := by
  obtain ⟨w, hw⟩ := exists_class (typicalModule r α)
    ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  have hc := (isCompatible_unknot_iff _ _ w hw).2 ((hasDegree_typicalModule_iff r α _).2 rfl)
  refine ⟨w, hc, fun w' hc' => ?_⟩
  obtain ⟨μ, hμ, -⟩ := (sphereDrawing (Diagram.roundAnnulus (typicalModule r α) true)
    ).exists_isMeridian_of_isMeridianDisc (Diagram.isMeridianDisc_roundAnnulus _ true (0 : Fin 1))
    (fun _ _ _ => mem_univ _)
  have he := (sphereDrawing (Diagram.roundAnnulus (typicalModule r α) true)).isEdge (0 : Fin 1)
  exact eq_of_evalLoop_eq _ hμ (((hasDegree_typicalModule_iff r α _).1 (hc' _ _ he μ hμ)).trans
    ((hasDegree_typicalModule_iff r α _).1 (hc _ _ he μ hμ)).symm)

/-- The invariant of the unknot coloured by the simple projective module `V_α` is `d(α)`. -/
theorem isSurgeryValue_unknot (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    (w : singularCohomologyB ℤ
      ↥((RibbonGraph.toSphere (RibbonGraph.unknot (typicalModule r α))).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hw : CGP.IsCompatible r (ColouredTriple.unknot r (typicalModule r α) w).graph
      (ColouredTriple.unknot r (typicalModule r α) w).cohomologyClass) :
    CGP.IsSurgeryValue r (ColouredTriple.unknot r (typicalModule r α) w).graph
      (ColouredTriple.unknot r (typicalModule r α) w).cohomologyClass (CGP.modifiedDim r α) :=
  CGP.isSurgeryValue_sphereGraph_of_isCompatible h4 (Diagram.roundAnnulus (typicalModule r α) true)
    hw (fun _ => ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (fun _ b hb => (hasDegree_typicalModule_iff r α b).1 hb)
    ⟨(0 : Fin 1), WeightModuleB.projective_typicalModule hα⟩ (fun i : Fin 0 => i.elim0)
    (CGP.isRenormalizedValue_roundAnnulus_typical hr hα)

/-- A ribbon graph of space, as a surgery diagram without surgery components, presents itself as a
ribbon graph of the 3-sphere. -/
theorem isSurgeryPresentation_ofGraph {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    ∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (SurgeryDiagram.ofGraph D).numComponents) (Tb : Knot.Tube L)
      (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      CGP.IsSurgeryPresentation Tb φ (SurgeryDiagram.ofGraph D).diagram
        (SurgeryDiagram.ofGraph D).component (RibbonGraph.toSphere D) :=
  ⟨_, CGP.emptyTube, id, CGP.isSurgeryPresentation_sphereGraph D _⟩

end Published3.UnknotTripleSanity
