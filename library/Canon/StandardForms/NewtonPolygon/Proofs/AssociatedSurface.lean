/-
A component of a surface associated to an ideal point detects a boundary slope.
-/
import Canon.APolynomial.BoundarySlopes.Proofs
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.TorusClassBasis
import Canon.StandardForms.NewtonPolygon.Proofs.SlopeIsotopy
import Canon.StandardForms.NewtonPolygon.Proofs.Surface
import Canon.Surface.Multicurve

/-!
# The slope of a surface associated to an ideal point of a curve of representations

At an ideal point of a curve of representations of the group of the exterior of a knot where the
peripheral classes of regular trace are those of slope `p / q`, a surface associated to the action
on the tree has a component that meets the boundary torus, in curves isotopic to the straight one
of that slope.

## Main result

* `StandardForms.NewtonPolygon.exists_associatedComponent`.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff MatrixGroups
open Canon (Torus torusBaseClass)
open CharacterVariety (curveTautologicalRep liftIdeal liftPlace toFunctionField)

namespace StandardForms.NewtonPolygon

/-- If the peripheral classes of regular trace at an ideal point of a curve of representations
are exactly those of slope `p / q`, a surface associated to that point has a connected, orientable,
incompressible, π₁-injective component, not parallel into the boundary, whose boundary is not
empty and consists of curves isotopic to the straight one of slope `p / q`. -/
theorem exists_associatedComponent
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube K) (hT : T.IsZeroFramed)
    (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) (b : ↥T.exterior)
    (μ ℓ : FundamentalGroup ↥T.exterior b)
    (hμℓ : ∃ ι : C(↥T.exterior, ↥K.complement),
      (∀ z : ↥T.exterior, ((ι z : ↥K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = z) ∧
      Knot.IsPeripheralPair K (FundamentalGroup.map ι b μ) (FundamentalGroup.map ι b ℓ))
    (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing (FundamentalGroup ↥T.exterior b)))
    (y : AlgebraicSet.Place ℂ D.functionField) (hy : D.IsIdealPoint y) {p q : ℤ}
    (hpq : IsCoprime p q)
    (hreg : ∀ i j : ℤ,
      (curveTautologicalRep D (ℓ ^ i * μ ^ j)).1.trace ∈ y.ring ↔ i * p = j * q) :
    ∃ S F : Set ↥T.exterior,
      (Manifold3.IsEssentialSystem S ∧
        Manifold3.HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField) b
          (curveTautologicalRep D) S) ∧
      ((∃ x ∈ S, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus 0 ∧
          F = connectedComponentIn S x) ∧
        IsConnected F ∧ TopManifold.IsProperSubmanifold 3 2 F ∧
        (∃ (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) 1 F),
          Manifold.IsOrientableB (𝓡∂ 2) F) ∧
        Manifold3.IsIncompressible F ∧ Manifold3.IsPi1Injective F ∧
        ¬ Manifold3.IsBoundaryParallel F) ∧
      T.HasBoundarySlope (Manifold.sphereOrientation 3) F p q ∧
      ∀ x ∈ Subtype.val '' F ∩ T.boundaryTorus 0,
        Surface.IsotopicB (X := ↥(T.boundaryTorus 0))
          (Subtype.val ⁻¹' connectedComponentIn (Subtype.val '' F ∩ T.boundaryTorus 0) x)
          (Subtype.val ⁻¹'
            Set.range fun t : ℝ => T 0 (q * t, Complex.exp (p * t * Complex.I))) := by
  obtain ⟨f, hf, hp⟩ := hμℓ
  refine (exists_orientedExteriorAtlas T).elim fun cs h => h.elim fun hM h => h.elim fun o => ?_
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have : Group.FG (FundamentalGroup ↥T.exterior b) :=
    Canon.fundamentalGroup_fg_of_isCompact (𝓡∂ 3) b
  let φ : Torus ≃ₜ Canon.manifoldBoundary 3 ↥T.exterior :=
    T.boundaryTorusHomeomorph.trans
      (Homeomorph.setCongr TopManifold.boundary_eq_other_of_chartedSpace)
  let G : C(Torus, ↥T.exterior) :=
    ⟨fun x => (φ x : ↥T.exterior), continuous_subtype_val.comp φ.continuous⟩
  refine (T.exists_path_marking hT hT' f hf hp G fun x => rfl).elim fun η hη => ?_
  have hμ := hη.1
  have hℓ := hη.2
  have htrace : ∀ γ, (curveTautologicalRep D γ).1.trace = toFunctionField D
      (Canon.CharacterVariety.tautologicalRepresentation (liftIdeal D) γ).1.trace := fun γ =>
    (congrArg (fun M : SL(2, D.functionField) => M.1.trace)
        (CharacterVariety.map_tautologicalRepresentation D γ)).symm.trans
      (AddMonoidHom.map_trace (toFunctionField D).toAddMonoidHom
        (Canon.CharacterVariety.tautologicalRepresentation (liftIdeal D) γ).1).symm
  have hmem : ∀ γ, (Canon.CharacterVariety.tautologicalRepresentation
      (liftIdeal D) γ).1.trace ∈ liftPlace D y ↔ (curveTautologicalRep D γ).1.trace ∈ y.ring :=
    fun γ =>
      CharacterVariety.mem_liftPlace.trans (iff_of_eq (congrArg (· ∈ y.ring) (htrace γ).symm))
  have hreg' : ∀ i j : ℤ, (Canon.CharacterVariety.tautologicalRepresentation
      (liftIdeal D) (ℓ ^ i * μ ^ j)).1.trace ∈ liftPlace D y ↔ i * p = j * q :=
    fun i j => (hmem _).trans (hreg i j)
  have hpole : ∃ g, (Canon.CharacterVariety.tautologicalRepresentation
      (liftIdeal D) g).1.trace ∉ liftPlace D y := by
    by_contra! hall
    have hq0 := (hreg' 0 1).1 (hall _)
    have hp0 := (hreg' 1 0).1 (hall _)
    rw [zero_mul, one_mul] at hq0 hp0
    refine hpq.elim fun u h => h.elim fun v huv => ?_
    rw [← hq0, hp0] at huv
    simp at huv
  refine hpole.elim fun g₀ hg₀ => ?_
  refine (Canon.CharacterVariety.exists_isLift_of_trace_notMem
    (CharacterVariety.isIdealPoint_liftPlace hy) hg₀).elim fun P h => h.elim fun hP h => h.elim
      fun x' hlift => ?_
  have := hlift.isIdealPoint_lift.toIsSmoothModelPoint.isDiscreteValuationRing
  refine (Canon.BassSerreTree.exists_reduced_surface
    (Canon.CharacterVariety.tautologicalRepresentation (liftIdeal D)) hlift.isNontrivialAction
    (W₀ := ∅) { toFun := fun z hz => hz.elim, map_loop := fun z hz => hz.elim,
                map_path := fun z _ hz => hz.elim }
    (Or.inl rfl)).elim fun S hSS => ?_
  have hfix := hSS.1
  have hS := hSS.2.1
  have hne := hSS.2.2.1
  have hcomp := hSS.2.2.2.2.1
  have hinj := hSS.2.2.2.2.2.1
  have hred := hSS.2.2.2.2.2.2
  have hirr := T.isIrreducible_exterior_other
  have hpar := fun z hz => (hred z hz).2
  have hsph : ∀ z ∈ S,
      IsEmpty (connectedComponentIn S z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    fun z hz => ⟨fun e => (hred z hz).1 ⟨e⟩ (hirr.2 _ ⟨e⟩ (hS.component z).isTwoSided)⟩
  have hess := hS.isEssentialSystem hne hcomp hinj hsph hpar hirr T.isOrientableManifold_exterior
  have hfixed := (Manifold3.hasFixedVerticesAndEdges_iff_piecesFixVerticesAndEdges
    (e := RingEquiv.ofBijective (toFunctionField D)
      ⟨(toFunctionField D).injective, CharacterVariety.toFunctionField_surjective D⟩)
    (fun _ => CharacterVariety.mem_liftPlace)
    (fun γ => CharacterVariety.map_tautologicalRepresentation D γ)
    T.isTopologicalManifold_exterior hS.isProperlyEmbeddedSurface.isProperSubmanifold).2 hfix
  have hslope : T.HasSlopeCurves (Subtype.val '' S) p q :=
    APolynomial.hasSlopeCurves_of_piecesFixVerticesAndEdges T φ (fun _ => rfl) G (fun _ => rfl) η
      hlift hfix hS hcomp hpar hpq fun g hg => by
        obtain ⟨a, c, rfl⟩ := Canon.exists_eq_torusBaseClass g
        have hac : torusBaseClass a c = torusBaseClass 0 1 ^ c * torusBaseClass 1 0 ^ a := by
          rw [Canon.torusBaseClass_zpow, Canon.torusBaseClass_zpow, Canon.torusBaseClass_mul]
          simp
        have hι : FundamentalGroup.fundamentalGroupMulEquivOfPath η
            (FundamentalGroup.map G 1 (torusBaseClass a c)) = ℓ ^ c * μ ^ a := by
          rw [hac, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, hμ, hℓ]
        replace hg := (hreg' c a).1 (hι ▸ (hlift.isRegularAt_iff_trace_mem _).1 hg)
        obtain ⟨u, v, huv⟩ := hpq
        refine ⟨u * a + v * c, ?_⟩
        rw [Canon.torusBaseClass_zpow]
        congr 1
        · linear_combination a * huv + v * hg
        · linear_combination c * huv - u * hg
  refine (exists_component_hasSlopeCurves T hslope).elim fun x hx => ?_
  have hxS := hx.1
  have hxT := hx.2.1
  have hxslope := hx.2.2
  have hcomponent := hess.2.2.2 x hxS
  have hincomp := hcomponent.1
  have hnpar := hcomponent.2.2
  have hprop : TopManifold.IsProperSubmanifold 3 2 (connectedComponentIn S x) :=
    (hS.component x).isProperlyEmbeddedSurface.isProperSubmanifold
  refine ⟨S, connectedComponentIn S x, ⟨hess, hfixed⟩,
    ⟨⟨x, hxS, hxT, rfl⟩, isConnected_connectedComponentIn_iff.2 hxS, hprop,
      isOrientableB_of_isSmoothTwoSidedSurface (hS.component x)
        (hS.component x).1.isCompact o,
      hincomp, hinj.connectedComponentIn x, hnpar⟩,
    ⟨hT, hT', hprop, hxslope⟩, fun z hz => isotopicB_of_isSlopeCurve T (hxslope.2 z hz)⟩

end StandardForms.NewtonPolygon
