import Canon.Bridge.Proofs.CraneYetter.CentralCharge
import Canon.Bridge.Proofs.StateSum.FourManifold.ExistsTriangulation
import Canon.Bridge.Proofs.StateSum.FourManifold.VertexLinks
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Triangulation.FundamentalOrientation
import Canon.Lemmas.Triangulation.TopSimplices
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly
import Canon.QuantumInvariant.Broda.Componentwise.Proofs.Product
import Canon.QuantumInvariant.Broda.Proofs.Value

/-!
# The invariants of a category with trivial centre, from the topology of presentations

Three facts on presentations of closed connected oriented 4-manifolds by links with dots give
Proposition 6.2 of Crane, Kauffman and Yetter: surgery on the whole link is surgery on a
zero-framed unlink, the signature is that of the linking matrix, and a presentation exists.

## Main results

* `Broda.exists_isFramedClosure_isSurgeryPresentation`
* `Broda.isInvariant_iff_of_hasTrivialMugerCenter_of_presentations`.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Limits TensorCat
open scoped Manifold ContDiff

namespace Broda

/-- A braid word of a framed link, surgery on which gives `N`, has a framed closure in space
that presents `N`. -/
theorem exists_isFramedClosure_isSurgeryPresentation {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (he : Braid.IsFramedClosure w L e)
    {N : Canon.ClosedOrientedManifold 3}
    (hLN : Kirby.IsSurgery L N.carrier (Manifold.Orientation.ofOther N.orientation)) :
    ∃ F : Canon.SpatialFramedLink,
      Canon.BraidGroup.IsFramedClosure (Canon.BraidGroup.ofWord w) F ∧
        F.IsSurgeryPresentation N.orientation := by
  obtain ⟨L₀, v', hv, g, hiso, hg, -, hnum⟩ := he.exists_isLabelledClosure
  let F : Canon.SpatialFramedLink := ⟨L₀.toPeriodOne, v', hv⟩
  have hF : Canon.BraidGroup.IsFramedClosure (Canon.BraidGroup.ofWord w) F :=
    Canon.BraidGroup.isFramedClosure_iff_exists_isLabelledClosure.2 ⟨g, hg⟩
  have hL : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere :=
    Knot.IntFramedLink.isotopicB_of_toLink
      (L' := (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl (Fin m))).toSphere)
      (by
        have h := hiso
        rw [← Knot.Link.ofPeriodOne_toPeriodOne L₀] at h
        exact h) hnum
  obtain ⟨N', hFN'⟩ := F.exists_isSurgeryPresentation
  have hh := (hLN.areOrientedHomeomorphic_of_isSurgeryPresentation hFN' hL).symm
  have := hFN'.connectedSpace
  have : ConnectedSpace N.carrier := by
    obtain ⟨f, -⟩ := hh
    exact f.surjective.connectedSpace f.continuous
  obtain ⟨f, hf⟩ := hh.exists_diffeomorph
  exact ⟨F, hF, hFN'.map_diffeomorph f hf⟩

/-- In a category with trivial centre the braid word of a framed link, surgery on which is
surgery on a zero-framed unlink, has the value `y` to the signature of the linking matrix. -/
theorem value_eq_zpow_linkingMatrix {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hZ : HasTrivialMugerCenter C)
    [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out] {x y : k}
    (hx : x ^ 2 = gaussSum k θ 1 * gaussSum k θ (-1)) (hy : x * y = gaussSum k θ 1)
    {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (he : Braid.IsFramedClosure w L e)
    {U : Canon.SpatialFramedLink} {N : Canon.ClosedOrientedManifold 3}
    (hU : U.toLink = Canon.Link.unlink U.numComponents) (hU0 : ∀ i, U.framingNumber i = 0)
    (hUN : U.IsSurgeryPresentation N.orientation)
    (hLN : Kirby.IsSurgery L N.carrier (Manifold.Orientation.ofOther N.orientation)) :
    IsInvariant.value k θ (fun a : SimpleClass C => a.out) x w =
      y ^ (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia -
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia : ℤ) := by
  obtain ⟨F, hF, hFN⟩ := exists_isFramedClosure_isSurgeryPresentation he hLN
  rw [value_eq_zpow_signature θ hC hS hZ hx hy hF hU hU0 hFN hUN,
    ReshetikhinTuraev.braidClosureValue.signature, Matrix.signature,
    he.posInertia_linkingMatrix, he.negInertia_linkingMatrix]

/-- Proposition 6.2 of Crane, Kauffman and Yetter, from the three facts on presentations. -/
theorem isInvariant_iff_of_hasTrivialMugerCenter_of_presentations {k : Type w} [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hZ : HasTrivialMugerCenter C)
    (hsurg : ∀ (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
      [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
      (o : Manifold.Orientation (𝓡 4) W) (m : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (d : Set (Fin m)), Kirby.IsDottedPresentation L d W o →
        ∃ (U : Canon.SpatialFramedLink) (N : Canon.ClosedOrientedManifold 3),
          U.toLink = Canon.Link.unlink U.numComponents ∧ (∀ i, U.framingNumber i = 0) ∧
          U.IsSurgeryPresentation N.orientation ∧
          Kirby.IsSurgery L N.carrier (Manifold.Orientation.ofOther N.orientation))
    (hsig : ∀ (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
      [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
      (o : Manifold.Orientation (𝓡 4) W) (m : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (d : Set (Fin m)), Kirby.IsDottedPresentation L d W o →
        Manifold.IsSignature 1 o
          (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia -
            ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia : ℤ))
    (hex : ∀ (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
      [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
      [ConnectedSpace W] (o : Manifold.Orientation (𝓡 4) W), ∃ (m : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (d : Set (Fin m)), Kirby.IsDottedPresentation L d W o) :
    IsThreeConformed k θ ∧ IsFourConformed k θ ∧
      premodularDim k θ = hopfValue k θ ∧
      hopfValue k θ = gaussSum k θ 1 * gaussSum k θ (-1) ∧
      ∀ x y : k, x ^ 2 = gaussSum k θ 1 * gaussSum k θ (-1) → x * y = gaussSum k θ 1 →
        ∀ (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
          [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
          (o : Manifold.Orientation (𝓡 4) W),
          (∃ s : ℤ, Manifold.IsSignature 1 o s) ∧
            ∀ s : ℤ, Manifold.IsSignature 1 o s →
              (∀ z : k, IsComponentwiseInvariant k θ x W o z ↔ z = y ^ s) ∧
              (∃ T₀ : TriangulationB W, T₀.IsOfClass (𝓡 4) 1) ∧
                ∀ T₀ : TriangulationB W, T₀.IsOfClass (𝓡 4) 1 →
                  ∀ z : k, CraneYetter.IsStateSum k θ W o T₀ z ↔
                    z = x ^ AlgebraicTopology.eulerCharacteristic W * y ^ s := by
  classical
  obtain ⟨hdim, hprod, hne⟩ : premodularDim k θ = hopfValue k θ ∧
      hopfValue k θ = gaussSum k θ 1 * gaussSum k θ (-1) ∧ premodularDim k θ ≠ 0 := by
    have := hC.1
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    obtain ⟨R'⟩ := IsMultitensor.rigid (k := k) (C := C)
    have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
    have : MonoidalLinear k C := IsMultitensor.monoidalLinear
    let _ : RigidCategory C :=
      { toRightRigidCategory := ‹RightRigidCategory C›
        toLeftRigidCategory := R'.toLeftRigidCategory }
    let _ := toOtherRibbonCategory θ hC.2
    have : Canon.IsFusionCategory k C := IsFusion.toOtherFusionCategory k C
    have := Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
    have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
      hasScalarEnd_other k (hS s.rep inferInstance)
    have hZ' : Canon.HasTrivialMuegerCentre C := hZ
    have hdim := otherSphericalDim_eq k hC.2 hC
    have hp := Canon.sphericalDim_eq_gaussSum_mul_gaussSumInv k C hZ'
    rw [hdim, otherGaussSum_eq k hC.2 hC, otherGaussSumInv_eq k hC.2 hC] at hp
    have hb := Canon.kirbyHopfValue_eq_sphericalDim k C hZ'
    rw [hdim, otherKirbyHopfValue_eq k hC.2 hC] at hb
    exact ⟨hb.symm, hb.trans hp, hdim ▸
      Canon.sphericalDim_ne_zero_of_hasTrivialMuegerCentre k C hZ'⟩
  obtain ⟨⟨hfin⟩, hbi⟩ : Nonempty (Fintype (SimpleClass C)) ∧
      HasBiproduct fun a : SimpleClass C => a.out := by
    have := hC.1
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
    exact ⟨⟨Fintype.ofFinite _⟩, inferInstance⟩
  have hb0 : hopfValue k θ ≠ 0 := hdim ▸ hne
  have ha : gaussSum k θ 1 * gaussSum k θ (-1) ≠ 0 := hprod ▸ hb0
  have := Fact.mk hS
  have h4 : IsFourConformed k θ := ⟨hC, hb0, hne⟩
  have h3 : IsThreeConformed k θ := ⟨hC, fun ε => (Int.units_eq_one_or ε).elim
    (fun e => e ▸ left_ne_zero_of_mul ha) fun e => e ▸ right_ne_zero_of_mul ha⟩
  refine ⟨h3,
    h4, hdim, hprod, fun x y hx hy W _ _ _ _ _ _ o => ?_⟩
  have hxb : x ^ 2 = hopfValue k θ := hx.trans hprod.symm
  have hy0 : y ≠ 0 := fun h => left_ne_zero_of_mul ha (by rw [← hy, h, mul_zero])
  have : LocallyConnectedSpace W :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) W
  have hdim4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  refine ⟨(Manifold.existsUnique_isSignature (k := 1) hdim4 o).exists, fun s hs => ⟨fun z => ?_,
    TriangulationB.exists_isOfClass_one, fun T₀ hT₀ z => ?_⟩⟩
  · refine isComponentwiseInvariant_iff_eq_zpow h4 hxb hy0 hdim4
      (fun U hUc hUcl t ht z => ?_) hs z
    have : ConnectedSpace U := isConnected_iff_connectedSpace.1 hUc
    have : CompactSpace U := isCompact_iff_compactSpace.1 hUcl.isCompact
    have hval : ∀ (n m : ℕ) (w : List (Fin (n - 1) × Bool))
        (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (e : Fin m → ReshetikhinTuraev.Component w) (d : Set (Fin m))
        (_ : Fintype (SimpleClass C)) (_ : HasBiproduct fun a : SimpleClass C => a.out),
        Braid.IsFramedClosure w L e → Kirby.IsDottedPresentation L d U (o.restrictOpens U) →
          IsInvariant.value k θ (fun a : SimpleClass C => a.out) x w = y ^ t := by
      intro n m w L e d _ _ he hP
      obtain ⟨V, N, hV, hV0, hVN, hLN⟩ := hsurg U _ m L d hP
      rw [value_eq_zpow_linkingMatrix θ hC hS hZ hx hy he hV hV0 hVN hLN,
        (Manifold.existsUnique_isSignature (k := 1) hdim4 (o.restrictOpens U)).unique ht
          (hsig U _ m L d hP)]
    constructor
    · rintro ⟨-, -, -, n, w, m, L, e, d, he, hP, hfin, hbi, rfl⟩
      exact hval n m w L e d hfin hbi he hP
    · rintro rfl
      obtain ⟨m, L, d, hP⟩ := hex U (o.restrictOpens U)
      obtain ⟨n, w, e, he⟩ := L.exists_isFramedClosure
      exact ⟨h4, hxb, hS, n, w, m, L, e, d, he, hP, hfin, hbi, (hval n m w L e d hfin hbi he hP).symm⟩
  · obtain ⟨oT, hoT⟩ := hT₀.exists_orientation_isFundamental o (d := 3) hdim4
    exact CraneYetter.Bridge.isStateSum_iff_eq_zpow_mul_zpow θ hC hS hZ hx hy
      (hT₀.isCombinatorialFourManifold hdim4)
      (oT.isFundamentalCycle_singularChain_of_forall_isLocalCycleAt hoT.1 hoT.2) hs z

end Broda

end
