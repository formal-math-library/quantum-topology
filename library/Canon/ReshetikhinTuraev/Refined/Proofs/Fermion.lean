/-
Proof of the spin refinement from a fermion.
-/
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementMeridians
import Canon.Bridge.Proofs.SpinModular.Link.RefinedStatements
import Canon.Bridge.Proofs.SpinModular.Link.Stabilised
import Canon.Bridge.Proofs.SpinModular.Link.StatementFermion
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Bridge.Proofs.TensorCat.SphericalFusion
import Canon.ReshetikhinTuraev.Refined.Statements

/-!
# The spin refinement from a fermion: proof

A fermion grades the category by signs, and the characteristic sublinks of a surgery are its
spin structures.

## Main results

* `ReshetikhinTuraev.fermion_spin_refinement_proved`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open Canon.SpinModular

universe w v u

namespace ReshetikhinTuraev

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [TensorCat.IsFusion ℂ C]

/-- The spin refinement of the Reshetikhin–Turaev invariant from a fermion.

Route: the double braiding with the fermion grades the category by signs, the unit and the
fermion being the braiding classes (`Canon.SpinModular.exists_isDegree_of_fermion`,
`Canon.SpinModular.exists_braidingClass_of_fermion`); spin structures are characteristic sublinks
(`SpinModular.characteristicSublinks`). The rest is the generalised refinement at `c = -1`:
invariance is `Canon.SpinModular.isSpinRefinedValue_eq_of_isPullback`, the sum over the spin
structures `Canon.SpinModular.isInvariant_iff_eq_finsum_spinRefinedValue`. Departures: (1) the Kirby
moves of characteristic sublinks, with the graded sliding property and the reversal of a component,
are not used. The values in the whole Kirby colour beside loops coloured by the unit and the fermion
do not depend on the surgery (`Canon.RibbonValue.kirbyValue_eq_of_gluings`), and Fourier inversion
gives the refined values (`Canon.SpinModular.gradedValue_eq_of_loopValues`); (2) colourings that are
no spin structure vanish, those of the unknots with framing `±1` among them, not by sliding over
framed unknots, but since tensoring one component with the fermion changes the sign
(`Canon.SpinModular.gradedValue_eq_zero`); (3) both sides are multiplied by one factor: dividing by
the unknots multiplies by a power of `D` that the first Betti number fixes
(`Canon.SpinModular.isStabilisedValue_iff`, `Canon.SpinModular.isStabilisedSpinValue_iff`). -/
theorem fermion_spin_refinement_proved (θ : 𝟭 C ≅ 𝟭 C) (hC : TensorCat.IsModular ℂ θ) (f : C)
    [Simple f] (hff : Nonempty (f ⊗ f ≅ 𝟙_ C)) (hθ : TensorCat.twistScalar ℂ θ f = -1) :
    TensorCat.gaussSum ℂ θ 1 ≠ 0 ∧ TensorCat.gaussSum ℂ θ (-1) ≠ 0 ∧
    (∀ a : TensorCat.SimpleClass C, ∃! e : ℤˣ,
      (β_ f a.out).hom ≫ (β_ a.out f).hom = ((e : ℤ) : ℂ) • 𝟙 (f ⊗ a.out)) ∧
    ∀ ε : TensorCat.SimpleClass C → ℤˣ,
      (∀ a : TensorCat.SimpleClass C,
        (β_ f a.out).hom ≫ (β_ a.out f).hom = ((ε a : ℤ) : ℂ) • 𝟙 (f ⊗ a.out)) →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o),
      (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
        Kirby.IsSurgeryExterior L T M o g →
          (∀ σ : Manifold.SpinStructureB o p₀, ∃! S : Finset (Fin m),
            (∀ j, ∑ i ∈ S, L.toLink.linkingMatrix L.framing j i ≡
              L.toLink.linkingMatrix L.framing j j [ZMOD 2]) ∧
            ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i
              (if i ∈ S then -1 else 1)) ∧
          ∀ S : Finset (Fin m),
            (∀ j, ∑ i ∈ S, L.toLink.linkingMatrix L.framing j i ≡
              L.toLink.linkingMatrix L.framing j j [ZMOD 2]) →
              ∃! σ : Manifold.SpinStructureB o p₀,
                ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i
                  (if i ∈ S then -1 else 1)) ∧
      (∀ σ : Manifold.SpinStructureB o p₀, ∃ z, IsStabilisedSpinValue ℂ θ ε σ z) ∧
      (∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
        (o' : Manifold.Orientation (𝓡 3) M') (p₀' : Manifold.OrientedFrameBundle o')
        (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (σ : Manifold.SpinStructureB o p₀)
        (σ' : Manifold.SpinStructureB o' p₀') (z z' : ℂ),
        o.Preserves o' Φ →
          Manifold.GeneralisedSpinStructure.IsPullback (c := (-1 : ℤˣ)) σ Φ σ' →
            IsStabilisedSpinValue ℂ θ ε σ z → IsStabilisedSpinValue ℂ θ ε σ' z' → z = z') ∧
      Finite (Manifold.SpinStructureB o p₀) ∧
      ∀ τ : Manifold.SpinStructureB o p₀ → ℂ,
        (∀ σ, IsStabilisedSpinValue ℂ θ ε σ (τ σ)) →
          ∀ z : ℂ, IsStabilisedValue ℂ θ o z ↔ z = ∑ᶠ σ, τ σ := by
  classical
  have hF : TensorCat.IsFusion ℂ C := hC.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hC.1.2
  have : Canon.IsModularCategory ℂ C := hC.toOtherModular ℂ
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C)
  obtain ⟨D, hD⟩ := IsAlgClosed.exists_pow_nat_eq (Canon.sphericalDim ℂ C) two_pos
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  have hC' : TensorCat.IsModular ℂ (TensorCat.otherTwist C) := htw.symm ▸ hC
  rw [← htw]
  have hsimple : ∀ X : C, Simple X → IsSimpleObject ℂ X := fun X hX =>
    (isSimpleObject_iff_simple_of_isSemisimple ℂ X).2 hX
  have hS0 := Canon.IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)
  have hg1 := TensorCat.otherGaussSum_eq ℂ hC.1.2 hC.1
  have hg2 := TensorCat.otherGaussSumInv_eq ℂ hC.1.2 hC.1
  have hθ' : Canon.twistScalar ℂ f = -1 := by
    rw [TensorCat.otherTwistScalar_eq ℂ hC.1.2 f]
    exact hθ
  refine ⟨hg1 ▸ Canon.gaussSum_ne_zero hS0, hg2 ▸ Canon.gaussSumInv_ne_zero hS0,
    fun a => existsUnique_sign_of_fermion hff a, fun ε hε M _ _ _ _ _ _ o p₀ => ?_⟩
  obtain ⟨hdeg, hJ⟩ := exists_braidingClass_of_fermion hff hθ' ε hε
  have hc : (-1 : ℤˣ) * -1 = 1 := by decide
  obtain ⟨hfin, hsum⟩ := isInvariant_iff_eq_finsum_spinRefinedValue hdeg (c := (-1 : ℤˣ))
    (p₀ := p₀) hJ hC' hsimple hD hc
  have hD0 : D ≠ 0 := fun h0 => Canon.sphericalDim_ne_zero_of_isUnit_sMatrix hS0
    (by rw [← hD, h0]; ring)
  refine ⟨fun m L T g h => SpinModular.characteristicSublinks h, fun σ => ?_,
    fun M' _ _ _ _ _ _ o' p₀' Φ σ σ' z z' hΦ hσ hz hz' => ?_, hfin, fun τ hτ z => ?_⟩
  · obtain ⟨y, hy⟩ := exists_isSpinRefinedValue hdeg hc σ
    exact ⟨_, (isStabilisedSpinValue_iff _ hD0 ε σ _).2 ⟨y, hy, rfl⟩⟩
  · obtain ⟨y, hy, rfl⟩ := (isStabilisedSpinValue_iff _ hD0 ε σ z).1 hz
    obtain ⟨y', hy', rfl⟩ := (isStabilisedSpinValue_iff _ hD0 ε σ' z').1 hz'
    rw [isSpinRefinedValue_eq_of_isPullback hdeg hJ hC' hD hc Φ hΦ hσ hy hy',
      AlgebraicTopology.bettiNumber_eq_of_homotopyEquiv 1 Φ.toHomeomorph.toHomotopyEquiv]
  · choose y hy hτy using fun σ => (isStabilisedSpinValue_iff _ hD0 ε σ _).1 (hτ σ)
    simp only [isStabilisedValue_iff hC' hD, hsum y hy, exists_eq_left, mul_finsum, ← hτy]
    rfl

end ReshetikhinTuraev

end
