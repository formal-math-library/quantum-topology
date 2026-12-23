/-
The invariants of a category with trivial centre.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Boundary
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Presentation
import Canon.Bridge.Proofs.Kirby.Dotted.Signature
import Canon.QuantumInvariant.Broda.Proofs.Assembly
import Canon.QuantumInvariant.Broda.Statements

/-!
# Proof of Proposition 6.2 of Crane, Kauffman and Yetter

## Main results

* `Broda.isInvariant_iff_of_hasTrivialMugerCenter_proved`.
-/

universe w v u

namespace Broda

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

/-- Proposition 6.2 of Crane, Kauffman and Yetter.

Route: the source's. Its encirclement lemma (Lemma 6.1) is
`Canon.muegerCentre_of_sum_qdim_mul_sMatrix_ne_zero`; with trivial centre it gives the value of the
Hopf link (`Canon.kirbyHopfValue_eq_sphericalDim`) and, after a slide over an unknot of framing one
(`Canon.sum_twist_mul_qdim_mul_sMatrix`), the product of the Gauss sums
(`Canon.sphericalDim_eq_gaussSum_mul_gaussSumInv`). Invariance under handle slides (Proposition 4.1)
is `Canon.Modular.linkValue_eq_of_isBandSlide`; with Kirby's theorem it gives the value of every
link on which surgery is surgery on a zero-framed unlink (`Broda.value_eq_zpow_signature`). For the
state sum the source refers to Roberts' chain mail (its Section 5): the link of a triangulation has
the state sum as value, up to a power of the dimension (`Canon.CraneYetter.colouringSum_word`), and
surgery on it gives three-spheres joined by handles
(`Canon.Modular.colouringSum_eq_of_isGlued_spheres`), together
`CraneYetter.Bridge.isStateSum_iff_eq_zpow_mul_zpow`. Departures: that the dimension is not zero,
which the source does not argue, is `Canon.sphericalDim_ne_zero_of_hasTrivialMuegerCentre`; Broda's
invariance under moves of links with dots is not used, as every presentation by such a link is
computed: presentations exist by handle orders (`Kirby.exists_isDottedPresentation`), surgery on the
link is surgery on a zero-framed unlink (`Kirby.IsDottedPresentation.exists_unlink_surgery`), and
the signature is that of the linking matrix (`Kirby.IsDottedPresentation.isSignature`); a manifold
with several components has the product of their values
(`Broda.isComponentwiseInvariant_iff_eq_zpow`). -/
theorem isInvariant_iff_of_hasTrivialMugerCenter_proved {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hZ : HasTrivialMugerCenter C) :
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
                    z = x ^ AlgebraicTopology.eulerCharacteristic W * y ^ s :=
  isInvariant_iff_of_hasTrivialMugerCenter_of_presentations θ hC hS hZ
    (fun _ _ _ _ _ _ _ _ _ _ _ h =>
      let ⟨U, N, hU, hU0, hUN, hLN, _⟩ := h.exists_unlink_surgery
      ⟨U, N, hU, hU0, hUN, hLN⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ h => h.isSignature)
    fun _ _ _ _ _ _ _ _ o => Kirby.exists_isDottedPresentation o

end Broda
