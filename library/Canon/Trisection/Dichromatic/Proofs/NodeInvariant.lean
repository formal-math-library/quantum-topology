/-
The dichromatic invariant of a restriction at the nodes of a manifold.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Every
import Canon.Trisection.Dichromatic.Proofs.LevelValue
import Canon.Trisection.Manifold

/-!
# The dichromatic invariant of a restriction is the value of every node

For the restriction along a morphism out of a Drinfeld double the invariant of a closed
four-manifold is the value of each node of a Morse function on it, in the weight with which the
bracket of a diagram is read.

## Main results

* `HandleCalculus.hasNodeValue_restrictWeight_of_isInvariant`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open Canon (SimpleClass IsMorseFunction)

namespace HandleCalculus

variable {H K : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
  [Ring K] [HopfAlgebra ℂ K] [FiniteDimensional ℂ K] [IsSemisimpleRing K]

/-- The invariant of the restriction along `φ` is the value of every node of a Morse function. -/
theorem hasNodeValue_restrictWeight_of_isInvariant (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K)
    (hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
      (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)))
    (hK : Hopf.IsPivotalElem ℂ (1 : K))
    [Fintype (SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)))] :
    haveI := isSemisimpleRing_double (k := ℂ) (H := H)
    letI := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    letI : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
    letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
      (Hopf.FDRep.ribbonCategory hv).1.1
    letI : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
      (Hopf.FDRep.ribbonCategory hv).2
    haveI := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    haveI := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    ∀ {X : Manifold.OrientedManifold.{0} (𝓡 4)}, CompactSpace X.carrier → ∀ {z : ℂ},
      Dichromatic.IsInvariant ℂ (Hopf.FDRep.ribbonCategory hv).1.2
        (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K)) X.carrier X.orientation z →
      ∀ (f : X.carrier → ℝ) (N : Cerf.Node X.carrier), IsMorseFunction (𝓡 4) f →
        Cerf.IsNodeOf f N →
          HasNodeValue (restrictWeight φ hK) (Dichromatic.kirbyDim ℂ (Hopf.FDRep ℂ K))
            (TensorCat.premodularDim ℂ (Hopf.FDRep.ribbonCategory hv).1.2 *
              Dichromatic.transparentDim ℂ (Hopf.FDRep.ribbonCategory hv).1.2
                (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K)))
            N X.orientation z := by
  have := isSemisimpleRing_double (k := ℂ) (H := H)
  let := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  let : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
  let : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
    (Hopf.FDRep.ribbonCategory hv).1.1
  let : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
  let := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
    (Hopf.FDRep.ribbonCategory hv).2
  have := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  have := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  intro X hX z hz f N hf hN
  have : TensorCat.IsSphericalFusion ℂ (Hopf.FDRep ℂ K) := isSphericalFusion_fdRep hK
  obtain ⟨_, _⟩ := restrict_additive_linear (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K)
  exact HandleCalculus.hasNodeValue_of_isInvariant (isPremodular_ribbonTwist hv) hz hf hN

end HandleCalculus

end
