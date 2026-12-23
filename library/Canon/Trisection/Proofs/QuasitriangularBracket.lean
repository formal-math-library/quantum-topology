/-
The bracket of the triplet of a universal R-matrix from the level and the triangulation.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Basic
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Value
import Canon.Trisection.Dichromatic.Proofs.Bracket
import Canon.Trisection.Dichromatic.Proofs.NodeInvariant

/-!
# The bracket of a universal R-matrix and the nodes of a triangulation

For a morphism `φ` of the double onto `H` with trace form one at the integral, the value of every
node of the manifold is the dichromatic invariant.  So if a triangulation gives some node the value
`w`, the bracket of every diagram is `(dim H) ^ (2 g)` times `w`.

## Main results

* `HandleCalculus.bracket_eq_of_node_of_trace_eq_one`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold IsMorseFunction)

namespace HandleCalculus

variable {H : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]

/-- If the trace form is one at the image of the integral, some node has the value `w`, the
invariant exists and the bracket is read on every level, it is `(dim H) ^ (2 g)` times `w`. -/
theorem bracket_eq_of_node_of_trace_eq_one (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] H)
    (hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
      (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)))
    (hK : Hopf.IsPivotalElem ℂ (1 : H)) {e : H} (hl : Hopf.IsLeftIntegral ℂ e)
    (hε : Coalgebra.counit (R := ℂ) e = 1)
    (hm : LinearMap.trace ℂ H (LinearMap.mulLeft ℂ ((Module.finrank ℂ H : ℂ)⁻¹ •
      φ (Hopf.DrinfeldDouble.dualInclusion ℂ H (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) *
        Hopf.DrinfeldDouble.inrBialgHom ℂ H e))) = 1)
    [Fintype (SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)))] :
    haveI := isSemisimpleRing_double (k := ℂ) (H := H)
    letI := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    letI : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
    letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
      (Hopf.FDRep.ribbonCategory hv).1.1
    letI : PivotalCategoryB (Hopf.FDRep ℂ H) := Hopf.FDRep.pivotalCategory hK
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
      (Hopf.FDRep.ribbonCategory hv).2
    haveI := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    haveI := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    ∀ {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)},
      Trisection.IsDiagramOf T X → ∀ {b w : ℂ},
        (∀ (Y : ClosedOrientedManifold 3)
          (c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier)
          (S : Fin 2 → Set Y.carrier),
          IsLevelConfiguration T Y c S → ∃ (F G : SpatialFramedLink)
            (p : Fin T.genus ≃ Fin G.numComponents),
            IsPairPresentation Y (kappaBand c) F G p ∧ oneHandleCount F = T.k 0 ∧
              b = (Module.finrank ℂ H : ℂ) ^ (T.genus - T.k 0) *
                pairValue ℂ F G (fun _ => restrictWeight φ hK)) →
        (∃ z, Dichromatic.IsInvariant ℂ (Hopf.FDRep.ribbonCategory hv).1.2
          (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H)) X.carrier X.orientation z) →
        (∃ (f : X.carrier → ℝ) (N : Cerf.Node X.carrier), IsMorseFunction (𝓡 4) f ∧
          Cerf.IsNodeOf f N ∧
            HasNodeValue (restrictWeight φ hK) (Dichromatic.kirbyDim ℂ (Hopf.FDRep ℂ H))
              (TensorCat.premodularDim ℂ (Hopf.FDRep.ribbonCategory hv).1.2 *
                Dichromatic.transparentDim ℂ (Hopf.FDRep.ribbonCategory hv).1.2
                  (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H)))
              N X.orientation w) →
        b = (Module.finrank ℂ H : ℂ) ^ (2 * T.genus) * w := by
  have := isSemisimpleRing_double (k := ℂ) (H := H)
  let := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  let : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
  let : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
    (Hopf.FDRep.ribbonCategory hv).1.1
  let : PivotalCategoryB (Hopf.FDRep ℂ H) := Hopf.FDRep.pivotalCategory hK
  let := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
    (Hopf.FDRep.ribbonCategory hv).2
  have := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  have := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  have := isFusionCategory_fdRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  intro T X hX b w hlevel hinv hw
  obtain ⟨z, hz⟩ := hinv
  obtain ⟨f, N, hf, hN, hw⟩ := hw
  obtain ⟨Φ, piece, h⟩ := exists_isDiagramTube hX
  have := h.compactSpace
  have hall := hasNodeValue_restrictWeight_of_isInvariant φ hv hK h.compactSpace hz
  obtain ⟨hp, hq⟩ := gaussSum_ne_zero_of_transparent
    (isPremodular_ribbonTwist (k := ℂ) hv) fun Y _ hY => twist_eq_id_of_mugerCenter_double hv hY
  have hwz : w = z := HasNodeValue.eq hp hq hN.isRegular hw (hall f N hf hN)
  rw [hwz, bracket_eq_mul_of_nodeValue φ hv hK hl hε hX hlevel hall, hm, one_pow, mul_one,
    ← pow_add, show T.genus + T.k 0 + (T.genus - T.k 0) = 2 * T.genus by
      have := k_le_genus T 0; omega]

end HandleCalculus

end
