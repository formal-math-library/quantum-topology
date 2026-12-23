/-
The bracket of a diagram as a multiple of the value of the nodes of its manifold.
-/
import Canon.Trisection.Dichromatic.Proofs.LevelValue
import Canon.Trisection.Proofs.GenusBound
import Canon.Trisection.Proofs.Node.DiagramNode

/-!
# The bracket of a diagram and the nodes of its manifold

A diagram of a manifold gives a node whose level carries the curves of the diagram.  So once the
bracket of a diagram is read on a presentation of such a level, it is a fixed multiple of the
common value of the nodes of Morse functions of the manifold.

## Main results

* `HandleCalculus.bracket_eq_mul_of_nodeValue`: the bracket, for the restriction along `φ`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold IsMorseFunction)

namespace HandleCalculus

variable {H K : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
  [Ring K] [HopfAlgebra ℂ K] [FiniteDimensional ℂ K] [IsSemisimpleRing K]

/-- If the bracket of a code is read on a presentation of every level configuration of the diagram
and every node of the manifold has the value `z`, the bracket is
`(dim H) ^ (g + k₀) * (dim K) ^ (g - k₀) * m ^ k₀` times `z`. -/
theorem bracket_eq_mul_of_nodeValue (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K)
    (hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
      (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)))
    (hK : Hopf.IsPivotalElem ℂ (1 : K)) {e : H} (hl : Hopf.IsLeftIntegral ℂ e)
    (hε : Coalgebra.counit (R := ℂ) e = 1)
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
    ∀ {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)},
      Trisection.IsDiagramOf T X → ∀ {b z : ℂ},
        (∀ (Y : ClosedOrientedManifold 3)
          (c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier)
          (S : Fin 2 → Set Y.carrier),
          IsLevelConfiguration T Y c S → ∃ (F G : SpatialFramedLink)
            (p : Fin T.genus ≃ Fin G.numComponents),
            IsPairPresentation Y (kappaBand c) F G p ∧ oneHandleCount F = T.k 0 ∧
              b = (Module.finrank ℂ H : ℂ) ^ (T.genus - T.k 0) *
                pairValue ℂ F G (fun _ => restrictWeight φ hK)) →
        (∀ (f : X.carrier → ℝ) (N : Cerf.Node X.carrier), IsMorseFunction (𝓡 4) f →
          Cerf.IsNodeOf f N →
            HasNodeValue (restrictWeight φ hK) (Dichromatic.kirbyDim ℂ (Hopf.FDRep ℂ K))
              (TensorCat.premodularDim ℂ (Hopf.FDRep.ribbonCategory hv).1.2 *
                Dichromatic.transparentDim ℂ (Hopf.FDRep.ribbonCategory hv).1.2
                  (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K)))
              N X.orientation z) →
        b = (Module.finrank ℂ H : ℂ) ^ (T.genus + T.k 0) *
          (Module.finrank ℂ K : ℂ) ^ (T.genus - T.k 0) *
            LinearMap.trace ℂ K (LinearMap.mulLeft ℂ ((Module.finrank ℂ H : ℂ)⁻¹ •
              φ (Hopf.DrinfeldDouble.dualInclusion ℂ H
                  (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) *
                Hopf.DrinfeldDouble.inrBialgHom ℂ H e))) ^ T.k 0 * z := by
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
  intro T X hX b z hlevel hnode
  obtain ⟨t, ht, hd, hu⟩ := exists_dualClasses_restrictWeight φ hv hK
  obtain ⟨f, N, Y, c, S, j, B, hf, hfN, hN, hg, hcfg, hj, hB, hBv⟩ :=
    exists_node_of_isDiagramOf hX t ht hd hu
  obtain ⟨F, G, p, hP, hF, hb⟩ := hlevel Y c S hcfg
  exact eq_mul_of_levelValue φ hv hK hl hε hN hg (k_le_genus T 0) hj hB hP hF hBv hb
    (hnode f N hf hfN)

end HandleCalculus

end
