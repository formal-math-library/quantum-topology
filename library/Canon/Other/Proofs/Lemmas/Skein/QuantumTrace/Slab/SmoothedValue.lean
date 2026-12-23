import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabSmoothedCode
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.Smoothed
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.BiangleValue

/-!
# The biangle matrix of a tangle smoothed in a box

Three tangles of the slab that are the same outside a straight box over whose square nothing else is
seen, and a crossing and its two smoothings inside, have codes whose matrices satisfy the skein
relation.
-/

noncomputable section

namespace Canon.QuantumTrace

open UnorientedVirtualTangleDiagram VirtualTangleDiagram

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m : ℕ} {R : Type*} [CommRing R] (ω : Rˣ)

/-- The matrix of a code is the combination of those of its smoothings at a crossing. -/
theorem biangleMatrix_eq_add_of_isSmoothedAt {D G G' : UnorientedVirtualTangleDiagram (n + m)}
    {c : Fin D.numCrossings} {e : {c' // c' ≠ c} ≃ Fin G.numCrossings}
    {e' : {c' // c' ≠ c} ≃ Fin G'.numCrossings} (H : IsSmoothedAt D c false G e)
    (H' : IsSmoothedAt D c true G' e') :
    biangleMatrix ω D = (smoothingWeight ω true : R) • biangleMatrix ω G +
      (smoothingWeight ω false : R) • biangleMatrix ω G' := by
  simp only [biangleMatrix, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [pairingSum_eq_add_of_isSmoothedAt H H', add_smul, smul_smul, smul_smul]

/-- **The skein relation of the biangle matrix.** The code of a tangle with the crossing in a clear
box has the combination of the matrices of the codes of its two smoothings there. -/
theorem biangleMatrix_eq_add_of_isProjectionOf {X A B : Tangle n m} {K : Set E} {p : E} {ε : ℝ}
    {D U V : VirtualTangleDiagram (n + m)} (hD : D.IsProjectionOf X) (hU : U.IsProjectionOf A)
    (hV : V.IsProjectionOf B) (hε : 0 < ε)
    (hX : X.image = K ∪ slabBoxPoint p ε '' (Skein.crossingModel ∩ Skein.modelBox))
    (hA : A.image = K ∪ slabBoxPoint p ε '' (Skein.smoothingModelA ∩ Skein.modelBox))
    (hB : B.image = K ∪ slabBoxPoint p ε '' (Skein.smoothingModelB ∩ Skein.modelBox))
    (hK : ∀ x ∈ K, ε ≤ |x 0 - p 0| ∨ ε ≤ |x 2 - p 2|) :
    biangleMatrix ω D.toUnorientedVirtualTangleDiagram =
      (smoothingWeight ω true : R) • biangleMatrix ω U.toUnorientedVirtualTangleDiagram +
        (smoothingWeight ω false : R) • biangleMatrix ω V.toUnorientedVirtualTangleDiagram := by
  obtain ⟨c, hc⟩ := hD.exists_isSmoothedAt hε hX hK
  obtain ⟨G, hG, e, H⟩ := hc false hU hA
  obtain ⟨G', hG', e', H'⟩ := hc true hV hB
  rw [biangleMatrix_eq_add_of_isSmoothedAt ω H H', biangleMatrix_eq_of_isIso ω hG,
    biangleMatrix_eq_of_isIso ω hG']

end Canon.QuantumTrace
