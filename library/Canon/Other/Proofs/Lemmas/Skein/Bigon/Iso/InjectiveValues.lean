import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.InjectiveArcs
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.CornerBand
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ModelTrace
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.SquareAlgebra

/-!
# Injectivity onto the arcs of the bigon from the model value

With the weights of the square, the model value of a corner arc from the bottom to the side
`y > 0` is an entry of one copy of `O_q(SL(2))`. So the map from `O_{q²}(SL(2))` onto the arcs of
the bigon is injective, as that value gives a homomorphism on the stated skein algebra of the
model triangle.

## Main results

* `Canon.Skein.BigonSkeinAlgebra.injective_fromEntries`
-/

noncomputable section

open MulOpposite TensorProduct
open scoped Manifold

namespace Canon.Skein.BigonSkeinAlgebra

open QuantumTrace StripModel

variable {R : Type*} [CommRing R]

/-- The value of a vertical arc from the bottom to the side `y > 0` with the weights of the
square. -/
theorem modelValue_squareWeights_corner {ω : Rˣ} {α : StatedTangle (surface false).punctured}
    (hα : α.IsVerticalArc) {p q : α.End}
    (hp : (coordAt false (α.endPoint p).proj).1 = 0)
    (hq : (coordAt false (α.endPoint q).proj).1 = 1)
    (hy : 0 < (coordAt false (α.endPoint q).proj).2.1) :
    modelValue (squareWeights ω) α =
      squareLeft ω (standardEntry (ω ^ 4) (α.state q) (α.state p)) := by
  have hc : ∀ r : α.End, endCoord α.toTangle (r.1, finTwoEquiv.symm r.2) =
      coordAt false (α.endPoint r).proj := fun r => by simp [endCoord]
  have hP := slabKey_eq_ite α.toTangle (p.1, finTwoEquiv.symm p.2)
  have hQ := slabKey_eq_ite α.toTangle (q.1, finTwoEquiv.symm q.2)
  rw [hc] at hP hQ
  rw [modelValue_eq_mat hα (p := (p.1, finTwoEquiv.symm p.2)) (q := (q.1, finTwoEquiv.symm q.2))
    (by simp [hP.1, hp]) (by simp [hQ.1, hq])]
  simp [hQ.2.1, not_lt.2 hy.le, squareWeights, endSigns]

/-- The map from the entries to the arcs of the bigon is injective, by the model value with the
weights of the square at `u⁻¹`. -/
theorem injective_fromEntries (u : Rˣ) : Function.Injective (fromEntries u) := by
  obtain ⟨g, hg⟩ := exists_modelHom (squareWeights u⁻¹)
  generalize hv : u⁻¹⁻¹ = v at g hg
  obtain rfl : v = u := by rw [← hv, inv_inv]
  exact injective_fromEntries_of_cornerValues g fun α p q hα _ hp hq hy => by
    rw [hg, modelValue_squareWeights_corner hα hp hq hy]

end Canon.Skein.BigonSkeinAlgebra

end
