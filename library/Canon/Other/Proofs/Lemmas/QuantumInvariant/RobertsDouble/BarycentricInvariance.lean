import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.BarycentricHomeomorph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StellarShapes
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.SubdividedEdges

/-!
# The `SO(3)` state sum and barycentric subdivision

The sum over the colours of the edges of the subdivision is the sum left by the three steps of new
vertices, so the state sum of a signed triangulation is that of its barycentric subdivision when
the weights satisfy the identities of the elementary moves.

## Main results

* `Canon.RobertsDouble.sumZero_barycentric`;
* `Canon.GluedTriangulation.so3TuraevViroSum_barycentric`.
-/

noncomputable section

namespace Canon

open Finset TetrahedralGluing
open scoped Classical

namespace RobertsDouble

variable (T : TetrahedralGluing) {r : ℕ} (q : ℂˣ)

/-- The six pairs of labels, as the colours `x, y, z, h, m, s` are listed. -/
def labelPair : Fin 6 ≃ LocalEdge :=
  Equiv.ofBijective ![⟨s(0, 3), by decide⟩, ⟨s(0, 2), by decide⟩, ⟨s(2, 3), by decide⟩,
    ⟨s(0, 1), by decide⟩, ⟨s(1, 3), by decide⟩, ⟨s(1, 2), by decide⟩] (by decide +kernel)

/-- The colours of the subdivision's edges of one pair of labels. -/
def labelColour (g : T.barycentric.Edge → Colour r) (i : Fin 6) :
    T.Cell (univ.filter (· ∉ (labelPair i).1)) → Colour r :=
  fun a => g (T.barycentricEdgeEquiv.symm ⟨labelPair i, a⟩)

/-- The colours of the edges of the subdivision, by their labels. -/
def labelColourEquiv : (T.barycentric.Edge → Colour r) ≃
    (T.Cell {1, 2} → Colour r) × (T.Cell {1, 3} → Colour r) × (T.Cell {0, 1} → Colour r) ×
      (T.Cell {2, 3} → Colour r) × (T.Cell {0, 2} → Colour r) × (T.Cell {0, 3} → Colour r) :=
  (((T.barycentricEdgeEquiv.arrowCongr (Equiv.refl _)).trans
      (Equiv.piCurry fun _ _ => Colour r)).trans
    (Equiv.piCongrLeft (fun p => T.Cell (univ.filter (· ∉ p.1)) → Colour r) labelPair).symm).trans
    { toFun := fun G => (G 0, G 1, G 2, G 3, G 4, G 5)
      invFun := fun t i => match i with
        | 0 => t.1
        | 1 => t.2.1
        | 2 => t.2.2.1
        | 3 => t.2.2.2.1
        | 4 => t.2.2.2.2.1
        | 5 => t.2.2.2.2.2
      left_inv := fun G => by funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }

theorem labelColourEquiv_apply (g : T.barycentric.Edge → Colour r) :
    labelColourEquiv T g = (labelColour T g 0, labelColour T g 1, labelColour T g 2,
      labelColour T g 3,
      labelColour T g 4, labelColour T g 5) := rfl

theorem colourProd_barycentric (g : T.barycentric.Edge → Colour r) :
    colourProd q g = colourProd q (labelColour T g 0) * colourProd q (labelColour T g 1) *
      colourProd q (labelColour T g 2) * colourProd q (labelColour T g 3) *
      colourProd q (labelColour T g 4) * colourProd q (labelColour T g 5) := by
  rw [colourProd, Fintype.prod_equiv T.barycentricEdgeEquiv _
    (fun a => colorWeight q (g (T.barycentricEdgeEquiv.symm a)).1) fun e => by simp,
    Fintype.prod_sigma, ← Fintype.prod_equiv labelPair _ _ fun _ => rfl, Fin.prod_univ_six]
  rfl

theorem prod_faceInv_barycentric (g : T.barycentric.Edge → Colour r) :
    ∏ F, faceInv T.barycentric r q g F =
      (∏ a, centreInv T r q (labelColour T g 2) (labelColour T g 4) (labelColour T g 5) a) *
        (∏ a, cornerInv T r q (labelColour T g 0) (labelColour T g 1) (labelColour T g 2) a) *
        (∏ a, sideInv T r q (labelColour T g 0) (labelColour T g 3) (labelColour T g 4) a) *
        ∏ a, bottomInv T r q (labelColour T g 1) (labelColour T g 3) (labelColour T g 5) a := by
  rw [← Fintype.prod_equiv T.barycentricFaceEquiv.symm
    (fun a => faceInv T.barycentric r q g (T.barycentricFaceEquiv.symm a)) _ fun _ => rfl,
    Fintype.prod_sigma, Fin.prod_univ_four]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_ <;>
    refine Finset.prod_congr rfl fun a _ => ?_ <;> induction a using Quot.ind with | _ f => ?_
  · exact triangleInv_perm q ![(labelColour T g 5 (T.cell {0, 3} f)).1,
      (labelColour T g 4 (T.cell {0, 2} f)).1, (labelColour T g 2 (T.cell {0, 1} f)).1]
        (Equiv.swap 0 2)
  · exact triangleInv_perm q ![(labelColour T g 0 (T.cell {1, 2} f)).1,
      (labelColour T g 1 (T.cell {1, 3} f)).1, (labelColour T g 2 (T.cell {0, 1} f)).1]
        (Equiv.swap 0 2 * Equiv.swap 1 2)
  · exact triangleInv_perm q ![(labelColour T g 3 (T.cell {2, 3} f)).1,
      (labelColour T g 0 (T.cell {1, 2} f)).1, (labelColour T g 4 (T.cell {0, 2} f)).1]
        (Equiv.swap 0 2)
  · exact triangleInv_perm q ![(labelColour T g 3 (T.cell {2, 3} f)).1,
      (labelColour T g 1 (T.cell {1, 3} f)).1, (labelColour T g 5 (T.cell {0, 3} f)).1]
        (Equiv.swap 0 2)

/-- **The sum of the subdivision** is the sum left by the three steps. -/
theorem sumZero_barycentric : sumZero T.barycentric r q = sumThree T r q := by
  simp only [sumZero, sumThree, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (labelColourEquiv T) _ _ fun g => ?_
  rw [labelColourEquiv_apply, colourProd_barycentric T, prod_faceInv_barycentric T]
  rw [show ∏ t, tetrahedronValue q (fun a b => (edgeColour T.barycentric g t a b).1) =
    ∏ f, flagValue T r q (labelColour T g 0) (labelColour T g 1) (labelColour T g 2)
      (labelColour T g 3) (labelColour T g 4) (labelColour T g 5) f from
    Fintype.prod_equiv (Equiv.refl T.Flag) _ _ fun f => rfl]
  ring!

end RobertsDouble

namespace GluedTriangulation

open RobertsDouble

variable {M : Type*} [TopologicalSpace M]

/-- **The state sum does not change under barycentric subdivision.** -/
theorem so3TuraevViroSum_barycentric (T : GluedTriangulation M) {σ : T.Tetrahedron → ℤˣ}
    (hσ : T.IsSigned σ) {r : ℕ} {q : ℂˣ}
    (H : HasMoveIdentities r q (so3TuraevViroEta r q ^ 2)⁻¹) (hη : so3TuraevViroEta r q ≠ 0) :
    T.barycentric.so3TuraevViroSum r q = T.so3TuraevViroSum r q := by
  have hK : so3TuraevViroEta r q ^ 2 * (so3TuraevViroEta r q ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ hη)
  have hcone : ConeIdentity r q := fun e he hadm => eta_mul_coneSum H hK e he hadm
  have hface : FaceIdentity r q := fun c x _ hadm => eta_mul_faceSum H hK c x fun s =>
    ⟨hadm s 0 1 (by decide), hadm s 0 2 (by decide), hadm s 1 2 (by decide)⟩
  have hedge : EdgeIdentity r q := fun N _ hN A B z hA hB =>
    eta_mul_edgeSum H hK hN A B z fun i => ⟨hA i, hB i⟩
  have hv : T.barycentric.numInteriorVertices = T.numInteriorVertices +
      Fintype.card T.toTetrahedralGluing.Edge + Fintype.card T.toTetrahedralGluing.Face +
        Fintype.card T.Tetrahedron := by
    simp only [← Nat.card_eq_fintype_card]
    exact T.toTetrahedralGluing.card_interiorVertex_barycentric
  rw [so3TuraevViroSum, so3TuraevViroSum, sum_so3AdmissibleColorings_eq_sumZero q T,
    sum_so3AdmissibleColorings_eq_sumZero q T.barycentric,
    show T.barycentric.toTetrahedralGluing = T.toTetrahedralGluing.barycentric from rfl,
    sumZero_barycentric, hv, ← sumOne_eq _ q hcone, ← sumTwo_eq _ q hface,
    ← sumThree_eq _ q hσ hedge]
  simp only [mul_add, pow_add]
  ring

end GluedTriangulation

end Canon
