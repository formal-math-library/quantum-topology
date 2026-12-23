import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CombVectors
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CurveSectors
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceBasis

/-!
# The slice of a coloured point in the petal model

The curves over the chords and across the holes act on the vectors of coloured paths by the values
of the colours. So in the petal model of the slice the vectors of combs well inside are independent
vectors of the slice, the slice has the number of coloured rows as dimension, and it has a basis in
which whatever commutes with the curves right of the chord is diagonal. The slice of colour zero is
as large as the state space of one hole fewer.

## Main results

* `Canon.BHMVPlanar.slicePetalModel_frame`, `Canon.BHMVPlanar.finrank_petalSlice_zero`
-/

noncomputable section

open Finset Canon.StrandShift
open Canon.Skein.Encircling (loopEigen)
open Canon.TL (petalMultiplicity)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open StandardSurface QuantumRep HandlebodyProfile RegularFunction

variable {g j r : ℕ} {A : ℂˣ} {δ : ℂ}

/-- In the petal model of the slice: the idempotent of the handle is invisible, the vectors of
combs are independent in the slice, the slice has a diagonal basis, and its dimension is bounded by
the number of coloured rows. -/
theorem slicePetalModel_frame (hg : 2 ≤ g) (hj : Even j) (hjr : j + 2 ≤ r) (hr : 3 ≤ r)
    (hA : IsPrimitiveRoot A (4 * r)) (hδ : δ = -qInt (A ^ 2) 2) (hδ0 : δ ≠ 0)
    (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) :
    (∀ a x, (slicePetalModel (g := g) hδA hδ0 hj).v a
        ((TL.stableStrands δ).projection (A ^ 2) j * x) =
          (slicePetalModel hδA hδ0 hj).v a x) ∧
      (∀ σ, IsInterior j r 0 σ → ∀ l,
        combVector (slicePetalModel hδA hδ0 hj) A σ l ∈ petalSlice A g j) ∧
      (∀ w : ℕ, LinearIndependent ℂ
        fun x : combPoints g j r w × Fin (j + 1) =>
          combVector (slicePetalModel (g := g) hδA hδ0 hj) A x.1 x.2) ∧
      (∃ (ι : Type) (_ : Finite ι) (b : Module.Basis ι ℂ (petalSlice A g j)),
        ∀ Z : Module.End ℂ (petalSlice A g j),
          (∀ (κ : SimpleClosedCurve (𝓡 2) (Surface (g + 1)))
            (_ : ∀ p ∈ κ.range, 9 / 2 < incl p 0)
            (hm : ∀ v ∈ petalSlice A g j, bhmvRepresentation ℂ A
              (StandardCollar.isBoundaryCollar (g + 1)) (SkeinAlgebra.mk _ ℂ A κ.flatLift) v ∈
                petalSlice A g j),
            Commute Z ((bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
              (SkeinAlgebra.mk _ ℂ A κ.flatLift)).restrict hm)) →
          ∀ i, ∃ z : ℂ, Z (b i) = z • b i) ∧
      Module.finrank ℂ (petalSlice A g j) ≤
        ∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) j := by
  have hδ' : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) := hδA.trans (by ring)
  have hli := linearIndependent_petalPathVector (g := g + 1) hr hA hδ' hδ0
  obtain ⟨b, -, hb⟩ := exists_slice_diagonalBasis (by omega) hr hA hj (by omega)
    _ hli (fun k hk x => apply_chordCurve_petalPathVector hr hA hδ' hδ0 hk x)
    (fun k hk x => apply_arcCurve_neg_petalPathVector hr hA hδ' hδ0 hk x)
    (fun k hk x => apply_arcCurve_petalPathVector hr hA hδ' hδ0 hk x)
  exact ⟨fun a x => sliceVector_projection_mul hδ
      (fun d h0 hd => qInt_sq_ne_zero hA (by omega) h0 hd) (by omega) hδ0 a x,
    fun σ hσ l => combVector_mem_petalSlice hδ hδ0 rfl hA hg hj
        (fun x => apply_chordCurve_petalPathVector hr hA hδ' hδ0 g.succ_pos x)
      (fun x => apply_arcCurve_petalPathVector hr hA hδ' hδ0 g.succ_pos x) hσ l,
    linearIndependent_combVector hδ hδ0 rfl hr hA hg hj,
    ⟨_, inferInstance, b, hb⟩,
    (finrank_petalSlice hr hA hj (by omega) _ hli
        (fun x => apply_chordCurve_petalPathVector hr hA hδ' hδ0 g.succ_pos x)
      (fun x => apply_arcCurve_petalPathVector hr hA hδ' hδ0 g.succ_pos x)).le⟩

/-- The slice of colour zero is as large as the state space of one hole fewer. -/
theorem finrank_petalSlice_zero (hr : 3 ≤ r) (hA : IsPrimitiveRoot A (4 * r)) :
    Module.finrank ℂ (petalSlice A g 0) = Module.finrank ℂ (bhmvStateSpace ℂ A [g]) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) := ⟨_, rfl⟩
  have hδ0 : δ ≠ 0 := by
    have h := neg_ne_zero.2 (qInt_sq_ne_zero hA (by omega) two_pos (by omega : 2 < r))
    rwa [show -qInt (A ^ 2) ((2 : ℕ) : ℤ) = δ by
      rw [hδ]; simp [qInt, qNat, Finset.sum_range_succ, inv_pow]] at h
  exact (finrank_petalSlice hr hA Even.zero (Nat.zero_le _) _
    (linearIndependent_petalPathVector (g := g + 1) hr hA hδ hδ0)
    (fun x => apply_chordCurve_petalPathVector hr hA hδ hδ0 g.succ_pos x)
    (fun x => apply_arcCurve_petalPathVector hr hA hδ hδ0 g.succ_pos x)).trans
    (finrank_bhmvStateSpace_eq_sum_petalMultiplicity hr (IsPrimitiveRoot.coe_units_iff.2 hA)).symm

end Canon.BHMVPlanar

end
