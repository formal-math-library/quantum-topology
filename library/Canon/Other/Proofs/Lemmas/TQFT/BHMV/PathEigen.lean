import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PathVectors
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceMonodromy

/-!
# The vectors of coloured paths are eigenvectors of the curves round bunches

An operator with the sectors of the bunch of the first bundles multiplies the vector of a coloured
path by the value of a loop round the colour of the path behind them, and an operator with the
sectors of the first bundle of a petal by the value of a loop round the colour of that petal.

## Main results

* `Canon.BHMVPlanar.apply_petalPathVector_colour`
* `Canon.BHMVPlanar.apply_petalPathVector_petal`
-/

noncomputable section

open Finset CategoryTheory
open Canon.PlanarMatching (petalSize)
open Canon.Skein.Encircling (loopEigen)
open Canon.StrandShift (bundleEnd)

namespace Canon.BHMVPlanar

variable {r g : ℕ} (hr : 3 ≤ r) {A : ℂˣ} (hA : IsPrimitiveRoot A (4 * r)) {δ : ℂ}
  (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0)
  {T : Module.End ℂ (bhmvStateSpace ℂ A [g])} (x : ColouredPath (r - 2) (r - 1) g)

omit hr hA hδ hδ0 in
/-- The first bundles are among the points of the row. -/
theorem ColouredPath.bundleEnd_le {t : ℕ} (ht : t ≤ 2 * g) :
    bundleEnd (fun j => (x.1.1 j : ℕ)) t ≤ petalSize fun j => (x.1.1 j : ℕ) := by
  rw [← TL.sum_range_two_mul_eq_petalSize _ x.bundles_two_mul]
  exact Finset.sum_le_sum_of_subset (range_mono ht)

include hr hA hδ

/-- The eigenvalue of a bunch: a morphism of the bunch through a clasp that fixes the path. -/
theorem apply_petalPathVector_of_fixed {i n c : ℕ}
    (hin : i + n ≤ petalSize fun j => (x.1.1 j : ℕ)) (hc : c ≤ r - 2)
    (hT : HasBunchSectors δ T (fun j => (x.1.1 j : ℕ)) i n)
    (G : TLCat.of δ n ⟶ TLCat.of δ c) (e : TLCat.of δ c ⟶ TLCat.of δ n)
    (hfix : (TL.stableStrands δ).sh i (TL.stableOf (G ≫ (TL.jonesWenzl δ c).asHom ≫ e)) *
        (TL.stableStrands δ).forkPath (A ^ 2) x.bundles x.colours (2 * g) =
      (TL.stableStrands δ).forkPath (A ^ 2) x.bundles x.colours (2 * g)) :
    T (petalPathVector A hδ0 x) = loopEigen A c • petalPathVector A hδ0 x := by
  obtain ⟨m, hm⟩ := Nat.le.dest hin
  have hP : TL.IsInternalClasp (TL.jonesWenzl δ c) := by
    refine (TL.isJonesWenzl_jonesWenzl fun l _ hl => ?_).isInternalClasp
    rw [show δ = ((-A ^ 2 : ℂˣ) : ℂ) + (((-A ^ 2)⁻¹ : ℂˣ) : ℂ) by
      rw [hδ]; simp [inv_pow]; ring]
    refine (chebyshevS_ne_zero_of_isPrimitiveRoot_sq (m := r) ?_ (by omega)).isUnit
    push_cast
    rw [neg_sq, ← pow_mul]
    exact (IsPrimitiveRoot.coe_units_iff.2 hA).pow (by omega) (by ring)
  rw [petalPathVector, ← hfix, TL.stableClose_sh_stableOf_mul hδ0 hm.symm]
  exact hT c m hm.symm _ hP _ G e

/-- An operator with the sectors of the first bundles sees the colour of the path behind them. -/
theorem apply_petalPathVector_colour (t : Fin (2 * g + 1))
    (hT : HasBunchSectors δ T (fun j => (x.1.1 j : ℕ)) 0
      (bundleEnd (fun j => (x.1.1 j : ℕ)) t)) :
    T (petalPathVector A hδ0 x) = loopEigen A (x.1.2 t : ℕ) • petalPathVector A hδ0 x := by
  have ht : (t : ℕ) ≤ 2 * g := by omega
  have hcol : x.colours t = (x.1.2 t : ℕ) := dif_pos t.isLt
  obtain ⟨G, e, hGe⟩ := TL.exists_bunch_mul_forkPath (k := r - 2) (hδ.trans (neg_qInt_sq_two A))
    (fun d h0 hd => qInt_sq_ne_zero hA (by omega) h0 (by omega)) x.colours_zero
    (fun s hs => x.truncatedCG_colours hs) ht
  rw [← hcol]
  exact apply_petalPathVector_of_fixed hr hA hδ hδ0 x
    (by rw [zero_add]; exact x.bundleEnd_le ht) (hcol ▸ Nat.le_of_lt_succ (x.1.2 t).isLt) hT G e
    (by rw [StrandShift.sh_zero]; exact hGe)

/-- An operator with the sectors of the first bundle of a petal sees the colour of the petal. -/
theorem apply_petalPathVector_petal (i : Fin g)
    (hT : HasBunchSectors δ T (fun j => (x.1.1 j : ℕ))
      (bundleEnd (fun j => (x.1.1 j : ℕ)) (2 * (i : ℕ))) (x.1.1 i : ℕ)) :
    T (petalPathVector A hδ0 x) = loopEigen A (x.1.1 i : ℕ) • petalPathVector A hδ0 x := by
  have hb := (x.bundles_two_mul i).1
  have h := x.bundleEnd_le (show 2 * (i : ℕ) + 1 ≤ 2 * g by omega)
  rw [bundleEnd, sum_range_succ] at h
  refine apply_petalPathVector_of_fixed hr hA hδ hδ0 x (hb ▸ h)
    (by have := (x.1.1 i).isLt; omega) hT (𝟙 _) (𝟙 _) ?_
  rw [Category.id_comp, Category.comp_id, ← TL.projection_stableStrands (A ^ 2)
      (hδ.trans (neg_qInt_sq_two A)), ← hb]
  exact TL.sh_projection_mul_forkPath (hδ.trans (neg_qInt_sq_two A))
    (fun d h0 hd => qInt_sq_ne_zero hA (by omega) h0 (by omega)) x.colours_zero
    (fun s hs => x.truncatedCG_colours hs) (by omega)

end Canon.BHMVPlanar

end
