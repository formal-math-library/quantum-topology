import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.UpperMove

/-!
# The middle of a petal behind a handle

The legs before the middle of a petal behind a handle are those of the handle and the bundles up
to the left one of that petal.

## Main results

* `Canon.BHMVPlanar.sum_Iio_cons_add`
-/

noncomputable section

open Canon.StrandShift (rowOffset bundleEnd)

namespace Canon.BHMVPlanar

/-- The middle of the petal behind a handle, counted in bundles. -/
theorem sum_Iio_cons_add {g : ℕ} (h : ℕ) (a : Fin g → ℕ) (i : Fin g) :
    ∑ m ∈ Finset.Iio i.succ, 2 * (Fin.cons h a : Fin (g + 1) → ℕ) m +
      (Fin.cons h a : Fin (g + 1) → ℕ) i.succ = h + h + bundleEnd a (2 * i + 1) := by
  rw [StrandShift.bundleEnd_two_mul_add_one a i, Fin.cons_succ, rowOffset,
    show Finset.Iio i.succ = Finset.univ.filter (· < i.succ) by ext; simp]
  simp [Finset.sum_filter, Fin.sum_univ_succ, Fin.succ_lt_succ_iff, two_mul]
  omega

end Canon.BHMVPlanar

end
