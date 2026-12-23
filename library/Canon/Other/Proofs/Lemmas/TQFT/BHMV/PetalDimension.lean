import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalBound
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Finiteness
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalProbes
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalVector

/-!
# The dimension of the space of a surface is at least the number of colourings of petals

When `A ^ 4` and `A ^ 2` are primitive roots of orders `r ≥ 3` and `s`, nets of petals coloured
below `m`, where `m < r` and `2 m < s`, in the standard handlebody of genus `g`, tested by the
nets above it through the band, give at least as many independent vectors of its state space as the
multiplicities of the vacuum in the rows at level `r - 2` add up to. This covers the even colours
at odd orders and all colours at orders divisible by `4`.

## Main results

* `Canon.BHMVPlanar.exists_petalPairing`: the nets above pair the vectors of petals through the
  bands;
* `Canon.BHMVPlanar.sum_petalMultiplicity_le_finrank`
-/

noncomputable section

open Set Function Polynomial CategoryTheory Module
open Canon.PlanarMatching (petalSize)
open Canon.Skein.Encircling (loopEigen rootPoly rootPoly_dvd)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

/-- When `A ^ 2` is a primitive root of order above `N + 2`, the loop value is not the value of a
loop round a positive number of strands up to `N`. -/
lemma eval_prod_loopEigen_ne_zero {A : ℂˣ} {s N : ℕ} (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) s)
    (hN : N + 2 < s) :
    (∏ k ∈ Finset.Icc 1 N, (X - C (loopEigen A k))).eval
      (-((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) ≠ 0 := by
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [eval_sub, eval_X, eval_C, loopEigen]
  intro h
  set a := (A : ℂ) ^ (2 * k + 2) with ha
  set b := (A : ℂ) ^ 2 with hb
  have ha0 : a ≠ 0 := pow_ne_zero _ A.ne_zero
  have hb0 : b ≠ 0 := pow_ne_zero _ A.ne_zero
  have h' : a + a⁻¹ = b + b⁻¹ := by
    simp only [Units.val_inv_eq_inv_val, inv_pow, ← ha, ← hb] at h
    linear_combination h
  rcases mul_eq_zero.1 (show (a - b) * (a * b - 1) = 0 by
    field_simp at h'
    linear_combination h') with h1 | h1
  · refine hA.pow_ne_one_of_pos_of_lt (show k ≠ 0 by omega) (by omega) ?_
    rw [sub_eq_zero, ha, pow_add, pow_mul] at h1
    exact mul_right_cancel₀ hb0 (h1.trans (one_mul _).symm)
  · refine hA.pow_ne_one_of_pos_of_lt (show k + 2 ≠ 0 by omega) (by omega) ?_
    rw [sub_eq_zero, ha, pow_add, pow_mul] at h1
    rw [pow_succ, pow_succ, h1]

/-- When `A ^ 4` is a primitive root of order `r`, the Gram matrices of rows of fewer than
`2 (r - 1)` points are invertible at the loop value. -/
lemma isUnit_det_gramMatrix_of_pow_four {A : ℂˣ} {r n : ℕ} (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) r) (hn : n < 2 * (r - 1)) :
    IsUnit (TL.gramMatrix (-((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) n).det :=
  TL.isUnit_det_gramMatrix_of_isPrimitiveRoot_sq (q := -A ^ 2) hr
    (by push_cast; rwa [neg_sq, ← pow_mul])
    (by simp [inv_pow]; ring) hn

/-- The nets above the handlebody, tested on the vectors of petals, give the closure trace
through the bands. -/
theorem exists_petalPairing {g r s m : ℕ} (hr : 3 ≤ r) (hmr : m < r) (hms : 2 * m < s) {A : ℂˣ}
    (hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) r) (hA2 : IsPrimitiveRoot ((A : ℂ) ^ 2) s) {δ : ℂ}
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) :
    ∃ φ : ∀ b : Fin g → Fin m, (TLCat.of δ (petalSize fun j => (b j : ℕ)) ⟶ TLCat.of δ 0) →ₗ[ℂ]
        Dual ℂ (bhmvStateSpace ℂ A [g]),
      ∀ (a b : Fin g → Fin m) x y,
        φ b y (Submodule.mkQ _ (petalVector A δ (fun j => (a j : ℕ)) x)) =
          TL.closureTrace
            (x ≫ TL.petalBand δ (fun j => (a j : ℕ)) (fun j => (b j : ℕ)) ≫ y) := by
  classical
  set q : ℂ[X] := ∏ k ∈ Finset.Icc 1 (2 * m - 2), (X - C (loopEigen A k))
  have hrs : r ∣ s := hA4.dvd_of_pow_eq_one _ (by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← pow_mul, mul_comm, pow_mul, hA2.pow_eq_one,
      one_pow])
  have hs : 3 ≤ s := hr.trans (Nat.le_of_dvd (Nat.zero_lt_of_lt hms) hrs)
  have hq0 : q.eval δ ^ g ≠ 0 := pow_ne_zero _ (hδ ▸ eval_prod_loopEigen_ne_zero hA2 (by omega))
  choose G hG using fun j : Fin g => exists_petalBox_chart (four_le_netHeight g) (petalCentre j)
  choose F hF using fun (b : Fin g → Fin m) (E : PlanarMatching 0 (petalSize fun j => (b j : ℕ))) =>
    exists_outerProbe G hG q (fun n hn => rootPoly_dvd A hn) hδ
      (fun n hn => hδ ▸ isUnit_det_gramMatrix_of_pow_four (by omega) hA4 (by omega))
      (fun j => (b j : ℕ)) E
  refine ⟨fun b => (TL.basis δ _ 0).constr ℂ fun E => (q.eval δ ^ g)⁻¹ • F b E.reflect,
    fun a b x y => ?_⟩
  rw [← (TL.basis δ 0 _).sum_repr x, ← (TL.basis δ _ 0).sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, Basis.constr_basis, LinearMap.smul_apply,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  simp only [TL.basis_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun D _ => ?_
  obtain ⟨L, hL⟩ := exists_link_petalNet (fun j => (a j : ℕ)) D
  rw [petalVector_diagram hL]
  simp only [smul_eq_mul]
  rw [show Submodule.mkQ _ (SkeinModule.mk _ ℂ A L) = bhmvStateSpace.vector ℂ A L from rfl]
  rw [hF b E.reflect (fun j => (a j : ℕ))
    (fun j => by have := (a j).isLt; have := (b j).isLt; omega) D 0 _ _ (petalProfile_neg_lt _)
    (isPlanarTangle_petalBottom _ D) L (hL.trans (by rw [petalNet_eq])),
    pow_zero, one_mul, PlanarMatching.reflect_reflect]
  field_simp

/-- The state space of the standard handlebody of genus `g` is at least as large as the
multiplicities of the vacuum in the rows of `g` petals add up to. -/
theorem sum_petalMultiplicity_le_finrank {g r s m : ℕ} (hr : 3 ≤ r) (hmr : m < r)
    (hms : 2 * m < s) {A : ℂˣ} (hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) r)
    (hA2 : IsPrimitiveRoot ((A : ℂ) ^ 2) s) :
    ∑ a : Fin g → Fin m, TL.petalMultiplicity (r - 2) (fun j => (a j : ℕ)) 0 ≤
      finrank ℂ (bhmvStateSpace ℂ A [g]) := by
  have hfin : IsOfFinOrder (A : ℂ) :=
    IsOfFinOrder.of_pow (isOfFinOrder_iff_pow_eq_one.2 ⟨r, by omega, hA4.pow_eq_one⟩) four_ne_zero
  have := finite_bhmvStateSpace (Units.isOfFinOrder_val.1 hfin)
    (fun e => hA4.ne_one (by omega) (by rw [← Units.val_pow_eq_pow_val, e, Units.val_one])) [g]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_petalPairing (g := g) hr hmr hms hA4 hA2 hδ
  exact TL.sum_petalMultiplicity_le_finrank_of_isPrimitiveRoot (δ := δ) (q := -A ^ 2) hr hmr
    (by push_cast; rwa [neg_sq, ← pow_mul]) (by rw [hδ]; simp [inv_pow]; ring)
    (fun a => (Submodule.mkQ _).comp (petalVector A δ fun j => (a j : ℕ))) (fun b y => φ b y) hφ

end Canon.BHMVPlanar

end
