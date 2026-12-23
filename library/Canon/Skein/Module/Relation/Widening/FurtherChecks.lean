import Canon.Skein.Module.Relation


noncomputable section

open Set
open scoped Manifold ContDiff

namespace SkeinRelation.FurtherChecks

section General

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

theorem le_iInf_sup_smul_top (I : Ideal R) (N : Submodule R V) :
    N ≤ ⨅ n : ℕ, N ⊔ (I ^ n) • (⊤ : Submodule R V) :=
  le_iInf fun _ => le_sup_left

theorem iInf_sup_smul_top_closed (I : Ideal R) (N : Submodule R V) :
    ⨅ n : ℕ, (⨅ m : ℕ, N ⊔ (I ^ m) • (⊤ : Submodule R V)) ⊔ (I ^ n) • (⊤ : Submodule R V) =
      ⨅ m : ℕ, N ⊔ (I ^ m) • (⊤ : Submodule R V) := by
  refine le_antisymm (le_iInf fun n => ?_) (le_iInf fun _ => le_sup_left)
  exact le_trans (iInf_le _ n) (sup_le (iInf_le _ n) le_sup_right)

theorem iInf_sup_smul_top_le (I : Ideal R) {N P : Submodule R V} (hNP : N ≤ P)
    (hP : ⨅ n : ℕ, P ⊔ (I ^ n) • (⊤ : Submodule R V) = P) :
    ⨅ n : ℕ, N ⊔ (I ^ n) • (⊤ : Submodule R V) ≤ P := by
  refine le_trans ?_ hP.le
  exact iInf_mono fun n => sup_le_sup_right hNP _

theorem iInf_sup_smul_top_le_iff (I : Ideal R) {N P : Submodule R V}
    (hP : ⨅ n : ℕ, P ⊔ (I ^ n) • (⊤ : Submodule R V) = P) :
    ⨅ n : ℕ, N ⊔ (I ^ n) • (⊤ : Submodule R V) ≤ P ↔ N ≤ P :=
  ⟨fun h => le_trans (le_iInf_sup_smul_top I N) h, fun h => iInf_sup_smul_top_le I h hP⟩

end General

theorem seriesT_coeff_eq (n : ℕ) :
    (Kauffman.seriesT : HahnSeries ℕ ℂ).coeff n = (1 / 4 : ℂ) ^ n / (n.factorial : ℂ) := by
  change (HahnSeries.toPowerSeries.symm
    (PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ))).coeff n = _
  simp [HahnSeries.coeff_toPowerSeries_symm, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    div_eq_mul_inv]

theorem seriesT_inv_coeff_eq (n : ℕ) :
    ((Kauffman.seriesT⁻¹ : (HahnSeries ℕ ℂ)ˣ) : HahnSeries ℕ ℂ).coeff n =
      (-1 / 4 : ℂ) ^ n / (n.factorial : ℂ) := by
  change (HahnSeries.toPowerSeries.symm
    (PowerSeries.rescale (-1 / 4 : ℂ) (PowerSeries.exp ℂ))).coeff n = _
  simp [HahnSeries.coeff_toPowerSeries_symm, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    div_eq_mul_inv]

theorem seriesT_sq_coeff_eq (n : ℕ) :
    ((Kauffman.seriesT ^ 2 : (HahnSeries ℕ ℂ)ˣ) : HahnSeries ℕ ℂ).coeff n =
      (1 / 2 : ℂ) ^ n / (n.factorial : ℂ) := by
  rw [Units.val_pow_eq_pow_val]
  change ((HahnSeries.toPowerSeries.symm
    (PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ))) ^ 2).coeff n = _
  rw [sq, ← map_mul, PowerSeries.exp_mul_exp_eq_exp_add,
    show (1 / 4 : ℂ) + 1 / 4 = 1 / 2 by norm_num]
  simp [HahnSeries.coeff_toPowerSeries_symm, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    div_eq_mul_inv]

end SkeinRelation.FurtherChecks
