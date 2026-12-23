import Canon.Lemmas.SmallIndexSubfactors.GroupModel.KernelMatrices
import Canon.Subfactor.Witnesses.JonesTowerAmplification

/-!
# The points of the kernel tower

The data of the kernel tower that the group model of a group–subgroup subfactor uses: the first
two levels are the scalars and the span of the diagonal matrix units `siteUnit 0 x x`, which a
group acting on `Fin n` permutes, and the trace tensored with a strictly positive functional is
strictly positive on every amplified level.

## Main results

* `SmallIndexSubfactors.exists_eq_sum_point`, `SmallIndexSubfactors.card_smul_sum_point`
* `SmallIndexSubfactors.exists_pos_ampTr_kernelLevel`
-/

open scoped TensorProduct
open TensorTower Subfactor.JonesAmplification

namespace SmallIndexSubfactors

variable {n : ℕ}

/-- The level `0` consists of the scalars. -/
theorem kernelLevel_zero : kernelLevel n 0 = ⊥ := by
  rw [← Nat.mul_zero 2, kernelLevel_two_mul, level_zero]

/-- The diagonal matrix units of the first site lie in the level `1`. -/
theorem point_mem_kernelLevel_one (x : Fin n) : siteUnit 0 x x ∈ kernelLevel n 1 :=
  siteUnit_diag_mem 0 x

/-- The level `1` is the span of the diagonal matrix units of the first site. -/
theorem exists_eq_sum_point {z : TensorTower n} (hz : z ∈ kernelLevel n 1) :
    ∃ c : Fin n → ℂ, z = ∑ x, c x • siteUnit 0 x x := by
  obtain ⟨y, hy, rfl⟩ := exists_eq_sum_mul_diag (l := 0) hz
  simp only [level_zero, StarSubalgebra.mem_bot] at hy
  choose c hc using hy
  exact ⟨c, by simp [← hc, Algebra.smul_def]⟩

/-- The points are orthogonal idempotents. -/
theorem point_mul_point (x y : Fin n) :
    siteUnit (n := n) 0 x x * siteUnit 0 y y = if x = y then siteUnit 0 x x else 0 := by
  rw [siteUnit_mul_siteUnit]
  rcases eq_or_ne x y with rfl | h
  · rfl
  · rw [if_neg h, if_neg h]

/-- No point vanishes. -/
theorem point_ne_zero (x : Fin n) : siteUnit (n := n) 0 x x ≠ 0 := by
  have : NeZero n := ⟨fun h => Fin.elim0 (h ▸ x)⟩
  intro h
  have h1 := tr_siteUnit_mul (T := ∅) (Finset.notMem_empty 0) x x (one_mem (loc n ∅))
  rw [h, zero_mul, map_zero, if_pos rfl, TensorTower.tr_one, mul_one] at h1
  exact inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n)) h1.symm

/-- The points are self-adjoint. -/
theorem star_point (x : Fin n) : star (siteUnit (n := n) 0 x x) = siteUnit 0 x x :=
  star_siteUnit 0 x x

/-- The points give a dual basis of the first Jones projection: `n ∑ x, d x e₁ d x = 1`. -/
theorem card_smul_sum_point [NeZero n] :
    (Fintype.card (Fin n) : ℂ) •
      ∑ x, siteUnit (n := n) 0 x x * kernelJones n 1 * siteUnit 0 x x = 1 := by
  have h : ∀ x : Fin n, siteUnit 0 x x * kernelJones n 1 * siteUnit 0 x x =
      (n : ℂ)⁻¹ • siteUnit 0 x x := fun x => by
    rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, kernelJones_odd]
    simp [meanProj, Finset.mul_sum, Finset.sum_mul, siteUnit_mul_siteUnit]
  rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.smul_sum, sum_siteUnit_diag, smul_smul,
    Fintype.card_fin, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), one_smul]

variable {G : Type*} [Group G] [MulAction G (Fin n)]

/-- A group acting on `Fin n` permutes the points. -/
theorem permAut_point (g : G) (x : Fin n) :
    permAut.comp (MulAction.toPermHom G (Fin n)) g (siteUnit 0 x x) =
      siteUnit 0 (g • x) (g • x) :=
  permAut_siteUnit _ 0 x x

/-- A group acting on `Fin n` preserves the levels. -/
theorem permAut_comp_mem_kernelLevel (g : G) (k : ℕ) {x : TensorTower n}
    (hx : x ∈ kernelLevel n k) :
    permAut.comp (MulAction.toPermHom G (Fin n)) g x ∈ kernelLevel n k :=
  permAut_mem_kernelLevel _ k hx

/-- A group acting on `Fin n` fixes the Jones projections. -/
theorem permAut_comp_kernelJones (g : G) (k : ℕ) :
    permAut.comp (MulAction.toPermHom G (Fin n)) g (kernelJones n k) = kernelJones n k :=
  permAut_kernelJones _ k

/-- A group acting on `Fin n` preserves the trace. -/
theorem tr_permAut_comp [NeZero n] (g : G) (x : TensorTower n) :
    tr (permAut.comp (MulAction.toPermHom G (Fin n)) g x) = tr x :=
  tr_permAut _ x

/-- Each level lies in the local algebra of finitely many sites. -/
theorem kernelLevel_le_level (k : ℕ) : kernelLevel n k ≤ level n (k / 2 + 1) := by
  rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · rw [kernelLevel_two_mul, Nat.mul_div_cancel_left l two_pos]
    exact level_mono l
  · rw [show (2 * l + 1) / 2 = l by omega]
    exact fun x hx => (mem_kernelLevel_odd.1 hx).1

/-- **Positivity.** For a strictly positive functional `φ` on a star-algebra `R`, the product of
the trace and `φ` is strictly positive on each amplified level. -/
theorem exists_pos_ampTr_kernelLevel [NeZero n] {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [StarModule ℂ R] {φ : R →ₗ[ℂ] ℂ}
    (hφ : ∀ a : R, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r) (k : ℕ)
    {x : TensorTower n ⊗[ℂ] R} (hx : x ∈ ampLevel R (kernelLevel n k)) (hx0 : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ampTr TensorTower.tr φ (star x * x) = r :=
  exists_pos_ampTr_star_mul_self_of_mem_loc hφ (ampLevel_mono (kernelLevel_le_level k) hx) hx0

end SmallIndexSubfactors
