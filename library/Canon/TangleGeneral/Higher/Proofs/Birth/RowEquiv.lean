import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coordinates by the rows at a birth

When a form is negative on a subspace of dimension `p + 1` off a kernel line and positive on the
nonzero vectors whose rows up to `p` vanish, the rows up to `p` extend to coordinates: with the
first `p` the form is negative, with those after `p` it is positive, and the line rises along `p`.

## Main results

* `TangleGeneral.Higher.exists_rowEquiv`: the coordinates.
-/

open Module

noncomputable section

namespace TangleGeneral.Higher

variable {n : ℕ}

/-- **Coordinates by the rows**: negative before the axis, positive after it, with a kernel vector
rising by one along it. -/
theorem exists_rowEquiv (H : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ) {p : Fin (n + 1)}
    (R : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) {N : Submodule ℝ (Fin (n + 1) → ℝ)}
    (hN : finrank ℝ N = (p : ℕ) + 1) {u₀ : Fin (n + 1) → ℝ} (hRu₀ : R u₀ p = 1)
    (hneg : ∀ u ∈ N, (∀ t : ℝ, u ≠ t • u₀) → H u u < 0)
    (hpos : ∀ u, u ≠ 0 → (∀ i, i ≤ p → R u i = 0) → 0 < H u u) :
    ∃ e : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ),
      (∀ i, i ≤ p → ∀ u, R u i = e u i) ∧
      (∀ v, v ≠ 0 → (∀ i, p ≤ i → v i = 0) → H (e.symm v) (e.symm v) < 0) ∧
      (∀ v, v ≠ 0 → (∀ i, i ≤ p → v i = 0) → 0 < H (e.symm v) (e.symm v)) ∧ e u₀ p = 1 := by
  have hinj : ∀ u ∈ N, (∀ i, i ≤ p → R u i = 0) → u = 0 := fun u hu hr ↦ by
    by_contra hne
    by_cases ht : ∃ t : ℝ, u = t • u₀
    · obtain ⟨t, rfl⟩ := ht
      have := hr p le_rfl
      simp [hRu₀] at this
      exact hne (by simp [this])
    · exact (hneg u hu (not_exists.1 ht)).not_ge (hpos u hne hr).le
  have hle : (p : ℕ) + 1 ≤ n + 1 := p.isLt
  have hq : finrank ℝ ((Fin (n + 1) → ℝ) ⧸ N) = n - p := by
    have := N.finrank_quotient_add_finrank
    rw [hN, finrank_fin_fun] at this
    omega
  let eQ := LinearEquiv.ofFinrankEq ((Fin (n + 1) → ℝ) ⧸ N) (Fin (n - (p : ℕ)) → ℝ)
    (hq.trans (finrank_fin_fun ℝ).symm)
  let f : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ := LinearMap.pi fun i ↦
    if hi : p < i then
      (LinearMap.proj (⟨(i : ℕ) - p - 1, by omega⟩ : Fin (n - (p : ℕ)))).comp
        (eQ.toLinearMap.comp N.mkQ)
    else (LinearMap.proj i).comp R
  have hfle : ∀ i, i ≤ p → ∀ u, f u i = R u i := fun i hi u ↦ by simp [f, hi.not_gt]
  have hfN : ∀ u, (∀ i, p < i → f u i = 0) → u ∈ N := fun u hu ↦ by
    refine (Submodule.Quotient.mk_eq_zero N).1 (eQ.map_eq_zero_iff.1 (funext fun a ↦ ?_))
    have hlt : p < (⟨(p : ℕ) + 1 + a, by omega⟩ : Fin (n + 1)) := by simp [Fin.lt_def]; omega
    have := hu _ hlt
    simp only [f, LinearMap.pi_apply, dif_pos hlt] at this
    simpa [show (p : ℕ) + 1 + a - p - 1 = a by omega] using this
  have hfinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun u hu ↦
    hinj u (hfN u fun i _ ↦ by simp [hu]) fun i hi ↦ by rw [← hfle i hi, hu]; rfl
  let e := (LinearEquiv.ofBijective f
    ⟨hfinj, LinearMap.injective_iff_surjective.1 hfinj⟩).toContinuousLinearEquiv
  have he : ∀ u, e u = f u := fun _ ↦ rfl
  refine ⟨e, fun i hi u ↦ by rw [he, hfle i hi], fun v hv hz ↦ ?_, fun v hv hz ↦ ?_,
    by rw [he, hfle p le_rfl, hRu₀]⟩
  · have hf : ∀ i, f (e.symm v) i = v i := fun i ↦ by rw [← he, e.apply_symm_apply]
    refine hneg _ (hfN _ fun i hi ↦ (hf i).trans (hz i hi.le)) fun t ht ↦ hv ?_
    have hp := (hf p).trans (hz p le_rfl)
    rw [ht, hfle p le_rfl, map_smul, Pi.smul_apply, hRu₀, smul_eq_mul, mul_one] at hp
    rw [← e.apply_symm_apply v, ht, hp, zero_smul, map_zero]
  · refine hpos _ (fun h0 ↦ hv (by rw [← e.apply_symm_apply v, h0, map_zero])) fun i hi ↦ ?_
    rw [← hfle i hi, ← he, e.apply_symm_apply, hz i hi]

end TangleGeneral.Higher
