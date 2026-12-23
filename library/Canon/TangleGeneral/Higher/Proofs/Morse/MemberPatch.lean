import Canon.TangleGeneral.Higher.Proofs.Morse.Chart
import Canon.TangleGeneral.Higher.Proofs.Morse.Member

/-!
# Coordinates extending a right inverse

A linear map onto the first coordinates with a right inverse reads the first coordinates in some
linear coordinates, along which the first axes are the right inverse.  These are the coordinates of
aligned Morse patches.

## Main results

* `TangleGeneral.Higher.exists_linearEquiv_extend`: the coordinates.
-/

open Function

noncomputable section

namespace TangleGeneral.Higher

/-- Coordinates extending a right inverse of a map to the first coordinates. -/
theorem exists_linearEquiv_extend {N j : ℕ} (hj : j ≤ N)
    (R : (Fin N → ℝ) →ₗ[ℝ] (Fin j → ℝ)) (e : (Fin j → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (he : ∀ x, R (e x) = x) :
    ∃ L : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ), (∀ p, R (L p) = p ∘ Fin.castLE hj) ∧
      ∀ p, (∀ i : Fin N, j ≤ (i : ℕ) → p i = 0) → L p = e (p ∘ Fin.castLE hj) := by
  let res : (Fin N → ℝ) →ₗ[ℝ] (Fin j → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.castLE hj)
  let ext : (Fin j → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    LinearMap.pi fun i => if h : (i : ℕ) < j then LinearMap.proj ⟨i, h⟩ else 0
  have hext : ∀ x, res (ext x) = x := fun x => funext fun a => by
    simp [res, ext, LinearMap.funLeft_apply]
  have hres : Surjective res := fun x => ⟨ext x, hext x⟩
  have hdim : ∀ f : (Fin N → ℝ) →ₗ[ℝ] (Fin j → ℝ), Surjective f →
      Module.finrank ℝ (LinearMap.ker f) = N - j := fun f hf => by
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hf, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    omega
  let K : LinearMap.ker res ≃ₗ[ℝ] LinearMap.ker R := LinearEquiv.ofFinrankEq _ _
    ((hdim res hres).trans (hdim R fun x => ⟨e x, he x⟩).symm)
  let T : (Fin N → ℝ) →ₗ[ℝ] LinearMap.ker res :=
    (LinearMap.id - ext ∘ₗ res).codRestrict _ fun p => by simp [hext]
  let f : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    e ∘ₗ res + (LinearMap.ker R).subtype ∘ₗ K.toLinearMap ∘ₗ T
  have hR : ∀ p, R (f p) = res p := fun p => by
    simp [f, he, LinearMap.mem_ker.1 (K (T p)).2]
  have hf : Injective f := (injective_iff_map_eq_zero f).2 fun p hp => by
    have h0 : res p = 0 := by rw [← hR p, hp, map_zero]
    have hT : T p = 0 := K.injective (Subtype.ext (by simpa [f, h0] using hp))
    simpa [T, h0] using congrArg Subtype.val hT
  refine ⟨LinearEquiv.ofInjectiveEndo f hf, fun p => hR p, fun p hp => ?_⟩
  have hT : T p = 0 := Subtype.ext ?_
  · show f p = _
    simp [f, hT]
    rfl
  · show p - ext (res p) = 0
    refine sub_eq_zero.2 (funext fun i => ?_)
    by_cases h : (i : ℕ) < j
    · simp [res, ext, h, LinearMap.funLeft_apply]
    · simp [ext, h, hp i (not_lt.1 h)]

end TangleGeneral.Higher
