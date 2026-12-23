/-
The Hopf construction for maps of spheres.
-/
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The Hopf construction

A map `S^m × S^n → S^r` gives a map `S^{m+n+1} → S^{r+1}`: the source is the join of `S^m` and
`S^n`, the target the suspension of `S^r`, and at each height the given map is applied to the two
directions.

## Main definition

* `Published3.hopfConstruction φ`: the map of spheres built from `φ`.
-/

open Metric

namespace Published3

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Classical in
/-- The *radial extension* `(x, y) ↦ ‖x‖ ‖y‖ φ(x / ‖x‖, y / ‖y‖)` of a map `φ` of unit spheres to
all pairs of vectors; it is zero where `x` or `y` vanishes. -/
noncomputable def radialExtension
    (φ : C(sphere (0 : E) 1 × sphere (0 : F) 1, sphere (0 : G) 1)) (x : E) (y : F) : G :=
  if h : x ≠ 0 ∧ y ≠ 0 then
    (‖x‖ * ‖y‖) • (φ (⟨NormedSpace.normalize x, by simpa using h.1⟩,
      ⟨NormedSpace.normalize y, by simpa using h.2⟩) : G)
  else 0

variable (φ : C(sphere (0 : E) 1 × sphere (0 : F) 1, sphere (0 : G) 1))

/-- The norm of the radial extension is the product of the norms. -/
theorem norm_radialExtension (x : E) (y : F) : ‖radialExtension φ x y‖ = ‖x‖ * ‖y‖ := by
  unfold radialExtension
  split_ifs with h
  · simp [norm_smul]
  · rw [norm_zero, zero_eq_mul, norm_eq_zero, norm_eq_zero]
    exact or_iff_not_imp_left.2 fun hx => not_not.1 fun hy => h ⟨hx, hy⟩

/-- The radial extension is continuous. -/
theorem continuous_radialExtension :
    Continuous fun p : E × F => radialExtension φ p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
  · have hU : IsOpen {p : E × F | p.1 ≠ 0 ∧ p.2 ≠ 0} :=
      (isOpen_ne_fun continuous_fst continuous_const).inter
        (isOpen_ne_fun continuous_snd continuous_const)
    refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_) (hU.mem_nhds hp)
    have h : ({p : E × F | p.1 ≠ 0 ∧ p.2 ≠ 0}.domRestrict fun p => radialExtension φ p.1 p.2) =
        fun u => (‖u.1.1‖ * ‖u.1.2‖) • (φ (⟨NormedSpace.normalize u.1.1, by simpa using u.2.1⟩,
          ⟨NormedSpace.normalize u.1.2, by simpa using u.2.2⟩) : G) :=
      funext fun u => dif_pos u.2
    rw [h]
    unfold NormedSpace.normalize
    have h₁ : Continuous fun u : {p : E × F | p.1 ≠ 0 ∧ p.2 ≠ 0} => ‖u.1.1‖⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun u => norm_ne_zero_iff.2 u.2.1
    have h₂ : Continuous fun u : {p : E × F | p.1 ≠ 0 ∧ p.2 ≠ 0} => ‖u.1.2‖⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun u => norm_ne_zero_iff.2 u.2.2
    fun_prop
  · have h0 : ‖p.1‖ * ‖p.2‖ = 0 := by
      rw [← norm_radialExtension φ, radialExtension, dif_neg hp, norm_zero]
    rw [ContinuousAt, radialExtension, dif_neg hp, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_radialExtension]
    rw [← h0]
    exact (continuous_fst.norm.mul continuous_snd.norm).continuousAt

/-- The *Hopf construction* on a continuous map `φ : S(E) × S(F) → S(G)` of unit spheres: the
continuous map `S(E ⊕ F) → S(G ⊕ ℝ)` given by
`(x, y) ↦ (2 ‖x‖ ‖y‖ φ(x / ‖x‖, y / ‖y‖), ‖y‖² - ‖x‖²)`, with first component zero where `x` or `y`
vanishes.

See more: standard notion (H. Hopf, Über die Abbildungen von Sphären auf Sphären niedrigerer Dimension, Fund. Math. 25, 1935)
Convention: the last coordinate is `‖y‖² - ‖x‖²`, so that the sphere of the `x` goes to the pole `(0, -1)` and the sphere of the `y` to the pole `(0, 1)`; other authors exchange the two poles. -/
noncomputable def hopfConstruction :
    C(sphere (0 : WithLp 2 (E × F)) 1, sphere (0 : WithLp 2 (G × ℝ)) 1) where
  toFun p := ⟨WithLp.toLp 2
      ((2 : ℝ) • radialExtension φ p.1.fst p.1.snd, ‖p.1.snd‖ ^ 2 - ‖p.1.fst‖ ^ 2), by
    have hp : ‖p.1.fst‖ ^ 2 + ‖p.1.snd‖ ^ 2 = 1 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, norm_eq_of_mem_sphere p, one_pow]
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, norm_radialExtension, Real.norm_eq_abs,
      sq_abs, mul_pow]
    linear_combination (‖p.1.fst‖ ^ 2 + ‖p.1.snd‖ ^ 2 + 1) * hp⟩
  continuous_toFun := by
    have h : Continuous fun p : sphere (0 : WithLp 2 (E × F)) 1 => (p.1.fst, p.1.snd) := by
      fun_prop
    exact ((WithLp.prod_continuous_toLp 2 _ _).comp
      ((((continuous_radialExtension φ).comp h).const_smul _).prodMk (by fun_prop))).subtype_mk _

end Published3
