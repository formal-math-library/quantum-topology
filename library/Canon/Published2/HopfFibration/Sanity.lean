/-
Tests for the fibres of the Hopf fibration.
-/
import Canon.Published2.HopfFibration
import Canon.Published2.HopfLink.Sphere

/-!
# Tests for the fibres of the Hopf fibration

* The fibre through a point `(z, w)` with `z = A w` is the great circle of all these points.
* The fibres through `(1, 0)` and `(0, 1)` are the two components of the Hopf link.
-/

namespace Published2.HopfFibration.Sanity

open Metric
open scoped Manifold

/-- The first complex coordinate of a point of the sphere. -/
def fst (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ := ⟨x.1 0, x.1 1⟩

/-- The second complex coordinate of a point of the sphere. -/
def snd (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ := ⟨x.1 2, x.1 3⟩

/-- Value. The coordinates of the points of the fibre. -/
theorem fst_fibre (x) (t : ℝ) : fst (fibre x 0 t) = Complex.exp (t * Complex.I) * fst x := by
  have h : fst (fibre x 0 t) = ⟨Real.cos t * x.1 0 + Real.sin t * -x.1 1,
    Real.cos t * x.1 1 + Real.sin t * x.1 0⟩ := rfl
  rw [h]
  apply Complex.ext <;> simp [fst, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  all_goals ring

theorem snd_fibre (x) (t : ℝ) : snd (fibre x 0 t) = Complex.exp (t * Complex.I) * snd x := by
  have h : snd (fibre x 0 t) = ⟨Real.cos t * x.1 2 + Real.sin t * -x.1 3,
    Real.cos t * x.1 3 + Real.sin t * x.1 2⟩ := rfl
  rw [h]
  apply Complex.ext <;> simp [snd, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  all_goals ring

theorem ext' {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h1 : fst x = fst y)
    (h2 : snd x = snd y) : x = y := by
  have h (a b c d : ℝ) (h : (⟨a, b⟩ : ℂ) = ⟨c, d⟩) : a = c ∧ b = d := by simpa using h
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [(h _ _ _ _ h1).1, (h _ _ _ _ h1).2, (h _ _ _ _ h2).1, (h _ _ _ _ h2).2]

theorem norm_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ‖fst x‖ ^ 2 + ‖snd x‖ ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x.1
  rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_four] at h
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [fst, snd, Complex.normSq_mk]
  linarith

/-- Value. The fibre through a point goes through it. -/
theorem fibre_zero (x) : fibre x 0 0 = x :=
  ext' (by simp [fst_fibre]) (by simp [snd_fibre])

/-- Example. The fibre through a point with `z = A w` is the great circle `z = A w`. -/
theorem range_fibre {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {A : ℂ}
    (hx : (⟨x.1 0, x.1 1⟩ : ℂ) = A * ⟨x.1 2, x.1 3⟩) :
    Set.range (fibre x 0) = {y | (⟨y.1 0, y.1 1⟩ : ℂ) = A * ⟨y.1 2, y.1 3⟩} := by
  change fst x = A * snd x at hx
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨t, rfl⟩
    change fst _ = A * snd _
    rw [fst_fibre, snd_fibre, hx]
    ring
  · have h (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hz : fst z = A * snd z) :
        (‖A‖ ^ 2 + 1) * ‖snd z‖ ^ 2 = 1 := by
      have h := norm_sq z
      rw [hz, norm_mul] at h
      linear_combination h
    have h0 : snd x ≠ 0 := fun h0 => by simpa [h0] using h x hx
    have hn : ‖snd y / snd x‖ = 1 := by
      rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h0), ← sq_eq_sq₀ (norm_nonneg _)
        (norm_nonneg _)]
      exact mul_left_cancel₀ (by positivity) ((h y hy).trans (h x hx).symm)
    obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff _).1 hn
    have h2 : snd (fibre x 0 t) = snd y := by rw [snd_fibre, ht, div_mul_cancel₀ _ h0]
    refine ⟨t, ext' ?_ h2⟩
    rw [fst_fibre, hx, mul_left_comm, ← snd_fibre, h2]
    exact Eq.symm hy

/-- Example. The fibres through `(1, 0)` and `(0, 1)` are the components of the Hopf link. -/
theorem fibre_eq_sphereLink (i : Fin 2) (t : ℝ) :
    fibre (HopfLink.sphereLink i 0) 0 t = HopfLink.sphereLink i t := by
  refine ext' ?_ ?_
  · rw [fst_fibre]
    fin_cases i <;> apply Complex.ext <;>
      simp [fst, HopfLink.sphereLink, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · rw [snd_fibre]
    fin_cases i <;> apply Complex.ext <;>
      simp [snd, HopfLink.sphereLink, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end Published2.HopfFibration.Sanity
