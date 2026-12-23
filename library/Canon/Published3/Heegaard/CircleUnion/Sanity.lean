import Canon.Published3.Heegaard.CircleUnion
import Canon.FloerAnalysis.Domain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for the union of the circles of one family

The examples are on the torus. One circle does not separate it, so a diagram with this lower circle
has one basepoint; two parallel circles cut it into pieces.
-/

namespace Published3.Heegaard

namespace CircleUnionTest

open Set

/-- A point is in the union when it is on one of the circles. -/
theorem mem_circleUnion {ι S : Type*} {γ : ι → Circle → S} {p : S} :
    p ∈ circleUnion γ ↔ ∃ i z, γ i z = p := by
  simp [circleUnion, Manifold3.circleSet]

/-- For a family of curves that are given as sets it is the union used for the domains of a diagram.
-/
theorem curveUnion_range {S : Type*} {d : ℕ} (γ : Fin d → Circle → S) :
    FloerAnalysis.curveUnion (fun i => range (γ i)) = circleUnion γ :=
  rfl

/-- The circles of the torus on which the second coordinate has given values. -/
def parallelCircles {ι : Type*} (w : ι → Circle) (i : ι) (z : Circle) : Circle × Circle :=
  (z, w i)

/-- The circles on which the first coordinate has given values. -/
def crossingCircles {ι : Type*} (w : ι → Circle) (i : ι) (z : Circle) : Circle × Circle :=
  (w i, z)

/-- A meridian and a longitude of the torus have one point in common. -/
theorem inter_circleUnion (a b : Circle) :
    circleUnion (parallelCircles fun _ : Unit => a) ∩
      circleUnion (crossingCircles fun _ : Unit => b) = {(b, a)} := by
  ext ⟨z, w⟩
  simp [mem_circleUnion, parallelCircles, crossingCircles, Prod.ext_iff, eq_comm, and_comm]

/-- The torus cut along one of the circles is connected. -/
theorem isConnected_compl_circleUnion :
    IsConnected (circleUnion (parallelCircles fun _ : Unit => -1))ᶜ := by
  have hpi : Circle.exp Real.pi = -1 := by
    ext
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  have h1 : (circleUnion (parallelCircles fun _ : Unit => -1))ᶜ =
      (fun t : ℝ × ℝ => (Circle.exp t.1, Circle.exp t.2)) '' (univ ×ˢ Ioo (-Real.pi) Real.pi) := by
    ext ⟨z, w⟩
    rw [mem_compl_iff, mem_circleUnion]
    constructor
    · intro h
      refine ⟨(Complex.arg z, Complex.arg w), ⟨mem_univ _, Complex.neg_pi_lt_arg _,
        (Complex.arg_le_pi _).lt_of_ne fun hw => h ⟨(), z, ?_⟩⟩, ?_⟩
      · have h2 := Circle.exp_arg w
        rw [hw, hpi] at h2
        rw [parallelCircles, h2]
      · exact Prod.ext (Circle.exp_arg z) (Circle.exp_arg w)
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, he⟩ ⟨i, z', h⟩
      have h2 : Circle.exp t = Circle.exp Real.pi :=
        ((Prod.ext_iff.1 he).2.trans (Prod.ext_iff.1 h).2.symm).trans hpi.symm
      have h3 := Circle.arg_exp ht.1 ht.2.le
      rw [h2, Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at h3
      exact ht.2.ne' h3
  rw [h1]
  exact (isConnected_univ.prod (isConnected_Ioo (by linarith [Real.pi_pos]))).image _
    (by fun_prop)

/-- The torus cut along two parallel circles is not connected. -/
theorem not_isPreconnected_compl_circleUnion :
    ¬ IsPreconnected (circleUnion (parallelCircles ![1, -1]))ᶜ := by
  intro h
  have hmem : ∀ p : Circle × Circle, p ∈ circleUnion (parallelCircles ![1, -1]) ↔
      (p.2 : ℂ).im = 0 := by
    rintro ⟨z, w⟩
    rw [mem_circleUnion]
    constructor
    · rintro ⟨i, z', h⟩
      rw [← h]
      fin_cases i <;> simp [parallelCircles]
    · intro (hw : (w : ℂ).im = 0)
      have h1 := Circle.normSq_coe w
      rw [Complex.normSq_apply, hw, mul_zero, add_zero] at h1
      rcases mul_self_eq_one_iff.1 h1 with h2 | h2
      · exact ⟨0, z, Prod.ext rfl (Circle.ext (Complex.ext (by simp [h2, parallelCircles])
          (by simp [hw, parallelCircles])))⟩
      · exact ⟨1, z, Prod.ext rfl (Circle.ext (Complex.ext (by simp [h2, parallelCircles])
          (by simp [hw, parallelCircles])))⟩
  have hsin : ∀ t : ℝ, Real.sin t ≠ 0 → Real.sin t ∈
      (fun p : Circle × Circle => (p.2 : ℂ).im) '' (circleUnion (parallelCircles ![1, -1]))ᶜ := by
    intro t ht
    have h1 : (Circle.exp t : ℂ).im = Real.sin t := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact ⟨(1, Circle.exp t), fun h2 => ht (h1 ▸ (hmem _).1 h2), h1⟩
  have h1 := (h.image (fun p : Circle × Circle => (p.2 : ℂ).im) (by fun_prop)).ordConnected.out
    (hsin (-(Real.pi / 2)) (by simp)) (hsin (Real.pi / 2) (by simp))
  obtain ⟨p, hp, hp'⟩ := h1 (show (0 : ℝ) ∈ Icc _ _ by simp)
  exact hp ((hmem p).2 hp')

end CircleUnionTest

end Published3.Heegaard
