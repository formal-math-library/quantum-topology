/-
Tests for tangencies, multiple points and the degenerations of plane curves with several branches.
-/
import Canon.Published3.PlaneCurve.Cusp
import Canon.Published3.PlaneCurve.Degeneration
import Canon.Lemmas.Links3.PlaneCurve.Contact
import Canon.Lemmas.Links3.PlaneCurve.PolynomialCurve

/-!
# Tests for degenerations of plane curves

* On the line, contact of order one and two in terms of the derivatives of the curve.
* Curves with polynomial coordinates: one with a simple tangency, on which a third branch lies, one
  with an osculation, one with a node, one with a quadruple point, and one for each of the
  degenerations that consist of two events.
* A curve with a cubic coordinate has no quadruple point, and parameters that are repeated do not
  count twice.
* On the line the singular points are the ordinary and the degenerate cusps.
-/

namespace Published3.PlaneCurve
namespace Sanity

open Polynomial
open scoped Manifold ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two branches of a smooth curve on the line have contact of order at least one exactly when
they pass through one point with parallel velocities that do not vanish. -/
theorem hasContact_one_iff {γ : ℝ → F} (hγ : ContDiff ℝ ∞ γ) {s t : ℝ} :
    HasContact 𝓘(ℝ, ℝ) γ 1 s t ↔
      γ s = γ t ∧ deriv γ s ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ deriv γ t = c • deriv γ s :=
  exists_agree_one_iff hγ

/-- Contact of order at least two: the second derivatives agree too, up to the change of the
parameter that makes the velocities agree. -/
theorem hasContact_two_iff {γ : ℝ → F} (hγ : ContDiff ℝ ∞ γ) {s t : ℝ} :
    HasContact 𝓘(ℝ, ℝ) γ 2 s t ↔
      γ s = γ t ∧ deriv γ s ≠ 0 ∧ ∃ c d : ℝ, c ≠ 0 ∧ deriv γ t = c • deriv γ s ∧
        iteratedDeriv 2 γ t = c ^ 2 • iteratedDeriv 2 γ s + d • deriv γ s :=
  exists_agree_two_iff hγ

/-- A curve with polynomial coordinates has a tangency where its second coordinate has two double
zeros at which the first coordinate takes one value. -/
theorem isTangency_polynomialCurve {p q : ℝ[X]} {s t : ℝ} (hst : s ≠ t)
    (hp : p.eval s = p.eval t) (hs : (derivative p).eval s ≠ 0) (ht : (derivative p).eval t ≠ 0)
    (hq : q.eval s = 0 ∧ q.eval t = 0 ∧ (derivative q).eval s = 0 ∧ (derivative q).eval t = 0) :
    IsTangency 𝓘(ℝ, ℝ) (polynomialCurve p q) s t := by
  refine ⟨hst, (hasContact_one_iff (contDiff_polynomialCurve p q)).2 ⟨?_, ?_,
    (derivative p).eval t / (derivative p).eval s, div_ne_zero ht hs, ?_⟩⟩
  · simp [polynomialCurve, hp, hq]
  · simp [deriv_polynomialCurve, polynomialCurve, hs]
  · simp [deriv_polynomialCurve, polynomialCurve, hq, hs]

/-- The curve `(t³ - t, t (t² - 1)²)` has a tangency at the parameters `-1` and `1`. -/
theorem isTangency_example :
    IsTangency 𝓘(ℝ, ℝ) (polynomialCurve (X ^ 3 - X) (X * (X ^ 2 - 1) ^ 2)) (-1) 1 := by
  apply isTangency_polynomialCurve <;> norm_num [derivative_pow]

/-- The tangency of `(t³ - t, t (t² - 1)²)` is no osculation: the two branches curve to different
sides. -/
theorem not_isOsculation_example :
    ¬ IsOsculation 𝓘(ℝ, ℝ) (polynomialCurve (X ^ 3 - X) (X * (X ^ 2 - 1) ^ 2)) (-1) 1 := by
  rintro ⟨-, h⟩
  obtain ⟨-, -, c, d, -, h1, h2⟩ := (hasContact_two_iff (contDiff_polynomialCurve _ _)).1 h
  norm_num [deriv_polynomialCurve, iteratedDeriv_polynomialCurve, polynomialCurve,
    derivative_pow] at h1 h2
  nlinarith

/-- The curve `(t³ - t, (t² - 1)³)` has an osculation at the parameters `-1` and `1`, where both
branches have an inflection. -/
theorem isOsculation_example :
    IsOsculation 𝓘(ℝ, ℝ) (polynomialCurve (X ^ 3 - X) ((X ^ 2 - 1) ^ 3)) (-1) 1 := by
  refine ⟨by norm_num, (hasContact_two_iff (contDiff_polynomialCurve _ _)).2
    ⟨?_, ?_, 1, 6, one_ne_zero, ?_, ?_⟩⟩ <;>
  norm_num [deriv_polynomialCurve, iteratedDeriv_polynomialCurve, polynomialCurve, derivative_pow]

/-- The curve `(t² - 1, t³ - t)` crosses itself at the parameters `-1` and `1` and has no tangency
there. -/
theorem not_isTangency_node :
    ¬ IsTangency 𝓘(ℝ, ℝ) (polynomialCurve (X ^ 2 - 1) (X ^ 3 - X)) (-1) 1 := by
  rintro ⟨-, h⟩
  obtain ⟨-, -, c, -, h1⟩ := (hasContact_one_iff (contDiff_polynomialCurve _ _)).1 h
  norm_num [deriv_polynomialCurve, polynomialCurve, derivative_pow] at h1
  linarith

/-- An osculation is a tangency. -/
theorem isTangency_of_isOsculation {γ : ℝ → F} {s t : ℝ} (h : IsOsculation 𝓘(ℝ, ℝ) γ s t) :
    IsTangency 𝓘(ℝ, ℝ) γ s t := by
  obtain ⟨hst, φ, ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨hst, φ, ψ, h1, h2, h3, h4, h5, h6, h7, h8, fun m hm => h9 m (hm.trans one_le_two)⟩

/-- Tangency is symmetric in the two branches. -/
theorem isTangency_symm {γ : ℝ → F} {s t : ℝ} (h : IsTangency 𝓘(ℝ, ℝ) γ s t) :
    IsTangency 𝓘(ℝ, ℝ) γ t s := by
  obtain ⟨hst, φ, ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨hst.symm, ψ, φ, h2, h1, h4, h3, h6, h5, h8, h7, fun m hm => (h9 m hm).symm⟩

/-- The coordinate lines, as a curve with constant pieces, have no tangency: a branch that stands
still has no tangent line. -/
theorem not_isTangency_const (a : F) (s t : ℝ) : ¬ IsTangency 𝓘(ℝ, ℝ) (fun _ => a) s t := by
  rintro ⟨-, φ, ψ, -, -, -, -, -, -, h, -, -⟩
  exact h (deriv_const (0 : ℝ) a)

/-- Four branches of the curve `(p, t p)`, with `p = t (t - 1) (t - 2) (t - 3)`, pass through the
origin. -/
theorem isQuadruplePoint_example :
    IsQuadruplePoint (polynomialCurve (X * (X - 1) * (X - 2) * (X - 3))
      (X ^ 2 * (X - 1) * (X - 2) * (X - 3))) ![0, 1, 2, 3] := by
  have h : ∀ i, polynomialCurve (X * (X - 1) * (X - 2) * (X - 3))
      (X ^ 2 * (X - 1) * (X - 2) * (X - 3)) ((![0, 1, 2, 3] : Fin 4 → ℝ) i) = 0 := fun i => by
    fin_cases i <;> norm_num [polynomialCurve]
  exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num, fun i j => by rw [h, h]⟩

/-- The curve `(p, t p)`, with `p = t (t - 1) (t - 2)`, has a triple point. -/
theorem isMultiplePoint_three :
    IsMultiplePoint (polynomialCurve (X * (X - 1) * (X - 2)) (X ^ 2 * (X - 1) * (X - 2)))
      ![0, 1, 2] := by
  have h : ∀ i, polynomialCurve (X * (X - 1) * (X - 2)) (X ^ 2 * (X - 1) * (X - 2))
      ((![0, 1, 2] : Fin 3 → ℝ) i) = 0 := fun i => by
    fin_cases i <;> norm_num [polynomialCurve]
  exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num, fun i j => by rw [h, h]⟩

/-- A curve whose first coordinate is a cubic polynomial has no quadruple point. -/
theorem not_isQuadruplePoint_cubic {p : ℝ[X]} (hp : p.natDegree = 3) (q : ℝ[X]) (x : Fin 4 → ℝ) :
    ¬ IsQuadruplePoint (polynomialCurve p q) x := by
  rintro ⟨hx, h⟩
  have hne : p - C (p.eval (x 0)) ≠ 0 := fun h0 => by
    rw [sub_eq_zero.1 h0, natDegree_C] at hp
    exact absurd hp (by norm_num)
  have hsub : (Finset.univ.image x).val ⊆ (p - C (p.eval (x 0))).roots := fun y hy => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 hy)
    rw [mem_roots hne, IsRoot.def, eval_sub, eval_C, sub_eq_zero]
    exact congrArg Prod.fst (h i 0)
  have := (card_le_degree_of_subset_roots hsub).trans (natDegree_sub_C (a := p.eval (x 0))).le
  rw [Finset.card_image_of_injective _ hx, Finset.card_fin, hp] at this
  exact absurd this (by norm_num)

/-- A multiple point keeps its kind when the plane is mapped injectively, and some of its branches
form a multiple point. -/
theorem isMultiplePoint_comp {N F G : Type*} {k m : ℕ} {f : N → F} {x : Fin k → N}
    (h : IsMultiplePoint f x) (Φ : F → G) {σ : Fin m → Fin k} (hσ : Function.Injective σ) :
    IsMultiplePoint (Φ ∘ f) (x ∘ σ) :=
  ⟨h.1.comp hσ, fun i j => congrArg Φ (h.2 (σ i) (σ j))⟩

/-- A point that the curve passes once is no double point. -/
theorem not_isMultiplePoint_repeated {N F : Type*} (f : N → F) (x : N) :
    ¬ IsMultiplePoint f ![x, x] :=
  fun h => absurd (h.1 (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- On the line a smooth curve is singular exactly where its derivative vanishes. -/
theorem isSingularPoint_iff' {γ : ℝ → F} (hγ : ContDiff ℝ ∞ γ) {t : ℝ} :
    IsSingularPoint 𝓘(ℝ, ℝ) γ t ↔ deriv γ t = 0 := by
  rw [IsSingularPoint, contMDiffAt_iff_contDiffAt, mvfderiv_eq_zero_iff]
  exact and_iff_right hγ.contDiffAt

/-- On the line a smooth curve is singular exactly where it has an ordinary or a degenerate
cusp. -/
theorem isSingularPoint_iff {γ : ℝ → F} (hγ : ContDiff ℝ ∞ γ) {t : ℝ} :
    IsSingularPoint 𝓘(ℝ, ℝ) γ t ↔ IsOrdinaryCusp γ t ∨ IsDegenerateCusp γ t := by
  rw [isSingularPoint_iff' hγ, IsOrdinaryCusp, IsDegenerateCusp]
  have := hγ.contDiffAt (x := t)
  tauto

/-- The third branch of `(t³ - t, t (t² - 1)²)`, at the parameter `0`, passes through its point of
tangency. -/
theorem isTangencyOnBranch_example :
    IsTangencyOnBranch 𝓘(ℝ, ℝ) (polynomialCurve (X ^ 3 - X) (X * (X ^ 2 - 1) ^ 2)) ![-1, 1, 0] := by
  have h : ∀ i, polynomialCurve (X ^ 3 - X) (X * (X ^ 2 - 1) ^ 2)
      ((![-1, 1, 0] : Fin 3 → ℝ) i) = 0 := fun i => by
    fin_cases i <;> norm_num [polynomialCurve]
  exact ⟨⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num, fun i j => by rw [h, h]⟩,
    isTangency_example⟩

/-- The triple point of `(p, t p)`, with `p = t (t - 1) (t - 2)`, has no tangent branches. -/
theorem not_isTangencyOnBranch_transverse :
    ¬ IsTangencyOnBranch 𝓘(ℝ, ℝ)
      (polynomialCurve (X * (X - 1) * (X - 2)) (X ^ 2 * (X - 1) * (X - 2))) ![0, 1, 2] := by
  rintro ⟨-, -, h⟩
  obtain ⟨-, -, c, -, h1⟩ := (hasContact_one_iff (contDiff_polynomialCurve _ _)).1 h
  norm_num [deriv_polynomialCurve, polynomialCurve, derivative_pow] at h1

/-- The branch at `0` of `(t³ - t, (t² - 1)³)` misses the point of osculation. -/
theorem not_isTangencyOnBranch_missed :
    ¬ IsTangencyOnBranch 𝓘(ℝ, ℝ) (polynomialCurve (X ^ 3 - X) ((X ^ 2 - 1) ^ 3)) ![-1, 1, 0] := by
  rintro ⟨⟨-, h⟩, -⟩
  have : polynomialCurve (X ^ 3 - X) ((X ^ 2 - 1) ^ 3) (-1) =
    polynomialCurve (X ^ 3 - X) ((X ^ 2 - 1) ^ 3) 0 := h 0 2
  norm_num [polynomialCurve] at this

/-- The curve `(t², t (t² - 1)² (t² - 4)²)` has two tangencies. -/
theorem hasTwoTangencies_example :
    HasTwoTangencies 𝓘(ℝ, ℝ) (polynomialCurve (X ^ 2) (X * (X ^ 2 - 1) ^ 2 * (X ^ 2 - 4) ^ 2))
      ![-1, 1, -2, 2] := by
  have h1 : IsTangency 𝓘(ℝ, ℝ) (polynomialCurve (X ^ 2) (X * (X ^ 2 - 1) ^ 2 * (X ^ 2 - 4) ^ 2))
      (-1) 1 := by apply isTangency_polynomialCurve <;> norm_num [derivative_pow]
  have h2 : IsTangency 𝓘(ℝ, ℝ) (polynomialCurve (X ^ 2) (X * (X ^ 2 - 1) ^ 2 * (X ^ 2 - 4) ^ 2))
      (-2) 2 := by apply isTangency_polynomialCurve <;> norm_num [derivative_pow]
  exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num, h1, h2⟩

/-- One tangency, taken twice, does not make two. -/
theorem not_hasTwoTangencies_repeated (γ : ℝ → F) (s t : ℝ) :
    ¬ HasTwoTangencies 𝓘(ℝ, ℝ) γ ![s, t, t, s] :=
  fun h => absurd (h.1 (a₁ := 0) (a₂ := 3) rfl) (by decide)

/-- The curve `((11 + 9 t) r, (t² - 1)² r)`, with `r = (t - 2) (t - 3) (t - 4)`, has a tangency and
a triple point. -/
theorem hasTangencyAndTriplePoint_example :
    HasTangencyAndTriplePoint 𝓘(ℝ, ℝ) (polynomialCurve ((11 + 9 * X) * ((X - 2) * (X - 3) * (X - 4)))
      ((X ^ 2 - 1) ^ 2 * ((X - 2) * (X - 3) * (X - 4)))) ![-1, 1, 2, 3, 4] := by
  have h1 : IsTangency 𝓘(ℝ, ℝ) (polynomialCurve ((11 + 9 * X) * ((X - 2) * (X - 3) * (X - 4)))
      ((X ^ 2 - 1) ^ 2 * ((X - 2) * (X - 3) * (X - 4)))) (-1) 1 := by
    apply isTangency_polynomialCurve <;> norm_num [derivative_pow]
  have h2 : ∀ i, polynomialCurve ((11 + 9 * X) * ((X - 2) * (X - 3) * (X - 4)))
      ((X ^ 2 - 1) ^ 2 * ((X - 2) * (X - 3) * (X - 4))) ((![2, 3, 4] : Fin 3 → ℝ) i) = 0 :=
    fun i => by fin_cases i <;> norm_num [polynomialCurve]
  have h3 : Function.Injective (![2, 3, 4] : Fin 3 → ℝ) := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num
  exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num, h1, h3,
    fun i j => (h2 i).trans (h2 j).symm⟩

/-- A tangency on a branch is no tangency with a triple point beside it. -/
theorem not_hasTangencyAndTriplePoint_shared (γ : ℝ → F) (s t u : ℝ) :
    ¬ HasTangencyAndTriplePoint 𝓘(ℝ, ℝ) γ ![s, t, s, t, u] :=
  fun h => absurd (h.1 (a₁ := 0) (a₂ := 2) rfl) (by decide)

/-- The curve `(t², t³ (t² - 1)²)` has a cusp and a tangency. -/
theorem hasCuspAndTangency_example :
    HasCuspAndTangency 𝓘(ℝ, ℝ) (polynomialCurve (X ^ 2) (X ^ 3 * (X ^ 2 - 1) ^ 2)) ![0, -1, 1] := by
  have h1 : IsTangency 𝓘(ℝ, ℝ) (polynomialCurve (X ^ 2) (X ^ 3 * (X ^ 2 - 1) ^ 2)) (-1) 1 := by
    apply isTangency_polynomialCurve <;> norm_num [derivative_pow]
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num,
    (isSingularPoint_iff' (contDiff_polynomialCurve _ _)).2 ?_, h1⟩
  norm_num [deriv_polynomialCurve, polynomialCurve, derivative_pow]

/-- The curve `(t³ - t, t (t² - 1)²)` has a tangency and no cusp at the parameter `0`. -/
theorem not_hasCuspAndTangency_regular :
    ¬ HasCuspAndTangency 𝓘(ℝ, ℝ) (polynomialCurve (X ^ 3 - X) (X * (X ^ 2 - 1) ^ 2))
      ![0, -1, 1] := by
  rintro ⟨-, h, -⟩
  have h1 : deriv (polynomialCurve (X ^ 3 - X) (X * (X ^ 2 - 1) ^ 2)) 0 = 0 :=
    (isSingularPoint_iff' (contDiff_polynomialCurve _ _)).1 h
  norm_num [deriv_polynomialCurve, polynomialCurve, derivative_pow] at h1

/-- The curve `((6 + 11 t) r, t² r)`, with `r = (t - 1) (t - 2) (t - 3)`, has a cusp and a triple
point. -/
theorem hasCuspAndTriplePoint_example :
    HasCuspAndTriplePoint 𝓘(ℝ, ℝ) (polynomialCurve ((6 + 11 * X) * ((X - 1) * (X - 2) * (X - 3)))
      (X ^ 2 * ((X - 1) * (X - 2) * (X - 3)))) ![0, 1, 2, 3] := by
  have h2 : ∀ i, polynomialCurve ((6 + 11 * X) * ((X - 1) * (X - 2) * (X - 3)))
      (X ^ 2 * ((X - 1) * (X - 2) * (X - 3))) ((![1, 2, 3] : Fin 3 → ℝ) i) = 0 :=
    fun i => by fin_cases i <;> norm_num [polynomialCurve]
  have h3 : Function.Injective (![1, 2, 3] : Fin 3 → ℝ) := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num,
    (isSingularPoint_iff' (contDiff_polynomialCurve _ _)).2 ?_, h3,
    fun i j => (h2 i).trans (h2 j).symm⟩
  norm_num [deriv_polynomialCurve, polynomialCurve, derivative_pow]

/-- The curve `(t² (t - 1) (t - 2), 0)` has a cusp, and passes its point at the parameters `1` and
`2` but not at `3`: there is no triple point. -/
theorem not_hasCuspAndTriplePoint_double :
    ¬ HasCuspAndTriplePoint 𝓘(ℝ, ℝ) (polynomialCurve (X ^ 2 * (X - 1) * (X - 2)) 0)
      ![0, 1, 2, 3] := by
  rintro ⟨-, -, -, h⟩
  have : polynomialCurve (X ^ 2 * (X - 1) * (X - 2)) 0 1 =
    polynomialCurve (X ^ 2 * (X - 1) * (X - 2)) 0 3 := h 0 2
  norm_num [polynomialCurve] at this

end Sanity
end Published3.PlaneCurve
