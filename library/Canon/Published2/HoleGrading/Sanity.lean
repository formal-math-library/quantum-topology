/-
Tests for the grading of the rational functions by the holes.
-/
import Canon.Lemmas.Links2.HoleGrading.Basic
import Canon.Lemmas.FockGoncharov.HoleRescaling
import Canon.Lemmas.RibbonThreeGraph.Examples
import Canon.Published2.HoleGrading

/-!
# Tests for the grading by the holes

* The rescalings form a torus action, and they multiply the coordinate of an edge by the numbers of
  the two holes on its sides.
* A Laurent monomial in the coordinates is homogeneous. A function has at most one degree, except
  for `0`. Degrees add up in products.
* The horocycle length of a hole has the degree `-2` at this hole, and `0` at the others.
* On the sphere with three holes, the sum of two coordinates is not homogeneous. On the torus with
  one hole it is.
-/

namespace Published2.HoleGrading.Sanity

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] (Γ : TrivalentRibbonGraph E)

/-- The rescaling multiplies the coordinate of an edge by the numbers of the two holes on its
sides. -/
theorem rescale_coord (c : Γ.Hole → ℚˣ) (e : E) :
    rescale Γ c (coord e) =
      ((c (Γ.hole (e, false)) * c (Γ.hole (e, true)) : ℚˣ) : ℚ) * coord e :=
  HoleGrading.rescale_coord Γ c e

/-- The rescalings form an action of the torus. -/
theorem rescale_mul (c c' : Γ.Hole → ℚˣ) (f : FractionRing (MvPolynomial E ℤ)) :
    rescale Γ (c * c') f = rescale Γ c (rescale Γ c' f) := by
  have := charZero E
  have h : rescale Γ (c * c') = (rescale Γ c).comp (rescale Γ c') := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial E ℤ))
      (MvPolynomial.ringHom_ext (fun n => by simp) fun e => ?_)
    change rescale Γ (c * c') (coord e) = rescale Γ c (rescale Γ c' (coord e))
    rw [rescale_coord, rescale_coord, map_mul, map_ratCast, rescale_coord, ← mul_assoc,
      ← Rat.cast_mul, ← Units.val_mul]
    congr 3
    simp only [Pi.mul_apply]
    exact (mul_mul_mul_comm _ _ _ _).trans (mul_comm _ _)
  exact congrArg (fun φ => φ f) h

variable [DecidableEq E]

/-- A Laurent monomial in the coordinates is homogeneous of its degree. -/
theorem isHomogeneous_monomial (m : E → ℤ) :
    IsHomogeneous Γ (monomialDegree Γ m) (∏ e, coord e ^ m e) :=
  HoleGrading.isHomogeneous_monomial Γ m

variable {Γ} in
/-- A non-zero function has at most one degree. -/
theorem isHomogeneous_unique {D D' : Γ.Hole → ℤ} {f : FractionRing (MvPolynomial E ℤ)}
    (h : IsHomogeneous Γ D f) (h' : IsHomogeneous Γ D' f) (hf : f ≠ 0) : D = D' :=
  h.unique h' hf

variable {Γ} in
/-- Degrees add up in a product. -/
theorem isHomogeneous_mul {D D' : Γ.Hole → ℤ} {f g : FractionRing (MvPolynomial E ℤ)}
    (h : IsHomogeneous Γ D f) (h' : IsHomogeneous Γ D' g) : IsHomogeneous Γ (D + D') (f * g) :=
  h.mul h'

/-- The horocycle length of a hole has the degree `-2` at this hole. -/
theorem isHomogeneous_horocycleLength (p : Γ.Hole) :
    IsHomogeneous Γ (Pi.single p (-2)) (horocycleLength Γ coord p) := by
  have := charZero E
  intro c
  have hc (d : E × Bool) : rescale Γ c (coord d.1) =
      ((c (Γ.hole d) : ℚ) * (c (Γ.hole (otherEnd d)) : ℚ) : ℚ) * coord d.1 := by
    obtain ⟨e, b⟩ := d
    rw [rescale_coord, Units.val_mul]
    cases b
    · rfl
    · rw [mul_comm (c _ : ℚ)]
      rfl
  have hp : ((∏ q, c q ^ (Pi.single p (-2) : Γ.Hole → ℤ) q : ℚˣ) : ℚ) = (c p : ℚ)⁻¹ ^ 2 := by
    rw [Finset.prod_eq_single p (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zpow_zero])
      fun hp => (hp (Finset.mem_univ p)).elim, Pi.single_eq_same]
    simp
  rw [map_horocycleLength, hp, horocycleLength, horocycleLength, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with hd
  · rw [hc, hc, hc, hole_otherEnd_right, hole_otherEnd_left, hole_left_eq, hd]
    have h (q : Γ.Hole) : ((c q : ℚ) : FractionRing (MvPolynomial E ℤ)) ≠ 0 :=
      Rat.cast_ne_zero.2 (c q).ne_zero
    have h1 := corner_ratio (coord (Γ.right d).1) (coord d.1) (coord (Γ.left d).1)
      ((c p : ℚ) : FractionRing (MvPolynomial E ℤ)) _ _ (h (Γ.hole (otherEnd d)))
      (h (Γ.hole (Γ.right d)))
    rw [mul_comm _ (_ / _)]
    push_cast
    refine Eq.trans ?_ h1
    congr 1 <;> ring
  · rw [mul_zero]

/-- On the sphere with three holes, each hole is surrounded by two edges. -/
theorem monomialDegree_planarTheta (m : Fin 3 → ℤ) (e : Fin 3) :
    monomialDegree planarTheta m (planarTheta.hole (e, false)) = m e + m (e + 1) := by
  have h : ∀ e : Fin 3, Finset.univ.filter (fun d => planarTheta.hole d =
      planarTheta.hole (e, false)) = {(e, false), (e + 1, true)} := by
    decide
  rw [monomialDegree, h, Finset.sum_pair (by simp)]

/-- On the torus with one hole, every edge has the hole on both sides. -/
theorem monomialDegree_twistedTheta (m : Fin 3 → ℤ) (p : twistedTheta.Hole) :
    monomialDegree twistedTheta m p = 2 * (m 0 + m 1 + m 2) := by
  have h : ∀ d p, twistedTheta.hole d = p := by
    decide
  rw [monomialDegree, Finset.filter_true_of_mem fun d _ => h d p, Fintype.sum_prod_type,
    Fin.sum_univ_three]
  simp only [Fintype.sum_bool]
  ring

/-- The sum of two coordinates is not homogeneous on the sphere with three holes. -/
theorem not_isHomogeneous_planarTheta (D : planarTheta.Hole → ℤ) :
    ¬ IsHomogeneous planarTheta D (coord 0 + coord 1) := by
  have := charZero (Fin 3)
  intro h
  let c : planarTheta.Hole → ℚˣ :=
    Function.update 1 (planarTheta.hole (2, false)) (Units.mk0 2 two_ne_zero)
  have hne : ∀ e : Fin 3, (coord e : FractionRing (MvPolynomial (Fin 3) ℤ)) ≠ 0 := fun e =>
    IsPositiveIn.ne_zero_of_coord (.coord e)
  have h0 : rescale planarTheta c (coord 0) = 2 * coord 0 := by
    have h1 : c (planarTheta.hole (0, false)) = 1 := Function.update_of_ne (by decide) _ _
    have h2 : c (planarTheta.hole (0, true)) = Units.mk0 2 two_ne_zero := by
      rw [show planarTheta.hole (0, true) = planarTheta.hole (2, false) by decide]
      exact Function.update_self _ _ _
    rw [rescale_coord, h1, h2, one_mul, Units.val_mk0, Rat.cast_ofNat]
  have h1 : rescale planarTheta c (coord 1) = coord 1 := by
    have h1 : c (planarTheta.hole (1, false)) = 1 := Function.update_of_ne (by decide) _ _
    have h2 : c (planarTheta.hole (1, true)) = 1 := Function.update_of_ne (by decide) _ _
    rw [rescale_coord, h1, h2, one_mul, Units.val_one, Rat.cast_one, one_mul]
  have h2 := h c
  have h3 := congrArg (rescale planarTheta c) h2
  simp only [map_add, map_mul, map_ratCast, map_ofNat, h0, h1] at h2 h3
  generalize ((∏ p, c p ^ D p : ℚˣ) : ℚ) = k at h2 h3
  have h4 : (k : FractionRing (MvPolynomial (Fin 3) ℤ)) = 1 :=
    mul_right_cancel₀ (hne 1) (by linear_combination h3 - 2 * h2)
  rw [h4] at h2
  exact hne 0 (by linear_combination h2)

/-- The sum of two coordinates is homogeneous on the torus with one hole. -/
theorem isHomogeneous_twistedTheta : IsHomogeneous twistedTheta 2 (coord 0 + coord 1) := by
  have h (e : Fin 3) : monomialDegree twistedTheta (Pi.single e 1) = 2 := by
    funext p
    rw [monomialDegree_twistedTheta]
    fin_cases e <;> simp
  exact .add (h 0 ▸ isHomogeneous_coord _ 0) (h 1 ▸ isHomogeneous_coord _ 1)

end Published2.HoleGrading.Sanity
