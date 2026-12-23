import Canon.Manifold3.OpenBook
import Canon.Published3.Knot.MilnorMap
import Canon.Published3.Knot.OpenBookPage

/-!
# Tests of the pages of an open book

* A page is the binding together with a fibre of the direction of the values.
* The pages cover the space, and two different pages have exactly the binding in common.
* The page of angle zero of an open book in the sense of `Manifold3.OpenBook` is the page in the
  direction `1` of every function that defines this open book.
* The fibres of Milnor's map are the pages without the binding.
* The pages of a coordinate are half spaces.
-/

namespace Published3

open Set
open scoped Manifold ContDiff

variable {X : Type} {Φ : X → ℂ} {z w : Circle}

/-- Property. A page consists of the binding and of the points at which the value has a given
direction. -/
theorem openBookPage_eq : openBookPage Φ z = {x | Φ x = 0} ∪ {x | Φ x / ‖Φ x‖ = z} := by
  ext x
  by_cases h : Φ x = 0
  · simp [openBookPage, h]
  · have h' : (‖Φ x‖ : ℂ) ≠ 0 := by simpa using h
    simp only [openBookPage, mem_ofPred_eq, mem_union, h, false_or, div_eq_iff h', mul_comm]

/-- Property. Every point lies on a page. -/
theorem iUnion_openBookPage : ⋃ z, openBookPage Φ z = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
  refine ⟨Circle.exp (Complex.arg (Φ x)), ?_⟩
  rw [openBookPage, mem_ofPred_eq, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- Property. Two different pages have exactly the binding in common. -/
theorem openBookPage_inter (h : z ≠ w) :
    openBookPage Φ z ∩ openBookPage Φ w = {x | Φ x = 0} := by
  ext x
  constructor
  · rintro ⟨h1 : Φ x = _, h2 : Φ x = _⟩
    by_contra h0
    have h' : (‖Φ x‖ : ℂ) ≠ 0 := by simpa using h0
    exact h (Circle.ext (mul_left_cancel₀ h' (h1.symm.trans h2)))
  · intro h0
    rw [openBookPage_eq, openBookPage_eq]
    exact ⟨Or.inl h0, Or.inl h0⟩

/-- Property. The closed page of angle zero of an open book of a three-manifold is the page in the
direction `1` of every function that vanishes on the binding only and whose values have the
direction of the angle elsewhere. -/
theorem page_eq_openBookPage {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (B : Manifold3.OpenBook o) {Φ : M → ℂ}
    (h0 : ∀ x, Φ x = 0 ↔ x ∈ B.binding.carrier)
    (h : ∀ x ∉ B.binding.carrier, Φ x / ‖Φ x‖ = B.proj x) : B.page = openBookPage Φ 1 := by
  rw [openBookPage_eq, Manifold3.OpenBook.page]
  ext x
  by_cases hx : x ∈ B.binding.carrier
  · simp [hx, h0]
  · simp [hx, h0, ← h x hx]

/-- Property. The fibres of Milnor's map are the pages without the binding. -/
theorem milnorMap_preimage_singleton {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (ε : ℝ) (z : Circle) :
    milnorMap f ε ⁻¹' {z} = {x | x.1 ∈ openBookPage
      (fun y : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) ε => MvPolynomial.eval y.1 f) z} := by
  ext x
  rw [openBookPage_eq]
  simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, mem_union, x.2, false_or]
  exact Circle.ext_iff

/-- Example. For the second coordinate of `ℂ × ℂ` the page in the direction `1` is the half space of
the points whose second coordinate is real and not negative. -/
theorem openBookPage_snd :
    openBookPage (fun p : ℂ × ℂ => p.2) 1 = {p | 0 ≤ p.2.re ∧ p.2.im = 0} := by
  ext p
  simp only [openBookPage, Circle.coe_one, mul_one, mem_ofPred_eq]
  constructor
  · intro h
    rw [h]
    simp
  · rintro ⟨h1, h2⟩
    exact Complex.eq_coe_norm_of_nonneg (Complex.nonneg_iff.2 ⟨h1, h2.symm⟩)

end Published3
