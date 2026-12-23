/-
Tests for the bead calculus at traces.
-/
import Canon.Published3.Hennings.BeadValue
import Canon.Export.Invariant.HenningsAlgorithm
import Canon.Hennings.Bead.Sanity

/-!
# Tests for the bead calculus at traces

* For the trace `x ↦ λ (G x)` on every component the value is the scalar `Hennings.bracket` of
  the Hennings algorithm (`Published3.beadValue_mulLeft`), so every value of that algorithm on a
  framed link is such a state sum of a diagram of the link
  (`Published3.exists_beadValue_of_isHenningsAlgorithmValue`).
* In a ribbon Hopf algebra the curls of writhe `1` and `-1` have the values `τ (G⁻¹ v)` and
  `τ (G⁻¹ v⁻¹)`, and the Hopf link coloured by `τ` and `τ'` has the value
  `(τ ⊗ τ') ((G⁻¹ ⊗ G⁻¹) R₂₁ R)` (`Published3.beadValue_hopf_link`).
* For traces the value does not depend on the base points (`Published3.beadValue_rotate_code`,
  `Published3.beadValue_add_full_turns`); in Sweedler's Hopf algebra it does for a form that is not
  a trace.
* Closed computations in the field with seven elements.
-/

namespace Published3

open HopfAlgebra TensorProduct Manifold

section General

variable {k H ι : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (G : Hˣ) (s t : ι → H) {m n : ℕ}
  (pos : Fin m → Bool)

/-- Value.  A counterclockwise circle has the element `G⁻¹`, a clockwise one `G`. -/
theorem componentElement_circle (f : Fin m → ι) :
    componentElement k G s t pos f 1 [] = ↑G⁻¹ ∧
      componentElement k G s t pos f (-1) [] = ↑G := by
  simp [componentElement, Hennings.word]

variable [Fintype ι]

/-- With the trace `x ↦ λ (G x)` on every component the value is the scalar of the Hennings
algorithm for `λ`. -/
theorem beadValue_mulLeft (lam : H →ₗ[k] k) (W : Fin n → ℤ)
    (code : Fin n → List (Fin m × Bool × ℤ)) :
    beadValue (fun _ => lam ∘ₗ LinearMap.mulLeft k (G : H)) G s t pos W code =
      Hennings.bracket lam G s t pos W code := by
  refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun i _ => ?_
  simp only [componentElement, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc,
    ← Units.val_mul]
  rw [← zpow_one_add, ← sub_eq_add_neg]

/-- For one component the value at `τ` is the scalar of the Hennings algorithm for the form
`x ↦ τ (G⁻¹ x)`. -/
theorem beadValue_fin_one (τ : Fin 1 → H →ₗ[k] k) (W : Fin 1 → ℤ)
    (code : Fin 1 → List (Fin m × Bool × ℤ)) :
    beadValue τ G s t pos W code =
      Hennings.bracket (τ 0 ∘ₗ LinearMap.mulLeft k (↑G⁻¹ : H)) G s t pos W code := by
  rw [← beadValue_mulLeft]
  congr 1
  funext i
  ext x
  simp [Subsingleton.elim i 0]

/-- Value.  In a ribbon Hopf algebra the curl of writhe `1` has the value `τ (G⁻¹ v)` and the curl
of writhe `-1` the value `τ (G⁻¹ v⁻¹)`. -/
theorem beadValue_curl {R : H ⊗[k] H} {v : H} (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (τ : Fin 1 → H →ₗ[k] k) :
    beadValue τ G s t (fun _ : Fin 1 => true) (fun _ => 0)
        (fun _ => [(0, true, 1), (0, false, -1)]) = τ 0 (↑G⁻¹ * v) ∧
      beadValue τ G s t (fun _ : Fin 1 => false) (fun _ => 0)
        (fun _ => [(0, false, 1), (0, true, -1)]) = τ 0 (↑G⁻¹ * Ring.inverse v) := by
  rw [beadValue_fin_one, beadValue_fin_one, Hennings.bracket_curl_pos G _ s t hv hG hR,
    Hennings.bracket_curl_neg G _ s t hv hG hR]
  exact ⟨rfl, rfl⟩

/-- Value.  The Hopf link, with a trace on each of its two components: two overlapping
counterclockwise circles, each of which passes over the other once.  In a ribbon Hopf algebra with
universal R-matrix `R` the value is `(τ 0 ⊗ τ 1) ((G⁻¹ ⊗ G⁻¹) R₂₁ R)`. -/
theorem beadValue_hopf_link {R : H ⊗[k] H} {v : H} (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (τ : Fin 2 → H →ₗ[k] k) :
    beadValue τ G s t ![true, true] ![1, 1]
        ![[(0, false, 0), (1, true, 2)], [(0, true, 1), (1, false, 1)]] =
      LinearMap.mul' k k (TensorProduct.map (τ 0) (τ 1)
        (((↑G⁻¹ : H) ⊗ₜ[k] (↑G⁻¹ : H)) * (TensorProduct.comm k H H R * R))) := by
  have hp : Hopf.IsPivotalElem k (G : H) := hG ▸ hv.isPivotalElem_balancingElement
  have hu := hv.toIsUniversalRMatrix
  have hinv : antipode k (G : H) = ↑G⁻¹ := by
    rw [← mul_one (antipode k (G : H)), ← Units.mul_inv G, ← mul_assoc, hp.antipode_mul_cancel,
      one_mul]
  have e1 : ∑ j, antipode k (s j) ⊗ₜ[k] antipode k (t j) = R := by
    have h := hu.map_antipode
    conv_lhs at h => rw [hR]
    simpa [map_sum] using h
  have e2 : ∑ j, antipode k (antipode k (t j)) ⊗ₜ[k] antipode k (antipode k (s j)) =
      TensorProduct.comm k H H R := by
    have h := congrArg (TensorProduct.map (antipode k) (antipode k)) e1
    rw [hu.map_antipode] at h
    rw [← h]
    simp [map_sum]
  rw [← e2, ← e1]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Algebra.TensorProduct.tmul_mul_tmul,
    TensorProduct.map_tmul, LinearMap.mul'_apply]
  rw [beadValue, ← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.prod_univ_two, finTwoArrowEquiv_symm_apply, componentElement, Hennings.word,
    Hennings.bead, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, zpow_one,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, if_true, Bool.false_eq_true, if_false,
    Hennings.antipodePow_zero, Hennings.antipodePow_one, Hennings.antipodePow_two,
    hp.antipode_antipode, hinv]

/-- The base point does not matter.  For a trace on the component `i`, the value does not change
when the base point is moved past the first passage `(c, o, h)`: this passage is then met last,
after a full turn along the component, that is with `h + 2 * W i` half-turns. -/
theorem beadValue_rotate_code (τ : Fin n → H →ₗ[k] k) (W : Fin n → ℤ)
    (code : Fin n → List (Fin m × Bool × ℤ)) (i : Fin n)
    (hτ : ∀ x y, τ i (x * y) = τ i (y * x)) (c : Fin m) (o : Bool) (h : ℤ)
    (l : List (Fin m × Bool × ℤ)) (hcode : code i = (c, o, h) :: l) :
    beadValue τ G s t pos W (Function.update code i (l ++ [(c, o, h + 2 * W i)])) =
      beadValue τ G s t pos W code := by
  refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, hcode, componentElement, componentElement, Hennings.word_append,
      Hennings.word_singleton, Hennings.word_cons]
    simp only [Hennings.bead, Hennings.antipodePow_add_two_mul]
    rw [← mul_assoc (↑(G ^ (-W j)) : H) (Hennings.word k G s t pos f l), hτ _
      (Hennings.antipodePow k G h _)]
    congr 1
    simp only [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      one_mul]
  · rw [Function.update_of_ne hj]

/-- The angle of the tangent at the base point matters only up to full turns: for a trace on the
component `i`, the value does not change when `2 * a` half-turns are added to its passages. -/
theorem beadValue_add_full_turns (τ : Fin n → H →ₗ[k] k) (W : Fin n → ℤ)
    (code : Fin n → List (Fin m × Bool × ℤ)) (i : Fin n)
    (hτ : ∀ x y, τ i (x * y) = τ i (y * x)) (a : ℤ) :
    beadValue τ G s t pos W
        (Function.update code i ((code i).map fun q => (q.1, q.2.1, q.2.2 + 2 * a))) =
      beadValue τ G s t pos W code := by
  refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, componentElement, componentElement, Hennings.word_map_add_two_mul,
      ← mul_assoc, hτ, ← mul_assoc, ← mul_assoc]
    simp only [← Units.val_mul, ← zpow_add, neg_add_cancel_comm]
  · rw [Function.update_of_ne hj]

/-- The values of the Hennings algorithm are values of this state sum: every value on a framed
link `L` for the right integral `λ` is the value of a plane diagram of `L`, at the trace
`x ↦ λ (G x)` on every component. -/
theorem exists_beadValue_of_isHenningsAlgorithmValue {𝕜 A : Type*} [Field 𝕜] [Ring A]
    [HopfAlgebra 𝕜 A] {lam : A →ₗ[𝕜] 𝕜} {G : Aˣ} {s t : ι → A} {v : A}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : 𝕜}
    (h : Export.IsHenningsAlgorithmValue lam G s t v L T) :
    ∃ (D : Diagram.PlaneDiagram n) (b : Fin n → ℝ) (m : ℕ) (pos : Fin m → Bool) (W : Fin n → ℤ)
      (code : Fin n → List (Fin m × Bool × ℤ)), (∀ i, D.selfWrithe i = L.framing i) ∧
        Hennings.IsRotationalGaussCode D b pos W code ∧
        T = beadValue (fun _ => lam ∘ₗ LinearMap.mulLeft 𝕜 (G : A)) G s t pos W code := by
  obtain ⟨-, -, -, K, D, b, m, pos, W, code, -, -, hw, hcode, rfl⟩ := h
  exact ⟨D, b, m, pos, W, code, hw, hcode, (beadValue_mulLeft G s t pos lam W code).symm⟩

end General

/-! ### Closed computations -/

section Values

open Hopf

/-- Non-example.  The coordinate along `x` in Sweedler's Hopf algebra is not a trace, and the value
depends on the base point: the curl with the beads of `s = g` and `t = x` has the value `1`, and
with its base point moved past the first passage the value `-1`. -/
theorem beadValue_rotate_code_ne_sweedler :
    (beadValue (fun _ : Fin 1 => Sweedler.coeffXLin) (Sweedler.gUnit : (Sweedler ℤ)ˣ)
        (fun _ : Fin 1 => Sweedler.g) (fun _ => Sweedler.x) (fun _ : Fin 1 => true) (fun _ => 0)
        (fun _ => [(0, true, 1), (0, false, -1)]) : ℤ) = 1 ∧
      (beadValue (fun _ : Fin 1 => Sweedler.coeffXLin) (Sweedler.gUnit : (Sweedler ℤ)ˣ)
        (fun _ : Fin 1 => Sweedler.g) (fun _ => Sweedler.x) (fun _ : Fin 1 => true) (fun _ => 0)
        (fun _ => [(0, false, -1), (0, true, 1 + 2 * 0)]) : ℤ) = -1 := by
  decide

/-- Value.  In the field with seven elements, with `G = 3`, a curve without crossings that turns
twice has the element `3⁻² = 4`. -/
theorem componentElement_two_turns_zmod :
    componentElement (ZMod 7) (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)
      (fun _ : Fin 1 => (1 : ZMod 7)) (fun _ => 1) (fun _ : Fin 0 => true) (fun _ => 0) 2 [] =
      4 := by
  decide

/-- Value.  In the field with seven elements, with `G = 3`, a counterclockwise curve that passes
over a crossing with the bead `t = 2` has the element `3⁻¹ · 2 = 3`. -/
theorem componentElement_over_zmod :
    componentElement (ZMod 7) (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)
      (fun _ : Fin 1 => (1 : ZMod 7)) (fun _ => 2) (fun _ : Fin 1 => true) (fun _ => 0) 1
      [(0, true, 0)] = 3 := by
  decide

/-- Value.  Two components that meet in one crossing, the first passing over, with the forms `x`
and `3 x` on the field with seven elements, `s = (1, 2)`, `t = (3, 4)` and `G = 1`: the value is
`3 · (3 · 1) + 4 · (3 · 2) = 5`. -/
theorem beadValue_two_components_zmod :
    beadValue ![(LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7), (3 : ZMod 7) • LinearMap.id] 1
      (![1, 2] : Fin 2 → ZMod 7) ![3, 4] (fun _ : Fin 1 => false) ![1, 1]
      ![[(0, true, 0)], [(0, false, 0)]] = 5 := by
  decide

/-- Value.  With two crossings the sum runs over all pairs of terms: for two components that pass
over each other once, with `s = (1, 2)`, `t = (3, 4)`, `G = 1` and the identity of the field with
seven elements for both forms, the value is `(1 · 3 + 2 · 4)² = 2`. -/
theorem beadValue_two_crossings_zmod :
    beadValue (fun _ => (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)) 1
      (![1, 2] : Fin 2 → ZMod 7) ![3, 4] (fun _ : Fin 2 => false) (![1, 1] : Fin 2 → ℤ)
      ![[(0, true, 0), (1, false, 0)], [(0, false, 0), (1, true, 0)]] = 2 := by
  decide

/-- Value.  Every component has its own form.  The first of three components passes over a crossing
with the bead `x`, the second passes under it with the bead `g`, and the third is a circle that
meets no crossing.  The coordinates along `x`, `g` and `1` have the value `1`. -/
theorem beadValue_three_forms_sweedler :
    (beadValue ![Sweedler.coeffXLin, Sweedler.coeffGLin, Sweedler.coeffOneLin]
      (1 : (Sweedler ℤ)ˣ) (fun _ : Fin 1 => Sweedler.g) (fun _ => Sweedler.x)
      (fun _ : Fin 1 => false) ![1, 1, 1] ![[(0, true, 0)], [(0, false, 0)], []] : ℤ) = 1 := by
  decide

end Values

end Published3
