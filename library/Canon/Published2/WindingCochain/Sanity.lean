import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.Covering.DeckLifts
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.Links2.Winding.Basic
import Canon.Published2.FlatTorus.CoordinateCochain.Sanity
import Canon.Published2.WindingCochain

/-!
# Tests for the winding cochain and the cocycle of the zeros

On a simplex without zeros the function has a continuous logarithm, from which the winding cochain
can be read off.  The cocycle vanishes on the triangles without zeros and is an integer on those
without zeros on the edges.  It is one on a triangle around the zero of `z`, and changes its sign for
the conjugate function.  For the coordinates of a torus the winding cochain is the known one.
-/

noncomputable section

namespace Published2.WindingCochain.Sanity

open AlgebraicTopology CategoryTheory Simplicial SingularSimplex
open scoped Real ComplexConjugate

variable {X : Type*} [TopologicalSpace X] {f : C(X, ℂ)}

/-- The value of the winding cochain can be read off every continuous logarithm of the function. -/
theorem windingCochain_eq_of_exp {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌}
    (L : C(stdSimplex ℝ (Fin 2), ℂ)) (hL : ∀ s, Complex.exp (L s) = f (toMap σ s)) :
    windingCochain f σ = (L (stdSimplex.vertex 1) - L (stdSimplex.vertex 0)).im / (2 * π) := by
  have h : ∀ t, f (edgePath σ t) ≠ 0 := fun t => hL (stdSimplexHomeomorphUnitInterval.symm t) ▸
    Complex.exp_ne_zero _
  rw [windingCochain, dif_pos h, Winding.windingNumber_eq_of_exp
    (l := fun t => L (stdSimplexHomeomorphUnitInterval.symm t)) (by fun_prop)
    fun t => (hL _).trans (sub_zero _).symm]
  rw [← stdSimplexHomeomorphUnitInterval_zero, ← stdSimplexHomeomorphUnitInterval_one,
    Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

/-- A function without zeros on a simplex has a continuous logarithm there. -/
theorem exists_log {n : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (h : ∀ s, f (toMap σ s) ≠ 0) :
    ∃ L : C(stdSimplex ℝ (Fin (n + 1)), ℂ), ∀ s, Complex.exp (L s) = f (toMap σ s) := by
  obtain ⟨L, -, hL⟩ := Complex.isCoveringMap_exp.exists_lift_simplex
    ⟨fun s => ⟨f (toMap σ s), h s⟩, by fun_prop⟩ (stdSimplex.vertex 0)
    (e := Complex.log (f (toMap σ (stdSimplex.vertex 0)))) (Subtype.ext (Complex.exp_log (h _)))
  exact ⟨L, fun s => congrArg Subtype.val (hL s)⟩

/-- On a simplex with a zero the winding cochain is zero. -/
theorem windingCochain_of_eq_zero {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌}
    {s : stdSimplex ℝ (Fin 2)} (h : f (toMap σ s) = 0) : windingCochain f σ = 0 := by
  refine dif_neg fun h' => h' (stdSimplexHomeomorphUnitInterval s) ?_
  change f (toMap σ (stdSimplexHomeomorphUnitInterval.symm _)) = 0
  rw [Homeomorph.symm_apply_apply, h]

/-- The conjugate function makes the opposite number of turns. -/
theorem windingCochain_conj (f : C(X, ℂ)) :
    windingCochain ⟨fun x => conj (f x), by fun_prop⟩ = -windingCochain f := by
  funext σ
  by_cases h : ∃ s, f (toMap σ s) = 0
  · obtain ⟨s, hs⟩ := h
    rw [Pi.neg_apply, windingCochain_of_eq_zero hs, windingCochain_of_eq_zero (s := s)]
    · exact neg_zero.symm
    · exact (congrArg conj hs).trans (map_zero _)
  · obtain ⟨L, hL⟩ := exists_log (not_exists.1 h)
    rw [Pi.neg_apply, windingCochain_eq_of_exp L hL,
      windingCochain_eq_of_exp ⟨fun s => conj (L s), by fun_prop⟩ fun s => ?_]
    · simp only [ContinuousMap.coe_mk, Complex.sub_im, Complex.conj_im]
      ring
    · exact (Complex.exp_conj _).trans (congrArg conj (hL s))

/-- The value of the cocycle of the zeros on a triangle, edge by edge. -/
theorem zeroCocycle_apply (f : C(X, ℂ)) (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    zeroCocycle f τ = windingCochain f ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) -
      windingCochain f ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) +
        windingCochain f ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) := by
  rw [zeroCocycle, singularCoboundary_apply, Fin.sum_univ_three]
  simp [sub_eq_add_neg]

/-- For the function `exp (2πi xᵢ)` on a torus it is the winding cochain of the coordinate `xᵢ`. -/
theorem windingCochain_flatTorus {d : ℕ} (i : Fin d) :
    windingCochain ⟨fun x : Manifold.FlatTorus d => (AddCircle.toCircle (x i) : ℂ), by fun_prop⟩ =
      FlatTorus.windingCochain i := by
  funext σ
  obtain ⟨x, hx⟩ := FlatTorus.exists_coordinate_lift i (toMap σ)
  rw [FlatTorus.CoordinateCochainSanity.windingCochain_apply i σ x hx, windingCochain_eq_of_exp
    ⟨fun s => (2 * π * x s : ℝ) * Complex.I, by fun_prop⟩ fun s => ?_]
  · simp only [ContinuousMap.coe_mk, ← sub_mul, ← Complex.ofReal_sub, Complex.im_ofReal_mul,
      Complex.I_im, mul_one]
    field_simp
  · change _ = (AddCircle.toCircle (toMap σ s i) : ℂ)
    rw [← hx, AddCircle.toCircle_apply_mk, div_one]
    exact (Circle.coe_exp _).symm

/-- The cocycle of the zeros is a cocycle. -/
theorem zeroCocycle_mem_cocycles (f : C(X, ℂ)) :
    zeroCocycle f ∈ singularCocyclesB ℝ X ℝ 2 :=
  singularCoboundary_singularCoboundary 1 (windingCochain f)

/-- It is natural: zeros are pulled back. -/
theorem zeroCocycle_comp {Y : Type _} [TopologicalSpace Y] (f : C(X, ℂ)) (g : C(Y, X)) :
    zeroCocycle (f.comp g) = singularCochainMap ℝ ℝ 2 g (zeroCocycle f) := by
  rw [zeroCocycle, zeroCocycle, singularCochainMap_singularCoboundary]
  rfl

/-- It vanishes on the triangles without zeros. -/
theorem zeroCocycle_eq_zero {τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌}
    (h : ∀ s, f (toMap τ s) ≠ 0) : zeroCocycle f τ = 0 := by
  obtain ⟨L, hL⟩ := exists_log h
  have h1 : ∀ i : Fin 3, windingCochain f ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) =
      (L (stdSimplex.vertex (i.succAbove 1)) - L (stdSimplex.vertex (i.succAbove 0))).im /
        (2 * π) := fun i => by
    rw [windingCochain_eq_of_exp (L.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩)
      fun s => by rw [toMap_δ_apply]; exact hL _]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex]
  rw [zeroCocycle_apply, h1, h1, h1]
  simp [Fin.succAbove]
  ring

/-- The number of turns along an edge without zeros carries the direction of the value at its
beginning to that at its end. -/
theorem exp_windingCochain_mul {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌}
    (h : ∀ s, f (toMap σ s) ≠ 0) :
    Complex.exp (2 * π * Complex.I * windingCochain f σ) *
        (f (toMap σ (stdSimplex.vertex 0)) / ‖f (toMap σ (stdSimplex.vertex 0))‖) =
      f (toMap σ (stdSimplex.vertex 1)) / ‖f (toMap σ (stdSimplex.vertex 1))‖ := by
  obtain ⟨L, hL⟩ := exists_log h
  have h1 : ∀ z : ℂ, Complex.exp z / ‖Complex.exp z‖ = Complex.exp (z.im * Complex.I) := fun z => by
    rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
    congr 1
    rw [sub_eq_iff_eq_add', Complex.re_add_im]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [windingCochain_eq_of_exp L hL, ← hL, ← hL, h1, h1, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  simp

/-- On a triangle without zeros on the edges the cocycle of the zeros is an integer. -/
theorem exists_zeroCocycle_eq_int {τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌}
    (h : ∀ i s, f (toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) s) ≠ 0) :
    ∃ n : ℤ, zeroCocycle f τ = n := by
  let u : Fin 3 → ℂ := fun k =>
    f (toMap τ (stdSimplex.vertex k)) / ‖f (toMap τ (stdSimplex.vertex k))‖
  have hv : ∀ i j, toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) (stdSimplex.vertex j) =
      toMap τ (stdSimplex.vertex (i.succAbove j)) := fun i j => by
    rw [toMap_δ_apply, stdSimplex.map_vertex]
  have h0 : u 0 ≠ 0 := by
    have h1 := h 1 (stdSimplex.vertex 0)
    rw [hv] at h1
    exact div_ne_zero h1 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1))
  have he : ∀ i, Complex.exp (2 * π * Complex.I *
      windingCochain f ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)) * u (i.succAbove 0) =
        u (i.succAbove 1) := fun i => by
    have h1 := exp_windingCochain_mul (h i)
    rwa [hv, hv] at h1
  have h1 : Complex.exp (2 * π * Complex.I * zeroCocycle f τ) = 1 := by
    have e0 : _ * u 1 = u 2 := he 0
    have e1 : _ * u 0 = u 2 := he 1
    have e2 : _ * u 0 = u 1 := he 2
    rw [zeroCocycle_apply]
    push_cast
    rw [mul_add, mul_sub, Complex.exp_add, Complex.exp_sub, div_mul_eq_mul_div,
      div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    refine mul_right_cancel₀ h0 ?_
    rw [mul_assoc, e2, e0, e1]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨n, ?_⟩
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  exact_mod_cast mul_left_cancel₀ h2 (hn.trans (mul_comm _ _))

/-- The value on a segment without zeros of the function `z`. -/
theorem windingCochain_seg {a b : ℂ} (h : ∀ t : unitInterval, AffineMap.lineMap a b (t : ℝ) ≠ 0) :
    windingCochain (ContinuousMap.id ℂ) (seg (ContinuousMap.id ℂ) a b) =
      Complex.arg (b / a) / (2 * π) := by
  have h1 : ∀ t : unitInterval, edgePath (seg (ContinuousMap.id ℂ) a b) t =
      AffineMap.lineMap a b (t : ℝ) := fun t => by
    change toMap (seg _ a b) (stdSimplexHomeomorphUnitInterval.symm t) = _
    rw [seg, affineSimplex, toMap_ofMap]
    change affine ![a, b] (stdSimplexHomeomorphUnitInterval.symm t) = _
    rw [affine_pair, AffineMap.lineMap_apply_module]
    rfl
  rw [windingCochain, dif_pos fun t => by rw [h1]; exact h t]
  rw [Winding.windingNumber_segment (a := a) (b := b) h1, sub_zero, sub_zero]

/-- The function `z` makes a quarter of a turn along the segment from `1` to `i`. -/
theorem windingCochain_one_I :
    windingCochain (ContinuousMap.id ℂ) (seg (ContinuousMap.id ℂ) 1 Complex.I) = 1 / 4 := by
  rw [windingCochain_seg fun t h => ?_, div_one, Complex.arg_I]
  · have := Real.pi_ne_zero
    field_simp
    norm_num
  · rw [AffineMap.lineMap_apply_module] at h
    have h1 : (t : ℝ) = 0 := by simpa using congrArg Complex.im h
    simp [h1] at h

/-- On a triangle with a zero on an edge the value need not be an integer: it is a quarter for the
function `z` and the triangle `1`, `i`, `0`. -/
theorem zeroCocycle_one_I_zero :
    zeroCocycle (ContinuousMap.id ℂ) (tri (ContinuousMap.id ℂ) 1 Complex.I 0) = 1 / 4 := by
  have h : ∀ a : ℂ, windingCochain (ContinuousMap.id ℂ) (seg (ContinuousMap.id ℂ) a 0) = 0 :=
    fun a => windingCochain_of_eq_zero (s := stdSimplex.vertex 1) <| by
      rw [seg, affineSimplex, toMap_ofMap]
      change affine ![a, 0] _ = 0
      simp [affine_pair]
  rw [zeroCocycle_apply, δ_zero_tri, δ_one_tri, δ_two_tri, h, h, windingCochain_one_I]
  norm_num

/-- The segment from `1` to another point of the unit circle, not `-1`, misses the origin. -/
theorem lineMap_exp_ne_zero {θ : ℝ} (hθ : Real.sin θ ≠ 0) (t : unitInterval) :
    AffineMap.lineMap 1 (Complex.exp (θ * Complex.I)) (t : ℝ) ≠ 0 := fun h => by
  rw [AffineMap.lineMap_apply_module] at h
  have h1 : (t : ℝ) = 0 := by simpa [hθ, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im h
  simp [h1] at h

/-- The zeros of the conjugate function count with the opposite sign. -/
theorem zeroCocycle_conj (f : C(X, ℂ)) :
    zeroCocycle ⟨fun x => conj (f x), by fun_prop⟩ = -zeroCocycle f := by
  rw [zeroCocycle, zeroCocycle, windingCochain_conj, map_neg]

/-- The value on a triangle around the zero of the function `z`, run through counterclockwise. -/
theorem zeroCocycle_id :
    zeroCocycle (ContinuousMap.id ℂ) (tri (ContinuousMap.id ℂ) 1
      (Complex.exp ((2 * π / 3 : ℝ) * Complex.I)) (Complex.exp ((-(2 * π / 3) : ℝ) * Complex.I))) =
        1 := by
  have hπ := Real.pi_pos
  have hs : Real.sin (2 * π / 3) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'
  have h1 : Complex.exp ((-(2 * π / 3) : ℝ) * Complex.I) =
      Complex.exp ((2 * π / 3 : ℝ) * Complex.I) * Complex.exp ((2 * π / 3 : ℝ) * Complex.I) := by
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  have ha : ∀ θ ∈ Set.Ioc (-π) π, Complex.arg (Complex.exp (θ * Complex.I)) = θ := fun θ h => by
    rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I h]
  rw [zeroCocycle_apply, δ_zero_tri, δ_one_tri, δ_two_tri,
    windingCochain_seg (lineMap_exp_ne_zero hs),
    windingCochain_seg (lineMap_exp_ne_zero (by rwa [Real.sin_neg, neg_ne_zero])),
    windingCochain_seg fun t => ?_]
  · rw [div_one, div_one, ha _ ⟨by linarith, by linarith⟩, ha _ ⟨by linarith, by linarith⟩, h1,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), ha _ ⟨by linarith, by linarith⟩]
    field_simp
    norm_num
  · have h2 := lineMap_exp_ne_zero hs t
    rw [h1]
    rw [AffineMap.lineMap_apply_module] at h2 ⊢
    have h3 := mul_ne_zero (Complex.exp_ne_zero ((2 * π / 3 : ℝ) * Complex.I)) h2
    convert h3 using 1
    simp only [Complex.real_smul]
    ring

end Published2.WindingCochain.Sanity

end
