import Canon.Lemmas.Links3.Hyperbolic.FutureCone
import Canon.Published2.Coxeter.MirrorSystem
import Canon.Published2.Hyperbolic.ConvexPolygon
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Tests for convex polygons of the hyperbolic plane

A regular hexagon with right angles and an equilateral triangle are convex polygons, and there is no
rectangle.
-/

namespace Published2.Hyperbolic.ConvexPolygonSanity

open MinkowskiSpace Real

/-- The form of the Minkowski space `ℝ^{1,2}` in coordinates. -/
theorem form_three (x y : Fin 3 → ℝ) : form 3 x y = x 0 * y 0 - x 1 * y 1 - x 2 * y 2 := by
  simp [form_eq_sum, Fin.sum_univ_succ]
  ring

/-- **The regular right-angled hexagon.** -/
theorem isConvexPolygon_hexagon :
    IsConvexPolygon (n := 6)
      ![![-1, √2, 0], ![-1, √2 / 2, √6 / 2], ![-1, -√2 / 2, √6 / 2], ![-1, -√2, 0],
        ![-1, -√2 / 2, -√6 / 2], ![-1, √2 / 2, -√6 / 2]]
      ![![3, -3 * √2 / 2, -√6 / 2], ![3, 0, -√6], ![3, 3 * √2 / 2, -√6 / 2],
        ![3, 3 * √2 / 2, √6 / 2], ![3, 0, √6], ![3, -3 * √2 / 2, √6 / 2]]
      fun _ => π / 2 := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt two_pos.le
  have h6 : √6 * √6 = 6 := mul_self_sqrt (by norm_num)
  set e : ZMod 6 → Fin 3 → ℝ := ![![-1, √2, 0], ![-1, √2 / 2, √6 / 2], ![-1, -√2 / 2, √6 / 2],
    ![-1, -√2, 0], ![-1, -√2 / 2, -√6 / 2], ![-1, √2 / 2, -√6 / 2]] with he
  have he' (i : ZMod 6) : e (i + 1) = ![![-1, √2 / 2, √6 / 2], ![-1, -√2 / 2, √6 / 2],
      ![-1, -√2, 0], ![-1, -√2 / 2, -√6 / 2], ![-1, √2 / 2, -√6 / 2], ![-1, √2, 0]] i := by
    fin_cases i <;> rfl
  refine ⟨by norm_num, fun i => ⟨?_, ?_⟩, fun i => ?_, fun i => ⟨?_, ?_⟩, fun i j hi hj => ?_,
    fun i => ⟨⟨by positivity, by linarith [pi_pos]⟩, ?_⟩⟩
  · rw [Published3.Hyperbolic.lorentzForm_eq_neg_form, form_three]
    fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp
  · rw [form_three]
    fin_cases i <;> simp [e] <;> linarith
  · rw [form_three]
    fin_cases i <;> simp [e] <;> linarith
  · rw [form_three, he']
    fin_cases i <;> simp <;> linarith
  · rw [form_three]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hi
      | exact absurd rfl hj
      | simp [e] <;> linarith
  · rw [form_three, he']
    fin_cases i <;> simp [e] <;> linarith

/-- **An equilateral triangle**, whose angles have the cosine `7/8`. -/
theorem isConvexPolygon_triangle :
    IsConvexPolygon (n := 3)
      ![![-1 / 2, √5 / 2, 0], ![-1 / 2, -√5 / 4, √15 / 4], ![-1 / 2, -√5 / 4, -√15 / 4]]
      ![![√5, -1, -√3], ![√5, 2, 0], ![√5, -1, √3]] fun _ => arccos (7 / 8) := by
  have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have h5 : √5 * √5 = 5 := mul_self_sqrt (by norm_num)
  have h15 : √15 = √3 * √5 := by rw [← sqrt_mul (by norm_num)]; norm_num
  have h53 : √3 * √5 * √3 = 3 * √5 := by rw [mul_right_comm, h3]
  have hp : 0 < √5 := by positivity
  set e : ZMod 3 → Fin 3 → ℝ := ![![-1 / 2, √5 / 2, 0], ![-1 / 2, -√5 / 4, √15 / 4],
    ![-1 / 2, -√5 / 4, -√15 / 4]] with he
  have he' (i : ZMod 3) : e (i + 1) = ![![-1 / 2, -√5 / 4, √15 / 4],
      ![-1 / 2, -√5 / 4, -√15 / 4], ![-1 / 2, √5 / 2, 0]] i := by
    fin_cases i <;> rfl
  refine ⟨le_rfl, fun i => ⟨?_, ?_⟩, fun i => ?_, fun i => ⟨?_, ?_⟩, fun i j hi hj => ?_,
    fun i => ⟨⟨arccos_pos.2 (by norm_num), ?_⟩, ?_⟩⟩
  · rw [Published3.Hyperbolic.lorentzForm_eq_neg_form, form_three]
    fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp
  · rw [form_three]
    fin_cases i <;> (simp [e, h15]; nlinarith)
  · rw [form_three]
    fin_cases i <;> simp [e, h15] <;> linarith
  · rw [form_three, he']
    fin_cases i <;> simp [h15] <;> linarith
  · rw [form_three]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hi
      | exact absurd rfl hj
      | (simp [e, h15]; linarith)
  · linarith [arccos_lt_pi_div_two.2 (show (0 : ℝ) < 7 / 8 by norm_num), pi_pos]
  · rw [form_three, he', cos_arccos (by norm_num) (by norm_num)]
    fin_cases i <;> simp [e, h15] <;> nlinarith

/-- **There is no rectangle** in the hyperbolic plane. -/
theorem not_isConvexPolygon_rectangle (e v : ZMod 4 → Fin 3 → ℝ) :
    ¬ IsConvexPolygon e v fun _ => π / 2 := fun h => by
  have hs (x y : Fin 3 → ℝ) : form 3 x y = form 3 y x := by simp only [form_three]; ring
  have h01 : form 3 (e 0) (e 1) = 0 := (h.angle 0).2.trans cos_pi_div_two
  have h12 : form 3 (e 1) (e 2) = 0 := (h.angle 1).2.trans cos_pi_div_two
  have h23 : form 3 (e 2) (e 3) = 0 := (h.angle 2).2.trans cos_pi_div_two
  have h30 : form 3 (e 3) (e 0) = 0 := (h.angle 3).2.trans cos_pi_div_two
  have hv1 : form 3 (e 1) (v 0) = 0 := (h.normal_vertex 0).2
  have h2 : form 3 (e 2) (v 0) < 0 := h.convex 2 0 (by decide) (by decide)
  have h3 : form 3 (e 3) (v 0) < 0 := h.convex 3 0 (by decide) (by decide)
  have hli : LinearIndependent ℝ ![e 0, e 1, v 0, e 2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' (w : Fin 3 → ℝ) : g 0 * form 3 w (e 0) + g 1 * form 3 w (e 1) + g 2 * form 3 w (v 0) +
        g 3 * form 3 w (e 2) = 0 := by
      simpa [Fin.sum_univ_four] using congrArg (form 3 w) hg
    have g1 : g 1 = 0 := by
      simpa [h.normal_self, h12, hv1, hs (e 1) (e 0), h01] using hg' (e 1)
    have g2 : g 2 = 0 := by
      simpa [h30, g1, hs (e 3) (e 2), h23, h3.ne] using hg' (e 3)
    have g3 : g 3 = 0 := by
      simpa [g1, g2, hs (v 0) (e 2), hs (v 0) (e 0), (h.normal_vertex 0).1, h2.ne] using hg' (v 0)
    have g0 : g 0 = 0 := by simpa [g1, g2, g3, h.normal_self] using hg' (e 0)
    exact Fin.forall_fin_succ.2 ⟨g0, Fin.forall_fin_succ.2 ⟨g1, Fin.forall_fin_two.2 ⟨g2, g3⟩⟩⟩
  simpa using hli.fintype_card_le_finrank

/-- There is no polygon with two sides. -/
theorem not_isConvexPolygon_digon (e v : ZMod 2 → Fin 3 → ℝ) (θ : ZMod 2 → ℝ) :
    ¬ IsConvexPolygon e v θ := fun h => absurd h.three_le (by norm_num)

/-- **Coxeter polygons.**  A convex polygon with the angles `π/m_i` is a Coxeter polyhedron when the
lines of its sides that are not neighbours are disjoint. -/
theorem isMirrorSystem {n : ℕ} {e v : ZMod n → Fin 3 → ℝ} {θ : ZMod n → ℝ}
    (h : IsConvexPolygon e v θ) (M : CoxeterMatrix (ZMod n))
    (hθ : ∀ i, M i (i + 1) ≠ 0 ∧ θ i = π / M i (i + 1))
    (hM : ∀ i j, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → M i j = 0 ∧ 1 ≤ form 3 (e i) (e j)) :
    Coxeter.IsMirrorSystem (-form 3) M e := by
  have hs (x y : Fin 3 → ℝ) : form 3 x y = form 3 y x := by simp only [form_three]; ring
  refine ⟨⟨fun x y => ?_⟩, fun i j h0 => ?_, fun i j h0 => ?_⟩
  · simp [hs x y]
  · rcases eq_or_ne i j with rfl | hij
    · simp [h.normal_self]
    rcases eq_or_ne (i + 1) j with rfl | h1
    · simp [(h.angle i).2, (hθ i).2]
    rcases eq_or_ne (j + 1) i with rfl | h2
    · simp [hs (e (j + 1)), (h.angle j).2, (hθ j).2, M.symmetric (j + 1) j]
    · exact absurd (hM i j hij h1 h2).1 h0
  · have hij : i ≠ j := fun h => by simp [h] at h0
    have h1 : i + 1 ≠ j := fun h => (hθ i).1 (h ▸ h0)
    have h2 : j + 1 ≠ i := fun h => (hθ j).1 (h ▸ M.symmetric i j ▸ h0)
    simpa using (hM i j hij h1 h2).2

end Published2.Hyperbolic.ConvexPolygonSanity
