import Canon.Published2.ShearMonodromy
import Canon.Published3.Teichmuller.ItineraryTrace
import Canon.QuantumTrace.SLn.Monodromy
import Canon.Teichmuller.IdealTriangle
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

/-!
# Tests for the classical trace along an itinerary

* The shear matrices of positive numbers have determinant `1`, multiply like the numbers, and act on
  the upper half-plane by `z ↦ x z`.
* The matrices of the passages have determinant `1` and change their sign with each full turn.  The
  product of a shear matrix and a passage takes the standard ideal triangle to its neighbour across
  the side from `0` to `∞`, and this side to the one through which the curve leaves the neighbour.
* Values of the trace: a small circle around a point of an edge, a curve that turns always to the
  left, and the curve on the once-punctured torus that crosses two edges.
* The trace does not depend on where the itinerary starts, nor on a finger of the curve that is
  pushed across an edge.
* It is the trace of the Fock–Goncharov monodromy for `n = 2`, and for curves without U-turns and
  without full turns the classical trace that `Published2.ShearMonodromy` has over all commutative
  rings.
-/

namespace Published3

open UpperHalfPlane
open scoped MatrixGroups

namespace Teichmuller

section Matrices

/-- The shear matrix of a positive number lies in `SL(2, ℝ)`. -/
theorem det_shearMatrix {x : ℝ} (hx : 0 < x) : (shearMatrix x).det = 1 := by
  simp [shearMatrix, (Real.sqrt_pos.2 hx).ne']

/-- The shear matrices multiply like the numbers. -/
theorem shearMatrix_mul {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    shearMatrix x * shearMatrix y = shearMatrix (x * y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMatrix, Matrix.mul_apply, hx, mul_comm]

/-- The shear matrix of `4`. -/
theorem shearMatrix_four : shearMatrix 4 = !![2, 0; 0, 1 / 2] := by
  have h : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp [shearMatrix, h]

/-- The Möbius transformation of a matrix of determinant `1` with the entries `a`, `b`, `c`, `d`. -/
private theorem coe_smul {a b c d : ℝ} {A : SL(2, ℝ)}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; c, d]) (z : ℍ) :
    ((A • z : ℍ) : ℂ) = (a * z + b) / (c * z + d) := by
  have h00 : A 0 0 = a := congrFun (congrFun hA 0) 0
  have h01 : A 0 1 = b := congrFun (congrFun hA 0) 1
  have h10 : A 1 0 = c := congrFun (congrFun hA 1) 0
  have h11 : A 1 1 = d := congrFun (congrFun hA 1) 1
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [h00, h01, h10, h11]

/-- The shear matrix acts on the upper half-plane as the translation `z ↦ x z`. -/
theorem shearMatrix_smul {x : ℝ} (hx : 0 < x) (A : SL(2, ℝ))
    (hA : (A : Matrix (Fin 2) (Fin 2) ℝ) = shearMatrix x) (z : ℍ) :
    ((A • z : ℍ) : ℂ) = x * z := by
  have h : (√x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hx).ne'
  have h2 : (√x : ℂ) * √x = x := by exact_mod_cast Real.mul_self_sqrt hx.le
  rw [coe_smul hA]
  push_cast
  field_simp
  linear_combination (z : ℂ) * h2

/-- The matrix of a passage lies in `SL(2, ℝ)`. -/
theorem det_turnMatrix (turn : Option Bool) (t : ℤ) : (turnMatrix turn t).det = 1 := by
  have h : ((-1 : ℝ) ^ t) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    simp
  rcases turn with _ | _ | _ <;> simp [turnMatrix, Matrix.det_fin_two, ← sq, h]

/-- One more full turn of the tangent changes the sign of the matrix. -/
theorem turnMatrix_add_one (turn : Option Bool) (t : ℤ) :
    turnMatrix turn (t + 1) = -turnMatrix turn t := by
  rcases turn with _ | _ | _ <;> simp [turnMatrix, zpow_add₀]

/-- The matrix of a U-turn is not changed by the crossings of the edge before and after it: a finger
of the curve that makes a U-turn behind an edge can be pulled back across the edge. -/
theorem shearMatrix_mul_turnMatrix_none {x : ℝ} (hx : 0 < x) (t : ℤ) :
    shearMatrix x * turnMatrix none t * shearMatrix x = turnMatrix none t := by
  have h := (Real.sqrt_pos.2 hx).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMatrix, turnMatrix, Matrix.mul_apply] <;> field_simp

/-- A passage to the left, a U-turn to the right and one more passage to the left are, pulled tight,
a passage to the right. -/
theorem turnMatrix_left_mul_left :
    turnMatrix (some true) 0 * turnMatrix none (-1) * turnMatrix (some true) 0 =
      turnMatrix (some false) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The triangle with the vertices `0`, `x`, `∞`. -/
private theorem mem_shearedTriangle {x : ℝ} (hx : 0 < x) (w : ℍ) :
    w ∈ Teichmuller.shearedTriangle x ↔ 0 ≤ w.re ∧ w.re ≤ x ∧ x * w.re ≤ Complex.normSq w := by
  constructor
  · rintro ⟨z, ⟨h1, h2, h3⟩, h⟩
    have hre : w.re = -x * z.re := by
      have := congrArg Complex.re h
      simpa using this
    have him : w.im = x * z.im := by
      have := congrArg Complex.im h
      simpa using this
    have hn : Complex.normSq w = x ^ 2 * Complex.normSq z := by
      rw [h]
      simp [sq]
    refine ⟨by rw [hre]; nlinarith, by rw [hre]; nlinarith, ?_⟩
    rw [hn, hre]
    nlinarith [mul_nonneg (sq_nonneg x) h3]
  · rintro ⟨h1, h2, h3⟩
    have him : 0 < (-((starRingEnd ℂ) (w : ℂ)) / x).im := by
      rw [Complex.div_ofReal_im]
      have := w.im_pos
      simpa using div_pos this hx
    refine ⟨⟨-((starRingEnd ℂ) (w : ℂ)) / x, him⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · change -1 ≤ (-((starRingEnd ℂ) (w : ℂ)) / x).re
      rw [Complex.div_ofReal_re, le_div_iff₀ hx]
      simpa using h2
    · change (-((starRingEnd ℂ) (w : ℂ)) / x).re ≤ 0
      rw [Complex.div_ofReal_re, div_le_iff₀ hx]
      simpa using h1
    · change 0 ≤ Complex.normSq (-((starRingEnd ℂ) (w : ℂ)) / x) +
        (-((starRingEnd ℂ) (w : ℂ)) / x).re
      rw [Complex.div_ofReal_re, Complex.normSq_div, Complex.normSq_neg, Complex.normSq_conj,
        Complex.normSq_ofReal]
      have h4 : Complex.normSq w / (x * x) + (-((starRingEnd ℂ) (w : ℂ))).re / x =
          (Complex.normSq w - x * w.re) / (x * x) := by
        have : (-((starRingEnd ℂ) (w : ℂ))).re = -w.re := by simp
        rw [this]
        field_simp
        ring
      rw [h4]
      exact div_nonneg (by linarith) (by positivity)
    · change (w : ℂ) = -(x * (starRingEnd ℂ) (-((starRingEnd ℂ) (w : ℂ)) / x))
      have : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      simp
      field_simp

/-- The Möbius transformation of one step, for the three kinds of passages. -/
private theorem coe_smul_step {x : ℝ} (hx : 0 < x) {turn : Option Bool} {t : ℤ} {A : SL(2, ℝ)}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℝ) = shearMatrix x * turnMatrix turn t) (z : ℍ) :
    ((A • z : ℍ) : ℂ) = match turn with
      | some true => x * (z + 1)
      | some false => x * z / (z + 1)
      | none => -x / z := by
  have hs : (√x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hx).ne'
  have hs2 : (√x : ℂ) * √x = x := by exact_mod_cast Real.mul_self_sqrt hx.le
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hz1 : (z : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [z.im_ne_zero] at this
  have hε : (-1 : ℂ) ^ t ≠ 0 := zpow_ne_zero t (by norm_num)
  rcases turn with _ | _ | _
  · rw [coe_smul (a := 0) (b := (-1) ^ t * √x) (c := -((-1) ^ t * (√x)⁻¹)) (d := 0)
      (by
        rw [hA]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [shearMatrix, turnMatrix, mul_comm])]
    push_cast
    generalize (-1 : ℂ) ^ t = ε at hε ⊢
    field_simp
    linear_combination z * ε * hs2
  · rw [coe_smul (a := (-1) ^ t * √x) (b := 0) (c := (-1) ^ t * (√x)⁻¹) (d := (-1) ^ t * (√x)⁻¹)
      (by
        rw [hA]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [shearMatrix, turnMatrix, mul_comm])]
    push_cast
    generalize (-1 : ℂ) ^ t = ε at hε ⊢
    field_simp
    linear_combination z * ε * hs2
  · rw [coe_smul (a := (-1) ^ t * √x) (b := (-1) ^ t * √x) (c := 0) (d := (-1) ^ t * (√x)⁻¹)
      (by
        rw [hA]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [shearMatrix, turnMatrix, mul_comm])]
    push_cast
    generalize (-1 : ℂ) ^ t = ε at hε ⊢
    rw [zero_mul, zero_add]
    field_simp
    linear_combination hs2

/-- In the upper half-plane the curve enters the ideal triangle with the vertices `0`, `x`, `∞`
through the side from `0` to `∞`, coming from the standard ideal triangle with the vertices `-1`,
`0`, `∞`.  The product of the shear matrix and the matrix of the passage takes the standard ideal
triangle to the triangle entered, and the side from `0` to `∞` to the side through which the curve
leaves: the side from `x` to `∞` for a passage to the left, the side from `0` to `x` for a passage
to the right, and the side from `0` to `∞` itself for a U-turn. -/
theorem smul_standardTriangle {x : ℝ} (hx : 0 < x) (turn : Option Bool) (t : ℤ) (A : SL(2, ℝ))
    (hA : (A : Matrix (Fin 2) (Fin 2) ℝ) = shearMatrix x * turnMatrix turn t) (z : ℍ) :
    (A • z ∈ Teichmuller.shearedTriangle x ↔ z ∈ Teichmuller.standardTriangle) ∧
      (z.re = 0 ↔ match turn with
        | some true => (A • z).re = x
        | some false => Complex.normSq (A • z : ℍ) = x * (A • z).re
        | none => (A • z).re = 0) := by
  have h := coe_smul_step hx hA z
  have hz : 0 < Complex.normSq z := Complex.normSq_pos.2 z.ne_zero
  have hz1 : 0 < Complex.normSq (z + 1 : ℂ) := by
    refine Complex.normSq_pos.2 fun h => z.im_ne_zero ?_
    simpa using congrArg Complex.im h
  have hn1 : Complex.normSq (z + 1 : ℂ) = Complex.normSq z + 2 * z.re + 1 := by
    rw [Complex.normSq_add]
    simp
    ring
  rw [mem_shearedTriangle hx]
  have hmem : z ∈ Teichmuller.standardTriangle ↔
      -1 ≤ z.re ∧ z.re ≤ 0 ∧ 0 ≤ Complex.normSq (z : ℂ) + z.re := Iff.rfl
  rw [hmem]
  rcases turn with _ | _ | _
  · have h1 : (A • z).re = -(x * z.re) / Complex.normSq z := by
      change ((A • z : ℍ) : ℂ).re = _
      rw [h]
      simp [Complex.div_re, neg_div]
    have h2 : Complex.normSq (A • z : ℍ) = x ^ 2 / Complex.normSq z := by
      rw [h]
      simp [sq]
    simp only [h1, h2]
    generalize Complex.normSq (z : ℂ) = N at hz ⊢
    generalize z.re = p
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨a1, a2, a3⟩
      rw [le_div_iff₀ hz] at a1
      rw [div_le_iff₀ hz] at a2
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hz] at a3
      exact ⟨by nlinarith [mul_pos hx hx], by nlinarith, by nlinarith⟩
    · rintro ⟨a1, a2, a3⟩
      rw [le_div_iff₀ hz, div_le_iff₀ hz, mul_div_assoc', div_le_div_iff_of_pos_right hz]
      exact ⟨by nlinarith, by nlinarith, by nlinarith [mul_pos hx hx]⟩
    · rw [div_eq_zero_iff]
      simp [hx.ne', hz.ne']
  · have h1 : (A • z).re = x * (Complex.normSq z + z.re) / Complex.normSq (z + 1 : ℂ) := by
      change ((A • z : ℍ) : ℂ).re = _
      rw [h]
      have hn : Complex.normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.normSq_apply]
        simp [sq]
      rw [Complex.div_re, hn, ← add_div]
      congr 1
      simp
      ring
    have h2 : Complex.normSq (A • z : ℍ) =
        x ^ 2 * Complex.normSq z / Complex.normSq (z + 1 : ℂ) := by
      rw [h]
      simp [sq]
    simp only [h1, h2]
    rw [hn1] at hz1 ⊢
    generalize Complex.normSq (z : ℂ) = N at hz hz1 ⊢
    generalize z.re = p at hz1 ⊢
    have hx2 := mul_pos hx hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨a1, a2, a3⟩
      rw [le_div_iff₀ hz1] at a1
      rw [div_le_iff₀ hz1] at a2
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hz1] at a3
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rintro ⟨a1, a2, a3⟩
      rw [le_div_iff₀ hz1, div_le_iff₀ hz1, mul_div_assoc', div_le_div_iff_of_pos_right hz1]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rw [mul_div_assoc', div_left_inj' hz1.ne']
      constructor
      · rintro rfl
        ring
      · intro h0
        have h3 : x ^ 2 * p = 0 := by linear_combination -h0
        simpa [hx.ne'] using h3
  · have h1 : (A • z).re = x * (z.re + 1) := by
      change ((A • z : ℍ) : ℂ).re = _
      rw [h]
      simp
    have h2 : Complex.normSq (A • z : ℍ) = x ^ 2 * Complex.normSq (z + 1 : ℂ) := by
      rw [h]
      simp [sq]
    simp only [h1, h2, hn1]
    generalize Complex.normSq (z : ℂ) = N at hz ⊢
    generalize z.re = p
    have hx2 := mul_pos hx hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨a1, a2, a3⟩
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rintro ⟨a1, a2, a3⟩
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rw [mul_eq_left₀ hx.ne', add_eq_right]

end Matrices

section Trace

variable {S F E : Type*} [TopologicalSpace S] (T : Surface.IdealTriangulation S F E) {x : E → ℝ}

/-- The trace does not depend on where the itinerary starts. -/
theorem itineraryTrace_append (x : E → ℝ) (l l' : List (F × Fin 3 × Option Bool × ℤ)) :
    itineraryTrace T x (l ++ l') = itineraryTrace T x (l' ++ l) := by
  simp only [itineraryTrace, List.map_append, List.prod_append]
  exact Matrix.trace_mul_comm _ _

/-- One more full turn of the tangent changes the sign of the trace. -/
theorem itineraryTrace_cons_add_one (x : E → ℝ) (f : F) (a : Fin 3) (turn : Option Bool) (t : ℤ)
    (l : List (F × Fin 3 × Option Bool × ℤ)) :
    itineraryTrace T x ((f, a, turn, t + 1) :: l) = -itineraryTrace T x ((f, a, turn, t) :: l) := by
  simp [itineraryTrace, turnMatrix_add_one]

/-- A small circle around a point of an edge makes two U-turns, half a turn to the left each; its
trace is `-2`. -/
theorem itineraryTrace_circle (hx : ∀ e, 0 < x e) {f f' : F} {a a' : Fin 3}
    (h : T.side f a = T.side f' a') :
    itineraryTrace T x [(f, a, none, 0), (f', a', none, 0)] = -2 := by
  have h0 := (Real.sqrt_pos.2 (hx (T.side f' a'))).ne'
  simp [itineraryTrace, h, shearMatrix, turnMatrix, Matrix.trace_fin_two, h0]
  norm_num

/-- A curve that turns to the left in every triangle, as a small curve around a puncture does. -/
theorem itineraryTrace_left (x : E → ℝ) (l : List (F × Fin 3)) :
    itineraryTrace T x (l.map fun s => (s.1, s.2, some true, 0)) =
      (l.map fun s => √(x (T.side s.1 s.2))).prod +
        ((l.map fun s => √(x (T.side s.1 s.2))).prod)⁻¹ := by
  have h : ∀ l : List (F × Fin 3), ∃ b,
      ((l.map fun s => (s.1, s.2, some true, (0 : ℤ))).map fun s =>
        shearMatrix (x (T.side s.1 s.2.1)) * turnMatrix s.2.2.1 s.2.2.2).prod =
      !![(l.map fun s => √(x (T.side s.1 s.2))).prod, b;
        0, ((l.map fun s => √(x (T.side s.1 s.2))).prod)⁻¹] := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp [Matrix.one_fin_two]⟩
    | cons s l ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨√(x (T.side s.1 s.2)) * b + √(x (T.side s.1 s.2)) *
        ((l.map fun s => √(x (T.side s.1 s.2))).prod)⁻¹, ?_⟩
      rw [List.map_cons, List.map_cons, List.prod_cons, hb]
      simp [shearMatrix, turnMatrix, mul_comm]
  obtain ⟨b, hb⟩ := h l
  rw [itineraryTrace, hb, Matrix.trace_fin_two]
  rfl

/-- A curve that turns to the left in one triangle and to the right in the next one, as a curve on
the once-punctured torus does that crosses two of the three edges. -/
theorem itineraryTrace_left_right (x : E → ℝ) (f f' : F) (a a' : Fin 3) :
    itineraryTrace T x [(f, a, some true, 0), (f', a', some false, 0)] =
      √(x (T.side f a)) * √(x (T.side f' a')) + √(x (T.side f a)) / √(x (T.side f' a')) +
        1 / (√(x (T.side f a)) * √(x (T.side f' a'))) := by
  simp [itineraryTrace, shearMatrix, turnMatrix, Matrix.trace_fin_two]
  ring

/-- The trace is the same for a curve and for the curve with a finger pushed across an edge.  The
curve passes to the left through the face `f`, makes a U-turn to the right behind the edge that it
meets there and, back in `f`, passes to the left again; pulled tight it passes through `f` to the
right. -/
theorem itineraryTrace_finger (hx : ∀ e, 0 < x e) {f f' : F} {a a' : Fin 3}
    (h : T.side f (a + 2) = T.side f' a') (l : List (F × Fin 3 × Option Bool × ℤ)) :
    itineraryTrace T x
        ((f, a, some true, 0) :: (f', a', none, -1) :: (f, a + 2, some true, 0) :: l) =
      itineraryTrace T x ((f, a, some false, 0) :: l) := by
  have h2 : ∀ A B C D P : Matrix (Fin 2) (Fin 2) ℝ,
      A * B * (C * D * (C * B * P)) = A * (B * (C * D * C) * B) * P := fun A B C D P => by
    simp only [mul_assoc]
  simp only [itineraryTrace, List.map_cons, List.prod_cons, h]
  rw [h2, shearMatrix_mul_turnMatrix_none (hx _), turnMatrix_left_mul_left]

/-- The classical trace is the trace of the Fock–Goncharov monodromy for `n = 2`, the coordinate of
an edge being the square root of its shear parameter.  The monodromy counts turns to the right. -/
theorem itineraryTrace_eq_trace_monodromy (x : E → ℝ) (z : T.smallVertices 2 → ℝˣ)
    (hz : ∀ f a, (T.coordinateAt z f (fun k => if k = a + 2 then 0 else 1) : ℝ) =
      √(x (T.side f a))) (l : List (F × Fin 3 × Option Bool × ℤ)) :
    itineraryTrace T x l = (T.monodromy 2 z (l.map fun s =>
      (s.1, s.2.1, s.2.2.1, s.2.2.1.elim (-1 - s.2.2.2) fun _ => -s.2.2.2))).trace := by
  rw [itineraryTrace, Surface.IdealTriangulation.monodromy, List.map_map]
  congr 3
  funext ⟨f, a, turn, t⟩
  have hr : List.range 1 = [0] := rfl
  have hc : (fun k : Fin 3 => if k = a then 1 else if k = a + 1 then 1 else 0) =
      fun k => if k = a + 2 then 0 else 1 := by
    revert a
    decide
  have hcross : T.crossingMatrix z f a = shearMatrix (x (T.side f a)) := by
    rw [Surface.IdealTriangulation.crossingMatrix, shearMatrix, ← hz f a]
    simp only [Nat.add_one_sub_one, hr, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, zero_add, Nat.sub_zero, hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Surface.IdealTriangulation.edgeSnake, pow_two]
  have hpass : T.passageMatrix z f a turn (turn.elim (-1 - t) fun _ => -t) = turnMatrix turn t := by
    have hinv : ((-1 : ℝ) ^ t)⁻¹ = (-1) ^ t := by
      rcases t.even_or_odd with h | h <;> norm_num [h.neg_one_zpow]
    have hneg : (-1 : ℝ) ^ (-1 - t) = -(-1) ^ t := by
      rw [zpow_sub₀ (by norm_num), div_eq_mul_inv, hinv, zpow_neg_one]
      norm_num
    rcases turn with _ | _ | _ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Surface.IdealTriangulation.passageMatrix, Surface.IdealTriangulation.uTurnMatrix,
        Surface.IdealTriangulation.turnMatrix, Surface.IdealTriangulation.leftSnake,
        Surface.IdealTriangulation.rightSnake, turnMatrix, hr, hinv, hneg]
  exact congrArg₂ (· * ·) hcross.symm hpass.symm

/-- For a curve that makes neither U-turns nor full turns, the classical trace is the one that is
defined for units `z` of any commutative ring, taken at the square roots of the shear parameters. -/
theorem itineraryTrace_eq_classicalTrace (x : E → ℝ) (z : E → ℝˣ) (hz : ∀ e, (z e : ℝ) = √(x e))
    (l : List (F × Fin 3 × Bool)) :
    itineraryTrace T x (l.map fun s => (s.1, s.2.1, some s.2.2, 0)) =
      Published2.ShearMonodromy.classicalTrace T.side z l := by
  rw [itineraryTrace, Published2.ShearMonodromy.classicalTrace, List.map_map]
  congr 3
  funext ⟨f, a, left⟩
  cases left <;> simp [shearMatrix, turnMatrix, Published2.ShearMonodromy.shearMatrix,
    Published2.ShearMonodromy.turnMatrix, hz]

end Trace

end Teichmuller

end Published3
