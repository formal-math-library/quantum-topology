/-
The signs of lifts of decorations along triangles.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Edges
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Decoration
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.LocalIdentities

/-!
# Rigidity of lifts

Two systems of vectors whose determinants have equal squares differ on each triangle by the ratio
of the products of the three determinants, a sign.  By the relation of Plücker it is the same on
the triangles of one tetrahedron, and it is the same on all triangles at a vertex of a complex with
connected stars.  Equal signs on two triangles determine the square of the determinant of the two
remaining points.  This extends lifts across moves.

## Main definitions

* `SpineCalculus.TetComplex.triangleSign`: the sign of a triangle.

## Main results

* `SpineCalculus.TetComplex.sq_det2_of_triangleSign_eq`: the sixth of six squares.
* `SpineCalculus.TetComplex.sq_det2_bipyramid`: the tenth of ten squares.
* `SpineCalculus.TetComplex.exists_sq_det2_fourth`: a fourth vector.
* `SpineCalculus.TetComplex.Decoration.IsLift.triangleSign_eq_of_vertex_eq`: constancy at a
  vertex.
-/

noncomputable section

open QuantumHyperbolic
open scoped Classical

namespace SpineCalculus.TetComplex

open Dilogarithm

variable {ι : Type*} {W U : ι → Fin 2 → ℂ}

/-- The quotient of the products of the determinants of two systems of vectors along a
triangle. -/
def triangleSign (W U : ι → Fin 2 → ℂ) (a b c : ι) : ℂ :=
  det2 (W a) (W b) * det2 (W b) (W c) * det2 (W c) (W a) /
    (det2 (U a) (U b) * det2 (U b) (U c) * det2 (U c) (U a))

/-- The sign of a triangle does not depend on the order of its last two vertices. -/
theorem triangleSign_swap (W U : ι → Fin 2 → ℂ) (a b c : ι) :
    triangleSign W U a c b = triangleSign W U a b c := by
  have h : ∀ X : ι → Fin 2 → ℂ, det2 (X a) (X c) * det2 (X c) (X b) * det2 (X b) (X a) =
      -(det2 (X a) (X b) * det2 (X b) (X c) * det2 (X c) (X a)) := fun X => by
    rw [det2_comm (X c) (X a), det2_comm (X b) (X c), det2_comm (X a) (X b)]
    ring
  rw [triangleSign, triangleSign, h, h, neg_div_neg_eq]

/-- Four vectors with the six squares equal have equal signs on two triangles. -/
theorem triangleSign_eq_of_four {W U : Fin 4 → Fin 2 → ℂ}
    (hsq : ∀ a b, a ≠ b → det2 (W a) (W b) ^ 2 = det2 (U a) (U b) ^ 2)
    (hne : ∀ a b, a ≠ b → det2 (U a) (U b) ≠ 0) :
    triangleSign W U 0 1 2 = triangleSign W U 0 1 3 := by
  let P : (Fin 4 → Fin 2 → ℂ) → Fin 3 → ℂ := fun X => ![det2 (X 0) (X 1) * det2 (X 2) (X 3),
    det2 (X 1) (X 2) * det2 (X 0) (X 3), -(det2 (X 0) (X 2) * det2 (X 1) (X 3))]
  have hP : ∀ X, P X 0 ^ 1 + P X 1 ^ 1 + P X 2 ^ 1 = 0 := fun X => by
    simp only [P, pow_one, Matrix.cons_val]
    linear_combination det2_plucker (X 0) (X 1) (X 2) (X 3)
  obtain ⟨s, -, hs⟩ := eq_mul_of_sq_eq (N := 1) odd_one (x := P U) (y := P W)
    (fun i => by fin_cases i <;> simp [P, hne])
    (fun i => by fin_cases i <;> simp [P, mul_pow, hsq]) (hP U) (hP W)
  have h1 := hs 1
  have h2 := hs 2
  simp only [P, Matrix.cons_val] at h1 h2
  have hs2 : s ^ 2 = 1 := by
    have h := congrArg (· ^ 2) h1
    simp only [mul_pow, hsq 1 2 (by decide), hsq 0 3 (by decide)] at h
    exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 (hne 1 2 (by decide)))
      (pow_ne_zero 2 (hne 0 3 (by decide)))) (by linear_combination -h)
  have h01 := hsq 0 1 (by decide)
  have h12 := hsq 1 2 (by decide)
  have h02 := hsq 0 2 (by decide)
  have n01 := hne 0 1 (by decide)
  have n12 := hne 1 2 (by decide)
  have n02 := hne 2 0 (by decide)
  have n13 := hne 1 3 (by decide)
  have n30 := hne 3 0 (by decide)
  set A := det2 (W 0) (W 1) * det2 (W 1) (W 2) * det2 (W 2) (W 0) with hA
  set B := det2 (W 0) (W 1) * det2 (W 1) (W 3) * det2 (W 3) (W 0) with hB
  set A' := det2 (U 0) (U 1) * det2 (U 1) (U 2) * det2 (U 2) (U 0) with hA'
  set B' := det2 (U 0) (U 1) * det2 (U 1) (U 3) * det2 (U 3) (U 0) with hB'
  have hAA : A ^ 2 = A' ^ 2 := by simp only [hA, hA', mul_pow, hsq, ne_eq, Fin.reduceEq,
    not_false_eq_true]
  have hAB : A * B = A' * B' := by
    simp only [hA, hB, hA', hB', det2_comm (W 0) (W 2), det2_comm (W 0) (W 3),
      det2_comm (U 0) (U 2), det2_comm (U 0) (U 3)]
    linear_combination (-(det2 (W 0) (W 1) ^ 2 * (det2 (W 1) (W 2) * det2 (W 0) (W 3)))) * h2 +
      (det2 (W 0) (W 1) ^ 2 * (s * (det2 (U 0) (U 2) * det2 (U 1) (U 3)))) * h1 +
      (det2 (W 0) (W 1) ^ 2 * (det2 (U 1) (U 2) * det2 (U 0) (U 3)) *
        (det2 (U 0) (U 2) * det2 (U 1) (U 3))) * hs2 +
      (det2 (U 1) (U 2) * det2 (U 0) (U 3) * (det2 (U 0) (U 2) * det2 (U 1) (U 3))) * h01
  have hA0 : A' ≠ 0 := mul_ne_zero (mul_ne_zero n01 n12) n02
  have hB0 : B' ≠ 0 := mul_ne_zero (mul_ne_zero n01 n13) n30
  have hA1 : A ≠ 0 := fun h => hA0 ((pow_eq_zero_iff two_ne_zero).1
    (by rw [← hAA, h, zero_pow two_ne_zero]))
  show A / A' = B / B'
  rw [div_eq_div_iff hA0 hB0]
  refine mul_left_cancel₀ hA1 ?_
  linear_combination B' * hAA - A' * hAB

/-- Vectors with equal squares along a tetrahedron have equal signs on two triangles at one
edge. -/
theorem triangleSign_eq (hsq : ∀ a b, a ≠ b → det2 (W a) (W b) ^ 2 = det2 (U a) (U b) ^ 2)
    (hne : ∀ a b, a ≠ b → det2 (U a) (U b) ≠ 0) {i a b c : ι} (hia : i ≠ a) (hib : i ≠ b)
    (hic : i ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triangleSign W U i a b = triangleSign W U i a c := by
  have hinj : Function.Injective ![i, a, b, c] := fun x y h => by
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact triangleSign_eq_of_four (W := W ∘ ![i, a, b, c]) (U := U ∘ ![i, a, b, c])
    (fun _ _ h => hsq _ _ (hinj.ne h)) (fun _ _ h => hne _ _ (hinj.ne h))

/-- With equal signs on the triangles `012` and `023` five equal squares give the sixth. -/
theorem sq_det2_of_triangleSign_eq {W U : Fin 4 → Fin 2 → ℂ}
    (hsq : ∀ a b, a < b → (a, b) ≠ (1, 3) → det2 (W a) (W b) ^ 2 = det2 (U a) (U b) ^ 2)
    (hne : ∀ a b, a < b → (a, b) ≠ (1, 3) → det2 (U a) (U b) ≠ 0)
    (h : triangleSign W U 0 1 2 = triangleSign W U 0 2 3) :
    det2 (W 1) (W 3) ^ 2 = det2 (U 1) (U 3) ^ 2 := by
  have h01 := hsq 0 1 (by decide) (by decide)
  have h02 := hsq 0 2 (by decide) (by decide)
  have h03 := hsq 0 3 (by decide) (by decide)
  have h12 := hsq 1 2 (by decide) (by decide)
  have h23 := hsq 2 3 (by decide) (by decide)
  have n01 := hne 0 1 (by decide) (by decide)
  have n02 := hne 0 2 (by decide) (by decide)
  have n03 := hne 0 3 (by decide) (by decide)
  have n12 := hne 1 2 (by decide) (by decide)
  have n23 := hne 2 3 (by decide) (by decide)
  simp only [triangleSign, det2_comm (W 0) (W 2), det2_comm (W 0) (W 3), det2_comm (U 0) (U 2),
    det2_comm (U 0) (U 3)] at h
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero n01 n12) (neg_ne_zero.2 n02))
    (mul_ne_zero (mul_ne_zero n02 n23) (neg_ne_zero.2 n03))] at h
  set e01 := det2 (W 0) (W 1)
  set e02 := det2 (W 0) (W 2)
  set e03 := det2 (W 0) (W 3)
  set e12 := det2 (W 1) (W 2)
  set e23 := det2 (W 2) (W 3)
  set d01 := det2 (U 0) (U 1)
  set d02 := det2 (U 0) (U 2)
  set d03 := det2 (U 0) (U 3)
  set d12 := det2 (U 1) (U 2)
  set d23 := det2 (U 2) (U 3)
  have hX : e01 * e12 * (e23 * e03) = d01 * d12 * (d23 * d03) := by
    have m02 : e02 ≠ 0 := fun e => pow_ne_zero 2 n02 (by rw [← h02, e, zero_pow two_ne_zero])
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero m02 n02) n23) n03) ?_
    linear_combination (e23 * e03) * h + e02 * d02 * d01 * d12 * (e23 ^ 2 * h03 + d03 ^ 2 * h23)
  have hp := det2_plucker (W 0) (W 1) (W 2) (W 3)
  have hq := det2_plucker (U 0) (U 1) (U 2) (U 3)
  refine mul_left_cancel₀ (pow_ne_zero 2 n02) ?_
  linear_combination -(det2 (W 1) (W 3) ^ 2) * h02 -
    (e01 * e23 + e12 * e03 + e02 * det2 (W 1) (W 3)) * hp +
    (d01 * d23 + d12 * d03 + d02 * det2 (U 1) (U 3)) * hq +
    (e23 ^ 2 * h01 + d01 ^ 2 * h23 + e03 ^ 2 * h12 + d12 ^ 2 * h03 + 2 * hX)

/-- Five vectors: nine equal squares give that of the axis. -/
theorem sq_det2_bipyramid {W U : Fin 5 → Fin 2 → ℂ}
    (hsq : ∀ a b, a < b → (a, b) ≠ (1, 3) → det2 (W a) (W b) ^ 2 = det2 (U a) (U b) ^ 2)
    (hne : ∀ a b, a < b → (a, b) ≠ (1, 3) → det2 (U a) (U b) ≠ 0) :
    det2 (W 1) (W 3) ^ 2 = det2 (U 1) (U 3) ^ 2 := by
  have step : ∀ τ : Fin 4 → Fin 5, (∀ p q, p ≠ q → τ p ≠ τ q) →
      (∀ p q, τ p < τ q → (τ p, τ q) ≠ (1, 3)) →
      triangleSign W U (τ 0) (τ 1) (τ 2) = triangleSign W U (τ 0) (τ 1) (τ 3) := by
    intro τ hτ h13
    refine triangleSign_eq_of_four (W := W ∘ τ) (U := U ∘ τ) (fun a b hab => ?_) fun a b hab => ?_
    · rcases lt_or_gt_of_ne (hτ a b hab) with h | h
      · exact hsq _ _ h (h13 _ _ h)
      · simp only [Function.comp_apply]
        rw [det2_comm, neg_sq, hsq _ _ h (h13 _ _ h), det2_comm (U (τ a)), neg_sq]
    · rcases lt_or_gt_of_ne (hτ a b hab) with h | h
      · exact hne _ _ h (h13 _ _ h)
      · rw [Function.comp_apply, Function.comp_apply, det2_comm, neg_ne_zero]
        exact hne _ _ h (h13 _ _ h)
  have hlt : ∀ p q : Fin 4, p < q → (p, q) ≠ (1, 3) → (p.castSucc, q.castSucc) ≠ (1, 3) := by
    decide
  refine sq_det2_of_triangleSign_eq (W := W ∘ Fin.castSucc) (U := U ∘ Fin.castSucc)
    (fun a b h hab => hsq _ _ (Fin.castSucc_lt_castSucc_iff.2 h) (hlt a b h hab))
    (fun a b h hab => hne _ _ (Fin.castSucc_lt_castSucc_iff.2 h) (hlt a b h hab)) ?_
  have h1 := step ![0, 2, 1, 4] (by decide) (by decide)
  have h2 := step ![0, 2, 4, 3] (by decide) (by decide)
  exact (triangleSign_swap W U 0 1 2).symm.trans (h1.trans h2)

/-- Three equal squares can be completed by a fourth vector. -/
theorem exists_sq_det2_fourth {W U : Fin 4 → Fin 2 → ℂ}
    (hsq : ∀ a b, a < b → b ≠ 3 → det2 (U a) (U b) ^ 2 = det2 (W a) (W b) ^ 2)
    (hne : ∀ a b, a < b → b ≠ 3 → det2 (W a) (W b) ≠ 0) :
    ∃ u, ∀ a, a ≠ 3 → det2 (U a) u ^ 2 = det2 (W a) (W 3) ^ 2 := by
  have h01 := hsq 0 1 (by decide) (by decide)
  have h02 := hsq 0 2 (by decide) (by decide)
  have h12 := hsq 1 2 (by decide) (by decide)
  have n01 := hne 0 1 (by decide) (by decide)
  have m02 : det2 (U 0) (U 2) ≠ 0 := fun e =>
    pow_ne_zero 2 (hne 0 2 (by decide) (by decide)) (by rw [← h02, e, zero_pow two_ne_zero])
  have m12 : det2 (U 1) (U 2) ≠ 0 := fun e =>
    pow_ne_zero 2 (hne 1 2 (by decide) (by decide)) (by rw [← h12, e, zero_pow two_ne_zero])
  set σ : ℂ := det2 (W 1) (W 2) / det2 (U 1) (U 2) * (det2 (W 0) (W 2) / det2 (U 0) (U 2)) with hσ
  have hσ2 : σ ^ 2 = 1 := by
    rw [hσ, mul_pow, div_pow, div_pow, h12, h02,
      div_self (pow_ne_zero 2 (hne 1 2 (by decide) (by decide))),
      div_self (pow_ne_zero 2 (hne 0 2 (by decide) (by decide))), one_mul]
  let u : Fin 2 → ℂ := fun i =>
    (det2 (W 3) (W 1) * U 0 i + σ * det2 (W 0) (W 3) * U 1 i) / det2 (W 0) (W 1)
  have hu : ∀ x, det2 x u = (det2 (W 3) (W 1) * det2 x (U 0) +
      σ * det2 (W 0) (W 3) * det2 x (U 1)) / det2 (W 0) (W 1) := fun x => by
    simp only [u, det2]
    ring
  have hself : ∀ x : Fin 2 → ℂ, det2 x x = 0 := fun x => by simp [det2, mul_comm]
  refine ⟨u, fun a ha => ?_⟩
  rw [hu]
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, hself, mul_zero, zero_add, div_pow, mul_pow, hσ2, h01]
    field_simp
  · simp only [Fin.mk_one, Fin.isValue, hself, mul_zero, add_zero, div_pow, mul_pow,
      det2_comm (U 0) (U 1), neg_sq, h01, det2_comm (W 1) (W 3)]
    field_simp
  · have e : (det2 (W 3) (W 1) * det2 (U 2) (U 0) + σ * det2 (W 0) (W 3) * det2 (U 2) (U 1)) /
        det2 (W 0) (W 1) = det2 (W 0) (W 2) / det2 (U 0) (U 2) * det2 (W 2) (W 3) := by
      rw [hσ, det2_comm (W 1) (W 3), det2_comm (U 0) (U 2), det2_comm (U 1) (U 2)]
      field_simp
      linear_combination det2 (W 1) (W 3) * h02 -
        det2 (W 0) (W 2) * det2_plucker (W 0) (W 1) (W 2) (W 3)
    simp only [Fin.reduceFinMk, Fin.isValue, e, mul_pow, div_pow, h02,
      div_self (pow_ne_zero 2 (hne 0 2 (by decide) (by decide))), one_mul]
  · exact absurd rfl ha

variable {K : TetComplex} {D : K.Decoration} {V : K.Vertex → Fin 2 → ℂ}

/-- The sign of a triangle at a corner: the vectors carried to the corner against those of a
lift. -/
def cornerSign (D : K.Decoration) (V : K.Vertex → Fin 2 → ℂ) (t : K.Tet) (i a b : Fin 4) : ℂ :=
  triangleSign (D.carriedPoint t i) (fun j => V (K.vertex t j)) i a b

/-- The triangles at one corner have one sign. -/
theorem Decoration.IsLift.cornerSign_eq (hV : D.IsLift V) (hD : D.IsFull) (t : K.Tet)
    {i a b a' b' : Fin 4} (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) (hia' : i ≠ a')
    (hib' : i ≠ b') (hab' : a' ≠ b') : cornerSign D V t i a b = cornerSign D V t i a' b' := by
  have hstep : ∀ {a b c : Fin 4}, i ≠ a → i ≠ b → i ≠ c → a ≠ b → a ≠ c →
      cornerSign D V t i a b = cornerSign D V t i a c := fun {a b c} hia hib hic hab hac => by
    rcases eq_or_ne b c with rfl | hbc
    · rfl
    · exact triangleSign_eq (fun x y h => (D.sq_det2_carriedPoint t i h).trans (hV t x y h).symm)
        (fun x y h => hV.det2_ne_zero hD t h) hia hib hic hab hac hbc
  have hswap : ∀ a b, cornerSign D V t i a b = cornerSign D V t i b a := fun a b =>
    (triangleSign_swap _ _ _ _ _).symm
  rcases eq_or_ne a a' with rfl | h
  · exact hstep hia hib hib' hab hab'
  · calc _ = cornerSign D V t i a a' := hstep hia hib hia' hab h
      _ = cornerSign D V t i a' a := hswap _ _
      _ = _ := hstep hia' hia hib' h.symm hab'

/-- The other side of a face of a tetrahedron. -/
theorem exists_otherSide (K : TetComplex) (t : K.Tet) (a : Fin 4) :
    ∃ (u : K.Tet) (φ : Equiv.Perm (Fin 4)), (u, φ a) ≠ (t, a) ∧
      K.faceOf u (φ a) = K.faceOf t a ∧ (∀ b, b ≠ a → K.vertex u (φ b) = K.vertex t b) ∧
      ∀ b c, b ≠ c → b ≠ a → c ≠ a → K.edge u (φ b) (φ c) = K.edge t b c := by
  obtain ⟨⟨f, s⟩, h⟩ := K.side.surjective (t, a)
  obtain rfl : (K.side (f, s)).1 = t := by rw [h]
  obtain rfl : (K.side (f, s)).2 = a := by rw [h]
  cases s
  · refine ⟨(K.side (f, true)).1, K.perm f, ?_, ?_, K.vertex_perm f, K.edge_perm f⟩
    · rw [K.perm_apex]
      exact fun e => Bool.noConfusion (Prod.ext_iff.1 (K.side.injective e)).2
    · simp [TetComplex.faceOf, K.perm_apex]
  · have hne : ∀ b, b ≠ (K.side (f, true)).2 → (K.perm f).symm b ≠ (K.side (f, false)).2 :=
      fun b hb e => hb (by rw [← (K.perm f).apply_symm_apply b, e, K.perm_apex])
    refine ⟨(K.side (f, false)).1, (K.perm f).symm, ?_, ?_, fun b hb => ?_, fun b c hbc hb hc => ?_⟩
    · rw [← K.perm_apex, Equiv.symm_apply_apply]
      exact fun e => Bool.noConfusion (Prod.ext_iff.1 (K.side.injective (e.trans
        (Prod.ext rfl (K.perm_apex f))))).2
    · rw [← K.perm_apex, Equiv.symm_apply_apply, K.perm_apex]
      simp [TetComplex.faceOf]
    · rw [← K.vertex_perm f _ (hne b hb), Equiv.apply_symm_apply]
    · rw [← K.edge_perm f _ _ ((K.perm f).symm.injective.ne hbc) (hne b hb) (hne c hc),
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The carried vectors of a corner agree on the two sides of a face at it. -/
theorem Decoration.carriedPoint_otherSide (D : K.Decoration) {t u : K.Tet}
    {φ : Equiv.Perm (Fin 4)} {a : Fin 4} (hv : ∀ b, b ≠ a → K.vertex u (φ b) = K.vertex t b)
    (he : ∀ b c, b ≠ c → b ≠ a → c ≠ a → K.edge u (φ b) (φ c) = K.edge t b c) {i c : Fin 4}
    (hi : i ≠ a) (hc : c ≠ a) : D.carriedPoint u (φ i) (φ c) = D.carriedPoint t i c := by
  unfold Decoration.carriedPoint
  rcases eq_or_ne i c with rfl | hic
  · rw [if_pos rfl, if_pos rfl, hv i hi]
  · rw [if_neg (φ.injective.ne hic), if_neg hic, hv i hi, hv c hc, he i c hic hi hc]

/-- On a complex with connected stars the triangles at one vertex have one sign. -/
theorem Decoration.IsLift.triangleSign_eq_of_vertex_eq (hV : D.IsLift V) (hD : D.IsFull)
    (hK : K.HasConnectedStars) {t u : K.Tet} {i j a b a' b' : Fin 4}
    (hv : K.vertex t i = K.vertex u j) (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) (hja : j ≠ a')
    (hjb : j ≠ b') (hab' : a' ≠ b') : cornerSign D V t i a b = cornerSign D V u j a' b' := by
  let R : K.Tet × Fin 4 → K.Tet × Fin 4 → Prop := fun x y =>
    ∀ a b a' b', x.2 ≠ a → x.2 ≠ b → a ≠ b → y.2 ≠ a' → y.2 ≠ b' → a' ≠ b' →
      cornerSign D V x.1 x.2 a b = cornerSign D V y.1 y.2 a' b'
  suffices ∀ x y, Relation.EqvGen _ x y → R x y from
    this (t, i) (u, j) (hK (t, i) (u, j) hv) a b a' b' hia hib hab hja hjb hab'
  have h4 : ∀ i k : Fin 4, i ≠ k → ∃ a b, a ≠ b ∧ i ≠ a ∧ i ≠ b ∧ k ≠ a ∧ k ≠ b := by decide
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    obtain ⟨f, hx, hne, rfl⟩ := hxy
    obtain ⟨t, i⟩ := x
    obtain rfl : t = (K.side (f, false)).1 := hx
    intro a b a' b' hxa hxb hab hya hyb hab'
    obtain ⟨p, q, hpq, hip, hiq, hkp, hkq⟩ := h4 i _ hne
    have hP := (K.perm f).injective
    refine (hV.cornerSign_eq hD _ hxa hxb hab hip hiq hpq).trans (Eq.trans ?_
      (hV.cornerSign_eq hD _ (hP.ne hip) (hP.ne hiq) (hP.ne hpq) hya hyb hab'))
    have hpt := fun c (hc : c ≠ (K.side (f, false)).2) =>
      D.carriedPoint_otherSide (K.vertex_perm f) (K.edge_perm f) hne hc
    simp only [cornerSign, triangleSign, hpt i hne, hpt p hkp.symm, hpt q hkq.symm,
      K.vertex_perm f i hne,
      K.vertex_perm f p hkp.symm, K.vertex_perm f q hkq.symm]
  | refl x => exact fun a b a' b' h1 h2 h3 h4 h5 h6 => hV.cornerSign_eq hD _ h1 h2 h3 h4 h5 h6
  | symm x y _ ih => exact fun a b a' b' h1 h2 h3 h4 h5 h6 =>
      (ih a' b' a b h4 h5 h6 h1 h2 h3).symm
  | trans x y z _ _ ih ih' =>
    intro a b a' b' h1 h2 h3 k1 k2 k3
    obtain ⟨k, hk⟩ := exists_ne y.2
    obtain ⟨p, q, hpq, hp, hq, -, -⟩ := h4 y.2 k hk.symm
    exact (ih a b p q h1 h2 h3 hp hq hpq).trans (ih' p q a' b' hp hq hpq k1 k2 k3)

end SpineCalculus.TetComplex

end
