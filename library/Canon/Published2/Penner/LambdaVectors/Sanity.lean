/-
Tests for the vectors that realise the lambda lengths of an ideal triangulation.
-/
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.Links2.Penner.PlaneVectors
import Canon.Published2.Penner.DevelopingMap
import Canon.Published2.Penner.Horocycle.Sanity
import Canon.Published2.Penner.LambdaVectors

/-!
# Tests for the vectors that realise lambda lengths

* The horocycles of two cusps joined by an edge are at the distance given by the lambda length of
  the edge (`exists_dist_eq_of_isLambdaVectors`), and the lambda lengths satisfy Ptolemy's relation
  (`abs_det_mul_eq`).
* Link with shear coordinates: the vectors are homogeneous coordinates of a developing map whose
  coordinates are the cross-ratios of the lambda lengths (`isDevelopingMap_of_isLambdaVectors`).
* The vectors matter up to sign and up to an isometry of the plane (`isLambdaVectors_smul_mulVec`).
* Examples: the coprime pairs of integers and the lambda lengths `1` along the Farey triangulation
  (`isLambdaVectors_farey`, `isLambdaVectors_farey_half`); not so with the coordinates exchanged,
  which reverses the orientation (`not_isLambdaVectors_farey_swap`), nor with other lambda lengths
  (`eq_one_of_isLambdaVectors_farey`).
-/

namespace Published2.Penner.LambdaVectorsSanity

open FareySet FareySet.IdealTriangulation Matrix
open scoped MatrixGroups

section General

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι} {y : ι → ℝ}
  {v : C → Fin 2 → ℝ}

private theorem det_swap (v w : Fin 2 → ℝ) : det (of ![v, w]) = -det (of ![w, v]) := by
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
  ring

/-- The signs of the determinants at a lifted square. -/
private theorem pos_of_isLiftedSquare (h : IsLambdaVectors T y v) {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) :
    0 < det (of ![v v₂, v v₃]) * det (of ![v v₃, v v₄]) * det (of ![v v₄, v v₂]) ∧
      0 < det (of ![v v₄, v v₁]) * det (of ![v v₁, v v₂]) * det (of ![v v₂, v v₄]) := by
  obtain ⟨h1, h2, e₁, e₂, e₃, e₄, e₅⟩ := hq
  refine ⟨h.2 v₂ v₃ v₄ (sbtw_trans_right h2 h1.cyclic_right).cyclic_right e₂ e₃ ?_,
    h.2 v₄ v₁ v₂ (sbtw_trans_right h1 h2.cyclic_right).cyclic_right e₄ e₁ e₅⟩
  rwa [Sym2.eq_swap]

/-- The two products of opposite sides of a lifted square have the same sign. -/
private theorem mul_pos_of_isLiftedSquare (h : IsLambdaVectors T y v) {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) :
    0 < det (of ![v v₁, v v₂]) * det (of ![v v₃, v v₄]) *
      (det (of ![v v₂, v v₃]) * det (of ![v v₁, v v₄])) := by
  obtain ⟨h1, h2⟩ := pos_of_isLiftedSquare h hq
  have h3 := mul_pos h1 h2
  rw [det_swap (v v₄) (v v₂), det_swap (v v₄) (v v₁)] at h3
  have h4 : det (of ![v v₂, v v₄]) ≠ 0 := right_ne_zero_of_mul h2.ne'
  have h5 : 0 < det (of ![v v₂, v v₄]) ^ 2 := by positivity
  by_contra h6
  nlinarith [mul_nonneg h5.le (neg_nonneg.2 (not_lt.1 h6))]

/-- The distance between the horocycles at the two ends of a lifted edge is given by its lambda
length. -/
theorem exists_dist_eq_of_isLambdaVectors (h : IsLambdaVectors T y v) {a b : C} {i : ι}
    (hi : T.label s(a, b) = some i) (hy : 0 < y i) :
    ∃ z ∈ horocycle (v a), ∃ z' ∈ horocycle (v b), dist z z' = |2 * Real.log (y i)| := by
  have h1 := h.1 a b i hi
  have h2 : det (of ![v a, v b]) ≠ 0 := fun h2 => by
    rw [h2, abs_zero] at h1
    exact hy.ne h1
  obtain ⟨z, hz, z', hz', hd⟩ := HorocycleSanity.exists_dist_eq h2
  refine ⟨z, hz, z', hz', hd.trans ?_⟩
  rw [← h1, Real.log_pow, Real.log_abs]
  norm_cast

/-- Ptolemy's relation: the lambda length of the other diagonal of a lifted square. -/
theorem abs_det_mul_eq (h : IsLambdaVectors T y v) {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) {e e₁ e₂ e₃ e₄ : ι} (he : T.label s(v₂, v₄) = some e)
    (h₁ : T.label s(v₁, v₂) = some e₁) (h₂ : T.label s(v₂, v₃) = some e₂)
    (h₃ : T.label s(v₃, v₄) = some e₃) (h₄ : T.label s(v₄, v₁) = some e₄) :
    |det (of ![v v₁, v v₃])| * y e = y e₁ * y e₃ + y e₂ * y e₄ := by
  have h1 := mul_pos_of_isLiftedSquare h hq
  have h2 : det (of ![v v₁, v v₃]) * det (of ![v v₂, v v₄]) =
      det (of ![v v₁, v v₂]) * det (of ![v v₃, v v₄]) +
        det (of ![v v₂, v v₃]) * det (of ![v v₁, v v₄]) := by
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
    ring
  rw [← h.1 _ _ _ he, ← h.1 _ _ _ h₁, ← h.1 _ _ _ h₂, ← h.1 _ _ _ h₃, ← h.1 _ _ _ h₄, ← abs_mul, h2,
    det_swap (v v₄), abs_neg, ← abs_mul, ← abs_mul]
  rcases mul_pos_iff.1 h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [abs_of_pos h3, abs_of_pos h4, abs_of_pos (add_pos h3 h4)]
  · rw [abs_of_neg h3, abs_of_neg h4, abs_of_neg (add_neg h3 h4)]
    ring

/-- Link with shear coordinates: the vectors are homogeneous coordinates of a developing map, with
the coordinates given by the lambda lengths. -/
theorem isDevelopingMap_of_isLambdaVectors (h : IsLambdaVectors T y v) (hy : ∀ i, 0 < y i)
    {x : {i : ι // T.IsInnerEdge i} → ℝ}
    (hx : ∀ (i : {i : ι // T.IsInnerEdge i}) (v₁ v₂ v₃ v₄ : C) (e₁ e₂ e₃ e₄ : ι),
      T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i.1 → T.label s(v₁, v₂) = some e₁ →
        T.label s(v₂, v₃) = some e₂ → T.label s(v₃, v₄) = some e₃ → T.label s(v₄, v₁) = some e₄ →
          x i = y e₄ * y e₂ / (y e₁ * y e₃)) :
    IsDevelopingMap T x v := by
  refine ⟨fun a b hab h0 => ?_, fun i v₁ v₂ v₃ v₄ hq hi => ?_⟩
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hab
    have h1 := h.1 a b i hi
    rw [h0, abs_zero] at h1
    exact (hy i).ne h1
  · obtain ⟨-, -, h₁, h₂, h₃, h₄, -⟩ := id hq
    obtain ⟨e₁, h₁⟩ := Option.isSome_iff_exists.1 h₁
    obtain ⟨e₂, h₂⟩ := Option.isSome_iff_exists.1 h₂
    obtain ⟨e₃, h₃⟩ := Option.isSome_iff_exists.1 h₃
    obtain ⟨e₄, h₄⟩ := Option.isSome_iff_exists.1 h₄
    rw [hx i v₁ v₂ v₃ v₄ e₁ e₂ e₃ e₄ hq hi h₁ h₂ h₃ h₄, ← h.1 _ _ _ h₁, ← h.1 _ _ _ h₂,
      ← h.1 _ _ _ h₃, ← h.1 _ _ _ h₄, det_swap (v v₄), abs_neg, mul_comm, ← abs_mul, ← abs_mul,
      ← abs_div]
    exact abs_of_pos (div_pos_iff.2 (mul_pos_iff.1 ((mul_comm _ _).trans_gt
      (mul_pos_of_isLiftedSquare h hq))))

/-- Other signs of the vectors and an isometry of the hyperbolic plane leave vectors that realise
the same lambda lengths. -/
theorem isLambdaVectors_smul_mulVec (h : IsLambdaVectors T y v) {s : C → ℝ} (hs : ∀ c, |s c| = 1)
    (g : SL(2, ℝ)) :
    IsLambdaVectors T y fun c => s c • ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v c) := by
  have hdet (a b : C) : det (of ![s a • ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v a),
      s b • ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v b)]) = s a * s b * det (of ![v a, v b]) := by
    rw [← det_mulVec_mulVec g (v a) (v b)]
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, Pi.smul_apply, smul_eq_mul]
    ring
  have hs2 (c : C) : s c * s c = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  refine ⟨fun a b i hi => ?_, fun a b c h1 h2 h3 h4 => ?_⟩
  · rw [hdet, abs_mul, abs_mul, hs, hs, one_mul, one_mul, h.1 a b i hi]
  · rw [hdet, hdet, hdet]
    refine (h.2 a b c h1 h2 h3 h4).trans_eq ?_
    linear_combination (-(det (of ![v a, v b]) * det (of ![v b, v c]) * det (of ![v c, v a]))) *
      (s b * s b * (s c * s c) * hs2 a + s c * s c * hs2 b + hs2 c)

end General

section Farey

open FareySet.Modular

private theorem det_coordinates (a b : Cusp) :
    Matrix.det (of ![![((vec a).1 : ℝ), (vec a).2], ![((vec b).1 : ℝ), (vec b).2]]) =
      (FareySet.Modular.det (vec a) (vec b) : ℤ) := by
  rw [det_fin_two, FareySet.Modular.det]
  simp only [of_apply, cons_val_zero, cons_val_one]
  push_cast
  ring

/-- Example: the coprime pairs of integers realise the lambda lengths `1` along the Farey
triangulation. -/
theorem isLambdaVectors_farey :
    IsLambdaVectors thricePuncturedSphere (fun _ => 1) fun c => ![((vec c).1 : ℝ), (vec c).2] := by
  refine ⟨fun a b i hi => ?_, fun a b c h _ _ _ => ?_⟩
  · rw [thricePuncturedSphere_label, sphereLabel_eq_some] at hi
    rw [det_coordinates]
    change _ = (1 : ℝ)
    exact_mod_cast hi.1
  · rw [det_coordinates, det_coordinates, det_coordinates]
    exact_mod_cast (sbtw_iff_det a b c).1 h

/-- Example: larger horocycles have smaller lambda lengths: the vectors divided by `2` realise
`1 / 4`. -/
theorem isLambdaVectors_farey_half :
    IsLambdaVectors thricePuncturedSphere (fun _ => 1 / 4)
      fun c => ![((vec c).1 : ℝ) / 2, (vec c).2 / 2] := by
  have hdet (a b : Cusp) : Matrix.det (of ![![((vec a).1 : ℝ) / 2, (vec a).2 / 2],
      ![((vec b).1 : ℝ) / 2, (vec b).2 / 2]]) =
      Matrix.det (of ![![((vec a).1 : ℝ), (vec a).2], ![((vec b).1 : ℝ), (vec b).2]]) / 4 := by
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
    ring
  refine ⟨fun a b i hi => ?_, fun a b c h h1 h2 h3 => ?_⟩
  · rw [hdet, abs_div, isLambdaVectors_farey.1 a b i hi]
    norm_num
  · rw [hdet, hdet, hdet]
    have h4 := isLambdaVectors_farey.2 a b c h h1 h2 h3
    beta_reduce at h4
    linarith

/-- Non-example: with the coordinates exchanged the orientation is reversed. -/
theorem not_isLambdaVectors_farey_swap :
    ¬ IsLambdaVectors thricePuncturedSphere (fun _ => 1)
      fun c => ![((vec c).2 : ℝ), (vec c).1] := by
  intro h
  have h0 : sbtw infty (ofRat 0) (ofRat 1) := sbtw_infty_ofRat (by norm_num)
  have h1 := h.2 _ _ _ h0 (by rw [IsEdge, thricePuncturedSphere_label, sphereLabel_infty_zero]; rfl)
    (by rw [IsEdge, thricePuncturedSphere_label, sphereLabel_zero_one]; rfl)
    (by rw [IsEdge, Sym2.eq_swap, thricePuncturedSphere_label, sphereLabel_infty_one]; rfl)
  beta_reduce at h1
  rw [vec_infty, vec_ofRat, vec_ofRat] at h1
  norm_num [det_fin_two] at h1

/-- No other lambda lengths belong to the coprime pairs of integers. -/
theorem eq_one_of_isLambdaVectors_farey {y : Fin 3 → ℝ}
    (h : IsLambdaVectors thricePuncturedSphere y fun c => ![((vec c).1 : ℝ), (vec c).2]) (i : Fin 3) :
    y i = 1 := by
  obtain ⟨s, hs⟩ := thricePuncturedSphere.exists_label_eq i
  induction s with
  | h a b => rw [← h.1 a b i hs, isLambdaVectors_farey.1 a b i hs]

end Farey

end Published2.Penner.LambdaVectorsSanity
