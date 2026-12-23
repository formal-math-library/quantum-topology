/-
Tests for the developing maps of an ideal triangulation.
-/
import Canon.Lemmas.Hyperbolic.ShapeParameter
import Canon.Lemmas.QuantumTeichmuller.SquareShadow
import Canon.Published2.Penner.DevelopingMap
import Canon.QuantumTeichmuller.HyperbolicShadow
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Tests for the developing maps of an ideal triangulation

* Link with the shear-bend parameters of a pleated surface (`isShearBendCoordinates_iff`): over the
  complex numbers these are the coordinates of an equivariant developing map.
* Only the points of the projective line matter, and these up to a projective transformation
  (`isDevelopingMap_smul_mulVec`).
* The coordinates determine the points of a face from those of the face next to it
  (`det_eq_zero_of_isLiftedSquare`).
* Examples: the square with the vertices `∞`, `-1`, `0`, `x` has the coordinate `x` at its diagonal
  (`isDevelopingMap_square`), and not `x⁻¹` (`not_isDevelopingMap_square`); constant maps are
  excluded (`not_isDevelopingMap_const`).
-/

namespace Published2.Penner.DevelopingMapSanity

open FareySet FareySet.IdealTriangulation Hyperbolic Matrix

section General

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {K : Type*} [Field K]

/-- The homogeneous coordinates of the point of the sphere with given homogeneous coordinates. -/
private theorem exists_homogeneousCoord_eq (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ homogeneousCoord ((OnePoint.equivProjectivization ℂ).symm
      (Projectivization.mk ℂ v hv)) = (v 0 / c, v 1 / c) := by
  rw [OnePoint.equivProjectivization_symm_apply_mk]
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i <;> assumption)
    refine ⟨v 0, h0, ?_⟩
    rw [if_pos h, h, div_self h0]
    simp [homogeneousCoord]
  · refine ⟨v 1, h, ?_⟩
    rw [if_neg h, div_self h, ← div_eq_inv_mul]
    rfl

/-- Link with pleated surfaces: the exponential shear-bend parameters of an enhanced homomorphism
are the coordinates of its cusp map, if this map is equivariant. -/
theorem isShearBendCoordinates_iff (T : IdealTriangulation G p cusp ι)
    (r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (x : {i : ι // T.IsInnerEdge i} → ℂ)
    {v : C → Fin 2 → ℂ} (hv : ∀ c, v c ≠ 0) :
    let z : C → OnePoint ℂ := fun c =>
      (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ (v c) (hv c))
    T.IsShearBendCoordinates r z x ↔
      (∀ (g : G) (c : C), z (g • c) = pslBoundary (r g) (z c)) ∧ IsDevelopingMap T x v := by
  intro z
  choose c hc hz using fun a => exists_homogeneousCoord_eq (v a) (hv a)
  have hb (a b : C) : idealBracket (z a) (z b) = det (of ![v a, v b]) / (c a * c b) := by
    rw [idealBracket, hz, hz, det_fin_two]
    simp only [of_apply, cons_val_zero, cons_val_one]
    ring
  have hne (a b : C) : z a ≠ z b ↔ det (of ![v a, v b]) ≠ 0 := by
    rw [ne_eq, ← idealBracket_eq_zero_iff, hb, div_eq_zero_iff,
      or_iff_left (mul_ne_zero (hc a) (hc b))]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · exact forall₂_congr fun a b => imp_congr Iff.rfl (hne a b)
  · refine forall_congr' fun i => forall_congr' fun v₁ => forall₃_congr fun v₂ v₃ v₄ => ?_
    refine imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
    rw [shearBendRatio, hb, hb, hb, hb]
    have hs (a b : C) : det (of ![v a, v b]) = -det (of ![v b, v a]) := by
      simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
      ring
    refine Eq.congr_right ?_
    rw [hs v₃ v₂, hs v₃ v₄]
    have h1 := hc v₁
    have h2 := hc v₂
    have h3 := hc v₃
    have h4 := hc v₄
    field_simp

/-- Other homogeneous coordinates of the points, and a projective transformation of the line, leave
a developing map with the same coordinates. -/
theorem isDevelopingMap_smul_mulVec {T : IdealTriangulation G p cusp ι}
    {x : {i : ι // T.IsInnerEdge i} → K} {v : C → Fin 2 → K} (h : IsDevelopingMap T x v) {s : C → K}
    (hs : ∀ c, s c ≠ 0) {g : Matrix (Fin 2) (Fin 2) K} (hg : det g ≠ 0) :
    IsDevelopingMap T x fun c => s c • (g *ᵥ v c) := by
  have hdet (a b : C) : det (of ![s a • (g *ᵥ v a), s b • (g *ᵥ v b)]) =
      s a * s b * det g * det (of ![v a, v b]) := by
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, Pi.smul_apply, smul_eq_mul,
      mulVec_fin_two]
    ring
  refine ⟨fun a b hab => ?_, fun i v₁ v₂ v₃ v₄ hq hl => ?_⟩
  · rw [hdet]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hs a) (hs b)) hg) (h.1 a b hab)
  · rw [h.2 i v₁ v₂ v₃ v₄ hq hl]
    simp only [hdet]
    have h1 := hs v₁
    have h2 := hs v₂
    have h3 := hs v₃
    have h4 := hs v₄
    field_simp

/-- The coordinates determine the points of a face from those of the face next to it: if two
developing maps with the same coordinates agree at three vertices of a lifted square, then they do
at the fourth. -/
theorem det_eq_zero_of_isLiftedSquare {T : IdealTriangulation G p cusp ι}
    {x : {i : ι // T.IsInnerEdge i} → K} {v w : C → Fin 2 → K} (h : IsDevelopingMap T x v)
    (h' : IsDevelopingMap T x w) {i : {i : ι // T.IsInnerEdge i}} {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i.1) (h₁ : v v₁ = w v₁)
    (h₂ : v v₂ = w v₂) (h₄ : v v₄ = w v₄) : det (of ![v v₃, w v₃]) = 0 := by
  obtain ⟨-, -, e₁, e₂, e₃, e₄, e₅⟩ := id hq
  have hx := (h.2 i v₁ v₂ v₃ v₄ hq hi).symm.trans (h'.2 i v₁ v₂ v₃ v₄ hq hi)
  have d₁ := h.1 _ _ e₁
  have d₃ := h.1 _ _ e₃
  have d₃' := h'.1 _ _ e₃
  have d₄ := h.1 _ _ e₄
  have d₅ := h.1 _ _ e₅
  rw [← h₁, ← h₂, ← h₄] at hx
  rw [← h₄] at d₃'
  have d₄' : det (of ![v v₁, v v₄]) ≠ 0 := by
    intro h0
    apply d₄
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one] at h0 ⊢
    linear_combination -h0
  rw [div_eq_div_iff (mul_ne_zero d₁ d₃) (mul_ne_zero d₁ d₃')] at hx
  refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero (mul_ne_zero d₁ d₄') d₅)
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one] at hx ⊢
  linear_combination -hx

end General

section Square

open FareySet.Polygon

attribute [local instance] sbtwDecidable

variable {K : Type*} [Field K]

/-- Example: the vertices `∞, -1, 0, x` give the diagonal of the square the coordinate `x`. -/
theorem isDevelopingMap_square {x : K} (h0 : x ≠ 0) :
    IsDevelopingMap (square true) (fun _ => x) ![![1, 0], ![-1, 1], ![0, 1], ![x, 1]] := by
  refine ⟨fun a b hab => ?_, fun i v₁ v₂ v₃ v₄ hq hi => ?_⟩
  · simp only [IsEdge, square_label] at hab
    revert hab
    fin_cases a <;> fin_cases b <;> intro hab <;>
      first
      | exact absurd hab (by decide)
      | simp [det_fin_two, h0]
  · obtain ⟨i, hi'⟩ := i
    obtain rfl := (square_isInnerEdge_iff true i).1 hi'
    rw [square_label] at hi
    change squareLabel true v₂ v₄ = some 4 at hi
    obtain ⟨h1, h2, -⟩ := hq
    have hv : v₂ = 1 + v₁ ∧ v₃ = 2 + v₁ ∧ v₄ = 3 + v₁ := by
      clear hi
      revert v₁ v₂ v₃ v₄
      decide
    obtain ⟨rfl, rfl, rfl⟩ := hv
    fin_cases v₁
    · exact absurd hi (by decide)
    · change x = det (of ![![0, 1], ![x, 1]]) * det (of ![![-1, 1], ![1, 0]]) /
        (det (of ![![-1, 1], ![0, 1]]) * det (of ![![x, 1], ![1, 0]]))
      simp [det_fin_two]
    · exact absurd hi (by decide)
    · change x = det (of ![![1, 0], ![-1, 1]]) * det (of ![![x, 1], ![0, 1]]) /
        (det (of ![![x, 1], ![1, 0]]) * det (of ![![-1, 1], ![0, 1]]))
      simp [det_fin_two]

/-- Non-example: the vertices `∞, -1, 0, 2` do not give the diagonal the coordinate `1 / 2`. -/
theorem not_isDevelopingMap_square :
    ¬ IsDevelopingMap (K := ℚ) (square true) (fun _ => 1 / 2)
      ![![1, 0], ![-1, 1], ![0, 1], ![2, 1]] := by
  intro h
  have h1 := h.2 ⟨4, (square_isInnerEdge_iff true 4).2 rfl⟩ 3 0 1 2 square_isLiftedSquare
    (by rw [square_label]; rfl)
  change (1 / 2 : ℚ) = det (of ![![1, 0], ![-1, 1]]) * det (of ![![2, 1], ![0, 1]]) /
    (det (of ![![2, 1], ![1, 0]]) * det (of ![![-1, 1], ![0, 1]])) at h1
  norm_num [det_fin_two] at h1

/-- Non-example: the map that sends all cusps to `∞` is no developing map, though all cross-ratios,
being quotients of zeros, have the value `0`. -/
theorem not_isDevelopingMap_const :
    ¬ IsDevelopingMap (K := ℚ) (square true) (fun _ => 0) fun _ => ![1, 0] := by
  intro h
  refine h.1 0 1 ?_ (by simp [det_fin_two])
  simp only [IsEdge, square_label]
  decide

end Square

end Published2.Penner.DevelopingMapSanity
