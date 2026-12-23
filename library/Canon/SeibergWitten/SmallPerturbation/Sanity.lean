/-
Tests of the chamber of small perturbations.
-/
import Canon.SeibergWitten.SmallPerturbation
import Canon.SeibergWitten.Chamber.Sanity
import Canon.Lemmas.SeibergWitten.CurvatureAffine
import Canon.Lemmas.SeibergWitten.SmallPerturbationWall

/-!
# Tests for the chamber of small perturbations

* The chamber of small perturbations (`SeibergWitten.smallPerturbations`) is a part of the
  restricted perturbation space; it contains the zero form exactly when the zero form lies off
  the wall, and is empty otherwise, as for the spin-c structure of a field of the frame.  The
  multiple `s` with `F_A + i η = s F_A'` is determined by `η`.
* It is convex, and it lies in one chamber, the chamber of the zero form: two small
  perturbations are joined by a segment of small perturbations.
* The wall.  For a point `w` of the wall, a closed form `η` is small exactly when the zero form
  lies off the wall and `η + s • w` lies on the wall for some `s > 0`.  So the chamber of small
  perturbations is determined by the closed forms and the wall, and on a compact manifold the
  metric does not matter.
* The source's description.  Where the wall is an affine hyperplane `p = a` of the closed forms
  which does not pass through zero, as on a closed manifold with first Betti number one and a
  class `c(σ)` which is not torsion, the small perturbations are the closed forms `η` with
  `p η / a < 1`, and the restricted perturbations are the small ones and those of the other
  chamber, with `1 < p η / a`.
* Link with the chambers of an orientation.  For a point `η₀` of the wall the chamber of small
  perturbations lies in the positive chamber for the form `-η₀` (`SeibergWitten.chamber`); so
  the count `sw^+ (σ)` for this orientation (`SeibergWitten.IsChamberCount`) is the count of
  monopoles of every suitable small perturbation.
* The source's case.  On the half-turn manifold, whose first Betti number is one, for the
  spin-c structure of its pillowcase field, whose class `c(σ)` is not torsion, the chamber of
  small perturbations is the open half-space of the closed forms of period less than `a > 0`,
  the period of the wall; it is the chamber which contains the zero form, and the restricted
  perturbations are the small ones and those of period greater than `a`.  The multiples `r ω`
  of the form `ω = -F_{A₀} / i` are small exactly for `r < 1`, the class of `F_A + i r ω` being
  `1 - r` times the class of `F_A`; the forms `r θ¹ ∧ θ²`, `r ≤ 0`, are small and the large
  perturbations `r ⋆dx₀` are not.  The chamber is the same for every positively oriented frame
  and every smooth field of the class.  For the field `e 0` of the twisted frame, whose class
  is torsion, no perturbation is small.
* On the flat three-torus, whose first Betti number is three, for the spin-c structure of the
  pillowcase field, whose class `c(σ)` is not zero: the multiples `t F` of the curvature form
  are small exactly for `-1 < t`, and `-2 F` lies in the chamber of the zero form without being
  small.  For the class of a coordinate field the chamber of small perturbations is empty, for
  every positively oriented frame and field of the class, although this class has suitable
  perturbations.
-/

namespace SeibergWitten

open scoped Manifold ContDiff
open Set Module Manifold MeasureTheory

universe u

section Chamber

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The chamber of small perturbations is a part of the restricted perturbation space: a closed
form `η` for which the class of `F_A + i η` is a positive multiple of a non-zero class does not
lie on the wall. -/
theorem smallPerturbations_subset (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ) :
    smallPerturbations he u k ⊆ restrictedPerturbations he u k := by
  rintro η ⟨hη, h0, s, hs, a, a', h⟩
  refine ⟨hη, ?_⟩
  rintro ⟨b, hb⟩
  have hne : (1 : ℝ) + -1 + -s + 0 ≠ 0 := by
    intro h1
    linarith
  obtain ⟨c, hc⟩ := exists_frameSobolevJets_curvature_eq_zero he u a b a' a hne (by
    filter_upwards [h, hb] with x hx hbx i
    linear_combination hx i - hbx i)
  refine h0.2 ⟨c, ?_⟩
  filter_upwards [hc] with x hx i
  rw [hx i]
  exact add_zero 0

/-- The zero perturbation is small exactly when it lies off the wall: the class of `F_A` is then
not zero, and it is the multiple of itself by `1`. -/
theorem zero_mem_smallPerturbations_iff
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : (x : M) → TangentSpace I x)
    (k : ℕ) :
    (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) ∈ smallPerturbations he u k ↔
      (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) ∈ restrictedPerturbations he u k := by
  refine ⟨fun h => h.2.1, fun h => ⟨h.1, h, 1, one_pos, 0, 0, ?_⟩⟩
  refine Filter.Eventually.of_forall fun x i => ?_
  rw [one_mul]
  exact add_zero _

/-- When the zero form lies on the wall, that is, when the class of `F_A` is zero, there is no
chamber of small perturbations. -/
theorem smallPerturbations_eq_empty_of_zero_notMem
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : (x : M) → TangentSpace I x)
    (k : ℕ)
    (h : (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) ∉ restrictedPerturbations he u k) :
    smallPerturbations he u k = ∅ :=
  eq_empty_of_forall_notMem fun _ hη => h hη.2.1

omit [T2Space M] [CompactSpace M] in
/-- **The multiple is determined by the perturbation.**  When the zero form lies off the wall,
the class of `F_A + i η` is a multiple of the class of `F_A` in at most one way: if
`F_A + i η = s F_A'` and `F_B + i η = s' F_B'` almost everywhere for gauge fields of class
`L²_1`, then `s = s'`. -/
theorem eq_of_curvature_add_eq_mul_curvature
    {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {u : (x : M) → TangentSpace I x}
    {k : ℕ}
    (h0 : (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) ∈ restrictedPerturbations he u k)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {s s' : ℝ}
    {a a' b b' : ↥(frameSobolevJets (Fin 3 → ℝ) he)}
    (h : ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2) + η x ![e (i + 1) x, e (i + 2) x] =
        s * curvature he u x (a'.1 x).1 (a'.1 x).2 (i + 1) (i + 2))
    (h' : ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (b.1 x).1 (b.1 x).2 (i + 1) (i + 2) + η x ![e (i + 1) x, e (i + 2) x] =
        s' * curvature he u x (b'.1 x).1 (b'.1 x).2 (i + 1) (i + 2)) :
    s = s' := by
  by_contra hne
  have hne' : (1 : ℝ) + -1 + -s + s' ≠ 0 := by
    intro h1
    exact hne (by linarith)
  obtain ⟨c, hc⟩ := exists_frameSobolevJets_curvature_eq_zero he u a b a' b' hne' (by
    filter_upwards [h, h'] with x hx hx' i
    linear_combination hx i - hx' i)
  refine h0.2 ⟨c, ?_⟩
  filter_upwards [hc] with x hx i
  rw [hx i]
  exact add_zero 0

/-- **The chamber of small perturbations is convex.**  If the classes of `F_A + i η₁` and of
`F_A + i η₂` are positive multiples of the class of `F_A`, so is the class of `F_A + i η` for
every `η` on the segment from `η₁` to `η₂`. -/
theorem convex_smallPerturbations (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ) : Convex ℝ (smallPerturbations he u k) := by
  rintro η₁ ⟨hη₁, h0, s₁, hs₁, a₁, a₁', h₁⟩ η₂ ⟨hη₂, -, s₂, hs₂, a₂, a₂', h₂⟩ t₁ t₂ ht₁ ht₂ ht
  have hs : 0 < t₁ * s₁ + t₂ * s₂ := by
    rcases ht₁.lt_or_eq with h1 | h1
    · have := mul_pos h1 hs₁
      have := mul_nonneg ht₂ hs₂.le
      linarith
    · have h2 : t₂ = 1 := by linarith
      rw [← h1, h2]
      linarith
  obtain ⟨a, ha⟩ := exists_frameSobolevJets_mul_curvature_eq he u a₁ a₂ a₁ a₁
    (c₁ := t₁) (c₂ := t₂) (c₃ := 0) (c₄ := 0) (by rw [add_zero, add_zero, ht]; exact one_ne_zero)
  obtain ⟨a', ha'⟩ := exists_frameSobolevJets_mul_curvature_eq he u a₁' a₂' a₁' a₁'
    (c₁ := t₁ * s₁) (c₂ := t₂ * s₂) (c₃ := 0) (c₄ := 0) (by rw [add_zero, add_zero]; exact hs.ne')
  refine ⟨smul_add_smul_mem_closedTwoForms t₁ t₂ hη₁ hη₂, h0, t₁ * s₁ + t₂ * s₂, hs, a, a', ?_⟩
  filter_upwards [h₁, h₂, ha, ha'] with x k₁ k₂ k₃ k₄ i
  have e₁ := k₁ i
  have e₂ := k₂ i
  have e₃ := k₃ (i + 1) (i + 2)
  have e₄ := k₄ (i + 1) (i + 2)
  change _ + (t₁ * η₁ x ![e (i + 1) x, e (i + 2) x] + t₂ * η₂ x ![e (i + 1) x, e (i + 2) x]) = _
  linear_combination e₃ - e₄ + t₁ * e₁ + t₂ * e₂ -
    curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2) * ht

/-- **Small perturbations lie in the chamber of zero.**  A small perturbation lies in the same
chamber (`SeibergWitten.chamber.SameComponent`) as the zero perturbation: the straight segment
from `0` to it consists of small perturbations and does not meet the wall. -/
theorem sameComponent_zero_of_mem_smallPerturbations
    {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {u : (x : M) → TangentSpace I x}
    {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : η ∈ smallPerturbations he u k) : chamber.SameComponent he u k 0 η :=
  chamber.SameComponent.of_segment fun s hs => smallPerturbations_subset he u k
    (convex_smallPerturbations he u k ((zero_mem_smallPerturbations_iff he u k).2 h.2.1) h
      (sub_nonneg.2 hs.2) hs.1 (by ring))

/-- **One chamber.**  Two small perturbations lie in the same chamber: the segment between them
consists of small perturbations. -/
theorem sameComponent_of_mem_smallPerturbations
    {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {u : (x : M) → TangentSpace I x}
    {k : ℕ} {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : η ∈ smallPerturbations he u k) (h' : η' ∈ smallPerturbations he u k) :
    chamber.SameComponent he u k η η' :=
  chamber.SameComponent.of_segment fun s hs => smallPerturbations_subset he u k
    (convex_smallPerturbations he u k h h' (sub_nonneg.2 hs.2) hs.1 (by ring))

/-- **Small perturbations and the wall.**  Let `w` be a point of the wall: a closed two-form of
class `L²_k` which is not a restricted perturbation, so that its class is minus the class of
`F_A / i`.  A two-form `η` is a small perturbation if and only if it is closed of class
`L²_k`, the zero form lies off the wall, and `η + s • w` lies on the wall for some `s > 0`: the
class of `η` is `1 - s` times the class of `w`, and the class of `F_A + i η` is `s` times the
class of `F_A`. -/
theorem mem_smallPerturbations_iff_of_notMem
    {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {u : (x : M) → TangentSpace I x}
    {k : ℕ} {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hw : w ∈ closedTwoForms he k)
    (hw' : w ∉ restrictedPerturbations he u k)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ smallPerturbations he u k ↔
      η ∈ closedTwoForms he k ∧
        (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) ∈ restrictedPerturbations he u k ∧
        ∃ s : ℝ, 0 < s ∧ η + s • w ∉ restrictedPerturbations he u k :=
  mem_smallPerturbations_iff_of_notMem_restrictedPerturbations hw hw' η

/-- **The chamber of small perturbations as a half-space: positive multiples.**  Suppose that
the wall is the affine hyperplane `p = a` of the space of closed two-forms, with `a ≠ 0`, so
that it does not pass through zero: a function `p` on two-forms with `p 0 = 0` is such that a
closed form is a restricted perturbation exactly when `p η ≠ a`, and
`p (η + s • w) = p η + s * a` for the closed forms `η`, the real numbers `s` and a closed form
`w`, a point of the wall.  This is the situation of a closed manifold with first Betti number
one and a class `c(σ)` which is not torsion, where `p η` is the period of `η` and `-a` the
period of the curvature form of a gauge field.  Then the small perturbations are the closed
two-forms `η` with `p η / a < 1`: the class of `F_A + i η` is the multiple `1 - p η / a` of the
class of `F_A`, and the chamber of small perturbations is the half-space in which this multiple
is positive. -/
theorem mem_smallPerturbations_iff_of_wall_eq_hyperplane
    {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {u : (x : M) → TangentSpace I x}
    {k : ℕ} (p : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) → ℝ) {a : ℝ} (ha : a ≠ 0)
    (h0 : p 0 = 0)
    (hwall : ∀ b ∈ closedTwoForms he k, b ∈ restrictedPerturbations he u k ↔ p b ≠ a)
    {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hw : w ∈ closedTwoForms he k)
    (hline : ∀ b ∈ closedTwoForms he k, ∀ s : ℝ, p (b + s • w) = p b + s * a)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ smallPerturbations he u k ↔ η ∈ closedTwoForms he k ∧ p η / a < 1 :=
  mem_smallPerturbations_iff_of_wall_eq_affine p ha h0 hwall hw hline η

/-- **Two chambers.**  In the situation of
`SeibergWitten.mem_smallPerturbations_iff_of_wall_eq_hyperplane`, where the wall is an affine
hyperplane `p = a` which does not pass through zero, a restricted perturbation is either small,
the class of `F_A + i η` being a positive multiple of the class of `F_A`, or lies in the other
chamber, where this multiple `1 - p η / a` is negative; on the wall the multiple is zero. -/
theorem mem_restrictedPerturbations_iff_of_wall_eq_hyperplane
    {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {u : (x : M) → TangentSpace I x}
    {k : ℕ} (p : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) → ℝ) {a : ℝ} (ha : a ≠ 0)
    (h0 : p 0 = 0)
    (hwall : ∀ b ∈ closedTwoForms he k, b ∈ restrictedPerturbations he u k ↔ p b ≠ a)
    {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hw : w ∈ closedTwoForms he k)
    (hline : ∀ b ∈ closedTwoForms he k, ∀ s : ℝ, p (b + s • w) = p b + s * a)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations he u k ↔
      η ∈ smallPerturbations he u k ∨ (η ∈ closedTwoForms he k ∧ 1 < p η / a) := by
  rw [mem_smallPerturbations_iff_of_wall_eq_hyperplane p ha h0 hwall hw hline]
  have hne : p η ≠ a ↔ p η / a < 1 ∨ 1 < p η / a := by
    rw [← ne_iff_lt_or_gt, ne_eq, ne_eq, div_eq_one_iff_eq ha]
  constructor
  · intro h
    rcases hne.1 ((hwall η h.1).1 h) with h1 | h1
    · exact Or.inl ⟨h.1, h1⟩
    · exact Or.inr ⟨h.1, h1⟩
  · rintro (⟨hcl, h1⟩ | ⟨hcl, h1⟩)
    · exact (hwall η hcl).2 (hne.2 (Or.inl h1))
    · exact (hwall η hcl).2 (hne.2 (Or.inr h1))

/-- **Link with the chambers of an orientation.**  For a point `η₀` of the wall, the chamber of
small perturbations lies in the positive chamber for the orientation of the form `-η₀`
(`SeibergWitten.chamber`), the component of the restricted perturbation space which contains
`η₀ + (-η₀) = 0`. -/
theorem smallPerturbations_subset_chamber_neg
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : (x : M) → TangentSpace I x)
    (k : ℕ) {η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : η₀ ∈ closedTwoForms he k) (h₀' : η₀ ∉ restrictedPerturbations he u k) :
    smallPerturbations he u k ⊆ chamber he u k (-η₀) η₀ 1 :=
  fun η hη =>
    (mem_chamber_neg_iff he u k h₀ h₀' η).2 (sameComponent_zero_of_mem_smallPerturbations hη)

/-- **No small perturbation for a field of the frame.**  For the spin-c structure of a field of
the frame the base gauge field is flat and the class `c(σ)` vanishes: the zero form lies on the
wall, and no perturbation is small. -/
theorem smallPerturbations_frame (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (j : Fin 3) (k : ℕ) : smallPerturbations he (e j) k = ∅ :=
  smallPerturbations_eq_empty_of_zero_notMem he (e j) k
    (zero_notMem_restrictedPerturbations_frame he j k)

/-- **The metric does not matter.**  On a compact Hausdorff three-manifold without boundary, two
smooth frames which define the same orientation of the tangent space at every point, orthonormal
for any two metrics, have the same chamber of small perturbations, for every smooth vector field
without zeros whose wall is not empty. -/
theorem smallPerturbations_eq_of_orientation_eq
    {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (σ : Fin 3 ≃ ι')
    (h : ∀ x, ((he.toBasisAt (mem_univ x)).reindex σ).orientation =
      ((he'.toBasisAt (mem_univ x)).reindex σ).orientation)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0) (k : ℕ)
    {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hw : w ∈ closedTwoForms he k)
    (hw' : w ∉ restrictedPerturbations he u k) :
    smallPerturbations he u k = smallPerturbations he' u k :=
  smallPerturbations_eq_of_restrictedPerturbations_eq
    (closedTwoForms_eq_of_frames_of_compactSpace he he' k)
    (restrictedPerturbations_eq_of_orientation_eq he he' σ h hu hu0 k) hw hw'

end Chamber

section HalfSpace

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold (𝓡∂ 3) M]

/-- The frame `e` and the field `u` are data of the spin-c structure `S` on the manifold `M`
with the orientation `o` and the Riemannian metric `g`, as `SeibergWitten.IsChamberCount` takes
them: `e` is orthonormal for `g` and positively oriented at every point, and `u` is a smooth
field of the class `S`. -/
def IsFrameAndFieldOf (o : Manifold.Orientation (𝓡∂ 3) M) (S : SmoothEulerStructure (𝓡∂ 3) M)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡∂ 3) x))
    {e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
    (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace (𝓡∂ 3) x) : Prop :=
  (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
  (∀ x, ((he.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
  ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)) ∧
  ∃ hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u, SmoothEulerStructure.mk u hu = S

/-- **Link with the count in a chamber.**  Let `n` be the count `sw^+ (σ)` in the positive
chamber for the form `-η₀` and the point `η₀` (`SeibergWitten.IsChamberCount`).  For a metric
with a positively oriented orthonormal frame `e` and a smooth field `u` of the class
(`SeibergWitten.IsFrameAndFieldOf`) for which `η₀` lies on the wall, every suitable
perturbation in the chamber of small perturbations has the count `n`: the positive chamber for
`-η₀` is the chamber which contains `η₀ + (-η₀) = 0`. -/
theorem IsChamberCount.eq_of_mem_smallPerturbations {o : Manifold.Orientation (𝓡∂ 3) M}
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {η₀ : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ} {n : ℤ}
    (h : IsChamberCount o S (-η₀) η₀ 1 n)
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡∂ 3) x)}
    {e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
    {he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : M) → TangentSpace (𝓡∂ 3) x} (hdata : IsFrameAndFieldOf o S g he u)
    (h₀ : ∀ k, η₀ ∈ closedTwoForms he k ∧ η₀ ∉ restrictedPerturbations he u k)
    {η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k, η ∈ smallPerturbations he u k) (hsu : ∀ k, IsSuitable he u k η) (m : ℤ)
    (hm : IsMonopoleCount he u η m) : m = n := by
  obtain ⟨hg, ho, hsm, hu, hS⟩ := hdata
  exact h.2.1 g e he u hu hg ho hsm hS η
    (fun k => smallPerturbations_subset_chamber_neg he u k (h₀ k).1 (h₀ k).2 (hη k)) hsu m hm

end HalfSpace

section HalfTurn

/-- Fails.  **First Betti number one, a torsion class.**  On the half-turn manifold, a closed
flat three-manifold with first Betti number one, for its twisted frame `e` and the spin-c
structure of the field `e 0`: the wall is the hyperplane of the closed forms of period zero
(`SeibergWitten.mem_restrictedPerturbations_halfTurn_iff`), which passes through zero, the class
of `F_A` is zero, and no perturbation is small.  The two chambers, the closed forms of positive
and of negative period, are exchanged by `η ↦ -η`, and neither is distinguished. -/
theorem smallPerturbations_halfTurn
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ) :
    smallPerturbations hframe (HalfTurn.frame 0) k = ∅ :=
  smallPerturbations_frame hframe 0 k

/-- Example.  **First Betti number one, a class which is not torsion: an open half-space.**  On
the half-turn manifold, a closed flat three-manifold with first Betti number one, for its
twisted frame `e` and the spin-c structure of its pillowcase field
(`SeibergWitten.halfTurnPillowField`), whose class `c(σ)` is not torsion: the wall is the
affine hyperplane of the closed forms whose period, the integral of `η (e 1, e 2)`, is the
integral `a > 0` of the Jacobian of the direction of the field
(`SeibergWitten.mem_restrictedPerturbations_halfTurnPillowField_iff`), and the chamber of small
perturbations is the open half-space of the closed two-forms of the Sobolev class whose period
is less than `a`. -/
theorem mem_smallPerturbations_halfTurnPillowField_iff
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ smallPerturbations hframe halfTurnPillowField k ↔
      η ∈ closedTwoForms hframe k ∧
        ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame <
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame :=
  mem_smallPerturbations_halfTurnPillowField_iff_integral_lt hframe k η

/-- Example.  **The chamber which contains the zero form.**  On the half-turn manifold, whose
first Betti number is one, for the spin-c structure of the pillowcase field, whose class is not
torsion, the chamber of small perturbations is the chamber of the zero perturbation: a two-form
is small if and only if it lies in the same chamber as `0`
(`SeibergWitten.chamber.SameComponent`), the same component of the restricted perturbation
space. -/
theorem smallPerturbations_halfTurnPillowField_eq_setOf_sameComponent
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ) :
    smallPerturbations hframe halfTurnPillowField k =
      {η | chamber.SameComponent hframe halfTurnPillowField k 0 η} := by
  ext η
  rw [mem_smallPerturbations_halfTurnPillowField_iff, mem_ofPred_eq,
    sameComponent_zero_halfTurnPillowField_iff]

/-- Example.  **Two chambers.**  On the half-turn manifold, for the spin-c structure of the
pillowcase field, a restricted perturbation is either small or a closed two-form whose period
is greater than the integral `a` of the Jacobian: the wall, where the period is `a`, separates
the chamber of small perturbations from one other chamber. -/
theorem mem_restrictedPerturbations_halfTurnPillowField_iff_mem_smallPerturbations_or
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations hframe halfTurnPillowField k ↔
      η ∈ smallPerturbations hframe halfTurnPillowField k ∨
        (η ∈ closedTwoForms hframe k ∧
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame <
            ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) := by
  rw [mem_smallPerturbations_halfTurnPillowField_iff,
    mem_restrictedPerturbations_halfTurnPillowField_iff, ← and_or_left, ne_iff_lt_or_gt]

/-- Example.  **The source's description: positive multiples.**  On the half-turn manifold, for
the spin-c structure of the pillowcase field and the base gauge field `A`, the chamber of small
perturbations is the set of the closed two-forms `η` of the Sobolev class for which the period
of `F_A + i η`, the integral of `(F_A / i + η) (e 1, e 2)`, is a positive multiple of the period
of `F_A`.  The second cohomology of this manifold is a line on which the period is a
coordinate, so this says that the class of `F_A + i η` is a positive multiple of the class of
`F_A`. -/
theorem mem_smallPerturbations_halfTurnPillowField_iff_exists_pos_mul
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ smallPerturbations hframe halfTurnPillowField k ↔
      η ∈ closedTwoForms hframe k ∧ ∃ t : ℝ, 0 < t ∧
        ∫ Q, (curvature hframe halfTurnPillowField Q 0 0 1 2 +
            η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]) ∂frameVolume HalfTurn.frame =
          t * ∫ Q, curvature hframe halfTurnPillowField Q 0 0 1 2
            ∂frameVolume HalfTurn.frame := by
  have hc : ∀ Q : HalfTurn, curvature hframe halfTurnPillowField Q 0 0 1 2 =
      -halfTurnPillowJacobian Q := by
    intro Q
    have h := curvature_halfTurnPillowField hframe Q 0 0 0
    rw [curvature_frame] at h
    simpa using h
  have hJ : Integrable halfTurnPillowJacobian (frameVolume HalfTurn.frame) :=
    contMDiff_halfTurnPillowJacobian.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ha := integral_halfTurnPillowJacobian_pos
  rw [mem_smallPerturbations_halfTurnPillowField_iff]
  simp only [hc]
  refine and_congr_right fun hη => ?_
  have hadd : ∫ Q, (-halfTurnPillowJacobian Q +
        η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]) ∂frameVolume HalfTurn.frame =
      -(∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) +
        ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame := by
    rw [← integral_neg]
    exact integral_add hJ.neg (integrable_apply_halfTurn hη 1 2)
  rw [hadd, integral_neg]
  generalize (∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
    ∂frameVolume HalfTurn.frame) = p
  generalize (∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) = a at ha
  constructor
  · intro h
    refine ⟨1 - p / a, ?_, ?_⟩
    · rw [sub_pos, div_lt_one ha]
      exact h
    · field_simp
      ring
  · rintro ⟨t, ht, h⟩
    nlinarith

/-- Example.  **The multiples of the curvature form.**  On the half-turn manifold, for the
spin-c structure of the pillowcase field, let `ω` be the two-form whose only component in the
twisted frame is the Jacobian of the direction of the field, on the fields `e 1, e 2`; it is
`-F_{A₀} / i` for the base gauge field `A₀`, a point of the wall.  The multiple `r ω` is a
small perturbation exactly when `r < 1`: the form `F_{A₀} + i r ω` is `1 - r` times `F_{A₀}`,
a positive multiple for `r < 1`, zero on the wall `r = 1`, and a negative multiple in the other
chamber. -/
theorem smul_frameTwoForm_halfTurnPillowJacobian_mem_smallPerturbations_iff
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    (r : ℝ) :
    r • frameTwoForm hframe (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) ∈
        smallPerturbations hframe halfTurnPillowField k ↔ r < 1 := by
  have hω := frameTwoForm_halfTurnPillowJacobian_mem_closedTwoForms hframe k
  have ha := integral_halfTurnPillowJacobian_pos
  have hper : ∫ Q, (r • frameTwoForm hframe
      (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0)) Q
        ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      r * ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Q => ?_)
    have h1 := frameTwoForm_apply_succ hframe
      (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) Q 0
    simp only [if_true] at h1
    change r * frameTwoForm hframe (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) Q
      ![HalfTurn.frame (0 + 1) Q, HalfTurn.frame (0 + 2) Q] = _
    rw [h1]
  rw [mem_smallPerturbations_halfTurnPillowField_iff, hper]
  constructor
  · rintro ⟨-, h⟩
    nlinarith
  · intro h
    exact ⟨smul_mem_closedTwoForms r hω, by nlinarith⟩

/-- Example.  **Named small perturbations.**  On the half-turn manifold, for the spin-c structure
of the pillowcase field, the form with constant components `c` in the twisted frame is small
exactly when `vol • c 0`, its period, is less than the integral `a > 0` of the Jacobian: the
zero form and the forms `r θ¹ ∧ θ²` with `r ≤ 0` are small, and those with `r` large are not. -/
theorem frameTwoForm_const_mem_smallPerturbations_halfTurnPillowField_iff
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    (c : Fin 3 → ℝ) :
    frameTwoForm hframe (fun _ => c) ∈ smallPerturbations hframe halfTurnPillowField k ↔
      (frameVolume HalfTurn.frame).real univ * c 0 <
        ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
  rw [mem_smallPerturbations_halfTurnPillowField_iff,
    (integral_frameTwoForm_const_halfTurn c).2]
  exact and_iff_right (frameTwoForm_const_mem_closedTwoForms_halfTurn k c)

/-- Example.  On the half-turn manifold, for the spin-c structure of the pillowcase field, the
zero form is a small perturbation: it lies off the wall. -/
theorem zero_mem_smallPerturbations_halfTurnPillowField
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ) :
    (0 : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) ∈
      smallPerturbations hframe halfTurnPillowField k := by
  rw [mem_smallPerturbations_halfTurnPillowField_iff]
  refine ⟨zero_mem_closedTwoForms hframe k, ?_⟩
  have h0 : ∫ Q, (0 : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) Q
      ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0 :=
    integral_zero _ _
  rw [h0]
  exact integral_halfTurnPillowJacobian_pos

/-- Fails.  **Large perturbations are not small.**  On the half-turn manifold, for the spin-c
structure of the pillowcase field, the perturbations `r ⋆dx₀ = r θ¹ ∧ θ²` of the limit
invariant for the class of `dx₀` (`SeibergWitten.IsLimitInvariant.perturbation`) are small
exactly when `r vol` is less than the integral `a > 0` of the Jacobian: for `r ≤ 0` they lie in
the chamber of small perturbations, and for all large `r` in the other chamber. -/
theorem perturbation_axisForm_mem_smallPerturbations_halfTurnPillowField_iff
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    (r : ℝ) :
    IsLimitInvariant.perturbation HalfTurn.metric HalfTurn.orientation r HalfTurn.axisForm ∈
        smallPerturbations hframe halfTurnPillowField k ↔
      (frameVolume HalfTurn.frame).real univ * r <
        ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
  rw [IsLimitInvariant.perturbation_axisForm_halfTurn,
    frameTwoForm_const_mem_smallPerturbations_halfTurnPillowField_iff]
  rfl

/-- Example.  **The chamber of small perturbations does not depend on the choices.**  On the
half-turn manifold with its standard orientation, let `e` be a smooth frame, positively
oriented at every point, orthonormal for any metric, and `u` a smooth vector field without
zeros homologous to the pillowcase field.  The chamber of small perturbations for the frame `e`
and the field `u` is the one for the twisted frame and the pillowcase field: it depends on the
orientation and on the smooth Euler structure only. -/
theorem smallPerturbations_halfTurn_eq_of_homologous
    {e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn))) (hu0 : ∀ Q, u Q ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u halfTurnPillowField) (k : ℕ) :
    smallPerturbations he u k =
      smallPerturbations HalfTurn.isLocalFrameOn_frame halfTurnPillowField k :=
  smallPerturbations_halfTurn_eq_of_homologous_pillowField he ho hu hu0 h k

end HalfTurn

section Torus

open Manifold.FlatTorus

/-- Example.  **First Betti number three, a class which is not torsion: the multiples of the
curvature form.**  On the flat three-torus, for the spin-c structure of the pillowcase field,
whose class `c(σ)` is not zero, let `F = F_{A₀} / i` be the curvature form of the base gauge
field.  The multiple `t F` is a small perturbation exactly when `-1 < t`: the form
`F_{A₀} + i t F` is `1 + t` times `F_{A₀}`. -/
theorem smul_frameTwoForm_pillowCurvature_mem_smallPerturbations_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) (t : ℝ) :
    t • frameTwoForm he pillowCurvature ∈ smallPerturbations he pillowField k ↔ -1 < t := by
  have hw := smul_frameTwoForm_pillowCurvature_mem_closedTwoForms he k (-1)
  have hw' : (-1 : ℝ) • frameTwoForm he pillowCurvature ∉
      restrictedPerturbations he pillowField k :=
    fun h => (smul_frameTwoForm_pillowCurvature_mem_restrictedPerturbations_iff he k (-1)).1 h rfl
  rw [mem_smallPerturbations_iff_of_notMem hw hw']
  have key : ∀ s : ℝ, t • frameTwoForm he pillowCurvature +
      s • (-1 : ℝ) • frameTwoForm he pillowCurvature =
        (t - s) • frameTwoForm he pillowCurvature := by
    intro s
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  constructor
  · rintro ⟨-, -, s, hs, hn⟩
    rw [key, smul_frameTwoForm_pillowCurvature_mem_restrictedPerturbations_iff, not_not] at hn
    linarith
  · intro h
    refine ⟨smul_frameTwoForm_pillowCurvature_mem_closedTwoForms he k t,
      zero_mem_restrictedPerturbations_pillowField he k, t + 1, by linarith, ?_⟩
    rw [key, smul_frameTwoForm_pillowCurvature_mem_restrictedPerturbations_iff, not_not]
    ring

/-- Fails.  **First Betti number three: the chamber of the zero form is larger.**  On the flat
three-torus, whose first Betti number is three, for the spin-c structure of the pillowcase
field, the perturbation `-2 F` lies in the same chamber as the zero form, since the wall has
codimension three and does not separate, but it is not small: the class of `F_A - 2 i F` is
`-1` times the class of `F_A`.  The chamber of small perturbations is the chamber of the zero
form when the first Betti number is one, the case of the source. -/
theorem sameComponent_zero_and_notMem_smallPerturbations_pillowField
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) :
    chamber.SameComponent he pillowField k 0 ((-2 : ℝ) • frameTwoForm he pillowCurvature) ∧
      (-2 : ℝ) • frameTwoForm he pillowCurvature ∉ smallPerturbations he pillowField k := by
  refine ⟨(sameComponent_zero_pillowField_iff k _).2
    ((smul_frameTwoForm_pillowCurvature_mem_restrictedPerturbations_iff he k (-2)).2
      (by norm_num)), fun h => ?_⟩
  have h1 := (smul_frameTwoForm_pillowCurvature_mem_smallPerturbations_iff he k (-2)).1 h
  norm_num at h1

/-- Fails.  **A torsion class has no small perturbations.**  On the flat three-torus with its
standard orientation, for every smooth frame `e` which is positively oriented at every point
and every smooth vector field `u` without zeros homologous to the third coordinate field, whose
class `c(σ)` vanishes, the zero form lies on the wall and no perturbation is small. -/
theorem smallPerturbations_flatTorus_of_homologous_torusFrame
    {e : Fin 3 → (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (FlatTorus.orientation 3).toFun x)
    {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3)))) (hu0 : ∀ x, u x ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u (torusFrame (2 : Fin 3))) (k : ℕ) :
    smallPerturbations he u k = ∅ := by
  refine smallPerturbations_eq_empty_of_zero_notMem he u k ?_
  rw [restrictedPerturbations_flatTorus_eq_of_homologous he ho hu hu0 (contMDiff_torusFrame 2)
    (contMDiff_frame_and_frame_ne_zero isLocalFrameOn_torusFrame (2 : Fin 3)).2 h k]
  exact zero_notMem_restrictedPerturbations_frame isLocalFrameOn_torusFrame 2 k

/-- Fails.  **A suitable perturbation which is not small.**  On the flat three-torus, for the
spin-c structure of the third coordinate field, the perturbation `(1 / 4) • θ⁰ ∧ θ¹` is
suitable, with one monopole up to gauge equivalence, but it is not small: the class `c(σ)`
vanishes and there is no chamber of small perturbations. -/
theorem isSuitable_and_notMem_smallPerturbations_frameTwoForm_torusFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) :
    IsSuitable he (torusFrame 2) k (frameTwoForm he fun _ => ![0, 0, (1 : ℝ) ^ 2 / 4]) ∧
      frameTwoForm he (fun _ => ![0, 0, (1 : ℝ) ^ 2 / 4]) ∉
        smallPerturbations he (torusFrame 2) k := by
  refine ⟨isSuitable_frameTwoForm_torusFrame he k one_ne_zero (by norm_num), ?_⟩
  rw [smallPerturbations_frame he 2 k]
  exact notMem_empty _

end Torus

end SeibergWitten
