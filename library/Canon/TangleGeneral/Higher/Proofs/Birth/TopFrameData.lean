import Canon.TangleGeneral.Higher.Proofs.Birth.FrameData
import Canon.TangleGeneral.Higher.Proofs.Birth.TopBirthFrame

/-!
# Frames of straight moves at the inflection at the top axis

At the top axis the data at the inflections of a family restrict to top births allowed by the
slopes, and give the magnified frame with the row without time at its factor.  It has the centres,
planes, coordinates and forms of that of the rows with times, so the same points are its sources
and it starts at the end of the contraction along the axis too.

## Main definitions

* `TangleGeneral.Higher.topInflectionFrame`: **the frame.**
* `TangleGeneral.Higher.IsTopFrameData`: what is asked of the data.

## Main results

* `TangleGeneral.Higher.IsTopFrameData.isStraightFrame`: **it is that of a straight move.**
* `TangleGeneral.Higher.IsTopFrameData.isSource`, `isAlongEnd`: **its sources and its start.**
* `TangleGeneral.Higher.topInflectionFrame_fixed_map`: it commutes with maps of vertices.
-/

open Matrix Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k j l m : ℕ} {ι : Type} [Fintype ι] (ax : Fin (k + (j + 1)))
  (A : ι → Matrix (Fin (k + (j + 1))) (Fin (k + (j + 1))) ℝ)

section Frame

variable {K : Fin (k + (j + 1 + 1)) → ℕ}
  (σ : PBordSimplex 0 (j + 1 + 1) (k + (j + 1 + 1)) K l)
  (D : ExtSimplex l → BirthPoint k (j + 1)) (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) (μ : ExtSimplex l → ℝ)

/-- **The frame at the inflection at the top axis**: that of the data, magnified, over the points
of the fold at the inflections. -/
def topInflectionFrame : StraightFrame k (j + 1) (j + 1) l :=
  (topBirthFrame ax D (topBirthSlopeAt ax D A)
    (fun u ↦
      horizontal k (j + 1) (foldPoint σ (foldInflection σ (simplexPoint u), simplexPoint u)))
    g).magnify (μ ∘ simplexPoint)

/-- Its centres over the simplex. -/
theorem topInflectionFrame_centre (s : ExtSimplex l) :
    (topInflectionFrame ax A σ D g μ).centre s.1 =
      horizontal k (j + 1) (foldPoint σ (foldInflection σ s, s)) :=
  congrArg (fun t ↦ horizontal k (j + 1) (foldPoint σ (foldInflection σ t, t))) (simplexPoint_val s)

/-- Its planes over the simplex. -/
theorem topInflectionFrame_plane (s : ExtSimplex l) (y : Fin (k + (j + 1)) → ℝ) :
    (topInflectionFrame ax A σ D g μ).plane s.1 y = (D s).plane *ᵥ y :=
  congrArg (fun t ↦ (D t).plane *ᵥ y) (simplexPoint_val s)

variable {σ D g μ} {σ' : PBordSimplex 0 (j + 1 + 1) (k + (j + 1 + 1)) K m}
  {D' : ExtSimplex m → BirthPoint k (j + 1)} {g' : ℝ × (Fin (m + 1) → ℝ) → ℝ}
  {μ' : ExtSimplex m → ℝ}

/-- **The frames commute with maps of vertices** where the data do. -/
theorem topInflectionFrame_fixed_map {f : Fin (m + 1) → Fin (l + 1)}
    (hM : σ'.M = Total.map f ⁻¹' σ.M)
    (hI : ∀ s, (σ'.I (Fin.last (k + (j + 1)))).a 0 s =
      (σ.I (Fin.last (k + (j + 1)))).a 0 (ExtSimplex.map f s))
    {s : ExtSimplex m} (hD : D' s = D (ExtSimplex.map f s))
    (hg : ∀ X, g' (X, s.1) = g (X, (ExtSimplex.map f s).1))
    (hμ : μ' s = μ (ExtSimplex.map f s)) :
    (topInflectionFrame ax A σ' D' g' μ').fixed s.1 =
      (topInflectionFrame ax A σ D g μ).fixed (ExtSimplex.map f s).1 := by
  refine StraightFrame.magnify_fixed_congr (topBirthFrame_fixed_congr ?_ ?_ hg) ?_
  · rw [simplexPoint_val, simplexPoint_val, hD]
  · rw [simplexPoint_val, simplexPoint_val, foldInflection_map hM hI, foldPoint_map hM]
  · simp only [Function.comp_apply, simplexPoint_val, hμ]

end Frame

variable {p : Fin (j + 1 + 1)} {K : Fin (k + (j + 1 + 1)) → ℕ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (j + 1 + 1))}

/-- **Data for the frame at the inflection at the top axis**: data at the inflections which
restrict to top births allowed by the slopes. -/
structure IsTopFrameData (p : Fin (j + 1 + 1))
    (σ : LabelledSimplex (r := 0) (e := k) (n := j + 1 + 1)
      (pathStart (markProj π (Mark k (j + 1)))) K l)
    (b : ExtSimplex l → Mark k (j + 1)) (D : ExtSimplex l → BirthPoint k (j + 1))
    (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) (μ : ExtSimplex l → ℝ) : Prop
    extends IsInflectionData ax p σ b D g μ where
  /-- The data restrict to top births allowed by all the slopes. -/
  restriction : ∀ s, ∃ E B v, (D s).IsTopRestriction ax E B v ∧ ∀ a,
    (∀ x, x ≠ 0 → x ⬝ᵥ (Eᵀ * (D s).form * E) *ᵥ x ≤ 0 → (B *ᵥ x) 0 = 0 →
      0 < ∑ b : Fin (j + 1), (((D s).weightedSlope le_rfl (A a) * E) *ᵥ x) b * (B *ᵥ x) b.succ) ∧
    0 < (((D s).weightedSlope le_rfl (A a) * E) *ᵥ v) (Fin.last j)

namespace IsTopFrameData

variable {ax A}
  {σ : LabelledSimplex (r := 0) (e := k) (n := j + 1 + 1)
    (pathStart (markProj π (Mark k (j + 1)))) K l}
  {b : ExtSimplex l → Mark k (j + 1)} {D : ExtSimplex l → BirthPoint k (j + 1)}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
  (h : IsTopFrameData ax A p σ b D g μ)
include h

omit [Fintype ι] in
/-- The data are allowed at the top. -/
theorem isTopAllowed (s : ExtSimplex l) : (D s).IsTopAllowed ax :=
  let ⟨_, _, _, hr, _⟩ := h.restriction s
  hr.isTopAllowed

/-- **The frame before magnifying is that of a straight move.** -/
theorem isStraightFrame_birth {c : (Fin (l + 1) → ℝ) → Fin (k + (j + 1)) → ℝ}
    (hc : ContDiff ℝ ∞ c) :
    IsStraightFrame (topBirthSlopeAt ax D A) (topBirthFrame ax D (topBirthSlopeAt ax D A) c g) :=
  isStraightFrame_topBirthFrame h.isSmoothFamily h.restriction hc h.contDiff_profile fun u ↦
    let ⟨x₀, hx, _⟩ := h.inflected u
    ⟨x₀, hx⟩

/-- **The frame is that of a straight move.** -/
theorem isStraightFrame : IsStraightFrame (topBirthSlopeAt ax D A)
    (topInflectionFrame ax A σ.toPBordSimplex D g μ) :=
  (h.isStraightFrame_birth (h.toIsInflectionData.contDiff_centre (Nat.le_add_left 1 j))).magnify
    (contDiff_comp_simplexPoint h.isSmooth_magnification) fun _ ↦ h.magnification_pos _

/-- **The timed rows of the slope of the unit matrix read the coordinates.** -/
theorem slope_lift {a₀ : ι} (hA : A a₀ = 1) (s : ExtSimplex l) (a : Fin (j + 1 + 1))
    (r : Fin (k + (j + 1))) (ha : j + 1 + 1 ≤ j + 1 + (a : ℕ))
    (hr : (r : ℕ) = k + (j + 1) + a - (j + 1 + 1)) (x : Fin (k + (j + 1)) → ℝ) :
    (topBirthSlopeAt ax D A s.1 a₀ *ᵥ x) a =
      (topInflectionFrame ax A σ.toPBordSimplex D g μ).lift s.1 x r :=
  topBirthFrame_lift_eq (c := (topInflectionFrame ax A σ.toPBordSimplex D g μ).centre) (μ := g) hA
    (h.isTopAllowed s) a ha hr x

/-- **The points of the inflections are sources of labels** over the planes. -/
theorem isSource (hax : (ax : ℕ) + 1 = k + (j + 1)) (s : ExtSimplex l) :
    IsSourcePlane ((topInflectionFrame ax A σ.toPBordSimplex D g μ).plane s.1) ax
      (pathStart (markProj π (Mark k (j + 1)))
      (σ.label ⟨(euclid 0 _ ((0 : Fin 0 → ℝ), foldPoint σ.toPBordSimplex
          (foldInflection σ.toPBordSimplex s, s)), s),
        euclid_foldPoint_mem h.toIsInflectionData.inflection_mem s⟩)) :=
  h.toIsInflectionData.isSourcePlane (Nat.le_add_left 1 j) hax s
    (topInflectionFrame_plane ax A σ.toPBordSimplex D g μ s)

/-- **The frame starts at the end of the contraction along the axis** about the inflections, where
the profiles are the values along the fold over the span. -/
theorem isAlongEnd (hax : (ax : ℕ) + 1 = k + (j + 1)) {K' : Fin (k + (j + 1 + 1)) → ℕ}
    {J : ∀ a, IntSimplex (K' a) l} {ζ : (Fin (l + 1) → ℝ) → ℝ}
    (hζ : ∀ s : ExtSimplex l, IsFoldInflection σ.toPBordSimplex s (ζ s.1))
    (hprof : ∀ s : ExtSimplex l,
      ∀ Y ∈ Ioo ((J (axisDir k (j + 1))).a 0 s) ((J (axisDir k (j + 1))).b (Fin.last _) s),
        Y ∈ foldSet σ.toPBordSimplex s ∧ g (Y, s.1) = foldValue σ.toPBordSimplex (Y, s)) :
    let F := topInflectionFrame ax A σ.toPBordSimplex D g μ
    IsAlongEnd p σ.toPBordSimplex ζ F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J :=
  h.toIsInflectionData.isAlongEnd_of (Nat.le_add_left 1 j) hax
    (topInflectionFrame ax A σ.toPBordSimplex D g μ) rfl
    (topInflectionFrame_centre ax A _ D g μ) (topInflectionFrame_plane ax A _ D g μ)
    (fun s u hu ↦ by
      show orthoRead ((D (simplexPoint s.1)).product ax le_rfl) u ⬝ᵥ
        (μ (simplexPoint s.1) • (D (simplexPoint s.1)).formRead ax le_rfl) *ᵥ
          orthoRead ((D (simplexPoint s.1)).product ax le_rfl) u = _
      rw [simplexPoint_val, smul_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_formRead_of_plane (h.isTopAllowed s).posDef hu]) hζ hprof

/-- **The numbers at the end**: the model is the cubic of them, with a negative slope. -/
theorem endNumbers_spec (u : Fin (l + 1) → ℝ) :
    let F := topInflectionFrame ax A σ.toPBordSimplex D g μ
    F.endSlope u < 0 ∧
      ∀ Y, F.model (Y, u) = inflectionCubic (F.endInflection u) (F.endValue u) (F.endSlope u) Y :=
  let ⟨x₀, _, hd⟩ := h.inflected u
  ⟨h.isStraightFrame.endSlope_neg rfl ⟨x₀, hd⟩, h.isStraightFrame.model_eq_inflectionCubic rfl u⟩

end IsTopFrameData

end TangleGeneral.Higher
