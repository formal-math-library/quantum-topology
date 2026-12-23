import Canon.TangleGeneral.Higher.Proofs.Birth.BirthSlopeAt
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldSource
import Canon.TangleGeneral.Higher.Proofs.Birth.MagnifiedFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.NormaliseFrame

/-!
# Frames of straight moves at the inflection of a family

A family with inflections, data at points whose planes are those of the members at the inflections
and whose forms, times a magnification, are those of the members, marks which read the lifts of
these planes as the data do, and a descending profile with one inflection give a frame of a straight
move: the magnified frame of the data, with centres at the points of the inflections.  These points
are sources of labels over its planes, it starts at the end of the contraction along the axis, and
its end has the numbers to be normalised.

## Main definitions

* `TangleGeneral.Higher.inflectionFrame`: **the frame.**
* `TangleGeneral.Higher.IsInflectionData`, `IsFrameData`: what is asked of the data.

## Main results

* `TangleGeneral.Higher.IsFrameData.isStraightFrame`: **it is that of a straight move.**
* `TangleGeneral.Higher.IsFrameData.isSource`: **its sources.**
* `TangleGeneral.Higher.IsInflectionData.isAlongEnd_of`, `IsFrameData.isAlongEnd`: **it starts at
  the end of the contraction.**
* `TangleGeneral.Higher.inflectionFrame_fixed_map`: it commutes with maps of vertices.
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

variable {k n i l m : ℕ} {ι : Type} [Fintype ι] (ax : Fin (k + n)) (hi : i + 1 ≤ n)
  (A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)

section Frame

variable {K : Fin (k + (n + 1)) → ℕ} (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
  (D : ExtSimplex l → BirthPoint k n) (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) (μ : ExtSimplex l → ℝ)

/-- **The frame at the inflection**: that of the data, magnified, over the points of the fold at
the inflections. -/
def inflectionFrame : StraightFrame k n i l :=
  (birthFrame ax hi D (birthSlopeAt ax hi D A)
    (fun u ↦ horizontal k n (foldPoint σ (foldInflection σ (simplexPoint u), simplexPoint u)))
    g).magnify (μ ∘ simplexPoint)

/-- Its centres over the simplex. -/
theorem inflectionFrame_centre (s : ExtSimplex l) :
    (inflectionFrame ax hi A σ D g μ).centre s.1 =
      horizontal k n (foldPoint σ (foldInflection σ s, s)) :=
  congrArg (fun t ↦ horizontal k n (foldPoint σ (foldInflection σ t, t))) (simplexPoint_val s)

/-- Its planes over the simplex. -/
theorem inflectionFrame_plane (s : ExtSimplex l) (y : Fin (k + n) → ℝ) :
    (inflectionFrame ax hi A σ D g μ).plane s.1 y = (D s).plane *ᵥ y :=
  congrArg (fun t ↦ (D t).plane *ᵥ y) (simplexPoint_val s)

variable {σ D g μ} {σ' : PBordSimplex 0 (n + 1) (k + (n + 1)) K m}
  {D' : ExtSimplex m → BirthPoint k n} {g' : ℝ × (Fin (m + 1) → ℝ) → ℝ} {μ' : ExtSimplex m → ℝ}

/-- **The frames commute with maps of vertices** where the data do. -/
theorem inflectionFrame_fixed_map {f : Fin (m + 1) → Fin (l + 1)}
    (hM : σ'.M = Total.map f ⁻¹' σ.M)
    (hI : ∀ s, (σ'.I (Fin.last (k + n))).a 0 s =
      (σ.I (Fin.last (k + n))).a 0 (ExtSimplex.map f s))
    {s : ExtSimplex m} (hD : D' s = D (ExtSimplex.map f s))
    (hg : ∀ X, g' (X, s.1) = g (X, (ExtSimplex.map f s).1))
    (hμ : μ' s = μ (ExtSimplex.map f s)) :
    (inflectionFrame ax hi A σ' D' g' μ').fixed s.1 =
      (inflectionFrame ax hi A σ D g μ).fixed (ExtSimplex.map f s).1 := by
  refine StraightFrame.magnify_fixed_congr (birthFrame_fixed_congr ?_ ?_ ?_ hg) ?_
  · rw [simplexPoint_val, simplexPoint_val, hD]
  · funext a
    rw [birthSlopeAt, birthSlopeAt, simplexPoint_val, simplexPoint_val, hD]
  · rw [simplexPoint_val, simplexPoint_val, foldInflection_map hM hI, foldPoint_map hM]
  · simp only [Function.comp_apply, simplexPoint_val, hμ]

end Frame

/-- An inflection along the fold lies in it. -/
theorem foldInflection_mem_foldSet {K : Fin (k + (n + 1)) → ℕ}
    {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {s : ExtSimplex l}
    (hs : ∃ Y, IsFoldInflection σ s Y) : foldInflection σ s ∈ foldSet σ s :=
  (isFoldInflection_foldInflection hs.choose_spec).1

variable {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}

/-- **Data at the inflections of a family with marks `b`**: smooth data with planes and magnified
forms those of the members at the inflections, read on the lifts along the slopes of the values as
the marks read them, and descending profiles with one inflection. -/
structure IsInflectionData (p : Fin (n + 1))
    (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)
    (b : ExtSimplex l → Mark k n) (D : ExtSimplex l → BirthPoint k n)
    (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) (μ : ExtSimplex l → ℝ) : Prop where
  /-- The members have charts. -/
  hasMemberCharts : HasMemberCharts σ.toPBordSimplex p
  /-- Their values along the fold have inflections. -/
  exists_inflection : ∀ s, ∃ Y, IsFoldInflection σ.toPBordSimplex s Y
  /-- The data are smooth. -/
  isSmoothFamily : BirthPoint.IsSmoothFamily D
  /-- The profiles are smooth. -/
  contDiff_profile : ContDiff ℝ ∞ g
  /-- They have one inflection and descend there. -/
  inflected : ∀ u, ∃ x₀, IsInflectedProfile (fun Y ↦ g (Y, u)) x₀ ∧
    deriv (fun Y ↦ g (Y, u)) x₀ < 0
  /-- The magnification is smooth. -/
  isSmooth_magnification : ExtSimplex.IsSmooth μ
  /-- It is positive. -/
  magnification_pos : ∀ s, 0 < μ s
  /-- The planes are those of the members at the inflections. -/
  plane_eq : ∀ s y, (D s).plane *ᵥ y = memberAxisPlane p (memberOverPoint σ.M s)
    (foldInflection σ.toPBordSimplex s) y
  /-- So are the magnified forms. -/
  form_eq : ∀ s u, (D s).plane *ᵥ u = u → μ s * (u ⬝ᵥ (D s).form *ᵥ u) =
    u ⬝ᵥ memberAxisForm p (memberOverPoint σ.M s) (foldInflection σ.toPBordSimplex s) *ᵥ u
  /-- The products of the marks read the lifts as those of the data. -/
  product_eq : ∀ s u u', (D s).plane *ᵥ u = u → (D s).plane *ᵥ u' = u' →
    let a := deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s))
      (foldInflection σ.toPBordSimplex s)
    weightedDot (b s).2.1 (slopeLift ax a *ᵥ u) (slopeLift ax a *ᵥ u') =
      weightedDot (D s).mark.2.1 (slopeLift ax (D s).slope *ᵥ u)
        (slopeLift ax (D s).slope *ᵥ u')
  /-- So do their covectors. -/
  covector_eq : ∀ s c u, (D s).plane *ᵥ u = u →
    (b s).1 c ⬝ᵥ (slopeLift ax (deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s))
        (foldInflection σ.toPBordSimplex s)) *ᵥ u) =
      (D s).mark.1 c ⬝ᵥ (slopeLift ax (D s).slope *ᵥ u)
  /-- The weights are those of the data. -/
  weight_eq : ∀ s, (b s).2.2 = (D s).mark.2.2

/-- **Data for the frame at the inflection**: such data, allowed, with slopes allowing the
forms. -/
structure IsFrameData (p : Fin (n + 1))
    (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)
    (b : ExtSimplex l → Mark k n) (D : ExtSimplex l → BirthPoint k n)
    (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) (μ : ExtSimplex l → ℝ) : Prop
    extends IsInflectionData ax p σ b D g μ where
  /-- The data are allowed. -/
  isAllowed : ∀ s, (D s).IsAllowed ax hi
  /-- All the slopes allow their forms and rise along their axes. -/
  slope : ∀ s a, IsSlopeForm ((D s).slopeAt ax hi (A a)) ((D s).rowsRead ax hi)
    ((D s).formRead ax hi) ∧
      0 < ((D s).slopeAt ax hi (A a) *ᵥ (D s).axisRead ax hi) (Fin.last i)

namespace IsInflectionData

variable {ax}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {b : ExtSimplex l → Mark k n} {D : ExtSimplex l → BirthPoint k n}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
  (h : IsInflectionData ax p σ b D g μ) (hn : 1 ≤ n)
include h

/-- The inflections are in the fold. -/
theorem inflection_mem (s : ExtSimplex l) :
    foldInflection σ.toPBordSimplex s ∈ foldSet σ.toPBordSimplex s :=
  foldInflection_mem_foldSet (h.exists_inflection s)

include hn

/-- The points at the inflections are smooth. -/
theorem contDiff_centre : ContDiff ℝ ∞ fun u : Fin (l + 1) → ℝ ↦ horizontal k n
    (foldPoint σ.toPBordSimplex
      (foldInflection σ.toPBordSimplex (simplexPoint u), simplexPoint u)) :=
  contDiff_comp_simplexPoint (a := fun s ↦ horizontal k n (foldPoint σ.toPBordSimplex
      (foldInflection σ.toPBordSimplex s, s)))
    (let ⟨P, hP, e⟩ := h.hasMemberCharts.isSmooth_foldPoint_inflection hn h.exists_inflection
    ⟨fun u ↦ horizontal k n (P u), (horizontal k n).contDiff.comp hP,
      fun s ↦ congrArg (horizontal k n) (e s)⟩)

/-- **The points of the inflections are sources of labels** over the planes. -/
theorem isSourcePlane (hax : (ax : ℕ) + 1 = k + n)
    {P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (s : ExtSimplex l)
    (hP : ∀ y, P y = (D s).plane *ᵥ y) :
    IsSourcePlane P ax (pathStart (markProj π (Mark k n))
      (σ.label ⟨(euclid 0 _ ((0 : Fin 0 → ℝ), foldPoint σ.toPBordSimplex
          (foldInflection σ.toPBordSimplex s, s)), s),
        euclid_foldPoint_mem h.inflection_mem s⟩)) := by
  rw [show P = memberAxisPlane p (memberOverPoint σ.M s) (foldInflection σ.toPBordSimplex s) from
    ContinuousLinearMap.ext fun y ↦ (hP y).trans (h.plane_eq s y)]
  exact isSourcePlane_foldPoint hn h.hasMemberCharts hax
    (ζ := fun t ↦ foldInflection σ.toPBordSimplex t) h.inflection_mem s

/-- **Magnified frames of the data start at the end of the contraction along the axis** about the
inflections, where the profiles are the values along the fold over the span. -/
theorem isAlongEnd_of (hax : (ax : ℕ) + 1 = k + n) (F : StraightFrame k n i l)
    (hF₀ : F.profile = g)
    (hc : ∀ s : ExtSimplex l, F.centre s.1 = horizontal k n (foldPoint σ.toPBordSimplex
      (foldInflection σ.toPBordSimplex s, s)))
    (hP : ∀ (s : ExtSimplex l) y, F.plane s.1 y = (D s).plane *ᵥ y)
    (hH : ∀ (s : ExtSimplex l) u, (D s).plane *ᵥ u = u →
      F.read s.1 u ⬝ᵥ F.form s.1 *ᵥ F.read s.1 u = μ s * (u ⬝ᵥ (D s).form *ᵥ u))
    {K' : Fin (k + (n + 1)) → ℕ}
    {J : ∀ a, IntSimplex (K' a) l} {ζ : (Fin (l + 1) → ℝ) → ℝ}
    (hζ : ∀ s : ExtSimplex l, IsFoldInflection σ.toPBordSimplex s (ζ s.1))
    (hprof : ∀ s : ExtSimplex l,
      ∀ Y ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
        Y ∈ foldSet σ.toPBordSimplex s ∧ g (Y, s.1) = foldValue σ.toPBordSimplex (Y, s)) :
    IsAlongEnd p σ.toPBordSimplex ζ F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J := by
  subst hF₀
  have he : ∀ s : ExtSimplex l, foldInflection σ.toPBordSimplex s = ζ s.1 := fun s ↦
    h.hasMemberCharts.foldInflection_eq hn (hζ s)
  refine isAlongEnd_timedHeight_fold hn h.hasMemberCharts hax _ hζ hprof
    (fun s ↦ by rw [hc, he]) (fun s y ↦ by rw [hP, h.plane_eq, he]) fun s u hu ↦ ?_
  rw [hP] at hu
  rw [← he, hH s u hu, h.form_eq s u hu]

end IsInflectionData

namespace IsFrameData

variable {ax hi A}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {b : ExtSimplex l → Mark k n} {D : ExtSimplex l → BirthPoint k n}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
  (h : IsFrameData ax hi A p σ b D g μ) (hn : 1 ≤ n)
include h hn

omit hn in
/-- **The frame before magnifying is that of a straight move.** -/
theorem isStraightFrame_birth {c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ} (hc : ContDiff ℝ ∞ c) :
    IsStraightFrame (birthSlopeAt ax hi D A) (birthFrame ax hi D (birthSlopeAt ax hi D A) c g) :=
  isStraightFrame_birthSlopeAt h.isSmoothFamily h.isAllowed h.slope hc h.contDiff_profile fun u ↦
    let ⟨x₀, hx, _⟩ := h.inflected u
    ⟨x₀, hx⟩

/-- **The frame is that of a straight move.** -/
theorem isStraightFrame : IsStraightFrame (birthSlopeAt ax hi D A)
    (inflectionFrame ax hi A σ.toPBordSimplex D g μ) :=
  (h.isStraightFrame_birth (h.toIsInflectionData.contDiff_centre hn)).magnify
    (contDiff_comp_simplexPoint h.isSmooth_magnification) fun _ ↦ h.magnification_pos _

omit hn in
/-- **The slope of the unit matrix reads the coordinates of the times.** -/
theorem slope_lift {a₀ : ι} (hA : A a₀ = 1) (s : ExtSimplex l) (a : Fin (i + 1))
    (r : Fin (k + n)) (hr : (r : ℕ) = k + n + a - (i + 1)) (x : Fin (k + n) → ℝ) :
    (birthSlopeAt ax hi D A s.1 a₀ *ᵥ x) a =
      (inflectionFrame ax hi A σ.toPBordSimplex D g μ).lift s.1 x r :=
  birthFrame_lift_eq (c := (inflectionFrame ax hi A σ.toPBordSimplex D g μ).centre) (g := g)
    (birthSlopeAt_eq_slopeRead hA (h.isAllowed s)) a hr x

/-- **The points of the inflections are sources of labels** over the planes. -/
theorem isSource (hax : (ax : ℕ) + 1 = k + n) (s : ExtSimplex l) :
    IsSourcePlane ((inflectionFrame ax hi A σ.toPBordSimplex D g μ).plane s.1) ax
      (pathStart (markProj π (Mark k n))
      (σ.label ⟨(euclid 0 _ ((0 : Fin 0 → ℝ), foldPoint σ.toPBordSimplex
          (foldInflection σ.toPBordSimplex s, s)), s),
        euclid_foldPoint_mem h.toIsInflectionData.inflection_mem s⟩)) :=
  h.toIsInflectionData.isSourcePlane hn hax s
    (inflectionFrame_plane ax hi A σ.toPBordSimplex D g μ s)

/-- **The frame starts at the end of the contraction along the axis** about the inflections, where
the profiles are the values along the fold over the span. -/
theorem isAlongEnd (hax : (ax : ℕ) + 1 = k + n) {K' : Fin (k + (n + 1)) → ℕ}
    {J : ∀ a, IntSimplex (K' a) l} {ζ : (Fin (l + 1) → ℝ) → ℝ}
    (hζ : ∀ s : ExtSimplex l, IsFoldInflection σ.toPBordSimplex s (ζ s.1))
    (hprof : ∀ s : ExtSimplex l,
      ∀ Y ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
        Y ∈ foldSet σ.toPBordSimplex s ∧ g (Y, s.1) = foldValue σ.toPBordSimplex (Y, s)) :
    let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
    IsAlongEnd p σ.toPBordSimplex ζ F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J :=
  h.toIsInflectionData.isAlongEnd_of hn hax (inflectionFrame ax hi A σ.toPBordSimplex D g μ) rfl
    (inflectionFrame_centre ax hi A _ D g μ) (inflectionFrame_plane ax hi A _ D g μ)
    (fun s u hu ↦ by
      show orthoRead ((D (simplexPoint s.1)).product ax hi) u ⬝ᵥ
        (μ (simplexPoint s.1) • (D (simplexPoint s.1)).formRead ax hi) *ᵥ
          orthoRead ((D (simplexPoint s.1)).product ax hi) u = _
      rw [simplexPoint_val, smul_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_formRead_of_plane (h.isAllowed s).posDef hu]) hζ hprof

/-- **The numbers at the end**: the model is the cubic of them, with a negative slope. -/
theorem endNumbers_spec (u : Fin (l + 1) → ℝ) :
    let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
    F.endSlope u < 0 ∧
      ∀ Y, F.model (Y, u) = inflectionCubic (F.endInflection u) (F.endValue u) (F.endSlope u) Y :=
  let ⟨x₀, _, hd⟩ := h.inflected u
  ⟨(h.isStraightFrame hn).endSlope_neg rfl ⟨x₀, hd⟩,
    (h.isStraightFrame hn).model_eq_inflectionCubic rfl u⟩

end IsFrameData

end TangleGeneral.Higher
