/-
The pieces of the drawings of two balls to be fused and of their fusion.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.BallFamily
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Band
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Expressions
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.SpaceCurve
import Canon.Lemmas.RibbonGraph.ZigzagFigure

/-!
# The pieces of the drawings in a fusion

The expressions of the two balls and of the fused ball, drawn in the cube under straight ribbons,
lie in the plane `x = 1 / 2`.  Each drawing is the union of a part below the height `223 / 400`,
a part above the height `29 / 48`, straight lines and, for the right ball, the turned strand of
its cup.

## Main definitions

* `BordismPresentation.ModularFunctor.lineCurve`, `bandCurve`, `rowLines`.
* `BordismPresentation.ModularFunctor.lowPart`, `highPart`, `pairPlaque`.
* `BordismPresentation.ModularFunctor.IsPlanarFigure`: the property that makes a figure stable
  under the maps fixing it and scaling across the plane.

## Main results

* `BordismPresentation.ModularFunctor.figure_leftExpr_eq`, `figure_rightExpr_eq`,
  `figure_fusedExpr_eq`.
* `BordismPresentation.ModularFunctor.lowPart_mem`, `highPart_mem`: where the parts lie.
* `BordismPresentation.ModularFunctor.IsPlanarFigure.map_eq_self`: the stability.
-/

open scoped ContDiff
open Set RibbonGraphB CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-! ### Curves and affine maps -/

/-- The vertical line over the place `y`. -/
def lineCurve (y t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, y, t)

/-- The arc of the cup in the cube. -/
def cupPath (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 4 + smoothStep (1 / 3) (2 / 3) s / 2, 1 / 2 + (1 - arcHeight s) / 16)

/-- The turned strand, by the height of the rectangle. -/
def bandCurve (Z : ℝ) : ℝ × ℝ × ℝ :=
  cupPath (bandParam Z)

/-- It is the middle of the band. -/
theorem bandCurve_eq_band (σ : FusionShape) (Z : ℝ) :
    bandCurve Z = (1 / 2, σ.band (0, Z)) := by
  simp [bandCurve, cupPath, FusionShape.band]

theorem hasDerivAt_lineCurve (y t : ℝ) :
    HasDerivAt (lineCurve y) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t :=
  (hasDerivAt_const t (1 / 2 : ℝ)).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))

theorem deriv_lineCurve (y t : ℝ) : deriv (lineCurve y) t = ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
  (hasDerivAt_lineCurve y t).deriv

theorem contDiff_cupPath : ContDiff ℝ ∞ cupPath :=
  contDiff_const.prodMk ((contDiff_const.add ((contDiff_smoothStep _ _).div_const 2)).prodMk
    (contDiff_const.add ((contDiff_const.sub contDiff_arcHeight).div_const 16)))

theorem deriv_cupPath (s : ℝ) : deriv cupPath s =
    ((0 : ℝ), deriv (smoothStep (1 / 3) (2 / 3)) s / 2, -deriv arcHeight s / 16) := by
  have h1 := ((contDiff_smoothStep (1 / 3) (2 / 3)).differentiable (by simp) s).hasDerivAt
  have h2 := (contDiff_arcHeight.differentiable (by simp) s).hasDerivAt
  exact (HasDerivAt.prodMk (hasDerivAt_const s (1 / 2 : ℝ))
    (((h1.div_const 2).const_add (1 / 4)).prodMk
      (((h2.const_sub 1).div_const 16).const_add (1 / 2)))).deriv

theorem deriv_bandCurve (Z : ℝ) :
    deriv bandCurve Z = deriv bandParam Z • deriv cupPath (bandParam Z) :=
  ((contDiff_cupPath.differentiable (by simp) _).hasDerivAt.scomp Z
    (contDiff_bandParam.differentiable (by simp) Z).hasDerivAt).deriv

theorem placing_comp (k l m n k' l' m' n' : ℝ) :
    placing k l m n ∘ placing k' l' m' n' =
      placing (k + l * k') (l * l') (m + n * m') (n * n') := by
  funext p
  simp only [Function.comp_apply, placing, Prod.mk.injEq, true_and]
  constructor <;> ring

theorem differentiable_placing (k l m n : ℝ) : Differentiable ℝ (placing k l m n) :=
  differentiable_fst.prodMk (((differentiable_snd.fst.const_mul l).const_add k).prodMk
    ((differentiable_snd.snd.const_mul n).const_add m))

theorem fderiv_placing (k l m n : ℝ) (p d : ℝ × ℝ × ℝ) :
    fderiv ℝ (placing k l m n) p d = (d.1, l * d.2.1, n * d.2.2) := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    ((((hasFDerivAt_fst (𝕜 := ℝ)).comp p (hasFDerivAt_snd (𝕜 := ℝ))).const_mul l
      |>.const_add k).prodMk
      (((hasFDerivAt_snd (𝕜 := ℝ)).comp p (hasFDerivAt_snd (𝕜 := ℝ))).const_mul n |>.const_add m))
  have e : fderiv ℝ (placing k l m n) p = _ := h.fderiv
  rw [e]
  simp

theorem retraction_eq_placing (top : Bool) :
    squeeze top = placing 0 1 (level top / 2) (1 / 2) := by
  funext p
  simp only [squeeze, placing, Prod.mk.injEq, true_and]
  constructor <;> ring

theorem heightMap_eq_placing {h : ℝ → ℝ} {m n : ℝ} (e : ∀ t, h t = m + n * t) :
    heightMap h = placing 0 1 m n := by
  funext p
  simp [heightMap, placing, e]

theorem lHalfTube_eq_placing :
    Block.tube (fun _ => Block.lHalf) = placing 0 (1 / 2) 0 1 := by
  funext p
  simp [Block.tube, Block.lHalf, Block.app_rect, placing]

theorem rHalfTube_eq_placing :
    Block.tube (fun _ => Block.rHalf) = placing (1 / 2) (1 / 2) 0 1 := by
  funext p
  simp [Block.tube, Block.rHalf, Block.app_rect, placing]

/-- The image of an interval under an increasing affine function. -/
theorem image_affine_interval {m n : ℝ} (hn : 0 < n) (a b : ℝ) :
    (fun t => m + n * t) '' Icc a b = Icc (m + n * a) (m + n * b) := by
  ext x
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    constructor <;> dsimp only <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨(x - m) / n, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hn]
      linarith
    · rw [div_le_iff₀ hn]
      linarith
    · field_simp
      ring

variable {C : Type u} [Category.{v} C]

/-! ### Ribbons in the plane -/

theorem exists_of_mem_planeRibbon {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} {s : ℝ} {X : C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (planeRibbon γ I s X).1) :
    ∃ t ∈ I, z.1 = γ t := by
  obtain ⟨t, ht, a, -, b, -, e, rfl⟩ := hz
  exact ⟨t, ht, rfl⟩

/-- A map that takes the curve to another one, with a change of parameter and of sign, and keeps
the direction across the plane takes the ribbon to the ribbon. -/
theorem map_planeRibbon_of_fderiv {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ γ' : ℝ → ℝ × ℝ × ℝ} (τ : ℝ → ℝ)
    {I : Set ℝ} {s s' : ℝ} (X : C) (hp : ∀ t ∈ I, h (γ t) = γ' (τ t))
    (hd : ∀ t ∈ I, ∃ c ≠ (0 : ℝ), ∃ d > (0 : ℝ),
      fderiv ℝ h (γ t) (deriv γ t) = c • deriv γ' (τ t) ∧ c * s = d * s')
    (he : ∀ t ∈ I, ∃ c > (0 : ℝ),
      fderiv ℝ h (γ t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = c • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) :
    (planeRibbon γ I s X).map h = planeRibbon γ' (τ '' I) s' X := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _)
  · rintro ⟨_, ⟨t, ht, a, ha, b, hb, e, rfl⟩, rfl⟩
    obtain ⟨c, -, d, hd0, hc, hs⟩ := hd t ht
    obtain ⟨c', hc'0, hc'⟩ := he t ht
    refine ⟨τ t, mem_image_of_mem τ ht, a * d, mul_pos ha hd0, b * c', mul_pos hb hc'0, e * c, ?_⟩
    simp only [map_add, map_smul, hc, hc', hp t ht, smul_smul]
    rw [show a * s * c = a * d * s' by linear_combination a * hs]
  · rintro ⟨_, ⟨t, ht, rfl⟩, a, ha, b, hb, e, rfl⟩
    obtain ⟨c, hc0, d, hd0, hc, hs⟩ := hd t ht
    obtain ⟨c', hc'0, hc'⟩ := he t ht
    refine ⟨_, ⟨t, ht, a / d, div_pos ha hd0, b / c', div_pos hb hc'0, e / c, rfl⟩, ?_⟩
    simp only [map_add, map_smul, hc, hc', hp t ht, smul_smul]
    rw [show a / d * s * c = a / d * (c * s) by ring, hs,
      show a / d * (d * s') = a * s' by field_simp, div_mul_cancel₀ _ hc'0.ne',
      div_mul_cancel₀ _ hc0]

/-- A ribbon is the ribbon along another parametrisation of its curve. -/
theorem planeRibbon_reparam {γ γ' : ℝ → ℝ × ℝ × ℝ} (τ : ℝ → ℝ) {I : Set ℝ} {s s' : ℝ} (X : C)
    (hp : ∀ t ∈ I, γ t = γ' (τ t))
    (hd : ∀ t ∈ I, ∃ c ≠ (0 : ℝ), ∃ d > (0 : ℝ),
      deriv γ t = c • deriv γ' (τ t) ∧ c * s = d * s') :
    planeRibbon γ I s X = planeRibbon γ' (τ '' I) s' X := by
  refine (Figure.map_id _).symm.trans
    (map_planeRibbon_of_fderiv τ X hp (fun t ht => ?_) fun t _ => ?_)
  · obtain ⟨c, hc0, d, hd0, hc, hs⟩ := hd t ht
    exact ⟨c, hc0, d, hd0, by rw [fderiv_id]; exact hc, hs⟩
  · exact ⟨1, one_pos, by rw [fderiv_id, one_smul]; rfl⟩

/-- An affine change of place and height moves the curve of a ribbon. -/
theorem map_placing_planeRibbon (k l m n : ℝ) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ)
    (I : Set ℝ) (s : ℝ) (X : C) :
    (planeRibbon γ I s X).map (placing k l m n) =
      planeRibbon (placing k l m n ∘ γ) I s X := by
  conv_rhs => rw [← image_id' I]
  refine map_planeRibbon_of_fderiv (fun t => t) X (fun _ _ => rfl) (fun t _ => ?_) fun t _ => ?_
  · refine ⟨1, one_ne_zero, 1, one_pos, ?_, rfl⟩
    rw [one_smul, ((differentiable_placing k l m n _).hasFDerivAt.comp_hasDerivAt t
      (hγ t).hasDerivAt).deriv]
  · exact ⟨1, one_pos, by simp [fderiv_placing]⟩

/-- An affine change of place and height of a straight ribbon. -/
theorem map_placing_lineCurve (k l m : ℝ) {n : ℝ} (hn : 0 < n) (y a b s : ℝ) (X : C) :
    (planeRibbon (lineCurve y) (Icc a b) s X).map (placing k l m n) =
      planeRibbon (lineCurve (k + l * y)) (Icc (m + n * a) (m + n * b)) s X := by
  rw [← image_affine_interval hn]
  refine map_planeRibbon_of_fderiv (fun t => m + n * t) X (fun _ _ => rfl) (fun t _ => ?_)
    fun t _ => ?_
  · exact ⟨n, hn.ne', n, hn, by simp [deriv_lineCurve, fderiv_placing], rfl⟩
  · exact ⟨1, one_pos, by simp [fderiv_placing]⟩

theorem map_placing_comp (k l m n k' l' m' n' : ℝ) (T : Figure C) :
    (T.map (placing k' l' m' n')).map (placing k l m n) =
      T.map (placing (k + l * k') (l * l') (m + n * m') (n * n')) := by
  rw [Figure.map_map (differentiable_placing _ _ _ _) (differentiable_placing _ _ _ _),
    placing_comp]

/-- A coloured point of a union of figures. -/
theorem mem_fst_iSup₂ {ι : Type*} {P : Set ι} {f : ι → Figure C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (⨆ a ∈ P, f a).1 ↔ ∃ a ∈ P, z ∈ (f a).1 := by
  simp [Prod.fst_iSup, iSup_eq_iUnion]

/-- The points of a figure that satisfy a condition, with the other points in `U`. -/
theorem cut_sup_eq {T U : Figure C} (P : ℝ × ℝ × ℝ → Prop) (hU : U ≤ T)
    (h : ∀ z ∈ T.1, P z.1 ∨ z ∈ U.1) :
    (({z ∈ T.1 | P z.1}, T.2) : Figure C) ⊔ U = T := by
  refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ?_⟩) (sup_eq_left.2 hU.2)
  · rintro (⟨hz, -⟩ | hz)
    · exact hz
    · exact hU.1 hz
  · exact (h z hz).imp (fun hP => ⟨hz, hP⟩) id

/-! ### Straight lines over a row -/

/-- The straight ribbons at heights `I` over a set of points of a face. -/
def linesOver (P : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) (I : Set ℝ) : Figure C :=
  ⨆ a ∈ P, planeRibbon (lineCurve a.1.2) I (outward a.2.2.2) a.2.2.1

/-- The upward straight ribbons at heights `I` over the entries of a word at the places `pos`. -/
def rowLines (pos : ℕ → ℝ) (L : List C) (I : Set ℝ) : Figure C :=
  linesOver (range fun i : Fin L.length =>
    ((((1 / 2 : ℝ), pos i + 1 / 2), ((1 : ℝ), (0 : ℝ)), L.get i, true) :
      (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) I

theorem linesOver_sup (P Q : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) (I : Set ℝ) :
    linesOver (P ∪ Q) I = linesOver P I ⊔ linesOver Q I :=
  iSup_union

theorem linesOver_singleton (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (I : Set ℝ) :
    linesOver {a} I = planeRibbon (lineCurve a.1.2) I (outward a.2.2.2) a.2.2.1 :=
  iSup_singleton

theorem rowLines_eq_iSup (pos : ℕ → ℝ) (L : List C) (I : Set ℝ) :
    rowLines pos L I =
      ⨆ i : Fin L.length, planeRibbon (lineCurve (pos i + 1 / 2)) I 1 (L.get i) := by
  rw [rowLines, linesOver, iSup_range]
  rfl

theorem linesOver_split (P : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) {a b c : ℝ} (h : a ≤ b)
    (h' : b ≤ c) : linesOver P (Icc a c) = linesOver P (Icc a b) ⊔ linesOver P (Icc b c) := by
  simp only [linesOver, ← iSup_sup_eq, planeRibbon_Icc_sup _ h h']

theorem rowLines_split (pos : ℕ → ℝ) (L : List C) {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) :
    rowLines pos L (Icc a c) = rowLines pos L (Icc a b) ⊔ rowLines pos L (Icc b c) :=
  linesOver_split _ h h'

theorem map_linesOver (P : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) (m : ℝ) {n : ℝ} (hn : 0 < n)
    (a b : ℝ) : (linesOver P (Icc a b)).map (placing 0 1 m n) =
      linesOver P (Icc (m + n * a) (m + n * b)) := by
  simp only [linesOver, Figure.map_biSup, map_placing_lineCurve _ _ _ hn, zero_add, one_mul]

theorem map_rowLines {k l : ℝ} {pos pos' : ℕ → ℝ}
    (h : ∀ i, k + l * (pos i + 1 / 2) = pos' i + 1 / 2)
    (L : List C) (m : ℝ) {n : ℝ} (hn : 0 < n) (a b : ℝ) :
    (rowLines pos L (Icc a b)).map (placing k l m n) =
      rowLines pos' L (Icc (m + n * a) (m + n * b)) := by
  simp only [rowLines_eq_iSup, Figure.map_iSup, map_placing_lineCurve _ _ _ hn, h]

/-! ### Planar figures -/

/-- The tangents lie in the plane of the row and the framings may be scaled across it. -/
def IsPlanarFigure (T : Figure C) : Prop :=
  ∀ z ∈ T.1, z.2.1.1 = 0 ∧
    ∀ c > (0 : ℝ), (z.1, z.2.1, (c * z.2.2.1.1, z.2.2.1.2), z.2.2.2) ∈ T.1

theorem isPlanarFigure_planeRibbon {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hγ : ∀ t ∈ I, (deriv γ t).1 = 0) (s : ℝ) (X : C) : IsPlanarFigure (planeRibbon γ I s X) := by
  rintro _ ⟨t, ht, a, ha, b, hb, e, rfl⟩
  refine ⟨by simp [hγ t ht], fun c hc => ⟨t, ht, a, ha, c * b, mul_pos hc hb, e, ?_⟩⟩
  simp [Prod.ext_iff, hγ t ht]

theorem isPlanarFigure_of_fst_empty {T : Figure C} (h : T.1 = ∅) : IsPlanarFigure T := fun z hz =>
  absurd (h ▸ hz) (notMem_empty z)

theorem IsPlanarFigure.sup {T U : Figure C} (hT : IsPlanarFigure T) (hU : IsPlanarFigure U) :
    IsPlanarFigure (T ⊔ U) := by
  rintro z (hz | hz)
  · exact ⟨(hT z hz).1, fun c hc => Or.inl ((hT z hz).2 c hc)⟩
  · exact ⟨(hU z hz).1, fun c hc => Or.inr ((hU z hz).2 c hc)⟩

theorem isPlanarFigure_iSup₂ {ι : Type*} {P : Set ι} {f : ι → Figure C}
    (h : ∀ a ∈ P, IsPlanarFigure (f a)) : IsPlanarFigure (⨆ a ∈ P, f a) := by
  intro z hz
  obtain ⟨a, ha, hz⟩ := mem_fst_iSup₂.1 hz
  exact ⟨(h a ha z hz).1, fun c hc => mem_fst_iSup₂.2 ⟨a, ha, (h a ha z hz).2 c hc⟩⟩

theorem IsPlanarFigure.map_placing {T : Figure C} (hT : IsPlanarFigure T) (k l m n : ℝ) :
    IsPlanarFigure (T.map (placing k l m n)) := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨by simpa [fderiv_placing] using (hT z hz).1, fun c hc => ⟨_, (hT z hz).2 c hc, ?_⟩⟩
  simp [fderiv_placing]

theorem IsPlanarFigure.cut {T : Figure C} (hT : IsPlanarFigure T) (P : ℝ × ℝ × ℝ → Prop) :
    IsPlanarFigure (({z ∈ T.1 | P z.1}, T.2) : Figure C) := fun z hz =>
  ⟨(hT z hz.1).1, fun c hc => ⟨(hT z hz.1).2 c hc, hz.2⟩⟩

/-- **Stability.** A map that fixes a planar figure, with a derivative that fixes the plane of
the row and scales across it, carries the figure to itself. -/
theorem IsPlanarFigure.map_eq_self {T : Figure C} (hT : IsPlanarFigure T)
    {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h1 : ∀ z ∈ T.1, h z.1 = z.1 ∧
      (∀ a b : ℝ, fderiv ℝ h z.1 ((0 : ℝ), a, b) = ((0 : ℝ), a, b)) ∧
        ∃ c > (0 : ℝ), fderiv ℝ h z.1 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
          c • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
    (h2 : ∀ w ∈ T.2, ∀ q, h (w.1 q) = w.1 q) : T.map h = T := by
  have hvec : ∀ z ∈ T.1, ∃ c > (0 : ℝ), h z.1 = z.1 ∧
      ∀ v : ℝ × ℝ × ℝ, fderiv ℝ h z.1 v = (c * v.1, v.2) := fun z hz => by
    obtain ⟨e, hp, c, hc, hx⟩ := h1 z hz
    refine ⟨c, hc, e, fun v => ?_⟩
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + ((0 : ℝ), v.2.1, v.2.2) := by
      simp [Prod.ext_iff]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, hx, hp]
    simp [mul_comm]
  refine Prod.ext (Subset.antisymm ?_ fun z hz => ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, hc, e, hv⟩ := hvec z hz
    have := (hT z hz).2 c hc
    convert this using 1
    simp [e, hv, Prod.ext_iff, (hT z hz).1]
  · obtain ⟨c, hc, e, hv⟩ := hvec z hz
    refine ⟨_, (hT z hz).2 c⁻¹ (inv_pos.2 hc), ?_⟩
    simp [e, hv, Prod.ext_iff, (hT z hz).1, hc.ne']
  · have e : ∀ w ∈ T.2, (h ∘ w.1, w.2) = id w := fun w hw =>
      Prod.ext (funext fun q => h2 w hw q) rfl
    exact (image_congr e).trans (image_id _)

/-! ### Legs and rows -/

/-- The last third of a leg above a coupon is straight. -/
theorem planeRibbon_leg_top (y s : ℝ) (X : C) :
    planeRibbon (RibbonDiagramB.leg true y) (Icc (2 / 3) 1) s X =
      planeRibbon (lineCurve y) (Icc (8 / 9) 1) s X := by
  rw [planeRibbon_reparam (γ' := lineCurve y) (s' := s) (fun t => 2 / 3 + 1 / 3 * t) X
    (fun t ht => ?_) fun t ht => ⟨1 / 3, by norm_num, 1 / 3, by norm_num, ?_, rfl⟩,
    image_affine_interval (by norm_num : (0 : ℝ) < 1 / 3)]
  · norm_num
  · simp [RibbonDiagramB.leg_apply, lineCurve,
      RibbonDiagramB.legStep_of_free true (s := t) (by simpa using ht.1)]
    ring
  · have h0 : deriv (RibbonDiagramB.legStep true) t = 0 := by
      rw [show RibbonDiagramB.legStep true = fun s => 1 - smoothStep (1 / 3) (2 / 3) s from rfl,
        deriv_const_sub, deriv_smoothStep_of_ge_two_thirds ht.1, neg_zero]
    simp [RibbonDiagramB.deriv_leg, deriv_lineCurve, h0]

/-- A leg over the middle is straight. -/
theorem map_leg_middle (top : Bool) (k l m : ℝ) {n : ℝ} (hn : 0 < n) (s : ℝ) (X : C) :
    (planeRibbon (RibbonDiagramB.leg top (1 / 2)) (Icc 0 1) s X).map (placing k l m n) =
      planeRibbon (lineCurve (k + l * (1 / 2)))
        (Icc (m + n * (if top then 2 / 3 else 0)) (m + n * (if top then 1 else 1 / 3))) s X := by
  rw [planeRibbon_reparam (γ' := lineCurve (1 / 2)) (s' := s)
    (fun t => (if top then 2 / 3 else 0) + 1 / 3 * t) X (fun t _ => ?_)
    fun t _ => ⟨1 / 3, by norm_num, 1 / 3, by norm_num, ?_, rfl⟩,
    image_affine_interval (by norm_num : (0 : ℝ) < 1 / 3), map_placing_lineCurve _ _ _ hn]
  · cases top <;> norm_num
  · rw [RibbonDiagramB.leg_apply, lineCurve]
    norm_num
    ring
  · norm_num [RibbonDiagramB.deriv_leg, deriv_lineCurve]

omit [Category.{v} C] in
/-- The points of the row of the left ball. -/
theorem boundary_leftRow_pts (A : List C) (q : C) :
    (RibbonDiagramB.boundary (leftRow A q)).pts =
      range (fun i : Fin A.length =>
        ((((1 / 2 : ℝ), frontPos i + 1 / 2), ((1 : ℝ), (0 : ℝ)), A.get i, true) :
          (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) ∪
      {((((1 / 2 : ℝ), (3 / 4 : ℝ)), ((1 : ℝ), (0 : ℝ)), q, true) :
          (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)} := by
  show Boundary.movePt Block.lHalf '' (RibbonDiagramB.boundary (wordRow A)).pts ∪
    Boundary.movePt Block.rHalf '' (RibbonDiagramB.point (q, true)).pts = _
  rw [boundary_wordRow_pts, RibbonDiagramB.point, image_singleton, ← range_comp]
  congr 2
  · funext i
    simp [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect, frontPos]
    ring
  · simp [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]
    norm_num

variable [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Straight ribbons over a row are lines. -/
theorem cylinder_boundary_eq_lines (Y : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.boundary Y).cylinder =
      linesOver (RibbonDiagramB.boundary Y).pts (Icc 0 1) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (by
    simp [linesOver, planeRibbon, Boundary.cylinder, Prod.snd_iSup])
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    refine mem_fst_iSup₂.2 ⟨a, ha, t, ht, x, hx, y, hy, w, ?_⟩
    obtain ⟨j, rfl⟩ := (RibbonDiagramB.mem_boundary_pts_iff Y).1 ha
    simp [lineCurve, deriv_lineCurve]
  · intro hz
    obtain ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩ := mem_fst_iSup₂.1 hz
    refine ⟨a, ha, t, ht, x, hx, y, hy, w, ?_⟩
    obtain ⟨j, rfl⟩ := (RibbonDiagramB.mem_boundary_pts_iff Y).1 ha
    simp [lineCurve, deriv_lineCurve]

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem map_cylinder_row (Y : FreeMonoidalCategory (C × Bool)) (m : ℝ) {n : ℝ} (hn : 0 < n) :
    (RibbonDiagramB.boundary Y).cylinder.map (placing 0 1 m n) =
      linesOver (RibbonDiagramB.boundary Y).pts (Icc m (m + n)) := by
  rw [cylinder_boundary_eq_lines, map_linesOver _ _ hn, mul_zero, add_zero, mul_one]

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem map_cylinder_point (a : C × Bool) (k l m : ℝ) {n : ℝ} (hn : 0 < n) :
    (RibbonDiagramB.boundary (FreeMonoidalCategory.of a)).cylinder.map (placing k l m n) =
      planeRibbon (lineCurve (k + l * (1 / 2))) (Icc m (m + n)) (outward a.2) a.1 := by
  rw [cylinder_boundary_eq_lines, show (RibbonDiagramB.boundary (FreeMonoidalCategory.of a)).pts =
    {((((1 / 2 : ℝ), (1 / 2 : ℝ)), ((1 : ℝ), (0 : ℝ)), a.1, a.2) :
      (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)} from rfl, linesOver_singleton,
    map_placing_lineCurve _ _ _ hn, mul_zero, add_zero, mul_one]

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem linesOver_leftRow (A : List C) (q : C) (I : Set ℝ) :
    linesOver (RibbonDiagramB.boundary (leftRow A q)).pts I =
      rowLines frontPos A I ⊔ planeRibbon (lineCurve (3 / 4)) I 1 q := by
  rw [boundary_leftRow_pts, linesOver_sup, linesOver_singleton]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem linesOver_wordRow_cons (p : C) (B : List C) (I : Set ℝ) :
    linesOver (RibbonDiagramB.boundary (wordRow (p :: B))).pts I =
      planeRibbon (lineCurve (1 / 4)) I 1 p ⊔ rowLines (fun i => wordPos (i + 1)) B I := by
  rw [show planeRibbon (lineCurve (1 / 4)) I 1 p =
      linesOver {((((1 / 2 : ℝ), (1 / 4 : ℝ)), ((1 : ℝ), (0 : ℝ)), p, true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)} I from (linesOver_singleton
      ((((1 / 2 : ℝ), (1 / 4 : ℝ)), ((1 : ℝ), (0 : ℝ)), p, true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) I).symm,
    rowLines, ← linesOver_sup, boundary_wordRow_pts]
  congr 1
  ext z
  simp only [mem_union, mem_singleton_iff, mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Fin.cases with
    | zero => exact Or.inl (by norm_num [wordPos])
    | succ k => exact Or.inr ⟨k, rfl⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨0, by norm_num [wordPos]⟩
    · exact ⟨k.succ, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem linesOver_fusedRow (A B : List C) (I : Set ℝ) :
    linesOver (RibbonDiagramB.boundary (fusedRow A B)).pts I =
      rowLines frontPos A I ⊔ rowLines (fun i => wordPos (i + 1)) B I := by
  show linesOver (Boundary.movePt Block.lHalf '' (RibbonDiagramB.boundary (wordRow A)).pts ∪
    Boundary.movePt Block.rHalf '' (RibbonDiagramB.boundary (wordRow B)).pts) I = _
  rw [boundary_wordRow_pts, boundary_wordRow_pts, ← range_comp, ← range_comp, linesOver_sup]
  congr 3
  · funext i
    simp [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect, frontPos]
    ring
  · funext i
    simp [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect, wordPos_succ]
    ring

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem cylinder_wordRow (L : List C) :
    (RibbonDiagramB.boundary (wordRow L)).cylinder = rowLines wordPos L (Icc 0 1) := by
  rw [cylinder_boundary_eq_lines, boundary_wordRow_pts]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem legs_eq_planeRibbon (top : Bool) (Y : FreeMonoidalCategory (C × Bool)) :
    (⨆ z ∈ (RibbonDiagramB.places Y).zip (RibbonDiagramB.ends Y),
        RibbonDiagramB.legFigure top z.1 z.2) =
      ⨆ a ∈ (RibbonDiagramB.boundary Y).pts,
        planeRibbon (RibbonDiagramB.leg top a.1.2) (Icc 0 1) (outward a.2.2.2) a.2.2.1 := by
  rw [RibbonDiagramB.boundary_pts_eq]
  simp only [iSup_iUnion, RibbonDiagramB.point, image_singleton, iSup_singleton]
  rfl

/-- The figure of a coupon by ribbons in the plane. -/
theorem figure_coupon_planeRibbon (X Y : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) :
    (RibbonDiagramB.coupon X Y f).figure =
      (⨆ a ∈ (RibbonDiagramB.boundary X).pts,
        planeRibbon (RibbonDiagramB.leg false a.1.2) (Icc 0 1) (outward a.2.2.2) a.2.2.1) ⊔
      (⨆ a ∈ (RibbonDiagramB.boundary Y).pts,
        planeRibbon (RibbonDiagramB.leg true a.1.2) (Icc 0 1) (outward a.2.2.2) a.2.2.1) ⊔
      (∅, {(unitSquare.domRestrict RibbonDiagramB.square,
        Arrow.mk ((RibbonDiagramB.rowIso X).hom ≫ f ≫ (RibbonDiagramB.rowIso Y).inv))}) := by
  rw [← legs_eq_planeRibbon, ← legs_eq_planeRibbon]
  rfl

theorem isPlanarFigure_coupon (X Y : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) :
    IsPlanarFigure (RibbonDiagramB.coupon X Y f).figure := by
  rw [figure_coupon_planeRibbon]
  refine (IsPlanarFigure.sup ?_ ?_).sup (isPlanarFigure_of_fst_empty rfl) <;>
    exact isPlanarFigure_iSup₂ fun a _ =>
      isPlanarFigure_planeRibbon (fun t _ => by rw [RibbonDiagramB.deriv_leg]) _ _

variable {A B : List C} {p q : C}

/-! ### The parts -/

/-- The drawing of the left coupon strictly below the height `223 / 400`. -/
def lowPart (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) : Figure C :=
  let T := (RibbonDiagramB.coupon FreeMonoidalCategory.unit (leftRow A q) u).figure.map
    (placing 0 1 (1 / 2) (1 / 16))
  ({z ∈ T.1 | z.1.2.2 < 223 / 400}, T.2)

/-- The drawing of the right coupon above the height `29 / 48`. -/
def highPart (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B)) : Figure C :=
  let T := (RibbonDiagramB.coupon (FreeMonoidalCategory.of (p, false)) (wordRow B) g).figure.map
    (placing (1 / 2) (1 / 2) (19 / 32) (1 / 32))
  ({z ∈ T.1 | 29 / 48 ≤ z.1.2.2}, T.2)

/-- The square of the pairing in the fused ball. -/
def pairPlaque (c : q ⟶ pᘁ) : Figure C :=
  (∅, {(fun z : unitSquare => ((1 / 2 : ℝ), 5 / 8 + z.1.1 / 4, (55 + z.1.2) / 96), Arrow.mk c)})

theorem isPlanarFigure_lowPart (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) :
    IsPlanarFigure (lowPart u) :=
  ((isPlanarFigure_coupon FreeMonoidalCategory.unit (leftRow A q) u).map_placing _ _ _ _).cut
    fun p => p.2.2 < 223 / 400

/-- The squeezed left coupon is the low part and lines. -/
theorem map_leftCoupon (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) :
    (RibbonDiagramB.coupon FreeMonoidalCategory.unit (leftRow A q) u).figure.map
        (placing 0 1 (1 / 2) (1 / 16)) =
      lowPart u ⊔ linesOver (RibbonDiagramB.boundary (leftRow A q)).pts
        (Icc (223 / 400) (9 / 16)) := by
  set f := placing 0 1 (1 / 2) (1 / 16)
  have hleg : ∀ (y s : ℝ) (X : C),
      (planeRibbon (RibbonDiagramB.leg true y) (Icc 0 1) s X).map f =
        (planeRibbon (RibbonDiagramB.leg true y) (Icc 0 (2 / 3)) s X).map f ⊔
          planeRibbon (lineCurve y) (Icc (5 / 9) (223 / 400)) s X ⊔
            planeRibbon (lineCurve y) (Icc (223 / 400) (9 / 16)) s X := fun y s X => by
    rw [← planeRibbon_Icc_sup _ (show (0 : ℝ) ≤ 2 / 3 by norm_num)
        (show (2 / 3 : ℝ) ≤ 1 by norm_num),
      Figure.map_sup, planeRibbon_leg_top, map_placing_lineCurve _ _ _ (by norm_num), sup_assoc,
      planeRibbon_Icc_sup _ (by norm_num) (by norm_num)]
    norm_num
  refine (cut_sup_eq (fun p => p.2.2 < 223 / 400) ?_ fun z hz => ?_).symm
  · rw [figure_coupon_planeRibbon FreeMonoidalCategory.unit (leftRow A q) u, Figure.map_sup,
      Figure.map_sup]
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    simp only [linesOver, Figure.map_biSup, hleg]
    exact iSup₂_mono fun a _ => le_sup_right
  · rw [figure_coupon_planeRibbon FreeMonoidalCategory.unit (leftRow A q) u, Figure.map_sup,
      Figure.map_sup] at hz
    rcases hz with (hz | hz) | hz
    · obtain ⟨z₀, hz₀, -⟩ := hz
      obtain ⟨a, ha, -⟩ := mem_fst_iSup₂.1 hz₀
      exact ha.elim
    · simp only [Figure.map_biSup] at hz
      obtain ⟨a, ha, hz⟩ := mem_fst_iSup₂.1 hz
      rw [hleg] at hz
      rcases hz with (hz | hz) | hz
      · obtain ⟨z₀, hz₀, rfl⟩ := hz
        obtain ⟨t, ht, e⟩ := exists_of_mem_planeRibbon hz₀
        left
        show 1 / 2 + 1 / 16 * z₀.1.2.2 < (223 / 400 : ℝ)
        rw [e, RibbonDiagramB.leg_apply]
        simp only [if_true]
        linarith [ht.2]
      · obtain ⟨t, ht, h⟩ := hz
        rcases ht.2.lt_or_eq with hlt | heq
        · left
          obtain ⟨_, -, _, -, _, rfl⟩ := h
          exact hlt
        · exact Or.inr (mem_fst_iSup₂.2 ⟨a, ha, t, ⟨heq.ge, by rw [heq]; norm_num⟩, h⟩)
      · exact Or.inr (mem_fst_iSup₂.2 ⟨a, ha, hz⟩)
    · obtain ⟨z₀, hz₀, -⟩ := hz
      exact hz₀.elim

/-- The squeezed right coupon is the high part and a line. -/
theorem map_rightCoupon (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B)) :
    (RibbonDiagramB.coupon (FreeMonoidalCategory.of (p, false)) (wordRow B) g).figure.map
        (placing (1 / 2) (1 / 2) (19 / 32) (1 / 32)) =
      highPart g ⊔ planeRibbon (lineCurve (3 / 4)) (Icc (19 / 32) (29 / 48)) (-1) p := by
  set f := placing (1 / 2) (1 / 2) (19 / 32) (1 / 32)
  have hbot : (⨆ a ∈ (RibbonDiagramB.boundary (FreeMonoidalCategory.of (p, false))).pts,
      planeRibbon (RibbonDiagramB.leg false a.1.2) (Icc 0 1) (outward a.2.2.2) a.2.2.1).map f =
      planeRibbon (lineCurve (3 / 4)) (Icc (19 / 32) (29 / 48)) (-1) p := by
    rw [show (RibbonDiagramB.boundary (FreeMonoidalCategory.of (p, false))).pts =
      {((((1 / 2 : ℝ), (1 / 2 : ℝ)), ((1 : ℝ), (0 : ℝ)), p, false) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)} from rfl, iSup_singleton,
      map_leg_middle _ _ _ _ (by norm_num)]
    norm_num [outward]
  refine (cut_sup_eq (fun p => 29 / 48 ≤ p.2.2) ?_ fun z hz => ?_).symm
  · rw [figure_coupon_planeRibbon (FreeMonoidalCategory.of (p, false)) (wordRow B) g,
      Figure.map_sup,
      Figure.map_sup, hbot]
    exact le_sup_of_le_left le_sup_left
  · rw [figure_coupon_planeRibbon (FreeMonoidalCategory.of (p, false)) (wordRow B) g,
      Figure.map_sup,
      Figure.map_sup, hbot] at hz
    rcases hz with (hz | hz) | hz
    · exact Or.inr hz
    · left
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      obtain ⟨a, -, hz₀⟩ := mem_fst_iSup₂.1 hz₀
      obtain ⟨t, ht, e⟩ := exists_of_mem_planeRibbon hz₀
      show (29 / 48 : ℝ) ≤ 19 / 32 + 1 / 32 * z₀.1.2.2
      rw [e, RibbonDiagramB.leg_apply]
      simp only [if_true]
      linarith [ht.1]
    · obtain ⟨z₀, hz₀, -⟩ := hz
      exact hz₀.elim

/-- The squeezed pairing is two lines and its square. -/
theorem map_pairCoupon (c : q ⟶ pᘁ) :
    (RibbonDiagramB.coupon (FreeMonoidalCategory.of (q, true))
        (FreeMonoidalCategory.of (p, false)) c).figure.map
        (placing (1 / 2) (1 / 2) (9 / 16) (1 / 32)) =
      planeRibbon (lineCurve (3 / 4)) (Icc (9 / 16) (55 / 96)) 1 q ⊔
        planeRibbon (lineCurve (3 / 4)) (Icc (56 / 96) (19 / 32)) (-1) p ⊔ pairPlaque c := by
  have hpt : ∀ a : C × Bool, (RibbonDiagramB.boundary (FreeMonoidalCategory.of a)).pts =
      {((((1 / 2 : ℝ), (1 / 2 : ℝ)), ((1 : ℝ), (0 : ℝ)), a.1, a.2) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)} := fun a => rfl
  rw [figure_coupon_planeRibbon (FreeMonoidalCategory.of (q, true))
      (FreeMonoidalCategory.of (p, false)) c, hpt, hpt, iSup_singleton, iSup_singleton,
      Figure.map_sup,
    Figure.map_sup, map_leg_middle _ _ _ _ (by norm_num), map_leg_middle _ _ _ _ (by norm_num)]
  congr 1
  · norm_num [outward]
  · refine Prod.ext (image_empty _) ?_
    rw [pairPlaque, Figure.map, image_singleton]
    refine congrArg singleton (Prod.ext (funext fun z => ?_) ?_)
    · simp only [Function.comp_apply, domRestrict_apply, RibbonDiagramB.square, placing,
        Prod.mk.injEq, true_and]
      constructor <;> ring
    · show Arrow.mk (𝟙 q ≫ c ≫ 𝟙 pᘁ) = Arrow.mk c
      rw [Category.id_comp, Category.comp_id]

/-- The cup in the cube. -/
theorem map_cup (p : C) :
    (RibbonDiagramB.cup p : RibbonDiagramB C _ _).figure.map (placing 0 1 (1 / 2) (1 / 16)) =
      planeRibbon cupPath (Icc 0 1) (-1) p := by
  have hfig : (RibbonDiagramB.cup p : RibbonDiagramB C _ _).figure =
      planeRibbon (arc true 0 (1 / 2, 1 / 2)) (Icc 0 1) (-1) p := by
    refine Eq.trans (show _ = (RibbonDiagramB.point (p, true)).arcsFigure true 0 from rfl) ?_
    rw [arcsFigure_point]
    rfl
  have hd : Differentiable ℝ (arc true 0 ((1 / 2 : ℝ), (1 / 2 : ℝ))) := by
    refine (differentiable_const _).add ?_ |>.prodMk (((differentiable_const _).add
      (((contDiff_smoothStep _ _).differentiable (by simp)).div_const 2)).prodMk
      ((differentiable_const _).sub ((contDiff_arcHeight.differentiable (by simp)).const_mul _)))
    simp
  rw [hfig, map_placing_planeRibbon _ _ _ _ hd]
  congr 1
  funext s
  simp [arc, placing, cupPath, level, outward]
  constructor <;> ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The turned strand over its heights is two lines and the arc. -/
theorem planeRibbon_bandCurve (X : C) :
    planeRibbon bandCurve (Icc (37 / 64) (29 / 48)) (-1) X =
      planeRibbon (lineCurve (1 / 4)) (Icc (9 / 16) 1) 1 X ⊔ planeRibbon cupPath (Icc 0 1) (-1) X ⊔
        planeRibbon (lineCurve (3 / 4)) (Icc (9 / 16) (29 / 48)) (-1) X := by
  rw [planeRibbon_reparam (γ := bandCurve) (γ' := cupPath) (s' := -1) bandParam X
    (fun t _ => rfl) fun t _ =>
      ⟨_, (deriv_bandParam_pos t).ne', _, deriv_bandParam_pos t, deriv_bandCurve t, rfl⟩,
    contDiff_bandParam.continuous.continuousOn.image_Icc_of_monotoneOn (by norm_num)
      (strictMono_bandParam.monotone.monotoneOn _),
    bandParam_of_le (by norm_num), bandParam_of_ge (by norm_num)]
  norm_num only
  rw [← planeRibbon_Icc_sup _ (show (-7 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 5 / 3 by norm_num),
    ← planeRibbon_Icc_sup cupPath (show (-7 : ℝ) ≤ 0 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)]
  congr 1
  · congr 1
    rw [planeRibbon_reparam (γ' := lineCurve (1 / 4)) (s' := 1) (fun t => 9 / 16 - t / 16) X
      (fun t ht => ?_) fun t ht => ⟨-(1 / 16), by norm_num, 1 / 16, by norm_num, ?_, by norm_num⟩]
    · congr 1
      ext x
      constructor
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
        constructor <;> dsimp only <;> linarith
      · rintro ⟨h1, h2⟩
        exact ⟨9 - 16 * x, ⟨by linarith, by linarith⟩, by ring⟩
    · simp only [cupPath, lineCurve,
        smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (show t ≤ 1 / 3 by linarith [ht.2]),
        arcHeight_of_le (show t ≤ 1 / 3 by linarith [ht.2]), Prod.mk.injEq, true_and]
      constructor <;> ring
    · rw [deriv_cupPath, deriv_lineCurve, deriv_smoothStep_of_le_third (by linarith [ht.2]),
        (hasDerivAt_arcHeight t).deriv,
        smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (by linarith [ht.2]),
        deriv_smoothStep_of_le_third (by linarith [ht.2])]
      norm_num
  · rw [planeRibbon_reparam (γ' := lineCurve (3 / 4)) (s' := -1) (fun t => 1 / 2 + 1 / 16 * t) X
      (fun t ht => ?_) fun t ht => ⟨1 / 16, by norm_num, 1 / 16, by norm_num, ?_, rfl⟩,
      image_affine_interval (by norm_num : (0 : ℝ) < 1 / 16)]
    · norm_num
    · simp only [cupPath, lineCurve,
        smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (show 2 / 3 ≤ t by linarith [ht.1]),
        arcHeight_of_ge (show 2 / 3 ≤ t by linarith [ht.1]), Prod.mk.injEq, true_and]
      constructor <;> ring
    · rw [deriv_cupPath, deriv_lineCurve, deriv_smoothStep_of_ge_two_thirds (by linarith [ht.1]),
        (hasDerivAt_arcHeight t).deriv,
        smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (by linarith [ht.1]),
        deriv_smoothStep_of_ge_two_thirds (by linarith [ht.1])]
      norm_num

/-! ### The drawings -/

theorem heightMap_cubeHeight : heightMap cubeHeight = placing 0 1 (1 / 2) (1 / 8) :=
  heightMap_eq_placing fun t => by unfold cubeHeight; ring

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem map_middle_roof (Y : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.boundary Y).cylinder.map (heightMap middleHeight) ⊔
        (RibbonDiagramB.boundary Y).cylinder.map (heightMap roofHeight) =
      linesOver (RibbonDiagramB.boundary Y).pts (Icc (5 / 8) 1) := by
  rw [heightMap_eq_placing (h := middleHeight) (m := 5 / 8) (n := 1 / 8) fun t => by
      unfold middleHeight; ring,
    heightMap_eq_placing (h := roofHeight) (m := 3 / 4) (n := 1 / 4) fun t => by
      unfold roofHeight; ring,
    map_cylinder_row _ _ (by norm_num), map_cylinder_row _ _ (by norm_num)]
  norm_num
  exact (linesOver_split _ (by norm_num) (by norm_num)).symm

/-- The figure of an expression under straight ribbons. -/
theorem figure_ballExpr_id {Y : FreeMonoidalCategory (C × Bool)}
    (F : RibbonDiagramB C FreeMonoidalCategory.unit Y) :
    (ballExpr F (RibbonDiagramB.id Y)).figure = F.figure.map (heightMap cubeHeight) ⊔
      linesOver (RibbonDiagramB.boundary Y).pts (Icc (5 / 8) 1) := by
  rw [figure_ballExpr, sup_assoc, ← map_middle_roof]
  rfl

/-- **The left drawing.** -/
theorem figure_leftExpr_eq (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) :
    (ballExpr (leftExpr u) (RibbonDiagramB.id _)).figure =
      lowPart u ⊔ rowLines frontPos A (Icc (223 / 400) 1) ⊔
        planeRibbon (lineCurve (3 / 4)) (Icc (223 / 400) 1) 1 q := by
  rw [figure_ballExpr_id, show (leftExpr u).figure =
    (RibbonDiagramB.coupon FreeMonoidalCategory.unit (leftRow A q) u).figure.map (squeeze false) ⊔
      (RibbonDiagramB.boundary (leftRow A q)).cylinder.map (squeeze true) from rfl, Figure.map_sup,
    heightMap_cubeHeight, retraction_eq_placing, retraction_eq_placing, map_placing_comp,
    map_placing_comp,
    sup_assoc (lowPart u), ← linesOver_leftRow,
    linesOver_split _ (show (223 / 400 : ℝ) ≤ 9 / 16 by norm_num)
      (show (9 / 16 : ℝ) ≤ 1 by norm_num),
    linesOver_split _ (show (9 / 16 : ℝ) ≤ 5 / 8 by norm_num) (show (5 / 8 : ℝ) ≤ 1 by norm_num)]
  norm_num [level]
  rw [map_leftCoupon, map_cylinder_row _ _ (by norm_num)]
  norm_num
  apply le_antisymm <;> simp only [sup_assoc] <;> repeat' apply sup_le
  all_goals repeat' first
    | (with_reducible exact le_sup_left)
    | (with_reducible exact le_rfl)
    | apply le_sup_of_le_right

/-- **The right drawing.** -/
theorem figure_rightExpr_eq (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B)) :
    (ballExpr (rightExpr g) (RibbonDiagramB.id _)).figure =
      highPart g ⊔ rowLines (fun i => wordPos (i + 1)) B (Icc (5 / 8) 1) ⊔
        planeRibbon bandCurve (Icc (37 / 64) (29 / 48)) (-1) p := by
  rw [figure_ballExpr_id, show (rightExpr g).figure =
    (RibbonDiagramB.cup p : RibbonDiagramB C _ _).figure.map (squeeze false) ⊔
      ((RibbonDiagramB.boundary (FreeMonoidalCategory.of (p, true))).cylinder.map
          (Block.tube fun _ => Block.lHalf) ⊔
        ((RibbonDiagramB.boundary (FreeMonoidalCategory.of (p, false))).cylinder.map
            (squeeze false) ⊔
          (RibbonDiagramB.coupon (FreeMonoidalCategory.of (p, false)) (wordRow B) g).figure.map
            (squeeze true)).map (Block.tube fun _ => Block.rHalf)).map (squeeze true) from rfl]
  simp only [Figure.map_sup, heightMap_cubeHeight, lHalfTube_eq_placing,
    rHalfTube_eq_placing, retraction_eq_placing, map_placing_comp]
  norm_num [level]
  rw [map_cup, map_rightCoupon, map_cylinder_point _ _ _ _ (by norm_num),
    map_cylinder_point _ _ _ _ (by norm_num), linesOver_wordRow_cons, planeRibbon_bandCurve,
    ← planeRibbon_Icc_sup (lineCurve (1 / 4)) (show (9 / 16 : ℝ) ≤ 5 / 8 by norm_num)
      (show (5 / 8 : ℝ) ≤ 1 by norm_num),
    ← planeRibbon_Icc_sup (lineCurve (3 / 4)) (show (9 / 16 : ℝ) ≤ 19 / 32 by norm_num)
      (show (19 / 32 : ℝ) ≤ 29 / 48 by norm_num)]
  norm_num [outward]
  apply le_antisymm <;> simp only [sup_assoc] <;> repeat' apply sup_le
  all_goals repeat' first
    | (with_reducible exact le_sup_left)
    | (with_reducible exact le_rfl)
    | apply le_sup_of_le_right

/-- **The fused drawing.** -/
theorem figure_fusedExpr_eq (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) (c : q ⟶ pᘁ)
    (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B)) :
    (ballExpr (fusedExpr u c g) (RibbonDiagramB.id _)).figure =
      lowPart u ⊔ rowLines frontPos A (Icc (223 / 400) 1) ⊔ highPart g ⊔
        rowLines (fun i => wordPos (i + 1)) B (Icc (5 / 8) 1) ⊔
        planeRibbon (lineCurve (3 / 4)) (Icc (223 / 400) (55 / 96)) 1 q ⊔ pairPlaque c ⊔
        planeRibbon (lineCurve (3 / 4)) (Icc (56 / 96) (29 / 48)) (-1) p := by
  rw [figure_ballExpr_id, show (fusedExpr u c g).figure =
    (RibbonDiagramB.coupon FreeMonoidalCategory.unit (leftRow A q) u).figure.map (squeeze false) ⊔
      ((RibbonDiagramB.boundary (wordRow A)).cylinder.map (Block.tube fun _ => Block.lHalf) ⊔
        ((RibbonDiagramB.coupon (FreeMonoidalCategory.of (q, true))
            (FreeMonoidalCategory.of (p, false)) c).figure.map (squeeze false) ⊔
          (RibbonDiagramB.coupon (FreeMonoidalCategory.of (p, false)) (wordRow B) g).figure.map
            (squeeze true)).map (Block.tube fun _ => Block.rHalf)).map (squeeze true) from rfl]
  simp only [Figure.map_sup, heightMap_cubeHeight, lHalfTube_eq_placing,
    rHalfTube_eq_placing, retraction_eq_placing, map_placing_comp]
  norm_num [level]
  rw [map_leftCoupon, map_rightCoupon, map_pairCoupon, linesOver_fusedRow, linesOver_leftRow,
    cylinder_wordRow, map_rowLines (pos' := frontPos) (fun i => by unfold frontPos; ring) _ _
      (by norm_num),
    rowLines_split frontPos A (show (223 / 400 : ℝ) ≤ 5 / 8 by norm_num)
      (show (5 / 8 : ℝ) ≤ 1 by norm_num),
    rowLines_split frontPos A (show (223 / 400 : ℝ) ≤ 9 / 16 by norm_num)
      (show (9 / 16 : ℝ) ≤ 5 / 8 by norm_num),
    ← planeRibbon_Icc_sup (lineCurve (3 / 4)) (show (223 / 400 : ℝ) ≤ 9 / 16 by norm_num)
      (show (9 / 16 : ℝ) ≤ 55 / 96 by norm_num),
    ← planeRibbon_Icc_sup (lineCurve (3 / 4)) (show (7 / 12 : ℝ) ≤ 19 / 32 by norm_num)
      (show (19 / 32 : ℝ) ≤ 29 / 48 by norm_num)]
  norm_num
  apply le_antisymm <;> simp only [sup_assoc] <;> repeat' apply sup_le
  all_goals repeat' first
    | (with_reducible exact le_sup_left)
    | (with_reducible exact le_rfl)
    | apply le_sup_of_le_right

/-! ### Where the parts lie -/

/-- The low part lies in the plane below the height `223 / 400`. -/
theorem lowPart_mem (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) :
    (∀ z ∈ (lowPart u).1, z.1.1 = 1 / 2 ∧ z.1.2.1 ∈ Ioo (0 : ℝ) 1 ∧
        z.1.2.2 ∈ Ico (1 / 2 : ℝ) (223 / 400)) ∧
      ∀ w ∈ (lowPart u).2, ∀ x, (w.1 x).1 = 1 / 2 ∧ (w.1 x).2.1 ∈ Ioo (0 : ℝ) 1 ∧
        (w.1 x).2.2 ∈ Ico (1 / 2 : ℝ) (223 / 400) := by
  constructor
  · rintro _ ⟨⟨z₀, hz₀, rfl⟩, hle⟩
    rw [figure_coupon_planeRibbon FreeMonoidalCategory.unit (leftRow A q) u] at hz₀
    rcases hz₀ with (hz | hz) | hz
    · obtain ⟨a, ha, -⟩ := mem_fst_iSup₂.1 hz
      exact ha.elim
    · obtain ⟨a, ha, hz⟩ := mem_fst_iSup₂.1 hz
      obtain ⟨t, ht, e⟩ := exists_of_mem_planeRibbon hz
      have hy := RibbonDiagramB.leg_snd_mem ((RibbonDiagramB.boundary _).mem_openSquare a ha).2
        true t
      refine ⟨by simp [placing, e, RibbonDiagramB.leg], by simpa [placing, e] using hy,
        ?_, hle⟩
      simp only [placing, e, RibbonDiagramB.leg, if_true]
      linarith [ht.1]
    · exact hz.elim
  · rintro _ ⟨w, hw, rfl⟩ x
    rw [figure_coupon_planeRibbon FreeMonoidalCategory.unit (leftRow A q) u] at hw
    simp only [Prod.snd_sup, Prod.snd_iSup, planeRibbon, iSup_eq_iUnion, iUnion_empty, sup_eq_union,
      empty_union, mem_singleton_iff] at hw
    subst hw
    obtain ⟨h1, h2⟩ := x.2
    simp only [Function.comp_apply, domRestrict_apply, RibbonDiagramB.square, placing]
    exact ⟨trivial, ⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1],
      by linarith [h2.2]⟩

/-- The high part lies in the plane above the height `29 / 48`, and as near to the place `3 / 4`
as the square and the points of the row. -/
theorem highPart_mem (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B)) {r : ℝ} (hr : 1 / 8 ≤ r)
    (hB : ∀ j < B.length, |wordPos (j + 1) - 1 / 4| ≤ r) :
    (∀ z ∈ (highPart g).1, z.1.1 = 1 / 2 ∧ |z.1.2.1 - 3 / 4| ≤ r ∧
        z.1.2.2 ∈ Icc (29 / 48 : ℝ) (5 / 8)) ∧
      ∀ w ∈ (highPart g).2, ∀ x, (w.1 x).1 = 1 / 2 ∧ |(w.1 x).2.1 - 3 / 4| ≤ r ∧
        (w.1 x).2.2 ∈ Icc (29 / 48 : ℝ) (5 / 8) := by
  constructor
  · rintro _ ⟨⟨z₀, hz₀, rfl⟩, hle⟩
    rw [figure_coupon_planeRibbon (FreeMonoidalCategory.of (p, false)) (wordRow B) g] at hz₀
    rcases hz₀ with (hz | hz) | hz
    · obtain ⟨a, ha, hz⟩ := mem_fst_iSup₂.1 hz
      obtain ⟨t, ht, e⟩ := exists_of_mem_planeRibbon hz
      obtain rfl : a = ((((1 / 2 : ℝ), (1 / 2 : ℝ)), ((1 : ℝ), (0 : ℝ)), p, false) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) := ha
      refine ⟨by simp [placing, e, RibbonDiagramB.leg], ?_, hle, ?_⟩
      · simp only [placing, e, RibbonDiagramB.leg]
        norm_num
        linarith
      · simp only [placing, e, RibbonDiagramB.leg, Bool.false_eq_true, if_false]
        linarith [ht.2]
    · obtain ⟨a, ha, hz⟩ := mem_fst_iSup₂.1 hz
      obtain ⟨t, ht, e⟩ := exists_of_mem_planeRibbon hz
      rw [boundary_wordRow_pts] at ha
      obtain ⟨k, rfl⟩ := ha
      refine ⟨by simp [placing, e, RibbonDiagramB.leg], ?_, hle, ?_⟩
      · have h := hB k k.2
        rw [wordPos_succ] at h
        have h0 := RibbonDiagramB.legStep_nonneg true t
        have h1 := RibbonDiagramB.legStep_le_one true t
        simp only [placing, e, RibbonDiagramB.leg_apply]
        rw [show (1 / 2 : ℝ) + 1 / 2 * (wordPos k + 1 / 2 + RibbonDiagramB.legStep true t *
            (1 / 4 - (wordPos k + 1 / 2) / 2)) - 3 / 4 =
          (1 / 4 + wordPos k / 2 - 1 / 4) * (1 - RibbonDiagramB.legStep true t / 2) by ring,
          abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 - RibbonDiagramB.legStep true t / 2 by linarith)]
        nlinarith [abs_nonneg (1 / 4 + wordPos k / 2 - 1 / 4 : ℝ)]
      · simp only [placing, e, RibbonDiagramB.leg, if_true]
        linarith [ht.2]
    · exact hz.elim
  · rintro _ ⟨w, hw, rfl⟩ x
    rw [figure_coupon_planeRibbon (FreeMonoidalCategory.of (p, false)) (wordRow B) g] at hw
    simp only [Prod.snd_sup, Prod.snd_iSup, planeRibbon, iSup_eq_iUnion, iUnion_empty, sup_eq_union,
      empty_union, mem_singleton_iff] at hw
    subst hw
    obtain ⟨h1, h2⟩ := x.2
    simp only [Function.comp_apply, domRestrict_apply, RibbonDiagramB.square, placing, abs_le]
    exact ⟨trivial, ⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1],
      by linarith [h2.2]⟩

end BordismPresentation.ModularFunctor

end
