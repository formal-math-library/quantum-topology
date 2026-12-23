import Canon.Lemmas.SSet.CodiscreteMaps
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Family

/-!
# Slides of families of planar members

Values of families of planar members in three directions are given naturally.  A family whose
values keep to one side of a window slides to a constant one: first the values move to a constant
on that side, then the intervals to fixed ones.  All the way it is a family whose values avoid the
window, so it has values.

## Main definitions

* `TangleGeneral.Values.ModelTheory Z`: natural values of families of planar members.
* `TangleGeneral.Values.SlideTarget`: intervals and a value a family may slide to.
* `TangleGeneral.Values.IsSlidable G T q`: the families which may slide.

## Main results

* `TangleGeneral.Values.isSlidable_of_bounds`: families beside a window slide.
* `TangleGeneral.Values.IsSlidable.slide`: a slide is a model.
-/

open CategoryTheory Opposite Set Function
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K K' : Fin 3 → SimplexCategory}

/-! ### Theories of planar members -/

/-- **Natural values of families of planar members** in a diagram of three directions: the
allowed families include those whose values avoid the window, and the values commute with
selecting intervals and with affine changes of parameters. -/
structure ModelTheory (Z : Local.Diagram 3) where
  /-- The allowed intervals and functions. -/
  Allowed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Fin 3 → SimplexCategory} :
    SolidGrid E K → ((Fin 2 → ℝ) × E → ℝ) → Prop
  /-- Selected intervals are allowed. -/
  allowed_reindex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K K' : Fin 3 → SimplexCategory} {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ}
    (ha : Allowed G q) (θ : K' ⟶ K) : Allowed (G.reindex θ) q
  /-- Values avoiding the window are allowed. -/
  allowed_of_avoids {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Fin 3 → SimplexCategory} {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ}
    (h : IsSolidModel G q) (hq : ∀ p, ∀ z ∈ G.box p, q (z, p) ∉ G.span 2 p) : Allowed G q
  /-- The values. -/
  value {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Fin 3 → SimplexCategory}
    {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ} :
    IsSolidModel G q → Allowed G q → (SSet.codisc E ⟶ Z.obj (op K))
  /-- Values commute with selecting intervals. -/
  value_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K K' : Fin 3 → SimplexCategory} {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ}
    (h : IsSolidModel G q) (ha : Allowed G q) (θ : K' ⟶ K) :
    value h ha ≫ Z.map θ.op = value (h.reindex θ) (allowed_reindex ha θ)
  /-- Values agree where two families agree along affine maps of parameters. -/
  value_congr_along {E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Fin 3 → SimplexCategory}
    {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ} {G' : SolidGrid F K}
    {q' : (Fin 2 → ℝ) × F → ℝ} (h : IsSolidModel G q) (ha : Allowed G q)
    (h' : IsSolidModel G' q') (ha' : Allowed G' q') (φ : P →ᴬ[ℝ] E) (ψ : P →ᴬ[ℝ] F)
    (hlo : ∀ r y x, G.lo r y (φ x) = G'.lo r y (ψ x))
    (hhi : ∀ r y x, G.hi r y (φ x) = G'.hi r y (ψ x))
    (hq : ∀ z x, q (z, φ x) = q' (z, ψ x)) {n : ℕ} (v : Fin (n + 1) → P) :
    SSet.codiscSimplex (φ ∘ v) ≫ value h ha = SSet.codiscSimplex (ψ ∘ v) ≫ value h' ha'

/-- Values agree along an affine map of parameters. -/
theorem ModelTheory.value_congr {Z : Local.Diagram 3} (τ : ModelTheory Z) {G : SolidGrid E K}
    {q : (Fin 2 → ℝ) × E → ℝ} {G' : SolidGrid F K} {q' : (Fin 2 → ℝ) × F → ℝ}
    (h : IsSolidModel G q) (ha : τ.Allowed G q) (h' : IsSolidModel G' q') (ha' : τ.Allowed G' q')
    (φ : F →ᴬ[ℝ] E) (hlo : ∀ r y x, G.lo r y (φ x) = G'.lo r y x)
    (hhi : ∀ r y x, G.hi r y (φ x) = G'.hi r y x) (hq : ∀ z x, q (z, φ x) = q' (z, x))
    {n : ℕ} (v : Fin (n + 1) → F) :
    SSet.codiscSimplex (φ ∘ v) ≫ τ.value h ha = SSet.codiscSimplex v ≫ τ.value h' ha' :=
  τ.value_congr_along h ha h' ha' φ (ContinuousAffineMap.id ℝ F) hlo hhi hq v

/-- A model whose values avoid the window. -/
theorem isSolidModel_of_avoids {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ}
    (hs : ContDiff ℝ ∞ q) (hb : ∀ p, ∀ z ∈ G.box p, |q (z, p)| ≤ 400)
    (hw : ∀ p, -1 ≤ G.lo 2 0 p ∧ G.hi 2 (Fin.last _) p ≤ 1)
    (hq : ∀ p, ∀ z ∈ G.box p, q (z, p) ∉ Icc (G.lo 2 0 p) (G.hi 2 (Fin.last _) p)) :
    IsSolidModel G q where
  smooth := hs
  bound := hb
  window := hw
  first_plane _ p z hz _ h := hq p z hz (Ioo_subset_Icc_self h)
  second_plane _ p z hz _ _ h := hq p z hz (Ioo_subset_Icc_self h)
  critical y p z hz _ h := hq p z hz
    (Icc_subset_Icc (G.monotone_lo 2 p (Fin.zero_le y)) (G.monotone_hi 2 p (Fin.le_last y)) h)

/-! ### The constants of objects and slides -/

/-- Intervals in the three directions and a value beside that of the last one. -/
structure SlideTarget where
  /-- The left ends. -/
  lo : Fin 3 → ℝ
  /-- The right ends. -/
  hi : Fin 3 → ℝ
  /-- The intervals are nondegenerate. -/
  lo_lt_hi : ∀ r, lo r < hi r
  /-- The value. -/
  height : ℝ
  /-- The last interval is near zero. -/
  window : -1 ≤ lo 2 ∧ hi 2 ≤ 1
  /-- The value is bounded. -/
  bound : |height| ≤ 400
  /-- The value is off the last interval. -/
  off : height ∉ Icc (lo 2) (hi 2)

namespace SlideTarget

variable (T : SlideTarget)

/-- The constant intervals of a target. -/
def grid (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Fin 3 → SimplexCategory) :
    SolidGrid E K where
  lo r _ _ := T.lo r
  hi r _ _ := T.hi r
  contDiff_lo _ _ := contDiff_const
  contDiff_hi _ _ := contDiff_const
  lo_lt_hi r _ _ := T.lo_lt_hi r
  monotone_lo _ _ _ _ _ := le_rfl
  monotone_hi _ _ _ _ _ := le_rfl

/-- The constant model of a target. -/
theorem isSolidModel (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Fin 3 → SimplexCategory) : IsSolidModel (T.grid E K) fun _ ↦ T.height :=
  isSolidModel_of_avoids contDiff_const (fun _ _ _ ↦ T.bound) (fun _ ↦ T.window)
    fun _ _ _ ↦ T.off

/-- The values of the constant model avoid the window. -/
theorem avoids (p : E) : ∀ z ∈ (T.grid E K).box p, T.height ∉ (T.grid E K).span 2 p :=
  fun _ _ h ↦ T.off (Ioo_subset_Icc_self h)

end SlideTarget

/-- The time of the moves of intervals: still before one half. -/
def gridTime (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1)

/-- The time of the moves of values: still after one half. -/
def valueTime (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t)

/-- Before one half the intervals wait, afterwards the values. -/
theorem gridTime_eq_zero_or (t : ℝ) : gridTime t = 0 ∨ valueTime t = 1 := by
  rcases le_total t (1 / 2) with h | h
  · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by linarith))
  · exact Or.inr (Real.smoothTransition.one_of_one_le (by linarith))

/-- The times at the ends. -/
theorem times_ends : gridTime 0 = 0 ∧ valueTime 0 = 0 ∧ gridTime 1 = 1 ∧ valueTime 1 = 1 :=
  ⟨Real.smoothTransition.zero_of_nonpos (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num)⟩

/-- The times are smooth. -/
theorem contDiff_times : ContDiff ℝ ∞ gridTime ∧ ContDiff ℝ ∞ valueTime :=
  ⟨Real.smoothTransition.contDiff.comp (by fun_prop),
    Real.smoothTransition.contDiff.comp (by fun_prop)⟩

/-- A convex combination of values above a bound lies above it. -/
theorem lt_mix {m a b t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (ha : m < a) (hb : m < b) :
    m < (1 - t) * a + t * b :=
  lt_of_lt_of_le (lt_min ha hb) (by
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.2 ht₁),
      mul_le_mul_of_nonneg_left (min_le_right a b) ht₀])

/-- A convex combination of values under a bound lies under it. -/
theorem mix_lt {m a b t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (ha : a < m) (hb : b < m) :
    (1 - t) * a + t * b < m := by
  linarith [lt_mix ht₀ ht₁ (neg_lt_neg ha) (neg_lt_neg hb)]

variable (G : SolidGrid E K) (T : SlideTarget) (q : (Fin 2 → ℝ) × E → ℝ)

/-- **The intervals of a slide.** -/
def slideSolid : SolidGrid (E × ℝ) K where
  lo r y x := (1 - gridTime x.2) * G.lo r y x.1 + gridTime x.2 * T.lo r
  hi r y x := (1 - gridTime x.2) * G.hi r y x.1 + gridTime x.2 * T.hi r
  contDiff_lo r y := by
    have := contDiff_times.1
    have := G.contDiff_lo r y
    fun_prop
  contDiff_hi r y := by
    have := contDiff_times.1
    have := G.contDiff_hi r y
    fun_prop
  lo_lt_hi r y x := by
    have h₀ : 0 ≤ gridTime x.2 := Real.smoothTransition.nonneg _
    have h₁ : gridTime x.2 ≤ 1 := Real.smoothTransition.le_one _
    linarith [lt_mix h₀ h₁ (sub_pos.2 (G.lo_lt_hi r y x.1)) (sub_pos.2 (T.lo_lt_hi r))]
  monotone_lo r x _ _ h := add_le_add_left (mul_le_mul_of_nonneg_left (G.monotone_lo r x.1 h)
    (sub_nonneg.2 (Real.smoothTransition.le_one _))) _
  monotone_hi r x _ _ h := add_le_add_left (mul_le_mul_of_nonneg_left (G.monotone_hi r x.1 h)
    (sub_nonneg.2 (Real.smoothTransition.le_one _))) _

/-- **The function of a slide.** -/
def slideHeight (z : (Fin 2 → ℝ) × (E × ℝ)) : ℝ :=
  (1 - valueTime z.2.2) * q (z.1, z.2.1) + valueTime z.2.2 * T.height

/-- A slice which may slide: a bounded model whose values lie on one side of its last intervals
and the target one, on the side of the target value. -/
structure IsSlidable : Prop where
  /-- The slice is a model. -/
  isModel : IsSolidModel G q
  /-- The target value is off the hull of the last intervals. -/
  value : ∀ p, max (G.hi 2 (Fin.last _) p) (T.hi 2) < T.height ∨
    T.height < min (G.lo 2 0 p) (T.lo 2)
  /-- The values lie on its side. -/
  side : ∀ p, ∀ z ∈ G.box p,
    max (G.hi 2 (Fin.last _) p) (T.hi 2) < q (z, p) ∧
        max (G.hi 2 (Fin.last _) p) (T.hi 2) < T.height ∨
      q (z, p) < min (G.lo 2 0 p) (T.lo 2) ∧ T.height < min (G.lo 2 0 p) (T.lo 2)

variable {G T q}

/-- **Slices beside a window slide.** -/
theorem isSlidable_of_bounds (h : IsSolidModel G q) (m M : E → ℝ)
    (hG : ∀ p, m p ≤ G.lo 2 0 p ∧ G.hi 2 (Fin.last _) p ≤ M p)
    (hT : ∀ p, m p ≤ T.lo 2 ∧ T.hi 2 ≤ M p)
    (hs : (∀ p, M p < T.height ∧ ∀ z ∈ G.box p, M p < q (z, p)) ∨
      ∀ p, T.height < m p ∧ ∀ z ∈ G.box p, q (z, p) < m p) :
    IsSlidable G T q := by
  have hm : ∀ p, m p ≤ min (G.lo 2 0 p) (T.lo 2) := fun p ↦ le_min (hG p).1 (hT p).1
  have hM : ∀ p, max (G.hi 2 (Fin.last _) p) (T.hi 2) ≤ M p := fun p ↦ max_le (hG p).2 (hT p).2
  rcases hs with hs | hs
  · exact ⟨h, fun p ↦ Or.inl ((hM p).trans_lt (hs p).1), fun p z hz ↦
      Or.inl ⟨(hM p).trans_lt ((hs p).2 z hz), (hM p).trans_lt (hs p).1⟩⟩
  · exact ⟨h, fun p ↦ Or.inr ((hs p).1.trans_le (hm p)), fun p z hz ↦
      Or.inr ⟨((hs p).2 z hz).trans_le (hm p), (hs p).1.trans_le (hm p)⟩⟩

namespace IsSlidable

/-- Selecting intervals keeps slices sliding. -/
theorem reindex (h : IsSlidable G T q) (θ : K' ⟶ K) : IsSlidable (G.reindex θ) T q := by
  have hm : ∀ p, min (G.lo 2 0 p) (T.lo 2) ≤ min ((G.reindex θ).lo 2 0 p) (T.lo 2) := fun p ↦
    min_le_min_right _ (G.monotone_lo 2 p (Fin.zero_le _))
  have hM : ∀ p, max ((G.reindex θ).hi 2 (Fin.last _) p) (T.hi 2) ≤
      max (G.hi 2 (Fin.last _) p) (T.hi 2) := fun p ↦
    max_le_max_right _ (G.monotone_hi 2 p (Fin.le_last _))
  refine ⟨h.isModel.reindex θ, fun p ↦ (h.value p).imp (hM p).trans_lt
    fun e ↦ e.trans_le (hm p), fun p z hz ↦ ?_⟩
  have hz' : z ∈ G.box p := fun r ↦
    ⟨(G.monotone_lo _ p (Fin.zero_le _)).trans_lt (hz r).1,
      (hz r).2.trans_le (G.monotone_hi _ p (Fin.le_last _))⟩
  exact (h.side p z hz').imp (fun e ↦ ⟨(hM p).trans_lt e.1, (hM p).trans_lt e.2⟩)
    fun e ↦ ⟨e.1.trans_le (hm p), e.2.trans_le (hm p)⟩

/-- The window of a slide is in the hull. -/
theorem slideSolid_window (x : E × ℝ) :
    min (G.lo 2 0 x.1) (T.lo 2) ≤ (slideSolid G T).lo 2 0 x ∧
      (slideSolid G T).hi 2 (Fin.last _) x ≤ max (G.hi 2 (Fin.last _) x.1) (T.hi 2) := by
  have h₀ : 0 ≤ gridTime x.2 := Real.smoothTransition.nonneg _
  have h₁ : gridTime x.2 ≤ 1 := Real.smoothTransition.le_one _
  simp only [slideSolid]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_left (G.lo 2 0 x.1) (T.lo 2)) (sub_nonneg.2 h₁),
      mul_le_mul_of_nonneg_left (min_le_right (G.lo 2 0 x.1) (T.lo 2)) h₀]
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_left (G.hi 2 (Fin.last _) x.1) (T.hi 2))
      (sub_nonneg.2 h₁),
      mul_le_mul_of_nonneg_left (le_max_right (G.hi 2 (Fin.last _) x.1) (T.hi 2)) h₀]

/-- Over the span of the plane the values of a slide mix those of the slice or are constant. -/
theorem slide_cases (x : E × ℝ) {z : Fin 2 → ℝ} (hz : z ∈ (slideSolid G T).box x) :
    z ∈ G.box x.1 ∨ slideHeight T q (z, x) = T.height := by
  rcases gridTime_eq_zero_or x.2 with e | e
  · refine Or.inl fun r ↦ ?_
    simpa [SolidGrid.span, slideSolid, e] using hz r
  · exact Or.inr (by simp [slideHeight, e])

/-- The values of a slide avoid the window. -/
theorem slideHeight_notMem (h : IsSlidable G T q) (x : E × ℝ) {z : Fin 2 → ℝ}
    (hz : z ∈ (slideSolid G T).box x) : slideHeight T q (z, x) ∉
      Icc ((slideSolid G T).lo 2 0 x) ((slideSolid G T).hi 2 (Fin.last _) x) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨w₁, w₂⟩ := slideSolid_window (G := G) (T := T) x
  have hm := w₁.trans h₁
  have hM := h₂.trans w₂
  rcases slide_cases (q := q) x hz with h' | h'
  · have h₀ : 0 ≤ valueTime x.2 := Real.smoothTransition.nonneg _
    have h₁ : valueTime x.2 ≤ 1 := Real.smoothTransition.le_one _
    rcases h.side x.1 z h' with ⟨hq, hv⟩ | ⟨hq, hv⟩
    · exact (lt_mix h₀ h₁ hq hv).not_ge hM
    · exact (mix_lt h₀ h₁ hq hv).not_ge hm
  · rw [h'] at hm hM
    exact (h.value x.1).elim (fun e ↦ e.not_ge hM) fun e ↦ e.not_ge hm

/-- **A slide is a model.** -/
theorem slide (h : IsSlidable G T q) : IsSolidModel (slideSolid G T) (slideHeight T q) := by
  refine isSolidModel_of_avoids ?_ (fun x z hz ↦ ?_) (fun x ↦ ?_)
    fun x z hz ↦ h.slideHeight_notMem x hz
  · unfold slideHeight
    have := contDiff_times.2
    have := h.isModel.smooth
    fun_prop
  · rcases slide_cases (q := q) x hz with h' | h'
    · have h₀ : 0 ≤ valueTime x.2 := Real.smoothTransition.nonneg _
      have h₁ : valueTime x.2 ≤ 1 := Real.smoothTransition.le_one _
      have hb := abs_le.1 (h.isModel.bound x.1 z h')
      have hv := abs_le.1 T.bound
      refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [slideHeight] <;>
        nlinarith [mul_le_mul_of_nonneg_left hb.1 (sub_nonneg.2 h₁),
          mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.2 h₁), mul_le_mul_of_nonneg_left hv.1 h₀,
          mul_le_mul_of_nonneg_left hv.2 h₀]
    · rw [h']
      exact T.bound
  · obtain ⟨w₁, w₂⟩ := slideSolid_window (G := G) (T := T) x
    exact ⟨(le_min (h.isModel.window x.1).1 T.window.1).trans w₁,
      w₂.trans (max_le (h.isModel.window x.1).2 T.window.2)⟩

variable {Z : Local.Diagram 3} (τ : ModelTheory Z)

/-- A slide is allowed. -/
theorem allowed (h : IsSlidable G T q) : τ.Allowed (slideSolid G T) (slideHeight T q) :=
  τ.allowed_of_avoids h.slide fun x _ hz e ↦ h.slideHeight_notMem x hz (Ioo_subset_Icc_self e)

/-- **The values of a slide.** -/
def slideValue (h : IsSlidable G T q) : SSet.codisc (E × ℝ) ⟶ Z.obj (op K) :=
  τ.value h.slide (h.allowed τ)

/-- Slides commute with selecting intervals. -/
theorem slideValue_map (h : IsSlidable G T q) (θ : K' ⟶ K) :
    h.slideValue τ ≫ Z.map θ.op = (h.reindex θ).slideValue τ :=
  τ.value_map h.slide (h.allowed τ) θ

/-- Slides agreeing along an affine map of parameters have the same values. -/
theorem slideValue_congr (h : IsSlidable G T q) {G' : SolidGrid F K}
    {q' : (Fin 2 → ℝ) × F → ℝ} (h' : IsSlidable G' T q') (φ : F →ᴬ[ℝ] E)
    (hlo : ∀ r y x, G.lo r y (φ x) = G'.lo r y x) (hhi : ∀ r y x, G.hi r y (φ x) = G'.hi r y x)
    (hq : ∀ z x, q (z, φ x) = q' (z, x)) {n : ℕ} (v : Fin (n + 1) → F × ℝ) :
    SSet.codiscSimplex (fun i ↦ (φ (v i).1, (v i).2)) ≫ h.slideValue τ =
      SSet.codiscSimplex v ≫ h'.slideValue τ :=
  τ.value_congr h.slide (h.allowed τ) h'.slide (h'.allowed τ)
    ((φ.comp (ContinuousLinearMap.fst ℝ F ℝ).toContinuousAffineMap).prod
      (ContinuousLinearMap.snd ℝ F ℝ).toContinuousAffineMap)
    (fun r y x ↦ by simp [slideSolid, hlo]) (fun r y x ↦ by simp [slideSolid, hhi])
    (fun z x ↦ by simp [slideHeight, hq]) v

end IsSlidable

end TangleGeneral.Values
