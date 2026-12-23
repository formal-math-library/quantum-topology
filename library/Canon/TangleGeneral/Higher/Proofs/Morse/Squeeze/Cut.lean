import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Trim

/-!
# Families squeezed towards their horizontal points

In a family of tangles with one horizontal point in each member the intervals are trimmed and
then those of the last time and of the rows shrink towards these points.  The smaller boxes cut
the members regularly where the rows are not shrunk or the fold in the zoomed window is narrow,
so there the parts in them are labelled tangles again, with the same points, sides of the
intervals and labels.  All is natural in the simplices.

## Main definitions

* `TangleGeneral.Higher.IsCentredFamily σ c`: one horizontal point in each member.
* `TangleGeneral.Higher.SqueezeRates l`: smooth rates of trimming and shrinking.
* `TangleGeneral.Higher.IsSqueezeRate`: where the rates cut regularly.
* `TangleGeneral.Higher.squeezeRows`: the squeezed family.

## Main results

* `TangleGeneral.Higher.squeezeRows_spatial`, `squeezeRows_one`: naturality, and no change at one.
* `TangleGeneral.Higher.isCentredFamily_squeezeRows`, `squeezedTimes_b_lt_iff`: points and sides.
* `TangleGeneral.Higher.mem_of_mem_squeezedTimes`: low points inside at the end.
-/

open Set Filter HigherBord HigherTangle
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

open TangleGeneral.Labels (LabelledSimplex)

variable {n d l m : ℕ} {K : Fin (d + 1) → ℕ}

/-- **Each member has one horizontal point**, moving smoothly. -/
structure IsCentredFamily (σ : PBordSimplex 0 n (d + 1) K l)
    (c : ExtSimplex l → Fin (d + 1) → ℝ) : Prop where
  /-- The points move smoothly. -/
  smooth : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i
  /-- They are points of the members. -/
  mem : ∀ s, ((0 : Fin 0 → ℝ), c s, s) ∈ σ.M
  /-- They are horizontal. -/
  horizontal : ∀ s, ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), c s, s), v.2 (Fin.last d) = 0
  /-- No other point is. -/
  eq_of_horizontal : ∀ x ∈ σ.M,
    (∀ v ∈ verticalSpace σ.M x, v.2 (Fin.last d) = 0) → x.2.1 = c x.2.2

namespace IsCentredFamily

variable {σ : PBordSimplex 0 n (d + 1) K l} {c : ExtSimplex l → Fin (d + 1) → ℝ}
  (h : IsCentredFamily σ c)
include h

/-- The points move continuously. -/
theorem continuous : Continuous c :=
  continuous_pi fun i ↦ ExtSimplex.IsSmooth.continuous (h.smooth i)

/-- The points are outside the intervals. -/
theorem notMem_interval (s : ExtSimplex l) (i : Fin (d + 1)) (a : Fin (K i + 1)) :
    ¬ ((σ.I i).a a s ≤ c s i ∧ c s i ≤ (σ.I i).b a s) :=
  not_mem_interval_of_horizontal σ (h.mem s) (Fin.le_last i) (h.horizontal s) a

/-- Their gaps are positive. -/
theorem rowGap_pos (s : ExtSimplex l) (i : Fin (d + 1)) : 0 < rowGap σ.I c s i :=
  Higher.rowGap_pos σ.I c (h.notMem_interval s i)

/-- Families with one horizontal point pull back. -/
theorem spatial (f : Fin (m + 1) → Fin (l + 1)) :
    IsCentredFamily (σ.spatial f) (c ∘ ExtSimplex.map f) where
  smooth i := (h.smooth i).comp_map f
  mem s := h.mem (ExtSimplex.map f s)
  horizontal s v hv := h.horizontal (ExtSimplex.map f s) v
    ((σ.verticalSpace_spatial f ((0 : Fin 0 → ℝ), c (ExtSimplex.map f s), s) (h.mem _)).le hv)
  eq_of_horizontal x hx hh := h.eq_of_horizontal (Total.map f x) hx fun v hv ↦
    hh v ((σ.verticalSpace_spatial f x hx).ge hv)

end IsCentredFamily

/-- **Rates of a squeeze**: the trimming of the intervals and the shrinking of the last time and
of the rows. -/
@[ext]
structure SqueezeRates (l : ℕ) where
  /-- The half lengths of the trimmed intervals in shares of the lengths. -/
  trim : ExtSimplex l → ℝ
  /-- The rate of the last time. -/
  last : ExtSimplex l → ℝ
  /-- The rate of the rows. -/
  rows : ExtSimplex l → ℝ
  /-- The trimming is smooth. -/
  smooth_trim : ExtSimplex.IsSmooth trim
  /-- So is the rate of the last time. -/
  smooth_last : ExtSimplex.IsSmooth last
  /-- So is the rate of the rows. -/
  smooth_rows : ExtSimplex.IsSmooth rows
  /-- Trimming does not lengthen. -/
  trim_mem : ∀ s, trim s ∈ Ioc (0 : ℝ) (1 / 2)
  /-- The last time shrinks. -/
  last_mem : ∀ s, last s ∈ Ioc (0 : ℝ) 1
  /-- So do the rows. -/
  rows_mem : ∀ s, rows s ∈ Ioc (0 : ℝ) 1

namespace SqueezeRates

/-- Rates pull back. -/
@[simps]
def comp (R : SqueezeRates l) (f : Fin (m + 1) → Fin (l + 1)) : SqueezeRates m where
  trim := R.trim ∘ ExtSimplex.map f
  last := R.last ∘ ExtSimplex.map f
  rows := R.rows ∘ ExtSimplex.map f
  smooth_trim := R.smooth_trim.comp_map f
  smooth_last := R.smooth_last.comp_map f
  smooth_rows := R.smooth_rows.comp_map f
  trim_mem _ := R.trim_mem _
  last_mem _ := R.last_mem _
  rows_mem _ := R.rows_mem _

end SqueezeRates

section Conditions

variable (σ : PBordSimplex 0 n (d + 1) K l) (j : ℕ) (ε : ℝ) (c : ExtSimplex l → Fin (d + 1) → ℝ)

/-- **The rates cut regularly** at a parameter: the rows are not shrunk, or there the fold in
the zoomed window is narrow. -/
def IsSqueezeRate (R : SqueezeRates l) (s : ExtSimplex l) : Prop :=
  R.rows s = 1 ∨ IsNarrowFold σ j ε c (trimLower σ.I R.trim) (trimUpper σ.I R.trim)
    (rowGap σ.I c) s (R.rows s) (R.last s)

variable {σ j ε c}

/-- Having every value from a direction on pulls back. -/
theorem surjectsFrom_spatial_iff (f : Fin (m + 1) → Fin (l + 1)) {y : Fin (d + 1) → ℝ}
    {t : ExtSimplex m} (hy : ((0 : Fin 0 → ℝ), y, ExtSimplex.map f t) ∈ σ.M) (i : Fin (d + 1)) :
    SurjectsFrom (σ.spatial f).M ((0 : Fin 0 → ℝ), y, t) i ↔
      SurjectsFrom σ.M ((0 : Fin 0 → ℝ), y, ExtSimplex.map f t) i := by
  have e : verticalSpace (σ.spatial f).M ((0 : Fin 0 → ℝ), y, t) =
      verticalSpace σ.M ((0 : Fin 0 → ℝ), y, ExtSimplex.map f t) :=
    σ.verticalSpace_spatial f ((0 : Fin 0 → ℝ), y, t) hy
  simp only [SurjectsFrom, e]

/-- **Narrow folds pull back.** -/
theorem isNarrowFold_spatial_iff (f : Fin (m + 1) → Fin (l + 1))
    {lo hi g : ExtSimplex l → Fin (d + 1) → ℝ} (t : ExtSimplex m) (α β : ℝ) :
    IsNarrowFold (σ.spatial f) j ε (c ∘ ExtSimplex.map f) (lo ∘ ExtSimplex.map f)
        (hi ∘ ExtSimplex.map f) (g ∘ ExtSimplex.map f) t α β ↔
      IsNarrowFold σ j ε c lo hi g (ExtSimplex.map f t) α β := by
  have key : ∀ y, ((0 : Fin 0 → ℝ), y, ExtSimplex.map f t) ∈ σ.M →
      (SurjectsFrom (σ.spatial f).M ((0 : Fin 0 → ℝ), y, t) (firstRow d j) ↔
        SurjectsFrom σ.M ((0 : Fin 0 → ℝ), y, ExtSimplex.map f t) (firstRow d j)) :=
    fun y hy ↦ surjectsFrom_spatial_iff f hy _
  refine ⟨fun h ⟨x₀, y, t'⟩ hx hxs hbox hfold hlev ↦ ?_,
    fun h ⟨x₀, y, t'⟩ hx hxs hbox hfold hlev ↦ ?_⟩
  all_goals
    obtain rfl : x₀ = 0 := Subsingleton.elim _ _
    obtain rfl := hxs
  · exact h ((0 : Fin 0 → ℝ), y, t) hx rfl hbox (fun hs ↦ hfold ((key y hx).1 hs)) hlev
  · exact h ((0 : Fin 0 → ℝ), y, ExtSimplex.map f t') hx rfl hbox
      (fun hs ↦ hfold ((key y hx).2 hs)) hlev

/-- **Low points inside pull back.** -/
theorem isLowInside_spatial_iff (f : Fin (m + 1) → Fin (l + 1))
    {lo hi : ExtSimplex l → Fin (d + 1) → ℝ} {U : Set ((Fin (d + 1) → ℝ) × ExtSimplex l)}
    (t : ExtSimplex m) (α β : ℝ) :
    IsLowInside (σ.spatial f) j ε (c ∘ ExtSimplex.map f) (lo ∘ ExtSimplex.map f)
        (hi ∘ ExtSimplex.map f) ((fun q ↦ (q.1, ExtSimplex.map f q.2)) ⁻¹' U) t α β ↔
      IsLowInside σ j ε c lo hi U (ExtSimplex.map f t) α β := by
  refine ⟨fun h ⟨x₀, y, t'⟩ hx hxs hbox hrow hlev ↦ ?_,
    fun h ⟨x₀, y, t'⟩ hx hxs hbox hrow hlev ↦ ?_⟩
  all_goals obtain rfl := hxs
  · exact h (x₀, y, t) hx rfl hbox hrow hlev
  · exact h (x₀, y, ExtSimplex.map f t') hx rfl hbox hrow hlev

/-- **Regular rates pull back.** -/
theorem isSqueezeRate_spatial_iff (f : Fin (m + 1) → Fin (l + 1)) (R : SqueezeRates l)
    (t : ExtSimplex m) :
    IsSqueezeRate (σ.spatial f) j ε (c ∘ ExtSimplex.map f) (R.comp f) t ↔
      IsSqueezeRate σ j ε c R (ExtSimplex.map f t) :=
  or_congr Iff.rfl (isNarrowFold_spatial_iff (lo := trimLower σ.I R.trim)
    (hi := trimUpper σ.I R.trim) (g := rowGap σ.I c) f t _ _)

end Conditions

section Intervals

variable (I : ∀ i, IntSimplex (K i) l) (j : ℕ) (c : ExtSimplex l → Fin (d + 1) → ℝ)
  (hc : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i) (R : SqueezeRates l)

/-- **The squeezed intervals**: trimmed, then shrunk about the moving point. -/
def squeezedTimes : ∀ i, IntSimplex (K i) l :=
  shrinkRows (trimTimes I R.trim R.smooth_trim (fun s ↦ (R.trim_mem s).1)
    fun s ↦ (R.trim_mem s).2) j c hc R.smooth_last R.smooth_rows R.last_mem R.rows_mem

/-- At the rates one half and one nothing changes. -/
theorem squeezedTimes_one (h₀ : ∀ s, R.trim s = 1 / 2) (h₁ : ∀ s, R.last s = 1)
    (h₂ : ∀ s, R.rows s = 1) : squeezedTimes I j c hc R = I :=
  (shrinkRows_of_forall_eq_one hc R.smooth_last R.smooth_rows R.last_mem R.rows_mem h₁ h₂).trans
    (trimTimes_of_forall_eq_half I R.trim _ _ _ h₀)

/-- **The squeezed intervals pull back.** -/
theorem squeezedTimes_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (fun i ↦ (squeezedTimes I j c hc R i).spatial f) =
      squeezedTimes (fun i ↦ (I i).spatial f) j (c ∘ ExtSimplex.map f)
        (fun i ↦ (hc i).comp_map f) (R.comp f) :=
  shrinkRows_spatial hc R.smooth_last R.smooth_rows R.last_mem R.rows_mem f

variable {I c}

/-- **The squeeze keeps the sides of the intervals** at a point outside them. -/
theorem squeezedTimes_b_lt_iff {s : ExtSimplex l} {i : Fin (d + 1)} {a : Fin (K i + 1)}
    (h : ¬ ((I i).a a s ≤ c s i ∧ c s i ≤ (I i).b a s)) :
    (squeezedTimes I j c hc R i).b a s < c s i ↔ (I i).b a s < c s i := by
  have hR := (rowRate_mem (j := j) R.last_mem R.rows_mem i s).1
  obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := trimTimes_mem_Icc I R.trim R.smooth_trim
    (fun s ↦ (R.trim_mem s).1) (fun s ↦ (R.trim_mem s).2) i a s
  rw [squeezedTimes, shrinkRows_b, add_lt_iff_neg_left, ← smul_eq_mul,
    smul_neg_iff_of_pos_left hR, sub_neg]
  refine ⟨fun hlt ↦ ?_, hb'.trans_lt⟩
  rcases not_and_or.1 h with h' | h'
  · linarith [not_le.1 h']
  · exact not_le.1 h'

end Intervals

section Regular

variable {σ : PBordSimplex 0 n (d + 1) K l} {c : ExtSimplex l → Fin (d + 1) → ℝ}
  (h : IsCentredFamily σ c) {j : ℕ} {ε : ℝ} {R : SqueezeRates l}
include h

/-- The point stays in the squeezed boxes. -/
theorem mem_boxFamily_squeezedTimes (s : ExtSimplex l) :
    (c s, s) ∈ boxFamily (squeezedTimes σ.I j c h.smooth R) :=
  mem_boxFamily_shrinkRows h.smooth R.smooth_last R.smooth_rows R.last_mem R.rows_mem
    (mem_boxFamily_trimTimes_of_horizontal σ R.trim _ _ _ (h.mem s) (h.horizontal s))

/-- The squeezed boxes lie in the given ones. -/
theorem boxFamily_squeezedTimes_subset :
    boxFamily (squeezedTimes σ.I j c h.smooth R) ⊆ boxFamily σ.I :=
  (boxFamily_shrinkRows_subset h.smooth R.smooth_last R.smooth_rows R.last_mem R.rows_mem
    fun s ↦ mem_boxFamily_trimTimes_of_horizontal σ R.trim _ _ _ (h.mem s)
      (h.horizontal s)).trans (boxFamily_trimTimes_subset σ.I R.trim _ _ _)

/-- **The squeeze is regular** at such rates. -/
theorem surjectsFrom_squeezedTimes (hR : ∀ s, IsSqueezeRate σ j ε c R s) {x : Total 0 (d + 1) l}
    (hx : x ∈ σ.M) (hbox : x.2 ∈ boxFamily (squeezedTimes σ.I j c h.smooth R)) (i : Fin (d + 1))
    (a : Fin (K i + 1)) (h₁ : (squeezedTimes σ.I j c h.smooth R i).a a x.2.2 ≤ x.2.1 i)
    (h₂ : x.2.1 i ≤ (squeezedTimes σ.I j c h.smooth R i).b a x.2.2) : SurjectsFrom σ.M x i :=
  cut_shrinkRows (lo := trimLower σ.I R.trim) (hi := trimUpper σ.I R.trim) (g := rowGap σ.I c)
    (ε := ε) h.smooth R.smooth_last R.smooth_rows R.last_mem R.rows_mem (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl)
    (fun s ↦ mem_boxFamily_trimTimes_of_horizontal σ R.trim _ _ _ (h.mem s) (h.horizontal s))
    h.eq_of_horizontal (fun _ hx _ _ _ ↦ surjectsFrom_of_mem_trimTimes _ _ _ σ hx)
    (fun s i _ _ a ↦ by
      obtain ⟨⟨ha, -⟩, -, hb⟩ := trimTimes_mem_Icc σ.I R.trim R.smooth_trim
        (fun s ↦ (R.trim_mem s).1) (fun s ↦ (R.trim_mem s).2) i a s
      exact (rowGap_le σ.I c s i a).trans
        (max_le_max (sub_le_sub_right ha _) (sub_le_sub_left hb _)))
    (fun s a hca ↦ h.notMem_interval s _ a
      ⟨(trimTimes_mem_Icc σ.I R.trim R.smooth_trim (fun s ↦ (R.trim_mem s).1)
          (fun s ↦ (R.trim_mem s).2) _ a s).1.1.trans hca.1,
        hca.2.trans (trimTimes_mem_Icc σ.I R.trim R.smooth_trim (fun s ↦ (R.trim_mem s).1)
          (fun s ↦ (R.trim_mem s).2) _ a s).2.2⟩)
    hR hx hbox i a h₁ h₂

/-- **At the end the low points lie in the open set.** -/
theorem mem_of_mem_squeezedTimes {U : Set ((Fin (d + 1) → ℝ) × ExtSimplex l)}
    (hU : ∀ s, IsLowInside σ j ε c (trimLower σ.I R.trim) (trimUpper σ.I R.trim) U s (R.rows s)
      (R.last s))
    {x : Total 0 (d + 1) l} (hx : x ∈ σ.M)
    (hbox : x.2 ∈ boxFamily (squeezedTimes σ.I j c h.smooth R)) : (x.2.1, x.2.2) ∈ U :=
  mem_of_squeezed h.smooth R.smooth_last R.smooth_rows R.last_mem R.rows_mem (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl)
    (fun s ↦ mem_boxFamily_trimTimes_of_horizontal σ R.trim _ _ _ (h.mem s) (h.horizontal s))
    hU rfl rfl hx hbox

end Regular

section Labelled

variable {k n : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}
  {K : Fin (k + (n + 1)) → ℕ} (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l)
  {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
  (h : IsCentredFamily (d := k + n) σ.toPBordSimplex c) {j : ℕ} {ε : ℝ} (R : SqueezeRates l)
  (hR : ∀ s, IsSqueezeRate (d := k + n) σ.toPBordSimplex j ε c R s)

/-- **The squeezed family**: the parts of the members in the squeezed boxes. -/
def squeezeRows : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l :=
  σ.cutDown (squeezedTimes (d := k + n) σ.I j c h.smooth R) (boxFamily_squeezedTimes_subset h)
    fun i b _ hx hbox h₁ h₂ ↦
      (surjectsFrom_squeezedTimes (d := k + n) h hR hx hbox i b h₁ h₂).isSubmersiveOnAt hx

/-- The vertical spaces are those of the family. -/
theorem verticalSpace_squeezeRows {x : Total 0 (k + (n + 1)) l}
    (hx : x ∈ (squeezeRows σ h R hR).M) :
    verticalSpace (squeezeRows σ h R hR).M x = verticalSpace σ.M x :=
  verticalSpace_inter_box σ.M _ hx.2

/-- **The squeezed family has the same horizontal points.** -/
theorem isCentredFamily_squeezeRows :
    IsCentredFamily (d := k + n) (squeezeRows σ h R hR).toPBordSimplex c where
  smooth := h.smooth
  mem s := ⟨h.mem s, mem_boxFamily_squeezedTimes h s⟩
  horizontal s v hv := h.horizontal s v <| by
    rwa [verticalSpace_squeezeRows σ h R hR ⟨h.mem s, mem_boxFamily_squeezedTimes h s⟩] at hv
  eq_of_horizontal x hx hh := h.eq_of_horizontal x hx.1 fun v hv ↦ hh v <| by
    rwa [verticalSpace_squeezeRows σ h R hR hx]

/-- Squeezes of equal families about equal points at equal rates are equal. -/
theorem squeezeRows_congr {σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l}
    {c' : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
    {h' : IsCentredFamily (d := k + n) σ'.toPBordSimplex c'} {R' : SqueezeRates l}
    {hR' : ∀ s, IsSqueezeRate (d := k + n) σ'.toPBordSimplex j ε c' R' s}
    (e₁ : σ = σ') (e₂ : c = c') (e₃ : R = R') :
    squeezeRows σ h R hR = squeezeRows σ' h' R' hR' := by
  subst e₁ e₂ e₃
  rfl

/-- At the rates one half and one nothing changes. -/
theorem squeezeRows_one (h₀ : ∀ s, R.trim s = 1 / 2) (h₁ : ∀ s, R.last s = 1)
    (h₂ : ∀ s, R.rows s = 1) : squeezeRows σ h R hR = σ := by
  have hI := squeezedTimes_one (d := k + n) σ.I j c h.smooth R h₀ h₁ h₂
  refine LabelledSimplex.ext_label (PBordSimplex.ext hI ?_) fun _ _ _ ↦ rfl
  show σ.M ∩ Prod.snd ⁻¹' boxFamily (squeezedTimes (d := k + n) σ.I j c h.smooth R) = σ.M
  rw [hI]
  exact inter_eq_left.2 fun x hx ↦ σ.subset_box x hx

/-- **The squeeze commutes with pulling back.** -/
theorem squeezeRows_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (squeezeRows σ h R hR).spatial f = squeezeRows (σ.spatial f) (h.spatial f) (R.comp f)
      fun t ↦ (isSqueezeRate_spatial_iff (d := k + n) f R t).2 (hR _) := by
  have hI := squeezedTimes_spatial (d := k + n) σ.I j c h.smooth R f
  refine LabelledSimplex.ext_label (PBordSimplex.ext hI ?_) fun _ _ _ ↦ rfl
  show Total.map f ⁻¹' (σ.M ∩ Prod.snd ⁻¹' boxFamily _) =
    Total.map f ⁻¹' σ.M ∩ Prod.snd ⁻¹' boxFamily (squeezedTimes (d := k + n)
      (fun i ↦ (σ.I i).spatial f) j (c ∘ ExtSimplex.map f) _ (R.comp f))
  rw [← hI]
  rfl

end Labelled

end TangleGeneral.Higher
