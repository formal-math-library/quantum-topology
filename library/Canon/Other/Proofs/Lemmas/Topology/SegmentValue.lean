import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# The values of segments of a curve in a fundamental group

A path connecting a base point to each point is chosen once, so a segment of a curve inside a set
gives an element of the fundamental group at the base point. These elements multiply along
adjacent segments, so relations between segments of curves are equations in one group.

## Main definitions

* `Canon.segmentValue`: the class of the segment of a curve between two parameters, run from the
  second to the first, so that `segmentValue a b * segmentValue b c = segmentValue a c`;
* `Canon.IsNullSegment`: a segment is closed and its class is trivial, from whichever base point.
-/

noncomputable section

open Set Function

namespace Canon

variable {Y : Type*} [TopologicalSpace Y] {x₀ : Y}

/-- The loop at `x₀` through a path, by the chosen connections of `x₀` with its ends. -/
def throughLoop {y z : Y} (hy : Joined x₀ y) (hz : Joined x₀ z) (p : Path y z) :
    FundamentalGroup Y x₀ :=
  FundamentalGroup.fromPath <|
    .trans (.mk hy.somePath) (.trans (.mk p) (.mk hz.somePath.symm))

lemma throughLoop_homotopic {y z : Y} (hy : Joined x₀ y) (hz : Joined x₀ z) {p q : Path y z}
    (h : p.Homotopic q) : throughLoop hy hz p = throughLoop hy hz q := by
  rw [throughLoop, throughLoop, Path.Homotopic.Quotient.eq.2 h]

lemma throughLoop_congr {y z y' z' : Y} {hy : Joined x₀ y} {hz : Joined x₀ z} {p : Path y z}
    {hy' : Joined x₀ y'} {hz' : Joined x₀ z'} {q : Path y' z'} (h : ∀ t, p t = q t) :
    throughLoop hy hz p = throughLoop hy' hz' q := by
  obtain rfl : y = y' := by simpa using h 0
  obtain rfl : z = z' := by simpa using h 1
  rw [Path.ext (γ₂ := q) (funext h)]

lemma throughLoop_mul {y z w : Y} (hy : Joined x₀ y) (hz : Joined x₀ z) (hw : Joined x₀ w)
    (p : Path y z) (q : Path z w) :
    throughLoop hz hw q * throughLoop hy hz p = throughLoop hy hw (p.trans q) := by
  simp only [throughLoop, FundamentalGroup.mul_def]
  show Path.Homotopic.Quotient.trans _ _ = _
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk hz.somePath)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- A loop has trivial value exactly when it is null-homotopic. -/
lemma throughLoop_eq_one_iff {y : Y} (hy : Joined x₀ y) (p : Path y y) :
    throughLoop hy hy p = 1 ↔ p.Homotopic (Path.refl y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← Path.Homotopic.Quotient.eq]
    replace h : Path.Homotopic.Quotient.trans (.mk hy.somePath)
        (.trans (.mk p) (.mk hy.somePath.symm)) = Path.Homotopic.Quotient.refl x₀ := h
    have h' := congrArg (fun q => Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.symm (.mk hy.somePath))
      (Path.Homotopic.Quotient.trans q (.mk hy.somePath))) h
    simpa [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm (.mk hy.somePath)),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] using h'
  · rw [throughLoop_homotopic hy hy h]
    show Path.Homotopic.Quotient.trans (.mk hy.somePath)
      (.trans (.mk (Path.refl y)) (.mk hy.somePath.symm)) = Path.Homotopic.Quotient.refl x₀
    simp [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]

/-- The value of the segment from `b` to `a` of a continuous curve in one path component. -/
def continuousSegmentValue (F : C(ℝ, Y)) (a b : ℝ) (h : ∀ t, Joined x₀ (F t)) :
    FundamentalGroup Y x₀ :=
  throughLoop (h b) (h a) ((Path.segment b a).map F.continuous)

lemma continuousSegmentValue_mul (F : C(ℝ, Y)) (a b c : ℝ) (h : ∀ t, Joined x₀ (F t)) :
    continuousSegmentValue F a b h * continuousSegmentValue F b c h =
      continuousSegmentValue F a c h := by
  rw [continuousSegmentValue, continuousSegmentValue, throughLoop_mul, ← Path.map_trans]
  exact throughLoop_homotopic _ _ ((SimplyConnectedSpace.paths_homotopic _ _).map F)

variable {U : Set Y} {x₀ : U}

/-- A curve that runs on an interval continuously in the path component of `x₀` in `U`. -/
def RunsIn (x₀ : U) (f : ℝ → Y) (s : Set ℝ) : Prop :=
  ContinuousOn f s ∧ ∀ t ∈ s, ∃ ht : f t ∈ U, Joined x₀ ⟨f t, ht⟩

open Classical in
/-- The value in the fundamental group of `U` at `x₀` of the segment of the curve from `b` to `a`,
when it runs continuously in the path component of `x₀` in `U`; otherwise `1`. -/
def segmentValue (x₀ : U) (f : ℝ → Y) (a b : ℝ) : FundamentalGroup U x₀ :=
  if h : RunsIn x₀ f (uIcc a b) then
    continuousSegmentValue
      ⟨fun t => ⟨f (projIcc _ _ min_le_max t), (h.2 _ (projIcc _ _ min_le_max t).2).1⟩,
        (h.1.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun t => (projIcc _ _ min_le_max t).2).subtype_mk _⟩
      a b fun t => (h.2 _ (projIcc _ _ min_le_max t).2).2
  else 1

lemma RunsIn.mono {f : ℝ → Y} {s s' : Set ℝ} (h : RunsIn x₀ f s) (hs : s' ⊆ s) :
    RunsIn x₀ f s' :=
  ⟨h.1.mono hs, fun t ht => h.2 t (hs ht)⟩

/-- The value may be read off any continuous extension. -/
lemma segmentValue_eq {f : ℝ → Y} {a b : ℝ} (hf : RunsIn x₀ f (uIcc a b)) (F : C(ℝ, U))
    (hF : ∀ t, Joined x₀ (F t)) (hFf : ∀ t ∈ uIcc a b, (F t : Y) = f t) :
    segmentValue x₀ f a b = continuousSegmentValue F a b hF := by
  rw [segmentValue, dif_pos hf, continuousSegmentValue, continuousSegmentValue]
  refine throughLoop_congr fun t => Subtype.ext ?_
  have ht : (Path.segment b a) t ∈ uIcc a b := by
    rw [uIcc_comm, ← segment_eq_uIcc, ← Path.range_segment]
    exact mem_range_self t
  show f (projIcc _ _ min_le_max ((Path.segment b a) t)) = F ((Path.segment b a) t)
  rw [projIcc_of_mem _ ht, hFf _ ht]

/-- A curve that runs in the component over an interval extends to one defined for all times. -/
lemma RunsIn.exists_extension {f : ℝ → Y} {a b : ℝ} (hab : a ≤ b) (h : RunsIn x₀ f (Icc a b)) :
    ∃ F : C(ℝ, U), (∀ t, Joined x₀ (F t)) ∧ ∀ t ∈ Icc a b, (F t : Y) = f t :=
  ⟨⟨fun t => ⟨f (projIcc a b hab t), (h.2 _ (projIcc a b hab t).2).1⟩,
      (h.1.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun t => (projIcc a b hab t).2).subtype_mk _⟩,
    fun t => (h.2 _ (projIcc a b hab t).2).2,
    fun t ht => show f (projIcc a b hab t) = f t by rw [projIcc_of_mem hab ht]⟩

/-- Values of adjacent segments multiply. -/
theorem segmentValue_mul {f : ℝ → Y} {a b c l u : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
    (hc : c ∈ Icc l u) (h : RunsIn x₀ f (Icc l u)) :
    segmentValue x₀ f a b * segmentValue x₀ f b c = segmentValue x₀ f a c := by
  obtain ⟨F, hF, hFf⟩ := h.exists_extension (ha.1.trans ha.2)
  have key : ∀ {p q}, p ∈ Icc l u → q ∈ Icc l u →
      segmentValue x₀ f p q = continuousSegmentValue F p q hF := fun hp hq =>
    segmentValue_eq (h.mono (uIcc_subset_Icc hp hq)) F hF fun t ht =>
      hFf t (uIcc_subset_Icc hp hq ht)
  rw [key ha hb, key hb hc, key ha hc, continuousSegmentValue_mul]

/-- A segment run backwards has the inverse value. -/
theorem segmentValue_swap {f : ℝ → Y} {a b : ℝ} (h : RunsIn x₀ f (uIcc a b)) :
    segmentValue x₀ f b a = (segmentValue x₀ f a b)⁻¹ := by
  have e : segmentValue x₀ f a a = 1 :=
    mul_right_cancel (b := segmentValue x₀ f a a)
      ((segmentValue_mul (left_mem_uIcc) (left_mem_uIcc) (left_mem_uIcc) h).trans (one_mul _).symm)
  exact eq_inv_of_mul_eq_one_right ((segmentValue_mul left_mem_uIcc right_mem_uIcc left_mem_uIcc
    h).trans e)

/-- Curves that agree on a segment give it one value. -/
theorem segmentValue_congr {f g : ℝ → Y} {a b : ℝ} (h : RunsIn x₀ f (uIcc a b))
    (he : EqOn f g (uIcc a b)) : segmentValue x₀ g a b = segmentValue x₀ f a b := by
  obtain ⟨F, hF, hFf⟩ := h.exists_extension min_le_max
  rw [segmentValue_eq h F hF hFf, segmentValue_eq ⟨h.1.congr he.symm, fun t ht => he ht ▸ h.2 t ht⟩
    F hF fun t ht => (hFf t ht).trans (he ht)]

/-- A change of parameter keeps the value. -/
theorem segmentValue_comp {f : ℝ → Y} {φ : ℝ → ℝ} {a b l u : ℝ} (hl : l ≤ u)
    (h : RunsIn x₀ f (Icc l u)) (hφ : ContinuousOn φ (uIcc a b))
    (hmaps : MapsTo φ (uIcc a b) (Icc l u)) :
    segmentValue x₀ (f ∘ φ) a b = segmentValue x₀ f (φ a) (φ b) := by
  obtain ⟨F, hF, hFf⟩ := h.exists_extension hl
  let ψ : C(ℝ, ℝ) := ⟨fun t => φ (projIcc _ _ min_le_max t), hφ.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc _ _ min_le_max t).2⟩
  have hψ : ∀ t ∈ uIcc a b, ψ t = φ t := fun t ht =>
    show φ (projIcc _ _ min_le_max t) = φ t by rw [projIcc_of_mem _ ht]
  have hr : RunsIn x₀ (f ∘ φ) (uIcc a b) := ⟨h.1.comp hφ hmaps, fun t ht => h.2 _ (hmaps ht)⟩
  have hs : uIcc (φ a) (φ b) ⊆ Icc l u :=
    uIcc_subset_Icc (hmaps left_mem_uIcc) (hmaps right_mem_uIcc)
  rw [segmentValue_eq hr (F.comp ψ) (fun t => hF _) fun t ht => by
      rw [ContinuousMap.comp_apply, hψ t ht]; exact hFf _ (hmaps ht),
    segmentValue_eq (h.mono hs) F hF fun t ht => hFf t (hs ht)]
  let γ : Path (φ b) (φ a) := ((Path.segment b a).map ψ.continuous).cast
    (hψ b right_mem_uIcc).symm (hψ a left_mem_uIcc).symm
  exact Eq.trans (throughLoop_congr (q := γ.map F.continuous) fun _ => rfl)
    (throughLoop_homotopic _ _ ((SimplyConnectedSpace.paths_homotopic γ _).map F))

/-- A segment of a curve is closed, runs in `U` and has trivial value there. -/
def IsNullSegment (U : Set Y) (f : ℝ → Y) (a b : ℝ) : Prop :=
  ∃ x₀ : U, RunsIn x₀ f (uIcc a b) ∧ f a = f b ∧ segmentValue x₀ f a b = 1

lemma IsNullSegment.apply_eq {f : ℝ → Y} {a b : ℝ} (h : IsNullSegment U f a b) : f a = f b :=
  let ⟨_, _, e, _⟩ := h
  e

/-- The base point does not matter for a null segment. -/
theorem IsNullSegment.segmentValue_eq_one {f : ℝ → Y} {a b : ℝ} {x₁ : U}
    (h : IsNullSegment U f a b) (h₁ : RunsIn x₁ f (uIcc a b)) : segmentValue x₁ f a b = 1 := by
  obtain ⟨x₀, h₀, e, hv⟩ := h
  obtain ⟨F, hF, hFf⟩ := h₀.exists_extension min_le_max
  have hF₁ : ∀ t, Joined x₁ (F t) := by
    intro t
    obtain ⟨_, ha⟩ := h₁.2 a left_mem_uIcc
    have hFa : F a = ⟨f a, (h₁.2 a left_mem_uIcc).1⟩ := Subtype.ext (hFf a left_mem_uIcc)
    exact (hFa ▸ ha).trans ((hF a).symm.trans (hF t))
  have hba : F b = F a :=
    Subtype.ext ((hFf b right_mem_uIcc).trans (e.symm.trans (hFf a left_mem_uIcc).symm))
  let p : Path (F b) (F b) := ((Path.segment b a).map F.continuous).cast rfl hba
  have key : ∀ (x : U) (hx : ∀ t, Joined x (F t)),
      continuousSegmentValue F a b hx = throughLoop (hx b) (hx b) p := fun x hx =>
    throughLoop_congr fun _ => rfl
  rw [segmentValue_eq h₁ F hF₁ hFf, key, throughLoop_eq_one_iff]
  rw [segmentValue_eq h₀ F hF hFf, key, throughLoop_eq_one_iff] at hv
  exact hv

lemma isNullSegment_iff {f : ℝ → Y} {a b : ℝ} (h : RunsIn x₀ f (uIcc a b)) (e : f a = f b) :
    IsNullSegment U f a b ↔ segmentValue x₀ f a b = 1 :=
  ⟨fun hn => hn.segmentValue_eq_one h, fun hv => ⟨x₀, h, e, hv⟩⟩

/-- A null segment run backwards is null. -/
lemma IsNullSegment.swap {f : ℝ → Y} {a b : ℝ} (h : IsNullSegment U f a b) :
    IsNullSegment U f b a := by
  obtain ⟨x₀, h₀, e, hv⟩ := h
  exact ⟨x₀, uIcc_comm a b ▸ h₀, e.symm, by rw [segmentValue_swap h₀, hv, inv_one]⟩

end Canon
