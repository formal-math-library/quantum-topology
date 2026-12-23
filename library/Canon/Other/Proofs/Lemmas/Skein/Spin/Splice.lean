import Canon.Other.Proofs.Lemmas.Skein.Spin.CornerParameter
import Canon.Other.Proofs.Lemmas.Skein.Spin.HorizontalKnot

/-!
# Two loops of vectors spliced along a segment

In a chart, one loop of vectors rests at the centre near the integers and the other runs there
along the first axis, both with the second axis as vector, and the second loop comes back to that
part of the chart only near the integers. Following the smoothed cross, one of them and then the
other, gives a horizontal knot in the product with the circle, isotopic to the graph knot of the
spliced loop.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

/-- The vector of the second axis at a point of the first axis of a chart. -/
def segmentVector (I : ModelWithCorners ℝ E H) [IsManifold I ∞ F] (ψ : ℝ × ℝ → F) (y : ℝ) :
    TangentBundle I F :=
  tangentMap 𝓘(ℝ, ℝ × ℝ) I ψ ⟨(y, 0), ((0 : ℝ), (1 : ℝ))⟩

/-- Two loops of vectors ready to be spliced at the centre of a chart. -/
structure IsSplicePair (ψ : ℝ × ℝ → F) (c : ℝ) (u w : ℝ → TangentBundle I F) : Prop where
  pos : 0 < c
  le : c ≤ 1 / 4
  isOpenEmbedding : Topology.IsOpenEmbedding ψ
  smooth_chart : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ψ
  injective_chart : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ p)
  smooth_left : ContMDiff 𝓘(ℝ) I.tangent ∞ u
  periodic_left : Function.Periodic u 1
  ne_zero_left : ∀ t, (u t).2 ≠ 0
  smooth_right : ContMDiff 𝓘(ℝ) I.tangent ∞ w
  periodic_right : Function.Periodic w 1
  ne_zero_right : ∀ t, (w t).2 ≠ 0
  left_eq : ∀ t, |t| ≤ c → u t = segmentVector I ψ 0
  right_eq : ∀ t, |t| ≤ c → w t = segmentVector I ψ t
  right_meets : ∀ t, (w t).proj ∈ ψ '' (Icc (-c) c ×ˢ Icc (-1) 1) → ∃ k : ℤ, |t - k| ≤ c

/-- The spliced loop: the left loop where the second coordinate of the smoothed cross is an
integer, the right loop elsewhere. -/
def spliceLoop (δ : ℝ) (u w : ℝ → TangentBundle I F) (τ : ℝ) : TangentBundle I F :=
  open Classical in
  if ∃ k : ℤ, cornerY δ (2 * τ - 1) = k then u (2 * τ - 1 - cornerY δ (2 * τ - 1))
  else w (cornerY δ (2 * τ - 1))

/-- The time along the spliced loop: for `r = 0` the right loop runs in a thin slab, for `r = 1`
time increases. -/
def spliceTime (c η r τ : ℝ) : ℝ :=
  (1 - r * η) * (2 * τ - 1 - cornerY (c / 4) (2 * τ - 1)) +
    η * ((1 - r) * slabHeight c (cornerY (c / 4) (2 * τ - 1)) +
      r * cornerY (c / 4) (2 * τ - 1))

lemma contMDiff_segmentVector {ψ : ℝ × ℝ → F} (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ψ) :
    ContMDiff 𝓘(ℝ) I.tangent ∞ (segmentVector I ψ) := by
  refine (hψ.contMDiff_tangentMap (m := ∞) (by simp)).comp ?_
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)).comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contMDiff

lemma isHorizontalKnot_of_deriv_pos {u : ℝ → TangentBundle I F} {β : ℝ → ℝ}
    (hu : ContMDiff 𝓘(ℝ) I.tangent ∞ u) (hper : Function.Periodic u 1) (hne : ∀ t, (u t).2 ≠ 0)
    (hβ : ContDiff ℝ ∞ β) (hshift : ∀ t, β (t + 1) = β t + 1) (hpos : ∀ t, 0 < deriv β t) :
    IsHorizontalKnot u β := by
  refine ⟨hu, hper, hβ, fun t => ⟨1, by rw [hshift]; simp⟩, fun s t _ ⟨k, hk⟩ => ⟨k, ?_⟩, hne,
    fun t h => absurd h (hpos t).ne'⟩
  have hk' : ∀ (n : ℤ) x, β (x + n) = β x + n := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro x
      rw [show x + ((n + 1 : ℤ) : ℝ) = x + (n : ℤ) + 1 by push_cast; ring, hshift, ih]
      push_cast; ring
    | pred n ih =>
      intro x
      have := hshift (x + ((-(n : ℤ) - 1 : ℤ) : ℝ))
      rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring,
        ih] at this
      push_cast at this ⊢; linarith
  exact (strictMono_of_deriv_pos hpos).injective (hk.trans (hk' k s).symm)

namespace IsSplicePair

variable {ψ : ℝ × ℝ → F} {c : ℝ} {u w : ℝ → TangentBundle I F} (h : IsSplicePair ψ c u w)
include h

lemma left_eq_of_near {t : ℝ} {k : ℤ} (ht : |t - k| ≤ c) : u t = segmentVector I ψ 0 := by
  rw [← h.left_eq _ ht, show u (t - k) = u t by
    simpa using (h.periodic_left.sub_int_mul_eq (x := t) k)]

lemma right_eq_of_near {t : ℝ} {k : ℤ} (ht : |t - k| ≤ c) :
    w t = segmentVector I ψ (t - k) := by
  rw [← h.right_eq _ ht, show w (t - k) = w t by
    simpa using (h.periodic_right.sub_int_mul_eq (x := t) k)]

lemma delta : 0 < c / 4 ∧ c / 4 ≤ 1 / 4 := ⟨by linarith [h.pos], by linarith [h.le]⟩

lemma spliceLoop_segment {τ : ℝ} {k m : ℤ}
    (hX : |2 * τ - 1 - cornerY (c / 4) (2 * τ - 1) - k| ≤ c)
    (hY : |cornerY (c / 4) (2 * τ - 1) - m| ≤ c) :
    spliceLoop (c / 4) u w τ = segmentVector I ψ (cornerY (c / 4) (2 * τ - 1) - m) := by
  unfold spliceLoop
  split_ifs with hi
  · obtain ⟨j, hj⟩ := hi
    rw [hj] at hY ⊢
    have hjm : j = m := by
      have h1 : |((j - m : ℤ) : ℝ)| < 1 := by push_cast; linarith [h.le]
      have : |j - m| < 1 := by exact_mod_cast h1
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)
    rw [h.left_eq_of_near (k := k) (by rwa [hj] at hX), hjm, sub_self]
  · exact h.right_eq_of_near hY

/-- The spliced loop is smooth. -/
theorem contMDiff_spliceLoop : ContMDiff 𝓘(ℝ) I.tangent ∞ (spliceLoop (c / 4) u w) := by
  have hY : ContDiff ℝ ∞ fun τ : ℝ => cornerY (c / 4) (2 * τ - 1) :=
    (contDiff_cornerY h.delta.1 h.delta.2).comp (by fun_prop)
  have hX : ContDiff ℝ ∞ fun τ : ℝ => 2 * τ - 1 - cornerY (c / 4) (2 * τ - 1) :=
    (show ContDiff ℝ ∞ fun τ : ℝ => 2 * τ - 1 by fun_prop).sub hY
  intro τ
  obtain ⟨k, ⟨hk, -, -, -⟩ | ⟨hk1, hk2, -, -⟩⟩ := cornerY_cases h.delta.1 h.delta.2 (2 * τ - 1)
  swap
  · refine ((h.smooth_right.comp hY.contMDiff) τ).congr_of_eventuallyEq ?_
    filter_upwards [hY.continuous.continuousAt.eventually_mem (Ioo_mem_nhds hk1 hk2)] with t ht
    refine if_neg fun ⟨j, hj⟩ => ?_
    rw [hj] at ht
    have h1 : k < j := by exact_mod_cast ht.1
    have h2 : j < k + 1 := by exact_mod_cast ht.2
    omega
  set X : ℝ → ℝ := fun τ => 2 * τ - 1 - cornerY (c / 4) (2 * τ - 1) with hXdef
  have hfl := Int.floor_le (X τ)
  have hfl' := Int.lt_floor_add_one (X τ)
  by_cases hmid : c / 2 < X τ - ⌊X τ⌋ ∧ X τ - ⌊X τ⌋ < 1 - c / 2
  · refine ((h.smooth_left.comp hX.contMDiff) τ).congr_of_eventuallyEq ?_
    filter_upwards [hX.continuous.continuousAt.eventually_mem (Ioo_mem_nhds
      (show (⌊X τ⌋ : ℝ) + c / 2 < X τ by linarith [hmid.1])
      (show X τ < (⌊X τ⌋ : ℝ) + 1 - c / 2 by linarith [hmid.2]))] with t ht
    obtain ⟨j, ⟨hj, -, -, -⟩ | ⟨-, -, hj, -⟩⟩ := cornerY_cases h.delta.1 h.delta.2 (2 * t - 1)
    · exact if_pos ⟨j, hj⟩
    exfalso
    obtain ⟨h1, h2⟩ := abs_le.1 hj
    simp only [mem_Ioo] at ht
    have h3 : ((⌊X τ⌋ : ℤ) : ℝ) < j := by linarith [h.pos]
    have h4 : (j : ℝ) < ((⌊X τ⌋ : ℤ) : ℝ) + 1 := by linarith [h.pos]
    have h3' : ⌊X τ⌋ < j := by exact_mod_cast h3
    have h4' : j < ⌊X τ⌋ + 1 := by exact_mod_cast h4
    omega
  obtain ⟨j, hj⟩ : ∃ j : ℤ, |X τ - j| ≤ c / 2 := by
    rcases not_and_or.1 hmid with h1 | h1
    · exact ⟨⌊X τ⌋, abs_le.2 ⟨by linarith [h.pos], by linarith⟩⟩
    · exact ⟨⌊X τ⌋ + 1, abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith [h.pos]⟩⟩
  refine (((contMDiff_segmentVector h.smooth_chart).comp
    (hY.sub (contDiff_const (c := (k : ℝ)))).contMDiff) τ).congr_of_eventuallyEq ?_
  filter_upwards [hX.continuous.continuousAt.eventually_mem
      (Metric.ball_mem_nhds (X τ) (show 0 < c / 2 by linarith [h.pos])),
    hY.continuous.continuousAt.eventually_mem
      (Metric.ball_mem_nhds _ (show 0 < c by linarith [h.pos]))] with t ht ht'
  rw [Real.ball_eq_Ioo, mem_Ioo] at ht ht'
  obtain ⟨h1, h2⟩ := abs_le.1 hj
  exact h.spliceLoop_segment (k := j)
    (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (abs_le.2 ⟨by rw [← hk]; linarith [ht'.1], by rw [← hk]; linarith [ht'.2]⟩)

omit h [IsManifold I ∞ F] in
lemma spliceLoop_periodic (hu : Function.Periodic u 1) (hw : Function.Periodic w 1) (δ : ℝ) :
    Function.Periodic (spliceLoop δ u w) 1 := fun τ => by
  have e : cornerY δ (2 * (τ + 1) - 1) = cornerY δ (2 * τ - 1) + 1 := by
    rw [show 2 * (τ + 1) - 1 = 2 * τ - 1 + 2 by ring, cornerY_add_two]
  by_cases hi : ∃ k : ℤ, cornerY δ (2 * τ - 1) = k
  · obtain ⟨k, hk⟩ := hi
    rw [spliceLoop, spliceLoop, if_pos ⟨k + 1, by rw [e, hk]; push_cast; ring⟩, if_pos ⟨k, hk⟩, e,
      show 2 * (τ + 1) - 1 - (cornerY δ (2 * τ - 1) + 1) = 2 * τ - 1 - cornerY δ (2 * τ - 1) + 1
        by ring, hu]
  · rw [spliceLoop, spliceLoop, if_neg (fun ⟨k, hk⟩ => hi ⟨k - 1, by
      rw [e] at hk; push_cast; linarith⟩), if_neg hi, e, hw]

lemma spliceLoop_ne_zero (δ τ : ℝ) : (spliceLoop δ u w τ).2 ≠ 0 := by
  by_cases hi : ∃ k : ℤ, cornerY δ (2 * τ - 1) = k
  · rw [show spliceLoop δ u w τ = _ from if_pos hi]
    exact h.ne_zero_left _
  · rw [show spliceLoop δ u w τ = _ from if_neg hi]
    exact h.ne_zero_right _

lemma curveVelocity_segmentVector {y : ℝ → ℝ} {τ : ℝ} (hy : DifferentiableAt ℝ y τ) :
    curveVelocity I (fun t => (segmentVector I ψ (y t)).proj) τ =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (y τ, 0) (deriv y τ, (0 : ℝ)) := by
  have hd : HasDerivAt (fun t => ((y t, 0) : ℝ × ℝ)) (deriv y τ, 0) τ :=
    hy.hasDerivAt.prodMk (hasDerivAt_const τ 0)
  show mfderiv 𝓘(ℝ) I (ψ ∘ fun t => ((y t, 0) : ℝ × ℝ)) τ (1 : ℝ) = _
  have h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t => ((y t, 0) : ℝ × ℝ)) τ (1 : ℝ) =
      (deriv y τ, (0 : ℝ)) := by
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ (fun t => ((y t, 0) : ℝ × ℝ)) τ (1 : ℝ) = ((deriv y τ, 0) : ℝ × ℝ)
    rw [fderiv_apply_one_eq_deriv]
    exact hd.deriv
  rw [mfderiv_comp τ (h.smooth_chart.mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt]
  exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (y τ, 0)) h1

lemma linearIndependent_segment {a : ℝ} (ha : a ≠ 0) (y : ℝ) :
    LinearIndependent ℝ ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (y, 0) (a, (0 : ℝ)),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (y, 0) ((0 : ℝ), (1 : ℝ))] := by
  refine LinearIndependent.pair_iff.2 fun p q hpq => ?_
  have h0 : mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (y, 0) (p * a, q) = mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (y, 0) 0 := by
    let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (y, 0)
    have hpq' : p • D (a, 0) + q • D (0, 1) = 0 := hpq
    show D (p * a, q) = D 0
    rw [map_zero, ← hpq', ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have h1 := h.injective_chart _ h0
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h1
  exact ⟨(mul_eq_zero.1 e1).resolve_right ha, e2⟩

omit h in
lemma deriv_spliceTime_eq {Y : ℝ → ℝ} {τ η r a d : ℝ} (hY : HasDerivAt Y d τ)
    {G : ℝ → ℝ} (hG : HasDerivAt G a (Y τ)) :
    HasDerivAt (fun t => (1 - r * η) * (2 * t - 1 - Y t) + η * ((1 - r) * G (Y t) + r * Y t))
      ((1 - r * η) * (2 - d) + η * ((1 - r) * (a * d) + r * d)) τ := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1 - Y t) (2 - d) τ :=
    ((((hasDerivAt_id τ).const_mul 2).sub_const 1).sub hY).congr_deriv (by simp)
  exact (h1.const_mul _).add ((((hG.comp τ hY).const_mul (1 - r)).add (hY.const_mul r)).const_mul η)

/-- The time of a point of the smoothed cross with coordinates relative to its integer. -/
private def cellTime (c η r x y : ℝ) : ℝ :=
  (1 - r * η) * x + η * ((1 - r) * slabHeight c y + r * y)

/-- Each parameter in the coordinates relative to its integer. -/
lemma exists_cell (η r τ : ℝ) : ∃ (k : ℤ) (x y : ℝ),
    2 * τ - 1 = x + y + 2 * k ∧ spliceTime c η r τ = k + cellTime c η r x y ∧
      ((y = 0 ∧ -1 < x ∧ x < 0 ∧ spliceLoop (c / 4) u w τ = u x) ∨
        (0 < y ∧ y < 1 ∧ |x| ≤ c / 4 ∧ (c / 4 ≤ y → y ≤ 1 - c / 4 → x = 0) ∧
          spliceLoop (c / 4) u w τ = w y)) := by
  obtain ⟨k, hk⟩ := cornerY_cases h.delta.1 h.delta.2 (2 * τ - 1)
  set Y := cornerY (c / 4) (2 * τ - 1) with hY
  have hper : slabHeight c (Y - k) = slabHeight c Y := by
    simpa using slabHeight_periodic.sub_int_mul_eq (x := Y) k
  refine ⟨k, 2 * τ - 1 - Y - k, Y - k, by ring, ?_, ?_⟩
  · rw [spliceTime, cellTime, hper, ← hY]
    ring
  rcases hk with ⟨e, -, h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · refine .inl ⟨by rw [e]; ring, by rw [e]; linarith, by rw [e]; linarith, ?_⟩
    rw [spliceLoop, if_pos ⟨k, e⟩, ← hY]
    simpa using (h.periodic_left.sub_int_mul_eq (x := 2 * τ - 1 - Y) k).symm
  · refine .inr ⟨by linarith, by linarith, h3, fun h5 h6 => by rw [h4 h5 h6]; ring, ?_⟩
    have hne : ¬∃ m : ℤ, Y = m := fun ⟨m, hm⟩ => by
      rw [hm] at h1 h2
      have h1' : k < m := by exact_mod_cast h1
      have h2' : m < k + 1 := by exact_mod_cast h2
      omega
    rw [spliceLoop, if_neg hne, ← hY]
    simpa using (h.periodic_right.sub_int_mul_eq (x := Y) k).symm

omit h in
lemma int_eq_zero {n : ℤ} (h1 : -1 < (n : ℝ)) (h2 : (n : ℝ) < 1) : n = 0 := by
  have h1' : -1 < n := by exact_mod_cast h1
  have h2' : n < 1 := by exact_mod_cast h2
  omega

/-- A point of the right loop away from the integers is not at the centre. -/
lemma right_ne_centre {y : ℝ} (h1 : 0 < y) (h2 : y < 1) : (w y).proj ≠ ψ (0, 0) := fun e => by
  obtain ⟨m, hm⟩ := h.right_meets y
    ⟨(0, 0), ⟨⟨by linarith [h.pos], h.pos.le⟩, by norm_num⟩, e.symm⟩
  rw [h.right_eq_of_near hm] at e
  have h0 := congrArg Prod.fst (h.isOpenEmbedding.injective (a₁ := ((y - m, 0) : ℝ × ℝ)) e)
  simp only [sub_eq_zero] at h0
  rw [h0] at h1 h2
  have h1' : 0 < m := by exact_mod_cast h1
  have h2' : m < 1 := by exact_mod_cast h2
  omega

/-- Two points of the right loop over one point, within a unit, that are near the integers have
the same parameter. -/
lemma right_eq_of_proj_eq {y y' : ℝ} (h1 : 0 < y) (h2 : y < 1) (h1' : 0 < y') (h2' : y' < 1)
    (e : (w y).proj = (w y').proj) (hnear : y < c ∨ 1 - c < y) : y = y' := by
  obtain ⟨m, hm, hm01⟩ : ∃ m : ℤ, |y - m| ≤ c ∧ (m = 0 ∧ y < c ∨ m = 1 ∧ 1 - c < y) := by
    rcases hnear with hy | hy
    · exact ⟨0, abs_le.2 ⟨by simp; linarith [h.pos], by simp; linarith⟩, .inl ⟨rfl, hy⟩⟩
    · exact ⟨1, abs_le.2 ⟨by simp; linarith, by simp; linarith [h.pos]⟩, .inr ⟨rfl, hy⟩⟩
  have hp : (w y).proj = ψ (y - m, 0) := by rw [h.right_eq_of_near hm]; rfl
  obtain ⟨m', hm'⟩ := h.right_meets y'
    ⟨(y - m, 0), ⟨abs_le.1 hm, by norm_num⟩, hp.symm.trans e⟩
  rw [hp, h.right_eq_of_near hm'] at e
  have h0 := congrArg Prod.fst (h.isOpenEmbedding.injective (a₂ := ((y' - m', 0) : ℝ × ℝ)) e)
  simp only at h0
  suffices m = m' by rw [this] at h0; linarith
  have hc := h.le
  obtain ⟨b1, b2⟩ := abs_le.1 hm'
  have hb1 : (-1 : ℝ) < m' := by linarith
  have hb2 : (m' : ℝ) < 2 := by linarith
  have hb1' : -1 < m' := by exact_mod_cast hb1
  have hb2' : m' < 2 := by exact_mod_cast hb2
  rcases hm01 with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ <;>
    rcases (show m' = 0 ∨ m' = 1 by omega) with rfl | rfl <;>
    push_cast at h0 <;> first | rfl | linarith

/-- Along the spliced loop the times give no double point. -/
lemma splice_injective {η r : ℝ} (hη : 0 < η) (hη' : η ≤ c / 4) (hr : r ∈ Icc (0 : ℝ) 1)
    {s t : ℝ} (hst : (spliceLoop (c / 4) u w s).proj = (spliceLoop (c / 4) u w t).proj) {n : ℤ}
    (hn : spliceTime c η r t = spliceTime c η r s + n) : ∃ k : ℤ, t = s + k := by
  have hc := h.pos
  have hc' := h.le
  have hrη : r * η ≤ 1 / 16 := by nlinarith [hr.1, hr.2]
  have hrη0 : 0 ≤ r * η := mul_nonneg hr.1 hη.le
  obtain ⟨k, x, y, es, ts, hks⟩ := h.exists_cell η r s
  obtain ⟨j, x', y', et, tt, hjt⟩ := h.exists_cell η r t
  have hN : cellTime c η r x' y' = cellTime c η r x y + ((n + k - j : ℤ) : ℝ) := by
    push_cast; linarith
  suffices x = x' ∧ y = y' by exact ⟨j - k, by push_cast; linarith [this.1, this.2]⟩
  have bound : ∀ {x y : ℝ}, 0 < y → y < 1 → |x| ≤ c / 4 → |cellTime c η r x y| ≤ c / 2 := by
    intro x y hy0 hy1 hx
    obtain ⟨b1, b2⟩ := abs_le.1 (abs_slabHeight_le (c := c) y)
    have hG : |(1 - r) * slabHeight c y + r * y| ≤ 1 := abs_le.2
      ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - r * η), abs_of_pos hη]
    nlinarith [mul_le_of_le_one_left (abs_nonneg x) (show 1 - r * η ≤ 1 by linarith)]
  have hzero : ∀ {x : ℝ}, cellTime c η r x 0 = (1 - r * η) * x := fun {x} => by
    rw [cellTime, slabHeight_eq_zero hc (by linarith) (k := 0) (by simp; linarith)]
    ring
  -- a point of the left loop whose time is that of a point of the right loop is at the centre
  have cross : ∀ {x x' y' : ℝ} {m : ℤ}, -1 < x → x < 0 → 0 < y' → y' < 1 → |x'| ≤ c / 4 →
      cellTime c η r x' y' = cellTime c η r x 0 + m → (u x).proj = ψ (0, 0) := by
    intro x x' y' m hx0 hx1 hy0 hy1 hx' e
    obtain ⟨b1, b2⟩ := abs_le.1 (bound hy0 hy1 hx')
    rw [e, hzero] at b1 b2
    have hm0 : -1 < (m : ℝ) := by nlinarith
    have hm2 : (m : ℝ) < 2 := by nlinarith
    have hm0' : -1 < m := by exact_mod_cast hm0
    have hm2' : m < 2 := by exact_mod_cast hm2
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> push_cast at b1 b2
    · rw [h.left_eq_of_near (k := 0) (abs_le.2 ⟨by simp; nlinarith, by simp; linarith⟩)]; rfl
    · rw [h.left_eq_of_near (k := -1) (abs_le.2 ⟨by simp; linarith, by simp; nlinarith⟩)]; rfl
  rcases hks with ⟨rfl, x0, x1, eu⟩ | ⟨y0, y1, hx, hmid, ew⟩ <;>
    rcases hjt with ⟨rfl, x0', x1', eu'⟩ | ⟨y0', y1', hx', hmid', ew'⟩
  · rw [hzero, hzero] at hN
    have hd : |(1 - r * η) * (x' - x)| < 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - r * η)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
        (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [show (1 - r * η) * (x' - x) = ((n + k - j : ℤ) : ℝ) by linarith] at hd
    rw [int_eq_zero (abs_lt.1 hd).1 (abs_lt.1 hd).2] at hN
    push_cast at hN
    exact ⟨mul_left_cancel₀ (by linarith : (1 - r * η) ≠ 0) (by linarith), rfl⟩
  · rw [eu, ew'] at hst
    exact absurd (hst.symm.trans (cross x0 x1 y0' y1' hx' hN)) (h.right_ne_centre y0' y1')
  · rw [ew, eu'] at hst
    refine absurd (hst.trans (cross (x := x') (m := -(n + k - j)) x0' x1' y0 y1 hx ?_))
      (h.right_ne_centre y0 y1)
    push_cast at hN ⊢
    linarith
  · rw [ew, ew'] at hst
    obtain ⟨b1, b2⟩ := abs_le.1 (bound y0 y1 hx)
    obtain ⟨b1', b2'⟩ := abs_le.1 (bound y0' y1' hx')
    rw [int_eq_zero (n := n + k - j) (by linarith) (by linarith)] at hN
    simp only [Int.cast_zero, add_zero] at hN
    by_cases hnear : (y < c ∨ 1 - c < y) ∨ (y' < c ∨ 1 - c < y')
    · obtain rfl : y = y' := hnear.elim (h.right_eq_of_proj_eq y0 y1 y0' y1' hst)
        (fun e => (h.right_eq_of_proj_eq y0' y1' y0 y1 hst.symm e).symm)
      simp only [cellTime, add_left_inj] at hN
      exact ⟨(mul_left_cancel₀ (by linarith : (1 - r * η) ≠ 0) hN).symm, rfl⟩
    push Not at hnear
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hnear
    obtain rfl := hmid (by linarith) (by linarith)
    obtain rfl := hmid' (by linarith) (by linarith)
    rw [cellTime, cellTime, slabHeight_eq hc (k := 0) (by simp; linarith) (by simp; linarith),
      slabHeight_eq hc (k := 0) (by simp; linarith) (by simp; linarith), mul_zero, zero_add,
      zero_add] at hN
    exact ⟨rfl, by linarith [mul_left_cancel₀ hη.ne' hN]⟩

/-- **The splice.** Along the spliced loop each of the times gives a horizontal knot. -/
theorem isHorizontalKnot_splice {η r : ℝ} (hη : 0 < η) (hη' : η ≤ c / 4) (hr : r ∈ Icc (0 : ℝ) 1) :
    IsHorizontalKnot (spliceLoop (c / 4) u w) (spliceTime c η r) := by
  have hc := h.pos
  have hc' := h.le
  have hcd := h.delta
  have hrη : r * η ≤ 1 / 16 := by nlinarith [hr.1, hr.2]
  have hrη0 : 0 ≤ r * η := mul_nonneg hr.1 hη.le
  have hY2 := (contDiff_cornerY hcd.1 hcd.2).comp
    (show ContDiff ℝ ∞ fun τ : ℝ => 2 * τ - 1 by fun_prop)
  have hH := contDiff_slabHeight hc (show c ≤ 1 by linarith)
  refine ⟨h.contMDiff_spliceLoop, spliceLoop_periodic h.periodic_left h.periodic_right _, ?_,
    fun τ => ⟨1, ?_⟩, fun s t hst ⟨n, hn⟩ => h.splice_injective hη hη' hr hst hn,
    fun τ => h.spliceLoop_ne_zero _ τ, fun τ hτ => ?_⟩
  · exact (contDiff_const.mul ((show ContDiff ℝ ∞ fun τ : ℝ => 2 * τ - 1 by fun_prop).sub hY2)).add
      (contDiff_const.mul ((contDiff_const.mul (hH.comp hY2)).add (contDiff_const.mul hY2)))
  · rw [spliceTime, spliceTime, show 2 * (τ + 1) - 1 = 2 * τ - 1 + 2 by ring, cornerY_add_two,
      slabHeight_periodic]
    push_cast; ring
  set Y := fun t => cornerY (c / 4) (2 * t - 1) with hYdef
  have hdY : HasDerivAt Y (deriv Y τ) τ := (hY2.differentiable (by simp) τ).hasDerivAt
  have hder := deriv_spliceTime_eq (η := η) (r := r) hdY
    ((hH.differentiable (by simp) (Y τ)).hasDerivAt)
  rw [show spliceTime c η r = fun t => (1 - r * η) * (2 * t - 1 - Y t) +
    η * ((1 - r) * slabHeight c (Y t) + r * Y t) from rfl, hder.deriv] at hτ
  have hd0 : deriv Y τ ≠ 0 := fun h0 => by
    rw [h0] at hτ
    nlinarith
  obtain ⟨k, ⟨-, hk, -, -⟩ | ⟨k1, k2, k3, k4⟩⟩ := cornerY_cases hcd.1 hcd.2 (2 * τ - 1)
  · refine absurd ?_ hd0
    have h1 := ((contDiff_cornerY hcd.1 hcd.2).differentiable (by simp) (2 * τ - 1)).hasDerivAt.comp
      τ (((hasDerivAt_id τ).const_mul 2).sub_const 1)
    rw [hk, zero_mul] at h1
    exact h1.deriv
  by_cases hmid : Y τ - k ∈ Ioo (3 * c / 4) (1 - 3 * c / 4)
  · exfalso
    have hev : ∀ᶠ t in 𝓝 τ, Y t - k ∈ Ioo (3 * c / 4) (1 - 3 * c / 4) :=
      (hY2.continuous.sub continuous_const).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hmid)
    have hlin : HasDerivAt (fun t : ℝ => 2 * t - 1 - k) 2 τ := by
      simpa using (((hasDerivAt_id τ).const_mul 2).sub_const 1).sub_const (k : ℝ)
    have hYd : deriv Y τ = 2 := by
      refine (hlin.congr_of_eventuallyEq ?_).deriv
      filter_upwards [hev] with t ht
      obtain ⟨j, ⟨hj, -, -, -⟩ | ⟨j1, j2, -, j4⟩⟩ := cornerY_cases hcd.1 hcd.2 (2 * t - 1)
      · exfalso
        change cornerY (c / 4) (2 * t - 1) - k ∈ _ at ht
        rw [hj, mem_Ioo] at ht
        have := int_eq_zero (n := j - k) (by push_cast; linarith) (by push_cast; linarith)
        rw [show (j : ℝ) = k by exact_mod_cast sub_eq_zero.1 this] at ht
        linarith
      change cornerY (c / 4) (2 * t - 1) - k ∈ _ at ht
      rw [mem_Ioo] at ht
      have := int_eq_zero (n := j - k) (by push_cast; linarith) (by push_cast; linarith)
      obtain rfl : j = k := sub_eq_zero.1 this
      show cornerY (c / 4) (2 * t - 1) = _
      linarith [j4 (by linarith) (by linarith)]
    have hGd : deriv (slabHeight c) (Y τ) = 1 := by
      refine (((hasDerivAt_id (Y τ)).sub_const ((k : ℝ) + 1 / 2)).congr_of_eventuallyEq ?_).deriv
      filter_upwards [Ioo_mem_nhds (show (k : ℝ) + 3 * c / 4 < Y τ by linarith [hmid.1])
        (show Y τ < k + 1 - 3 * c / 4 by linarith [hmid.2])] with t ht
      rw [slabHeight_eq hc ht.1.le ht.2.le]
      simp only [id]; ring
    rw [hYd, hGd] at hτ
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℤ, |Y τ - m| ≤ 3 * c / 4 := by
    rcases not_and_or.1 hmid with e | e <;> push Not at e
    · exact ⟨k, abs_le.2 ⟨by simp only [hYdef]; linarith, e⟩⟩
    · exact ⟨k + 1, abs_le.2 ⟨by push_cast; linarith, by push_cast; simp only [hYdef]; linarith⟩⟩
  have hX : |2 * τ - 1 - Y τ - k| ≤ c / 4 := k3
  have hev : (fun t => spliceLoop (c / 4) u w t) =ᶠ[𝓝 τ]
      fun t => segmentVector I ψ (Y t - m) := by
    have hXc : Continuous fun t => 2 * t - 1 - Y t - k := by
      have := hY2.continuous
      fun_prop
    filter_upwards [(hY2.continuous.sub continuous_const).abs.continuousAt.eventually_lt
        continuousAt_const (show |Y τ - m| < c by linarith),
      hXc.abs.continuousAt.eventually_lt continuousAt_const
        (show |2 * τ - 1 - Y τ - k| < c by linarith)] with t ht ht'
    exact h.spliceLoop_segment (k := k) ht'.le ht.le
  rw [show spliceLoop (c / 4) u w τ = _ from hev.self_of_nhds]
  have hv : curveVelocity I (fun t => (spliceLoop (c / 4) u w t).proj) τ =
      curveVelocity I (fun t => (segmentVector I ψ (Y t - m)).proj) τ :=
    congrArg (fun L : ℝ →L[ℝ] E => L 1)
      ((hev.fun_comp Bundle.TotalSpace.proj).mfderiv_eq (I := 𝓘(ℝ)) (I' := I))
  rw [hv, h.curveVelocity_segmentVector (y := fun t => Y t - m)
    ((hY2.differentiable (by simp) τ).sub_const _), deriv_sub_const]
  exact h.linearIndependent_segment hd0 _

end IsSplicePair

end Canon.Skein

end
