import Canon.Published3.DiscEmbedding.Design
import Mathlib.Topology.Instances.CantorSet

/-!
# The design: properties and examples
-/

namespace Published3

open Metric Set TopologicalFour

variable {X : Type} [TopologicalSpace X]

/-- The intervals of the words of length `n` are those of step `n` of the Cantor set. -/
theorem iUnion_cantorMap (n : ℕ) :
    ⋃ w ∈ {w : List Bool | w.length = n}, cantorMap w '' Icc 0 1 = preCantorSet n := by
  induction n with
  | zero => simp [cantorMap]
  | succ n ih =>
    rw [preCantorSet_succ, ← ih]
    ext t
    simp only [mem_iUnion, mem_union, mem_image, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨_ | ⟨b, w⟩, hw, s, hs, rfl⟩
      · simp at hw
      · cases b
        · exact .inl ⟨_, ⟨w, by simpa using hw, s, hs, rfl⟩, by simp [cantorMap]⟩
        · exact .inr ⟨_, ⟨w, by simpa using hw, s, hs, rfl⟩, by simp [cantorMap]⟩
    · rintro (⟨_, ⟨w, hw, s, hs, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, s, hs, rfl⟩, rfl⟩)
      · exact ⟨false :: w, by simpa using hw, s, hs, by simp [cantorMap]⟩
      · exact ⟨true :: w, by simpa using hw, s, hs, by simp [cantorMap]⟩

/-- The interval of a word lies in those of its beginnings. -/
theorem cantorMap_append (w v : List Bool) (t : ℝ) :
    cantorMap (w ++ v) t = cantorMap w (cantorMap v t) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [cantorMap, ih]

private theorem cantorMap_mem (w : List Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cantorMap w t ∈ Icc (0 : ℝ) 1 := by
  induction w with
  | nil => exact ht
  | cons b w ih => cases b <;> exact ⟨by simp [cantorMap]; linarith [ih.1, ih.2],
      by simp [cantorMap]; linarith [ih.1, ih.2]⟩

/-- Intervals of different words of the same length are disjoint. -/
theorem eq_of_cantorMap_eq {w v : List Bool} (h : w.length = v.length) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : cantorMap w s = cantorMap v t) :
    w = v := by
  induction w generalizing v with
  | nil => exact (List.length_eq_zero_iff.1 h.symm).symm
  | cons b w ih =>
    rcases v with _ | ⟨c, v⟩
    · simp at h
    have h1 := cantorMap_mem w hs
    have h2 := cantorMap_mem v ht
    have h3 : b = c ∧ cantorMap w s = cantorMap v t := by
      cases b <;> cases c <;>
        simp only [cantorMap, if_true, Bool.false_eq_true, if_false] at hst <;>
        first
        | exact ⟨rfl, by linarith⟩
        | linarith [h1.1, h1.2, h2.1, h2.2]
    rw [h3.1, ih (by simpa using h) h3.2]

/-- The Cantor set is what is left of the unit interval without the middle thirds. -/
theorem mem_cantorSet_iff {t : ℝ} :
    t ∈ cantorSet ↔ t ∈ Icc (0 : ℝ) 1 ∧ ∀ w, t ∉ cantorMap w '' Ioo (1 / 3) (2 / 3) := by
  constructor
  · refine fun ht => ⟨cantorSet_subset_unitInterval ht, fun w => ?_⟩
    rintro ⟨s, hs, rfl⟩
    induction w with
    | nil =>
      rw [cantorMap, cantorSet_eq_union_halves] at ht
      rcases ht with ⟨c, hc, h⟩ | ⟨c, hc, h⟩
      · have := (cantorSet_subset_unitInterval hc).2
        simp only at h
        linarith [hs.1]
      · have := (cantorSet_subset_unitInterval hc).1
        simp only at h
        linarith [hs.2]
    | cons b w ih =>
      refine ih ?_
      have h1 := cantorMap_mem w ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [cantorMap, cantorSet_eq_union_halves] at ht
      rcases ht with ⟨c, hc, h⟩ | ⟨c, hc, h⟩ <;>
        have h2 := cantorSet_subset_unitInterval hc <;>
        cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at h
      · rwa [show cantorMap w s = c by linarith]
      · linarith [h1.1, h2.2]
      · linarith [h1.2, h2.1]
      · rwa [show cantorMap w s = c by linarith]
  · rintro ⟨ht, h⟩
    refine mem_iInter.2 fun n => ?_
    rw [← iUnion_cantorMap]
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    induction n with
    | zero => exact ⟨[], rfl, t, ht, rfl⟩
    | succ n ih =>
      obtain ⟨w, hw, s, hs, rfl⟩ := ih
      rcases le_or_gt s (1 / 3) with h1 | h1
      · refine ⟨w ++ [false], by simpa using hw, 3 * s, ⟨by linarith [hs.1], by linarith⟩, ?_⟩
        rw [cantorMap_append]
        simp [cantorMap]
      · have h2 : 2 / 3 ≤ s := le_of_not_gt fun h2 => h w ⟨s, ⟨h1, h2⟩, rfl⟩
        refine ⟨w ++ [true], by simpa using hw, 3 * s - 2, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
        rw [cantorMap_append]
        simp [cantorMap]

/-- No level of the Cantor set is changed. -/
theorem mem_design_of_mem_cantorSet (T : List Bool → Set X) (x : X) {t : ℝ} (ht : t ∈ cantorSet) :
    (x, t) ∈ design T := by
  rw [mem_cantorSet_iff] at ht
  exact ⟨⟨trivial, ht.1⟩, fun h => by
    obtain ⟨w, -, h⟩ := mem_iUnion.1 h
    exact ht.2 w h⟩

/-- For the whole space in the place of the tori, only the levels of the Cantor set are left. -/
theorem design_univ : design (fun _ => (univ : Set X)) = univ ×ˢ cantorSet := by
  refine Subset.antisymm (fun p hp => ⟨trivial, mem_cantorSet_iff.2 ⟨hp.1.2, fun w hw => ?_⟩⟩)
    fun p hp => mem_design_of_mem_cantorSet _ _ hp.2
  exact hp.2 (mem_iUnion.2 ⟨w, by simp, hw⟩)

private theorem isOpen_cantorMap (w : List Bool) {U : Set ℝ} (hU : IsOpen U) :
    IsOpen (cantorMap w '' U) := by
  induction w with
  | nil => simpa [cantorMap] using hU
  | cons b w ih =>
    have h := ((Homeomorph.addLeft (if b then 2 else 0 : ℝ)).trans
      (Homeomorph.mulRight₀ (3⁻¹ : ℝ) (by norm_num))).isOpenMap _ ih
    rw [image_image] at h
    exact h

/-- The design is closed. -/
theorem isClosed_design (T : List Bool → Set X) : IsClosed (design T) :=
  (isClosed_univ.prod isClosed_Icc).sdiff
    (isOpen_iUnion fun w => isOpen_interior.prod (isOpen_cantorMap w isOpen_Ioo))

/-- The ends of a family that depends on the length of the word only, like the stages of a mixed
Bing–Whitehead sequence. -/
theorem designEnds_length {Y : Type} (S : ℕ → Set Y) :
    designEnds (fun w => S w.length) = (⋂ n, S n) ×ˢ cantorSet := by
  ext ⟨x, t⟩
  simp only [designEnds, mem_iInter, mem_iUnion, mem_prod, cantorSet, ← iUnion_cantorMap,
    mem_ofPred_eq, exists_prop, ← forall_and]
  refine forall_congr' fun n => ⟨?_, ?_⟩
  · rintro ⟨w, rfl, h1, h2⟩
    exact ⟨h1, w, rfl, h2⟩
  · rintro ⟨h1, w, rfl, h2⟩
    exact ⟨w, rfl, h1, h2⟩

/-- The ends lie in the design. -/
theorem designEnds_subset (T : List Bool → Set X) : designEnds T ⊆ design T := by
  rintro ⟨x, t⟩ h
  refine mem_design_of_mem_cantorSet T x (mem_iInter.2 fun n => ?_)
  obtain ⟨w, hw, h1⟩ := mem_iUnion₂.1 (mem_iInter.1 h n)
  rw [← iUnion_cantorMap]
  exact mem_iUnion₂.2 ⟨w, hw, h1.2⟩

/-- The ends lie over the infinite words. -/
theorem mem_designEnds_iff {Y : Type} (T : List Bool → Set Y) (x : Y) (t : ℝ) :
    (x, t) ∈ designEnds T ↔ ∃ b : ℕ → Bool, ∀ n,
      x ∈ T (List.ofFn fun i : Fin n => b i) ∧
        t ∈ cantorMap (List.ofFn fun i : Fin n => b i) '' Icc 0 1 := by
  constructor
  · intro h
    have h1 (n : ℕ) : ∃ w : List Bool, w.length = n ∧ x ∈ T w ∧ t ∈ cantorMap w '' Icc 0 1 := by
      obtain ⟨w, hw, h1⟩ := mem_iUnion₂.1 (mem_iInter.1 h n)
      exact ⟨w, hw, h1⟩
    choose w hw h1 h2 using h1
    have h3 {m n : ℕ} (hmn : n ≤ m) : (w m).take n = w n := by
      obtain ⟨s, hs, h4⟩ := h2 m
      obtain ⟨r, hr, h5⟩ := h2 n
      rw [← (w m).take_append_drop n, cantorMap_append] at h4
      exact eq_of_cantorMap_eq (by simp [hw, hmn]) (cantorMap_mem _ hs) hr (h4.trans h5.symm)
    have h4 (n : ℕ) : List.ofFn (fun i : Fin n => (w (i + 1))[i.1]'(by simp [hw])) = w n := by
      refine List.ext_getElem (by simp [hw]) fun i hi hi' => ?_
      simp only [List.getElem_ofFn]
      simp [← h3 (show i + 1 ≤ n by simpa using hi)]
    exact ⟨fun n => (w (n + 1))[n]'(by simp [hw]), fun n => by rw [h4]; exact ⟨h1 n, h2 n⟩⟩
  · rintro ⟨b, hb⟩
    exact mem_iInter.2 fun n => mem_iUnion₂.2 ⟨_, by simp, hb n⟩

/-- Points of the levels of the design correspond to points of the handle outside the hole. -/
private theorem polar_injOn : InjOn (fun p : SolidTorus × ℝ =>
    ((p.1.2 : ℂ), ((1 + p.2) / 2 : ℝ) * (p.1.1 : ℂ))) (univ ×ˢ Icc 0 1) := by
  rintro ⟨⟨u, z⟩, t⟩ ⟨-, ht⟩ ⟨⟨v, w⟩, s⟩ ⟨-, hs⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h3 := congrArg norm h2
  simp only [norm_mul, Circle.norm_coe, Complex.norm_real, mul_one] at h3
  rw [Real.norm_of_nonneg (by linarith [ht.1]), Real.norm_of_nonneg (by linarith [hs.1])] at h3
  obtain rfl : t = s := by linarith
  have h4 : (((1 + t) / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith [ht.1] : 0 < (1 + t) / 2).ne'
  obtain rfl : u = v := Circle.ext (mul_left_cancel₀ h4 h2)
  obtain rfl : z = w := Subtype.ext h1
  rfl

/-- The design in the handle is the handle without the central hole and the removed tori. -/
theorem handleDesign_eq (T : List Bool → Set SolidTorus) :
    handleDesign T = {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1} \
      ({p | ‖p.2‖ < 1 / 2} ∪ (fun p => ((p.1.2 : ℂ), ((1 + p.2) / 2 : ℝ) * (p.1.1 : ℂ))) ''
        ⋃ w, interior (T w) ×ˢ (cantorMap w '' Ioo (1 / 3) (2 / 3))) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨⟨u, z⟩, t⟩, hp, rfl⟩
    have ht : t ∈ Icc (0 : ℝ) 1 := hp.1.2
    have h1 : ‖(((1 + t) / 2 : ℝ) * (u : ℂ) : ℂ)‖ = (1 + t) / 2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ht.1])]
    refine ⟨⟨mem_closedBall_zero_iff.1 z.2, h1.trans_le (by linarith [ht.2])⟩, ?_⟩
    rintro (h | ⟨q, hq, h⟩)
    · have h2 : (1 + t) / 2 < 1 / 2 := h1 ▸ h
      linarith [ht.1]
    · obtain ⟨w, -, s, hs, h2⟩ := mem_iUnion.1 hq
      have h3 := cantorMap_mem w (t := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [h2] at h3
      exact hp.2 (polar_injOn ⟨trivial, h3⟩ ⟨trivial, ht⟩ h ▸ hq)
  · rintro ⟨a, c⟩ ⟨⟨ha, hc⟩, h⟩
    rw [mem_union, not_or] at h
    have h1 : 1 / 2 ≤ ‖c‖ := not_lt.1 h.1
    have h0 : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 0 < ‖c‖).ne'
    let u : Circle := ⟨c / ‖c‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)])⟩
    let p : SolidTorus × ℝ := ((u, ⟨a, mem_closedBall_zero_iff.2 ha⟩), 2 * ‖c‖ - 1)
    have hp : ((p.1.2 : ℂ), ((1 + p.2) / 2 : ℝ) * (p.1.1 : ℂ)) = (a, c) := by
      refine Prod.ext rfl ?_
      change (((1 + (2 * ‖c‖ - 1)) / 2 : ℝ) : ℂ) * (c / ‖c‖) = c
      rw [show (1 + (2 * ‖c‖ - 1)) / 2 = ‖c‖ by ring, mul_div_cancel₀ _ h0]
    exact ⟨p, ⟨⟨trivial, by simp only [p]; linarith, by simp only [p]; linarith⟩,
      fun hq => h.2 ⟨p, hq, hp⟩⟩, hp⟩

/-- At the level `1/2` just the interior of the first torus is removed. -/
theorem mem_design_half (T : List Bool → Set X) (x : X) :
    (x, (1 / 2 : ℝ)) ∈ design T ↔ x ∉ interior (T []) := by
  refine ⟨fun h hx => h.2 (mem_iUnion.2 ⟨[], hx, 1 / 2, by norm_num, rfl⟩), fun hx => ?_⟩
  refine ⟨⟨trivial, by norm_num⟩, fun h => ?_⟩
  obtain ⟨_ | ⟨b, w⟩, h1, s, hs, h2⟩ := mem_iUnion.1 h
  · exact hx h1
  · have h3 := cantorMap_mem w (t := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    cases b <;> simp only [cantorMap, if_true, Bool.false_eq_true, if_false] at h2 <;>
      linarith [h3.1, h3.2]

/-- The concentric solid tori of the radii `1/2`, `1/4`, `1/8`, … -/
def concentricTorus (w : List Bool) : Set SolidTorus := {q | ‖q.2.1‖ ≤ (1 / 2) ^ (w.length + 1)}

private theorem interior_concentricTorus (w : List Bool) :
    interior (concentricTorus w) = {q | ‖q.2.1‖ < (1 / 2) ^ (w.length + 1)} := by
  have hr : ((1 : ℝ) / 2) ^ (w.length + 1) ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (Nat.le_add_left 1 w.length)
  have h0 : (0 : ℝ) < (1 / 2) ^ (w.length + 1) := by positivity
  refine Subset.antisymm (fun q hq => ?_) (interior_maximal (fun q hq => ?_)
    (isOpen_lt (by fun_prop) continuous_const))
  swap
  · exact (show ‖q.2.1‖ < _ from hq).le
  have hq' : ‖q.2.1‖ ≤ (1 / 2) ^ (w.length + 1) :=
    (interior_subset hq : q ∈ concentricTorus w)
  refine lt_of_le_of_ne hq' fun hne => ?_
  have hn (t : ℝ) : ‖((1 + min |t| 1 : ℝ) : ℂ) * q.2.1‖ = (1 + min |t| 1) * ‖q.2.1‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  let γ (t : ℝ) : SolidTorus := (q.1, ⟨((1 + min |t| 1 : ℝ) : ℂ) * q.2.1, by
    rw [mem_closedBall_zero_iff, hn]
    nlinarith [min_le_right |t| 1, norm_nonneg q.2.1]⟩)
  have hγ : Continuous γ := by fun_prop
  have h1 : γ 0 = q := by ext <;> simp [γ]
  obtain ⟨t, ht, ht0⟩ := ((((hγ.tendsto 0).eventually
    (h1.symm ▸ isOpen_interior.mem_nhds hq)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h2 : ‖((1 + min |t| 1 : ℝ) : ℂ) * q.2.1‖ ≤ (1 / 2) ^ (w.length + 1) :=
    (interior_subset ht : γ t ∈ concentricTorus w)
  rw [hn, hne] at h2
  have h3 : 0 < min |t| 1 := lt_min (abs_pos.2 (ne_of_gt ht0)) one_pos
  nlinarith

/-- For the concentric tori, the points of radius at least `1/2` are left at the level `1/2`. -/
theorem mem_design_concentricTorus (q : SolidTorus) :
    (q, (1 / 2 : ℝ)) ∈ design concentricTorus ↔ 1 / 2 ≤ ‖q.2.1‖ := by
  rw [mem_design_half, interior_concentricTorus]
  simp

/-- The ends of the concentric tori lie on the core. -/
theorem designEnds_concentricTorus :
    designEnds concentricTorus = {q | q.2.1 = 0} ×ˢ cantorSet := by
  refine (designEnds_length fun n => {q : SolidTorus | ‖q.2.1‖ ≤ (1 / 2) ^ (n + 1)}).trans ?_
  congr 1
  ext q
  rw [mem_iInter]
  constructor
  · intro h
    have h1 := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1)) h
    exact norm_le_zero_iff.1 h1
  · intro h n
    have h1 : ‖q.2.1‖ = 0 := by rw [show q.2.1 = 0 from h, norm_zero]
    exact h1.trans_le (by positivity)

/-- For the concentric tori, the cylinder of radius `3/4` in the handle meets the design in the
points of radius at least `1/2` of the disc. -/
theorem mem_handleDesign_concentricTorus (z : closedBall (0 : ℂ) 1) :
    (z.1, (3 / 4 : ℂ)) ∈ handleDesign concentricTorus ↔ 1 / 2 ≤ ‖z.1‖ := by
  have h0 : ((z.1 : ℂ), ((1 + 1 / 2) / 2 : ℝ) * ((1 : Circle) : ℂ)) = (z.1, (3 / 4 : ℂ)) := by
    norm_num
  rw [← mem_design_concentricTorus (1, z)]
  refine ⟨?_, fun h => ⟨((1, z), 1 / 2), h, h0⟩⟩
  rintro ⟨p, hp, h⟩
  exact polar_injOn hp.1 (x₂ := ((1, z), 1 / 2)) ⟨trivial, by norm_num⟩ (h.trans h0.symm) ▸ hp

end Published3
