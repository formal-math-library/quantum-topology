/-
A collar of the first piece stretched over a space put on top of it.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Shift

/-!
# Absorbing a space on top of a bordism in a collar

Let the outgoing surface of a bordism be mapped into a space by `j` and let a map `p` of the
cylinder over it continue `j` from the height `0`.  Stretching a thin outgoing collar to reach
through the cylinder gives one map of the bordism onto the union of the two images, which
identifies two points only where `p` identifies points of the top.

## Main definitions

* `BordismPresentation.ModularFunctor.topShift δ`: the stretching of heights.
* `BordismPresentation.ModularFunctor.absorb W j p δ`: the stretched map.

## Main results

* `BordismPresentation.ModularFunctor.absorb_eq_iff`, `continuous_absorb`, `surjective_absorb`.
-/

open scoped Manifold ContDiff Topology
open BordismB Set Function Filter Topology Manifold

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The heights below `1` are kept up to `1 - 3δ/4` and go to one more from `1 - δ/4`. -/
def topShift (δ : ℝ) : ℝ → ℝ :=
  shiftUp (1 - 3 * δ / 4) (δ / 2)

variable {δ : ℝ}

/-- The stretching keeps the lower heights. -/
theorem topShift_of_le (hδ : 0 < δ) {t : ℝ} (ht : t ≤ 1 - 3 * δ / 4) : topShift δ t = t :=
  shiftUp_of_le (by positivity) ht

/-- The stretching adds one near the top. -/
theorem topShift_of_ge (hδ : 0 < δ) {t : ℝ} (ht : 1 - δ / 4 ≤ t) : topShift δ t = t + 1 :=
  shiftUp_of_ge (by positivity) (by linarith)

/-- The top goes to the height `2`. -/
theorem topShift_one (hδ : 0 < δ) : topShift δ 1 = 2 := by
  rw [topShift_of_ge hδ (by linarith)]
  norm_num

/-- The stretching increases strictly. -/
theorem strictMono_topShift (hδ : 0 < δ) : StrictMono (topShift δ) :=
  strictMono_shiftUp (by positivity)

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) {Z : Type*}
  (j : W.carrier → Z) (p : N.carrier × ℝ → Z)

/-- The line over a point of the outgoing surface, the collar of `W` below the height `1` and
the line of `p` above. -/
def concatLine (q : ℝ × N.carrier) : Z :=
  if q.1 ≤ 1 then j (W.outCollar (halfLineMk (1 - q.1), q.2)) else p (q.2, q.1 - 1)

open Classical in
/-- The map `j` with the outgoing collar stretched along the lines. -/
def absorb (δ : ℝ) (w : W.carrier) : Z :=
  if h : w ∈ range W.outCollar then
    concatLine W j p (topShift δ (1 - halfLineCoord h.choose.1), h.choose.2)
  else j w

variable {W j p}

/-- In the collar the map runs along the lines. -/
theorem absorb_outCollar (q : EuclideanHalfSpace 1 × N.carrier) :
    absorb W j p δ (W.outCollar q) =
      concatLine W j p (topShift δ (1 - halfLineCoord q.1), q.2) := by
  have h : W.outCollar q ∈ range W.outCollar := mem_range_self q
  rw [absorb, dif_pos h, show h.choose = q from W.injective_outCollar h.choose_spec]

/-- Below the height `1` the line is in the collar. -/
theorem concatLine_of_le {H : ℝ} (hH : H ≤ 1) (y : N.carrier) :
    concatLine W j p (H, y) = j (W.outCollar (halfLineMk (1 - H), y)) :=
  if_pos hH

/-- Above the height `1` the line is that of `p`. -/
theorem concatLine_of_gt {H : ℝ} (hH : 1 < H) (y : N.carrier) :
    concatLine W j p (H, y) = p (y, H - 1) :=
  if_neg (not_le.2 hH)

/-- From the height `1` on the line is that of `p`. -/
theorem concatLine_of_ge (hseam : ∀ y, p (y, 0) = j (W.outEnd y)) {H : ℝ} (hH : 1 ≤ H)
    (y : N.carrier) : concatLine W j p (H, y) = p (y, H - 1) := by
  rcases hH.eq_or_lt with rfl | hH
  · rw [concatLine_of_le le_rfl, sub_self, hseam]
    rfl
  · exact concatLine_of_gt hH y

/-- Away from a thin collar nothing moves. -/
theorem absorb_of_notMem (hδ : 0 < δ) {w : W.carrier}
    (hw : w ∉ W.outCollar '' {q | halfLineCoord q.1 < 3 * δ / 4}) : absorb W j p δ w = j w := by
  by_cases h : w ∈ range W.outCollar
  · obtain ⟨q, rfl⟩ := h
    have hq : 3 * δ / 4 ≤ halfLineCoord q.1 := not_lt.1 fun hlt => hw ⟨q, hlt, rfl⟩
    rw [absorb_outCollar, topShift_of_le hδ (by linarith),
      concatLine_of_le (by linarith [halfLineCoord_nonneg q.1]), sub_sub_cancel, halfLineMk_coord]
  · rw [absorb, dif_neg h]

/-- The top goes to the top of the cylinder of `p`. -/
theorem absorb_outEnd (hδ : 0 < δ) (y : N.carrier) :
    absorb W j p δ (W.outEnd y) = p (y, 1) := by
  show absorb W j p δ (W.outCollar (halfLineMk 0, y)) = _
  rw [absorb_outCollar, halfLineCoord_mk_of_nonneg le_rfl, sub_zero, topShift_one hδ,
    concatLine_of_gt (by norm_num)]
  norm_num

/-- A point is moved into the cylinder of `p` or stays in the image of `j`. -/
theorem absorb_cases (hδ : 0 < δ) (w : W.carrier) :
    (∃ t ≥ (0 : ℝ), ∃ y, w = W.outCollar (halfLineMk t, y) ∧ 1 < topShift δ (1 - t) ∧
        absorb W j p δ w = p (y, topShift δ (1 - t) - 1)) ∨
      ∃ u, absorb W j p δ w = j u ∧
        ((w ∉ range W.outCollar ∧ u = w) ∨ ∃ t ≥ (0 : ℝ), ∃ y,
          w = W.outCollar (halfLineMk t, y) ∧ topShift δ (1 - t) ≤ 1 ∧
            u = W.outCollar (halfLineMk (1 - topShift δ (1 - t)), y)) := by
  by_cases h : w ∈ range W.outCollar
  · obtain ⟨⟨u, y⟩, rfl⟩ := h
    have hu : halfLineMk (halfLineCoord u) = u := halfLineMk_coord u
    rcases lt_or_ge 1 (topShift δ (1 - halfLineCoord u)) with hH | hH
    · exact Or.inl ⟨_, halfLineCoord_nonneg u, y, by rw [hu], hH,
        (absorb_outCollar _).trans (concatLine_of_gt hH y)⟩
    · exact Or.inr ⟨_, (absorb_outCollar _).trans (concatLine_of_le hH y),
        Or.inr ⟨_, halfLineCoord_nonneg u, y, by rw [hu], hH, rfl⟩⟩
  · exact Or.inr ⟨w, absorb_of_notMem hδ fun h' => h (image_subset_range _ _ h'),
      Or.inl ⟨h, rfl⟩⟩

/-- **The stretched map identifies only what `p` identifies on the top.** -/
theorem absorb_eq_iff (hδ : 0 < δ) (hj : Injective j)
    (hp : ∀ y, ∀ v ∈ Ioc (0 : ℝ) 1, p (y, v) ∉ range j)
    (hpp : ∀ y, ∀ v ∈ Ioc (0 : ℝ) 1, ∀ y', ∀ v' ∈ Ioc (0 : ℝ) 1,
      p (y, v) = p (y', v') → (y, v) = (y', v') ∨ v = 1 ∧ v' = 1)
    (w w' : W.carrier) :
    absorb W j p δ w = absorb W j p δ w' ↔
      w = w' ∨ ∃ y y', w = W.outEnd y ∧ w' = W.outEnd y' ∧ p (y, 1) = p (y', 1) := by
  refine ⟨fun e => ?_, ?_⟩
  swap
  · rintro (rfl | ⟨y, y', rfl, rfl, h⟩)
    · rfl
    · rw [absorb_outEnd hδ, absorb_outEnd hδ, h]
  have hle : ∀ {t : ℝ}, 0 ≤ t → 1 < topShift δ (1 - t) →
      topShift δ (1 - t) - 1 ∈ Ioc (0 : ℝ) 1 := fun ht hH => by
    have h2 := (strictMono_topShift hδ).monotone (show 1 - _ ≤ (1 : ℝ) from sub_le_self _ ht)
    rw [topShift_one hδ] at h2
    exact ⟨sub_pos.2 hH, by linarith⟩
  rcases absorb_cases (j := j) (p := p) hδ w with
    ⟨t, ht, y, rfl, hH, ew⟩ | ⟨u, ew, hu⟩ <;>
    rcases absorb_cases (j := j) (p := p) hδ w' with
      ⟨t', ht', y', rfl, hH', ew'⟩ | ⟨u', ew', hu'⟩ <;> rw [ew, ew'] at e
  · rcases hpp y _ (hle ht hH) y' _ (hle ht' hH') e with h | ⟨h, h'⟩
    · obtain ⟨hy, ht0⟩ := Prod.ext_iff.1 h
      obtain rfl : y = y' := hy
      have := (strictMono_topShift hδ).injective (sub_left_inj.1 ht0)
      obtain rfl : t = t' := by linarith
      exact Or.inl rfl
    · have h0 : ∀ {t : ℝ}, topShift δ (1 - t) - 1 = 1 → t = 0 := fun {t} h => by
        have := (strictMono_topShift hδ).injective
          (show topShift δ (1 - t) = topShift δ 1 by rw [topShift_one hδ]; linarith)
        linarith
      obtain rfl := h0 h
      obtain rfl := h0 h'
      rw [h] at e
      exact Or.inr ⟨y, y', rfl, rfl, e⟩
  · exact absurd ⟨u', e.symm⟩ (hp y _ (hle ht hH))
  · exact absurd ⟨u, e⟩ (hp y' _ (hle ht' hH'))
  · refine Or.inl ?_
    have e' := hj e
    rcases hu with ⟨hw, rfl⟩ | ⟨t, ht, y, rfl, hH, rfl⟩ <;>
      rcases hu' with ⟨hw', rfl⟩ | ⟨t', ht', y', rfl, hH', rfl⟩
    · exact e'
    · exact absurd ⟨_, e'.symm⟩ hw
    · exact absurd ⟨_, e'⟩ hw'
    · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (W.injective_outCollar e')
      have h2 := congrArg halfLineCoord h1
      rw [halfLineCoord_mk_of_nonneg (sub_nonneg.2 hH),
        halfLineCoord_mk_of_nonneg (sub_nonneg.2 hH'), sub_right_inj] at h2
      obtain rfl : t = t' := by linarith [(strictMono_topShift hδ).injective h2]
      rfl

variable [TopologicalSpace Z]

/-- The line is continuous up to the height `2`. -/
theorem continuousOn_concatLine (hj : Continuous j) (hp : ContinuousOn p (univ ×ˢ Icc 0 1))
    (hseam : ∀ y, p (y, 0) = j (W.outEnd y)) :
    ContinuousOn (concatLine W j p) {q | q.1 ≤ 2} := by
  have hA : IsClosed {q : ℝ × N.carrier | q.1 ≤ 1} := isClosed_le continuous_fst continuous_const
  have hB : IsClosed {q : ℝ × N.carrier | 1 ≤ q.1 ∧ q.1 ≤ 2} :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)
  refine (ContinuousOn.union_of_isClosed ?_ ?_ hA hB).mono fun q (hq : q.1 ≤ 2) => ?_
  · exact (hj.comp (W.continuous_outCollar.comp ((continuous_halfLineMk.comp
      (continuous_const.sub continuous_fst)).prodMk continuous_snd))).continuousOn.congr
        fun q hq => concatLine_of_le hq q.2
  · exact (hp.comp (continuous_snd.prodMk (continuous_fst.sub continuous_const)).continuousOn
      fun q (hq : 1 ≤ q.1 ∧ q.1 ≤ 2) =>
        ⟨trivial, sub_nonneg.2 hq.1, show q.1 - 1 ≤ 1 by linarith [hq.2]⟩).congr
        fun q hq => concatLine_of_ge hseam hq.1 q.2
  · rcases le_total q.1 1 with h | h
    exacts [Or.inl h, Or.inr ⟨h, hq⟩]

/-- The stretched map is continuous. -/
theorem continuous_absorb (hδ : 0 < δ) (hj : Continuous j)
    (hp : ContinuousOn p (univ ×ˢ Icc 0 1)) (hseam : ∀ y, p (y, 0) = j (W.outEnd y)) :
    Continuous (absorb W j p δ) := by
  have hO : IsOpen (range W.outCollar) := W.isOpenEmbedding_outCollar.isOpen_range
  have hcl : IsClosed (W.outCollar '' ((halfLineMk '' Icc 0 (3 * δ / 4)) ×ˢ univ)) :=
    (((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
      W.continuous_outCollar).isClosed
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases h : w ∈ range W.outCollar
  · obtain ⟨q, rfl⟩ := h
    refine W.isOpenEmbedding_outCollar.continuousAt_iff.1 ?_
    have hc : Continuous fun q : EuclideanHalfSpace 1 × N.carrier =>
        concatLine W j p (topShift δ (1 - halfLineCoord q.1), q.2) :=
      (continuousOn_concatLine hj hp hseam).comp_continuous
        ((contDiff_shiftUp.continuous.comp
          (continuous_const.sub (continuous_halfLineCoord.comp continuous_fst))).prodMk
            continuous_snd)
        fun q => ((strictMono_topShift hδ).monotone
          (sub_le_self 1 (halfLineCoord_nonneg q.1))).trans_eq (topShift_one hδ)
    exact hc.continuousAt.congr (Eventually.of_forall fun q => (absorb_outCollar q).symm)
  · refine hj.continuousAt.congr ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds
      (fun h' => h (image_subset_range _ _ h') : w ∈ _)] with v hv
    exact (absorb_of_notMem hδ fun ⟨q, hq, e⟩ =>
      hv ⟨q, ⟨⟨_, ⟨halfLineCoord_nonneg _, le_of_lt hq⟩, halfLineMk_coord _⟩, trivial⟩, e⟩).symm

omit [TopologicalSpace Z] in
/-- The stretched map reaches the image of `j` and of the cylinder of `p`. -/
theorem surjective_absorb (hδ : 0 < δ) (hseam : ∀ y, p (y, 0) = j (W.outEnd y))
    (h : ∀ z, z ∈ range j ∨ ∃ y, ∃ v ∈ Icc (0 : ℝ) 1, p (y, v) = z) :
    Surjective (absorb W j p δ) := by
  have hsh : 0 < δ / 2 := by positivity
  have key : ∀ H ≤ (2 : ℝ), ∀ y,
      ∃ w, absorb W j p δ w = concatLine W j p (H, y) := fun H hH y => by
    obtain ⟨s, hs⟩ := surjective_shiftUp (l := 1 - 3 * δ / 4) (w := δ / 2) H
    have hs1 : s ≤ 1 := (strictMono_topShift hδ).le_iff_le.1
      (by rw [topShift_one hδ]; exact hs.le.trans hH)
    refine ⟨W.outCollar (halfLineMk (1 - s), y), ?_⟩
    rw [absorb_outCollar, halfLineCoord_mk_of_nonneg (sub_nonneg.2 hs1), sub_sub_cancel]
    exact congrArg (fun a => concatLine W j p (a, y)) hs
  intro z
  rcases h z with ⟨u, rfl⟩ | ⟨y, v, hv, rfl⟩
  · by_cases hu : u ∈ range W.outCollar
    · obtain ⟨⟨t, y⟩, rfl⟩ := hu
      obtain ⟨w, hw⟩ := key (1 - halfLineCoord t) (by linarith [halfLineCoord_nonneg t]) y
      refine ⟨w, ?_⟩
      rw [hw, concatLine_of_le (by linarith [halfLineCoord_nonneg t]), sub_sub_cancel,
        halfLineMk_coord]
    · exact ⟨u, absorb_of_notMem hδ fun h' => hu (image_subset_range _ _ h')⟩
  · obtain ⟨w, hw⟩ := key (v + 1) (by linarith [hv.2]) y
    exact ⟨w, by rw [hw, concatLine_of_ge hseam (by linarith [hv.1]), add_sub_cancel_right]⟩

end BordismPresentation.ModularFunctor

end
