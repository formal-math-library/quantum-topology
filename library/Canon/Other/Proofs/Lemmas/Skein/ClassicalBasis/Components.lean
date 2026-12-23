import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Basic
import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Window

/-!
# The curves of a diagram without crossings are determined by its points

The crossings of a diagram depend on its points only. For a diagram without crossings the curves
are the closures of the connected components of its points away from the marked ones, so two such
diagrams with the same points have the same curves up to numbering, and the same value.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {D D' : CurveDiagram S}

/-- A strand of a diagram inside the points of a second one is parallel to a strand of that one. -/
lemma exists_parallel_of_image_subset (h : D.image ⊆ D'.image) {i : Fin D.numCurves} {s : ℝ}
    (hs : s ∈ innerDomain (D.isArc i)) :
    ∃ j, ∃ t ∈ innerDomain (D'.isArc j), D'.curve j t = D.curve i s ∧ ∃ ρ : ℝ,
      curveVelocityWithin S (D.isArc i) (D.curve i) s =
        ρ • curveVelocityWithin S (D'.isArc j) (D'.curve j) t := by
  obtain ⟨k, hk, hk', hek⟩ := exists_unit_translate i hs
  have hcov : IsCoveredNear S (D.curve i) D'.curve (s + k) :=
    isCoveredNear_of_mem (fun u hu => h (apply_mem_image i (D.Icc_subset_paramDomain i hu))) _
  have hv : curveVelocityWithin S true (D.curve i) (s + k) =
      curveVelocityWithin S (D.isArc i) (D.curve i) s := by
    rw [D.curveVelocityWithin_true i hk]
    cases hi : D.isArc i
    · exact D.curveVelocityWithin_add_int hi s k
    · rw [hi] at hs hk'
      have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, hk'.2]
      have h2 : (((-1 : ℤ)) : ℝ) < k := by push_cast; linarith [hs.2, hk'.1]
      rw [Int.cast_lt] at h1 h2
      obtain rfl : k = 0 := by omega
      simp
  obtain ⟨t, j, ht, hx, ρ, hρ⟩ : ∃ t, ∃ j, t ∈ Icc (0 : ℝ) 1 ∧ D'.curve j t = D.curve i (s + k) ∧
      ∃ ρ : ℝ, curveVelocityWithin S true (D.curve i) (s + k) =
        ρ • curveVelocityWithin S true (D'.curve j) t := by
    rcases isForward_or_neg (ε := fun _ => true) D'.isRegularPath (D.isRegularPath i) hk hcov with
      ⟨j, t, ht, r, hx, hr, -⟩ | ⟨j, t, ht, r, hx, hr, -⟩
    · exact ⟨t, j, ht, hx, r, hr⟩
    · exact ⟨t, j, ht, hx, -r, by rw [neg_smul, ← hr, neg_neg]⟩
  have htD := D'.Icc_subset_paramDomain j ht
  have hti : t ∈ innerDomain (D'.isArc j) :=
    (mem_innerDomain_or_eq_endParam htD).resolve_right fun ⟨hj, b, hb⟩ =>
      D.isTransverse.notMem_marked hk' (hx ▸ hb ▸ D'.isTransverse.end_mem_marked hj b)
  exact ⟨j, t, hti, hx.trans hek, ρ, by rw [← hv, hρ, D'.curveVelocityWithin_true j ht]⟩

lemma velocity_eq_of_shift {i : Fin D.numCurves} {s t : ℝ} (hs : s ∈ innerDomain (D.isArc i))
    (ht : t ∈ innerDomain (D.isArc i)) (h : ∃ m : ℤ, t = s + m) :
    curveVelocityWithin S (D.isArc i) (D.curve i) t =
      curveVelocityWithin S (D.isArc i) (D.curve i) s := by
  obtain ⟨m, rfl⟩ := h
  cases hi : D.isArc i
  · exact D.curveVelocityWithin_add_int hi s m
  · rw [hi] at hs ht
    have h1 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
    have h2 : (((-1 : ℤ)) : ℝ) < m := by push_cast; linarith [hs.2, ht.1]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : m = 0 := by omega
    simp

/-- Independent vectors are not multiples of the velocity of one place of a diagram. -/
lemma not_samePlace_of_linearIndependent {v w : EuclideanSpace ℝ (Fin 2)}
    (hli : LinearIndependent ℝ ![v, w]) {k l : Fin D.numCurves} {u z : ℝ}
    (hu : u ∈ innerDomain (D.isArc k)) (hz : z ∈ innerDomain (D.isArc l))
    (hv : ∃ ρ : ℝ, v = ρ • curveVelocityWithin S (D.isArc k) (D.curve k) u)
    (hw : ∃ σ : ℝ, w = σ • curveVelocityWithin S (D.isArc l) (D.curve l) z) :
    ¬(k = l ∧ ∃ m : ℤ, z = u + m) := by
  rintro ⟨rfl, hm⟩
  obtain ⟨ρ, hρ⟩ := hv
  obtain ⟨σ, hσ⟩ := hw
  rw [velocity_eq_of_shift hu hz hm] at hσ
  obtain ⟨hσ0, -⟩ := LinearIndependent.pair_iff.1 hli σ (-ρ)
    (by rw [hρ, hσ, smul_smul, smul_smul, neg_mul, mul_comm σ ρ, neg_smul, add_neg_cancel])
  rw [hσ0, zero_smul] at hσ
  exact hli.ne_zero 1 hσ

lemma crossingPoints_subset_of_image_eq (h : D.image = D'.image) :
    D.crossingPoints ⊆ D'.crossingPoints := by
  rintro x ⟨i, j, s, hs, t, ht, hsx, htx, hne⟩
  obtain ⟨k, u, hu, hux, hρ⟩ := exists_parallel_of_image_subset h.le hs
  obtain ⟨l, w, hw, hwx, hσ⟩ := exists_parallel_of_image_subset h.le ht
  exact ⟨k, l, u, hu, w, hw, hux.trans hsx, hwx.trans htx, not_samePlace_of_linearIndependent
    (D.isTransverse.2.2.2.2.2.1 i j s hs t ht (hsx.trans htx.symm) hne) hu hw hρ hσ⟩

/-- Diagrams with the same points have the same crossings. -/
theorem crossingPoints_eq_of_image_eq (h : D.image = D'.image) :
    D.crossingPoints = D'.crossingPoints :=
  (crossingPoints_subset_of_image_eq h).antisymm (crossingPoints_subset_of_image_eq h.symm)

lemma isCrossingless_iff_of_image_eq (h : D.image = D'.image) :
    D.IsCrossingless ↔ D'.IsCrossingless := by
  rw [← crossingPoints_eq_empty_iff, ← crossingPoints_eq_empty_iff,
    crossingPoints_eq_of_image_eq h]

/-- The points of a curve away from its ends. -/
def innerComponent (D : CurveDiagram S) (i : Fin D.numCurves) : Set S.carrier :=
  D.curve i '' innerDomain (D.isArc i)

lemma innerComponent_eq (i : Fin D.numCurves) :
    D.innerComponent i = D.component i \ S.marked := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨mem_image_of_mem _ (innerDomain_subset _ ht), D.isTransverse.notMem_marked ht⟩
  · rintro ⟨⟨t, ht, rfl⟩, hm⟩
    exact ⟨t, (mem_innerDomain_or_eq_endParam ht).resolve_right fun h =>
      hm ((D.isTransverse.mem_marked_iff ht).2 h), rfl⟩

lemma isPreconnected_innerComponent (i : Fin D.numCurves) :
    IsPreconnected (D.innerComponent i) :=
  (isPreconnected_innerDomain _).image _
    ((D.isTransverse.continuousOn i).mono (innerDomain_subset _))

lemma nonempty_innerComponent (i : Fin D.numCurves) : (D.innerComponent i).Nonempty :=
  ⟨_, mem_image_of_mem _ (show (2⁻¹ : ℝ) ∈ innerDomain (D.isArc i) by
    cases D.isArc i <;> simp [innerDomain]; norm_num)⟩

/-- A curve is the closure of its points away from the ends. -/
lemma closure_innerComponent (i : Fin D.numCurves) :
    closure (D.innerComponent i) = D.component i := by
  refine (closure_minimal (image_mono (innerDomain_subset _))
    (isCompact_component i).isClosed).antisymm ?_
  have hd : paramDomain (D.isArc i) ⊆ closure (innerDomain (D.isArc i)) := by
    cases D.isArc i <;> simp [paramDomain, innerDomain]
  rintro _ ⟨t, ht, rfl⟩
  refine (((D.isTransverse.continuousOn i) t ht).mono (innerDomain_subset _)).mem_closure_image ?_
  exact hd ht

/-- Without crossings the curves meet at marked points only. -/
lemma IsCrossingless.disjoint_innerComponent (hD : D.IsCrossingless) {i j : Fin D.numCurves}
    (h : i ≠ j) : Disjoint (D.innerComponent i) (D.component j) := by
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
  refine h (hD i j s hs t ?_ e.symm).1
  exact (mem_innerDomain_or_eq_endParam ht).resolve_right fun h =>
    D.isTransverse.notMem_marked hs (e ▸ (D.isTransverse.mem_marked_iff ht).2 h)

/-- A connected piece of the points of a diagram which holds no crossing, is closed away from the
marked points and open in them makes up one curve. -/
theorem exists_component_eq_of_disjoint_crossingPoints {K U : Set S.carrier}
    (hX : Disjoint K D.crossingPoints) (hK : IsPreconnected K) (hne : K.Nonempty)
    (hKD : K ⊆ D.image \ S.marked) (hKc : closure K \ S.marked ⊆ K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hDU : D.image ∩ U ⊆ K) : ∃ i, D.component i = closure K ∧ D.innerComponent i = K := by
  suffices h : ∃ i, D.innerComponent i = K by
    obtain ⟨i, rfl⟩ := h
    exact ⟨i, (closure_innerComponent i).symm, rfl⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hKD hx).1
  have hxi : x ∈ D.innerComponent i := (innerComponent_eq i).ge ⟨hi, (hKD hx).2⟩
  refine ⟨i, Subset.antisymm (fun y hy => ?_) fun y hy => ?_⟩
  · -- the curve through `x` does not leave `K`
    have hin : ∀ z ∈ D.innerComponent i, z ∈ U → z ∈ K := fun z hz hzU =>
      hDU ⟨mem_iUnion.2 ⟨i, image_mono (innerDomain_subset _) hz⟩, hzU⟩
    by_contra hyK
    obtain ⟨z, hz, hzU, hzc⟩ := isPreconnected_innerComponent i U (closure K)ᶜ hU
      isClosed_closure.isOpen_compl
      (fun z hz => (em (z ∈ closure K)).imp
        (fun h => hKU (hKc ⟨h, ((innerComponent_eq i).le hz).2⟩)) id)
      ⟨x, hxi, hKU hx⟩ ⟨y, hy, fun h => hyK (hKc ⟨h, ((innerComponent_eq i).le hy).2⟩)⟩
    exact hzc (subset_closure (hin z hz hzU))
  · -- `K` does not leave the curve through `x`
    by_contra hyi
    have hcl : IsClosed (⋃ j ∈ {j | j ≠ i}, D.component j) :=
      (Set.toFinite _).isClosed_biUnion fun j _ => (isCompact_component j).isClosed
    have hdis : K ∩ (D.component i ∩ ⋃ j ∈ {j | j ≠ i}, D.component j) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz.2.2
      obtain ⟨s, hs, hsz⟩ := (innerComponent_eq i).ge ⟨hz.2.1, (hKD hz.1).2⟩
      obtain ⟨t, ht, htz⟩ := (innerComponent_eq j).ge ⟨hzj, (hKD hz.1).2⟩
      exact disjoint_left.1 hX hz.1 ⟨i, j, s, hs, t, ht, hsz, htz, fun h => hj h.1.symm⟩
    have hcov : K ⊆ D.component i ∪ ⋃ j ∈ {j | j ≠ i}, D.component j := fun z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hKD hz).1
      by_cases e : j = i
      · exact .inl (e ▸ hj)
      · exact .inr (mem_iUnion₂.2 ⟨j, e, hj⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hK _ _ (isCompact_component i).isClosed
      hcl hcov hdis with h | h
    · exact hyi ((innerComponent_eq i).ge ⟨h hy, (hKD hy).2⟩)
    · have hx' := hdis.le ⟨hx, hi, h hx⟩
      exact hx'

/-- A connected piece of the points of a diagram without crossings which is closed away from the
marked points and open in them makes up one curve. -/
theorem IsCrossingless.exists_component_eq (hD : D.IsCrossingless) {K U : Set S.carrier}
    (hK : IsPreconnected K) (hne : K.Nonempty) (hKD : K ⊆ D.image \ S.marked)
    (hKc : closure K \ S.marked ⊆ K) (hU : IsOpen U) (hKU : K ⊆ U) (hDU : D.image ∩ U ⊆ K) :
    ∃ i, D.component i = closure K ∧ D.innerComponent i = K :=
  exists_component_eq_of_disjoint_crossingPoints
    (by simp [crossingPoints_eq_empty_iff.2 hD]) hK hne hKD hKc hU hKU hDU

/-- Diagrams without crossings with the same points have the same curves. -/
theorem IsCrossingless.exists_equiv (hD : D.IsCrossingless) (h : D.image = D'.image) :
    ∃ e : Fin D.numCurves ≃ Fin D'.numCurves,
      ∀ i, D'.component (e i) = D.component i ∧ D'.isArc (e i) = D.isArc i := by
  have key : ∀ {D D' : CurveDiagram S}, D.IsCrossingless → D.image = D'.image →
      ∀ i, ∃ j, D'.component j = D.component i ∧ D'.innerComponent j = D.innerComponent i := by
    intro D D' hD h i
    set U := (⋃ j ∈ {j | j ≠ i}, D.component j)ᶜ \ (S.marked : Set S.carrier)
    have hU : IsOpen U :=
      (((Set.toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_component j).isClosed).isOpen_compl).sdiff
        (Set.toFinite (S.marked : Set S.carrier)).isClosed
    rw [← closure_innerComponent i]
    refine ((isCrossingless_iff_of_image_eq h).1 hD).exists_component_eq
      (isPreconnected_innerComponent i) (nonempty_innerComponent i) ?_ ?_ hU ?_ ?_
    · rw [innerComponent_eq, ← h]
      exact sdiff_subset_sdiff_left (subset_iUnion _ i)
    · rw [closure_innerComponent, innerComponent_eq]
    · intro z hz
      refine ⟨fun hc => ?_, ((innerComponent_eq i).le hz).2⟩
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hc
      exact disjoint_left.1 (hD.disjoint_innerComponent (Ne.symm hj)) hz hzj
    · rintro z ⟨hz, hzU⟩
      rw [← h] at hz
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      by_cases e : j = i
      · exact (innerComponent_eq i).ge ⟨e ▸ hj, hzU.2⟩
      · exact absurd (mem_iUnion₂.2 ⟨j, e, hj⟩) hzU.1
  have hD' := (isCrossingless_iff_of_image_eq h).1 hD
  choose f hf hf' using key hD h
  choose g hg hg' using key hD' h.symm
  have inj : ∀ {X : CurveDiagram S}, X.IsCrossingless → Function.Injective X.innerComponent :=
    fun {X} hX a b hab => by
      by_contra hne
      obtain ⟨z, hz⟩ := nonempty_innerComponent (D := X) a
      exact disjoint_left.1 (hX.disjoint_innerComponent hne) hz
        ((innerComponent_eq b).le (hab ▸ hz)).1
  refine ⟨⟨f, g, fun i => inj hD ((hg' _).trans (hf' i)),
    fun j => inj hD' ((hf' _).trans (hg' j))⟩, fun i => ⟨hf i, Bool.eq_iff_iff.2 ?_⟩⟩
  have harc : ∀ (X : CurveDiagram S) (j : Fin X.numCurves),
      X.isArc j = true ↔ (X.component j ∩ (S.marked : Set S.carrier)).Nonempty := fun X j => by
    refine ⟨fun hj => ⟨_, mem_image_of_mem _ (hj ▸ endParam_mem_paramDomain false),
      X.isTransverse.end_mem_marked hj false⟩, ?_⟩
    rintro ⟨_, ⟨t, ht, rfl⟩, hm⟩
    exact ((X.isTransverse.mem_marked_iff ht).1 hm).1
  exact (harc D' _).trans ((hf i) ▸ (harc D i).symm)

/-- The value of a diagram without crossings depends on its points only. -/
theorem IsCrossingless.crossinglessValue_eq (hD : D.IsCrossingless) (h : D.image = D'.image) :
    D.crossinglessValue = D'.crossinglessValue := by
  classical
  obtain ⟨e, he⟩ := hD.exists_equiv h
  have hb : ∀ i k, D'.BoundsDisc (e i) k ↔ D.BoundsDisc i k := fun i k => by
    rw [BoundsDisc, BoundsDisc, (he i).1]
  have ht : ∀ i, D'.IsTrivialLoop (e i) ↔ D.IsTrivialLoop i := fun i => by
    rw [IsTrivialLoop, IsTrivialLoop, (he i).2, hb, hb]
  have hfac : ∏ i, D.curveFactor i = ∏ i, D'.curveFactor i :=
    Fintype.prod_equiv e _ _ fun i => by simp only [curveFactor, hb, (he i).2]
  have himage : ∀ X : CurveDiagram S,
      X.withoutTrivialLoops.image = ⋃ i ∈ {i | ¬X.IsTrivialLoop i}, X.component i := fun X => by
    have hr : range ⇑((Finset.univ.filter fun i => ¬X.IsTrivialLoop i).orderEmbOfFin rfl) =
        {i | ¬X.IsTrivialLoop i} := by rw [Finset.range_orderEmbOfFin]; ext; simp
    rw [← hr, biUnion_range]
    rfl
  rw [crossinglessValue, crossinglessValue, hfac]
  congr 1
  refine Quot.sound (IsIsotopic.of_image_eq ?_)
  rw [himage, himage]
  ext x
  simp only [mem_iUnion, mem_ofPred_eq]
  exact ⟨fun ⟨i, hi, hx⟩ => ⟨e i, fun h => hi ((ht i).1 h), (he i).1.ge hx⟩,
    fun ⟨j, hj, hx⟩ => ⟨e.symm j, fun h => hj (by simpa using (ht _).2 h),
      (he (e.symm j)).1.le (by simpa using hx)⟩⟩

end Canon.MarkedSurface.CurveDiagram

end
