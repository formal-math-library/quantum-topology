import Canon.Other.Proofs.Skein.Marked.Diagram
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Basic

/-!
# Strands of curve diagrams

A direction at a point determines the strand of a diagram through it. Hence *over* is asymmetric
at each point, the marked points met by a diagram are invariant under isotopy, and so is
the presence of strictly ordered ends under homotopy of links.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

lemma endParam_mem_paramDomain (b : Bool) : endParam b ∈ paramDomain true := by
  cases b <;> simp [endParam, paramDomain]

lemma innerDomain_subset (c : Bool) : innerDomain c ⊆ paramDomain c := by
  cases c
  · simp [innerDomain, paramDomain]
  · exact Ioo_subset_Icc_self

/-- A parameter of a curve is interior or is one of the two ends of an arc. -/
lemma mem_innerDomain_or_eq_endParam {c : Bool} {t : ℝ} (ht : t ∈ paramDomain c) :
    t ∈ innerDomain c ∨ (c = true ∧ ∃ b, t = endParam b) := by
  cases c
  · exact .inl trivial
  · rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht.1) with h | h
    · exact .inr ⟨rfl, false, h.symm⟩
    rcases eq_or_lt_of_le (show t ≤ 1 from ht.2) with h' | h'
    · exact .inr ⟨rfl, true, h'⟩
    · exact .inl ⟨h, h'⟩

namespace IsTransverseMulticurve

variable {n : ℕ} {isArc : Fin n → Bool} {curve : Fin n → ℝ → S.carrier}

lemma periodic (h : IsTransverseMulticurve S isArc curve) {i : Fin n} (hi : isArc i = false) :
    Function.Periodic (curve i) 1 := h.1 i hi

lemma contMDiffOn (h : IsTransverseMulticurve S isArc curve) (i : Fin n) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (curve i) (paramDomain (isArc i)) := h.2.1 i

lemma continuousOn (h : IsTransverseMulticurve S isArc curve) (i : Fin n) :
    ContinuousOn (curve i) (paramDomain (isArc i)) := (h.contMDiffOn i).continuousOn

lemma end_mem_marked (h : IsTransverseMulticurve S isArc curve) {i : Fin n}
    (hi : isArc i = true) (b : Bool) : curve i (endParam b) ∈ S.marked := (h.2.2.2.1 i hi b).1

lemma isInteriorPoint (h : IsTransverseMulticurve S isArc curve) {i : Fin n} {t : ℝ}
    (ht : t ∈ innerDomain (isArc i)) : (𝓡∂ 2).IsInteriorPoint (curve i t) :=
  (h.2.2.2.2.1 i t ht).1

lemma notMem_marked (h : IsTransverseMulticurve S isArc curve) {i : Fin n} {t : ℝ}
    (ht : t ∈ innerDomain (isArc i)) : curve i t ∉ S.marked := (h.2.2.2.2.1 i t ht).2

/-- Only the ends of arcs lie at marked points. -/
lemma mem_marked_iff (h : IsTransverseMulticurve S isArc curve) {i : Fin n} {t : ℝ}
    (ht : t ∈ paramDomain (isArc i)) :
    curve i t ∈ S.marked ↔ isArc i = true ∧ ∃ b, t = endParam b := by
  refine ⟨fun hm => ?_, ?_⟩
  · exact (mem_innerDomain_or_eq_endParam ht).resolve_left fun hi => h.notMem_marked hi hm
  · rintro ⟨hi, b, rfl⟩; exact h.end_mem_marked hi b

/-- Two curves of a diagram cannot run along each other. -/
lemma not_eqOn (h : IsTransverseMulticurve S isArc curve) {i j : Fin n} (hij : i ≠ j) {t : ℝ}
    (hi : t ∈ innerDomain (isArc i)) (hj : t ∈ innerDomain (isArc j))
    (hv : curveVelocityWithin S (isArc i) (curve i) t =
      curveVelocityWithin S (isArc j) (curve j) t) : curve i t ≠ curve j t := by
  intro he
  have := h.2.2.2.2.2.1 i j t hi t hj he fun hh => hij hh.1
  rw [hv] at this
  exact absurd (this.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)

end IsTransverseMulticurve

namespace CurveDiagram

variable {D : CurveDiagram S}

lemma mem_image {x : S.carrier} :
    x ∈ D.image ↔ ∃ i, ∃ t ∈ paramDomain (D.isArc i), D.curve i t = x := by
  simp [image, component]

lemma apply_mem_image (i : Fin D.numCurves) {t : ℝ} (ht : t ∈ paramDomain (D.isArc i)) :
    D.curve i t ∈ D.image := mem_image.2 ⟨i, t, ht, rfl⟩

variable (S) in
@[simp] lemma image_empty : (CurveDiagram.empty S).image = ∅ :=
  Set.iUnion_of_empty (ι := Fin 0) _

variable (S) in
@[simp] lemma directions_empty (x : S.carrier) : (CurveDiagram.empty S).directions x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0

/-- The curves of a diagram are compact. -/
lemma isCompact_component (i : Fin D.numCurves) : IsCompact (D.component i) := by
  rcases hi : D.isArc i with _ | _
  · have hc : Continuous (D.curve i) := by
      simpa [hi, paramDomain, continuousOn_univ] using D.isTransverse.continuousOn i
    have he : D.component i = D.curve i '' Icc 0 1 := by
      simp only [component, hi, paramDomain, Bool.cond_false, image_univ]
      rw [← (D.isTransverse.periodic hi).image_Icc one_pos 0, zero_add]
    exact he ▸ isCompact_Icc.image hc
  · have h := D.isTransverse.continuousOn i
    rw [component]
    simp only [hi, paramDomain, Bool.cond_true] at h ⊢
    exact isCompact_Icc.image_of_continuousOn h

lemma isClosed_image : IsClosed D.image :=
  (isCompact_iUnion isCompact_component).isClosed

/-- A direction at a point determines the strand. -/
lemma IsStrandDirection.unique {i j : Fin D.numCurves} {s t : ℝ}
    {u : EuclideanSpace ℝ (Fin 2)} (hu : D.IsStrandDirection i s u)
    (hu' : D.IsStrandDirection j t u) (hs : s ∈ paramDomain (D.isArc i))
    (ht : t ∈ paramDomain (D.isArc j)) (he : D.curve i s = D.curve j t) :
    i = j ∧ (∃ k : ℤ, t = s + k) ∧ (D.isArc i = true → t = s) := by
  suffices key : i = j ∧ ∃ k : ℤ, t = s + k by
    obtain ⟨rfl, k, rfl⟩ := key
    refine ⟨rfl, ⟨k, rfl⟩, fun hi => ?_⟩
    by_contra hk
    obtain ⟨r, hr, hri, hur⟩ := hu
    obtain ⟨r', -, hrj, hur'⟩ := hu'
    rw [hi] at hs ht
    obtain ⟨h0, h1⟩ := hs
    obtain ⟨h2, h3⟩ := ht
    have h4 : (-1 : ℤ) ≤ k ∧ k ≤ 1 := by
      constructor <;> rw [← Int.cast_le (R := ℝ)] <;> push_cast <;> linarith
    obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : Bool, s = endParam a ∧ s + k = endParam b ∧ a ≠ b := by
      obtain ⟨h4, h5⟩ := h4
      interval_cases k
      · exact ⟨true, false, by simp [endParam] at *; linarith, by simp [endParam] at *; linarith,
          by decide⟩
      · simp at hk
      · exact ⟨false, true, by simp [endParam] at *; linarith, by simp [endParam] at *; linarith,
          by decide⟩
    subst ha
    rw [hb] at hur' hrj he
    have hlast := D.isTransverse.2.2.2.2.2.2.2 i i hi hi a b he fun h => hab h.2
    cases a <;> cases b <;> first | exact absurd rfl hab | skip
    all_goals
      simp only [endParam, endVelocity, Bool.cond_true, Bool.cond_false, hi, one_smul,
        forall_const] at hlast hri hrj hur hur'
      refine hlast (-r' / r) (div_pos_iff.2 ?_) ?_
    · exact .inl ⟨neg_pos.2 hrj.2, hri.1⟩
    · rw [smul_smul, mul_neg_one, neg_div, neg_neg, div_eq_inv_mul, mul_smul, ← hur', hur,
        inv_smul_smul₀ hr]
    · exact .inr ⟨neg_lt_zero.2 hrj.1, hri.2⟩
    · rw [neg_smul, one_smul, neg_div, neg_smul, div_eq_inv_mul, mul_smul, ← hur', hur,
        inv_smul_smul₀ hr]
  by_contra hne
  obtain ⟨r, hr, hri, hur⟩ := hu
  obtain ⟨r', hr', hrj, hur'⟩ := hu'
  rcases mem_innerDomain_or_eq_endParam hs with hsi | ⟨hi, a, rfl⟩
  · have hxm := D.isTransverse.notMem_marked hsi
    rcases mem_innerDomain_or_eq_endParam ht with htj | ⟨hj, b, rfl⟩
    · have hli := D.isTransverse.2.2.2.2.2.1 i j s hsi t htj he hne
      have h2 := (LinearIndependent.pair_iff.1 hli) r (-r')
        (by rw [← hur, neg_smul, ← hur', add_neg_cancel])
      exact hr h2.1
    · exact hxm (he ▸ D.isTransverse.end_mem_marked hj b)
  · rcases mem_innerDomain_or_eq_endParam ht with htj | ⟨hj, b, rfl⟩
    · exact D.isTransverse.notMem_marked htj (he ▸ D.isTransverse.end_mem_marked hi a)
    · have hab : ¬(i = j ∧ a = b) := by
        rintro ⟨rfl, rfl⟩; exact hne ⟨rfl, 0, by simp⟩
      have hlast := D.isTransverse.2.2.2.2.2.2.2 i j hi hj a b he hab
      have key : ∀ (c : Bool) (k : Fin D.numCurves) (z : ℝ), D.isArc k = true → z ≠ 0 →
          (endParam c = 0 → 0 < z) ∧ (endParam c = 1 → z < 0) →
          ∃ w : ℝ, 0 < w ∧ z • curveVelocityWithin S true (D.curve k) (endParam c) =
            w • endVelocity S (D.curve k) c := by
        intro c k z _ _ hz
        cases c
        · exact ⟨z, hz.1 rfl, by simp [endVelocity]⟩
        · exact ⟨-z, neg_pos.2 (hz.2 rfl), by simp [endVelocity]⟩
      obtain ⟨w, hw, hwe⟩ := key a i r hi hr (hri hi)
      obtain ⟨w', hw', hwe'⟩ := key b j r' hj hr' (hrj hj)
      rw [hi] at hur
      rw [hj] at hur'
      refine hlast (w⁻¹ * w') (mul_pos (inv_pos.2 hw) hw') ?_
      rw [mul_smul, ← hwe', ← hur', hur, hwe, inv_smul_smul₀ hw.ne']

lemma isotopyStep_of_image_eq {D' : CurveDiagram S} (h : D.image = D'.image) :
    D.IsotopyStep D' :=
  ⟨fun i _ => D.curve i,
    ⟨fun i => (D.isTransverse.contMDiffOn i).comp contMDiff_snd.contMDiffOn fun _ hp => hp.2,
      fun _ => D.isTransverse, fun _ => eqOn_refl _ _⟩, h⟩

lemma IsIsotopic.of_image_eq {D' : CurveDiagram S} (h : D.image = D'.image) :
    D.IsIsotopic D' :=
  .rel _ _ (isotopyStep_of_image_eq h)

/-- In a smooth family the ends of the arcs do not move. -/
lemma IsFamilyFrom.apply_endParam {Φ : Fin D.numCurves → ℝ → ℝ → S.carrier}
    (h : D.IsFamilyFrom Φ) {i : Fin D.numCurves} (hi : D.isArc i = true) (b : Bool) (s : ℝ) :
    Φ i s (endParam b) = D.curve i (endParam b) := by
  have hb := endParam_mem_paramDomain b
  rw [← hi] at hb
  have hc : Continuous fun s => Φ i s (endParam b) :=
    continuousOn_univ.1 ((h.1 i).continuousOn.comp (s := univ)
      (Continuous.prodMk_left (endParam b)).continuousOn fun _ _ => ⟨trivial, hb⟩)
  have hm : ∀ s, Φ i s (endParam b) ∈ (S.marked : Set S.carrier) :=
    fun s => (h.2.1 s).end_mem_marked hi b
  rw [← h.2.2 i hb]
  have hg : Continuous fun s => (⟨_, hm s⟩ : (S.marked : Set S.carrier)) := hc.subtype_mk _
  exact congrArg Subtype.val (PreconnectedSpace.constant inferInstance hg : _ = (⟨_, hm 0⟩ :
    (S.marked : Set S.carrier)))

/-- The marked points met by a diagram are invariant under isotopy. -/
lemma IsIsotopic.image_inter_marked {D D' : CurveDiagram S} (h : D.IsIsotopic D') :
    D.image ∩ S.marked = D'.image ∩ S.marked := by
  induction h with
  | rel D D' hstep =>
    obtain ⟨Φ, hΦ, h1⟩ := hstep
    rw [← h1]
    ext x
    simp only [mem_inter_iff, mem_iUnion, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨hx, hm⟩
      obtain ⟨i, t, ht, rfl⟩ := mem_image.1 hx
      obtain ⟨hi, b, rfl⟩ := (D.isTransverse.mem_marked_iff ht).1 hm
      exact ⟨⟨i, endParam b, ht, hΦ.apply_endParam hi b 1⟩, hm⟩
    · rintro ⟨⟨i, t, ht, rfl⟩, hm⟩
      obtain ⟨hi, b, rfl⟩ := ((hΦ.2.1 1).mem_marked_iff ht).1 hm
      exact ⟨hΦ.apply_endParam hi b 1 ▸ D.apply_mem_image i ht, hm⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end CurveDiagram

namespace Link

variable {L : Link S} {x : S.carrier} {u w z : EuclideanSpace ℝ (Fin 2)}

/-- The height at a direction does not depend on the strand chosen for it. -/
lemma height_eq {i j : Fin L.numCurves} {s t : ℝ} (hu : L.IsStrandDirection i s u)
    (hu' : L.IsStrandDirection j t u) (hs : s ∈ paramDomain (L.isArc i))
    (ht : t ∈ paramDomain (L.isArc j)) (he : L.curve i s = L.curve j t) :
    L.height i s = L.height j t := by
  obtain ⟨rfl, ⟨k, rfl⟩, h⟩ := hu.unique hu' hs ht he
  rcases hi : L.isArc i with _ | _
  · simpa using ((L.periodic_height i hi).int_mul k s).symm
  · rw [h hi]

lemma IsOver.asymm (h : L.IsOver x u w) : ¬L.IsOver x w u := by
  obtain ⟨i, s, hs, j, t, ht, hi, hj, hlt, hu, hw⟩ := h
  rintro ⟨i', s', hs', j', t', ht', hi', hj', hlt', hw', hu'⟩
  rw [height_eq hu hu' hs ht' (hi.trans hj'.symm),
    height_eq hw hw' ht hs' (hj.trans hi'.symm)] at hlt
  exact hlt.asymm hlt'

lemma homotopyStep_of_eq {L' : Link S} (h : L.image = L'.image) (h' : L.IsOver = L'.IsOver) :
    L.HomotopyStep L' :=
  ⟨fun _ => L, fun _ => Equiv.refl _, fun _ _ => rfl,
    fun i => (L.isTransverse.contMDiffOn i).comp contMDiff_snd.contMDiffOn fun _ hp => hp.2,
    fun i => ((L.continuous_height i).comp continuous_snd).continuousOn,
    fun _ _ _ _ _ _ => Iff.rfl, fun _ => eqOn_refl _ _, fun _ => eqOn_refl _ _, h, h'⟩

lemma IsHomotopic.of_eq {L' : Link S} (h : L.image = L'.image) (h' : L.IsOver = L'.IsOver) :
    L.IsHomotopic L' :=
  .rel _ _ (homotopyStep_of_eq h h')

/-- At some marked point one end of the link is strictly over another. -/
def HasStrictEnds (L : Link S) : Prop :=
  ∃ x ∈ S.marked, ∃ u w, L.IsOver x u w

/-- Strictly ordered ends are two ends at one point with different heights. -/
lemma hasStrictEnds_iff : L.HasStrictEnds ↔ ∃ a ∈ L.ends, ∃ b ∈ L.ends,
    L.curve a.1 (endParam a.2) = L.curve b.1 (endParam b.2) ∧
      L.height b.1 (endParam b.2) < L.height a.1 (endParam a.2) := by
  constructor
  · rintro ⟨x, hx, u, w, i, s, hs, j, t, ht, hi, hj, hlt, -, -⟩
    obtain ⟨hia, a, rfl⟩ := (L.isTransverse.mem_marked_iff hs).1 (hi ▸ hx)
    obtain ⟨hjb, b, rfl⟩ := (L.isTransverse.mem_marked_iff ht).1 (hj ▸ hx)
    exact ⟨(i, a), by simpa [CurveDiagram.ends] using hia, (j, b),
      by simpa [CurveDiagram.ends] using hjb, hi.trans hj.symm, hlt⟩
  · rintro ⟨⟨i, a⟩, ha, ⟨j, b⟩, hb, he, hlt⟩
    simp only [CurveDiagram.ends, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hsd : ∀ (k : Fin L.numCurves) (c : Bool), L.isArc k = true →
        L.IsStrandDirection k (endParam c)
          ((bif c then (-1 : ℝ) else 1) •
            curveVelocityWithin S (L.isArc k) (L.curve k) (endParam c)) :=
      fun k c _ => ⟨bif c then (-1 : ℝ) else 1, by cases c <;> norm_num,
        fun _ => by cases c <;> simp [endParam], rfl⟩
    exact ⟨L.curve i (endParam a), L.isTransverse.end_mem_marked ha a, _, _, i, endParam a,
      ha ▸ endParam_mem_paramDomain a, j, endParam b, hb ▸ endParam_mem_paramDomain b, rfl,
      he.symm, hlt, hsd i a ha, hsd j b hb⟩

/-- In a homotopy the ends of the arcs do not move. -/
lemma family_apply_endParam {Φ : ℝ → Link S} {e : ∀ s, Fin L.numCurves ≃ Fin (Φ s).numCurves}
    (hA : ∀ s i, (Φ s).isArc (e s i) = L.isArc i)
    (hc : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ => (Φ p.1).curve (e p.1 i) p.2) (univ ×ˢ paramDomain (L.isArc i)))
    (h0 : ∀ i, EqOn ((Φ 0).curve (e 0 i)) (L.curve i) (paramDomain (L.isArc i)))
    {i : Fin L.numCurves} (hi : L.isArc i = true) (b : Bool) (s : ℝ) :
    (Φ s).curve (e s i) (endParam b) = L.curve i (endParam b) := by
  have hb := endParam_mem_paramDomain b
  rw [← hi] at hb
  have hcont : Continuous fun s => (Φ s).curve (e s i) (endParam b) :=
    continuousOn_univ.1 ((hc i).continuousOn.comp (s := univ)
      (Continuous.prodMk_left (endParam b)).continuousOn fun _ _ => ⟨trivial, hb⟩)
  have hm : ∀ s, (Φ s).curve (e s i) (endParam b) ∈ (S.marked : Set S.carrier) :=
    fun s => (Φ s).isTransverse.end_mem_marked ((hA s i).trans hi) b
  rw [← h0 i hb]
  have hg : Continuous fun s => (⟨_, hm s⟩ : (S.marked : Set S.carrier)) := hcont.subtype_mk _
  exact congrArg Subtype.val (PreconnectedSpace.constant inferInstance hg : _ = (⟨_, hm 0⟩ :
    (S.marked : Set S.carrier)))

/-- Whether some ends at one marked point are strictly ordered does not change in a homotopy. -/
lemma IsHomotopic.hasStrictEnds_iff {L L' : Link S} (h : L.IsHomotopic L') :
    L.HasStrictEnds ↔ L'.HasStrictEnds := by
  induction h with
  | rel L L' hstep =>
    obtain ⟨Φ, e, hA, hc, -, hends, h0, -, -, h1⟩ := hstep
    refine Iff.trans ?_ (show (Φ 1).HasStrictEnds ↔ L'.HasStrictEnds by
      rw [HasStrictEnds, HasStrictEnds, h1])
    rw [Link.hasStrictEnds_iff, Link.hasStrictEnds_iff]
    have hfix := fun (i : Fin L.numCurves) (hi : L.isArc i = true) (b : Bool) =>
      family_apply_endParam hA hc h0 hi b 1
    constructor
    · rintro ⟨a, ha, b, hb, he, hlt⟩
      have ha' : L.isArc a.1 = true := by simpa [CurveDiagram.ends] using ha
      have hb' : L.isArc b.1 = true := by simpa [CurveDiagram.ends] using hb
      exact ⟨(e 1 a.1, a.2), by simp [CurveDiagram.ends, hA, ha'],
        (e 1 b.1, b.2), by simp [CurveDiagram.ends, hA, hb'],
        by rw [hfix _ ha', hfix _ hb', he], (hends 1 b hb a ha he.symm).2 hlt⟩
    · rintro ⟨⟨a', p⟩, ha, ⟨b', q⟩, hb, he, hlt⟩
      obtain ⟨a, rfl⟩ := (e 1).surjective a'
      obtain ⟨b, rfl⟩ := (e 1).surjective b'
      have ha' : L.isArc a = true := by simpa [CurveDiagram.ends, hA] using ha
      have hb' : L.isArc b = true := by simpa [CurveDiagram.ends, hA] using hb
      rw [hfix _ ha', hfix _ hb'] at he
      exact ⟨(a, p), by simp [CurveDiagram.ends, ha'], (b, q), by simp [CurveDiagram.ends, hb'],
        he, (hends 1 (b, q) (by simp [CurveDiagram.ends, hb']) (a, p)
          (by simp [CurveDiagram.ends, ha']) he.symm).1 hlt⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The marked points met by a link are invariant under homotopy. -/
lemma IsHomotopic.image_inter_marked {L L' : Link S} (h : L.IsHomotopic L') :
    L.image ∩ S.marked = L'.image ∩ S.marked := by
  induction h with
  | rel L L' hstep =>
    obtain ⟨Φ, e, hA, hc, -, -, h0, -, h1, -⟩ := hstep
    rw [← h1]
    ext x
    constructor
    · rintro ⟨hx, hm⟩
      obtain ⟨i, t, ht, rfl⟩ := CurveDiagram.mem_image.1 hx
      obtain ⟨hi, b, rfl⟩ := (L.isTransverse.mem_marked_iff ht).1 hm
      refine ⟨?_, hm⟩
      rw [← family_apply_endParam hA hc h0 hi b 1]
      exact (Φ 1).apply_mem_image _ (by rw [hA, hi]; exact endParam_mem_paramDomain b)
    · rintro ⟨hx, hm⟩
      obtain ⟨i', t, ht, rfl⟩ := CurveDiagram.mem_image.1 hx
      obtain ⟨i, rfl⟩ := (e 1).surjective i'
      obtain ⟨hi, b, rfl⟩ := ((Φ 1).isTransverse.mem_marked_iff ht).1 hm
      rw [hA] at hi
      refine ⟨?_, hm⟩
      rw [family_apply_endParam hA hc h0 hi b 1]
      exact L.apply_mem_image i (by rw [hi]; exact endParam_mem_paramDomain b)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Link

end Canon.MarkedSurface
