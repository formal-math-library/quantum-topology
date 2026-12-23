/-
The segment lemma: curves with weights little above the short bound cross boundedly.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Three

/-!
# The segment lemma

Let two transverse curves in minimal position, off a multicurve, have weights at most `R σ` for a
weighted family of curves through none of their crossings, where every simple closed curve off
the multicurve in their part of the surface that is homotopic to a loop of weight less than `σ` is
null-homotopic or homotopic to a curve missing the second of them.  Then they cross at most
`2 (2 R + 1) ^ 2` times: the parameters of either curve fall into `2 R + 1` classes by the weight
before them, two parameters of one class have less than `σ / 2` between them, and two classes
share two crossings at most.

## Main results

* `NormalSurfaces.Conjugacy.ncard_inter_le_of_isShortBound`.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {ι κ : Type} [Fintype ι]

/-- The weights of disjoint sets of times add. -/
theorem arcWeight_add_le_of_disjoint {a : ι → SimpleClosedCurve (𝓡 2) F} {w : ι → ℕ} {f : ℝ → F}
    {S T U : Set ℝ} (hdis : Disjoint S T) (hU : S ∪ T ⊆ U) :
    arcWeight a w f S + arcWeight a w f T ≤ arcWeight a w f U := by
  rw [arcWeight, arcWeight, arcWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add, ← encard_union_eq (hdis.mono inter_subset_left inter_subset_left),
    ← union_inter_distrib_right]
  exact mul_le_mul_right (encard_le_encard (inter_subset_inter_left _ hU)) _

/-- The class of a parameter: twice the weight before it, in units of the bound. -/
def weightClass (a : ι → SimpleClosedCurve (𝓡 2) F) (w : ι → ℕ) (f : ℝ → F) (σ : ℕ) (t : ℝ) :
    ℕ :=
  2 * (arcWeight a w f (Ico 0 t)).toNat / σ

/-- The classes are few, are ordered as the parameters, and two parameters of one class have
less than half the bound between them. -/
theorem weightClass_spec {a : ι → SimpleClosedCurve (𝓡 2) F} {w : ι → ℕ} {f : ℝ → F}
    {R σ : ℕ} (hσ : 0 < σ) (hf : arcWeight a w f (Ico 0 1) ≤ (R * σ : ℕ)) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1) :
    weightClass a w f σ t ≤ 2 * R ∧ weightClass a w f σ s ≤ weightClass a w f σ t ∧
      (weightClass a w f σ s = weightClass a w f σ t →
        ∃ n : ℕ, 2 * n < σ ∧ arcWeight a w f (Ioo s t) ≤ n) := by
  have hle : ∀ {S}, S ⊆ Ico (0 : ℝ) 1 →
      ((arcWeight a w f S).toNat : ℕ∞) = arcWeight a w f S := fun {S} hS =>
    ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) ((arcWeight_mono hS).trans hf))
  have hst' : Ico (0 : ℝ) s ⊆ Ico 0 t := Ico_subset_Ico_right hst
  have htI : Ico (0 : ℝ) t ⊆ Ico 0 1 := Ico_subset_Ico_right ht
  have hmono : (arcWeight a w f (Ico 0 s)).toNat ≤ (arcWeight a w f (Ico 0 t)).toNat := by
    rw [← Nat.cast_le (α := ℕ∞), hle (hst'.trans htI), hle htI]
    exact arcWeight_mono hst'
  have hbound : (arcWeight a w f (Ico 0 t)).toNat ≤ R * σ := by
    rw [← Nat.cast_le (α := ℕ∞), hle htI]
    exact (arcWeight_mono htI).trans hf
  refine ⟨Nat.div_le_of_le_mul (by linarith), Nat.div_le_div_right (by omega), fun h => ?_⟩
  refine ⟨(arcWeight a w f (Ioo s t)).toNat, ?_, (hle ((Ioo_subset_Ico_self.trans
    (Ico_subset_Ico hs ht)))).ge⟩
  have hadd := arcWeight_add_le_of_disjoint (a := a) (w := w) (f := f) (S := Ico 0 s) (T := Ioo s t)
    (U := Ico 0 t) (disjoint_left.2 fun u hu hu' => hu.2.not_gt hu'.1)
    (union_subset hst' fun u hu => ⟨hs.trans hu.1.le, hu.2⟩)
  rw [← hle (hst'.trans htI), ← hle htI, ← hle (Ioo_subset_Ico_self.trans (Ico_subset_Ico hs ht)),
    ← Nat.cast_add, Nat.cast_le] at hadd
  unfold weightClass at h
  have h1 := Nat.div_mul_le_self (2 * (arcWeight a w f (Ico 0 s)).toNat) σ
  have h2 := Nat.lt_mul_div_succ (2 * (arcWeight a w f (Ico 0 t)).toNat) hσ
  rw [h] at h1
  rw [mul_comm] at h1
  linarith

/-- A parameter between two of one class is of that class. -/
theorem weightClass_eq_of_mem {a : ι → SimpleClosedCurve (𝓡 2) F} {w : ι → ℕ} {f : ℝ → F}
    {R σ : ℕ} (hσ : 0 < σ) (hf : arcWeight a w f (Ico 0 1) ≤ (R * σ : ℕ)) {l u h : ℝ} {k : ℕ}
    (hl : 0 ≤ l) (hh : h ≤ 1) (hu : u ∈ Icc l h) (el : weightClass a w f σ l = k)
    (eh : weightClass a w f σ h = k) : weightClass a w f σ u = k :=
  le_antisymm (eh ▸ (weightClass_spec hσ hf (hl.trans hu.1) hu.2 hh).2.1)
    (el ▸ (weightClass_spec hσ hf hl hu.1 (hu.2.trans hh)).2.1)

/-- Every common point of two curves is a crossing of parameters in a period. -/
theorem inter_range_subset_image (c d : SimpleClosedCurve (𝓡 2) F) :
    c.range ∩ d.range ⊆ (fun q : ℝ × ℝ => c q.1) ''
      {q | q.1 ∈ Ico (0 : ℝ) 1 ∧ q.2 ∈ Ico (0 : ℝ) 1 ∧ c q.1 = d q.2} := by
  intro z hz
  rw [inter_comm, ← c.image_Ico_inter_preimage d.range 0, zero_add] at hz
  obtain ⟨s, ⟨hs, hsd⟩, rfl⟩ := hz
  obtain ⟨u, hu⟩ := hsd
  refine ⟨(s, Int.fract u), ⟨hs, ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_⟩, rfl⟩
  rw [← hu, Int.fract, show u - (⌊u⌋ : ℝ) = u - ⌊u⌋ * 1 by ring, d.periodic.sub_int_mul_eq]

variable [T2Space F] [CompactSpace F] [ConnectedSpace F] [IsManifold (𝓡 2) ∞ F] [Finite κ]

/-- **The segment lemma.** -/
theorem ncard_inter_le_of_isShortBound (o : ManifoldOrientation (𝓡 2) F)
    {a : ι → SimpleClosedCurve (𝓡 2) F} {w : ι → ℕ} {C : κ → SimpleClosedCurve (𝓡 2) F}
    {c d : SimpleClosedCurve (𝓡 2) F} {R σ : ℕ} (hσ : 0 < σ) (ht : c.IsTransverse d)
    (hd : ∀ z, ¬ LoopHomotopic d.toFun fun _ => z) (hmin : c.IsMinimalWith d)
    (hshort : IsShortBoundOff a w C c d.range σ) (hcC : ∀ j, Disjoint c.range (C j).range)
    (hdC : ∀ j, Disjoint d.range (C j).range)
    (htriple : ∀ i, Disjoint (c.range ∩ d.range) (a i).range)
    (hcw : arcWeight a w c.toFun (Ico 0 1) ≤ (R * σ : ℕ))
    (hdw : arcWeight a w d.toFun (Ico 0 1) ≤ (R * σ : ℕ)) :
    (c.range ∩ d.range).ncard ≤ 2 * (2 * R + 1) ^ 2 := by
  classical
  -- the crossings as pairs of parameters
  set X : Set (ℝ × ℝ) :=
    {q | q.1 ∈ Ico (0 : ℝ) 1 ∧ q.2 ∈ Ico (0 : ℝ) 1 ∧ c q.1 = d q.2} with hX
  have hfin : X.Finite := ((finite_crossings o ht.symm 0 1).prod
    (finite_crossings o ht 0 1)).subset fun q ⟨h1, h2, h3⟩ =>
      ⟨⟨Ico_subset_Icc_self h1, ⟨q.2, h3.symm⟩⟩, Ico_subset_Icc_self h2, ⟨q.1, h3⟩⟩
  have hinjc : ∀ {q r}, q ∈ X → r ∈ X → c q.1 = c r.1 → q.1 = r.1 := fun {q r} hq hr e =>
    c.injOn_Ico 0 (by simpa using hq.1) (by simpa using hr.1) e
  have hinjd : ∀ {q r}, q ∈ X → r ∈ X → q.1 = r.1 → q = r := fun {q r} hq hr e =>
    Prod.ext e (d.injOn_Ico 0 (by simpa using hq.2.1) (by simpa using hr.2.1)
      (hq.2.2.symm.trans ((congrArg c.toFun e).trans hr.2.2)))
  have hinj : ∀ {q r}, q ∈ X → r ∈ X → q.2 = r.2 → q = r := fun {q r} hq hr e =>
    hinjd hq hr (hinjc hq hr (hq.2.2.trans ((congrArg d.toFun e).trans hr.2.2.symm)))
  have hcover : c.range ∩ d.range ⊆ (fun q => c q.1) '' X := inter_range_subset_image c d
  refine (ncard_le_ncard hcover (hfin.image _)).trans ((ncard_image_le hfin).trans ?_)
  set lab : ℝ × ℝ → ℕ × ℕ := fun q =>
    (weightClass a w c.toFun σ q.1, weightClass a w d.toFun σ q.2) with hlab
  rw [ncard_eq_toFinset_card X hfin]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := lab)
    (t := Finset.range (2 * R + 1) ×ˢ Finset.range (2 * R + 1)) (fun q hq => ?_) 2
    fun b _ => ?_).trans (by simp [sq])
  · rw [Finite.mem_toFinset] at hq
    simp only [hlab, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨(weightClass_spec hσ hcw hq.1.1 le_rfl hq.1.2.le).1,
      (weightClass_spec hσ hdw hq.2.1.1 le_rfl hq.2.1.2.le).1⟩
  -- a class has at most two crossings
  set Y := hfin.toFinset.filter fun q => lab q = b with hY
  have hYX : ∀ {q}, q ∈ Y ↔ q ∈ X ∧ lab q = b := by simp [hY]
  by_contra! hcard
  obtain ⟨A, hA, hAmin⟩ := Y.exists_min_image Prod.snd (Finset.card_pos.1 (by omega))
  obtain ⟨B, hB, hBmin⟩ := (Y.erase A).exists_min_image Prod.snd
    (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hA]; omega))
  obtain ⟨T, hT, hTmin⟩ := ((Y.erase A).erase B).exists_min_image Prod.snd (Finset.card_pos.1
    (by rw [Finset.card_erase_of_mem hB, Finset.card_erase_of_mem hA]; omega))
  simp only [Finset.mem_erase] at hB hT
  have hmem : ∀ {q}, q ∈ Y → q.2 ≤ T.2 → q = A ∨ q = B ∨ q = T := by
    intro q hq hle
    by_contra! h
    exact h.2.2 (hinj (hYX.1 hq).1 (hYX.1 hT.2.2).1
      (hle.antisymm (hTmin q (by simp [hq, h.1, h.2.1]))))
  have key : ∀ P Q S, P ∈ Y → Q ∈ Y → S ∈ Y → P.1 < Q.1 → Q.1 < S.1 →
      (∀ q, (q = A ∨ q = B ∨ q = T) → q = P ∨ q = Q ∨ q = S) →
      (∀ q, (q = P ∨ q = Q ∨ q = S) → q = A ∨ q = B ∨ q = T) → False := by
    intro P Q S hP hQ hS hPQ hQS hall hall'
    have hI : ∀ {q}, (q = P ∨ q = Q ∨ q = S) → q.2 ∈ Icc A.2 T.2 := by
      intro q hq
      have hqY : q ∈ Y := by rcases hq with rfl | rfl | rfl <;> assumption
      refine ⟨hAmin q hqY, ?_⟩
      rcases hall' q hq with rfl | rfl | rfl
      exacts [hAmin T hT.2.2, hBmin T (by simp [hT.2.1, hT.2.2]), le_rfl]
    obtain ⟨hPX, hPb⟩ := hYX.1 hP
    obtain ⟨hSX, hSb⟩ := hYX.1 hS
    obtain ⟨hAX, hAb⟩ := hYX.1 hA
    obtain ⟨hTX, hTb⟩ := hYX.1 hT.2.2
    have hAT : A.2 ≤ T.2 := hAmin T hT.2.2
    obtain ⟨n, hn, hcn⟩ := (weightClass_spec hσ hcw hPX.1.1 (hPQ.trans hQS).le
      hSX.1.2.le).2.2 (congrArg Prod.fst (hPb.trans hSb.symm))
    obtain ⟨m, hm, hdm⟩ := (weightClass_spec hσ hdw hAX.2.1.1 hAT
      hTX.2.1.2.le).2.2 (congrArg Prod.snd (hAb.trans hTb.symm))
    have hoff : ∀ {q}, q ∈ Y → ∀ i, c q.1 ∉ (a i).range := fun {q} hq i =>
      disjoint_left.1 (htriple i) ⟨mem_range_self _, (hYX.1 hq).1.2.2 ▸ mem_range_self _⟩
    refine false_of_three_crossings o ht hd hmin hshort hcC hdC hPQ hQS
      (by linarith [hPX.1.1, hSX.1.2]) (by linarith [hAX.2.1.1, hTX.2.1.2])
      (hI (.inl rfl)) (hI (.inr (.inl rfl))) (hI (.inr (.inr rfl)))
      hPX.2.2 (hYX.1 hQ).1.2.2 hSX.2.2 ?_ (fun i => ⟨hoff hP i, hoff hQ i, hoff hS i⟩)
      (lt_of_le_of_lt (add_le_add hcn hdm) (by rw [← Nat.cast_add, Nat.cast_lt]; omega))
    intro x hx y hy e
    have hxX : x ∈ Ico (0 : ℝ) 1 := ⟨hPX.1.1.trans hx.1, hx.2.trans_lt hSX.1.2⟩
    have hyX : y ∈ Ico (0 : ℝ) 1 := ⟨hAX.2.1.1.trans hy.1, hy.2.trans_lt hTX.2.1.2⟩
    have hqb : lab (x, y) = b := Prod.ext
      (weightClass_eq_of_mem hσ hcw hPX.1.1 hSX.1.2.le hx (congrArg Prod.fst hPb)
        (congrArg Prod.fst hSb))
      (weightClass_eq_of_mem hσ hdw hAX.2.1.1 hTX.2.1.2.le hy (congrArg Prod.snd hAb)
        (congrArg Prod.snd hTb))
    rcases hall _ (hmem (q := (x, y)) (hYX.2 ⟨⟨hxX, hyX, e⟩, hqb⟩) hy.2) with h | h | h
    exacts [.inl (Prod.ext_iff.1 h), .inr (.inl (Prod.ext_iff.1 h)),
      .inr (.inr (Prod.ext_iff.1 h))]
  have hne : ∀ {q r}, q ∈ Y → r ∈ Y → q ≠ r → q.1 ≠ r.1 := fun {q r} hq hr h e =>
    h (hinjd (hYX.1 hq).1 (hYX.1 hr).1 e)
  rcases (hne hA hB.2 (Ne.symm hB.1)).lt_or_gt with h₁ | h₁ <;>
    rcases (hne hA hT.2.2 (Ne.symm hT.2.1)).lt_or_gt with h₂ | h₂ <;>
    rcases (hne hB.2 hT.2.2 (Ne.symm hT.1)).lt_or_gt with h₃ | h₃
  · exact key A B T hA hB.2 hT.2.2 h₁ h₃ (fun _ => id) fun _ => id
  · exact key A T B hA hT.2.2 hB.2 h₂ h₃ (fun _ => by tauto) fun _ => by tauto
  · linarith
  · exact key T A B hT.2.2 hA hB.2 h₂ h₁ (fun _ => by tauto) fun _ => by tauto
  · exact key B A T hB.2 hA hT.2.2 h₁ h₂ (fun _ => by tauto) fun _ => by tauto
  · linarith
  · exact key B T A hB.2 hT.2.2 hA h₃ h₂ (fun _ => by tauto) fun _ => by tauto
  · exact key T B A hT.2.2 hB.2 hA h₃ h₁ (fun _ => by tauto) fun _ => by tauto

end NormalSurfaces.Conjugacy

end
