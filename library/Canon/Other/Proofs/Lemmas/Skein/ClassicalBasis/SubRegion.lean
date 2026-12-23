import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SectionMove

/-!
# Parts of a graph region

A section divides a graph region into the region below it and the region above it, and a region
restricts to a subinterval of its base that leaves out the left end.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.GraphRegion

variable {S : MarkedSurface} {R : GraphRegion S} {g k : ℝ → ℝ} {D : CurveDiagram S}

variable (R) in
/-- The first section runs below the second, at a closing left end with the smaller slope. -/
def Precedes (g k : ℝ → ℝ) : Prop :=
  (∀ u ∈ Ioc R.a R.b, g u < k u) ∧ (R.lo R.a < R.hi R.a → g R.a < k R.a) ∧
    (R.lo R.a = R.hi R.a →
      derivWithin g (Icc R.a R.b) R.a < derivWithin k (Icc R.a R.b) R.a)

lemma IsSection.mem_Icc_bounds (hk : R.IsSection k) {u : ℝ} (hu : u ∈ Icc R.a R.b) :
    k u ∈ Icc (R.lo u) (R.hi u) := by
  rcases eq_or_lt_of_le hu.1 with rfl | h
  · rcases R.left_end with h | ⟨h, -⟩
    · exact Ioo_subset_Icc_self (hk.2.2.1 h)
    · obtain ⟨e, -⟩ := hk.2.2.2 h
      exact ⟨e.ge, (e.trans h).le⟩
  · exact Ioo_subset_Icc_self (hk.2.1 u ⟨h, hu.2⟩)

/-- The part of a region below a section. -/
def below (hk : R.IsSection k) : GraphRegion S where
  coords := R.coords
  a := R.a
  b := R.b
  lo := R.lo
  hi := k
  lt := R.lt
  contDiffOn_lo := R.contDiffOn_lo
  contDiffOn_hi := hk.1
  lo_lt_hi u hu := (hk.2.1 u hu).1
  mem_target u hu v hv := R.mem_target u hu v ⟨hv.1, hv.2.trans (hk.mem_Icc_bounds hu).2⟩
  interior u hu v hv h := R.interior u hu v ⟨hv.1, hv.2.trans (hk.mem_Icc_bounds hu).2⟩ fun e =>
    (h e).trans_le (hk.mem_Icc_bounds (left_mem_Icc.2 R.lt.le)).2
  left_end := by
    rcases R.left_end with h | ⟨h, hm, -, hb⟩
    · exact .inl (hk.2.2.1 h).1
    · obtain ⟨e, hs⟩ := hk.2.2.2 h
      exact .inr ⟨e.symm, hm, hs.1, fun hp σ hσ => hb hp σ ⟨hσ.1, hσ.2.trans hs.2.le⟩⟩

/-- The part of a region above a section. -/
def above (hk : R.IsSection k) : GraphRegion S where
  coords := R.coords
  a := R.a
  b := R.b
  lo := k
  hi := R.hi
  lt := R.lt
  contDiffOn_lo := hk.1
  contDiffOn_hi := R.contDiffOn_hi
  lo_lt_hi u hu := (hk.2.1 u hu).2
  mem_target u hu v hv := R.mem_target u hu v ⟨(hk.mem_Icc_bounds hu).1.trans hv.1, hv.2⟩
  interior u hu v hv h := R.interior u hu v ⟨(hk.mem_Icc_bounds hu).1.trans hv.1, hv.2⟩ fun e =>
    (hk.mem_Icc_bounds (left_mem_Icc.2 R.lt.le)).1.trans_lt (h e)
  left_end := by
    rcases R.left_end with h | ⟨h, hm, -, hb⟩
    · exact .inl (hk.2.2.1 h).2
    · obtain ⟨e, hs⟩ := hk.2.2.2 h
      exact .inr ⟨e.trans h, by rwa [e], hs.2, fun hp σ hσ =>
        by rw [e] at hp ⊢; exact hb hp σ ⟨hs.1.le.trans hσ.1, hσ.2⟩⟩

/-- The part of a region over a subinterval of the base that leaves out the left end. -/
def cut (R : GraphRegion S) {p q : ℝ} (hp : R.a < p) (hpq : p < q) (hq : q ≤ R.b) :
    GraphRegion S where
  coords := R.coords
  a := p
  b := q
  lo := R.lo
  hi := R.hi
  lt := hpq
  contDiffOn_lo := R.contDiffOn_lo.mono (Icc_subset_Icc hp.le hq)
  contDiffOn_hi := R.contDiffOn_hi.mono (Icc_subset_Icc hp.le hq)
  lo_lt_hi u hu := R.lo_lt_hi u ⟨hp.trans hu.1, hu.2.trans hq⟩
  mem_target u hu := R.mem_target u ⟨hp.le.trans hu.1, hu.2.trans hq⟩
  interior u hu v hv _ := R.interior u ⟨hp.le.trans hu.1, hu.2.trans hq⟩ v hv fun e =>
    absurd e (hp.trans_le hu.1).ne'
  left_end := .inl (R.lo_lt_hi p ⟨hp, hpq.le.trans hq⟩)

lemma IsSection.cut (hg : R.IsSection g) {p q : ℝ} (hp : R.a < p) (hpq : p < q)
    (hq : q ≤ R.b) : (R.cut hp hpq hq).IsSection g := by
  have h : ∀ u, p ≤ u → u ≤ q → g u ∈ Ioo (R.lo u) (R.hi u) := fun u h1 h2 =>
    hg.2.1 u ⟨hp.trans_le h1, h2.trans hq⟩
  exact ⟨hg.1.mono (Icc_subset_Icc hp.le hq), fun u hu => h u hu.1.le hu.2,
    fun _ => h p le_rfl hpq.le, fun e => absurd e (R.lo_lt_hi p ⟨hp, hpq.le.trans hq⟩).ne⟩

lemma cut_carrier_subset {p q : ℝ} (hp : R.a < p) (hpq : p < q) (hq : q ≤ R.b) :
    (R.cut hp hpq hq).carrier ⊆ R.carrier :=
  image_mono fun _ hz => ⟨⟨hp.trans hz.1.1, hz.1.2.trans_le hq⟩, hz.2⟩

lemma below_carrier_subset (hk : R.IsSection k) : (R.below hk).carrier ⊆ R.carrier :=
  image_mono fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans (hk.2.1 _ (Ioo_subset_Ioc_self hz.1)).2⟩

lemma above_carrier_subset (hk : R.IsSection k) : (R.above hk).carrier ⊆ R.carrier :=
  image_mono fun _ hz =>
    ⟨hz.1, (hk.2.1 _ (Ioo_subset_Ioc_self hz.1)).1.trans hz.2.1, hz.2.2⟩

lemma Precedes.isSection_below (h : R.Precedes g k) (hg : R.IsSection g) (hk : R.IsSection k) :
    (R.below hk).IsSection g := by
  refine ⟨hg.1, fun u hu => ⟨(hg.2.1 u hu).1, h.1 u hu⟩, fun hop => ?_, fun hcl => ?_⟩
  · rcases R.left_end with ho | ⟨ho, -⟩
    · exact ⟨(hg.2.2.1 ho).1, h.2.1 ho⟩
    · exact absurd (hk.2.2.2 ho).1 (show R.lo R.a < k R.a from hop).ne'
  · rcases R.left_end with ho | ⟨ho, -⟩
    · exact absurd hcl (hk.2.2.1 ho).1.ne
    · exact ⟨(hg.2.2.2 ho).1, (hg.2.2.2 ho).2.1, h.2.2 ho⟩

lemma Precedes.isSection_above (h : R.Precedes g k) (hg : R.IsSection g) (hk : R.IsSection k) :
    (R.above hg).IsSection k := by
  refine ⟨hk.1, fun u hu => ⟨h.1 u hu, (hk.2.1 u hu).2⟩, fun hop => ?_, fun hcl => ?_⟩
  · rcases R.left_end with ho | ⟨ho, -⟩
    · exact ⟨h.2.1 ho, (hk.2.2.1 ho).2⟩
    · exact absurd ((hg.2.2.2 ho).1.trans ho) (show g R.a < R.hi R.a from hop).ne
  · rcases R.left_end with ho | ⟨ho, -⟩
    · exact absurd hcl (hg.2.2.1 ho).2.ne
    · exact ⟨(hk.2.2.2 ho).1.trans (hg.2.2.2 ho).1.symm, h.2.2 ho, (hk.2.2.2 ho).2.2⟩

/-- The points of a diagram with two sections below the upper one. -/
lemma inter_below_carrier (hk : R.IsSection k) (hg : R.IsSection g) (h : R.Precedes g k)
    (hD : D.image ∩ R.carrier = R.graph g ∪ R.graph k) :
    D.image ∩ (R.below hk).carrier = R.graph g := by
  refine subset_antisymm ?_ ?_
  · rintro x ⟨hx, z, hz, rfl⟩
    rcases hD.subset ⟨hx, below_carrier_subset hk ⟨z, hz, rfl⟩⟩ with hh | ⟨u, hu, he⟩
    · exact hh
    · have hzu := R.coords.symm.injOn (R.bandRegion_subset_target (hk.mem_band hu))
        ((R.below hk).bandRegion_subset_target hz) he
      exact absurd hz.2.2 (by simp [below, ← hzu])
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨(hD.symm.subset (.inl ⟨u, hu, rfl⟩)).1,
      ⟨_, ((h.isSection_below hg hk).mem_band hu), rfl⟩⟩

/-- The points of a diagram with two sections above the lower one. -/
lemma inter_above_carrier (hk : R.IsSection k) (hg : R.IsSection g) (h : R.Precedes g k)
    (hD : D.image ∩ R.carrier = R.graph g ∪ R.graph k) :
    D.image ∩ (R.above hg).carrier = R.graph k := by
  refine subset_antisymm ?_ ?_
  · rintro x ⟨hx, z, hz, rfl⟩
    rcases hD.subset ⟨hx, above_carrier_subset hg ⟨z, hz, rfl⟩⟩ with ⟨u, hu, he⟩ | hh
    · have hzu := R.coords.symm.injOn (R.bandRegion_subset_target (hg.mem_band hu))
        ((R.above hg).bandRegion_subset_target hz) he
      exact absurd hz.2.1 (by simp [above, ← hzu])
    · exact hh
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨(hD.symm.subset (.inr ⟨u, hu, rfl⟩)).1,
      ⟨_, ((h.isSection_above hg hk).mem_band hu), rfl⟩⟩

end Canon.MarkedSurface.GraphRegion

end
