import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxGood
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CurveGraph
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SectionLemmas

/-!
# Controlled curves that differ in one window

In a box the piece of controlled curves over an interval of parameters is the graph of a section
over the interval of its first coordinates. So two systems of controlled curves that differ in one
window only differ by a graph move, once the ends of the interval are chosen off the second
diagram.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace GraphRegion

variable (R : GraphRegion S) {a' b' : ℝ} (h : a' < b') (ha : R.a ≤ a') (hb : b' ≤ R.b)

include h ha hb in
lemma derivWithin_restrict {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc R.a R.b)) (e : a' = R.a) :
    derivWithin f (Icc a' b') a' = derivWithin f (Icc R.a R.b) R.a := by
  subst e
  exact derivWithin_subset (Icc_subset_Icc le_rfl hb) (uniqueDiffOn_Icc h _ (left_mem_Icc.2 h.le))
    (hf.differentiableOn (by simp) _ (left_mem_Icc.2 R.lt.le))

/-- The region over a shorter interval. -/
def restrictInterval : GraphRegion S where
  coords := R.coords
  a := a'
  b := b'
  lo := R.lo
  hi := R.hi
  lt := h
  contDiffOn_lo := R.contDiffOn_lo.mono (Icc_subset_Icc ha hb)
  contDiffOn_hi := R.contDiffOn_hi.mono (Icc_subset_Icc ha hb)
  lo_lt_hi u hu := R.lo_lt_hi u ⟨ha.trans_lt hu.1, hu.2.trans hb⟩
  mem_target u hu := R.mem_target u (Icc_subset_Icc ha hb hu)
  interior u hu v hv hc := R.interior u (Icc_subset_Icc ha hb hu) v hv fun e => by
    obtain rfl : a' = R.a := le_antisymm (hu.1.trans e.le) ha
    exact hc e
  left_end := by
    rcases ha.eq_or_lt with e | e
    · rw [derivWithin_restrict R h ha hb R.contDiffOn_lo e.symm,
        derivWithin_restrict R h ha hb R.contDiffOn_hi e.symm, ← e]
      exact R.left_end
    · exact .inl (R.lo_lt_hi a' ⟨e, h.le.trans hb⟩)

lemma restrictInterval_carrier_subset : (R.restrictInterval h ha hb).carrier ⊆ R.carrier :=
  image_mono fun _ hz => ⟨Ioo_subset_Ioo ha hb hz.1, hz.2⟩

/-- A section restricts to the region over a shorter interval. -/
lemma IsSection.restrictInterval {g : ℝ → ℝ} (hg : R.IsSection g) :
    (R.restrictInterval h ha hb).IsSection g := by
  refine ⟨hg.1.mono (Icc_subset_Icc ha hb), fun u hu => hg.2.1 u ⟨ha.trans_lt hu.1, hu.2.trans hb⟩,
    fun hlt => ?_, fun hcl => ?_⟩
  · rcases ha.eq_or_lt with e | e
    · change R.lo a' < R.hi a' at hlt
      change g a' ∈ Ioo (R.lo a') (R.hi a')
      rw [← e] at hlt ⊢
      exact hg.2.2.1 hlt
    · exact hg.2.1 a' ⟨e, h.le.trans hb⟩
  · change R.lo a' = R.hi a' at hcl
    obtain rfl : a' = R.a := ha.eq_or_lt.elim Eq.symm fun e =>
      absurd hcl (R.lo_lt_hi a' ⟨e, h.le.trans hb⟩).ne
    change g R.a = R.lo R.a ∧ derivWithin g (Icc R.a b') R.a ∈
      Ioo (derivWithin R.lo (Icc R.a b') R.a) (derivWithin R.hi (Icc R.a b') R.a)
    rw [derivWithin_restrict R h ha hb hg.1 rfl, derivWithin_restrict R h ha hb R.contDiffOn_lo rfl,
      derivWithin_restrict R h ha hb R.contDiffOn_hi rfl]
    exact hg.2.2.2 hcl

end GraphRegion

namespace CurveDiagram.BoxSystem.IsControlled

variable {A B : CurveDiagram S} {W : BoxSystem A B} {c : Fin B.numCurves → ℝ → S.carrier}
  (hc : W.IsControlled c)

include hc

/-- Between two parameters of the domain of a box the first coordinate runs between their two
values. -/
lemma image_Icc_point {x : B.ends ⊕ Fin W.numInner} {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (hsub : Icc s₀ s₁ ⊆ (W.box x).domain) :
    (fun s => (W.box x).point c s 0) '' Icc s₀ s₁ =
      uIcc ((W.box x).point c s₀ 0) ((W.box x).point c s₁ 0) := by
  obtain ⟨σ, hσ, hpos⟩ := (W.box x).exists_sign hc.shaped (W.uniqueDiffOn_domain x) (hc.source x)
    (hc.velocity_ne x)
  have hmono := ((W.box x).strictMonoOn_point hc.shaped (hc.source x) hpos).monotoneOn
  have hcont : ContinuousOn (fun s => (W.box x).point c s 0) (uIcc s₀ s₁) := by
    rw [uIcc_of_le hs]
    exact (GraphRegion.continuous_apply 0).comp_continuousOn
      (((W.box x).continuousOn_point hc.shaped (hc.source x)).mono hsub)
  refine Subset.antisymm ?_ ((intermediate_value_uIcc hcont).trans_eq (by rw [uIcc_of_le hs]))
  rintro _ ⟨s, hs', rfl⟩
  have h0 := hmono (hsub (left_mem_Icc.2 hs)) (hsub hs') hs'.1
  have h1 := hmono (hsub hs') (hsub (right_mem_Icc.2 hs)) hs'.2
  rcases hσ with rfl | rfl
  · simp only [one_mul] at h0 h1
    exact Icc_subset_uIcc ⟨h0, h1⟩
  · simp only [neg_one_mul, neg_le_neg_iff] at h0 h1
    exact Icc_subset_uIcc' ⟨h1, h0⟩

/-- The piece of the curve over an interval of parameters is the graph of a section over the
interval of its first coordinates. -/
lemma exists_section (x : B.ends ⊕ Fin W.numInner) {s₀ s₁ a' b' : ℝ} (hs : s₀ < s₁)
    (hsub : Icc s₀ s₁ ⊆ (W.box x).domain) (h : a' < b') (ha : (W.box x).region.a ≤ a')
    (hb : b' ≤ (W.box x).region.b)
    (hrange : uIcc ((W.box x).point c s₀ 0) ((W.box x).point c s₁ 0) = Icc a' b')
    (hpt : ∀ s ∈ Icc s₀ s₁, c (W.box x).curve s ∈ (W.box x).region.carrier ∨
      (W.box x).region.lo (W.box x).region.a = (W.box x).region.hi (W.box x).region.a ∧
        (W.box x).point c s = planePoint (W.box x).region.a
          ((W.box x).region.lo (W.box x).region.a) ∧
        (W.box x).velocity c s 1 / (W.box x).velocity c s 0 ∈
          Ioo (derivWithin (W.box x).region.lo (Icc (W.box x).region.a (W.box x).region.b)
              (W.box x).region.a)
            (derivWithin (W.box x).region.hi (Icc (W.box x).region.a (W.box x).region.b)
              (W.box x).region.a)) :
    ∃ g : ℝ → ℝ, ((W.box x).region.restrictInterval h ha hb).IsSection g ∧
      (∀ s ∈ Icc s₀ s₁, g ((W.box x).point c s 0) = (W.box x).point c s 1) ∧
      hc.diagram.image ∩ ((W.box x).region.restrictInterval h ha hb).carrier =
        ((W.box x).region.restrictInterval h ha hb).graph g := by
  set X := W.box x
  set R := X.region
  have hd : ∀ s ∈ Icc s₀ s₁, derivWithin (X.point c) (Icc s₀ s₁) s = X.velocity c s := fun s h' =>
    ((X.hasDerivWithinAt_point hc.shaped (hsub h') (hc.source x s (hsub h'))).mono
      hsub).derivWithin (uniqueDiffOn_Icc hs s h')
  obtain ⟨-, -, -, g, hg, hgt⟩ := exists_graph_of_derivWithin_ne hs
    ((X.contDiffOn_point hc.shaped (hc.source x)).mono hsub)
    fun s h' => hd s h' ▸ hc.velocity_ne x s (hsub h')
  rw [hc.image_Icc_point hs.le hsub, hrange] at hg hgt
  have hex : ∀ u ∈ Icc a' b', ∃ s ∈ Icc s₀ s₁, X.point c s 0 = u := fun u hu => by
    rw [← hrange, ← hc.image_Icc_point hs.le hsub] at hu
    exact hu
  have hpt' : ∀ s ∈ Icc s₀ s₁, R.a < X.point c s 0 →
      c X.curve s ∈ R.carrier ∧ g (X.point c s 0) ∈
        Ioo (R.lo (X.point c s 0)) (R.hi (X.point c s 0)) := fun s h' hlt => by
    have := (hpt s h').resolve_right fun ⟨_, e, _⟩ => hlt.ne' (by rw [e]; rfl)
    refine ⟨this, ?_⟩
    rw [GraphRegion.carrier_eq] at this
    exact (hgt s h').1 ▸ this.2.2
  have hsec : (R.restrictInterval h ha hb).IsSection g := by
    refine ⟨hg, fun u hu => ?_, fun hlt => ?_, fun hcl => ?_⟩
    · obtain ⟨s, h', rfl⟩ := hex u (Ioc_subset_Icc_self hu)
      exact (hpt' s h' (ha.trans_lt hu.1)).2
    · obtain ⟨s, h', e⟩ := hex a' (left_mem_Icc.2 h.le)
      change R.lo a' < R.hi a' at hlt
      change g a' ∈ Ioo (R.lo a') (R.hi a')
      rcases hpt s h' with hcar | ⟨hcl, hv, -⟩
      · rw [GraphRegion.carrier_eq] at hcar
        exact e ▸ (hgt s h').1 ▸ hcar.2.2
      · rw [hv, planePoint_apply_zero] at e
        exact absurd (e ▸ hlt) hcl.not_lt
    · change R.lo a' = R.hi a' at hcl
      obtain rfl : a' = R.a := ha.eq_or_lt.elim Eq.symm fun e =>
        absurd hcl (R.lo_lt_hi a' ⟨e, h.le.trans hb⟩).ne
      obtain ⟨s, h', e⟩ := hex R.a (left_mem_Icc.2 h.le)
      obtain ⟨-, hv, hslope⟩ := (hpt s h').resolve_left fun hcar => by
        rw [GraphRegion.carrier_eq] at hcar
        exact hcar.2.1.1.ne' e
      obtain ⟨e1, e2⟩ := hgt s h'
      rw [hd s h', e] at e2
      change g R.a = R.lo R.a ∧ derivWithin g (Icc R.a b') R.a ∈
        Ioo (derivWithin R.lo (Icc R.a b') R.a) (derivWithin R.hi (Icc R.a b') R.a)
      refine ⟨by rw [← e, e1, hv, planePoint_apply_one, planePoint_apply_zero], ?_⟩
      rw [R.derivWithin_restrict h ha hb R.contDiffOn_lo rfl,
        R.derivWithin_restrict h ha hb R.contDiffOn_hi rfl]
      rwa [e2, mul_div_cancel_right₀ _ (hc.velocity_ne x s (hsub h'))] at hslope
  refine ⟨g, hsec, fun s h' => (hgt s h').1, ?_⟩
  ext p
  constructor
  · rintro ⟨hp, hcar⟩
    obtain ⟨s, ⟨hsd, -⟩, rfl⟩ := (hc.image_inter_carrier x).subset
      ⟨hp, R.restrictInterval_carrier_subset h ha hb hcar⟩
    rw [GraphRegion.carrier_eq] at hcar
    obtain ⟨s', h', e⟩ := hex _ (Ioo_subset_Icc_self hcar.2.1)
    obtain rfl : s' = s := X.injOn_point hc.shaped (W.uniqueDiffOn_domain x) (hc.source x)
      (hc.velocity_ne x) (hsub h') hsd e
    refine ⟨X.point c s' 0, hcar.2.1, ?_⟩
    change R.coords.invFun (planePoint (X.point c s' 0) (g (X.point c s' 0))) = c X.curve s'
    rw [(hgt s' h').1, GraphRegion.planePoint_eta]
    exact R.coords.left_inv hcar.1
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨s, h', rfl⟩ := hex u (Ioo_subset_Icc_self hu)
    change R.coords.invFun (planePoint (X.point c s 0) (g (X.point c s 0))) ∈ _
    refine ⟨?_, ⟨_, hsec.mem_band hu, rfl⟩⟩
    rw [(hgt s h').1, GraphRegion.planePoint_eta]
    exact mem_image.2 ⟨X.curve, s, (hsub h').2,
      (R.coords.left_inv (hc.source x s (hsub h'))).symm⟩

/-- In an interval of inner parameters no longer than a period a parameter can be chosen whose
point is off a diagram in general position. -/
lemma exists_notMem_image (hgp : A.IsInGeneralPosition hc.diagram) {i : Fin B.numCurves} {u v : ℝ}
    (huv : u < v) (hlen : v ≤ u + 1) (hin : Ioo u v ⊆ innerDomain (B.isArc i)) :
    ∃ t ∈ Ioo u v, c i t ∉ A.image := by
  by_contra! hall
  have hfin : ((c i) '' Ioo u v).Finite := hgp.union.finite_crossingPoints.subset <| by
    rintro _ ⟨t, ht, rfl⟩
    rw [hgp.crossingPoints_union]
    exact .inr ⟨⟨hall t ht, mem_image.2 ⟨i, t, innerDomain_subset _ (hin ht), rfl⟩⟩,
      (hc.interior (hin ht)).2⟩
  refine (Ioo_infinite huv) (hfin.of_finite_image fun s hs t ht e => ?_)
  obtain ⟨-, k, -, rfl⟩ := hc.same_place (hin hs) (hin ht) e
  have h1 : (k : ℝ) < 1 := by linarith [ht.2, hs.1]
  have h2 : (-1 : ℝ) < k := by linarith [ht.1, hs.2]
  obtain rfl : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  simp

end CurveDiagram.BoxSystem.IsControlled

namespace CurveDiagram.BoxSystem

variable {A B : CurveDiagram S} {W : BoxSystem A B}

/-- Controlled curves in general position with a diagram without crossings that differ in one
window only differ by a graph move. -/
theorem isGraphMove_of_window (hA : A.IsCrossingless)
    {c c'' : Fin B.numCurves → ℝ → S.carrier} (h : W.IsControlled c) (h'' : W.IsControlled c'')
    (hgp : A.IsInGeneralPosition h.diagram)
    (x : B.ends ⊕ Fin W.numInner) {i : Fin B.numCurves} (hx : (W.box x).curve = i) {l : ℤ}
    (hl : IsShift (B.isArc i) l) {p q d : ℝ} (hd : 0 < d) (hpq : p < q) (hp : p < 1) (hq : 0 < q)
    (hlen : q - p + 2 * d < 1)
    (hdom : ∀ t ∈ Icc (p - d) (q + d) ∩ paramDomain (B.isArc i),
      t + l ∈ Ioo (W.box x).left (W.box x).right ∧ (t ∈ innerDomain (B.isArc i) →
        c i (t + l) ∈ (W.box x).region.carrier ∧ c'' i (t + l) ∈ (W.box x).region.carrier))
    (heq : ∀ j, ∀ t ∈ paramDomain (B.isArc j),
      (j = i → ∀ k : ℤ, IsShift (B.isArc i) k → t + k ∉ Icc p q) → c j t = c'' j t) :
    A.IsGraphMove h.diagram h''.diagram := by
  subst hx
  set X := W.box x
  set R := X.region
  set P := paramDomain (B.isArc X.curve)
  have hoff : ∀ t : ℝ, t ∈ Ioo (p - d) p ∪ Ioo q (q + d) → ∀ k : ℤ, t + k ∉ Icc p q := by
    intro t ht k hk
    rcases lt_trichotomy k 0 with h0 | rfl | h0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      rcases ht with ht | ht <;> linarith [ht.1, ht.2, hk.1, hk.2]
    · rcases ht with ht | ht <;> simp at hk <;> linarith [ht.1, ht.2, hk.1, hk.2]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h0
      rcases ht with ht | ht <;> linarith [ht.1, ht.2, hk.1, hk.2]
  -- the two ends of the interval
  obtain ⟨t₀, ht₀, hcase₀⟩ : ∃ t₀ ∈ Icc (p - d) q ∩ P,
      (B.isArc X.curve = true ∧ t₀ = endParam false ∧ t₀ < q) ∨
        t₀ ∈ Ioo (p - d) p ∧ t₀ ∈ innerDomain (B.isArc X.curve) ∧ c X.curve t₀ ∉ A.image := by
    by_cases he : B.isArc X.curve = true ∧ p - d / 2 ≤ 0
    · exact ⟨0, ⟨⟨by linarith [he.2], hq.le⟩, by simp [P, he.1, paramDomain]⟩,
        .inl ⟨he.1, rfl, hq⟩⟩
    have hin : Ioo (p - d / 2) p ⊆ innerDomain (B.isArc X.curve) := fun t ht => by
      cases hi : B.isArc X.curve
      · trivial
      · rw [not_and, not_le] at he
        exact ⟨by linarith [he hi, ht.1], by linarith [ht.2]⟩
    obtain ⟨t, ht, hn⟩ := h.exists_notMem_image hgp (u := p - d / 2) (v := p) (by linarith)
      (by linarith) hin
    exact ⟨t, ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, innerDomain_subset _ (hin ht)⟩,
      .inr ⟨⟨by linarith [ht.1], ht.2⟩, hin ht, hn⟩⟩
  obtain ⟨t₁, ht₁, hcase₁⟩ : ∃ t₁ ∈ Icc p (q + d) ∩ P,
      (B.isArc X.curve = true ∧ t₁ = endParam true ∧ p < t₁) ∨
        t₁ ∈ Ioo q (q + d) ∧ t₁ ∈ innerDomain (B.isArc X.curve) ∧ c X.curve t₁ ∉ A.image := by
    by_cases he : B.isArc X.curve = true ∧ 1 ≤ q + d / 2
    · exact ⟨1, ⟨⟨hp.le, by linarith [he.2]⟩, by simp [P, he.1, paramDomain]⟩,
        .inl ⟨he.1, rfl, hp⟩⟩
    have hin : Ioo q (q + d / 2) ⊆ innerDomain (B.isArc X.curve) := fun t ht => by
      cases hi : B.isArc X.curve
      · trivial
      · rw [not_and, not_le] at he
        exact ⟨by linarith [ht.1], by linarith [he hi, ht.2]⟩
    obtain ⟨t, ht, hn⟩ := h.exists_notMem_image hgp (u := q) (v := q + d / 2) (by linarith)
      (by linarith) hin
    exact ⟨t, ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, innerDomain_subset _ (hin ht)⟩,
      .inr ⟨⟨ht.1, by linarith [ht.2]⟩, hin ht, hn⟩⟩
  have ht₀₁ : t₀ < t₁ := by
    rcases hcase₀ with ⟨ha, rfl, h0⟩ | ⟨h0, -⟩ <;> rcases hcase₁ with ⟨-, rfl, h1⟩ | ⟨h1, -⟩
    · simp [endParam]
    · linarith [h1.1]
    · linarith [h0.2]
    · linarith [h0.2, h1.1]
  have hJ : ∀ s ∈ Icc (t₀ + l : ℝ) (t₁ + l), s - l ∈ Icc (p - d) (q + d) ∩ P := fun s hs =>
    ⟨⟨by linarith [ht₀.1.1, hs.1], by linarith [ht₁.1.2, hs.2]⟩,
      (convex_paramDomain _).ordConnected.out ht₀.2 ht₁.2
        ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hmem : ∀ s ∈ Icc (t₀ + l : ℝ) (t₁ + l),
      s ∈ Ioo X.left X.right ∧ s ∈ X.domain := fun s hs => by
    obtain ⟨h1, h2⟩ := hJ s hs
    have h3 := (hdom _ ⟨h1, h2⟩).1
    rw [sub_add_cancel] at h3
    have h4 := add_mem_paramDomain hl h2
    rw [sub_add_cancel] at h4
    exact ⟨h3, Ioo_subset_Icc_self h3, h4⟩
  -- the points over the interval
  have hpts : ∀ f, W.IsControlled f →
      (∀ t ∈ Icc (p - d) (q + d) ∩ P, t ∈ innerDomain (B.isArc X.curve) →
        f X.curve (t + l) ∈ R.carrier) →
      ∀ s ∈ Icc (t₀ + l : ℝ) (t₁ + l), f X.curve s ∈ R.carrier ∨
        R.lo R.a = R.hi R.a ∧ X.point f s = planePoint R.a (R.lo R.a) ∧
          X.velocity f s 1 / X.velocity f s 0 ∈
            Ioo (derivWithin R.lo (Icc R.a R.b) R.a) (derivWithin R.hi (Icc R.a R.b) R.a) := by
    intro f hf hcar s hs
    rcases mem_innerDomain_or_eq_endParam (hJ s hs).2 with hi | ⟨hi, β, hβ⟩
    · exact .inl (by simpa using hcar _ (hJ s hs) hi)
    right
    rw [hl hi, Int.cast_zero, sub_zero] at hβ
    subst hβ
    have hxe := W.eq_endBox hi rfl (hmem _ hs).1
    set e : B.ends := ⟨(X.curve, β), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    have hX : X = W.endBox e := congrArg W.box hxe
    have hA' := W.endBox_isAtEnd e
    rw [← hX] at hA'
    have hv : f X.curve (endParam β) = R.vertex := (hf.end_eq _ e.2).trans hA'.vertex_eq
    have h2 := (hf.end_slope e).2
    rw [← hX] at h2
    refine ⟨hA'.closes, by rw [Box.point, hv]; exact hA'.apply_vertex, ?_⟩
    have hvel : ∀ m, R.coords.differential R.vertex (endVelocity S (f X.curve) β) m =
        (bif β then -1 else 1) * X.velocity f (endParam β) m := fun m => by
      rw [Box.velocity, hv, hi, endVelocity, map_smul]
      rfl
    simp only [R, e, hvel] at h2
    rwa [mul_div_mul_left _ _ (by cases β <;> simp)] at h2
  have hfree : ∀ t ∈ Ioo (p - d) p ∪ Ioo q (q + d), t ∈ P →
      c X.curve (t + l) = c'' X.curve (t + l) := fun t ht hP => by
    rw [h.shaped.apply_add hl, h''.shaped.apply_add hl]
    exact heq _ t hP fun _ k _ => hoff t ht k
  have hendeq : ∀ t, t = t₀ ∨ t = t₁ → c X.curve (t + l) = c'' X.curve (t + l) := by
    have hend : ∀ β, B.isArc X.curve = true →
        c X.curve (endParam β + l) = c'' X.curve (endParam β + l) := fun β hi => by
      have he : (X.curve, β) ∈ B.ends := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      rw [hl hi, Int.cast_zero, add_zero, h.end_eq _ he, h''.end_eq _ he]
    rintro t (rfl | rfl)
    · rcases hcase₀ with ⟨hi, rfl, -⟩ | ⟨h0, -⟩
      exacts [hend _ hi, hfree _ (.inl h0) ht₀.2]
    · rcases hcase₁ with ⟨hi, rfl, -⟩ | ⟨h1, -⟩
      exacts [hend _ hi, hfree _ (.inr h1) ht₁.2]
  have hs₀₁ : (t₀ + l : ℝ) < t₁ + l := by linarith
  have hm₀ := hmem _ (left_mem_Icc.2 hs₀₁.le)
  have hm₁ := hmem _ (right_mem_Icc.2 hs₀₁.le)
  set u₀ := X.point c (t₀ + l) 0
  set u₁ := X.point c (t₁ + l) 0
  have hne : u₀ ≠ u₁ := fun e => hs₀₁.ne
    (X.injOn_point h.shaped (W.uniqueDiffOn_domain x) (h.source x) (h.velocity_ne x) hm₀.2 hm₁.2 e)
  have hhpt := hpts c h fun t ht hi => ((hdom t ht).2 hi).1
  have hhpt'' := hpts c'' h'' fun t ht hi => ((hdom t ht).2 hi).2
  have hub : ∀ s ∈ Icc (t₀ + l : ℝ) (t₁ + l), X.point c s 0 ∈ Icc R.a R.b := fun s hs => by
    rcases hhpt s hs with hcar | ⟨-, e, -⟩
    · rw [GraphRegion.carrier_eq] at hcar
      exact Ioo_subset_Icc_self hcar.2.1
    · rw [e, planePoint_apply_zero]
      exact left_mem_Icc.2 R.lt.le
  have ha : R.a ≤ min u₀ u₁ :=
    le_min (hub _ (left_mem_Icc.2 hs₀₁.le)).1 (hub _ (right_mem_Icc.2 hs₀₁.le)).1
  have hb : max u₀ u₁ ≤ R.b :=
    max_le (hub _ (left_mem_Icc.2 hs₀₁.le)).2 (hub _ (right_mem_Icc.2 hs₀₁.le)).2
  have hsub : Icc (t₀ + l : ℝ) (t₁ + l) ⊆ X.domain := fun s hs => (hmem s hs).2
  obtain ⟨g, hg, hgv, hgi⟩ := h.exists_section x hs₀₁ hsub (min_lt_max.2 hne) ha hb rfl hhpt
  obtain ⟨g'', hg'', hgv'', hgi''⟩ := h''.exists_section x hs₀₁ hsub (min_lt_max.2 hne) ha hb (by
    simp only [u₀, u₁, Box.point, show (W.box x).curve = X.curve from rfl,
      ← hendeq _ (Or.inl rfl), ← hendeq _ (Or.inr rfl)]
    rfl) hhpt''
  set R' := R.restrictInterval (min_lt_max.2 hne) ha hb
  -- the ends which are at marked points lie over `R.a`
  have hvert : ∀ t, t = t₀ ∨ t = t₁ → ∀ β, B.isArc X.curve = true → t = endParam β →
      X.point c (t + l) 0 = R.a := fun t ht β hi hβ => by
    have hs : t + l ∈ Icc (t₀ + l : ℝ) (t₁ + l) := by
      rcases ht with rfl | rfl
      exacts [left_mem_Icc.2 hs₀₁.le, right_mem_Icc.2 hs₀₁.le]
    rcases hhpt _ hs with hcar | ⟨-, e, -⟩
    · refine absurd ?_ (R.carrier_subset_freePoints hcar).2
      rw [h.shaped.apply_add hl, hβ,
        h.end_eq (X.curve, β) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)]
      exact B.isTransverse.end_mem_marked hi β
    · rw [e, planePoint_apply_zero]
  -- an end which is not at a marked point
  have hend : ∀ t, t = t₀ ∨ t = t₁ → X.point c (t + l) 0 ≠ R.a →
      g =ᶠ[𝓝[Icc R'.a R'.b] X.point c (t + l) 0] g'' ∧
        c X.curve (t + l) ∈ R.carrier \ A.image := by
    intro t ht hua
    obtain ⟨hti, hn, t', ht', hne', hseg⟩ : t ∈ innerDomain (B.isArc X.curve) ∧
        c X.curve t ∉ A.image ∧ ∃ t' ∈ Icc t₀ t₁, t' ≠ t ∧
          uIcc t' t ⊆ (Ioo (p - d) p ∪ Ioo q (q + d)) ∩ Icc t₀ t₁ := by
      rcases ht with rfl | rfl
      · rcases hcase₀ with ⟨hi, e, -⟩ | ⟨h0, hti, hn⟩
        · exact absurd (hvert _ (.inl rfl) false hi e) hua
        refine ⟨hti, hn, (t + min p t₁) / 2, ?_⟩
        have := lt_min h0.2 ht₀₁
        have := min_le_left p t₁
        have := min_le_right p t₁
        refine ⟨⟨by linarith, by linarith⟩, by linarith, ?_⟩
        rw [uIcc_of_ge (by linarith)]
        exact fun s hs => ⟨.inl ⟨by linarith [hs.1, h0.1], by linarith [hs.2]⟩,
          by linarith [hs.1], by linarith [hs.2]⟩
      · rcases hcase₁ with ⟨hi, e, -⟩ | ⟨h1, hti, hn⟩
        · exact absurd (hvert _ (.inr rfl) true hi e) hua
        refine ⟨hti, hn, (t + max q t₀) / 2, ?_⟩
        have := max_lt h1.1 ht₀₁
        have := le_max_left q t₀
        have := le_max_right q t₀
        refine ⟨⟨by linarith, by linarith⟩, by linarith, ?_⟩
        rw [uIcc_of_le (by linarith)]
        exact fun s hs => ⟨.inr ⟨by linarith [hs.1], by linarith [hs.2, h1.2]⟩,
          by linarith [hs.1], by linarith [hs.2]⟩
    have htm : t + l ∈ Icc (t₀ + l : ℝ) (t₁ + l) := by
      rcases ht with rfl | rfl
      exacts [left_mem_Icc.2 hs₀₁.le, right_mem_Icc.2 hs₀₁.le]
    refine ⟨?_, (hhpt _ htm).resolve_right fun ⟨_, e, _⟩ => hua (by rw [e]; rfl),
      by rwa [h.shaped.apply_add hl]⟩
    set v := X.point c (t' + l) 0
    set w := X.point c (t + l) 0
    have ht'm : t' + l ∈ Icc (t₀ + l : ℝ) (t₁ + l) := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    have hvw : v ≠ w := fun e => hne' (add_right_cancel
      (X.injOn_point h.shaped (W.uniqueDiffOn_domain x) (h.source x) (h.velocity_ne x)
        (hsub ht'm) (hsub htm) e))
    have hv : v ∈ uIcc u₀ u₁ := h.image_Icc_point hs₀₁.le hsub ▸ ⟨_, ht'm, rfl⟩
    have hnh : uIcc v w ∈ 𝓝[Icc R'.a R'.b] w := by
      show uIcc v w ∈ 𝓝[Icc (min u₀ u₁) (max u₀ u₁)] w
      obtain ⟨hv0, hv1⟩ := hv
      have hw : w = u₀ ∨ w = u₁ := ht.imp (fun e => congrArg (fun r : ℝ => X.point c (r + l) 0) e)
        fun e => congrArg (fun r : ℝ => X.point c (r + l) 0) e
      rcases hvw.lt_or_gt with hlt | hlt
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)]
          with u hu hu'
        rw [uIcc_of_le hlt.le]
        refine ⟨(mem_Ioi.1 hu').le, hu.2.trans ?_⟩
        rcases le_total u₀ u₁ with hh | hh <;> rcases hw with hw | hw <;>
          simp only [hh, hw, min_eq_left, min_eq_right, max_eq_left,
            max_eq_right] at * <;> linarith
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)]
          with u hu hu'
        rw [uIcc_of_ge hlt.le]
        refine ⟨le_trans ?_ hu.1, (mem_Iio.1 hu').le⟩
        rcases le_total u₀ u₁ with hh | hh <;> rcases hw with hw | hw <;>
          simp only [hh, hw, min_eq_left, min_eq_right, max_eq_left,
            max_eq_right] at * <;> linarith
    filter_upwards [hnh] with u hu
    have hcont : ContinuousOn (fun s => X.point c s 0) (uIcc (t' + l) (t + l : ℝ)) :=
      ((GraphRegion.continuous_apply 0).comp_continuousOn
        (X.continuousOn_point h.shaped (h.source x))).mono
          ((uIcc_subset_Icc ht'm htm).trans hsub)
    obtain ⟨s, hs, rfl⟩ := intermediate_value_uIcc hcont hu
    have hs' : s ∈ Icc (t₀ + l : ℝ) (t₁ + l) := uIcc_subset_Icc ht'm htm hs
    have hs'' : s - l ∈ uIcc t' t := by
      rw [mem_uIcc] at hs ⊢
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [.inl ⟨by linarith, by linarith⟩, .inr ⟨by linarith, by linarith⟩]
    have e : X.point c s = X.point c'' s := by
      have := hfree _ (hseg hs'').1 (hJ s hs').2
      rw [sub_add_cancel] at this
      simp only [Box.point, this]
    rw [hgv s hs', show (W.box x).point c s 1 = X.point c'' s 1 by rw [← e], ← hgv'' s hs']
    exact congrArg g'' (by rw [← e])
  -- outside the region the two diagrams are one
  have hback : ∀ f f', ∀ hf : W.IsControlled f, ∀ hf' : W.IsControlled f',
      (∀ j, ∀ t ∈ paramDomain (B.isArc j),
        (j = X.curve → ∀ k : ℤ, IsShift (B.isArc X.curve) k → t + k ∉ Icc p q) → f j t = f' j t) →
      (∀ s ∈ Icc (t₀ + l : ℝ) (t₁ + l), f X.curve s ∈ R'.carrier ∨
        f X.curve s = f' X.curve s) →
      hf.diagram.image \ R'.carrier ⊆ hf'.diagram.image := by
    rintro f f' hf hf' hff hs' z ⟨hz, hout⟩
    obtain ⟨j, t, ht, rfl⟩ := mem_image.1 hz
    change t ∈ paramDomain (B.isArc j) at ht
    change f j t ∉ R'.carrier at hout
    change f j t ∈ hf'.diagram.image
    by_cases hw : j = X.curve ∧ ∃ k : ℤ, IsShift (B.isArc X.curve) k ∧ t + k ∈ Icc p q
    · obtain ⟨rfl, k, hk, hkI⟩ := hw
      have hkP := add_mem_paramDomain hk ht
      have hs : t + k + l ∈ Icc (t₀ + l : ℝ) (t₁ + l) := by
        refine ⟨?_, ?_⟩
        · rcases hcase₀ with ⟨hi, rfl, -⟩ | ⟨h0, -⟩
          · rw [hi] at hkP; simp only [endParam, Bool.cond_false]; linarith [hkP.1]
          · linarith [h0.2, hkI.1]
        · rcases hcase₁ with ⟨hi, rfl, -⟩ | ⟨h1, -⟩
          · rw [hi] at hkP; simp only [endParam, Bool.cond_true]; linarith [hkP.2]
          · linarith [h1.1, hkI.2]
      have e : f X.curve (t + k + l) = f X.curve t := by
        rw [hf.shaped.apply_add hl, hf.shaped.apply_add hk]
      rcases hs' _ hs with hin | heq'
      · exact absurd (e ▸ hin) hout
      · exact mem_image.2 ⟨X.curve, _, add_mem_paramDomain hl hkP, (heq'.symm.trans e)⟩
    · push Not at hw
      exact mem_image.2 ⟨j, t, ht, (hff j t ht hw).symm⟩
  -- over the interval a point is in the region or at an end
  have hover : ∀ f, W.IsControlled f → X.point f (t₀ + l) 0 = u₀ → X.point f (t₁ + l) 0 = u₁ →
      (∀ s ∈ Icc (t₀ + l : ℝ) (t₁ + l), f X.curve s ∈ R.carrier ∨
        R.lo R.a = R.hi R.a ∧ X.point f s = planePoint R.a (R.lo R.a) ∧
          X.velocity f s 1 / X.velocity f s 0 ∈
            Ioo (derivWithin R.lo (Icc R.a R.b) R.a) (derivWithin R.hi (Icc R.a R.b) R.a)) →
      ∀ s ∈ Icc (t₀ + l : ℝ) (t₁ + l),
        f X.curve s ∈ R'.carrier ∨ s = t₀ + l ∨ s = t₁ + l := by
    intro f hf e₀ e₁ hfp s hs
    refine or_iff_not_imp_right.2 fun hne'' => ?_
    rw [not_or] at hne''
    have hinj := X.injOn_point hf.shaped (W.uniqueDiffOn_domain x) (hf.source x) (hf.velocity_ne x)
    have hu : X.point f s 0 ∈ uIcc u₀ u₁ := by
      rw [← e₀, ← e₁, ← hf.image_Icc_point hs₀₁.le hsub]
      exact ⟨s, hs, rfl⟩
    have h0 : X.point f s 0 ≠ u₀ := fun e =>
      hne''.1 (hinj (hsub hs) hm₀.2 (e.trans e₀.symm))
    have h1 : X.point f s 0 ≠ u₁ := fun e =>
      hne''.2 (hinj (hsub hs) hm₁.2 (e.trans e₁.symm))
    have hu' : X.point f s 0 ∈ Ioo (min u₀ u₁) (max u₀ u₁) := by
      refine ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩
      · rcases min_choice u₀ u₁ with e | e <;> rw [e]
        exacts [h0.symm, h1.symm]
      · rcases max_choice u₀ u₁ with e | e <;> rw [e]
        exacts [h0, h1]
    have hcar := (hfp s hs).resolve_right fun ⟨_, e, _⟩ =>
      absurd (ha.trans_lt hu'.1) (by rw [e]; simp)
    rw [GraphRegion.carrier_eq] at hcar ⊢
    exact ⟨hcar.1, hu', hcar.2.2⟩
  have e₀ : X.point c'' (t₀ + l) 0 = u₀ := by simp only [u₀, Box.point, hendeq _ (Or.inl rfl)]
  have e₁ : X.point c'' (t₁ + l) 0 = u₁ := by simp only [u₁, Box.point, hendeq _ (Or.inr rfl)]
  have hside : ∀ {u}, u = u₀ ∨ u = u₁ → u ≠ R.a →
      g =ᶠ[𝓝[Icc R'.a R'.b] u] g'' ∧
        planePoint u (g u) ∈ R.coords '' (R.carrier \ A.image) := by
    intro u hu hua
    obtain ⟨t, ht, rfl⟩ : ∃ t, (t = t₀ ∨ t = t₁) ∧ u = X.point c (t + l) 0 := by
      rcases hu with rfl | rfl
      exacts [⟨t₀, .inl rfl, rfl⟩, ⟨t₁, .inr rfl, rfl⟩]
    refine ⟨(hend t ht hua).1, _, (hend t ht hua).2, ?_⟩
    have hs : t + l ∈ Icc (t₀ + l : ℝ) (t₁ + l) := by
      rcases ht with rfl | rfl
      exacts [left_mem_Icc.2 hs₀₁.le, right_mem_Icc.2 hs₀₁.le]
    rw [hgv _ hs]
    exact (GraphRegion.planePoint_eta _).symm
  have hbne : max u₀ u₁ ≠ R.a := ((ha.trans_lt (min_lt_max.2 hne))).ne'
  have hminne : R'.lo R'.a < R'.hi R'.a → min u₀ u₁ ≠ R.a := fun hlt e => by
    change R.lo (min u₀ u₁) < R.hi (min u₀ u₁) at hlt
    obtain ⟨s, hs, hse⟩ : min u₀ u₁ ∈ (fun s => X.point c s 0) '' Icc (t₀ + l : ℝ) (t₁ + l) := by
      rw [h.image_Icc_point hs₀₁.le hsub]
      exact ⟨le_rfl, min_le_max⟩
    rw [e] at hlt hse
    rcases hhpt s hs with hcar | ⟨hcl, -⟩
    · rw [GraphRegion.carrier_eq] at hcar
      exact hcar.2.1.1.ne' hse
    · exact hlt.ne hcl
  refine ⟨R', g, g'', hg, hg'', (hside (max_choice u₀ u₁) hbne).1,
    fun hlt => (hside (min_choice u₀ u₁) (hminne hlt)).1, hgi, hgi'', ?_, ?_⟩
  · refine Subset.antisymm (fun z hz => ⟨?_, hz.2⟩) fun z hz => ⟨?_, hz.2⟩
    · refine hback c'' c h'' h (fun j t ht hh => (heq j t ht hh).symm) (fun s hs => ?_) hz
      rcases hover c'' h'' e₀ e₁ hhpt'' s hs with hin | rfl | rfl
      exacts [.inl hin, .inr (hendeq _ (.inl rfl)).symm, .inr (hendeq _ (.inr rfl)).symm]
    · refine hback c c'' h h'' heq (fun s hs => ?_) hz
      rcases hover c h rfl rfl hhpt s hs with hin | rfl | rfl
      exacts [.inl hin, .inr (hendeq _ (.inl rfl)), .inr (hendeq _ (.inr rfl))]
  -- the second diagram
  have hAin : ∀ z ∈ A.image ∩ R.carrier, ∃ m, z ∈ R.graph (X.strand m) := by
    rintro z ⟨hz, hzR⟩
    obtain ⟨j, t, ht, rfl⟩ := mem_image.1 hz
    have hti := (mem_innerDomain_or_eq_endParam ht).resolve_right fun hh =>
      (R.carrier_subset_freePoints hzR).2 ((A.isTransverse.mem_marked_iff ht).2 hh)
    obtain ⟨m, hm, -⟩ := X.exists_strand j t hti
      (image_mono (GraphRegion.bandRegion_subset_closedBand _) hzR)
    rw [GraphRegion.carrier_eq] at hzR
    refine ⟨m, R.coords (A.curve j t) 0, hzR.2.1, ?_⟩
    show R.coords.invFun _ = _
    rw [← hm, GraphRegion.planePoint_eta]
    exact R.coords.left_inv hzR.1
  by_cases hne0 : X.numGraphs = 0
  · refine .inl (eq_empty_iff_forall_notMem.2 fun z hz => ?_)
    obtain ⟨m, -⟩ := hAin z ⟨hz.1, R.restrictInterval_carrier_subset _ ha hb hz.2⟩
    exact (Fin.cast hne0 m).elim0
  have h1 : X.numGraphs = 1 := le_antisymm (X.numGraphs_le hA) (Nat.pos_of_ne_zero hne0)
  set m₀ : Fin X.numGraphs := ⟨0, h1 ▸ zero_lt_one⟩
  have hm : ∀ m : Fin X.numGraphs, m = m₀ := fun m => Fin.ext (by
    have := m.2; simp only [m₀]; omega)
  have hsec := (X.isSection m₀).restrictInterval R (min_lt_max.2 hne) ha hb
  refine .inr ⟨X.strand m₀, hsec, Subset.antisymm ?_ ?_, ?_⟩
  · rintro z ⟨hz, hzR⟩
    obtain ⟨m, u, hu, rfl⟩ := hAin z ⟨hz, R.restrictInterval_carrier_subset _ ha hb hzR⟩
    rw [hm m] at hzR ⊢
    rw [GraphRegion.carrier_eq] at hzR
    have hzu : R.coords (R.coords.invFun (planePoint u (X.strand m₀ u))) =
        planePoint u (X.strand m₀ u) :=
      R.coords.right_inv (R.bandRegion_subset_target ((X.isSection m₀).mem_band hu))
    have := hzR.2.1
    change R.coords (R.coords.invFun (planePoint u (X.strand m₀ u))) 0 ∈ _ at this
    rw [hzu] at this
    exact ⟨u, this, rfl⟩
  · rintro z ⟨u, hu, rfl⟩
    exact ⟨X.strand_mem m₀ ⟨u, Ioo_subset_Ioo ha hb hu, rfl⟩, _, hsec.mem_band hu, rfl⟩
  have havoid : ∀ {u}, u = u₀ ∨ u = u₁ → u ≠ R.a → g u ≠ X.strand m₀ u := by
    intro u hu hua e
    obtain ⟨z, ⟨hzR, hzA⟩, hz⟩ := (hside hu hua).2
    rw [GraphRegion.carrier_eq] at hzR
    refine hzA (X.strand_mem m₀ ⟨u, ?_, ?_⟩)
    · have := hzR.2.1; rwa [hz, planePoint_apply_zero] at this
    · show R.coords.invFun (planePoint u (X.strand m₀ u)) = z
      rw [← e, ← hz]
      exact R.coords.left_inv hzR.1
  exact ⟨havoid (max_choice u₀ u₁) hbne, fun hlt => havoid (min_choice u₀ u₁) (hminne hlt)⟩

end CurveDiagram.BoxSystem

end Canon.MarkedSurface

end
