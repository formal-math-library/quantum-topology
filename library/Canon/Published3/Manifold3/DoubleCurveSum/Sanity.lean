import Canon.Lemmas.Links3.Manifold3.CrossingSheets
import Canon.Published2.CollapseMap.Sanity
import Canon.Published3.Manifold3.DoubleCurveSum
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for double curve sums

Two planes that cross in a line are pasted to two bent planes, one in each of the two quarters in
which the orientations agree. The sum does not meet the common curves, it does not depend on the
order of the surfaces, and for disjoint surfaces it is their union. The map to the circle that is
dual to the sum is the product of the dual maps of the surfaces, so the sum represents the sum of
their classes.
-/

namespace Published3.DoubleCurveSumTest

open Set Topology

variable {X F G : Type*} [TopologicalSpace X] [TopologicalSpace F] [TopologicalSpace G]
  {f : C(F, X)} {g : C(G, X)} {S : f.Bicollar} {T : g.Bicollar} {P : Set X}

/-- Property: the double curve sum has no point on the common curves. In particular the union of two
surfaces that meet is not their double curve sum. -/
theorem disjoint_inter (h : IsDoubleCurveSum S T P) : Disjoint P (range f ∩ range g) := by
  obtain ⟨c, rfl⟩ := h
  refine disjoint_left.2 fun x hx hx' => ?_
  have h0 : c.toFun (⟨x, hx'⟩, 0, 0) = x := c.zero _
  rcases hx with ⟨-, hx⟩ | ⟨q, hq, hqx⟩
  · exact hx ⟨_, by simp, h0⟩
  · have := c.isOpenEmbedding.injective (hqx.trans h0.symm)
    subst this
    simp at hq

/-- The coordinates with the two surfaces exchanged. -/
def exchange (A B : Set X) : (B ∩ A : Set X) × ℝ × ℝ ≃ₜ (A ∩ B : Set X) × ℝ × ℝ :=
  (Homeomorph.setCongr (inter_comm B A)).prodCongr (Homeomorph.prodComm ℝ ℝ)

theorem image_exchange (A B : Set X) (k : (A ∩ B : Set X) × ℝ × ℝ → X) (Q : ℝ → ℝ → Prop)
    (hQ : ∀ a b, Q a b ↔ Q b a) :
    (k ∘ exchange A B) '' {q | Q q.2.1 q.2.2} = k '' {q | Q q.2.1 q.2.2} := by
  rw [image_comp]
  congr 1
  ext q
  obtain ⟨q, rfl⟩ := (exchange A B).surjective q
  rw [(exchange A B).injective.mem_set_image]
  exact hQ _ _

/-- The neighbourhood with the two surfaces exchanged. -/
def swap (c : DoubleCurveTube S T) : DoubleCurveTube T S where
  toFun := c.toFun ∘ exchange (range f) (range g)
  isOpenEmbedding := c.isOpenEmbedding.comp (exchange _ _).isOpenEmbedding
  zero p := c.zero _
  mem_left p a b := c.mem_right _ _ _
  mem_right p a b := c.mem_left _ _ _
  sign_left y hy := by
    rw [(exchange _ _).surjective.range_comp] at hy
    refine (c.sign_right y hy).mono fun r ⟨q, hq, hr⟩ => ?_
    obtain ⟨q, rfl⟩ := (exchange _ _).surjective q
    exact ⟨q, hq, hr⟩
  sign_right y hy := by
    rw [(exchange _ _).surjective.range_comp] at hy
    refine (c.sign_left y hy).mono fun r ⟨q, hq, hr⟩ => ?_
    obtain ⟨q, rfl⟩ := (exchange _ _).surjective q
    exact ⟨q, hq, hr⟩
  isClosed := by
    rw [image_exchange _ _ _ (fun a b => |a| + |b| ≤ 1) fun a b => by rw [add_comm]]
    exact c.isClosed

/-- Property: the order of the surfaces does not matter. -/
theorem isDoubleCurveSum_comm (h : IsDoubleCurveSum S T P) : IsDoubleCurveSum T S P := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨swap c, ?_⟩
  rw [swap, image_exchange _ _ _ (fun a b => |a| + |b| < 1) fun a b => by rw [add_comm],
    image_exchange _ _ _ (fun a b => 0 ≤ a * b ∧ |a| + |b| = 1)
      fun a b => by rw [add_comm, mul_comm], union_comm (range g)]

/-- Property: disjoint surfaces are not changed, their double curve sum is their union. -/
theorem isDoubleCurveSum_iff_of_disjoint (h : Disjoint (range f) (range g)) :
    IsDoubleCurveSum S T P ↔ P = range f ∪ range g := by
  have : IsEmpty (range f ∩ range g : Set X) := isEmpty_coe_sort.2 h.inter_eq
  have hc : ∀ (k : (range f ∩ range g : Set X) × ℝ × ℝ → X) A, k '' A = ∅ := fun k A =>
    image_eq_empty.2 (eq_empty_of_isEmpty A)
  constructor
  · rintro ⟨c, rfl⟩
    rw [hc, hc, sdiff_empty, union_empty]
  · rintro rfl
    refine ⟨⟨isEmptyElim, ⟨⟨⟨Subsingleton.elim _ _⟩, fun q => isEmptyElim q⟩, ?_⟩, isEmptyElim,
      isEmptyElim, isEmptyElim, ?_, ?_, ?_⟩, ?_⟩
    · rw [range_eq_empty]; exact isOpen_empty
    · rintro y ⟨q, -⟩; exact isEmptyElim q
    · rintro y ⟨q, -⟩; exact isEmptyElim q
    · rw [hc]; exact isClosed_empty
    · rw [hc, hc, sdiff_empty, union_empty]

/-- If the first surface is the zero set of a function `u` that grows along its positive normal, the
first coordinate of the neighbourhood has the sign of `u`. -/
theorem sign_eq (c : DoubleCurveTube S T) {u : X → ℝ} (hu : Continuous u)
    (h0 : ∀ x, u x = 0 ↔ x ∈ range f)
    (hs : ∀ y, ∀ᶠ r in 𝓝 (0 : ℝ), SignType.sign (u (S.toFun (y, r))) = SignType.sign r)
    (p : (range f ∩ range g : Set X)) (a b : ℝ) :
    SignType.sign (u (c.toFun (p, a, b))) = SignType.sign a := by
  have hsign : ∀ {x y : ℝ}, x ≠ 0 → (0 < x * y ↔ SignType.sign y = SignType.sign x) := by
    intro x y hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [sign_neg h, sign_eq_neg_one_iff, ← neg_mul_neg, mul_pos_iff_of_pos_left (neg_pos.2 h),
        neg_pos]
    · rw [sign_pos h, sign_eq_one_iff, mul_pos_iff_of_pos_left h]
  rcases eq_or_ne a 0 with rfl | ha
  · rw [(h0 _).2 ((c.mem_left p 0 b).2 rfl)]
  have hA : ∀ (q : (range f ∩ range g : Set X)) {z z' : ℝ × ℝ}, 0 < a * z.1 → 0 < a * z'.1 →
      0 < a * u (c.toFun (q, z)) → 0 < a * u (c.toFun (q, z')) := by
    intro q z z' h h' hpos
    by_contra hneg
    have hD : IsPreconnected {z : ℝ × ℝ | 0 < a * z.1} :=
      (convex_halfSpace_gt (f := fun z : ℝ × ℝ => a * z.1)
        ⟨fun x y => mul_add _ _ _, fun r x => mul_left_comm _ _ _⟩ 0).isPreconnected
    obtain ⟨w, hw, hw0⟩ := hD.intermediate_value h' h
      (f := fun z => a * u (c.toFun (q, z))) (Continuous.continuousOn (continuous_const.mul
        (hu.comp (c.isOpenEmbedding.continuous.comp (by fun_prop))))) ⟨not_lt.1 hneg, hpos.le⟩
    have h1 := (c.mem_left q w.1 w.2).1 ((h0 _).1 ((mul_eq_zero.1 hw0).resolve_left ha))
    exact lt_irrefl _ (by rwa [mem_ofPred_eq, h1, mul_zero] at hw)
  obtain ⟨y, hy⟩ := (c.mem_left p 0 b).2 rfl
  have : Nonempty ((range f ∩ range g : Set X) × ℝ × ℝ) := ⟨(p, a, b)⟩
  let e := c.isOpenEmbedding.toOpenPartialHomeomorph c.toFun
  have he : ∀ q, e.symm (c.toFun q) = q := fun q => e.left_inv (mem_univ q)
  have ht : Filter.Tendsto (fun t : ℝ => t * a) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_mul_const a).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Filter.Tendsto (fun t : ℝ => a * u (c.toFun ((e.symm (S.toFun (y, t * a))).1, a, b)))
      (𝓝[>] 0) (𝓝 (a * u (c.toFun (p, a, b)))) := by
    have h1 : Filter.Tendsto (fun t : ℝ => S.toFun (y, t * a)) (𝓝[>] 0)
        (𝓝 (c.toFun (p, 0, b))) := by
      rw [← hy, ← S.zero y]
      exact (S.isOpenEmbedding.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ht)
    have h2 := (e.continuousAt_symm (e.map_source (mem_univ (p, 0, b)))).tendsto.comp h1
    have h3 : Continuous fun q : (range f ∩ range g : Set X) × ℝ × ℝ =>
        a * u (c.toFun (q.1, a, b)) :=
      continuous_const.mul (hu.comp (c.isOpenEmbedding.continuous.comp (by fun_prop)))
    exact (h3.tendsto _).comp (he (p, 0, b) ▸ h2)
  have hpos : 0 ≤ a * u (c.toFun (p, a, b)) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [ht.eventually (c.sign_left y (hy ▸ mem_range_self _)), ht.eventually (hs y),
      self_mem_nhdsWithin] with t ⟨q, hq, hqa⟩ htu ht0
    have hta : SignType.sign (t * a) = SignType.sign a := by rw [sign_mul, sign_pos ht0, one_mul]
    rw [← hq, he]
    exact (hA q.1 (z := q.2) ((hsign ha).2 (hqa.trans hta)) (mul_self_pos.2 ha)
      ((hsign ha).2 (by rw [Prod.mk.eta, hq, htu, hta]))).le
  refine (hsign ha).1 (hpos.lt_of_ne' (mul_ne_zero ha fun h => ha ?_))
  exact (c.mem_left p a b).1 ((h0 _).1 h)

/-- Property: the pasting respects the orientations. If the surfaces are the zero sets of functions
`u` and `v` that grow along their positive normals, the double curve sum lies where `u` and `v` have
the same sign. -/
theorem mul_nonneg_of_mem (h : IsDoubleCurveSum S T P) {u v : X → ℝ} (hu : Continuous u)
    (hv : Continuous v) (hu0 : ∀ x, u x = 0 ↔ x ∈ range f) (hv0 : ∀ x, v x = 0 ↔ x ∈ range g)
    (hus : ∀ y, ∀ᶠ r in 𝓝 (0 : ℝ), SignType.sign (u (S.toFun (y, r))) = SignType.sign r)
    (hvs : ∀ y, ∀ᶠ r in 𝓝 (0 : ℝ), SignType.sign (v (T.toFun (y, r))) = SignType.sign r)
    {x : X} (hx : x ∈ P) : 0 ≤ u x * v x := by
  obtain ⟨c, rfl⟩ := h
  rcases hx with ⟨hx | hx, -⟩ | ⟨⟨p, a, b⟩, ⟨hab, -⟩, rfl⟩
  · rw [(hu0 x).2 hx, zero_mul]
  · rw [(hv0 x).2 hx, mul_zero]
  · have h1 := sign_eq c hu hu0 hus p a b
    have h2 := sign_eq (swap c) hv hv0 hvs ⟨p, p.2.symm⟩ b a
    rw [← sign_nonneg_iff, sign_mul] at hab ⊢
    rw [h1]
    exact (congrArg (SignType.sign a * ·) h2).symm ▸ hab

open Published2 CrossingSheets in
/-- Property: the double curve sum represents the sum of the classes of the two surfaces. The class
of a surface is that of its dual map to the circle, which has the surface as its preimage of `-1`.
If the coordinates of the neighbourhood are those of the bicollars and the bands of the bicollars
meet only in the neighbourhood, then the double curve sum is the preimage of `-1` under the product
of the two dual maps. -/
theorem isDoubleCurveSum_dual (c : DoubleCurveTube S T)
    (h₁ : ∀ p a b, |a| ≤ 1 → |b| ≤ 1 → ∃ y, c.toFun (p, a, b) = S.toFun (y, a))
    (h₂ : ∀ p a b, |a| ≤ 1 → |b| ≤ 1 → ∃ z, c.toFun (p, a, b) = T.toFun (z, b))
    (h : ∀ y a z b, |a| ≤ 1 → |b| ≤ 1 → S.toFun (y, a) = T.toFun (z, b) →
      ∃ p, S.toFun (y, a) = c.toFun (p, a, b)) :
    IsDoubleCurveSum S T {x | CollapseMap.dual S x * CollapseMap.dual T x = -1} := by
  have hinj := c.isOpenEmbedding.injective
  have hπ : Circle.exp Real.pi = -1 := Circle.ext (by simp)
  have hne : (1 : Circle) ≠ -1 := fun h => Circle.neg_ne_self 1 h.symm
  refine ⟨c, ext fun x => ?_⟩
  rw [mem_ofPred_eq, mem_union, mem_sdiff]
  by_cases hx : x ∈ c.toFun '' {q | |q.2.1| ≤ 1 ∧ |q.2.2| ≤ 1}
  · obtain ⟨⟨p, a, b⟩, ⟨ha, hb⟩, rfl⟩ := hx
    rw [hinj.mem_set_image, hinj.mem_set_image, mem_union, c.mem_left, c.mem_right]
    refine Iff.trans ?_ (abs_add_eq_one_iff ha hb)
    obtain ⟨y, hy⟩ := h₁ p a b ha hb
    obtain ⟨z, hz⟩ := h₂ p a b ha hb
    conv_lhs => rw [hy, CollapseMap.Sanity.dual_band S y (abs_le.1 ha), ← hy, hz,
      CollapseMap.Sanity.dual_band T z (abs_le.1 hb), ← Circle.exp_add, ← hπ, Circle.exp_eq_exp]
    rw [abs_eq one_pos.le]
    constructor
    · rintro ⟨n, hn⟩
      have hab : a + b = 2 * n - 1 := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hn)
      have h0 : (-1 : ℝ) < n := by linarith [(abs_le.1 ha).1, (abs_le.1 hb).1]
      have h1 : (n : ℝ) < 2 := by linarith [(abs_le.1 ha).2, (abs_le.1 hb).2]
      have h0' : -1 < n := by exact_mod_cast h0
      have h1' : n < 2 := by exact_mod_cast h1
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      exacts [.inr (by rw [hab]; norm_num), .inl (by rw [hab]; norm_num)]
    · rintro (h | h)
      · exact ⟨1, by push_cast; linear_combination Real.pi * h⟩
      · exact ⟨0, by push_cast; linear_combination Real.pi * h⟩
  · have h3 : ∀ Q : Set _, (∀ q ∈ Q, |q.2.1| + |q.2.2| ≤ 1) → x ∉ c.toFun '' Q := by
      rintro Q hQ ⟨q, hq, rfl⟩
      exact hx ⟨q, ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hQ q hq),
        (le_add_of_nonneg_left (abs_nonneg _)).trans (hQ q hq)⟩, rfl⟩
    have hf : x ∈ range f ↔ CollapseMap.dual S x = -1 :=
      (Set.ext_iff.1 (CollapseMap.Sanity.dual_preimage_neg_one S) x).symm
    have hg : x ∈ range g ↔ CollapseMap.dual T x = -1 :=
      (Set.ext_iff.1 (CollapseMap.Sanity.dual_preimage_neg_one T) x).symm
    rw [and_iff_left (h3 _ fun q hq => hq.le), or_iff_left (h3 _ fun q hq => hq.2.le), mem_union,
      hf, hg]
    by_cases hS : x ∈ S.toFun '' (univ ×ˢ Ioo (-1 : ℝ) 1)
    · have hT : CollapseMap.dual T x = 1 := by
        refine CollapseMap.Sanity.dual_of_notMem T fun ⟨⟨z, b⟩, ⟨_, hb⟩, hz⟩ => ?_
        obtain ⟨⟨y, a⟩, ⟨-, ha⟩, rfl⟩ := hS
        have ha' : |a| ≤ 1 := (abs_lt.2 ha).le
        have hb' : |b| ≤ 1 := (abs_lt.2 hb).le
        obtain ⟨p, hp⟩ := h y a z b ha' hb' hz.symm
        exact hx ⟨(p, a, b), ⟨ha', hb'⟩, hp.symm⟩
      simp [hT, hne]
    · simp [CollapseMap.Sanity.dual_of_notMem S hS, hne]

section Sheets

open CrossingSheets

variable (C : Type*) {L : Type*} [TopologicalSpace C] [TopologicalSpace L] {e : ℝ → L}

/-- The neighbourhood of the common curve of two sheets in a product. -/
def sheetsTube [T2Space L] (he : IsOpenEmbedding e) :
    DoubleCurveTube (firstBicollar C he) (secondBicollar C he) where
  toFun := coordinates C
  isOpenEmbedding := isOpenEmbedding_coordinates C he
  zero := coordinates_zero C
  mem_left p a b := (mem_range_first C _).trans he.injective.eq_iff
  mem_right p a b := (mem_range_second C _).trans he.injective.eq_iff
  sign_left y hy := .of_forall fun r => by
    obtain ⟨q, hq⟩ := hy
    have hq2 : e q.2.2 = y.2 := congrArg (fun x => x.2.2) hq
    obtain ⟨q', hq', hr⟩ := exists_coordinates_eq C (e := e) y.1 r q.2.2
    exact ⟨q', hq'.trans (by rw [hq2]; rfl), by rw [hr]⟩
  sign_right y hy := .of_forall fun r => by
    obtain ⟨q, hq⟩ := hy
    have hq2 : e q.2.1 = y.2 := congrArg (fun x => x.2.1) hq
    obtain ⟨q', hq', hr⟩ := exists_coordinates_eq C (e := e) y.1 q.2.1 r
    exact ⟨q', hq'.trans (by rw [hq2]; rfl), by rw [hr]⟩
  isClosed := by
    have hK : IsCompact {z : ℝ × ℝ | |z.1| + |z.2| ≤ 1} :=
      (isCompact_Icc (a := ((-1, -1) : ℝ × ℝ)) (b := (1, 1))).of_isClosed_subset
        (isClosed_le (by fun_prop) continuous_const) fun z hz => by
          have h1 := abs_le.1 ((le_add_of_nonneg_right (abs_nonneg z.2)).trans hz)
          have h2 := abs_le.1 ((le_add_of_nonneg_left (abs_nonneg z.1)).trans hz)
          exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩
    have := (hK.image (he.continuous.prodMap he.continuous)).isClosed.preimage
      (continuous_snd (X := C))
    convert this using 1
    ext x
    rw [mem_image_coordinates C fun a b => |a| + |b| ≤ 1]
    simp [eq_comm]

/-- Example: the double curve sum of two sheets in a product, for instance of two tori in the
3-torus, when `L` and `C` are circles. -/
theorem isDoubleCurveSum_sheets [T2Space L] (he : IsOpenEmbedding e) :
    IsDoubleCurveSum (firstBicollar C he) (secondBicollar C he)
      {x | ((x.2.1 = e 0 ∨ x.2.2 = e 0) ∧ ∀ a b, x.2 = (e a, e b) → 1 ≤ |a| + |b|) ∨
        ∃ a b, (0 ≤ a * b ∧ |a| + |b| = 1) ∧ x.2 = (e a, e b)} := by
  refine ⟨sheetsTube C he, ?_⟩
  ext x
  rw [mem_union, mem_sdiff, sheetsTube, mem_image_coordinates C fun a b => |a| + |b| < 1,
    mem_image_coordinates C fun a b => 0 ≤ a * b ∧ |a| + |b| = 1, mem_union, mem_range_first,
    mem_range_second]
  refine or_congr (and_congr_right fun _ => ?_) Iff.rfl
  simp only [not_exists, not_and, ← not_lt]
  exact forall₂_congr fun a b => ⟨fun h h1 h2 => h h2 h1, fun h h1 h2 => h h2 h1⟩

/-- Example: for the planes `a = 0` and `b = 0` of space, the half planes on the positive sides are
joined by the strip `a + b = 1` between them, and those on the negative sides by the strip
`a + b = -1`. -/
theorem isDoubleCurveSum_planes :
    IsDoubleCurveSum (firstBicollar C (IsOpenEmbedding.id (X := ℝ)))
      (secondBicollar C (IsOpenEmbedding.id (X := ℝ)))
      {x | ((x.2.1 = 0 ∨ x.2.2 = 0) ∧ 1 ≤ |x.2.1| + |x.2.2|) ∨
        (0 ≤ x.2.1 ∧ 0 ≤ x.2.2 ∧ x.2.1 + x.2.2 = 1) ∨
        (x.2.1 ≤ 0 ∧ x.2.2 ≤ 0 ∧ x.2.1 + x.2.2 = -1)} := by
  convert isDoubleCurveSum_sheets C (IsOpenEmbedding.id (X := ℝ)) using 1
  ext ⟨p, a, b⟩
  simp only [mem_ofPred_eq, id_eq, Prod.mk.injEq]
  refine or_congr (and_congr_right fun _ => ⟨by rintro h a b ⟨rfl, rfl⟩; exact h,
    fun h => h a b ⟨rfl, rfl⟩⟩) ⟨?_, ?_⟩
  · rintro (⟨ha, hb, h⟩ | ⟨ha, hb, h⟩)
    · exact ⟨a, b, ⟨mul_nonneg ha hb, by rw [abs_of_nonneg ha, abs_of_nonneg hb, h]⟩, rfl, rfl⟩
    · exact ⟨a, b, ⟨mul_nonneg_of_nonpos_of_nonpos ha hb,
        by rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith⟩, rfl, rfl⟩
  · rintro ⟨a, b, ⟨hab, h⟩, rfl, rfl⟩
    rcases mul_nonneg_iff.1 hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨ha, hb, by rwa [abs_of_nonneg ha, abs_of_nonneg hb] at h⟩
    · rw [abs_of_nonpos ha, abs_of_nonpos hb] at h
      exact Or.inr ⟨ha, hb, by linarith⟩

/-- Example: the double curve sum of two planes that cross in a line consists of two disjoint
planes. -/
theorem exists_isClosedEmbedding_planes [T2Space C] :
    ∃ e : (C × ℝ) ⊕ (C × ℝ) → C × ℝ × ℝ, IsClosedEmbedding e ∧
      IsDoubleCurveSum (firstBicollar C (IsOpenEmbedding.id (X := ℝ)))
        (secondBicollar C (IsOpenEmbedding.id (X := ℝ))) (range e) := by
  have h₁ : IsClosedEmbedding fun p : C × ℝ => (p.1, max p.2 0, max (1 - p.2) 0) :=
    Function.LeftInverse.isClosedEmbedding (f := fun p => (p.1, p.2.1 + min 0 (1 - p.2.2)))
      (fun p => Prod.ext rfl (by grind)) (by fun_prop) (by fun_prop)
  have h₂ : IsClosedEmbedding fun p : C × ℝ => (p.1, -max p.2 0, -max (1 - p.2) 0) :=
    Function.LeftInverse.isClosedEmbedding (f := fun p => (p.1, min 0 (1 + p.2.2) - p.2.1))
      (fun p => Prod.ext rfl (by grind)) (by fun_prop) (by fun_prop)
  refine ⟨_, h₁.sumElim h₂ (h₁.injective.sumElim h₂.injective fun p q h => ?_), ?_⟩
  · have h' := congrArg (fun x => x.2.1 + x.2.2) h
    dsimp only at h'
    grind
  · convert isDoubleCurveSum_planes C using 1
    ext ⟨p, a, b⟩
    simp only [Sum.elim_range, mem_union, mem_range, Prod.exists, Prod.mk.injEq, mem_ofPred_eq]
    constructor
    · rintro (⟨p, u, rfl, rfl, rfl⟩ | ⟨p, u, rfl, rfl, rfl⟩)
      · grind
      · grind
    · intro h
      by_cases hab : 0 ≤ a ∧ 0 ≤ b
      · exact .inl ⟨p, a + min 0 (1 - b), rfl, by grind, by grind⟩
      · exact .inr ⟨p, min 0 (1 + b) - a, rfl, by grind, by grind⟩

/-- Non-example: a set with a point between the positive half of one plane and the negative half of
the other one is not the double curve sum, since this pasting does not respect the orientations. -/
theorem not_isDoubleCurveSum_planes (p : C) {P : Set (C × ℝ × ℝ)} (a b : ℝ) (hab : a * b < 0)
    (hP : (p, a, b) ∈ P) : ¬ IsDoubleCurveSum (firstBicollar C (IsOpenEmbedding.id (X := ℝ)))
      (secondBicollar C (IsOpenEmbedding.id (X := ℝ))) P := fun h =>
  hab.not_ge (mul_nonneg_of_mem h (u := fun x => x.2.1) (v := fun x => x.2.2) (by fun_prop)
    (by fun_prop) (fun x => (mem_range_first C (e := id) x).symm)
    (fun x => (mem_range_second C (e := id) x).symm)
    (fun _ => .of_forall fun _ => rfl) (fun _ => .of_forall fun _ => rfl) hP)

end Sheets

end Published3.DoubleCurveSumTest
