import Canon.Published2.Triangulation.Handlebodies
import Canon.Lemmas.Links2.BarycentricTriangle
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.SimplicialComplex.OnFinsupp

/-!
# Tests for the two handlebodies of a triangulated 3-manifold

The two handlebodies cover the manifold and meet in the level surface between the 1-skeleton and the
dual graph. The lower handlebody is a neighbourhood of the 1-skeleton and deforms to it.
Examples are the 3-sphere, triangulated by the boundary of a simplex, and a triangle.
-/

namespace Published2.TriangulationHandlebodiesSanity

open Published2.Triangulation BarycentricSubdivision Geometry.SimplicialComplex

variable {M : Type*} [TopologicalSpace M] (T : TriangulationB M)

/-! ### The coordinates at the vertices -/

/-- The coordinates are continuous. -/
theorem continuous_barycentricCoord (v : Fin T.numVertices) :
    Continuous fun x => barycentricCoord T x v :=
  (continuous_apply v).comp (continuous_subtype_val.comp T.toHomeomorph.symm.continuous)

/-- A point lies in a closed simplex exactly if its coordinates vanish at the other vertices. -/
theorem mem_simplex_iff {s : Finset (Fin T.numVertices)} {x : M} :
    x ∈ T.simplex s ↔ ∀ v ∉ s, barycentricCoord T x v = 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩ v hv
    rw [barycentricCoord, Homeomorph.symm_apply_apply]
    exact hy.2 v hv
  · intro h
    refine ⟨T.toHomeomorph.symm x, ⟨?_, h⟩, T.toHomeomorph.apply_symm_apply x⟩
    obtain ⟨t, -, ht⟩ := Set.mem_iUnion₂.1 (T.toHomeomorph.symm x).2
    exact ht.1

/-- The points of the geometric realisation of a triangulation are those of the polyhedron of its
complex. -/
theorem mem_realization_iff (y : Fin T.numVertices → ℝ) :
    y ∈ ⋃ s ∈ T.faces, AbstractSimplicialComplex.closedFace s ↔ Finsupp.equivFunOnFinite.symm y ∈
      (onFinsupp (𝕜 := ℝ) T.complex.toPreAbstractSimplicialComplex).space := by
  rw [mem_space_onFinsupp, Set.mem_iUnion₂]
  refine exists_congr fun s => exists_prop.trans (and_congr_right fun _ => ?_)
  have h (hs : ∀ i, i ∉ s → y i = 0) : ∑ i ∈ s, y i = ∑ i, y i :=
    Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hs i hi
  exact ⟨fun ⟨⟨h0, h1⟩, hs⟩ => ⟨h0, (h hs).trans h1, hs⟩,
    fun ⟨h0, h1, hs⟩ => ⟨⟨h0, (h hs).symm.trans h1⟩, hs⟩⟩

/-! ### The coordinates at the barycentres -/

/-- The point of the polyhedron that corresponds to a point of the triangulated space. -/
noncomputable def point (x : M) : Fin T.numVertices →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (barycentricCoord T x)

/-- The coordinates at the barycentres express a point by a simplex of the subdivision. -/
theorem exists_isCoordinates (x : M) :
    ∃ c, IsCoordinates T.complex.toPreAbstractSimplicialComplex (point T x) c ∧
      ∀ s, barycentreCoord T x s = c s := by
  obtain ⟨c, h⟩ := exists_isCoordinates_iff.2
    ((mem_realization_iff T _).1 (T.toHomeomorph.symm x).2)
  exact ⟨c, h, h.coordinate_eq⟩

/-- The coordinates at the barycentres are nonnegative. -/
theorem barycentreCoord_nonneg (x : M) (s : Finset (Fin T.numVertices)) :
    0 ≤ barycentreCoord T x s := by
  obtain ⟨c, h, hc⟩ := exists_isCoordinates T x
  exact (h.nonneg s).trans_eq (hc s).symm

/-- The coordinates at the barycentres have sum one. -/
theorem sum_barycentreCoord (x : M) : ∑ s, barycentreCoord T x s = 1 := by
  obtain ⟨c, h, hc⟩ := exists_isCoordinates T x
  rw [Finset.sum_congr rfl fun s _ => hc s, ← h.sum_eq_one]
  exact (Finset.sum_subset (Finset.subset_univ _) fun s _ hs =>
    Finsupp.notMem_support_iff.1 hs).symm

/-- The infimum of finitely many continuous functions is continuous. -/
theorem continuous_iInf {ι X : Type*} [Finite ι] [TopologicalSpace X] {f : ι → X → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous fun x => ⨅ i, f i x := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with h | h
  · simp only [Real.iInf_of_isEmpty]
    exact continuous_const
  · simp only [← Finset.inf'_univ_eq_ciInf]
    exact Continuous.finset_inf'_apply _ fun i _ => hf i

/-- The supremum of finitely many continuous functions is continuous. -/
theorem continuous_iSup {ι X : Type*} [Finite ι] [TopologicalSpace X] {f : ι → X → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous fun x => ⨆ i, f i x := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with h | h
  · simp only [Real.iSup_of_isEmpty]
    exact continuous_const
  · simp only [← Finset.sup'_univ_eq_ciSup]
    exact Continuous.finset_sup'_apply _ fun i _ => hf i

/-- The coordinates at the barycentres are continuous. -/
theorem continuous_barycentreCoord (s : Finset (Fin T.numVertices)) :
    Continuous fun x => barycentreCoord T x s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine (continuous_const (y := (0 : ℝ))).congr fun x => ?_
    obtain ⟨c, h, hc⟩ := exists_isCoordinates T x
    exact ((hc _).trans h.weight_empty).symm
  · have h (x : M) : barycentreCoord T x s = s.card *
        max 0 ((⨅ v : s, barycentricCoord T x v) - ⨆ w : {w // w ∉ s}, barycentricCoord T x w) :=
      coordinate_eq_iInf_sub_iSup ((mem_realization_iff T _).1 (T.toHomeomorph.symm x).2) hs
    simp only [h]
    exact continuous_const.mul (continuous_const.max
      ((continuous_iInf fun v : s => continuous_barycentricCoord T v).sub
        (continuous_iSup fun w : {w // w ∉ s} => continuous_barycentricCoord T w)))

/-- A point is determined by its coordinates at the barycentres. -/
theorem eq_of_barycentreCoord_eq {x y : M}
    (h : ∀ s, barycentreCoord T x s = barycentreCoord T y s) : x = y := by
  obtain ⟨c, hx, hc⟩ := exists_isCoordinates T x
  obtain ⟨d, hy, hd⟩ := exists_isCoordinates T y
  have hcd : c = d := Finsupp.ext fun s => by rw [← hc, h, hd]
  have hp : point T x = point T y := by
    rw [← hx.sum_smul_centroid, ← hy.sum_smul_centroid, hcd]
  exact T.toHomeomorph.symm.injective (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective hp))

/-- Among the members of a nonempty finite chain one contains all others. -/
theorem exists_greatest {V : Type*} {D : Finset (Finset V)} (hD : D.Nonempty)
    (hch : IsChain (· ⊆ ·) (D : Set (Finset V))) : ∃ r ∈ D, ∀ t ∈ D, t ⊆ r := by
  obtain ⟨r, hr, hmax⟩ := D.exists_max_image Finset.card hD
  exact ⟨r, hr, fun t ht => (hch.total ht hr).elim id fun h =>
    (Finset.eq_of_subset_of_card_le h (hmax t ht)).ge⟩

/-- Among the members of a nonempty finite chain one lies in all others. -/
theorem exists_least {V : Type*} {D : Finset (Finset V)} (hD : D.Nonempty)
    (hch : IsChain (· ⊆ ·) (D : Set (Finset V))) : ∃ r ∈ D, ∀ t ∈ D, r ⊆ t := by
  obtain ⟨r, hr, hmin⟩ := D.exists_min_image Finset.card hD
  exact ⟨r, hr, fun t ht => (hch.total hr ht).elim id fun h =>
    (Finset.eq_of_subset_of_card_le h (hmin t ht)).ge⟩

/-! ### The two sides -/

/-- The sums over the barycentres of the 1-skeleton and over the other ones add up to one. -/
theorem sum_add_sum (x : M) :
    ∑ s with s.card ≤ 2, barycentreCoord T x s + ∑ s with 3 ≤ s.card, barycentreCoord T x s =
      1 := by
  rw [← sum_barycentreCoord T x, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun s =>
    s.card ≤ 2]
  simp only [not_le]
  rfl

/-- The two handlebodies cover the manifold. -/
theorem lower_union_upper : lowerHandlebody T ∪ upperHandlebody T = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  by_contra h
  rw [Set.mem_union, not_or, lowerHandlebody, upperHandlebody, Set.mem_ofPred, Set.mem_ofPred] at h
  linarith [sum_add_sum T x, h.1, h.2]

/-- The two handlebodies meet in the middle level. -/
theorem lower_inter_upper : lowerHandlebody T ∩ upperHandlebody T =
    {x | ∑ s with s.card ≤ 2, barycentreCoord T x s = 1 / 2} := by
  ext x
  rw [Set.mem_inter_iff, lowerHandlebody, upperHandlebody, Set.mem_ofPred, Set.mem_ofPred,
    Set.mem_ofPred]
  have := sum_add_sum T x
  exact ⟨fun h => by linarith [h.1, h.2], fun h => ⟨h.ge, by linarith⟩⟩

/-- The handlebodies are closed. -/
theorem isClosed_lower : IsClosed (lowerHandlebody T) :=
  isClosed_le continuous_const (continuous_finsetSum _ fun s _ => continuous_barycentreCoord T s)

/-- The handlebodies are closed. -/
theorem isClosed_upper : IsClosed (upperHandlebody T) :=
  isClosed_le continuous_const (continuous_finsetSum _ fun s _ => continuous_barycentreCoord T s)

/-! ### The deformation to the core -/

variable (P : Finset (Fin T.numVertices) → Prop) [DecidablePred P]

/-- The weights of the point that moves from `x`, at the time `0`, to the simplices of the
subdivision whose corners are the barycentres with the property `P`, at the time `1`. -/
noncomputable def weight (t : ℝ) (x : M) (s : Finset (Fin T.numVertices)) : ℝ :=
  (if P s then barycentreCoord T x s else (1 - t) * barycentreCoord T x s) /
    (1 - t * ∑ s with ¬P s, barycentreCoord T x s)

/-- The moving point. -/
noncomputable def move (t : ℝ) (x : M) : Fin T.numVertices →₀ ℝ :=
  ∑ s, weight T P t x s • s.centroid ℝ fun v => Finsupp.single v (1 : ℝ)

variable {P}

/-- The denominator of the weights is positive. -/
theorem denominator_pos {t : ℝ} (h1 : t ≤ 1) {x : M}
    (hx : 0 < ∑ s with P s, barycentreCoord T x s) :
    0 < 1 - t * ∑ s with ¬P s, barycentreCoord T x s := by
  have hsum : ∑ s with P s, barycentreCoord T x s + ∑ s with ¬P s, barycentreCoord T x s = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_barycentreCoord]
  have h2 : 0 ≤ ∑ s with ¬P s, barycentreCoord T x s :=
    Finset.sum_nonneg fun s _ => barycentreCoord_nonneg T x s
  nlinarith

/-- The weights at the barycentres with the property `P` grow. -/
theorem sum_weight (t : ℝ) (x : M) : ∑ s with P s, weight T P t x s =
    (∑ s with P s, barycentreCoord T x s) / (1 - t * ∑ s with ¬P s, barycentreCoord T x s) := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun s hs => by rw [weight, if_pos (Finset.mem_filter.1 hs).2]

/-- The weights are the coordinates of the moving point. -/
theorem isCoordinates_move {t : ℝ} (h1 : t ≤ 1) {x : M}
    (hx : 0 < ∑ s with P s, barycentreCoord T x s) :
    IsCoordinates T.complex.toPreAbstractSimplicialComplex (move T P t x)
      (Finsupp.equivFunOnFinite.symm (weight T P t x)) := by
  obtain ⟨c, h, hc⟩ := exists_isCoordinates T x
  have hd := denominator_pos T h1 hx
  have hw : ∑ s, weight T P t x s = 1 := by
    have hsum := sum_barycentreCoord T x
    rw [← Finset.sum_filter_add_sum_filter_not _ P] at hsum
    rw [← div_self hd.ne']
    simp only [weight, ← Finset.sum_div, Finset.sum_ite, ← Finset.mul_sum]
    congr 1
    linarith
  obtain ⟨w, hw'⟩ : ∃ w, w = Finsupp.equivFunOnFinite.symm (weight T P t x) := ⟨_, rfl⟩
  have hws (s) : w s = weight T P t x s := by rw [hw']; rfl
  have hsupp : ∑ s ∈ w.support, w s = 1 := by
    rw [← hw, Finset.sum_subset (Finset.subset_univ _) fun s _ hs =>
      Finsupp.notMem_support_iff.1 hs]
    exact Finset.sum_congr rfl fun s _ => hws s
  rw [← hw']
  refine ⟨?_, fun s => ?_, hsupp, ?_⟩
  · refine ((DefectTQFT.barycentricSubdivision _).isRelLowerSet_faces h.support_mem).2
      (fun s hs => ?_) ?_
    · rw [Finsupp.mem_support_iff, ← hc]
      intro h0
      exact Finsupp.mem_support_iff.1 hs (by simp [hws, weight, h0])
    · rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [h0, Finset.sum_empty] at hsupp
      exact zero_ne_one hsupp
  · have hb := barycentreCoord_nonneg T x s
    rw [hws]
    refine div_nonneg ?_ hd.le
    split_ifs
    · exact hb
    · exact mul_nonneg (sub_nonneg.2 h1) hb
  · rw [move, ← Finset.sum_congr rfl fun s _ => congrArg (· • _) (hws s)]
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    rw [Finsupp.notMem_support_iff.1 hs, zero_smul]

/-- The moving point as a point of the triangulated space. -/
theorem exists_move {t : ℝ} (h1 : t ≤ 1) {x : M} (hx : 0 < ∑ s with P s, barycentreCoord T x s) :
    Finsupp.equivFunOnFinite (move T P t x) ∈
      ⋃ s ∈ T.faces, AbstractSimplicialComplex.closedFace s := by
  rw [mem_realization_iff, Equiv.symm_apply_apply]
  exact exists_isCoordinates_iff.1 ⟨_, isCoordinates_move T h1 hx⟩

/-- The part of the space where the barycentres with the property `P` have at least half of the
weight deforms to the part where they have the whole weight, which is fixed. -/
theorem exists_deformation (P : Finset (Fin T.numVertices) → Prop) [DecidablePred P] :
    ∃ H : C(unitInterval × {x | 1 / 2 ≤ ∑ s with P s, barycentreCoord T x s},
        {x | 1 / 2 ≤ ∑ s with P s, barycentreCoord T x s}),
      (∀ x, H (0, x) = x) ∧ (∀ x, ∑ s with P s, barycentreCoord T (H (1, x)).1 s = 1) ∧
        ∀ t x, ∑ s with P s, barycentreCoord T x.1 s = 1 → H (t, x) = x := by
  have hpos (x : {x | 1 / 2 ≤ ∑ s with P s, barycentreCoord T x s}) :
      0 < ∑ s with P s, barycentreCoord T x.1 s := lt_of_lt_of_le (by norm_num) x.2
  let f (q : unitInterval × {x | 1 / 2 ≤ ∑ s with P s, barycentreCoord T x s}) : M :=
    T.toHomeomorph ⟨_, exists_move T q.1.2.2 (hpos q.2)⟩
  have hfp (q) : point T (f q) = move T P q.1 q.2 := by
    rw [point]
    refine (Equiv.symm_apply_eq _).2 (funext fun v => ?_)
    rw [barycentricCoord, Homeomorph.symm_apply_apply]
  have hf (q) (s) : barycentreCoord T (f q) s = weight T P q.1 q.2 s := by
    rw [barycentreCoord, ← point, hfp, (isCoordinates_move T q.1.2.2 (hpos q.2)).coordinate_eq]
    rfl
  have hw (s) : Continuous fun q : unitInterval ×
      {x | 1 / 2 ≤ ∑ s with P s, barycentreCoord T x s} => weight T P q.1 q.2 s := by
    have hb (s) : Continuous fun q : unitInterval ×
        {x | 1 / 2 ≤ ∑ s with P s, barycentreCoord T x s} => barycentreCoord T q.2 s :=
      (continuous_barycentreCoord T s).comp (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous fun q : unitInterval ×
        {x | 1 / 2 ≤ ∑ s with P s, barycentreCoord T x s} => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    refine Continuous.div ?_
      (continuous_const.sub (ht.mul (continuous_finsetSum _ fun s _ => hb s)))
      fun q => (denominator_pos T q.1.2.2 (hpos q.2)).ne'
    split_ifs
    · exact hb s
    · exact (continuous_const.sub ht).mul (hb s)
  have hfc : Continuous f := by
    refine T.toHomeomorph.continuous.comp (Continuous.subtype_mk (continuous_pi fun v => ?_) _)
    simp only [move, Finsupp.equivFunOnFinite_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
    exact continuous_finsetSum _ fun s _ => (hw s).smul continuous_const
  have hsum (x : M) :
      ∑ s with P s, barycentreCoord T x s + ∑ s with ¬P s, barycentreCoord T x s = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_barycentreCoord]
  have hfs (q) : ∑ s with P s, barycentreCoord T (f q) s =
      (∑ s with P s, barycentreCoord T q.2 s) /
        (1 - q.1 * ∑ s with ¬P s, barycentreCoord T q.2 s) := by
    rw [← sum_weight]
    exact Finset.sum_congr rfl fun s _ => hf q s
  have hmem (q) : f q ∈ {x | 1 / 2 ≤ ∑ s with P s, barycentreCoord T x s} := by
    rw [Set.mem_ofPred, hfs]
    refine q.2.2.trans (le_div_self (hpos q.2).le (denominator_pos T q.1.2.2 (hpos q.2)) ?_)
    exact sub_le_self _ (mul_nonneg q.1.2.1 (Finset.sum_nonneg fun s _ =>
      barycentreCoord_nonneg T q.2.1 s))
  refine ⟨⟨fun q => ⟨f q, hmem q⟩, hfc.subtype_mk hmem⟩, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · refine Subtype.ext (eq_of_barycentreCoord_eq T fun s => ?_)
    refine (hf (0, x) s).trans ?_
    simp [weight]
  · refine (hfs (1, x)).trans ?_
    have h := hsum x
    have h1 : 1 - ((1 : unitInterval) : ℝ) * ∑ s with ¬P s, barycentreCoord T x s =
        ∑ s with P s, barycentreCoord T x s := by
      rw [Set.Icc.coe_one]
      linarith
    rw [h1, div_self (hpos x).ne']
  · refine Subtype.ext (eq_of_barycentreCoord_eq T fun s => ?_)
    refine (hf (t, x) s).trans ?_
    have h : ∑ s with ¬P s, barycentreCoord T x s = 0 := by linarith [hsum x]
    rw [weight, h, mul_zero, sub_zero, div_one]
    split_ifs with hs
    · rfl
    · rw [(Finset.sum_eq_zero_iff_of_nonneg fun s _ => barycentreCoord_nonneg T x.1 s).1 h s
        (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩), mul_zero]

/-! ### The lower handlebody and the 1-skeleton -/

/-- The 1-skeleton of a triangulated space: the union of the vertices and of the edges. -/
def skeleton : Set M :=
  ⋃ s ∈ {s | s ∈ T.faces ∧ s.card ≤ 2}, T.simplex s

/-- The barycentres of the vertices and edges have the whole weight exactly on the 1-skeleton. -/
theorem sum_eq_one_iff (x : M) :
    ∑ s with s.card ≤ 2, barycentreCoord T x s = 1 ↔ x ∈ skeleton T := by
  obtain ⟨c, h, hc⟩ := exists_isCoordinates T x
  have hsum : ∑ s with s.card ≤ 2, barycentreCoord T x s +
      ∑ s with ¬s.card ≤ 2, barycentreCoord T x s = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_barycentreCoord]
  have hiff : ∑ s with s.card ≤ 2, barycentreCoord T x s = 1 ↔ ∀ s ∈ c.support, s.card ≤ 2 := by
    trans ∑ s with ¬s.card ≤ 2, barycentreCoord T x s = 0
    · constructor <;> intro h <;> linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ => barycentreCoord_nonneg T x s]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc, Finsupp.mem_support_iff, ne_eq]
    exact forall_congr' fun s => not_imp_comm
  have hv (v : Fin T.numVertices) :
      barycentricCoord T x v = ∑ s ∈ c.support with v ∈ s, c s / s.card := h.apply_eq v
  rw [hiff, skeleton, Set.mem_iUnion₂]
  constructor
  · intro h2
    obtain ⟨r, hr, hmax⟩ := exists_greatest h.support_mem.1 h.support_mem.2.2
    refine ⟨r, ⟨h.support_mem.2.1 r hr, h2 r hr⟩, (mem_simplex_iff T).2 fun v hvr => ?_⟩
    rw [hv, Finset.sum_eq_zero fun s hs => ?_]
    exact absurd (hmax s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2) hvr
  · rintro ⟨s, ⟨-, hs⟩, hx⟩ t ht
    refine (Finset.card_le_card fun v hvt => ?_).trans hs
    by_contra hvs
    have h0 := (mem_simplex_iff T).1 hx v hvs
    rw [hv, Finset.sum_eq_zero_iff_of_nonneg fun s _ => div_nonneg (h.nonneg s) (Nat.cast_nonneg _)]
      at h0
    have h1 := h0 t (Finset.mem_filter.2 ⟨ht, hvt⟩)
    rw [div_eq_zero_iff, Nat.cast_eq_zero, Finset.card_eq_zero] at h1
    exact h1.elim (Finsupp.mem_support_iff.1 ht) fun h2 => Finset.notMem_empty v (h2 ▸ hvt)

/-- The lower handlebody is a neighbourhood of the 1-skeleton. -/
theorem skeleton_subset_interior : skeleton T ⊆ interior (lowerHandlebody T) := by
  have ho : IsOpen {x : M | 1 / 2 < ∑ s with s.card ≤ 2, barycentreCoord T x s} :=
    isOpen_lt continuous_const (continuous_finsetSum _ fun s _ => continuous_barycentreCoord T s)
  have hs : {x : M | 1 / 2 < ∑ s with s.card ≤ 2, barycentreCoord T x s} ⊆ lowerHandlebody T :=
    fun x hx => Set.mem_ofPred.2 (Set.mem_ofPred.1 hx).le
  refine fun x hx => interior_maximal hs ho ?_
  rw [Set.mem_ofPred, (sum_eq_one_iff T x).2 hx]
  norm_num

/-- The upper handlebody does not meet the 1-skeleton. -/
theorem disjoint_skeleton_upper : Disjoint (skeleton T) (upperHandlebody T) := by
  refine Set.disjoint_left.2 fun x hx hu => ?_
  rw [upperHandlebody, Set.mem_ofPred] at hu
  linarith [sum_add_sum T x, (sum_eq_one_iff T x).2 hx]

/-- The lower handlebody deforms to the 1-skeleton, which stays fixed. -/
theorem exists_deformation_skeleton :
    ∃ H : C(unitInterval × lowerHandlebody T, lowerHandlebody T),
      (∀ x, H (0, x) = x) ∧ (∀ x, (H (1, x)).1 ∈ skeleton T) ∧
        ∀ t x, x.1 ∈ skeleton T → H (t, x) = x := by
  obtain ⟨H, h0, h1, h⟩ := exists_deformation T fun s => s.card ≤ 2
  exact ⟨H, h0, fun x => (sum_eq_one_iff T _).1 (h1 x), fun t x hx =>
    h t x ((sum_eq_one_iff T _).2 hx)⟩

/-- The upper handlebody deforms to the dual graph, where the barycentres of the triangles and
tetrahedra have the whole weight. -/
theorem exists_deformation_dual :
    ∃ H : C(unitInterval × upperHandlebody T, upperHandlebody T),
      (∀ x, H (0, x) = x) ∧ (∀ x, ∑ s with 3 ≤ s.card, barycentreCoord T (H (1, x)).1 s = 1) ∧
        ∀ t x, ∑ s with 3 ≤ s.card, barycentreCoord T x.1 s = 1 → H (t, x) = x :=
  exists_deformation T fun s => 3 ≤ s.card

/-- For a set of vertices in an edge `uv`, the number of its vertices. -/
theorem ite_add_ite_of_subset {ι : Type*} [DecidableEq ι] {u v : ι} (huv : u ≠ v) {s : Finset ι}
    (hs : s ⊆ {u, v}) : (if u ∈ s then 1 else 0) + (if v ∈ s then 1 else 0) = (s.card : ℝ) := by
  have h : s = ({u, v} : Finset ι).filter (· ∈ s) := by
    ext w
    rw [Finset.mem_filter]
    exact ⟨fun hw => ⟨hs hw, hw⟩, fun hw => hw.2⟩
  rw [h, Finset.card_filter, Finset.sum_pair huv, ← h]
  push_cast
  rfl

/-- The lower handlebody in the coordinates with respect to the vertices: the union, over the pairs
of vertices `u` and `v`, of the sets where `t u + t v - 2 t w` is at least one half for every other
vertex `w`. -/
theorem mem_lower_iff (hn : 2 ≤ T.numVertices) {x : M} :
    x ∈ lowerHandlebody T ↔ ∃ u v, u ≠ v ∧ ∀ w, w ≠ u → w ≠ v →
      1 / 2 ≤ barycentricCoord T x u + barycentricCoord T x v - 2 * barycentricCoord T x w := by
  obtain ⟨c, h, hc⟩ := exists_isCoordinates T x
  have hv (v : Fin T.numVertices) :
      barycentricCoord T x v = ∑ s ∈ c.support with v ∈ s, c s / s.card := h.apply_eq v
  have hL : ∑ s with s.card ≤ 2, barycentreCoord T x s = ∑ s ∈ c.support with s.card ≤ 2, c s := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_congr rfl fun s _ => by rw [hc s]]
    refine (Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_).symm
    rw [Finsupp.notMem_support_iff.1 hs, ite_self]
  have hcard {s} (hs : s ∈ c.support) : (0 : ℝ) < s.card := by
    exact_mod_cast (T.nonempty_of_mem s (h.support_mem.2.1 s hs)).card_pos
  have hch := h.support_mem.2.2
  have hsum (u v w : Fin T.numVertices) :
      barycentricCoord T x u + barycentricCoord T x v - 2 * barycentricCoord T x w =
        ∑ s ∈ c.support, c s / s.card * ((if u ∈ s then 1 else 0) + (if v ∈ s then 1 else 0) -
          2 * if w ∈ s then 1 else 0) := by
    simp only [hv, Finset.sum_filter, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  rw [lowerHandlebody, Set.mem_ofPred, hL]
  constructor
  · intro hx
    -- the simplices of the chain with at most two vertices lie in an edge, which lies in the others
    obtain ⟨u, v, huv, h2, h3⟩ : ∃ u v, u ≠ v ∧ (∀ s ∈ c.support, s.card ≤ 2 → s ⊆ {u, v}) ∧
        ∀ s ∈ c.support, 3 ≤ s.card → u ∈ s ∧ v ∈ s := by
      have hD : (c.support.filter fun s => s.card ≤ 2).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        rw [h0, Finset.sum_empty] at hx
        norm_num at hx
      obtain ⟨r, hr, hmax⟩ := exists_greatest hD
        (hch.mono fun s hs => (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).1)
      obtain ⟨hrc, hr2⟩ := Finset.mem_filter.1 hr
      obtain ⟨u, hu⟩ := T.nonempty_of_mem r (h.support_mem.2.1 r hrc)
      have hr3 : ∀ s ∈ c.support, 3 ≤ s.card → r ⊆ s := fun s hs h3 =>
        (hch.total hrc hs).resolve_right fun h' => by
          have := Finset.card_le_card h'
          omega
      by_cases h1 : ∃ v ∈ r, v ≠ u
      · obtain ⟨v, hv, hvu⟩ := h1
        have hrv : {u, v} = r := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv))
          (hr2.trans (Finset.card_pair hvu.symm).ge)
        exact ⟨u, v, hvu.symm, fun s hs h2 => hrv ▸ hmax s (Finset.mem_filter.2 ⟨hs, h2⟩),
          fun s hs h3 => ⟨hr3 s hs h3 hu, hr3 s hs h3 hv⟩⟩
      · push Not at h1
        obtain ⟨v, hvu, hv3⟩ : ∃ v, v ≠ u ∧ ∀ s ∈ c.support, 3 ≤ s.card → v ∈ s := by
          by_cases hD' : (c.support.filter fun s => 3 ≤ s.card).Nonempty
          · obtain ⟨t, ht, hmin⟩ := exists_least hD'
              (hch.mono fun s hs => (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).1)
            have ht3 := (Finset.mem_filter.1 ht).2
            obtain ⟨v, hvt, hvu⟩ := Finset.exists_mem_ne (by omega : 1 < t.card) u
            exact ⟨v, hvu, fun s hs h3 => hmin s (Finset.mem_filter.2 ⟨hs, h3⟩) hvt⟩
          · obtain ⟨v, hvu⟩ := Fintype.exists_ne_of_one_lt_card
              (by rw [Fintype.card_fin]; omega) u
            exact ⟨v, hvu, fun s hs h3 => absurd ⟨s, Finset.mem_filter.2 ⟨hs, h3⟩⟩ hD'⟩
        exact ⟨u, v, hvu.symm, fun s hs h2 => (hmax s (Finset.mem_filter.2 ⟨hs, h2⟩)).trans
          fun w hw => Finset.mem_insert.2 (Or.inl (h1 w hw)),
          fun s hs h3 => ⟨hr3 s hs h3 hu, hv3 s hs h3⟩⟩
    refine ⟨u, v, huv, fun w hwu hwv => hx.trans ?_⟩
    rw [hsum, Finset.sum_filter]
    refine Finset.sum_le_sum fun s hs => ?_
    by_cases hs2 : s.card ≤ 2
    · have hws : w ∉ s := fun hws => by
        have := h2 s hs hs2 hws
        simp [hwu, hwv] at this
      rw [if_pos hs2, ite_add_ite_of_subset huv (h2 s hs hs2), if_neg hws, mul_zero, sub_zero,
        div_mul_cancel₀ _ (hcard hs).ne']
    · obtain ⟨hu, hv⟩ := h3 s hs (by omega)
      rw [if_neg hs2, if_pos hu, if_pos hv]
      refine mul_nonneg (div_nonneg (h.nonneg s) (hcard hs).le) ?_
      split_ifs <;> norm_num
  · rintro ⟨u, v, huv, hw⟩
    by_cases hD : (c.support.filter fun s => ¬s ⊆ {u, v}).Nonempty
    · obtain ⟨r, hr, hmin⟩ := exists_least hD
        (hch.mono fun s hs => (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).1)
      obtain ⟨w, hwr, hwuv⟩ := Finset.not_subset.1 (Finset.mem_filter.1 hr).2
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hwuv
      refine (hw w hwuv.1 hwuv.2).trans ?_
      rw [hsum, Finset.sum_filter]
      refine Finset.sum_le_sum fun s hs => ?_
      by_cases hsuv : s ⊆ {u, v}
      · have hws : w ∉ s := fun hws => by
          have := hsuv hws
          simp [hwuv.1, hwuv.2] at this
        rw [if_pos ((Finset.card_le_card hsuv).trans Finset.card_le_two),
          ite_add_ite_of_subset huv hsuv, if_neg hws, mul_zero, sub_zero,
          div_mul_cancel₀ _ (hcard hs).ne']
      · rw [if_pos (hmin s (Finset.mem_filter.2 ⟨hs, hsuv⟩) hwr)]
        refine le_trans (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (h.nonneg s) (hcard hs).le) ?_)
          ?_
        · split_ifs <;> norm_num
        · split_ifs
          exacts [h.nonneg s, le_rfl]
    · rw [Finset.filter_true_of_mem fun s hs => ?_, h.sum_eq_one]
      · norm_num
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hD
        exact (Finset.card_le_card (not_not.1 (hD hs))).trans Finset.card_le_two

/-! ### Example: the 3-sphere -/

/-- The barycentre of a vertex or of an edge lies in the lower handlebody only, and the barycentre
of a triangle or of a tetrahedron in the upper one only. -/
theorem barycentre_mem_iff {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) {x : M}
    (hx : ∀ v, barycentricCoord T x v = if v ∈ s then (s.card : ℝ)⁻¹ else 0) :
    (x ∈ lowerHandlebody T ↔ s.card ≤ 2) ∧ (x ∈ upperHandlebody T ↔ 3 ≤ s.card) := by
  have hsupp : (Finsupp.single s (1 : ℝ)).support = {s} := Finsupp.support_single s one_ne_zero
  have hc : IsCoordinates T.complex.toPreAbstractSimplicialComplex (point T x)
      (Finsupp.single s (1 : ℝ)) := by
    refine ⟨?_, fun t => ?_, ?_, ?_⟩
    · rw [hsupp]
      exact ⟨Finset.singleton_nonempty s, by simpa using hs, by simp⟩
    · rw [Finsupp.single_apply]
      split_ifs <;> norm_num
    · rw [hsupp, Finset.sum_singleton, Finsupp.single_eq_same]
    · rw [hsupp, Finset.sum_singleton, Finsupp.single_eq_same, one_smul, Finset.centroid_def,
        Finset.affineCombination_eq_linear_combination _ _ _
          (s.sum_centroidWeights_eq_one_of_nonempty ℝ (T.nonempty_of_mem s hs))]
      ext v
      simp [point, hx, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have h (t : Finset (Fin T.numVertices)) : barycentreCoord T x t = if s = t then 1 else 0 := by
    rw [barycentreCoord, ← point, hc.coordinate_eq, Finsupp.single_apply]
  constructor
  · rw [lowerHandlebody, Set.mem_ofPred, Finset.sum_congr rfl fun t _ => h t, Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h2 <;> norm_num [h2]
  · rw [upperHandlebody, Set.mem_ofPred, Finset.sum_congr rfl fun t _ => h t, Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h2 <;> norm_num [h2]

/-- The 3-sphere is triangulated by the boundary of the simplex with the vertices
`-(e₀ + e₁ + e₂ + e₃), e₀, e₁, e₂, e₃`. The point over the barycentre of a simplex lies in the lower
handlebody only for a vertex or an edge, and in the upper one only for a triangle or a
tetrahedron. -/
theorem sphere_mem_iff {s : Finset (Fin 5)} (hs : s.Nonempty) (hs' : s ≠ Finset.univ)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {t : ℝ} (ht : 0 < t)
    (hx : t • (x : EuclideanSpace ℝ (Fin 4)) = ∑ i ∈ s, Manifold.simplexVertex 3 i) :
    (x ∈ lowerHandlebody (Manifold.sphereTriangulation 3) ↔ s.card ≤ 2) ∧
      (x ∈ upperHandlebody (Manifold.sphereTriangulation 3) ↔ 3 ≤ s.card) := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hy : (fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∈
      (AbstractSimplicialComplex.simplexBoundaryB 3).stdRealization :=
    Set.mem_iUnion₂.2 ⟨s, ⟨hs, hs'⟩, ⟨fun i => by dsimp only; split_ifs <;> positivity, by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ hcard.ne']⟩, fun i hi => if_neg hi⟩
  have hxy : Manifold.simplexBoundaryHomeomorphSphere 3 ⟨_, hy⟩ = x := by
    have e : ∑ i, (if i ∈ s then (s.card : ℝ)⁻¹ else 0) • Manifold.simplexVertex 3 i =
        ((s.card : ℝ)⁻¹ * t) • (x : EuclideanSpace ℝ (Fin 4)) := by
      simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.smul_sum,
        ← hx, smul_smul]
    refine Subtype.ext ((Manifold.coe_simplexBoundaryHomeomorphSphere 3 _).trans ?_)
    rw [e, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by positivity),
      inv_smul_smul₀ (by positivity)]
  refine barycentre_mem_iff (Manifold.sphereTriangulation 3) ⟨hs, hs'⟩ fun v => ?_
  rw [← hxy]
  exact congrFun (congrArg Subtype.val
    ((Manifold.sphereTriangulation 3).toHomeomorph.symm_apply_apply ⟨_, hy⟩)) v

/-- On the 3-sphere the point `(1, 1, 0, 0) / √2` over the midpoint of an edge lies in the lower
handlebody only. -/
theorem mem_lower_sphere {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : √2 • (x : EuclideanSpace ℝ (Fin 4)) = !₂[1, 1, 0, 0]) :
    x ∈ lowerHandlebody (Manifold.sphereTriangulation 3) \
      upperHandlebody (Manifold.sphereTriangulation 3) := by
  have h := sphere_mem_iff (s := {1, 2}) (by decide) (by decide) (Real.sqrt_pos.2 two_pos)
    (hx.trans (by
      ext k
      have e := Manifold.sum_smul_simplexVertex_apply 3
        (fun i => if i ∈ ({1, 2} : Finset (Fin 5)) then 1 else 0) k
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] at e
      rw [e]
      fin_cases k <;> simp))
  exact ⟨h.1.2 (by decide), fun hu => absurd (h.2.1 hu) (by decide)⟩

/-- On the 3-sphere the point `(1, 1, 1, 1) / 2` over the centre of a tetrahedron lies in the upper
handlebody only. -/
theorem mem_upper_sphere {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin 4)) = !₂[1, 1, 1, 1]) :
    x ∈ upperHandlebody (Manifold.sphereTriangulation 3) \
      lowerHandlebody (Manifold.sphereTriangulation 3) := by
  have h := sphere_mem_iff (s := {1, 2, 3, 4}) (by decide) (by decide) two_pos
    (hx.trans (by
      ext k
      have e := Manifold.sum_smul_simplexVertex_apply 3
        (fun i => if i ∈ ({1, 2, 3, 4} : Finset (Fin 5)) then 1 else 0) k
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] at e
      rw [e]
      fin_cases k <;> simp))
  exact ⟨h.2.2 (by decide), fun hl => absurd (h.1.1 hl) (by decide)⟩

/-! ### Example: a triangle -/

/-- A triangle has a point with any given coordinate between zero and one at its barycentre. -/
theorem exists_barycentreCoord_triangle {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∃ x, barycentreCoord (.ofHomeomorph (⊤ : AbstractSimplicialComplex (Fin 3))
      (Homeomorph.refl _)) x Finset.univ = a := by
  obtain ⟨y, hy, h, -⟩ := exists_triangle_point (sub_pos.2 h1) (sub_lt_self 1 h0)
  refine ⟨⟨y, hy⟩, (h _).trans ?_⟩
  rw [if_neg (by decide), if_pos rfl, sub_sub_cancel]

/-- In a triangle the barycentre of the triangle is the only one outside the 1-skeleton. -/
theorem sum_triangle (x : (⊤ : AbstractSimplicialComplex (Fin 3)).stdRealization) :
    ∑ s with 3 ≤ s.card, barycentreCoord (.ofHomeomorph ⊤ (Homeomorph.refl _)) x s =
      barycentreCoord (.ofHomeomorph ⊤ (Homeomorph.refl _)) x Finset.univ := by
  have h : (Finset.univ.filter fun s : Finset (Fin 3) => 3 ≤ s.card) = {Finset.univ} := by decide
  exact (congrArg (fun D => ∑ s ∈ D, barycentreCoord (.ofHomeomorph ⊤ (Homeomorph.refl _)) x s)
    h).trans (Finset.sum_singleton _ _)

/-- In a triangle the lower handlebody is the neighbourhood of the boundary where the coordinate at
the barycentre is at most one half. -/
theorem mem_lower_triangle_iff (x : (⊤ : AbstractSimplicialComplex (Fin 3)).stdRealization) :
    x ∈ lowerHandlebody (.ofHomeomorph ⊤ (Homeomorph.refl _)) ↔
      barycentreCoord (.ofHomeomorph ⊤ (Homeomorph.refl _)) x Finset.univ ≤ 1 / 2 := by
  rw [lowerHandlebody, Set.mem_ofPred, ← sum_triangle]
  have := sum_add_sum (.ofHomeomorph ⊤ (Homeomorph.refl _)) x
  constructor <;> intro h <;> linarith

/-- In a triangle the upper handlebody is the neighbourhood of the barycentre where the coordinate
at the barycentre is at least one half. -/
theorem mem_upper_triangle_iff (x : (⊤ : AbstractSimplicialComplex (Fin 3)).stdRealization) :
    x ∈ upperHandlebody (.ofHomeomorph ⊤ (Homeomorph.refl _)) ↔
      1 / 2 ≤ barycentreCoord (.ofHomeomorph ⊤ (Homeomorph.refl _)) x Finset.univ := by
  rw [upperHandlebody, Set.mem_ofPred, sum_triangle]

end Published2.TriangulationHandlebodiesSanity
