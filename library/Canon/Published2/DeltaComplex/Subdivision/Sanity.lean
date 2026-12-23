import Canon.Lemmas.Links2.DeltaComplex.Circles
import Canon.Published2.DeltaComplex.Subdivision
import Canon.Published2.BarycentricSubdivision.Coordinate.Sanity
import Canon.Published2.Triangulation.Carrier.Sanity

/-!
# Tests of the barycentric subdivision of a Δ-complex

A Δ-complex has a barycentric subdivision that is a triangulation only if its simplices are
embedded. Then the barycentres of the simplices are the vertices, and the chains of faces of the
simplices span the simplices of the triangulation. The circle made of two arcs with the same ends
has the square as barycentric subdivision. The circle made of one arc has none, and a triangulation
by the same vertices and edges that is not linear in the arcs is no barycentric subdivision either.
-/

namespace Published2.DeltaComplex.SubdivisionSanity

open Topology BarycentricSubdivision Triangulation Set

variable {n : ℕ}

/-- The coordinates of a point of the standard simplex with respect to its barycentric
subdivision. -/
noncomputable def weight (t : stdSimplex ℝ (Fin (n + 1))) (s : Finset (Fin (n + 1))) : ℝ :=
  coordinate ⊤ (Finsupp.equivFunOnFinite.symm t) s

open Geometry.SimplicialComplex in
/-- A point of the standard simplex lies in the polyhedron of the full complex. -/
theorem mem_space (t : stdSimplex ℝ (Fin (n + 1))) :
    Finsupp.equivFunOnFinite.symm (t : Fin (n + 1) → ℝ) ∈
      (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))).realization.space := by
  refine (mem_space_onFinsupp_iff_support _ _).2 ⟨fun i => t.2.1 i, ?_, ?_⟩
  · rw [coordSum_eq_sum (s := Finset.univ) (by simp)]
    exact t.2.2
  · change Finset.Nonempty _
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    intro h
    refine zero_ne_one (α := ℝ) (Eq.trans ?_ t.2.2)
    exact (Finset.sum_eq_zero fun i _ => DFunLike.congr_fun h i).symm

/-- The weights of a point are carried by a chain of faces and give back the point. -/
theorem exists_weight (t : stdSimplex ℝ (Fin (n + 1))) :
    ∃ c, IsCoordinates ⊤ (Finsupp.equivFunOnFinite.symm t) c ∧ ∀ s, weight t s = c s :=
  CoordinateSanity.exists_eq_coordinate (mem_space t)

/-- The empty set has the weight zero. -/
theorem weight_empty (t : stdSimplex ℝ (Fin (n + 1))) : weight t ∅ = 0 := by
  obtain ⟨c, hc, hw⟩ := exists_weight t
  rw [hw, CoordinateSanity.weight_empty hc]

/-- The weights determine the point. -/
theorem ext_weight {t t' : stdSimplex ℝ (Fin (n + 1))} (h : ∀ s, weight t s = weight t' s) :
    t = t' := by
  obtain ⟨c, hc, hw⟩ := exists_weight t
  obtain ⟨c', hc', hw'⟩ := exists_weight t'
  obtain rfl : c = c' := Finsupp.ext fun s => by rw [← hw, h, hw']
  have := hc.sum_smul_centroid.symm.trans hc'.sum_smul_centroid
  exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective this)

open Geometry.SimplicialComplex in
/-- Every choice of weights on a chain of faces belongs to a point. -/
theorem exists_point (c : Finset (Fin (n + 1)) →₀ ℝ)
    (hc : c.support ∈ (DefectTQFT.barycentricSubdivision
      (⊤ : PreAbstractSimplicialComplex (Fin (n + 1)))).faces) (h0 : ∀ s, 0 ≤ c s)
    (h1 : ∑ s ∈ c.support, c s = 1) : ∃ t : stdSimplex ℝ (Fin (n + 1)), ∀ s, weight t s = c s := by
  obtain ⟨x, h⟩ : ∃ x, IsCoordinates ⊤ x c := ⟨_, hc, h0, h1, rfl⟩
  obtain ⟨hx0, hx1, -⟩ := (mem_space_onFinsupp_iff_support _ _).1
    (CoordinateSanity.exists_isCoordinates_iff.1 ⟨c, h⟩)
  rw [coordSum_eq_sum (s := Finset.univ) (by simp)] at hx1
  refine ⟨⟨x, hx0, hx1⟩, CoordinateSanity.coordinate_eq ?_⟩
  exact (Finsupp.equivFunOnFinite.symm_apply_apply x).symm ▸ h

/-- A point with a positive weight at the barycentre of the simplex lies in the open simplex. -/
theorem pos_of_weight_univ {t : stdSimplex ℝ (Fin (n + 1))} (h : 0 < weight t Finset.univ)
    (i : Fin (n + 1)) : 0 < t i := by
  obtain ⟨c, hc, hw⟩ := exists_weight t
  rw [hw] at h
  refine lt_of_lt_of_eq ?_ (CoordinateSanity.apply_eq hc i).symm
  refine Finset.sum_pos' (fun s _ => div_nonneg (hc.nonneg s) (Nat.cast_nonneg _))
    ⟨Finset.univ, by simpa using h.ne', div_pos h (by simp; positivity)⟩

/-- The barycentre of the simplex has the weight one at the whole simplex. -/
theorem weight_barycenter (s : Finset (Fin (n + 1))) :
    weight stdSimplex.barycenter s = if s = Finset.univ then 1 else 0 := by
  have h := CoordinateSanity.isCoordinates_centroid
    (K := (⊤ : PreAbstractSimplicialComplex (Fin (n + 1)))) Finset.univ_nonempty
  have e : Finset.centroid ℝ Finset.univ (fun v : Fin (n + 1) => Finsupp.single v (1 : ℝ)) =
      Finsupp.equivFunOnFinite.symm (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))) := by
    ext v
    rw [centroid_single_apply Finset.univ_nonempty, if_pos (Finset.mem_univ v)]
    rfl
  rw [e] at h
  rw [weight, CoordinateSanity.coordinate_eq h, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The point halfway between the barycentres of a face and of the whole simplex. -/
theorem exists_halfway {s : Finset (Fin (n + 1))} (hs : s.Nonempty) :
    ∃ t : stdSimplex ℝ (Fin (n + 1)), ∀ r, weight t r =
      (Finsupp.single s (1 / 2) + Finsupp.single Finset.univ (1 / 2) : _ →₀ ℝ) r := by
  classical
  have hsub : (Finsupp.single s (1 / 2) + Finsupp.single Finset.univ (1 / 2) : _ →₀ ℝ).support ⊆
      {s, Finset.univ} :=
    Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_single_subset
      Finsupp.support_single_subset)
  have hmem : s ∈ (Finsupp.single s (1 / 2) +
      Finsupp.single Finset.univ (1 / 2) : _ →₀ ℝ).support := by
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  refine exists_point _ ⟨⟨s, hmem⟩, fun r hr => ?_, ?_⟩ (fun r => ?_) ?_
  · rcases Finset.mem_insert.1 (hsub hr) with rfl | h
    · exact hs
    · rw [Finset.mem_singleton.1 h]
      exact Finset.univ_nonempty
  · refine IsChain.mono (Finset.coe_subset.2 hsub) ?_
    rw [Finset.coe_pair]
    exact IsChain.pair (Finset.subset_univ s)
  · simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [Finset.sum_subset (Finset.subset_univ _) fun r _ hr => Finsupp.notMem_support_iff.1 hr]
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    norm_num

variable {X : Type*} [TopologicalSpace X] {K : DeltaComplexStructure X} {T : TriangulationB X}

/-- Different faces of a simplex have different vertices of the subdivision as barycentres. -/
theorem injOn_vertex {α : K.simplex n} {v : Finset (Fin (n + 1)) → Fin T.numVertices}
    (hv : ∀ t i, barycentricCoord T (K.charMap n α t) i = ∑ s with v s = i, weight t s) :
    InjOn v {s | s.Nonempty} := by
  classical
  intro s hs s' hs' h
  obtain ⟨t, ht⟩ := exists_halfway hs
  obtain ⟨t', ht'⟩ := exists_halfway hs'
  have key : K.charMap n α t = K.charMap n α t' := by
    refine T.toHomeomorph.symm.injective (Subtype.ext (funext fun i => ?_))
    refine (hv t i).trans (Eq.trans ?_ (hv t' i).symm)
    simp_rw [ht, ht', Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, h]
  have hpos : ∀ r : Finset (Fin (n + 1)), 0 < (Finsupp.single r (1 / 2) +
      Finsupp.single Finset.univ (1 / 2) : _ →₀ ℝ) Finset.univ := fun r => by
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_true]
    split_ifs <;> norm_num
  have e := K.injOn_charMap n α (pos_of_weight_univ ((hpos s).trans_eq (ht _).symm))
    (pos_of_weight_univ ((hpos s').trans_eq (ht' _).symm)) key
  have hw := (ht s).symm.trans ((congrArg (weight · s) e).trans (ht' s))
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_true, add_left_inj] at hw
  by_contra hne
  rw [if_neg (Ne.symm hne)] at hw
  norm_num at hw

/-- Only a Δ-complex with embedded simplices has a triangulation as barycentric subdivision. -/
theorem injective_charMap (h : IsBarycentricSubdivision K T) (α : K.simplex n) :
    Function.Injective (K.charMap n α) := by
  classical
  obtain ⟨v, hv⟩ := h n α
  intro t t' htt'
  refine ext_weight fun s => ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [weight_empty, weight_empty]
  have hsum : ∀ r : stdSimplex ℝ (Fin (n + 1)),
      barycentricCoord T (K.charMap n α r) (v s) = weight r s := fun r => by
    rw [hv r (v s)]
    refine Finset.sum_eq_single_of_mem s (by simp) fun u hu hus => ?_
    rcases u.eq_empty_or_nonempty with rfl | hu'
    · exact weight_empty r
    · exact absurd (injOn_vertex hv hu' hs (Finset.mem_filter.1 hu).2) hus
  rw [← hsum t, ← hsum t', htt']

/-- The weights are nonnegative. -/
theorem weight_nonneg (t : stdSimplex ℝ (Fin (n + 1))) (s : Finset (Fin (n + 1))) :
    0 ≤ weight t s := by
  obtain ⟨c, hc, hw⟩ := exists_weight t
  exact (hc.nonneg s).trans_eq (hw s).symm

/-- The smallest simplex of the triangulation that contains a point is spanned by the vertices at
the faces for which the point has a positive weight. -/
theorem carrier_charMap {α : K.simplex n} {v : Finset (Fin (n + 1)) → Fin T.numVertices}
    (hv : ∀ t i, barycentricCoord T (K.charMap n α t) i = ∑ s with v s = i, weight t s)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    carrier T (K.charMap n α t) = (Finset.univ.filter fun s => weight t s ≠ 0).image v := by
  classical
  ext i
  rw [carrier, Finset.mem_filter, hv t i, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, Finset.mem_filter]
  rw [Ne, Finset.sum_eq_zero_iff_of_nonneg fun s _ => weight_nonneg t s]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, exists_prop]
  exact exists_congr fun s => and_comm

/-- Every simplex of a triangulation is the smallest one that contains some point. -/
theorem exists_carrier_eq {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    ∃ x, carrier T x = s := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast (T.nonempty_of_mem s hs).card_pos.ne'
  let p : Fin T.numVertices → ℝ := fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0
  have hp : p ∈ ⋃ s ∈ T.faces, AbstractSimplicialComplex.closedFace s := by
    refine mem_iUnion₂.2 ⟨s, hs, ⟨fun i => ?_, ?_⟩, fun i hi => if_neg hi⟩
    · change 0 ≤ if i ∈ s then (s.card : ℝ)⁻¹ else 0
      split_ifs <;> positivity
    · change ∑ i, (if i ∈ s then (s.card : ℝ)⁻¹ else 0) = 1
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ hcard]
  refine ⟨T.toHomeomorph ⟨p, hp⟩, Finset.ext fun i => ?_⟩
  rw [TriangulationCarrierTests.mem_carrier, barycentricCoord, Homeomorph.symm_apply_apply]
  change (if i ∈ s then (s.card : ℝ)⁻¹ else 0) ≠ 0 ↔ i ∈ s
  split_ifs with h <;> simp [h, hcard]

/-- The simplices of the barycentric subdivision of a Δ-complex are those of the barycentric
subdivisions of its simplices: they are spanned by the vertices at chains of faces of a simplex. -/
theorem exists_vertex_mem_faces_iff (h : IsBarycentricSubdivision K T) :
    ∃ v : ∀ n, K.simplex n → Finset (Fin (n + 1)) → Fin T.numVertices,
      ∀ s, s ∈ T.faces ↔ ∃ n α, ∃ c ∈ (DefectTQFT.barycentricSubdivision
        (⊤ : PreAbstractSimplicialComplex (Fin (n + 1)))).faces, s = c.image (v n α) := by
  classical
  choose v hv using h
  refine ⟨v, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := exists_carrier_eq hs
    obtain ⟨⟨n, α⟩, ⟨t, -, rfl⟩, -⟩ := K.existsUnique_mem x
    obtain ⟨c, hc, hw⟩ := exists_weight t
    refine ⟨n, α, c.support, hc.support_mem, (carrier_charMap (hv n α) t).trans ?_⟩
    congr 1
    ext r
    simp [hw]
  · rintro ⟨n, α, c, hc, rfl⟩
    have hcard : (c.card : ℝ) ≠ 0 := by exact_mod_cast hc.1.card_pos.ne'
    have happ : ∀ r, (Finsupp.indicator c fun _ _ => (c.card : ℝ)⁻¹) r =
        if r ∈ c then (c.card : ℝ)⁻¹ else 0 := fun r => by
      rw [Finsupp.indicator_apply, dite_eq_ite]
    have hsupp : (Finsupp.indicator c fun _ _ => (c.card : ℝ)⁻¹).support = c := by
      ext r
      rw [Finsupp.mem_support_iff, happ]
      split_ifs with hr <;> simp [hr, hcard]
    obtain ⟨t, ht⟩ := exists_point (Finsupp.indicator c fun _ _ => (c.card : ℝ)⁻¹)
      (by rwa [hsupp]) (fun r => by rw [happ]; split_ifs <;> positivity) (by
        rw [hsupp, Finset.sum_congr rfl fun r hr => (happ r).trans (if_pos hr), Finset.sum_const,
          nsmul_eq_mul, mul_inv_cancel₀ hcard])
    have := TriangulationCarrierTests.carrier_mem T (K.charMap n α t)
    rw [carrier_charMap (hv n α) t] at this
    convert this using 2
    ext r
    rw [Finset.mem_filter, ht r, happ]
    by_cases hr : r ∈ c <;> simp [hr, hcard]

/-- The barycentre of each simplex of the Δ-complex is a vertex of the subdivision, and this is a
bijection of the simplices with the vertices. -/
theorem exists_equiv_vertices (h : IsBarycentricSubdivision K T) :
    ∃ e : (Σ n, K.simplex n) ≃ Fin T.numVertices, ∀ p,
      K.charMap p.1 p.2 stdSimplex.barycenter = T.vertex (e p) := by
  classical
  choose v hv using h
  have hmap : ∀ p : Σ n, K.simplex n, K.charMap p.1 p.2 stdSimplex.barycenter =
      T.vertex (v p.1 p.2 Finset.univ) := fun p => by
    refine TriangulationCarrierTests.barycentricCoord_injective T (funext fun i => ?_)
    rw [hv, TriangulationCarrierTests.barycentricCoord_vertex, Finset.sum_filter]
    refine (Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _) fun s _ hs => ?_).trans ?_
    · rw [← weight, weight_barycenter, if_neg hs, ite_self]
    · rw [← weight, weight_barycenter, if_pos rfl]
      exact if_congr eq_comm rfl rfl
  refine ⟨Equiv.ofBijective (fun p => v p.1 p.2 Finset.univ) ⟨fun p q h => ?_, fun i => ?_⟩, hmap⟩
  · have hpos : ∀ {n : ℕ} (i : Fin (n + 1)),
        0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))) i := fun i =>
       pos_of_weight_univ (by rw [weight_barycenter, if_pos rfl]; exact zero_lt_one) i
    exact (K.existsUnique_mem (K.charMap p.1 p.2 stdSimplex.barycenter)).unique ⟨_, hpos, rfl⟩
      ⟨_, hpos, (hmap q).trans ((congrArg T.vertex h).symm.trans (hmap p).symm)⟩
  · obtain ⟨⟨n, α⟩, ⟨t, ht, hx⟩, -⟩ := K.existsUnique_mem (T.vertex i)
    refine ⟨⟨n, α⟩, ?_⟩
    have hc := carrier_charMap (hv n α) t
    rw [hx, TriangulationCarrierTests.carrier_vertex] at hc
    obtain ⟨c, hw, hwt⟩ := exists_weight t
    have hi : ∀ s ∈ c.support, s.Nonempty ∧ v n α s = i := fun s hs => by
      have hs' : weight t s ≠ 0 := by rwa [hwt, ← Finsupp.mem_support_iff]
      refine ⟨Finset.nonempty_iff_ne_empty.2 fun h0 => hs' (h0 ▸ weight_empty t), ?_⟩
      refine Finset.mem_singleton.1 (hc ▸ Finset.mem_image_of_mem _ ?_)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ s, hs'⟩
    obtain ⟨r, hr⟩ := hw.support_mem.1
    have huniv : r = Finset.univ := Finset.eq_univ_of_forall fun j => by
      obtain ⟨s, hs, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        ((CoordinateSanity.apply_eq hw j).symm.trans_ne (ht j).ne')
      obtain ⟨hs, hjs⟩ := Finset.mem_filter.1 hs
      rwa [injOn_vertex (hv n α) (hi r hr).1 (hi s hs).1 ((hi r hr).2.trans (hi s hs).2.symm)]
    exact (congrArg (v n α) huniv).symm.trans (hi r hr).2

/-- The weights have sum one. -/
theorem sum_weight (t : stdSimplex ℝ (Fin (n + 1))) : ∑ s, weight t s = 1 := by
  obtain ⟨c, hc, hw⟩ := exists_weight t
  simp_rw [hw]
  rw [← hc.sum_eq_one]
  exact (Finset.sum_subset (Finset.subset_univ _) fun s _ hs =>
    Finsupp.notMem_support_iff.1 hs).symm

/-- The weights of the points of a segment. -/
theorem weight_segment (t : stdSimplex ℝ (Fin 2)) :
    weight t {0} = max 0 (t 0 - t 1) ∧ weight t {1} = max 0 (t 1 - t 0) ∧
      weight t Finset.univ = 2 * min (t 0) (t 1) := by
  have h := fun {s : Finset (Fin 2)} => CoordinateSanity.coordinate_eq_iInf_sub_iSup (mem_space t)
    (s := s)
  refine ⟨?_, ?_, ?_⟩
  · let : Unique {w : Fin 2 // w ∉ ({0} : Finset (Fin 2))} := ⟨⟨⟨1, by decide⟩⟩, by decide⟩
    refine (h (Finset.singleton_nonempty 0)).trans ?_
    rw [ciInf_unique, ciSup_unique, Finset.card_singleton, Nat.cast_one, one_mul]
    rfl
  · let : Unique {w : Fin 2 // w ∉ ({1} : Finset (Fin 2))} := ⟨⟨⟨0, by decide⟩⟩, by decide⟩
    refine (h (Finset.singleton_nonempty 1)).trans ?_
    rw [ciInf_unique, ciSup_unique, Finset.card_singleton, Nat.cast_one, one_mul]
    rfl
  · refine (h Finset.univ_nonempty).trans ?_
    have : IsEmpty {w : Fin 2 // w ∉ (Finset.univ : Finset (Fin 2))} := ⟨fun w => w.2 (by simp)⟩
    rw [Real.iSup_of_isEmpty, sub_zero, Finset.card_univ, Fintype.card_fin]
    have : ⨅ v : (Finset.univ : Finset (Fin 2)), t v = min (t 0) (t 1) := by
      have hb : BddBelow (range fun v : (Finset.univ : Finset (Fin 2)) => t v) :=
        (finite_range _).bddBelow
      have : Nonempty (Finset.univ : Finset (Fin 2)) := ⟨⟨0, by simp⟩⟩
      refine le_antisymm (le_min (ciInf_le hb ⟨0, by simp⟩) (ciInf_le hb ⟨1, by simp⟩))
        (le_ciInf fun v => ?_)
      obtain ⟨v, hv⟩ := v
      fin_cases v
      exacts [min_le_left _ _, min_le_right _ _]
    refine congrArg₂ (· * ·) (by norm_num) ?_
    refine (congrArg (max 0) this).trans (max_eq_right (le_min (t.2.1 0) (t.2.1 1)))

/-- The corner of the square at the barycentre of a face of an edge. -/
def corner (a : Fin 2) (s : Finset (Fin 2)) : Fin 4 :=
  if s = {0} then 0 else if s = {1} then 1 else Fin.natAdd 2 a

/-- A sum over the sets of vertices of a segment. -/
theorem sum_subsets (f : Finset (Fin 2) → ℝ) : ∑ s, f s = f ∅ + f {0} + f {1} + f Finset.univ := by
  have : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The coordinates in the square of a point of an arc. -/
theorem arcFun_eq_sum (a : Fin 2) (t : stdSimplex ℝ (Fin 2)) (i : Fin 4) :
    arcFun a t i = ∑ s with corner a s = i, weight t s := by
  obtain ⟨h0, h1, h2⟩ := weight_segment t
  have e0 : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
  have e1 : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
  rw [Finset.sum_filter, sum_subsets, h0, h1, h2, weight_empty]
  fin_cases a <;> fin_cases i <;> simp [corner, arcFun, e0, e1]

/-- The coordinates in the square of an end of the arcs. -/
theorem vertex_eq_sum (a : Fin 2) (t : stdSimplex ℝ (Fin 1)) (i : Fin 4) :
    arcFun 0 (stdSimplex.vertex a) i =
      ∑ s : Finset (Fin 1) with Fin.castLE (by decide) a = i, weight t s := by
  rw [arcFun_vertex, Finset.sum_filter]
  split_ifs with h
  · rw [sum_weight, ← h, Pi.single_eq_same]
  · rw [Finset.sum_const_zero, Pi.single_eq_of_ne (Ne.symm h)]

/-- The square is the barycentric subdivision of the circle made of two arcs. -/
theorem isBarycentricSubdivision_twoArcs : IsBarycentricSubdivision twoArcs square
  | 0, a => ⟨fun _ => (Fin.castLE (by decide) (a : Fin 2) : Fin 4), fun t i => vertex_eq_sum a t i⟩
  | 1, a => ⟨corner a, fun t i => arcFun_eq_sum a t i⟩
  | _ + 2, a => a.elim

/-! ### Examples -/

/-- The edge of this circle is closed, and so the barycentric subdivision is no triangulation. -/
theorem not_isBarycentricSubdivision_loop (T : TriangulationB (AddCircle (1 : ℝ))) :
    ¬IsBarycentricSubdivision loop T := fun h => by
  have hinj := injective_charMap (n := 1) h (0 : Fin 1)
  have h01 : (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 2)) = stdSimplex.vertex 1 := by
    refine hinj ?_
    change (((stdSimplex.vertex 0 : stdSimplex ℝ (Fin 2)) 1 : ℝ) : AddCircle (1 : ℝ)) =
      (((stdSimplex.vertex 1 : stdSimplex ℝ (Fin 2)) 1 : ℝ) : AddCircle (1 : ℝ))
    exact (AddCircle.coe_period 1).symm
  exact zero_ne_one (stdSimplex.vertex_injective h01)

/-- But its edges are not linear in the arcs, and so it is not the barycentric subdivision. -/
theorem not_isBarycentricSubdivision_stretchedSquare :
    ¬IsBarycentricSubdivision twoArcs stretchedSquare := by
  intro h
  obtain ⟨v, hv⟩ : ∃ v : Finset (Fin 2) → Fin 4, ∀ (t : stdSimplex ℝ (Fin 2)) (i : Fin 4),
      (stretchHomeomorph.symm (twoArcsMap 1 (0 : Fin 2) t)).1 i = ∑ s with v s = i, weight t s :=
    h 1 (0 : Fin 2)
  obtain ⟨t, ht0, ht1⟩ := exists_segment (r := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨w0, w1, w2⟩ := weight_segment t
  obtain ⟨y, hy⟩ := stretchHomeomorph.surjective (twoArcsMap 1 (0 : Fin 2) t)
  have hc := hv t 0
  rw [← hy, Homeomorph.symm_apply_apply] at hc
  have e0 : y.1 0 * (y.1 0 + y.1 1) = max 0 (t 0 - t 1) := congrFun (congrArg Subtype.val hy) 0
  have e1 : y.1 1 * (y.1 0 + y.1 1) = max 0 (t 1 - t 0) := congrFun (congrArg Subtype.val hy) 1
  rw [Finset.sum_filter, sum_subsets, weight_empty, w0, w1, w2] at hc
  rw [ht0, ht1] at hc e0 e1
  norm_num at hc e0 e1
  rcases e1 with e1 | e1
  · rw [e1, add_zero] at e0
    split_ifs at hc <;> rw [hc] at e0 <;> norm_num at e0
  · rw [e1, mul_zero] at e0
    norm_num at e0

end Published2.DeltaComplex.SubdivisionSanity
