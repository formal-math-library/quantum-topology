/-
Tests for the open star of a simplex.
-/
import Canon.Lemmas.Links3.SimplicialComplex.OpenStar
import Canon.Lemmas.Triangulation.Realization
import Canon.Published3.SimplicialComplex.OpenStar

/-!
# Tests for the open star

The open star of a simplex `s` consists of the points whose barycentric coordinates at the vertices
of `s` are positive.  So it is open and it is the intersection of the open stars of the vertices of
`s`; the open stars of all vertices cover the complex.  Its closure is the closed star, the union of
the simplices that have `s` as a face.  The open star of an end of a segment is the segment without
the other end. In the standard realisation, which has the basis vectors as vertices, it is the union
of the interiors of the simplices that contain `s`.
-/

namespace Published3.OpenStarSanity

open AbstractSimplicialComplex

variable {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) (s : Finset V)

/-- The open star of `s` consists of the points with positive coordinates at the vertices of `s`. -/
theorem mem_openStar_iff (x : K.stdRealization) : x ∈ openStar K s ↔ ∀ v ∈ s, 0 < x.1 v := by
  classical
  constructor
  · rintro ⟨t, -, hst, h⟩ v hv
    exact (h v).1 (hst hv)
  · intro h
    obtain ⟨t, ht, hx⟩ := Set.mem_iUnion₂.1 x.2
    have hpos : ∀ v, x.1 v ≠ 0 → 0 < x.1 v := fun v hv => lt_of_le_of_ne (hx.1.1 v) hv.symm
    refine ⟨Finset.univ.filter fun v => x.1 v ≠ 0, (K.isRelLowerSet_faces ht).2 (fun v hv => ?_) ?_,
      fun v hv => ?_, fun v => ⟨fun hv => hpos v (Finset.mem_filter.1 hv).2, fun hv => ?_⟩⟩
    · by_contra hvt
      exact (Finset.mem_filter.1 hv).2 (hx.2 v hvt)
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      have h1 := hx.1.2
      rw [Finset.sum_eq_zero fun v hv => not_not.1 (hne hv)] at h1
      exact zero_ne_one h1
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ v, (h v hv).ne'⟩
    · by_contra hne
      exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, hne⟩)

/-- The open star is open in the realisation. -/
theorem isOpen_openStar : IsOpen (openStar K s) := by
  have h : openStar K s = ⋂ v ∈ s, {x | 0 < x.1 v} := by
    ext x
    rw [mem_openStar_iff, Set.mem_iInter₂]
    rfl
  rw [h]
  exact isOpen_biInter_finset fun v _ =>
    isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)

/-- The open star of a simplex is the intersection of the open stars of its vertices. -/
theorem openStar_eq_iInter : openStar K s = ⋂ v ∈ s, openStar K {v} := by
  ext x
  simp [mem_openStar_iff]

/-- The open stars of the vertices cover the complex. -/
theorem iUnion_openStar : ⋃ v, openStar K {v} = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨t, -, hx⟩ := Set.mem_iUnion₂.1 x.2
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.1.2.trans_ne one_ne_zero)
  exact Set.mem_iUnion.2 ⟨v, (mem_openStar_iff K {v} x).2 fun w hw => by
    rw [Finset.mem_singleton.1 hw]
    exact lt_of_le_of_ne (hx.1.1 v) hv.symm⟩

/-- The closure of the open star of `s` is the closed star: the union of the closed simplices that
have `s` as a face. -/
theorem closure_openStar :
    closure (openStar K s) = {x | ∃ t ∈ K.faces, s ⊆ t ∧ x.1 ∈ closedFace t} := by
  apply Set.Subset.antisymm
  · have h : {x : K.stdRealization | ∃ t ∈ K.faces, s ⊆ t ∧ x.1 ∈ closedFace t} =
        ⋃ t ∈ {t | t ∈ K.faces ∧ s ⊆ t}, Subtype.val ⁻¹' closedFace t := by
      ext x
      rw [Set.mem_iUnion₂]
      exact ⟨fun ⟨t, ht, hst, hx⟩ => ⟨t, ⟨ht, hst⟩, hx⟩, fun ⟨t, ⟨ht, hst⟩, hx⟩ => ⟨t, ht, hst, hx⟩⟩
    rw [h]
    refine closure_minimal (fun x ⟨t, ht, hst, hx⟩ => Set.mem_iUnion₂.2 ⟨t, ⟨ht, hst⟩, ?_⟩)
      ((Set.toFinite _).isClosed_biUnion fun t _ =>
        (isCompact_closedFace t).isClosed.preimage continuous_subtype_val)
    refine ⟨(realization_subset_stdSimplex K) x.2, fun v hv => (hx v).2 hv⟩
  · classical
    rintro x ⟨t, ht, hst, hx⟩
    have hne : (0 : ℝ) < t.card := Nat.cast_pos.2 (Finset.card_pos.2 (K.isRelLowerSet_faces ht).1)
    have hb : (fun v => if v ∈ t then (t.card : ℝ)⁻¹ else 0) ∈ closedFace t := by
      refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => if_neg hv⟩
      · dsimp only
        split_ifs
        exacts [(inv_pos.2 hne).le, le_rfl]
      · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          mul_inv_cancel₀ hne.ne']
    have h01 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
      ⟨Nat.one_div_pos_of_nat, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α :=
        ℝ)])⟩
    refine mem_closure_iff_seq_limit.2 ⟨fun n => ⟨(1 - 1 / ((n : ℝ) + 1)) • x.1 + (1 / ((n : ℝ) +
      1)) •
        fun v => if v ∈ t then (t.card : ℝ)⁻¹ else 0, closedFace_subset_realization K ht
      (convex_closedFace t hx hb (sub_nonneg.2 (h01 n).2) (h01 n).1.le (sub_add_cancel _ _))⟩,
      fun n => ?_, tendsto_subtype_rng.2 ?_⟩
    · refine (mem_openStar_iff K s _).2 fun v hv => ?_
      have h1 : 0 ≤ (1 - 1 / ((n : ℝ) + 1)) * x.1 v :=
        mul_nonneg (sub_nonneg.2 (h01 n).2) (hx.1.1 v)
      have h2 : 0 < 1 / ((n : ℝ) + 1) * (t.card : ℝ)⁻¹ := mul_pos (h01 n).1 (inv_pos.2 hne)
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, if_pos (hst hv)] using
        add_pos_of_nonneg_of_pos h1 h2
    · have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h).smul_const x.1).add (h.smul_const
        fun v => if v ∈ t then (t.card : ℝ)⁻¹ else 0)

/-- The open star of a vertex agrees with `AbstractSimplicialComplex.openStarB`, the set of the
points whose coordinate at the vertex is positive. -/
theorem openStar_singleton (v : V) : openStar K {v} = K.openStarB v := by
  ext x
  rw [mem_openStar_iff]
  exact ⟨fun h => h v (Finset.mem_singleton_self v), fun h w hw => by rwa [Finset.mem_singleton.1
    hw]⟩

/-! ### The segment -/

/-- The segment: two vertices and all non-empty sets of vertices. -/
def segment : AbstractSimplicialComplex (Fin 2) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩
  singleton_mem := Finset.singleton_nonempty

/-- The open star of an end of the segment is the segment without the other end. -/
theorem mem_openStar_segment (x : segment.stdRealization) :
    x ∈ openStar segment {0} ↔ x.1 ≠ Pi.single 1 1 := by
  have hx := realization_subset_stdSimplex segment x.2
  have hsum : x.1 0 + x.1 1 = 1 := by rw [← hx.2, Fin.sum_univ_two]
  rw [mem_openStar_iff]
  constructor
  · intro h h1
    have h0 := h 0 (Finset.mem_singleton_self 0)
    rw [h1, Pi.single_eq_of_ne zero_ne_one] at h0
    exact lt_irrefl _ h0
  · intro h v hv
    rw [Finset.mem_singleton.1 hv]
    refine lt_of_le_of_ne (hx.1 0) fun h0 => h (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · rw [Pi.single_eq_of_ne zero_ne_one, ← h0]
    · rw [Pi.single_eq_same]
      linarith

/-- The open star is the one in the standard realisation of the complex, which has the basis vectors
as vertices. -/
theorem mem_openStar_iff_onFinsupp [DecidableEq V] (x : K.stdRealization) :
    x ∈ openStar K s ↔ Finsupp.equivFunOnFinite.symm x.1 ∈ Published2.OpenStar.openStar
      (Geometry.SimplicialComplex.onFinsupp K.toPreAbstractSimplicialComplex)
        (s.image fun v => Finsupp.single v 1) :=
  Published3.mem_openStar_iff K s x

end Published3.OpenStarSanity
