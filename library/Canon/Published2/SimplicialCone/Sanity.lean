import Canon.Published2.SimplicialCone
import Canon.Topology.PiecewiseLinear.Triangulated
import Canon.Lemmas.SimplicialComplex.OnFinsupp

/-!
# Tests for the cone over the realisation of an abstract simplicial complex

* The cone consists of the origin and the positive multiples of the points of the realisation.
* The realisation is the slice of the cone in which the coordinates sum to one.
* The cone over a complex with more simplices is larger, and the complex can be recovered from it.
* The cone over the complex of all nonempty finite sets is the positive orthant.
* The cone over two points is a pair of half-lines: it does not contain `(1, 1)`.
-/

namespace Published2.SimplicialCone.Sanity

open Geometry.SimplicialComplex

variable {V : Type*} [DecidableEq V] {K L : PreAbstractSimplicialComplex V}

/-- The realisation is the slice of the cone in which the coordinates sum to one. -/
theorem mem_space {x : V →₀ ℝ} :
    x ∈ K.realization.space ↔ x ∈ cone K ∧ x.sum (fun _ r => r) = 1 := by
  rw [mem_space_onFinsupp]
  constructor
  · rintro ⟨s, hs, h0, h1, h2⟩
    have hxs : x.support ⊆ s := fun v hv => by
      by_contra h
      exact Finsupp.mem_support_iff.1 hv (h2 v h)
    have hsum : x.sum (fun _ r => r) = 1 := by
      rw [← h1]
      exact Finset.sum_subset hxs fun v _ hv => Finsupp.notMem_support_iff.1 hv
    refine ⟨⟨h0, x.support.eq_empty_or_nonempty.imp id fun h => ?_⟩, hsum⟩
    exact (K.isRelLowerSet_faces hs).2 hxs h
  · rintro ⟨⟨h0, h⟩, h1⟩
    refine ⟨x.support, h.resolve_left fun h => ?_, h0, h1, fun v => Finsupp.notMem_support_iff.1⟩
    rw [Finsupp.sum, h, Finset.sum_empty] at h1
    exact zero_ne_one h1

omit [DecidableEq V] in
/-- The cone is closed under multiplication by non-negative numbers. -/
theorem smul_mem {x : V →₀ ℝ} (hx : x ∈ cone K) {t : ℝ} (ht : 0 ≤ t) : t • x ∈ cone K := by
  refine ⟨fun v => mul_nonneg ht (hx.1 v), ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · exact .inl (by simp)
  · rw [Finsupp.support_smul_eq ht.ne']
    exact hx.2

/-- The cone consists of the origin and the positive multiples of the points of the realisation. -/
theorem mem_cone {x : V →₀ ℝ} :
    x ∈ cone K ↔ x = 0 ∨ ∃ t : ℝ, 0 < t ∧ ∃ p ∈ K.realization.space, x = t • p := by
  constructor
  · refine fun hx => or_iff_not_imp_left.2 fun h => ?_
    have ht : 0 < x.sum (fun _ r => r) :=
      Finset.sum_pos (fun v hv => (hx.1 v).lt_of_ne (Finsupp.mem_support_iff.1 hv).symm)
        (Finsupp.support_nonempty_iff.2 h)
    refine ⟨_, ht, (x.sum fun _ r => r)⁻¹ • x,
      mem_space.2 ⟨smul_mem hx (inv_nonneg.2 ht.le), ?_⟩, (smul_inv_smul₀ ht.ne' x).symm⟩
    rw [Finsupp.sum_smul_index fun _ => rfl, ← Finsupp.mul_sum]
    exact inv_mul_cancel₀ ht.ne'
  · rintro (rfl | ⟨t, ht, p, hp, rfl⟩)
    · exact ⟨fun _ => le_rfl, .inl rfl⟩
    · exact smul_mem (mem_space.1 hp).1 ht.le

/-- The cone over one complex lies in the cone over another exactly when the first is a subcomplex
of the second. -/
theorem cone_subset_cone : cone K ⊆ cone L ↔ K.faces ⊆ L.faces := by
  constructor
  · intro h s hs
    have hs' : (Finsupp.indicator s fun _ _ => (1 : ℝ)).support = s := by
      ext v
      rw [Finsupp.mem_support_iff, Finsupp.indicator_apply]
      simp
    have := (h (⟨fun v => ?_, .inr (hs'.symm ▸ hs)⟩ :
      (Finsupp.indicator s fun _ _ => (1 : ℝ)) ∈ cone K)).2
    · rw [hs'] at this
      exact this.resolve_left (K.isRelLowerSet_faces hs).1.ne_empty
    · rw [Finsupp.indicator_apply]
      split_ifs <;> norm_num
  · exact fun h x hx => ⟨hx.1, hx.2.imp id fun hx => h hx⟩

omit [DecidableEq V] in
/-- The cone over the complex of all nonempty finite sets is the positive orthant. -/
theorem cone_top : cone (⊤ : PreAbstractSimplicialComplex V) = {x | ∀ v, 0 ≤ x v} :=
  Set.ext fun x => and_iff_left_of_imp fun _ => x.support.eq_empty_or_nonempty.imp id id

/-- The complex of two points. -/
def pair : PreAbstractSimplicialComplex (Fin 2) where
  faces := {{0}, {1}}
  isRelLowerSet_faces := by
    rintro s (rfl | rfl)
    all_goals
      refine ⟨Finset.singleton_nonempty _, fun t ht ht' => ?_⟩
      obtain rfl := (Finset.subset_singleton_iff.1 ht).resolve_left ht'.ne_empty
      simp

/-- The cone over two points is a pair of half-lines. -/
theorem mem_cone_pair {x : Fin 2 →₀ ℝ} :
    x ∈ cone pair ↔ (0 ≤ x 0 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ 0 ≤ x 1) := by
  have h : x ∈ cone pair ↔ (∀ v, 0 ≤ x v) ∧ x.support ∈ ({∅, {0}, {1}} : Set (Finset (Fin 2))) :=
    Iff.rfl
  simp only [h, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.ext_iff, Fin.forall_fin_two,
    Finsupp.mem_support_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h | h | h⟩ <;> simp_all
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> simp [h0, h1, em]

end Published2.SimplicialCone.Sanity
