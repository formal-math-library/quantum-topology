import Canon.Published2.SurgeryQuadruple
import Canon.Lemmas.Links2.UnknotQuadruple

/-!
# Tests for the Heegaard quadruple of the surgery exact triangle

On the torus the circle `y = 0`, the meridian `x = 0` and two framings of the unknot are such a
quadruple exactly if the second framing is the first one with the meridian added. The three families
that change may be permuted cyclically, and they determine the number of components.
-/

namespace Published2.SurgeryQuadrupleSanity

open FloerAnalysis FloerAnalysis.FramedUnknot UnknotQuadruple

/-- For the unknot with the framing `m` the last family is the framing `m + 1` and no other one. -/
theorem isSurgeryQuadruple_unknot_iff (m k : ℤ) (n : ℕ) :
    IsSurgeryQuadruple curveA curveB (curveC m) (framing k) point n ↔ n = 1 ∧ k = m + 1 := by
  have hprod (h : IsUnit (k - m)) : algebraicIntersection (curveB 0) (curveC m 0) *
      algebraicIntersection (curveC m 0) (framing k 0) *
        algebraicIntersection (framing k 0) (curveB 0) = m - k := by
    rw [algebraicIntersection_curveB_curveC, algebraicIntersection_framings h,
      algebraicIntersection_framing_curveB]
    ring
  constructor
  · rintro ⟨h1, h2, -, -, L, hL, h⟩
    obtain rfl := (FramedUnknot.isTwoHandleTriple_iff m n).1 h1
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hL
    obtain ⟨j, l, hp⟩ := h i (Finset.mem_singleton_self i)
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Subsingleton.elim l 0,
      hprod (isUnit_sub_of_isTwoHandleTriple h2)] at hp
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    have hu : IsUnit (m + 1 - m) := by simp
    refine ⟨(FramedUnknot.isTwoHandleTriple_iff m 1).2 rfl, isTwoHandleTriple_framings hu,
      isTwoHandleTriple_meridian _, ?_, {0}, rfl, fun i _ => ⟨0, 0, ?_⟩⟩
    · simp only [circleSet_fin_one]
      exact inter_curveB_framings m _
    · rw [Subsingleton.elim i 0, hprod hu]
      ring

/-- Disjoint circles have the intersection number zero. -/
theorem algebraicIntersection_eq_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {γ γ' : Circle → S} (h : Disjoint (Set.range γ) (Set.range γ')) :
    algebraicIntersection γ γ' = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero fun p hp => ?_
  exact absurd ⟨_, ⟨p.1, rfl⟩, p.2, hp.symm⟩ (Set.not_nonempty_iff_eq_empty.2
    (Set.disjoint_iff_inter_eq_empty.1 h))

/-- The families of the three manifolds may be permuted cyclically. -/
theorem rotate {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d n : ℕ}
    {a b c e : Fin d → Circle → S} {z : S} (h : IsSurgeryQuadruple a b c e z n) :
    IsSurgeryQuadruple a c e b z n := by
  obtain ⟨h1, h2, h3, h4, L, hL, h⟩ := h
  have ⟨_, σ, _, _, hσ, _⟩ := h1
  refine ⟨h2, h3, h1, ?_, L.map σ.toEmbedding, by rw [Finset.card_map, hL], fun j hj => ?_⟩
  · rw [← h4]
    ext p
    simp only [Set.mem_inter_iff]
    tauto
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    obtain ⟨j, k, hp⟩ := h i hi
    obtain rfl : j = σ i := by
      by_contra hne
      rw [algebraicIntersection_eq_zero (hσ i j hne), zero_mul, zero_mul] at hp
      norm_num at hp
    exact ⟨k, i, by rw [← hp]; simp only [Equiv.coe_toEmbedding]; ring⟩

end Published2.SurgeryQuadrupleSanity
