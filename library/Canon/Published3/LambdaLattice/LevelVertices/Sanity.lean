import Canon.Published3.LambdaLattice.LevelVertices
import Canon.LambdaLattice.PrincipalGraph.Sanity
import Canon.Lemmas.LambdaLattice.VertexLevels

/-!
# Tests for the levels of the Bratteli diagram of a λ-lattice

The vertices on level `k` correspond to the simple summands of `A 0 k`, so they are finitely many. A
level consists of the vertices two levels below and of the vertices of depth `k`. The edges of the
principal graph join neighbouring levels, and the base vertex lies on the even levels. In the
lattice of index two the levels have alternately one and two vertices; in the Temperley–Lieb
lattices level `k` has `⌊k / 2⌋ + 1` vertices.
-/

namespace Published3.TracialLattice.LevelVerticesSanity

open LambdaLattice

universe u

variable {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The vertices on level `k` correspond to the classes of minimal projections of `A 0 k`, one class
for each of its simple summands. -/
theorem nonempty_equiv (L : LambdaLattice 𝔄) (k : ℕ) :
    Nonempty (levelVertices L k ≃
      Quot fun p q : {p : 𝔄 // IsMinimalProjection (L.alg 0 k) p} =>
        ProjectionEquiv (L.alg 0 k) p.1 q.1) := by
  have hrep (v : levelVertices L k) : IsMinimalProjection (L.alg 0 k) (L.repAt k v) := by
    obtain ⟨v, t, h⟩ := v
    rw [L.repAt_eq h]
    exact L.isMinimalProjection_levelRep' v h
  refine ⟨Equiv.ofBijective (fun v => Quot.mk _ ⟨L.repAt k v, hrep v⟩) ⟨?_, fun q => ?_⟩⟩
  · rintro ⟨v, t, hv⟩ ⟨w, s, hw⟩ h
    have key : ∀ p q : {p : 𝔄 // IsMinimalProjection (L.alg 0 k) p},
        Relation.EqvGen (fun p q => ProjectionEquiv (L.alg 0 k) p.1 q.1) p q →
          ProjectionEquiv (L.alg 0 k) p.1 q.1 := by
      intro p q h
      induction h with
      | rel _ _ h => exact h
      | refl p => exact ProjectionEquiv.refl _ p.2.1 p.2.2.1
      | symm _ _ _ ih => exact ih.symm
      | trans p q r _ _ ih ih' =>
        exact ih.trans p.2.2.1.isIdempotentElem r.2.2.1.isIdempotentElem ih'
    have h' := key _ _ (Quot.eqvGen_exact h)
    refine Subtype.ext (L.eq_of_levelRep_projectionEquiv hv hw ?_)
    rwa [← L.repAt_eq hv, ← L.repAt_eq hw]
  · induction q using Quot.ind with
    | _ p =>
      obtain ⟨v, t, h, hp⟩ := L.exists_levelRep_projectionEquiv p.2
      refine ⟨⟨v, t, h⟩, Quot.sound ?_⟩
      change ProjectionEquiv (L.alg 0 k) (L.repAt k v) p.1
      rw [L.repAt_eq h]
      exact hp.symm

/-- There are finitely many vertices on each level. -/
theorem finite (L : LambdaLattice 𝔄) (k : ℕ) : (levelVertices L k).Finite :=
  L.finite_setOf_level k

/-- The vertices of depth `k + 2` are new on level `k + 2`; the others are reflections of those on
level `k`. -/
theorem levelVertices_add_two (L : LambdaLattice 𝔄) (k : ℕ) :
    levelVertices L (k + 2) = levelVertices L k ∪ {v | v.1 = k + 2} := by
  ext v
  constructor
  · rintro ⟨_ | t, h⟩
    · exact Or.inr h
    · exact Or.inl ⟨t, by omega⟩
  · rintro (⟨t, h⟩ | h)
    · exact ⟨t + 1, by omega⟩
    · exact ⟨0, h⟩

/-- On the levels `0` and `1` all vertices are new. -/
theorem levelVertices_of_lt_two (L : LambdaLattice 𝔄) {k : ℕ} (hk : k < 2) :
    levelVertices L k = {v | v.1 = k} := by
  ext v
  constructor
  · rintro ⟨t, h⟩
    change v.1 = k
    omega
  · exact fun h => ⟨0, h⟩

/-- The edges of the principal graph join vertices of neighbouring levels. -/
theorem mem_of_adj_ne_zero (L : LambdaLattice 𝔄) {k : ℕ} {v w : L.PrincipalVertex}
    (hv : v ∈ levelVertices L k) (h : L.principalGraph.adj v w ≠ 0) :
    w ∈ levelVertices L (k + 1) := by
  obtain ⟨t, ht⟩ := hv
  by_cases h1 : w.1 = v.1 + 1
  · exact ⟨t, by omega⟩
  · by_cases h2 : v.1 = w.1 + 1
    · exact ⟨t + 1, by omega⟩
    · exact absurd (L.adj_eq_zero_of_fst h1 h2) h

/-- The base vertex lies on the even levels. -/
theorem base_mem_iff (L : LambdaLattice 𝔄) (k : ℕ) :
    L.principalGraph.base ∈ levelVertices L k ↔ Even k := by
  constructor
  · rintro ⟨t, h⟩
    exact ⟨t, by rw [← h]; change 0 + 2 * t = t + t; omega⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by change 0 + 2 * t = t + t; omega⟩

/-! ### Examples -/

/-- In the lattice of index two, whose principal graph is a line of three vertices, there are two
vertices on level `2` and one on level `3`. -/
theorem ncard_indexTwo :
    (levelVertices indexTwo 2).ncard = 2 ∧ (levelVertices indexTwo 3).ncard = 1 := by
  obtain ⟨e, he⟩ := indexTwo_exists_vertexEquiv
  have key (k : ℕ) : (levelVertices indexTwo k).ncard =
      {i : Fin 3 | ∃ t, i.1 + 2 * t = k}.ncard := by
    rw [← Set.ncard_image_of_injective _ e.injective]
    congr 1
    ext i
    constructor
    · rintro ⟨v, ⟨t, h⟩, rfl⟩
      exact ⟨t, (congrArg (· + 2 * t) (he v)).trans h⟩
    · rintro ⟨t, h⟩
      refine ⟨e.symm i, ⟨t, ?_⟩, e.apply_symm_apply i⟩
      rw [← he, e.apply_symm_apply, h]
  constructor
  · rw [key, show {i : Fin 3 | ∃ t, i.1 + 2 * t = 2} = {0, 2} from ?_, Set.ncard_pair (by decide)]
    ext i
    fin_cases i
    · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨1, rfl⟩⟩
    · exact ⟨fun ⟨t, h⟩ => by dsimp at h; omega, fun h => by simp at h⟩
    · exact ⟨fun _ => Or.inr rfl, fun _ => ⟨0, rfl⟩⟩
  · rw [key, show {i : Fin 3 | ∃ t, i.1 + 2 * t = 3} = {1} from ?_, Set.ncard_singleton]
    ext i
    fin_cases i
    · exact ⟨fun ⟨t, h⟩ => by dsimp at h; omega, fun h => by simp at h⟩
    · exact ⟨fun _ => rfl, fun _ => ⟨1, rfl⟩⟩
    · exact ⟨fun ⟨t, h⟩ => by dsimp at h; omega, fun h => by simp at h⟩

/-- A λ-lattice of modulus at least `2` generated by its Jones projections has `⌊k / 2⌋ + 1`
vertices on level `k`, as many as the Temperley–Lieb algebra on `k` strands has simple modules. -/
theorem ncard_of_le_adjoin (L : LambdaLattice 𝔄)
    (hgen : ∀ k, L.alg 0 k ≤ StarAlgebra.adjoin ℂ {a | ∃ j, 1 ≤ j ∧ j + 1 ≤ k ∧ a = L.e j})
    (hd : 2 ≤ L.modulus) (k : ℕ) : (levelVertices L k).ncard = k / 2 + 1 := by
  have hinj : Function.Injective fun v : L.PrincipalVertex => v.1 := fun v w h =>
    vertex_eq_of_fst_eq_of_le_adjoin L hgen v w h
  rw [← Set.ncard_image_of_injective _ hinj,
    show (fun v : L.PrincipalVertex => v.1) '' levelVertices L k =
      ((Finset.range (k / 2 + 1)).image fun t => k - 2 * t : Finset ℕ) from ?_,
    Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
  · intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    dsimp at h
    omega
  · ext a
    simp only [Set.mem_image, Finset.coe_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨v, ⟨t, h⟩, rfl⟩
      exact ⟨t, by omega, by omega⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨v, hv⟩ := exists_vertex_of_le_adjoin L hgen hd (k - 2 * t)
      exact ⟨v, ⟨t, by omega⟩, hv⟩

end Published3.TracialLattice.LevelVerticesSanity
