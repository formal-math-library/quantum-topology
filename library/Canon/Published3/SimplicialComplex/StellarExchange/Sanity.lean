/-
Tests for stellar exchanges and bistellar moves.
-/
import Canon.Published3.SimplicialComplex.StellarExchange
import Canon.Lemmas.Links3.SimplicialComplex.ClosedSimplex
import Canon.Lemmas.Links3.SimplicialComplex.StellarEquivalence
import Canon.Published3.SimplicialComplex.Join.Sanity

/-!
# Tests for stellar exchanges and bistellar moves
-/

namespace Published3

namespace StellarExchangeSanity

open PreAbstractSimplicialComplex

variable {V : Type*}

/-! ### Boundaries of simplices -/

/-- The boundary of an edge consists of its two ends. -/
theorem faces_simplexBoundary_pair [DecidableEq V] {a b : V} (h : a ≠ b) :
    (simplexBoundary {a, b}).faces = {{a}, {b}} := by
  ext t
  simp only [simplexBoundary, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, ht⟩
    have hc := Finset.card_lt_card ht
    rw [Finset.card_pair h] at hc
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 hc) hn.card_pos)
    simpa using ht.1
  · rintro (rfl | rfl)
    all_goals
      refine ⟨Finset.singleton_nonempty _, Finset.ssubset_iff_subset_ne.2 ⟨by simp, fun h' => ?_⟩⟩
      have := congrArg Finset.card h'
      rw [Finset.card_pair h, Finset.card_singleton] at this
      omega

/-- The boundary of a simplex with `n` vertices has `2 ^ n - 2` simplices. -/
theorem ncard_faces_simplexBoundary [DecidableEq V] (A : Finset V) (hA : A.Nonempty) :
    (simplexBoundary A).faces.ncard = 2 ^ A.card - 2 := by
  have : (simplexBoundary A).faces = ((A.powerset.erase A).erase ∅ : Finset (Finset V)) := by
    ext t
    simp only [simplexBoundary, Set.mem_ofPred_eq, Finset.coe_erase, Finset.mem_coe,
      Set.mem_sdiff, Finset.mem_powerset, Set.mem_singleton_iff, Finset.ssubset_iff_subset_ne,
      Finset.nonempty_iff_ne_empty]
    tauto
  rw [this, Set.ncard_coe_finset, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
    Finset.card_powerset, Nat.sub_sub]
  · simp
  · simp [hA.ne_empty.symm]

/-- The boundary of a point has no simplices. -/
theorem simplexBoundary_singleton (a : V) : simplexBoundary {a} = ⊥ := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => iff_of_false (fun h => ?_) id)
  have := Finset.card_lt_card h.2
  rw [Finset.card_singleton, Nat.lt_one_iff, Finset.card_eq_zero] at this
  exact h.1.ne_empty this

/-- The maximal simplices of the boundary of a simplex are its facets. -/
theorem mem_faces_simplexBoundary_iff [DecidableEq V] (A t : Finset V) :
    t ∈ (simplexBoundary A).faces ↔ t.Nonempty ∧ ∃ a ∈ A, t ⊆ A.erase a := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    obtain ⟨a, ha, hat⟩ := Finset.exists_of_ssubset h
    exact ⟨a, ha, Finset.subset_erase.2 ⟨h.1, hat⟩⟩
  · rintro ⟨a, ha, h⟩
    exact lt_of_le_of_lt h (Finset.erase_ssubset ha)

/-- The standard realisation of the boundary of the simplex on `0, …, n` is the boundary of the
standard `n`-simplex. -/
theorem realization_simplexBoundary (n : ℕ) :
    (simplexBoundary (Finset.univ : Finset (Fin (n + 1)))).realization =
      Geometry.SimplicialComplex.stdSimplexBoundary n := by
  refine congrArg Geometry.SimplicialComplex.onFinsupp (PreAbstractSimplicialComplex.ext ?_)
  ext t
  simp [simplexBoundary, Finset.ssubset_univ_iff]

/-! ### Joins of boundaries -/

variable [DecidableEq V]

/-- The boundary of the simplex on `A ∪ B` is the union of the balls `∂A * B` and `A * ∂B`, which
have the intersection `∂A * ∂B`. -/
theorem simplexBoundary_union {A B : Finset V} (h : Disjoint A B) (hA : A.Nonempty)
    (hB : B.Nonempty) :
    join (simplexBoundary A) (closedSimplex B) ⊔ join (closedSimplex A) (simplexBoundary B) =
        simplexBoundary (A ∪ B) ∧
      join (simplexBoundary A) (closedSimplex B) ⊓ join (closedSimplex A) (simplexBoundary B) =
        join (simplexBoundary A) (simplexBoundary B) := by
  have hc (A s : Finset V) : s = ∅ ∨ s ∈ (closedSimplex A).faces ↔ s ⊆ A := by
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp
    · simp [closedSimplex, hn, hn.ne_empty]
  have hs (s t u : Finset V) : s \ t ⊆ u ↔ s ⊆ t ∪ u := sdiff_le_iff
  have hb (A B : Finset V) (h : Disjoint A B) (hA : A.Nonempty) (t : Finset V) (ht : t.Nonempty) :
      t ∈ (join (simplexBoundary A) (closedSimplex B)).faces ↔ ¬ A ⊆ t ∧ t ⊆ A ∪ B := by
    rw [mem_join_simplexBoundary_iff hA _ ht, hc, hs]
    exact Set.disjoint_left.2 fun x hx hxA =>
      Finset.disjoint_left.1 h hxA (Finset.singleton_subset_iff.1 hx.2)
  have hd (t : Finset V) (ht : t.Nonempty) :
      t ∈ (join (simplexBoundary A) (simplexBoundary B)).faces ↔
        ¬ A ⊆ t ∧ ¬ B ⊆ t ∧ t ⊆ A ∪ B := by
    have h1 : Disjoint ((simplexBoundary B).vertices) A := Set.disjoint_left.2 fun x hx hxA =>
      Finset.disjoint_left.1 h hxA (Finset.singleton_subset_iff.1 hx.2.1)
    have h2 : t \ A = ∅ ∨ t \ A ∈ (simplexBoundary B).faces ↔ t \ A ⊂ B := by
      rcases (t \ A).eq_empty_or_nonempty with h0 | h0
      · simpa [h0] using hB
      · simp [simplexBoundary, h0, h0.ne_empty]
    rw [mem_join_simplexBoundary_iff hA h1 ht, h2, ssubset_iff_subset_not_subset,
      hs, Finset.subset_sdiff, and_iff_left h.symm]
    tauto
  constructor <;> refine SetLike.ext fun t => ?_ <;> by_cases ht : t.Nonempty
  · have h1 : t ∈ simplexBoundary (A ∪ B) ↔ ¬ (A ⊆ t ∧ B ⊆ t) ∧ t ⊆ A ∪ B := by
      rw [← Finset.union_subset_iff]
      exact (and_iff_right ht).trans (ssubset_iff_subset_not_subset.trans and_comm)
    have h2 := hb B A h.symm hB t ht
    rw [JoinSanity.join_comm, Finset.union_comm] at h2
    rw [h1]
    exact (or_congr (hb A B h hA t ht) h2).trans (by tauto)
  · exact iff_of_false (fun h => ht (PreAbstractSimplicialComplex.isRelLowerSet_faces _ h).1)
      fun h => ht h.1
  · have h2 := hb B A h.symm hB t ht
    rw [JoinSanity.join_comm, Finset.union_comm] at h2
    exact ((and_congr (hb A B h hA t ht) h2).trans (by tauto)).trans (hd t ht).symm
  · exact iff_of_false (fun h => ht (PreAbstractSimplicialComplex.isRelLowerSet_faces _ h).1)
      fun h => ht (PreAbstractSimplicialComplex.isRelLowerSet_faces _ h).1

/-! ### Stellar exchanges -/

variable {K : PreAbstractSimplicialComplex V} {A B : Finset V}

/-- The simplices of `L` are those of the link `∂B * L` of `A` that are disjoint from `B`. -/
theorem union_mem_iff_of_link_eq (h : IsExchangePair K A B) {L : PreAbstractSimplicialComplex V}
    (hL : Disjoint L.vertices B) (hK : K.link A = join (simplexBoundary B) L) {t : Finset V}
    (hA : Disjoint t A) (hB : Disjoint t B) : A ∪ t ∈ K.faces ↔ t = ∅ ∨ t ∈ L.faces := by
  rw [← eq_empty_or_mem_link_iff h.mem hA, hK]
  rcases t.eq_empty_or_nonempty with rfl | hn
  · simp
  · have : ¬ B ⊆ t := fun h' => by
      obtain ⟨x, hx⟩ := h.nonempty
      exact Finset.disjoint_left.1 hB (h' hx) hx
    rw [mem_join_simplexBoundary_iff h.nonempty hL hn, Finset.sdiff_eq_self_of_disjoint hB,
      and_iff_right this]
    simp [hn.ne_empty]

/-- The exchange `κ(A, B)` removes the simplices with the face `A`, which make up the inside of
`A * ∂B * L`, and puts in `∂A * B * L`. -/
theorem mem_exchange_iff_join (h : IsExchangePair K A B) {L : PreAbstractSimplicialComplex V}
    (hL : Disjoint L.vertices B) (hK : K.link A = join (simplexBoundary B) L) (t : Finset V) :
    t ∈ (exchange K A B).faces ↔ t ∈ K.faces ∧ ¬ A ⊆ t ∨
      t ∈ (join (simplexBoundary A) (join (closedSimplex B) L)).faces := by
  refine or_congr Iff.rfl ?_
  have hLA (u : Finset V) (hu : u ∈ L.faces) : Disjoint u A := by
    have : u ∈ (K.link A).faces := hK ▸ Or.inl (Or.inr hu)
    exact this.2.1
  have hv : Disjoint ((join (closedSimplex B) L).vertices) A := by
    refine Set.disjoint_left.2 fun x hx hxA => ?_
    obtain ⟨-, a, b, ha, hb, hab⟩ := mem_join_iff.1 hx
    have hx' : x ∈ a ∪ b := hab ▸ Finset.mem_singleton_self x
    rcases Finset.mem_union.1 hx' with h' | h'
    · rcases ha with rfl | ha
      · simp at h'
      · exact Finset.disjoint_left.1 h.disjoint hxA (ha.2 h')
    · rcases hb with rfl | hb
      · simp at h'
      · exact Finset.disjoint_left.1 (hLA b hb) h' hxA
  have hj (u : Finset V) : u = ∅ ∨ u ∈ (join (closedSimplex B) L).faces ↔
      u \ B = ∅ ∨ u \ B ∈ L.faces := by
    constructor
    · rintro (rfl | hu)
      · simp
      · obtain ⟨-, a, b, ha, hb, rfl⟩ := mem_join_iff.1 hu
        have ha' : a \ B = ∅ := by
          rcases ha with rfl | ha
          · simp
          · exact Finset.sdiff_eq_empty_iff_subset.2 ha.2
        have hb' : b \ B = b := by
          rcases hb with rfl | hb
          · simp
          · exact Finset.sdiff_eq_self_of_disjoint (disjoint_of_mem_faces hL hb)
        rwa [Finset.union_sdiff_distrib, ha', hb', Finset.empty_union]
    · intro h'
      refine u.eq_empty_or_nonempty.imp_right fun hn => mem_join_iff.2
        ⟨hn, u ∩ B, u \ B, ?_, h', ?_⟩
      · exact (u ∩ B).eq_empty_or_nonempty.imp_right fun h => ⟨h, Finset.inter_subset_right⟩
      · rw [Finset.union_comm, Finset.sdiff_union_inter]
  rcases t.eq_empty_or_nonempty with rfl | hn
  · exact iff_of_false (fun h' => Finset.not_nonempty_empty h'.1) fun h' =>
      Finset.not_nonempty_empty (PreAbstractSimplicialComplex.isRelLowerSet_faces _ h').1
  · rw [mem_join_simplexBoundary_iff (K.isRelLowerSet_faces h.mem).1 hv hn, hj, sdiff_sdiff_left,
      Finset.sup_eq_union]
    refine (and_iff_right hn).trans
      (and_congr_right fun _ => union_mem_iff_of_link_eq h hL hK ?_ ?_)
    · exact Finset.sdiff_disjoint.mono_right Finset.subset_union_left
    · exact Finset.sdiff_disjoint.mono_right Finset.subset_union_right

/-- The link of the new simplex `B` after the exchange `κ(A, B)` is `∂A * L`. -/
theorem link_exchange (h : IsExchangePair K A B) {L : PreAbstractSimplicialComplex V}
    (hL : Disjoint L.vertices B) (hK : K.link A = join (simplexBoundary B) L) :
    (exchange K A B).link B = join (simplexBoundary A) L := by
  have hA := (K.isRelLowerSet_faces h.mem).1
  have hLA : Disjoint L.vertices A := Set.disjoint_left.2 fun x hx hxA => by
    have : {x} ∈ (K.link A).faces := hK ▸ Or.inl (Or.inr hx)
    exact Finset.disjoint_left.1 this.2.1 (Finset.mem_singleton_self x) hxA
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
  rcases t.eq_empty_or_nonempty with rfl | hn
  · exact iff_of_false (fun h' => Finset.not_nonempty_empty h'.1) fun h' =>
      Finset.not_nonempty_empty (PreAbstractSimplicialComplex.isRelLowerSet_faces _ h').1
  rw [mem_join_simplexBoundary_iff hA hLA hn]
  by_cases ht : Disjoint t B
  · have h1 : t \ (A ∪ B) = t \ A := by
      rw [← Finset.sup_eq_union, ← sdiff_sdiff_left]
      exact Finset.sdiff_eq_self_of_disjoint (ht.mono_left Finset.sdiff_subset)
    have h2 := h.union_mem_exchange_iff t
    rw [h1, union_mem_iff_of_link_eq h hL hK Finset.sdiff_disjoint
      (ht.mono_left Finset.sdiff_subset), Finset.union_comm] at h2
    exact (and_iff_right hn).trans ((and_iff_right ht).trans h2)
  · refine iff_of_false (fun h' => ht h'.2.1) fun h' => ht ?_
    rw [← Finset.sdiff_union_inter t A, Finset.disjoint_union_left]
    refine ⟨?_, h.disjoint.mono_left Finset.inter_subset_right⟩
    exact h'.2.elim (fun h0 => h0 ▸ Finset.disjoint_empty_left B) (disjoint_of_mem_faces hL)

/-- The exchange `κ(A, B)` is undone by the exchange `κ(B, A)`. -/
theorem isExchangePair_symm (h : IsExchangePair K A B) :
    IsExchangePair (exchange K A B) B A ∧ exchange (exchange K A B) B A = K :=
  ⟨h.symm, h.exchange_exchange⟩

/-- The exchange `κ(A, {b})` with a new vertex `b` is the stellar subdivision at the simplex `A`. -/
theorem exchange_point_eq_stellarSubdivision (hA : A ∈ K.faces) {b : V} (hb : b ∉ K.vertices) :
    IsExchangePair K A {b} ∧ exchange K A {b} = K.stellarSubdivisionB A b :=
  ⟨isExchangePair_singleton hA hb, exchange_singleton hA hb⟩

/-- Before and after an exchange `κ(A, B)` the complexes have a common stellar subdivision, at `A`
and at `B`. -/
theorem stellarSubdivision_exchange (h : IsExchangePair K A B) (a : V) :
    (exchange K A B).stellarSubdivisionB B a = K.stellarSubdivisionB A a :=
  (h.stellarSubdivisionB_eq a).symm

/-- The square with the corners `0`, `1`, `2`, `3` and the diagonal from `0` to `2`. -/
def square : PreAbstractSimplicialComplex (Fin 4) :=
  closedSimplex {0, 1, 2} ⊔ closedSimplex {0, 2, 3}

/-- The simplices of the square. -/
theorem mem_square_iff (t : Finset (Fin 4)) :
    t ∈ square.faces ↔ t.Nonempty ∧ (t ⊆ {0, 1, 2} ∨ t ⊆ {0, 2, 3}) :=
  and_or_left.symm

/-- The flip of the diagonal of a square is a bistellar move in dimension two. -/
theorem isBistellarPair_square : IsBistellarPair 2 square {0, 2} {1, 3} := by
  refine ⟨?_, by decide, ?_, PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_), by decide⟩
  · rw [mem_square_iff]
    decide
  · rw [mem_square_iff]
    decide
  · simp only [link, simplexBoundary, Set.mem_ofPred_eq, mem_square_iff]
    decide +revert

/-- The flip replaces the diagonal from `0` to `2` by the one from `1` to `3`. -/
theorem exchange_square :
    exchange square {0, 2} {1, 3} = closedSimplex {0, 1, 3} ⊔ closedSimplex {1, 2, 3} := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
  have : t ∈ (closedSimplex {0, 1, 3} ⊔ closedSimplex {1, 2, 3} :
      PreAbstractSimplicialComplex (Fin 4)).faces ↔ t.Nonempty ∧ (t ⊆ {0, 1, 3} ∨ t ⊆ {1, 2, 3}) :=
    and_or_left.symm
  simp only [exchange, Set.mem_union, Set.mem_ofPred_eq, mem_square_iff, this]
  clear this
  decide +revert

/-- In the boundary of a tetrahedron the edge from `0` to `2` cannot be flipped, because the edge
from `1` to `3` is there already. -/
theorem not_isExchangePair_tetrahedron :
    ¬ IsExchangePair (simplexBoundary (Finset.univ : Finset (Fin 4))) {0, 2} {1, 3} :=
  fun h => h.notMem ⟨by decide, by decide⟩

/-- A point is put on the diagonal of the square by an exchange that is no bistellar move. -/
theorem isExchangePair_diagonal :
    IsExchangePair (closedSimplex {0, 1, 2} ⊔ closedSimplex {0, 2, 3} :
        PreAbstractSimplicialComplex ℕ) {0, 2} {4} ∧
      ∀ n, ¬ IsBistellarPair n (closedSimplex {0, 1, 2} ⊔ closedSimplex {0, 2, 3} :
        PreAbstractSimplicialComplex ℕ) {0, 2} {4} := by
  constructor
  · refine isExchangePair_singleton (Or.inl ⟨by decide, by decide⟩) ?_
    rintro (h | h) <;> exact absurd h.2 (by decide)
  · intro n h
    have h1 : {1} ∈ (link (closedSimplex {0, 1, 2} ⊔ closedSimplex {0, 2, 3} :
        PreAbstractSimplicialComplex ℕ) {0, 2}).faces :=
      ⟨by decide, by decide, Or.inl ⟨by decide, by decide⟩⟩
    rw [h.link_eq] at h1
    exact absurd h1.2 (by decide)

/-! ### Bistellar moves -/

/-- One complex arises from another by a bistellar move of dimension `n` exactly when it arises by
an exchange of a bistellar pair. -/
theorem isBistellarMoveOfDim_iff_exists {n : ℕ} {L : PreAbstractSimplicialComplex V} :
    K.IsBistellarMoveOfDim n L ↔ ∃ A B, IsBistellarPair n K A B ∧ L = exchange K A B :=
  isBistellarMoveOfDim_iff

/-- The bistellar pairs are the exchange pairs for which the link of `A` has no simplices outside
`∂B`, with `n + 2` vertices in all. -/
theorem isBistellarPair_iff {n : ℕ} : IsBistellarPair n K A B ↔ IsExchangePair K A B ∧
    (∀ t ∈ (K.link A).faces, t ⊆ B) ∧ A.card + B.card = n + 2 := by
  constructor
  · refine fun h => ⟨h.isExchangePair, fun t ht => ?_, h.card_add_card⟩
    rw [h.link_eq] at ht
    exact ht.2.1
  · rintro ⟨h, h1, h2⟩
    refine ⟨h.mem, h.nonempty, h.notMem, PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_), h2⟩
    obtain ⟨L, hL, hK⟩ := h.exists_link_eq
    constructor
    · intro ht
      have hn := ht.1
      refine ⟨hn, (h1 t ht), fun hB => ?_⟩
      rw [hK] at ht
      exact ((mem_join_simplexBoundary_iff h.nonempty hL hn).1 ht).1 hB
    · intro ht
      rw [hK]
      exact Or.inl (Or.inl ht)

/-- The inverse of a bistellar move is a bistellar move. -/
theorem isBistellarPair_symm {n : ℕ} (h : IsBistellarPair n K A B) :
    IsBistellarPair n (exchange K A B) B A := by
  have h' := h.isExchangePair
  have hj (A : Finset V) : join (simplexBoundary A) ⊥ = simplexBoundary A := JoinSanity.join_bot _
  refine ⟨h'.symm.mem, h'.symm.nonempty, h'.symm.notMem, ?_, by rw [add_comm, h.card_add_card]⟩
  rw [link_exchange h' (L := ⊥) (by simp [vertices, Bot.bot])
    (h.link_eq.trans (hj B).symm), hj]

/-! ### Equivalences -/

/-- A stellar subdivision puts `∂A * a * L` in the place of the star `A * L` of a simplex `A` with
the link `L`, where `a` is a new vertex. -/
theorem isStellarStep_iff_join {L : PreAbstractSimplicialComplex V} :
    IsStellarStep K L ↔ ∃ A ∈ K.faces, ∃ a ∉ K.vertices, ∀ t, t ∈ L.faces ↔ t ∈ K.faces ∧ ¬ A ⊆ t ∨
      t ∈ (join (simplexBoundary A) (join (closedSimplex {a}) (K.link A))).faces := by
  refine exists_congr fun A => and_congr_right fun hA => exists_congr fun a =>
    and_congr_right fun ha => ?_
  have hl : K.link A = join (simplexBoundary {a}) (K.link A) := by
    rw [simplexBoundary_singleton, JoinSanity.join_comm, JoinSanity.join_bot]
  have hd : Disjoint (K.link A).vertices ({a} : Finset V) := by
    rw [Finset.coe_singleton, Set.disjoint_singleton_right]
    exact fun h => ha (mem_vertices_iff.2 ⟨_, h.2.2, by simp⟩)
  rw [← exchange_singleton hA ha]
  refine ⟨fun h t => h ▸ mem_exchange_iff_join (isExchangePair_singleton hA ha) hd hl t,
    fun h => PreAbstractSimplicialComplex.ext (Set.ext fun t => (h t).trans
      (mem_exchange_iff_join (isExchangePair_singleton hA ha) hd hl t).symm)⟩

/-- A stellar exchange leads to a stellar equivalent complex. -/
theorem stellarEquivalent_exchange [Infinite V] (hK : K.faces.Finite) (h : IsExchangePair K A B) :
    StellarEquivalent K (exchange K A B) :=
  (stellarEquivalent_iff_exchanges hK).2 (.single ⟨hK, Or.inl ⟨A, B, h, rfl⟩⟩)

/-- Isomorphic finite complexes are stellar equivalent. -/
theorem stellarEquivalent_of_isIsomorphic [Infinite V] {L : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (h : K.IsIsomorphic L) : StellarEquivalent K L := by
  obtain ⟨π, rfl⟩ := exists_perm_of_isIsomorphic hK h
  exact ⟨hK, eqvGen_map hK π⟩

/-- Whatever is stellar equivalent to a finite complex is finite. -/
theorem finite_of_stellarEquivalent [Infinite V] {L : PreAbstractSimplicialComplex V}
    (h : StellarEquivalent K L) : L.faces.Finite := by
  have hK := h.1
  rw [stellarEquivalent_iff_exchanges hK] at h
  induction h with
  | refl => exact hK
  | tail _ h ih =>
    obtain ⟨hX, ⟨A, B, h, rfl⟩ | ⟨π, rfl⟩⟩ := h
    · exact finite_exchange hX
    · exact hX.image _

/-- Stellar equivalence is an equivalence relation on the finite complexes. -/
theorem equivalence_stellarEquivalent [Infinite V] :
    Equivalence fun K L : {K : PreAbstractSimplicialComplex V // K.faces.Finite} =>
      StellarEquivalent K.1 L.1 :=
  ⟨fun K => ⟨K.2, .refl _⟩, fun {_ L} h => ⟨L.2, h.2.symm⟩,
    fun {K _ _} h h' => ⟨K.2, h.2.trans _ _ _ h'.2⟩⟩

/-- Bistellar equivalence is an equivalence relation on the finite complexes. -/
theorem equivalence_bistellarEquivalent [Infinite V] (n : ℕ) :
    Equivalence fun K L : {K : PreAbstractSimplicialComplex V // K.faces.Finite} =>
      BistellarEquivalent n K.1 L.1 := by
  have : Std.Symm fun X Y : PreAbstractSimplicialComplex V => X.faces.Finite ∧
      (X.IsBistellarMoveOfDim n Y ∨ ∃ π : Equiv.Perm V, Y = X.map π) := ⟨fun X Y h => by
    obtain ⟨hX, h | ⟨π, rfl⟩⟩ := h
    · obtain ⟨A, B, hAB, rfl⟩ := isBistellarMoveOfDim_iff.1 h
      exact ⟨finite_exchange hX, Or.inl (isBistellarMoveOfDim_iff.2
        ⟨B, A, isBistellarPair_symm hAB, hAB.isExchangePair.exchange_exchange.symm⟩)⟩
    · refine ⟨hX.image _, Or.inr ⟨π.symm, ?_⟩⟩
      rw [map_map, Equiv.symm_comp_self]
      exact map_refl.symm⟩
  refine ⟨fun K => (bistellarEquivalent_iff_steps K.2).2 .refl, fun {K L} h => ?_,
    fun {K L M} h h' => ?_⟩
  · rw [bistellarEquivalent_iff_steps K.2] at h
    exact (bistellarEquivalent_iff_steps L.2).2 (Std.Symm.symm _ _ h)
  · rw [bistellarEquivalent_iff_steps K.2] at h ⊢
    exact h.trans ((bistellarEquivalent_iff_steps L.2).1 h')

/-- Isomorphic finite complexes are bistellar equivalent in every dimension. -/
theorem bistellarEquivalent_of_isIsomorphic [Infinite V] (n : ℕ)
    {L : PreAbstractSimplicialComplex V} (hK : K.faces.Finite) (h : K.IsIsomorphic L) :
    BistellarEquivalent n K L :=
  ⟨hK, K, .refl, h⟩

/-- For pure complexes of dimension `n`, such as combinatorial `n`-manifolds, bistellar equivalence
in dimension `n` is bistellar equivalence by moves of any dimensions. -/
theorem bistellarEquivalent_iff_of_pure [Infinite V] {n : ℕ}
    {L : PreAbstractSimplicialComplex V}
    (hK : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n + 1) :
    BistellarEquivalent n K L ↔ PreAbstractSimplicialComplex.BistellarEquivalent K L := by
  constructor
  · intro h
    refine ⟨h.1, Relation.ReflTransGen.mono (fun X Y h => h.2.imp_left fun h => ?_) _ _
      ((bistellarEquivalent_iff_steps h.1).1 h)⟩
    obtain ⟨A, B, hA, hB, hd, hB', hl, -, rfl⟩ := h
    refine ⟨A, B, ⟨hA, hB, hd, hB', fun t ht hAt => ?_⟩, rfl⟩
    have := Set.ext_iff.1 hl t
    simp only [link, Set.mem_ofPred_eq, ht, hAt.symm, true_and] at this
    rw [Finset.union_comm, this]
  · rintro ⟨hf, h⟩
    rw [bistellarEquivalent_iff_steps hf]
    suffices L.faces.Finite ∧ (∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = n + 1) ∧
        Relation.ReflTransGen (fun X Y => X.faces.Finite ∧
          (X.IsBistellarMoveOfDim n Y ∨ ∃ π : Equiv.Perm V, Y = X.map π)) K L from this.2.2
    induction h with
    | refl => exact ⟨hf, hK, .refl⟩
    | @tail X Y _ h ih =>
      obtain ⟨hX, hp, ih⟩ := ih
      rcases h with ⟨A, B, h, rfl⟩ | ⟨π, rfl⟩
      · have hm : X.IsBistellarMoveOfDim n (X.bistellarFlip A B) := by
          refine ⟨A, B, h.1, h.2.1, h.2.2.1, h.2.2.2.1, Set.ext fun t => ?_,
            card_add_card_of_pure hp h, rfl⟩
          have := h.2.2.2.2 t
          rw [Finset.union_comm] at this
          constructor
          · rintro ⟨ht, hAt, h'⟩
            exact ⟨ht, (this ht hAt.symm).1 h'⟩
          · rintro ⟨ht, h'⟩
            have hAt := h.2.2.1.mono_right h'.subset
            exact ⟨ht, hAt.symm, (this ht hAt).2 h'⟩
        refine ⟨?_, pure_bistellarFlip hp h, ih.tail ⟨hX, Or.inl hm⟩⟩
        obtain ⟨A', B', -, h'⟩ := isBistellarMoveOfDim_iff.1 hm
        exact h' ▸ finite_exchange hX
      · refine ⟨hX.image _, ?_, ih.tail ⟨hX, Or.inr ⟨π, rfl⟩⟩⟩
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨t, ht, hst, hc⟩ := hp s hs
        exact ⟨_, ⟨t, ht, rfl⟩, Finset.image_subset_image hst,
          (Finset.card_image_of_injective _ π.injective).trans hc⟩

/-- Complexes that are bistellar equivalent are stellar equivalent. -/
theorem stellarEquivalent_of_bistellarEquivalent [Infinite V] {n : ℕ}
    {L : PreAbstractSimplicialComplex V} (h : BistellarEquivalent n K L) :
    StellarEquivalent K L := by
  rw [stellarEquivalent_iff_exchanges h.1]
  refine Relation.ReflTransGen.mono (fun X Y h => ⟨h.1, h.2.imp_left fun h => ?_⟩) _ _
    ((bistellarEquivalent_iff_steps h.1).1 h)
  obtain ⟨A, B, hAB, rfl⟩ := isBistellarMoveOfDim_iff.1 h
  exact ⟨A, B, hAB.isExchangePair, rfl⟩

/-- Stellar equivalence keeps the dimension: if the simplices of a complex have at most `d`
vertices, then so have those of every equivalent complex. -/
theorem card_le_of_stellarEquivalent [Infinite V] {L : PreAbstractSimplicialComplex V}
    (h : StellarEquivalent K L) {d : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ d) :
    ∀ s ∈ L.faces, s.card ≤ d := by
  rw [stellarEquivalent_iff_exchanges h.1] at h
  induction h with
  | refl => exact hK
  | @tail X Y _ h ih =>
    obtain ⟨-, ⟨A, B, h, rfl⟩ | ⟨π, rfl⟩⟩ := h
    · rintro s (hs | ⟨-, hA, hs⟩)
      · exact ih s hs.1
      obtain ⟨b, hb⟩ := h.nonempty
      have h1 : A ∪ (B.erase b ∪ s \ (A ∪ B)) ∈ X.faces := by
        rw [h.union_mem_iff]
        refine ⟨fun h' => ?_, ?_⟩
        · have := h' hb
          simp [hb] at this
        · have : (B.erase b ∪ s \ (A ∪ B)) \ (A ∪ B) = s \ (A ∪ B) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
            tauto
          rwa [this]
      refine le_trans ?_ (ih _ h1)
      have hd : Disjoint (B.erase b) (s \ (A ∪ B)) :=
        (Finset.sdiff_disjoint.mono_right ((Finset.erase_subset b B).trans
          Finset.subset_union_right)).symm
      have hd' : Disjoint A (B.erase b ∪ s \ (A ∪ B)) := by
        rw [Finset.disjoint_union_right]
        exact ⟨h.disjoint.mono_right (Finset.erase_subset b B),
          (Finset.sdiff_disjoint.mono_right Finset.subset_union_left).symm⟩
      rw [Finset.card_union_of_disjoint hd', Finset.card_union_of_disjoint hd,
        Finset.card_erase_of_mem hb]
      have h2 : (s ∩ A).card < A.card := Finset.card_lt_card
        ⟨Finset.inter_subset_right, fun h' => hA fun x hx => (Finset.mem_inter.1 (h' hx)).1⟩
      have h3 : s.card ≤ (s ∩ A).card + (s ∩ B).card + (s \ (A ∪ B)).card := by
        refine le_trans (Finset.card_le_card (t := s ∩ A ∪ s ∩ B ∪ s \ (A ∪ B)) fun x hx => ?_)
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have h4 : (s ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      have h5 : 0 < B.card := Finset.card_pos.2 h.nonempty
      omega
    · rintro _ ⟨s, hs, rfl⟩
      exact Finset.card_image_le.trans (ih s hs)

/-- A point is not stellar equivalent to a segment. -/
theorem not_stellarEquivalent_point_segment :
    ¬ StellarEquivalent (closedSimplex {0} : PreAbstractSimplicialComplex ℕ)
      (closedSimplex {0, 1}) := fun h =>
  absurd (card_le_of_stellarEquivalent h (d := 1) (fun _ hs => Finset.card_le_card hs.2) {0, 1}
    ⟨by decide, by decide⟩) (by decide)

/-- On a segment the only bistellar moves are those of dimension one. -/
theorem dimension_eq_one_of_isBistellarPair_segment {n : ℕ} {a b : V}
    (h : IsBistellarPair n (closedSimplex {a, b}) A B) (hab : a ≠ b) : n = 1 := by
  have hA : A ⊆ {a, b} := h.mem.2
  have h1 : B.card = 1 := by
    by_contra h1
    have h2 : B ⊆ {a, b} \ A := fun x hx => by
      have : {x} ∈ (link (closedSimplex {a, b}) A).faces := by
        rw [h.link_eq]
        refine ⟨Finset.singleton_nonempty x, Finset.ssubset_iff_subset_ne.2 ⟨by simpa using hx, ?_⟩⟩
        rintro rfl
        exact h1 (Finset.card_singleton x)
      exact Finset.mem_sdiff.2 ⟨this.2.2.2 (Finset.mem_union_left _ (Finset.mem_singleton_self x)),
        Finset.disjoint_left.1 this.2.1 (Finset.mem_singleton_self x)⟩
    have h3 := Finset.card_le_card h2
    rw [Finset.card_sdiff_of_subset hA, Finset.card_pair hab] at h3
    have h4 := h.mem.1.card_pos
    have h5 := h.nonempty.card_pos
    omega
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 h1
  have h2 : {a, b} ⊆ A := fun x hx => by
    by_contra hxA
    have : {x} ∈ (link (closedSimplex {a, b}) A).faces :=
      ⟨Finset.singleton_nonempty x, Finset.disjoint_singleton_left.2 hxA,
        (Finset.singleton_nonempty x).mono Finset.subset_union_left,
        Finset.union_subset (Finset.singleton_subset_iff.2 hx) hA⟩
    rw [h.link_eq, simplexBoundary_singleton] at this
    exact this
  have h3 := h.card_add_card
  rw [h1, Finset.Subset.antisymm hA h2, Finset.card_pair hab] at h3
  omega

/-- A segment is bistellar equivalent to the path made of two edges in dimension one alone. -/
theorem bistellarEquivalent_path_iff (n : ℕ) :
    BistellarEquivalent n (closedSimplex {0, 1}) path ↔ n = 1 := by
  constructor
  · intro h
    by_contra hn
    suffices ∀ L : PreAbstractSimplicialComplex ℕ, BistellarEquivalent n (closedSimplex {0, 1}) L →
        ∃ a b, a ≠ b ∧ L = closedSimplex {a, b} by
      obtain ⟨a, b, hab, h'⟩ := this path h
      have h1 : {0, 2} ∈ path.faces := Or.inl ⟨by decide, le_rfl⟩
      have h2 : {1, 2} ∈ path.faces := Or.inr ⟨by decide, le_rfl⟩
      rw [h'] at h1 h2
      have h3 := Finset.eq_of_subset_of_card_le h1.2 (by rw [Finset.card_pair hab]; decide)
      have h4 := Finset.eq_of_subset_of_card_le h2.2 (by rw [Finset.card_pair hab]; decide)
      exact absurd (h3.trans h4.symm) (by decide)
    intro L hL
    rw [bistellarEquivalent_iff_steps hL.1] at hL
    induction hL with
    | refl => exact ⟨0, 1, by decide, rfl⟩
    | tail _ h ih =>
      obtain ⟨a, b, hab, rfl⟩ := ih
      obtain ⟨-, h | ⟨π, rfl⟩⟩ := h
      · obtain ⟨A, B, h, -⟩ := isBistellarMoveOfDim_iff.1 h
        exact absurd (dimension_eq_one_of_isBistellarPair_segment h hab) hn
      · refine ⟨π a, π b, π.injective.ne hab,
          PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)⟩
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨hs.1.image π, by simpa using Finset.image_subset_image (f := π) hs.2⟩
        · intro ht
          refine ⟨t.image π.symm, ⟨ht.1.image _, ?_⟩, by simp [Finset.image_image]⟩
          simpa using Finset.image_subset_image (f := π.symm) ht.2
  · rintro rfl
    exact ⟨finite_faces_closedSimplex _, path, .single isBistellarMoveOfDim_path,
      Equiv.refl _, fun _ => Iff.rfl⟩

end StellarExchangeSanity

end Published3
