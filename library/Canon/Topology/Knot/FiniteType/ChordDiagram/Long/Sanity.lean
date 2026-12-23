import Canon.Topology.Knot.FiniteType.ChordDiagram.Long
import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra.Widening.Agreement
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Closed
import Mathlib.Algebra.DualNumber
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

noncomputable section

open scoped TensorProduct

namespace ChordDiagramLongSanity

open LinearChordDiagram

/-- The closure of long diagrams extended to the algebras, `A(↑) → A(○)`; the degree-`n`
closure `LinearChordDiagram.closeUp` is its restriction (`exists_closeUp_square`). -/
def algebraCloseUp (R : Type*) [CommRing R] : LinearChordDiagramAlgebra R →ₐ[R] ChordDiagramAlgebra
    R :=
  RingQuot.liftAlgHom R ⟨RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R),
    fun _ _ h => RingQuot.mkAlgHom_rel R (Or.inl h)⟩

/-- The crossed diagram `{0, 2}, {1, 3}`. -/
def crossed : LinearChordDiagram where
  degree := 2
  pair i := if i < 4 then (i + 2) % 4 else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

/-- The nested diagram `{0, 3}, {1, 2}`. -/
def nested : LinearChordDiagram where
  degree := 2
  pair i := if i < 4 then 3 - i else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

/-- A cut of `C` has the degree of `C`. -/
theorem degree_out (C : ChordDiagram) : (Quot.out C : LinearChordDiagram).degree = C.degree :=
  congrArg ChordDiagram.degree (Quot.out_eq C)

/-- `pair` keeps the endpoints below `2n`. -/
theorem pair_lt (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  exact absurd ((D.pair_eq_self i).1 (((D.pair_eq_self _).2 (not_lt.1 h)).symm.trans
    (D.pair_pair i))) (not_le.2 hi)

/-- A diagram with no chords is the empty diagram. -/
theorem eq_empty_of_degree (D : LinearChordDiagram) (h : D.degree = 0) : D = empty := by
  ext i
  · exact h
  · exact (D.pair_eq_self i).2 (by omega)

/-- A diagram with one chord is `Θ`. -/
theorem eq_theta_of_degree (D : LinearChordDiagram) (h : D.degree = 1) :
    D = isolatedChords 1 := by
  have h0 := pair_lt D (i := 0) (by omega)
  have h1 := pair_lt D (i := 1) (by omega)
  have n0 := (D.pair_eq_self 0).not.2 (by omega)
  have n1 := (D.pair_eq_self 1).not.2 (by omega)
  have e0 : D.pair 0 = 1 := by omega
  have e1 : D.pair 1 = 0 := by rw [← e0, D.pair_pair]
  ext i
  · exact h
  · simp only [isolatedChords]
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · simp [e0]
      · simp [e1]
    · rw [if_neg (by omega)]; exact (D.pair_eq_self i).2 (by omega)

/-- The linear 4T quadruple on the chord `{1, 2}`: nested, crossed, crossed, parallel. -/
theorem fourTerm_one_two : IsFourTerm nested crossed crossed (isolatedChords 2) :=
  ⟨rfl, rfl, rfl, 1, 2, by norm_num, by norm_num, rfl,
    fun i => by
      simp only [nested, crossed, Equiv.swap_apply_def]
      split_ifs <;> first | contradiction | omega,
    fun i => by
      simp only [nested, crossed]
      split_ifs <;> first | contradiction | omega,
    fun i => by
      simp only [crossed, isolatedChords, Equiv.swap_apply_def]
      split_ifs <;> first | contradiction | omega⟩

/-- The linear 4T quadruple on the chord `{1, 3}`: crossed, nested, nested, crossed. -/
theorem fourTerm_one_three : IsFourTerm crossed nested nested crossed :=
  ⟨rfl, rfl, rfl, 1, 3, by norm_num, by norm_num, rfl,
    fun i => by
      simp only [nested, crossed, Equiv.swap_apply_def]
      split_ifs <;> first | contradiction | omega,
    fun i => by
      simp only [nested, crossed]
      split_ifs <;> first | contradiction | omega,
    fun i => by
      simp only [nested, crossed, Equiv.swap_apply_def]
      split_ifs <;> first | contradiction | omega⟩

/-- The augmentation (sum of coefficients) of `(A^fr_n)_long`. -/
def augmentation (n : ℕ) : FramedModule ℚ n →ₗ[ℚ] ℚ :=
  (fourTermRelators ℚ n).liftQ (Finsupp.linearCombination ℚ fun _ => 1) <|
    Submodule.span_le.2 fun _ ⟨_, _, _, hx⟩ => by
      subst hx; simp [Finsupp.linearCombination_single]

/-- In `(A^fr_2)_long` the parallel and the nested long diagrams are equal (a linear 4T relation).
Catalogue: qt-not-a-n-fr-long-and-a-fr-long. -/
theorem parallel_eq_nested_framedModule :
    (Submodule.Quotient.mk (Finsupp.single ⟨isolatedChords 2, rfl⟩ 1) : FramedModule ℚ 2) =
      Submodule.Quotient.mk (Finsupp.single ⟨nested, rfl⟩ 1) := by
  rw [Submodule.Quotient.eq]
  refine Submodule.subset_span ⟨![nested, crossed, crossed, isolatedChords 2],
    fun i => by fin_cases i <;> rfl, fourTerm_one_two, ?_⟩
  show _ = Finsupp.single (⟨crossed, rfl⟩ : {D : LinearChordDiagram // D.degree = 2}) (1 : ℚ) -
    Finsupp.single ⟨nested, rfl⟩ 1 + Finsupp.single ⟨isolatedChords 2, rfl⟩ 1 -
      Finsupp.single ⟨crossed, rfl⟩ 1
  abel

/-- The one-chord long diagram is nonzero in `(A^fr_1)_long` (no 1T relation is imposed).
Catalogue: qt-not-a-n-fr-long-and-a-fr-long. -/
theorem theta_ne_zero_framedModule :
    (Submodule.Quotient.mk (Finsupp.single ⟨isolatedChords 1, rfl⟩ 1) : FramedModule ℚ 1) ≠ 0 := by
  intro h
  have := congrArg (augmentation 1) h
  rw [map_zero] at this
  change Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))
    (Finsupp.single (⟨isolatedChords 1, rfl⟩ : {D : LinearChordDiagram // D.degree = 1}) 1) = 0
    at this
  rw [Finsupp.linearCombination_single] at this
  norm_num at this

/-- `(A^fr)_long` is the direct sum: `Θ` placed in degree `1` is nonzero.
Catalogue: qt-not-a-n-fr-long-and-a-fr-long. -/
theorem theta_ne_zero_graded :
    DirectSum.of (FramedModule ℚ) 1
      (Submodule.Quotient.mk (Finsupp.single ⟨isolatedChords 1, rfl⟩ 1)) ≠ 0 :=
  fun h => theta_ne_zero_framedModule (DirectSum.of_injective 1 (h.trans (map_zero _).symm))

/-- An element of `(A^fr)_long` has only finitely many nonzero graded pieces: a direct sum, not the
product `∏ₙ (A^fr_n)_long`.
Catalogue: qt-not-a-n-fr-long-and-a-fr-long. -/
theorem gradedFramedModule_finite_support (x : GradedFramedModule ℚ) : {n | x n ≠ 0}.Finite := by
  classical
  exact (DFinsupp.support x).finite_toSet.subset fun n hn => DFinsupp.mem_support_iff.2 hn

/-- The product `∏ₙ (A^fr_n)_long` is larger than the direct sum: the family of the diagrams with
`n` isolated chords has all its components nonzero, so its support is infinite.
Catalogue: qt-not-a-n-fr-long-and-a-fr-long. -/
theorem not_forall_pi_finite_support :
    ¬ ∀ x : (∀ n, FramedModule ℚ n), {n | x n ≠ 0}.Finite := by
  intro h
  have hx : ∀ n, (Submodule.Quotient.mk (Finsupp.single ⟨isolatedChords n, rfl⟩ 1) :
      FramedModule ℚ n) ≠ 0 := by
    intro n h0
    have h1 := congrArg (augmentation n) h0
    rw [map_zero] at h1
    change Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))
      (Finsupp.single (⟨isolatedChords n, rfl⟩ : {D : LinearChordDiagram // D.degree = n}) 1) = 0
      at h1
    rw [Finsupp.linearCombination_single] at h1
    norm_num at h1
  have h2 := h fun n => Submodule.Quotient.mk (Finsupp.single ⟨isolatedChords n, rfl⟩ 1)
  rw [Set.eq_univ_of_forall (s := {n | _ ≠ 0}) hx] at h2
  exact Set.infinite_univ h2

/-- The counit of `A(↑)` vanishes on the one-chord diagram.
Catalogue: qt-con-bialgebra-structure-on-linear-chord-diagrams-by-concatenatio. -/
theorem counit_theta :
    ((ChordDiagramAlgebra.counit ℚ).comp (algebraCloseUp ℚ))
      (LinearChordDiagramAlgebra.mk ℚ (isolatedChords 1)) = 0 := by
  rw [AlgHom.comp_apply, algebraCloseUp, LinearChordDiagramAlgebra.mk,
    RingQuot.liftAlgHom_mkAlgHom_apply, ChordDiagramAlgebra.counit,
    RingQuot.liftAlgHom_mkAlgHom_apply, LinearChordDiagram.liftMul_of]
  exact if_neg Nat.one_ne_zero

/-- The one-chord diagram is primitive: `δ(Θ) = Θ ⊗ 1 + 1 ⊗ Θ`.
Catalogue: qt-con-bialgebra-structure-on-linear-chord-diagrams-by-concatenatio. -/
theorem diagramComul_theta :
    LinearChordDiagramAlgebra.diagramComul ℚ (isolatedChords 1) =
      LinearChordDiagramAlgebra.mk ℚ (isolatedChords 1) ⊗ₜ 1 +
        1 ⊗ₜ LinearChordDiagramAlgebra.mk ℚ (isolatedChords 1) := by
  have hc : (isolatedChords 1).chords = {0} := by decide
  have h0 : (isolatedChords 1).restrict ∅ = empty := eq_empty_of_degree _ (by decide)
  have h1 : (isolatedChords 1).restrict {0} = isolatedChords 1 := eq_theta_of_degree _ (by decide)
  have he : LinearChordDiagramAlgebra.mk ℚ empty = 1 :=
    (congrArg _ (LinearChordDiagram.of_empty ℚ)).trans (map_one _)
  have hp : ({0} : Finset ℕ).powerset = {∅, {0}} := by decide
  have hs : ({0} : Finset ℕ) \ ∅ = {0} := by decide
  have hs' : ({0} : Finset ℕ) \ {0} = ∅ := by decide
  rw [LinearChordDiagramAlgebra.diagramComul, hc, hp, Finset.sum_pair (by decide), hs, hs', h0,
    h1, he, add_comm]

/-- The augmentation (sum of coefficients) of `A^fr_n`. -/
def circleAugmentation (n : ℕ) : ChordDiagram.FramedModule ℚ n →ₗ[ℚ] ℚ :=
  (ChordDiagram.fourTermRelators ℚ n).liftQ (Finsupp.linearCombination ℚ fun _ => 1) <|
    Submodule.span_le.2 fun _ ⟨_, _, _, hx⟩ => by
      subst hx; simp [Finsupp.linearCombination_single]

/-- Closing a long diagram gives one circular diagram with coefficient `1` (augmentation `1`).
Catalogue: qt-con-closure-map-from-linear-to-circular-chord-diagrams. -/
theorem closeUp_augmentation (n : ℕ) (D : {D : LinearChordDiagram // D.degree = n}) :
    circleAugmentation n (closeUp ℚ n (Submodule.Quotient.mk (Finsupp.single D 1))) = 1 := by
  change Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) (Finsupp.mapDomain
    (fun D : {D : LinearChordDiagram // D.degree = n} =>
      (⟨ChordDiagram.mk D.1, D.2⟩ : {C : ChordDiagram // C.degree = n})) (Finsupp.single D 1)) = 1
  rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

/-- The closure map `(A^fr_n)_long → A^fr_n` is onto (cut the circle anywhere).
Catalogue: qt-con-closure-map-from-linear-to-circular-chord-diagrams. -/
theorem closeUp_surjective (n : ℕ) : Function.Surjective (closeUp ℚ n) := by
  intro q
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨x, rfl⟩ := Finsupp.mapDomain_surjective
    (f := fun D : {D : LinearChordDiagram // D.degree = n} =>
      (⟨ChordDiagram.mk D.1, D.2⟩ : {C : ChordDiagram // C.degree = n}))
    (fun C => ⟨⟨Quot.out C.1, (degree_out C.1).trans C.2⟩, Subtype.ext (Quot.out_eq C.1)⟩) y
  exact ⟨Submodule.mkQ _ x, rfl⟩

/-- `ν` of the crossed diagram of order 2 is `1`.
Catalogue: qt-def-the-weight-system-number-of-chord-intersections. -/
theorem intersectionNumber_crossed : crossed.intersectionNumber = 1 := by
  have hv : ∀ v : {i // i < crossed.pair i}, v.1 < 2 := by
    rintro ⟨i, hi⟩
    have hp : crossed.pair i = if i < 4 then (i + 2) % 4 else i := rfl
    show i < 2
    by_cases h4 : i < 4
    · rw [hp, if_pos h4] at hi; omega
    · rw [hp, if_neg h4] at hi; omega
  rw [intersectionNumber, Nat.card_eq_one_iff_exists]
  refine ⟨⟨s(⟨0, by decide⟩, ⟨1, by decide⟩),
    (SimpleGraph.mem_edgeSet _).2 (Or.inl ⟨by decide, by decide, by decide⟩)⟩, ?_⟩
  rintro ⟨e, he⟩
  revert he
  refine Sym2.ind (fun a b he => ?_) e
  have hne : a ≠ b := ((SimpleGraph.mem_edgeSet _).1 he).ne
  have ha := hv a
  have hb := hv b
  rw [Ne, Subtype.ext_iff] at hne
  apply Subtype.ext
  rw [Sym2.eq_iff]
  simp only [Subtype.ext_iff]
  omega

/-- `ν` of the parallel diagram of order 2 is `0`.
Catalogue: qt-def-the-weight-system-number-of-chord-intersections. -/
theorem intersectionNumber_parallel : (isolatedChords 2).intersectionNumber = 0 := by
  have hv : ∀ v : {i // i < (isolatedChords 2).pair i},
      (v.1 = 0 ∨ v.1 = 2) ∧ (isolatedChords 2).pair v.1 = v.1 + 1 := by
    rintro ⟨i, hi⟩
    have hp : (isolatedChords 2).pair i =
        if i < 2 * 2 then (if i % 2 = 0 then i + 1 else i - 1) else i := rfl
    show (i = 0 ∨ i = 2) ∧ (isolatedChords 2).pair i = i + 1
    rw [hp] at hi ⊢
    by_cases h4 : i < 2 * 2
    · by_cases h2 : i % 2 = 0
      · rw [if_pos h4, if_pos h2] at hi ⊢; omega
      · rw [if_pos h4, if_neg h2] at hi; omega
    · rw [if_neg h4] at hi; omega
  rw [intersectionNumber, Nat.card_eq_zero]
  refine Or.inl ⟨?_⟩
  rintro ⟨e, he⟩
  revert he
  refine Sym2.ind (fun a b he => ?_) e
  have he' := (SimpleGraph.mem_edgeSet _).1 he
  obtain ⟨ha, hpa⟩ := hv a
  obtain ⟨hb, hpb⟩ := hv b
  simp only [intersectionGraph] at he'
  rw [hpa, hpb] at he'
  omega

/-- `ν` vanishes on the chord diagram with no chords.
Catalogue: qt-def-the-weight-system-number-of-chord-intersections. -/
theorem intersectionNumber_empty :
    ChordDiagram.intersectionNumber (ChordDiagram.mk empty) = 0 := by
  rw [ChordDiagram.intersectionNumber, eq_empty_of_degree _ (degree_out (ChordDiagram.mk empty)),
    Nat.cast_eq_zero, intersectionNumber, Nat.card_eq_zero]
  refine Or.inl ⟨?_⟩
  rintro ⟨e, he⟩
  revert he
  exact Sym2.ind (fun a _ _ => absurd a.2 (lt_irrefl _)) e

/-- An endpoint below its partner is below `2n`. -/
theorem lt_of_lt_pair (D : LinearChordDiagram) {i : ℕ} (hi : i < D.pair i) :
    i < 2 * D.degree := by
  by_contra h
  have := (D.pair_eq_self i).2 (by omega)
  omega

/-- The interlaced pairs `i < j < pair i < pair j` of endpoints below `2n`. -/
def crossingPairs (D : LinearChordDiagram) : Finset (ℕ × ℕ) :=
  (Finset.range (2 * D.degree) ×ˢ Finset.range (2 * D.degree)).filter fun p =>
    p.1 < p.2 ∧ p.2 < D.pair p.1 ∧ D.pair p.1 < D.pair p.2

/-- Membership in `crossingPairs`. -/
theorem mem_crossingPairs (D : LinearChordDiagram) (i j : ℕ) :
    (i, j) ∈ crossingPairs D ↔ i < 2 * D.degree ∧ j < 2 * D.degree ∧
      i < j ∧ j < D.pair i ∧ D.pair i < D.pair j := by
  simp only [crossingPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  tauto

/-- `ν(D)` counts the interlaced pairs `i < j < pair i < pair j`. -/
theorem intersectionNumber_eq_card (D : LinearChordDiagram) :
    D.intersectionNumber = (crossingPairs D).card := by
  rw [intersectionNumber, ← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_eq_of_bijective (fun p => ⟨s(⟨p.1.1, ?_⟩, ⟨p.1.2, ?_⟩), ?_⟩) ⟨?_, ?_⟩
  · have := (mem_crossingPairs D p.1.1 p.1.2).1 p.2; omega
  · have := (mem_crossingPairs D p.1.1 p.1.2).1 p.2; omega
  · have := (mem_crossingPairs D p.1.1 p.1.2).1 p.2
    exact (SimpleGraph.mem_edgeSet _).2 (Or.inl ⟨this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩)
  · rintro ⟨⟨i, j⟩, hp⟩ ⟨⟨k, l⟩, hq⟩ h
    have hp' := (mem_crossingPairs D i j).1 hp
    have hq' := (mem_crossingPairs D k l).1 hq
    simp only [Subtype.mk.injEq, Sym2.eq_iff] at h
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨e, he⟩
    revert he
    refine Sym2.ind (fun a b he => ?_) e
    rcases (SimpleGraph.mem_edgeSet _).1 he with h | h
    · refine ⟨⟨(a.1, b.1), (mem_crossingPairs D _ _).2
        ⟨lt_of_lt_pair D a.2, lt_of_lt_pair D b.2, h⟩⟩, ?_⟩
      rfl
    · refine ⟨⟨(b.1, a.1), (mem_crossingPairs D _ _).2
        ⟨lt_of_lt_pair D b.2, lt_of_lt_pair D a.2, h⟩⟩, ?_⟩
      exact Subtype.ext Sym2.eq_swap

/-- The partner of the endpoint `m` after the cut is moved one endpoint on. -/
theorem rotation_pair {D E : LinearChordDiagram} (hR : IsCutShift D E) {k m : ℕ}
    (hm : k + 1 = m) (hmN : m < 2 * D.degree) :
    (D.pair m = 0 ∧ E.pair k + 1 = 2 * D.degree) ∨
      (D.pair m ≠ 0 ∧ E.pair k + 1 = D.pair m) := by
  have hx := pair_lt D hmN
  rw [hR.2 k (by omega), Nat.mod_eq_of_lt (by omega : k + 1 < 2 * D.degree), hm]
  by_cases h0 : D.pair m = 0
  · left
    rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · right
    rw [show D.pair m + (2 * D.degree - 1) = D.pair m - 1 + 2 * D.degree by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- `ν` of a cut is unchanged when the cut point moves one endpoint on (rotation invariance).
Catalogue: qt-def-the-weight-system-number-of-chord-intersections. -/
theorem intersectionNumber_rotation {D E : LinearChordDiagram} (hR : IsCutShift D E) :
    E.intersectionNumber = D.intersectionNumber := by
  rw [intersectionNumber_eq_card, intersectionNumber_eq_card]
  have hd : 2 * E.degree = 2 * D.degree := by rw [hR.1]
  refine Finset.card_nbij'
    (fun q => if E.pair q.2 + 1 = 2 * D.degree then (0, q.1 + 1) else (q.1 + 1, q.2 + 1))
    (fun p => if p.1 = 0 then (p.2 - 1, D.pair 0 - 1) else (p.1 - 1, p.2 - 1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    have h' := (mem_crossingPairs E i j).1 h
    have pEi := pair_lt E (i := i) h'.1
    have pEj := pair_lt E (i := j) h'.2.1
    rw [hd] at h' pEi pEj
    have ri := rotation_pair hR (k := i) (m := i + 1) rfl (by omega)
    have rj := rotation_pair hR (k := j) (m := j + 1) rfl (by omega)
    have pj := pair_lt D (i := j + 1) (by omega)
    have key : D.pair (j + 1) = 0 → D.pair 0 = j + 1 := fun h0 => by rw [← h0, D.pair_pair]
    simp only [Finset.mem_coe]
    split_ifs with hc
    · rw [mem_crossingPairs]; omega
    · rw [mem_crossingPairs]; omega
  · rintro ⟨i, j⟩ h
    have h' := (mem_crossingPairs D i j).1 h
    have pDi := pair_lt D (i := i) h'.1
    have pDj := pair_lt D (i := j) h'.2.1
    have pD0 := pair_lt D (i := 0) (by omega)
    simp only [Finset.mem_coe]
    by_cases hc : i = 0
    · subst hc
      have r1 := rotation_pair hR (k := j - 1) (m := j) (by omega) (by omega)
      have r2 := rotation_pair hR (k := D.pair 0 - 1) (m := D.pair 0) (by omega) (by omega)
      have pp := D.pair_pair 0
      rw [if_pos rfl, mem_crossingPairs, hd]; omega
    · have r1 := rotation_pair hR (k := j - 1) (m := j) (by omega) (by omega)
      have r2 := rotation_pair hR (k := i - 1) (m := i) (by omega) (by omega)
      rw [if_neg hc, mem_crossingPairs, hd]; omega
  · rintro ⟨i, j⟩ h
    have h' := (mem_crossingPairs E i j).1 h
    have pEi := pair_lt E (i := i) h'.1
    have pEj := pair_lt E (i := j) h'.2.1
    rw [hd] at h' pEi pEj
    have rj := rotation_pair hR (k := j) (m := j + 1) rfl (by omega)
    have pj := pair_lt D (i := j + 1) (by omega)
    have key : D.pair (j + 1) = 0 → D.pair 0 = j + 1 := fun h0 => by rw [← h0, D.pair_pair]
    dsimp only
    by_cases hc : E.pair j + 1 = 2 * D.degree
    · have h0 : D.pair 0 = j + 1 := key (by omega)
      rw [if_pos hc]
      dsimp only
      rw [if_pos rfl]
      exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    · rw [if_neg hc]
      dsimp only
      rw [if_neg (by omega)]
      exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  · rintro ⟨i, j⟩ h
    have h' := (mem_crossingPairs D i j).1 h
    have pDi := pair_lt D (i := i) h'.1
    have pDj := pair_lt D (i := j) h'.2.1
    have pD0 := pair_lt D (i := 0) (by omega)
    dsimp only
    by_cases hc : i = 0
    · subst hc
      have r2 := rotation_pair hR (k := D.pair 0 - 1) (m := D.pair 0) (by omega) (by omega)
      have pp := D.pair_pair 0
      rw [if_pos rfl]
      dsimp only
      rw [if_pos (show E.pair (D.pair 0 - 1) + 1 = 2 * D.degree by omega)]
      exact Prod.ext rfl (by dsimp only; omega)
    · have r1 := rotation_pair hR (k := j - 1) (m := j) (by omega) (by omega)
      rw [if_neg hc]
      dsimp only
      rw [if_neg (show ¬ E.pair (j - 1) + 1 = 2 * D.degree by omega)]
      exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

/-- `ν` of a chord diagram is `ν` of any of its cuts: the count of intersecting chords does not
depend on where the circle is cut.
Catalogue: qt-def-the-weight-system-number-of-chord-intersections. -/
theorem intersectionNumber_mk (D : LinearChordDiagram) :
    ChordDiagram.intersectionNumber (ChordDiagram.mk D) = D.intersectionNumber := by
  have key : ∀ E F : LinearChordDiagram, Relation.EqvGen IsCutShift E F →
      E.intersectionNumber = F.intersectionNumber := by
    intro E F h
    induction h with
    | rel _ _ h => exact (intersectionNumber_rotation h).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [ChordDiagram.intersectionNumber,
    key _ _ (Quot.eqvGen_exact (Quot.out_eq (ChordDiagram.mk D)))]

/-- A transposition `swap m m'` moves `m` and `m'` and fixes every other point. -/
theorem swap_cases (m m' x : ℕ) :
    (x = m ∧ Equiv.swap m m' x = m') ∨ (x = m' ∧ Equiv.swap m m' x = m) ∨
      (x ≠ m ∧ x ≠ m' ∧ Equiv.swap m m' x = x) := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The partner of `i` against the partner of `m`. -/
theorem pair_facts (D : LinearChordDiagram) (m i : ℕ) :
    (D.pair i = m → i = D.pair m) ∧ (i = D.pair m → D.pair i = m) ∧
      (i = m → D.pair i = D.pair m) :=
  ⟨fun h => by rw [← h, D.pair_pair], fun h => by rw [h, D.pair_pair], fun h => by rw [h]⟩

/-- The interlaced pairs made of the chord at `m` and the chord at `m'`. -/
def specialPairs (D : LinearChordDiagram) (m m' : ℕ) : Finset (ℕ × ℕ) :=
  (crossingPairs D).filter fun p =>
    ((p.1 = m ∨ D.pair p.1 = m) ∧ (p.2 = m' ∨ D.pair p.2 = m')) ∨
      ((p.1 = m' ∨ D.pair p.1 = m') ∧ (p.2 = m ∨ D.pair p.2 = m))

/-- The other interlaced pairs. -/
def restPairs (D : LinearChordDiagram) (m m' : ℕ) : Finset (ℕ × ℕ) :=
  (crossingPairs D).filter fun p =>
    ¬ (((p.1 = m ∨ D.pair p.1 = m) ∧ (p.2 = m' ∨ D.pair p.2 = m')) ∨
      ((p.1 = m' ∨ D.pair p.1 = m') ∧ (p.2 = m ∨ D.pair p.2 = m)))

/-- The chords at the neighbouring endpoints `m`, `m + 1` interlace once or not at all. -/
theorem card_specialPairs (D : LinearChordDiagram) {m m' : ℕ} (hm : m + 1 = m')
    (hN : m' < 2 * D.degree) (hnp : D.pair m ≠ m') :
    (((D.pair m < D.pair m' ∧ D.pair m' < m) ∨ (m' < D.pair m ∧ D.pair m < D.pair m') ∨
        (D.pair m' < m ∧ m' < D.pair m)) → (specialPairs D m m').card = 1) ∧
      (¬ ((D.pair m < D.pair m' ∧ D.pair m' < m) ∨ (m' < D.pair m ∧ D.pair m < D.pair m') ∨
        (D.pair m' < m ∧ m' < D.pair m)) → (specialPairs D m m').card = 0) := by
  have pm := pair_lt D (i := m) (by omega)
  have pm' := pair_lt D (i := m') hN
  have qm : D.pair m ≠ m := fun h => by have := (D.pair_eq_self m).1 h; omega
  have rm' : D.pair m' ≠ m' := fun h => by have := (D.pair_eq_self m').1 h; omega
  have rm : D.pair m' ≠ m := fun h => hnp (by rw [← h, D.pair_pair])
  have key : ∀ i j : ℕ, (i, j) ∈ specialPairs D m m' ↔ i < 2 * D.degree ∧ j < 2 * D.degree ∧
      i < j ∧ j < D.pair i ∧ D.pair i < D.pair j ∧
      (((i = m ∨ D.pair i = m) ∧ (j = m' ∨ D.pair j = m')) ∨
        ((i = m' ∨ D.pair i = m') ∧ (j = m ∨ D.pair j = m))) := by
    intro i j
    simp only [specialPairs, Finset.mem_filter, mem_crossingPairs]
    tauto
  constructor
  · intro hc
    rw [Finset.card_eq_one]
    rcases hc with h | h | h
    · refine ⟨(D.pair m, D.pair m'), ?_⟩
      ext ⟨i, j⟩
      obtain ⟨a1, a2, a3⟩ := pair_facts D m i
      obtain ⟨b1, b2, b3⟩ := pair_facts D m' i
      obtain ⟨c1, c2, c3⟩ := pair_facts D m j
      obtain ⟨d1, d2, d3⟩ := pair_facts D m' j
      rw [key, Finset.mem_singleton, Prod.mk.injEq]
      omega
    · refine ⟨(m, m'), ?_⟩
      ext ⟨i, j⟩
      obtain ⟨a1, a2, a3⟩ := pair_facts D m i
      obtain ⟨b1, b2, b3⟩ := pair_facts D m' i
      obtain ⟨c1, c2, c3⟩ := pair_facts D m j
      obtain ⟨d1, d2, d3⟩ := pair_facts D m' j
      rw [key, Finset.mem_singleton, Prod.mk.injEq]
      omega
    · refine ⟨(D.pair m', m), ?_⟩
      ext ⟨i, j⟩
      obtain ⟨a1, a2, a3⟩ := pair_facts D m i
      obtain ⟨b1, b2, b3⟩ := pair_facts D m' i
      obtain ⟨c1, c2, c3⟩ := pair_facts D m j
      obtain ⟨d1, d2, d3⟩ := pair_facts D m' j
      rw [key, Finset.mem_singleton, Prod.mk.injEq]
      omega
  · intro hc
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨i, j⟩ hij
    rw [key] at hij
    obtain ⟨a1, a2, a3⟩ := pair_facts D m i
    obtain ⟨b1, b2, b3⟩ := pair_facts D m' i
    obtain ⟨c1, c2, c3⟩ := pair_facts D m j
    obtain ⟨d1, d2, d3⟩ := pair_facts D m' j
    omega

/-- Swapping the neighbouring endpoints `m`, `m'` keeps every other interlaced pair. -/
theorem card_restPairs {D E : LinearChordDiagram} {m m' : ℕ} (hm : m + 1 = m')
    (hN : m' < 2 * D.degree) (hdeg : E.degree = D.degree) (hnp : D.pair m ≠ m')
    (hE : ∀ i, E.pair i = Equiv.swap m m' (D.pair (Equiv.swap m m' i))) :
    (restPairs E m m').card = (restPairs D m m').card := by
  have hE' : ∀ x, E.pair (Equiv.swap m m' x) = Equiv.swap m m' (D.pair x) := fun x => by
    rw [hE, Equiv.swap_apply_self]
  have hD' : ∀ x, D.pair (Equiv.swap m m' x) = Equiv.swap m m' (E.pair x) := fun x => by
    rw [hE x, Equiv.swap_apply_self]
  have hd : 2 * E.degree = 2 * D.degree := by rw [hdeg]
  have hnp' : D.pair m' ≠ m := fun h => hnp (by rw [← h, D.pair_pair])
  have hEm : E.pair m ≠ m' := fun h => by
    have := hD' m
    rw [Equiv.swap_apply_left, h, Equiv.swap_apply_right] at this
    exact hnp' this
  have hEm' : E.pair m' ≠ m := fun h => by
    have := hD' m'
    rw [Equiv.swap_apply_right, h, Equiv.swap_apply_left] at this
    exact hnp this
  refine Finset.card_nbij' (fun p => (Equiv.swap m m' p.1, Equiv.swap m m' p.2))
    (fun p => (Equiv.swap m m' p.1, Equiv.swap m m' p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_coe, restPairs, Finset.mem_filter, mem_crossingPairs, hD'] at h ⊢
    have e1 := pair_lt E (i := i) h.1.1
    have e2 := pair_lt E (i := j) h.1.2.1
    have f1 := (pair_facts E m i).2.2
    have f2 := (pair_facts E m' i).2.2
    have f3 := (pair_facts E m j).2.2
    have f4 := (pair_facts E m' j).2.2
    rw [hd] at h e1 e2
    rcases swap_cases m m' i with ⟨hi, hi'⟩ | ⟨hi, hi'⟩ | ⟨hi, hi2, hi'⟩ <;>
    rcases swap_cases m m' j with ⟨hj, hj'⟩ | ⟨hj, hj'⟩ | ⟨hj, hj2, hj'⟩ <;>
    rcases swap_cases m m' (E.pair i) with ⟨hk, hk'⟩ | ⟨hk, hk'⟩ | ⟨hk, hk2, hk'⟩ <;>
    rcases swap_cases m m' (E.pair j) with ⟨hl, hl'⟩ | ⟨hl, hl'⟩ | ⟨hl, hl2, hl'⟩ <;>
    simp only [hi', hj', hk', hl'] <;> omega
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_coe, restPairs, Finset.mem_filter, mem_crossingPairs, hE'] at h ⊢
    have e1 := pair_lt D (i := i) h.1.1
    have e2 := pair_lt D (i := j) h.1.2.1
    have f1 := (pair_facts D m i).2.2
    have f2 := (pair_facts D m' i).2.2
    have f3 := (pair_facts D m j).2.2
    have f4 := (pair_facts D m' j).2.2
    rw [hd]
    rcases swap_cases m m' i with ⟨hi, hi'⟩ | ⟨hi, hi'⟩ | ⟨hi, hi2, hi'⟩ <;>
    rcases swap_cases m m' j with ⟨hj, hj'⟩ | ⟨hj, hj'⟩ | ⟨hj, hj2, hj'⟩ <;>
    rcases swap_cases m m' (D.pair i) with ⟨hk, hk'⟩ | ⟨hk, hk'⟩ | ⟨hk, hk2, hk'⟩ <;>
    rcases swap_cases m m' (D.pair j) with ⟨hl, hl'⟩ | ⟨hl, hl'⟩ | ⟨hl, hl2, hl'⟩ <;>
    simp only [hi', hj', hk', hl'] <;> omega
  · rintro ⟨i, j⟩ -
    simp only [Equiv.swap_apply_self]
  · rintro ⟨i, j⟩ -
    simp only [Equiv.swap_apply_self]

/-- After the swap of `m`, `m'` the chords at `m`, `m'` interlace iff they did not. -/
theorem interlace_swap {q r m m' : ℕ} (hm : m + 1 = m') (h1 : q ≠ m) (h2 : q ≠ m') (h3 : r ≠ m)
    (h4 : r ≠ m') (h5 : q ≠ r) :
    ((q < r ∧ r < m) ∨ (m' < q ∧ q < r) ∨ (r < m ∧ m' < q)) ↔
      ¬ ((r < q ∧ q < m) ∨ (m' < r ∧ r < q) ∨ (q < m ∧ m' < r)) := by
  omega

/-- Swapping the neighbouring endpoints `m`, `m + 1` (not a chord) moves `ν` by one: down
if the chords at `m` and `m + 1` interlace, up if not. -/
theorem intersectionNumber_swap {D E : LinearChordDiagram} {m m' : ℕ} (hm : m + 1 = m')
    (hN : m' < 2 * D.degree) (hdeg : E.degree = D.degree) (hnp : D.pair m ≠ m')
    (hE : ∀ i, E.pair i = Equiv.swap m m' (D.pair (Equiv.swap m m' i))) :
    (((D.pair m < D.pair m' ∧ D.pair m' < m) ∨ (m' < D.pair m ∧ D.pair m < D.pair m') ∨
        (D.pair m' < m ∧ m' < D.pair m)) → E.intersectionNumber + 1 = D.intersectionNumber) ∧
      (¬ ((D.pair m < D.pair m' ∧ D.pair m' < m) ∨ (m' < D.pair m ∧ D.pair m < D.pair m') ∨
        (D.pair m' < m ∧ m' < D.pair m)) → E.intersectionNumber = D.intersectionNumber + 1) := by
  have pm := pair_lt D (i := m) (by omega)
  have pm' := pair_lt D (i := m') hN
  have qm : D.pair m ≠ m := fun h => by have := (D.pair_eq_self m).1 h; omega
  have rm' : D.pair m' ≠ m' := fun h => by have := (D.pair_eq_self m').1 h; omega
  have rm : D.pair m' ≠ m := fun h => hnp (by rw [← h, D.pair_pair])
  have eEm : E.pair m = D.pair m' := by
    rw [hE, Equiv.swap_apply_left]
    rcases swap_cases m m' (D.pair m') with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h1⟩
    · exact absurd h1 rm
    · exact absurd h1 rm'
    · exact h1
  have eEm' : E.pair m' = D.pair m := by
    rw [hE, Equiv.swap_apply_right]
    rcases swap_cases m m' (D.pair m) with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h1⟩
    · exact absurd h1 qm
    · exact absurd h1 hnp
    · exact h1
  have sD : (specialPairs D m m').card + (restPairs D m m').card = (crossingPairs D).card :=
    Finset.card_filter_add_card_filter_not _
  have sE : (specialPairs E m m').card + (restPairs E m m').card = (crossingPairs E).card :=
    Finset.card_filter_add_card_filter_not _
  have r := card_restPairs hm hN hdeg hnp hE
  have cD := card_specialPairs D hm hN hnp
  have cE := card_specialPairs E hm (by rw [hdeg]; exact hN) (by rw [eEm]; exact rm')
  rw [eEm, eEm'] at cE
  rw [intersectionNumber_eq_card, intersectionNumber_eq_card]
  have hqr : D.pair m ≠ D.pair m' := fun h => by
    have := congrArg D.pair h
    rw [D.pair_pair, D.pair_pair] at this
    omega
  have hx := interlace_swap hm qm hnp rm rm' hqr
  constructor
  · intro hc
    have h1 := cD.1 hc
    have h2 := cE.2 (hx.1 hc)
    omega
  · intro hc
    have h1 := cD.2 hc
    have h2 := cE.1 (not_not.1 (mt hx.2 hc))
    omega

/-- `ν` satisfies the linear 4T relations: `ν(D₂) - ν(D₁) + ν(D₄) - ν(D₃) = 0`.
Catalogue: qt-def-the-weight-system-number-of-chord-intersections. -/
theorem intersectionNumber_fourTerm {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : IsFourTerm D₁ D₂ D₃ D₄) :
    (D₂.intersectionNumber : ℤ) - D₁.intersectionNumber + D₄.intersectionNumber -
      D₃.intersectionNumber = 0 := by
  obtain ⟨h2, h3, h4, a, b, ha, hab, hp, hD2, hD3, hD4⟩ := h
  have haN : a < 2 * D₁.degree := by
    by_contra hc
    have := (D₁.pair_eq_self a).2 (by omega)
    omega
  have hbN := pair_lt D₁ haN
  rw [hp] at hbN
  have pb : D₁.pair b = a := by rw [← hp, D₁.pair_pair]
  have pN := pair_lt D₁ (i := a - 1) (by omega)
  have p1 : D₁.pair (a - 1) ≠ a - 1 := fun h => by have := (D₁.pair_eq_self _).1 h; omega
  have p2 : D₁.pair (a - 1) ≠ a := fun h => by
    have := D₁.pair_pair (a - 1)
    rw [h, hp] at this
    omega
  have p3 : D₁.pair (a - 1) ≠ b := fun h => by
    have := D₁.pair_pair (a - 1)
    rw [h, pb] at this
    omega
  have e3 := hD3 (b - 1)
  rw [if_pos rfl] at e3
  have e3b := hD3 b
  rw [if_neg (by omega), if_neg (by omega), pb] at e3b
  simp only at e3 e3b
  rw [if_neg (by omega), if_pos (by omega)] at e3b
  have s1 := intersectionNumber_swap (D := D₁) (E := D₂) (m := a - 1) (m' := a) (by omega) haN h2
    (by rw [Ne, ← Ne]; exact fun h => p2 (by omega)) hD2
  have s3 := intersectionNumber_swap (D := D₃) (E := D₄) (m := b - 1) (m' := b) (by omega)
    (by rw [h3]; exact hbN) (h4.trans h3.symm) (by rw [e3]; split_ifs <;> omega) hD4
  rw [hp] at s1
  rw [e3, e3b] at s3
  split_ifs at s3 <;> omega

/-- `ν` descends to a linear map `A^fr_n → ℤ` that takes every chord diagram of order `n` to its
number of intersections.
Catalogue: qt-def-the-weight-system-number-of-chord-intersections. -/
theorem exists_intersectionNumber_framedModule (n : ℕ) :
    ∃ f : ChordDiagram.FramedModule ℤ n →ₗ[ℤ] ℤ, ∀ C : {C : ChordDiagram // C.degree = n},
      f (Submodule.Quotient.mk (Finsupp.single C 1)) = C.1.intersectionNumber := by
  refine ⟨(ChordDiagram.fourTermRelators ℤ n).liftQ
    (Finsupp.linearCombination ℤ fun C => C.1.intersectionNumber) ?_, fun C => ?_⟩
  · refine Submodule.span_le.2 fun _ ⟨D, _, h4, hx⟩ => ?_
    subst hx
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
      Finsupp.linearCombination_single, one_smul, intersectionNumber_mk]
    exact intersectionNumber_fourTerm h4
  · change Finsupp.linearCombination ℤ (fun C : {C : ChordDiagram // C.degree = n} =>
      (C.1.intersectionNumber : ℤ)) (Finsupp.single C 1) = _
    rw [Finsupp.linearCombination_single, one_smul]

/-- `ν(D)` is the number `c(D)` of interlaced pairs of endpoints `i < j < pair i < pair j`.
Catalogue: qt-def-the-weight-system-number-of-chord-intersections. -/
theorem intersectionNumber_eq_crossingNumber (D : LinearChordDiagram) :
    D.intersectionNumber = D.crossingNumber :=
  intersectionNumber_eq_card D

/-- Sliding an endpoint of the crossed diagram along the chord `{1, 3}` gives it back.
Catalogue: qt-def-2-term-relation. -/
theorem isTwoTerm_crossed : IsTwoTerm crossed crossed := Or.inl ⟨nested, nested, fourTerm_one_three⟩

/-- The nested and parallel diagrams (both genus 0) are related by a 2T move.
Catalogue: qt-def-2-term-relation. -/
theorem isTwoTerm_nested_parallel : IsTwoTerm nested (isolatedChords 2) :=
  Or.inl ⟨crossed, crossed, fourTerm_one_two⟩

/-- The nested (genus 0) and crossed (genus 1) diagrams are not related by a 2T move (the
transposition of neighbouring endpoints, `(D₁, D₂)` of a 4T quadruple, would relate them).
Catalogue: qt-def-2-term-relation. -/
theorem not_isTwoTerm_nested_crossed : ¬ IsTwoTerm nested crossed := by
  rintro (⟨D₂, D₃, h⟩ | ⟨D₁, D₄, h⟩)
  · obtain ⟨-, -, -, a, b, ha, hab, hp, -, h3, h4⟩ := h
    have ha4 : a < 4 := by
      by_contra h
      have := (nested.pair_eq_self a).2 (by show 4 ≤ a; omega)
      omega
    have hb4 : b < 4 := by
      by_contra h
      have h' := (nested.pair_eq_self b).2 (by show 4 ≤ b; omega)
      have := nested.pair_pair a
      rw [hp, h'] at this
      omega
    interval_cases a <;> interval_cases b <;> revert hp <;> try decide
    intro _
    have e := h4 0
    rw [h3] at e
    revert e
    decide
  · obtain ⟨hd2, -, -, a, b, ha, hab, hp, h2, h3, -⟩ := h
    have hd : D₁.degree = 2 := hd2.symm
    have hpa : ∀ k,
        D₁.pair k = Equiv.swap (a - 1) a (nested.pair (Equiv.swap (a - 1) a k)) := by
      intro k
      have := h2 (Equiv.swap (a - 1) a k)
      rw [Equiv.swap_apply_self] at this
      rw [this, Equiv.swap_apply_self]
    have ha4 : a < 4 := by
      by_contra h
      have := (D₁.pair_eq_self a).2 (by omega)
      omega
    have hb4 : b < 4 := by
      by_contra h
      have h' := (D₁.pair_eq_self b).2 (by omega)
      have := D₁.pair_pair a
      rw [hp, h'] at this
      omega
    interval_cases a <;> interval_cases b <;>
      · have e0 := h3 0
        have e1 := h3 1
        have e2 := h3 2
        have e3 := h3 3
        have ep := hp
        simp only [hpa, nested, crossed, Equiv.swap_apply_def] at e0 e1 e2 e3 ep
        simp at e0 e1 e2 e3 ep

/-- `Σ_∅` is the disc: the disc includes bijectively into the ribbon surface of the empty diagram.
Catalogue: qt-con-ribbon-surface-of-a-chord-diagram. -/
theorem ribbonSurface_empty_bijective :
    Function.Bijective fun z : Metric.closedBall (0 : ℂ) 1 =>
      (Quot.mk empty.RibbonGlue (Sum.inl z) : empty.RibbonSurface) := by
  refine ⟨fun x y h => ?_, fun p => ?_⟩
  · have key : ∀ a b : empty.RibbonPiece, Relation.EqvGen empty.RibbonGlue a b → a = b := by
      intro a b hab
      induction hab with
      | rel _ _ h =>
        cases h with
        | start k _ => exact absurd k.2 (lt_irrefl _)
        | finish k _ => exact absurd k.2 (lt_irrefl _)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have h' : Quot.mk empty.RibbonGlue (Sum.inl x) = Quot.mk empty.RibbonGlue (Sum.inl y) := h
    exact Sum.inl_injective (key _ _ (Quot.eq.1 h'))
  · refine Quot.ind (β := fun p : Quot empty.RibbonGlue =>
      ∃ z, Quot.mk empty.RibbonGlue (Sum.inl z) = p) (fun a => ?_) p
    rcases a with z | ⟨k, _, _⟩
    · exact ⟨z, rfl⟩
    · exact absurd k.2 (lt_irrefl _)

/-- In `Σ_Θ` the end `(1, 1)` of the band is glued to the arc at the endpoint `1` at offset `-1`
(untwisted band).
Catalogue: qt-con-ribbon-surface-of-a-chord-diagram. -/
theorem ribbonSurface_theta_finish :
    (Quot.mk _ (Sum.inr (⟨0, by decide⟩, 1, ⟨1, by norm_num⟩)) :
      (isolatedChords 1).RibbonSurface) = Quot.mk _ (Sum.inl (arcPoint 1 1 (-1))) :=
  Quot.sound (RibbonGlue.finish _ _)

/-- `Σ_D` is connected: every band is attached to the (connected) disc.
Catalogue: qt-con-ribbon-surface-of-a-chord-diagram. -/
theorem ribbonSurface_connected (D : LinearChordDiagram) : ConnectedSpace D.RibbonSurface := by
  let q : D.RibbonPiece → D.RibbonSurface := Quot.mk _
  have hq : Continuous q := continuous_quot_mk
  have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
  have : PreconnectedSpace (Set.Icc (-1 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  let c : Metric.closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  let S0 : Set D.RibbonSurface := Set.range fun x => q (Sum.inl x)
  let B : {i // i < D.pair i} → Set D.RibbonSurface := fun k =>
    Set.range fun p : unitInterval × Set.Icc (-1 : ℝ) 1 => q (Sum.inr (k, p.1, p.2))
  have hS0 : IsPreconnected S0 :=
    isPreconnected_range (hq.comp continuous_inl)
  have hB : ∀ k, IsPreconnected (B k) := fun k =>
    isPreconnected_range (hq.comp (continuous_inr.comp (continuous_const.prodMk continuous_id)))
  let s : Option {i // i < D.pair i} → Set D.RibbonSurface := fun o =>
    o.elim S0 (fun k => S0 ∪ B k)
  have hs : IsPreconnected (⋃ o, s o) := by
    refine isPreconnected_iUnion ⟨q (Sum.inl c), Set.mem_iInter.2 fun o => ?_⟩ fun o => ?_
    · cases o with
      | none => exact ⟨c, rfl⟩
      | some k => exact Or.inl ⟨c, rfl⟩
    · cases o with
      | none => exact hS0
      | some k =>
        obtain ⟨t⟩ : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
        refine IsPreconnected.union (q (Sum.inr (k, 0, t))) ?_ ⟨(0, t), rfl⟩ hS0 (hB k)
        exact ⟨_, (Quot.sound (RibbonGlue.start k t)).symm⟩
  have hu : (⋃ o, s o) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨p, rfl⟩ := Quot.exists_rep z
    rcases p with x | ⟨k, u, t⟩
    · exact Set.mem_iUnion.2 ⟨none, x, rfl⟩
    · exact Set.mem_iUnion.2 ⟨some k, Or.inr ⟨(u, t), rfl⟩⟩
  rw [hu] at hs
  exact connectedSpace_iff_univ.2 ⟨⟨q (Sum.inl c), Set.mem_univ _⟩, hs⟩

/-- The boundary walk of the parallel diagram swaps the arcs after `1` and `3`. -/
theorem boundaryPerm_parallel :
    (isolatedChords 2).boundaryPerm = Equiv.swap ⟨1, by decide⟩ ⟨3, by decide⟩ := by decide

/-- The boundary walk of the crossed diagram is one `4`-cycle. -/
theorem boundaryPerm_crossed :
    crossed.boundaryPerm = (finRotate (2 * crossed.degree))⁻¹ := by decide

/-- The boundary walk of `Θ` is the identity. -/
theorem boundaryPerm_theta : (isolatedChords 1).boundaryPerm = 1 := by decide

/-- `Σ_Θ` (an annulus) has two boundary circles. -/
theorem boundaryCount_theta : (isolatedChords 1).boundaryCount = 2 := by
  rw [boundaryCount, if_neg (by decide), Equiv.Perm.parts_partition, boundaryPerm_theta,
    Equiv.Perm.cycleType_one, Equiv.Perm.support_one]
  decide

/-- The empty diagram: `Σ_∅` is a disc, with one boundary circle and genus `0`.
Catalogue: qt-def-genus-of-a-chord-diagram. -/
theorem genus_empty : empty.boundaryCount = 1 ∧ empty.genus = 0 :=
  ⟨if_pos rfl, by decide⟩

/-- The parallel diagram of order 2 has `3` boundary circles on `Σ_D` (4 on the source's band
surface, which keeps the inner circle) and genus `0`.
Catalogue: qt-def-genus-of-a-chord-diagram. -/
theorem genus_parallel : (isolatedChords 2).boundaryCount = 3 ∧ (isolatedChords 2).genus = 0 := by
  have hs : Equiv.Perm.IsSwap (isolatedChords 2).boundaryPerm :=
    ⟨_, _, by decide, boundaryPerm_parallel⟩
  have hc : (isolatedChords 2).boundaryCount = 3 := by
    rw [boundaryCount, if_neg (by decide), Equiv.Perm.parts_partition, hs.isCycle.cycleType,
      boundaryPerm_parallel, Equiv.Perm.card_support_swap (by decide)]
    decide
  refine ⟨hc, ?_⟩
  rw [genus, hc]
  rfl

/-- The crossed diagram of order 2 has `1` boundary circle on `Σ_D` (2 on the source's band
surface) and genus `1`.
Catalogue: qt-def-genus-of-a-chord-diagram. -/
theorem genus_crossed : crossed.boundaryCount = 1 ∧ crossed.genus = 1 := by
  have h2 : 2 ≤ 2 * crossed.degree := by decide
  have hc : crossed.boundaryCount = 1 := by
    rw [boundaryCount, if_neg (by decide), Equiv.Perm.parts_partition, boundaryPerm_crossed,
      Equiv.Perm.cycleType_inv, Equiv.Perm.support_inv, cycleType_finRotate_of_le h2,
      support_finRotate_of_le h2]
    decide
  refine ⟨hc, ?_⟩
  rw [genus, hc]
  rfl

/-- The chord diagram with one chord has genus `0`.
Catalogue: qt-def-genus-of-a-chord-diagram. -/
theorem genus_theta : ChordDiagram.genus (ChordDiagram.mk (isolatedChords 1)) = 0 := by
  rw [ChordDiagram.genus, eq_theta_of_degree _ (degree_out (ChordDiagram.mk (isolatedChords 1))),
    genus, boundaryCount_theta]
  rfl

end ChordDiagramLongSanity

namespace AliasAgreement.LongChord

open LinearChordDiagram

/-- The linear 4T relators `D₂ - D₁ + D₄ - D₃` among all linear chord diagrams. -/
def printedRelators (R : Type*) [CommRing R] : Submodule R (LinearChordDiagram →₀ R) :=
  Submodule.span R {x | ∃ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ ∧
    x = Finsupp.single D₂ 1 - Finsupp.single D₁ 1 + Finsupp.single D₄ 1 - Finsupp.single D₃ 1}

/-- The linear chord diagrams of all orders modulo the linear 4T relators. -/
abbrev Printed (R : Type*) [CommRing R] : Type _ :=
  (LinearChordDiagram →₀ R) ⧸ printedRelators R

/-- A linear 4T relator lies in the span of the linear 4T relators. -/
theorem relator_mem (R : Type*) [CommRing R] {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : IsFourTerm D₁ D₂ D₃ D₄) :
    (Finsupp.single D₂ 1 - Finsupp.single D₁ 1 + Finsupp.single D₄ 1 - Finsupp.single D₃ 1 :
      LinearChordDiagram →₀ R) ∈ printedRelators R :=
  Submodule.subset_span ⟨D₁, D₂, D₃, D₄, h, rfl⟩

/-- Concatenation of linear chord diagrams is associative. -/
theorem concat_concat (D E F : LinearChordDiagram) :
    (D.concat E).concat F = D.concat (E.concat F) := by
  rw [LinearChordDiagram.ext_iff]
  refine ⟨by simp [concat, Nat.add_assoc], funext fun i => ?_⟩
  simp only [concat, Nat.sub_sub, mul_add]
  split_ifs <;> omega

/-- The empty diagram is a left unit for concatenation. -/
theorem empty_concat' (E : LinearChordDiagram) : empty.concat E = E := by
  rw [LinearChordDiagram.ext_iff]
  refine ⟨by simp [concat, empty], funext fun i => ?_⟩
  simp [concat, empty]

/-- The empty diagram is a right unit for concatenation. -/
theorem concat_empty' (D : LinearChordDiagram) : D.concat empty = D := by
  rw [LinearChordDiagram.ext_iff]
  refine ⟨by simp [concat, empty], funext fun i => ?_⟩
  simp only [concat, empty, id_eq]
  split_ifs with h
  · rfl
  · have := (D.pair_eq_self i).2 (by omega)
    omega

/-- A relabelling `D' = g ∘ D ∘ f` of the endpoints of `D` that fixes the points beyond
`D` survives concatenation with `E` on the right. -/
theorem pair_conj_right {D D' : LinearChordDiagram} (E : LinearChordDiagram)
    (hd : D'.degree = D.degree) (f g : ℕ → ℕ)
    (hf : ∀ j, j < 2 * D.degree → f j < 2 * D.degree) (hf' : ∀ j, 2 * D.degree ≤ j → f j = j)
    (hg' : ∀ j, 2 * D.degree ≤ j → g j = j) (H : ∀ i, D'.pair i = g (D.pair (f i))) (i : ℕ) :
    (D'.concat E).pair i = g ((D.concat E).pair (f i)) := by
  change (if i < 2 * D'.degree then D'.pair i else E.pair (i - 2 * D'.degree) + 2 * D'.degree) =
    g (if f i < 2 * D.degree then D.pair (f i) else E.pair (f i - 2 * D.degree) + 2 * D.degree)
  rw [hd]
  by_cases hi : i < 2 * D.degree
  · rw [if_pos hi, if_pos (hf i hi), H]
  · rw [if_neg hi, hf' i (by omega), if_neg hi]
    exact (hg' _ (Nat.le_add_left _ _)).symm

/-- A relabelling `E' = g ∘ E ∘ f` of the endpoints of `E` survives concatenation with
`D` on the left, shifted by the `2 deg D` endpoints of `D`. -/
theorem pair_conj_left {E E' : LinearChordDiagram} (D : LinearChordDiagram)
    (f g f' g' : ℕ → ℕ)
    (hf : ∀ j, j < 2 * D.degree → f' j = j) (hg : ∀ j, j < 2 * D.degree → g' j = j)
    (hf2 : ∀ j, 2 * D.degree ≤ j → f' j = f (j - 2 * D.degree) + 2 * D.degree)
    (hg2 : ∀ j, g' (j + 2 * D.degree) = g j + 2 * D.degree)
    (H : ∀ i, E'.pair i = g (E.pair (f i))) (i : ℕ) :
    (D.concat E').pair i = g' ((D.concat E).pair (f' i)) := by
  change (if i < 2 * D.degree then D.pair i else E'.pair (i - 2 * D.degree) + 2 * D.degree) =
    g' (if f' i < 2 * D.degree then D.pair (f' i) else
      E.pair (f' i - 2 * D.degree) + 2 * D.degree)
  by_cases hi : i < 2 * D.degree
  · rw [if_pos hi, hf i hi, if_pos hi, hg _ (ChordDiagramLongSanity.pair_lt D hi)]
  · rw [if_neg hi, hf2 i (by omega),
      if_neg (show ¬ (f (i - 2 * D.degree) + 2 * D.degree < 2 * D.degree) by omega),
      Nat.add_sub_cancel, hg2, H]

/-- A 4T quadruple stays one after concatenating the same diagram on the right. -/
theorem fourTerm_concat_right {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄)
    (E : LinearChordDiagram) :
    IsFourTerm (D₁.concat E) (D₂.concat E) (D₃.concat E) (D₄.concat E) := by
  obtain ⟨h2, h3, h4, a, b, ha, hab, hpa, H2, H3, H4⟩ := h
  have ha2 : a < 2 * D₁.degree := by
    by_contra h'
    have := (D₁.pair_eq_self a).2 (by omega)
    omega
  have hb2 : b < 2 * D₁.degree := by
    rw [← hpa]
    exact ChordDiagramLongSanity.pair_lt D₁ ha2
  refine ⟨by simp [concat, h2], by simp [concat, h3], by simp [concat, h4], a, b, ha, hab,
    ?_, ?_, ?_, ?_⟩
  · change (if a < 2 * D₁.degree then D₁.pair a else _) = b
    rw [if_pos ha2, hpa]
  · exact pair_conj_right E h2 (Equiv.swap (a - 1) a) (Equiv.swap (a - 1) a)
      (fun j hj => by rw [Equiv.swap_apply_def]; split_ifs <;> omega)
      (fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) H2
  · exact pair_conj_right E h3
      (fun i => if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i)
      (fun j => if j = a - 1 then b - 1 else if a ≤ j ∧ j < b then j - 1 else j)
      (fun j hj => by split_ifs <;> omega)
      (fun j hj => by split_ifs <;> omega)
      (fun j hj => by split_ifs <;> omega) H3
  · have h43 : D₄.degree = D₃.degree := h4.trans h3.symm
    exact pair_conj_right E h43 (Equiv.swap (b - 1) b) (Equiv.swap (b - 1) b)
      (fun j hj => by rw [h3] at hj ⊢; rw [Equiv.swap_apply_def]; split_ifs <;> omega)
      (fun j hj => by
        rw [h3] at hj
        exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (fun j hj => by
        rw [h3] at hj
        exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) H4

/-- A 4T quadruple stays one after concatenating the same diagram on the left. -/
theorem fourTerm_concat_left {E₁ E₂ E₃ E₄ : LinearChordDiagram} (h : IsFourTerm E₁ E₂ E₃ E₄)
    (D : LinearChordDiagram) :
    IsFourTerm (D.concat E₁) (D.concat E₂) (D.concat E₃) (D.concat E₄) := by
  obtain ⟨h2, h3, h4, a, b, ha, hab, hpa, H2, H3, H4⟩ := h
  refine ⟨by simp [concat, h2], by simp [concat, h3], by simp [concat, h4], a + 2 * D.degree,
    b + 2 * D.degree, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · change (if a + 2 * D.degree < 2 * D.degree then D.pair (a + 2 * D.degree) else
      E₁.pair (a + 2 * D.degree - 2 * D.degree) + 2 * D.degree) = _
    rw [if_neg (show ¬ (a + 2 * D.degree < 2 * D.degree) by omega), Nat.add_sub_cancel, hpa]
  · exact pair_conj_left D (Equiv.swap (a - 1) a) (Equiv.swap (a - 1) a)
      (Equiv.swap (a + 2 * D.degree - 1) (a + 2 * D.degree))
      (Equiv.swap (a + 2 * D.degree - 1) (a + 2 * D.degree))
      (fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (fun j hj => by simp only [Equiv.swap_apply_def]; split_ifs <;> omega)
      (fun j => by simp only [Equiv.swap_apply_def]; split_ifs <;> omega) H2
  · exact pair_conj_left D
      (fun i => if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i)
      (fun j => if j = a - 1 then b - 1 else if a ≤ j ∧ j < b then j - 1 else j)
      (fun i => if i = b + 2 * D.degree - 1 then a + 2 * D.degree - 1 else
        if a + 2 * D.degree - 1 ≤ i ∧ i < b + 2 * D.degree - 1 then i + 1 else i)
      (fun j => if j = a + 2 * D.degree - 1 then b + 2 * D.degree - 1 else
        if a + 2 * D.degree ≤ j ∧ j < b + 2 * D.degree then j - 1 else j)
      (fun j hj => by split_ifs <;> omega)
      (fun j hj => by split_ifs <;> omega)
      (fun j hj => by split_ifs <;> omega)
      (fun j => by split_ifs <;> omega) H3
  · exact pair_conj_left D (Equiv.swap (b - 1) b) (Equiv.swap (b - 1) b)
      (Equiv.swap (b + 2 * D.degree - 1) (b + 2 * D.degree))
      (Equiv.swap (b + 2 * D.degree - 1) (b + 2 * D.degree))
      (fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (fun j hj => by simp only [Equiv.swap_apply_def]; split_ifs <;> omega)
      (fun j => by simp only [Equiv.swap_apply_def]; split_ifs <;> omega) H4

/-- Two linear maps out of the printed space agree once they agree on the diagrams. -/
theorem printed_ext (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {φ ψ : Printed R →ₗ[R] M}
    (h : ∀ E, φ (Submodule.Quotient.mk (.single E 1)) = ψ (Submodule.Quotient.mk (.single E 1))) :
    φ = ψ := by
  ext E
  exact h E

/-- Concatenation on the left with `D`, on the printed space. -/
def leftConcat (R : Type*) [CommRing R] (D : LinearChordDiagram) : Printed R →ₗ[R] Printed R :=
  (printedRelators R).mapQ (printedRelators R) (Finsupp.lmapDomain R R D.concat) <|
    Submodule.span_le.2 fun _ ⟨E₁, E₂, E₃, E₄, h, hx⟩ => by
      subst hx
      rw [SetLike.mem_coe, Submodule.mem_comap]
      simp only [map_sub, map_add, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact relator_mem R (fourTerm_concat_left h D)

/-- `leftConcat D` sends the class of `E` to the class of `D E`. -/
theorem leftConcat_mk (R : Type*) [CommRing R] (D E : LinearChordDiagram) :
    leftConcat R D (Submodule.Quotient.mk (.single E 1)) =
      Submodule.Quotient.mk (.single (D.concat E) 1) := by
  change Submodule.Quotient.mk (Finsupp.mapDomain D.concat (Finsupp.single E 1)) = _
  rw [Finsupp.mapDomain_single]

/-- The action of `A(↑)` on the printed space by concatenation on the left. -/
def toEndPrinted (R : Type*) [CommRing R] :
    LinearChordDiagramAlgebra R →ₐ[R] Module.End R (Printed R) :=
  RingQuot.liftAlgHom R ⟨LinearChordDiagram.liftMul R (leftConcat R)
    (show leftConcat R LinearChordDiagram.empty = 1 from printed_ext R fun F => by
      rw [leftConcat_mk, empty_concat', Module.End.one_apply])
    (show ∀ D E, leftConcat R (D.concat E) = leftConcat R D * leftConcat R E from
      fun D E => printed_ext R fun F => by
        rw [Module.End.mul_apply, leftConcat_mk, leftConcat_mk, leftConcat_mk, concat_concat]),
    fun _ _ h => by
      refine h.map_eq _ fun D₁ D₂ D₃ D₄ h => ?_
      simp only [LinearChordDiagram.liftMul_of]
      refine printed_ext R fun F => ?_
      rw [LinearMap.add_apply, LinearMap.add_apply, leftConcat_mk, leftConcat_mk, leftConcat_mk,
        leftConcat_mk, ← sub_eq_zero]
      have e := (Submodule.Quotient.mk_eq_zero _).2 (relator_mem R (fourTerm_concat_right h F))
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub] at e
      rw [← e]
      abel⟩

/-- From `A(↑)` to the printed space: act on the class of the empty diagram. -/
def algebraToPrinted (R : Type*) [CommRing R] : LinearChordDiagramAlgebra R →ₗ[R] Printed R :=
  LinearMap.applyₗ (Submodule.Quotient.mk (.single empty 1) : Printed R) ∘ₗ
    (toEndPrinted R).toLinearMap

/-- `algebraToPrinted` sends the class of a diagram in `A(↑)` to its class. -/
theorem algebraToPrinted_mk (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    algebraToPrinted R (LinearChordDiagramAlgebra.mk R D) =
      Submodule.Quotient.mk (.single D 1) := by
  change toEndPrinted R (RingQuot.mkAlgHom R _ (MonoidAlgebra.of R LinearChordDiagram D))
    (Submodule.Quotient.mk (.single empty 1)) = _
  rw [toEndPrinted, RingQuot.liftAlgHom_mkAlgHom_apply, LinearChordDiagram.liftMul_of,
      leftConcat_mk,
    concat_empty']

/-- From the printed space to `A(↑)`: a diagram to its class. -/
def printedToAlgebra (R : Type*) [CommRing R] : Printed R →ₗ[R] LinearChordDiagramAlgebra R :=
  (printedRelators R).liftQ (Finsupp.linearCombination R (LinearChordDiagramAlgebra.mk R)) <|
    Submodule.span_le.2 fun _ ⟨D₁, D₂, D₃, D₄, h, hx⟩ => by
      subst hx
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
      have e := RingQuot.mkAlgHom_rel R
        (LinearChordDiagram.Rel.fourTerm (R := R) h)
      rw [map_add, map_add] at e
      change LinearChordDiagramAlgebra.mk R D₂ + LinearChordDiagramAlgebra.mk R D₄ =
        LinearChordDiagramAlgebra.mk R D₁ + LinearChordDiagramAlgebra.mk R D₃ at e
      rw [show ∀ x y z w : LinearChordDiagramAlgebra R, x - y + z - w = (x + z) - (y + w) from
        fun _ _ _ _ => by abel, e, sub_self]

/-- `printedToAlgebra` sends the class of a diagram to its class in `A(↑)`. -/
theorem printedToAlgebra_mk (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    printedToAlgebra R (Submodule.Quotient.mk (.single D 1)) =
      LinearChordDiagramAlgebra.mk R D := by
  change Finsupp.linearCombination R (LinearChordDiagramAlgebra.mk R) (Finsupp.single D 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Every element of `A(↑)` is a linear combination of classes of diagrams. -/
theorem printedToAlgebra_surjective (R : Type*) [CommRing R] :
    Function.Surjective (printedToAlgebra R) := by
  have hS : ∀ x : LinearChordDiagramAlgebra R,
      x ∈ Submodule.span R (Set.range (LinearChordDiagramAlgebra.mk R)) := by
    intro x
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (LinearChordDiagram.Rel R) x
    induction y using MonoidAlgebra.induction_on with
    | of D => exact Submodule.subset_span ⟨D, rfl⟩
    | smul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
    | add a b ha hb =>
      rw [map_add]
      exact add_mem ha hb
  have hle : Submodule.span R (Set.range (LinearChordDiagramAlgebra.mk R)) ≤
      LinearMap.range (printedToAlgebra R) :=
    Submodule.span_le.2 (by
      rintro _ ⟨D, rfl⟩
      exact ⟨_, printedToAlgebra_mk R D⟩)
  exact fun x => LinearMap.mem_range.1 (hle (hS x))

/-- `algebraToPrinted` undoes `printedToAlgebra`. -/
theorem algebraToPrinted_comp (R : Type*) [CommRing R] :
    algebraToPrinted R ∘ₗ printedToAlgebra R = LinearMap.id :=
  printed_ext R fun D => by
    change algebraToPrinted R (printedToAlgebra R (Submodule.Quotient.mk (.single D 1))) = _
    rw [printedToAlgebra_mk, algebraToPrinted_mk]
    rfl

/-- The printed space is linearly equivalent to `A(↑)`, a diagram to its class. -/
def printedEquivAlgebra (R : Type*) [CommRing R] : Printed R ≃ₗ[R] LinearChordDiagramAlgebra R :=
  LinearEquiv.ofLinearMap (printedToAlgebra R) (algebraToPrinted R)
    (LinearMap.ext fun x => by
      obtain ⟨p, rfl⟩ := printedToAlgebra_surjective R x
      exact congrArg (printedToAlgebra R) (LinearMap.congr_fun (algebraToPrinted_comp R) p))
    (algebraToPrinted_comp R)

/-- The algebra `A(↑)` of linear chord diagrams agrees with the source's space of linear chord
diagrams modulo the linear 4-term relations: the quotient of the free module on all linear chord
diagrams by the span of the linear 4T relators `D₂ - D₁ + D₄ - D₃` is linearly equivalent to it,
a diagram going to its class; the product is concatenation of the lines and the empty diagram is
the unit. -/
theorem longDiagrams_agreement (R : Type*) [CommRing R] :
    ∃ e : ((LinearChordDiagram →₀ R) ⧸ Submodule.span R {x : LinearChordDiagram →₀ R |
        ∃ D₁ D₂ D₃ D₄, LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄ ∧
          x = Finsupp.single D₂ 1 - Finsupp.single D₁ 1 + Finsupp.single D₄ 1 -
            Finsupp.single D₃ 1}) ≃ₗ[R] LinearChordDiagramAlgebra R,
      (∀ D : LinearChordDiagram,
        e (Submodule.Quotient.mk (Finsupp.single D 1)) = LinearChordDiagramAlgebra.mk R D) ∧
      (∀ D E : LinearChordDiagram,
        LinearChordDiagramAlgebra.mk R D * LinearChordDiagramAlgebra.mk R E =
          LinearChordDiagramAlgebra.mk R (LinearChordDiagram.concat D E)) ∧
      LinearChordDiagramAlgebra.mk R LinearChordDiagram.empty = 1 := by
  refine ⟨printedEquivAlgebra R, fun D => printedToAlgebra_mk R D, fun D E => ?_, ?_⟩
  · exact ((congrArg _ (LinearChordDiagram.of_concat R D E)).trans (map_mul _ _ _)).symm
  · exact (congrArg _ (LinearChordDiagram.of_empty R)).trans (map_one _)

end AliasAgreement.LongChord

namespace AliasAgreement.Graph

/-- `LinearChordDiagram.intersectionGraph`, a Mathlib `SimpleGraph` on the chords (each named by
its first endpoint), is the source's intersection graph: two chords are adjacent iff their
endpoints interlace, that is, exactly one endpoint of the second chord lies strictly between the
two endpoints of the first (no chord is adjacent to itself). -/
theorem intersectionGraph_adj (D : LinearChordDiagram) (a b : {i // i < D.pair i}) :
    (LinearChordDiagram.intersectionGraph D).Adj a b ↔
      ((a.1 < b.1 ∧ b.1 < D.pair a.1) ↔ ¬ (a.1 < D.pair b.1 ∧ D.pair b.1 < D.pair a.1)) := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  change (i < j ∧ j < D.pair i ∧ D.pair i < D.pair j ∨ j < i ∧ i < D.pair j ∧
      D.pair j < D.pair i) ↔ ((i < j ∧ j < D.pair i) ↔ ¬ (i < D.pair j ∧ D.pair j < D.pair i))
  have h1 : j ≠ D.pair i := fun h => by
    have e : D.pair j = i := by rw [h, D.pair_pair]
    omega
  have h3 : D.pair j ≠ i := fun h => by
    have e : j = D.pair i := by rw [← h, D.pair_pair]
    omega
  have h2 : j = i ∨ D.pair j ≠ D.pair i := by
    by_cases h : D.pair j = D.pair i
    · exact Or.inl (by rw [← D.pair_pair j, h, D.pair_pair])
    · exact Or.inr h
  constructor
  · intro h
    omega
  · intro h
    by_cases p : i < j ∧ j < D.pair i
    · have q := h.1 p
      omega
    · have q : i < D.pair j ∧ D.pair j < D.pair i := by
        by_contra q
        exact p (h.2 q)
      rcases eq_or_ne j i with rfl | hji
      · omega
      · omega

end AliasAgreement.Graph

namespace ChordDiagramLongSanity

open LinearChordDiagram

/-- The linear 4T relators of order `2` over `ℚ` contain `P - N`, the parallel diagram
`{0, 1}, {2, 3}` minus the nested diagram `{0, 3}, {1, 2}`: it is the relator `D₂ - D₁ + D₄ - D₃` of
the quadruple nested, crossed, crossed, parallel on the chord `{1, 2}`, whose two crossed terms
cancel. The one-chord diagram `Θ` of order `1` is not a relator: the sum of coefficients vanishes on
every relator and is `1` on `Θ`. The zero submodule fails the first half, the whole space the
second.
Catalogue: qt-not-a-n-fr-long-and-a-fr-long. -/
theorem fourTermRelators_mem_two :
    (Finsupp.single ⟨isolatedChords 2, rfl⟩ 1 - Finsupp.single ⟨nested, rfl⟩ 1 :
        {D : LinearChordDiagram // D.degree = 2} →₀ ℚ) ∈ fourTermRelators ℚ 2 ∧
      (Finsupp.single ⟨isolatedChords 1, rfl⟩ 1 : {D : LinearChordDiagram // D.degree = 1} →₀ ℚ) ∉
        fourTermRelators ℚ 1 := by
  refine ⟨?_, fun h => theta_ne_zero_framedModule ((Submodule.Quotient.mk_eq_zero _).2 h)⟩
  refine Submodule.subset_span ⟨![nested, crossed, crossed, isolatedChords 2],
    fun i => by fin_cases i <;> rfl, fourTerm_one_two, ?_⟩
  show _ = Finsupp.single (⟨crossed, rfl⟩ : {D : LinearChordDiagram // D.degree = 2}) (1 : ℚ) -
    Finsupp.single ⟨nested, rfl⟩ 1 + Finsupp.single ⟨isolatedChords 2, rfl⟩ 1 -
      Finsupp.single ⟨crossed, rfl⟩ 1
  abel

/-- In `(A^fr_2)_long` over `ℚ` the classes of the crossed diagram `{0, 2}, {1, 3}` and of the
parallel diagram `{0, 1}, {2, 3}` differ: the number of intersecting chord pairs, `1` on the first
and `0` on the second, respects every linear 4T relation and so is read off the quotient. A
collapsed module (a point, or the quotient by all differences of diagrams) would identify them.
Catalogue: qt-not-a-n-fr-long-and-a-fr-long. -/
theorem framedModule_crossed_ne_parallel :
    (Submodule.Quotient.mk (Finsupp.single ⟨crossed, rfl⟩ 1) : FramedModule ℚ 2) ≠
      Submodule.Quotient.mk (Finsupp.single ⟨isolatedChords 2, rfl⟩ 1) := by
  intro h
  have hk : fourTermRelators ℚ 2 ≤ LinearMap.ker (Finsupp.linearCombination ℚ
      fun D : {D : LinearChordDiagram // D.degree = 2} => (D.1.intersectionNumber : ℚ)) := by
    refine Submodule.span_le.2 fun _ ⟨D, _, h4, hx⟩ => ?_
    subst hx
    have e := intersectionNumber_fourTerm h4
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
      Finsupp.linearCombination_single, smul_eq_mul, one_mul]
    exact_mod_cast e
  have h2 := congrArg ((fourTermRelators ℚ 2).liftQ _ hk) h
  simp only [Submodule.liftQ_apply, Finsupp.linearCombination_single, smul_eq_mul, one_mul,
    intersectionNumber_crossed, intersectionNumber_parallel] at h2
  norm_num at h2

/-- `(A^fr)_long` over `ℚ` holds an element whose piece in degree `1` is the class of the one-chord
diagram `Θ` and whose piece in degree `2` is the class of the crossed diagram, the first piece
nonzero (it is `Θ` placed in degree `1` plus the crossed diagram placed in degree `2`). A graded
module with a single or a trivial piece cannot carry both.
Catalogue: qt-not-a-n-fr-long-and-a-fr-long. -/
theorem gradedFramedModule_two_pieces :
    ∃ x : GradedFramedModule ℚ,
      x 1 = Submodule.Quotient.mk (Finsupp.single ⟨isolatedChords 1, rfl⟩ 1) ∧
        x 2 = Submodule.Quotient.mk (Finsupp.single ⟨crossed, rfl⟩ 1) ∧ x 1 ≠ 0 := by
  refine ⟨DirectSum.of (FramedModule ℚ) 1
      (Submodule.Quotient.mk (Finsupp.single ⟨isolatedChords 1, rfl⟩ 1)) +
    DirectSum.of (FramedModule ℚ) 2 (Submodule.Quotient.mk (Finsupp.single ⟨crossed, rfl⟩ 1)),
    ?_, ?_, ?_⟩
  · rw [DirectSum.add_apply, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide),
      add_zero]
  · rw [DirectSum.add_apply, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide),
      zero_add]
  · rw [DirectSum.add_apply, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide),
      add_zero]
    exact theta_ne_zero_framedModule

/-- The closure map sends the class of the one-chord long diagram `Θ` (order `1`) over `ℚ` to the
class of the circular one-chord diagram, with coefficient `+1`; over `ℤ` the closures of the crossed
and the parallel long diagrams of order `2` stay apart (the number of intersecting chord pairs, `1`
and `0`, is read off `A^fr_2`). The zero map, a sign `(-1)ⁿ`, or a map forgetting the chords fails.
Catalogue: qt-con-closure-map-from-linear-to-circular-chord-diagrams. -/
theorem closeUp_theta_crossed :
    LinearChordDiagram.closeUp ℚ 1
        (Submodule.Quotient.mk (Finsupp.single ⟨isolatedChords 1, rfl⟩ 1)) =
      Submodule.Quotient.mk (Finsupp.single ⟨ChordDiagram.mk (isolatedChords 1), rfl⟩ 1) ∧
    LinearChordDiagram.closeUp ℤ 2 (Submodule.Quotient.mk (Finsupp.single ⟨crossed, rfl⟩ 1)) ≠
      LinearChordDiagram.closeUp ℤ 2
        (Submodule.Quotient.mk (Finsupp.single ⟨isolatedChords 2, rfl⟩ 1)) := by
  have hc : ∀ (R : Type) [CommRing R] (n : ℕ) (D : {D : LinearChordDiagram // D.degree = n}),
      LinearChordDiagram.closeUp R n (Submodule.Quotient.mk (Finsupp.single D 1)) =
        Submodule.Quotient.mk (Finsupp.single ⟨ChordDiagram.mk D.1, D.2⟩ 1) := by
    intro R _ n D
    change Submodule.Quotient.mk (Finsupp.mapDomain _ (Finsupp.single D 1)) = _
    rw [Finsupp.mapDomain_single]
  refine ⟨hc ℚ 1 _, fun h => ?_⟩
  obtain ⟨f, hf⟩ := exists_intersectionNumber_framedModule 2
  have h2 := congrArg f h
  rw [hc, hc, hf, hf] at h2
  simp only [intersectionNumber_mk, intersectionNumber_crossed, intersectionNumber_parallel] at h2
  norm_num at h2

/-- The nested diagram `{0, 3}, {1, 2}` is 2T-related to itself by the second clause (the pair
`(D₂, D₃)` of the 4T quadruple crossed, nested, nested, crossed on the chord `{1, 3}`), while the
nested and the crossed diagrams (genus `0` and `1`) are not 2T-related. The empty relation fails the
first half, the total relation the second.
Catalogue: qt-def-2-term-relation. -/
theorem isTwoTerm_nested_nested :
    LinearChordDiagram.IsTwoTerm nested nested ∧ ¬ LinearChordDiagram.IsTwoTerm nested crossed :=
  ⟨Or.inr ⟨crossed, crossed, fourTerm_one_three⟩, not_isTwoTerm_nested_crossed⟩

/-- The arc point of endpoint `1` at offset `0` among `2` chords is at angle `π / 2`, that is the
point `i`; among `1` chord it is at angle `π`, the point `-1`. A constant point (the centre `0`, or
`1`) gives neither.
Catalogue: qt-con-ribbon-surface-of-a-chord-diagram. -/
theorem arcPoint_values :
    (arcPoint 2 1 0 : ℂ) = Complex.I ∧ (arcPoint 1 1 0 : ℂ) = -1 := by
  have e1 : Real.pi * (((1 : ℕ) : ℝ) + 0 / 4) / ((2 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
  have e2 : Real.pi * (((1 : ℕ) : ℝ) + 0 / 4) / ((1 : ℕ) : ℝ) = Real.pi := by push_cast; ring
  constructor
  · change Complex.exp ((Real.pi * (((1 : ℕ) : ℝ) + 0 / 4) / ((2 : ℕ) : ℝ) : ℝ) * Complex.I) = _
    rw [e1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  · change Complex.exp ((Real.pi * (((1 : ℕ) : ℝ) + 0 / 4) / ((1 : ℕ) : ℝ) : ℝ) * Complex.I) = _
    rw [e2, Complex.exp_pi_mul_I]

/-- The bands among the pieces of `Σ_D` for the crossed diagram `{0, 2}, {1, 3}` are labelled by the
lower ends `0` and `1` of its two chords, and by nothing else. Labelling by all endpoints would give
`{0, 1, 2, 3}`; a piece type without bands would give the empty set.
Catalogue: qt-con-ribbon-surface-of-a-chord-diagram. -/
theorem ribbonPiece_crossed_bands :
    {n : ℕ | ∃ p : crossed.RibbonPiece, Sum.elim (fun _ => False) (fun b => b.1.1 = n) p} =
      {0, 1} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z | ⟨⟨i, hi⟩, s, t⟩, hp⟩
    · simp only [Sum.elim_inl] at hp
    · simp only [Sum.elim_inr] at hp
      subst hp
      have hpi : crossed.pair i = if i < 4 then (i + 2) % 4 else i := rfl
      rw [hpi] at hi
      split_ifs at hi <;> omega
  · rintro (rfl | rfl)
    · exact ⟨Sum.inr (⟨0, by decide⟩, 0, ⟨0, by norm_num⟩), rfl⟩
    · exact ⟨Sum.inr (⟨1, by decide⟩, 0, ⟨0, by norm_num⟩), rfl⟩

/-- `(A^fr_n)_long → A(↑)`, the class of a long diagram of order `n` to its class. -/
def framedModuleToAlgebra (R : Type*) [CommRing R] (n : ℕ) :
    FramedModule R n →ₗ[R] LinearChordDiagramAlgebra R :=
  (fourTermRelators R n).liftQ
    (Finsupp.linearCombination R fun D => LinearChordDiagramAlgebra.mk R D.1) <|
    Submodule.span_le.2 fun _ ⟨D, _, h4, hx⟩ => by
      subst hx
      have e := RingQuot.mkAlgHom_rel R
        (LinearChordDiagram.Rel.fourTerm (R := R) h4)
      rw [map_add, map_add] at e
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
      rw [show ∀ x y z w : LinearChordDiagramAlgebra R, x - y + z - w = (x + z) - (y + w) from
        fun _ _ _ _ => by abel, sub_eq_zero]
      exact e

/-- `framedModuleToAlgebra` sends the class of a long diagram to its class in `A(↑)`. -/
theorem framedModuleToAlgebra_mk (R : Type*) [CommRing R] {n : ℕ}
    (D : {D : LinearChordDiagram // D.degree = n}) :
    framedModuleToAlgebra R n (Submodule.Quotient.mk (Finsupp.single D 1)) =
      LinearChordDiagramAlgebra.mk R D.1 := by
  change Finsupp.linearCombination R (fun D : {D : LinearChordDiagram // D.degree = n} =>
    LinearChordDiagramAlgebra.mk R D.1) (Finsupp.single D 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- The class in `A(○)` of a chord diagram, through any of its cuts. -/
def circleClass (R : Type*) [CommRing R] (C : ChordDiagram) : ChordDiagramAlgebra R :=
  Quot.liftOn C
    (fun D => RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R)
        (MonoidAlgebra.of R LinearChordDiagram D))
    fun _ _ h => RingQuot.mkAlgHom_rel R (LinearChordDiagram.circleRel.rotate h)

/-- `A^fr_n → A(○)`, the class of a chord diagram of order `n` to its class. -/
def circleFramedModuleToAlgebra (R : Type*) [CommRing R] (n : ℕ) :
    ChordDiagram.FramedModule R n →ₗ[R] ChordDiagramAlgebra R :=
  (ChordDiagram.fourTermRelators R n).liftQ
    (Finsupp.linearCombination R fun C => circleClass R C.1) <|
    Submodule.span_le.2 fun _ ⟨D, _, h4, hx⟩ => by
      subst hx
      have e := RingQuot.mkAlgHom_rel R
        (LinearChordDiagram.circleRel.fourTerm (R := R) h4)
      rw [map_add, map_add] at e
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
      rw [show ∀ x y z w : ChordDiagramAlgebra R, x - y + z - w = (x + z) - (y + w) from
        fun _ _ _ _ => by abel, sub_eq_zero]
      exact e

/-- `circleFramedModuleToAlgebra` sends the class of a chord diagram to its class. -/
theorem circleFramedModuleToAlgebra_mk (R : Type*) [CommRing R] {n : ℕ}
    (C : {C : ChordDiagram // C.degree = n}) :
    circleFramedModuleToAlgebra R n (Submodule.Quotient.mk (Finsupp.single C 1)) =
      circleClass R C.1 := by
  change Finsupp.linearCombination R (fun C : {C : ChordDiagram // C.degree = n} =>
    circleClass R C.1) (Finsupp.single C 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Closing long diagrams commutes with closing their classes: for every commutative ring `R` and
order `n` there are linear maps `i : (A^fr_n)_long → A(↑)`, the class of a long diagram to its
class, and `j : A^fr_n → A(○)` with `closeUp ∘ i = j ∘ closeUp n`. That `⨁ₙ A^fr_n → A(○)` is
bijective is not claimed here.
Catalogue: qt-con-closure-map-from-linear-to-circular-chord-diagrams. -/
theorem exists_closeUp_square (R : Type*) [CommRing R] (n : ℕ) :
    ∃ (i : FramedModule R n →ₗ[R] LinearChordDiagramAlgebra R)
      (j : ChordDiagram.FramedModule R n →ₗ[R] ChordDiagramAlgebra R),
      (∀ D, i (Submodule.Quotient.mk (Finsupp.single D 1)) = LinearChordDiagramAlgebra.mk R D.1) ∧
        ∀ x, algebraCloseUp R (i x) = j (LinearChordDiagram.closeUp R n x) := by
  refine ⟨framedModuleToAlgebra R n, circleFramedModuleToAlgebra R n,
    framedModuleToAlgebra_mk R, fun x => ?_⟩
  have key : (algebraCloseUp R).toLinearMap ∘ₗ framedModuleToAlgebra R n =
      circleFramedModuleToAlgebra R n ∘ₗ LinearChordDiagram.closeUp R n := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_)
    have hL : LinearChordDiagram.closeUp R n (Submodule.Quotient.mk (Finsupp.single D 1)) =
        Submodule.Quotient.mk (Finsupp.single ⟨ChordDiagram.mk D.1, D.2⟩ 1) := by
      change Submodule.Quotient.mk (Finsupp.mapDomain
        (fun D : {D : LinearChordDiagram // D.degree = n} =>
          (⟨ChordDiagram.mk D.1, D.2⟩ : {C : ChordDiagram // C.degree = n}))
        (Finsupp.single D 1)) = _
      rw [Finsupp.mapDomain_single]
    change algebraCloseUp R
        (framedModuleToAlgebra R n (Submodule.Quotient.mk (Finsupp.single D 1))) =
      circleFramedModuleToAlgebra R n
        (LinearChordDiagram.closeUp R n (Submodule.Quotient.mk (Finsupp.single D 1)))
    rw [framedModuleToAlgebra_mk, hL, circleFramedModuleToAlgebra_mk,
      algebraCloseUp, LinearChordDiagramAlgebra.mk,
      RingQuot.liftAlgHom_mkAlgHom_apply]
    rfl
  exact LinearMap.congr_fun key x

end ChordDiagramLongSanity

namespace ChordDiagramLongSanity

open LinearChordDiagram

/-- The algebra homomorphism `A(○) → ℚ[X]` which sends the class of a diagram with `n`
chords to `Xⁿ`; all the relations of `A(○)` are between diagrams with the same number of chords,
and the number of chords of a connected sum is the sum. -/
def circleDegreeHom : ChordDiagramAlgebra ℚ →ₐ[ℚ] Polynomial ℚ :=
  RingQuot.liftAlgHom ℚ
    ⟨LinearChordDiagram.liftMul ℚ
      (fun D : LinearChordDiagram => (Polynomial.X : Polynomial ℚ) ^ D.degree)
      (show (Polynomial.X : Polynomial ℚ) ^ LinearChordDiagram.empty.degree = 1 from pow_zero _)
      (show ∀ D E : LinearChordDiagram, (Polynomial.X : Polynomial ℚ) ^ (D.concat E).degree =
        Polynomial.X ^ D.degree * Polynomial.X ^ E.degree from fun D E => pow_add _ _ _),
      fun x y h => by
        refine h.map_eq _ ?_ ?_
        · intro D₁ D₂ D₃ D₄ h
          simp only [LinearChordDiagram.liftMul_of, h.1, h.2.1, h.2.2.1]
        · intro D E h
          simp only [LinearChordDiagram.liftMul_of, h.1]⟩

/-- The degree homomorphism sends the class of a diagram with `n` chords to `Xⁿ`. -/
theorem circleDegreeHom_mk (D : LinearChordDiagram) :
    circleDegreeHom (ChordDiagramAlgebra.mk ℚ D) = Polynomial.X ^ D.degree := by
  rw [circleDegreeHom, ChordDiagramAlgebra.mk, RingQuot.liftAlgHom_mkAlgHom_apply,
    LinearChordDiagram.liftMul_of]

/-- The closure map `A(↑) → A(○)` sends the class of a long diagram to the class of the same
diagram on the circle: every chord keeps its two endpoints, over every commutative ring.
Catalogue: qt-con-closure-map-from-linear-to-circular-chord-diagrams. -/
theorem algebraCloseUp_mk (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    algebraCloseUp R (LinearChordDiagramAlgebra.mk R D) =
      ChordDiagramAlgebra.mk R D := by
  rw [algebraCloseUp, LinearChordDiagramAlgebra.mk,
    RingQuot.liftAlgHom_mkAlgHom_apply]
  rfl

/-- Closing up forgets where the circle was cut: if the long diagram `E` is the long diagram `D`
cut one endpoint later, the two have the same closure in `A(○)`.
Catalogue: qt-con-closure-map-from-linear-to-circular-chord-diagrams. -/
theorem algebraCloseUp_eq_of_isRotation (R : Type*) [CommRing R] {D E : LinearChordDiagram}
    (h : IsCutShift D E) :
    algebraCloseUp R (LinearChordDiagramAlgebra.mk R D) =
      algebraCloseUp R (LinearChordDiagramAlgebra.mk R E) := by
  rw [algebraCloseUp_mk, algebraCloseUp_mk]
  exact RingQuot.mkAlgHom_rel R (LinearChordDiagram.circleRel.rotate h)

/-- Closing up keeps the number of chords: the closure of a long diagram with `n` chords has
degree `n`, read off by the homomorphism `A(○) → ℚ[X]`, diagram with `n` chords `↦ Xⁿ`. In
particular the closure of the one-chord diagram is neither the unit nor zero, and a sign `(-1)ⁿ`
or a map forgetting the chords fails.
Catalogue: qt-con-closure-map-from-linear-to-circular-chord-diagrams. -/
theorem circleDegreeHom_algebraCloseUp (D : LinearChordDiagram) :
    circleDegreeHom (algebraCloseUp ℚ (LinearChordDiagramAlgebra.mk ℚ D)) =
      Polynomial.X ^ D.degree := by
  rw [algebraCloseUp_mk, circleDegreeHom_mk]

/-- The closure of the one-chord long diagram `Θ` is not the unit of `A(○)` and is not zero.
Catalogue: qt-con-closure-map-from-linear-to-circular-chord-diagrams. -/
theorem algebraCloseUp_theta_ne :
    algebraCloseUp ℚ (LinearChordDiagramAlgebra.mk ℚ (isolatedChords 1)) ≠ 1 ∧
      algebraCloseUp ℚ (LinearChordDiagramAlgebra.mk ℚ (isolatedChords 1)) ≠
        0 := by
  have h := circleDegreeHom_algebraCloseUp (isolatedChords 1)
  rw [show (isolatedChords 1).degree = 1 from rfl, pow_one] at h
  refine ⟨fun h1 => ?_, fun h0 => ?_⟩
  · rw [h1, map_one, ← Polynomial.C_1] at h
    exact Polynomial.X_ne_C 1 h.symm
  · rw [h0, map_zero] at h
    exact Polynomial.X_ne_zero h.symm

/-- The closure map `A(↑) → A(○)` is onto: every element of `A(○)` is a combination of products of
circular diagrams, and each is the closure of any of its cuts.
Catalogue: qt-con-closure-map-from-linear-to-circular-chord-diagrams. -/
theorem algebraCloseUp_surjective (R : Type*) [CommRing R] :
    Function.Surjective (algebraCloseUp R) := by
  intro y
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (LinearChordDiagram.circleRel R) y
  refine ⟨RingQuot.mkAlgHom R (LinearChordDiagram.Rel R) a, ?_⟩
  rw [algebraCloseUp, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The closure map `(A^fr_n)_long → A^fr_n` sends the class of a long diagram with `n` chords to
the class of its closure, with coefficient `1`, over every commutative ring and in every order.
Catalogue: qt-con-closure-map-from-linear-to-circular-chord-diagrams. -/
theorem closeUp_mk (R : Type*) [CommRing R] (n : ℕ)
    (D : {D : LinearChordDiagram // D.degree = n}) :
    LinearChordDiagram.closeUp R n (Submodule.Quotient.mk (Finsupp.single D 1)) =
      Submodule.Quotient.mk (Finsupp.single ⟨ChordDiagram.mk D.1, D.2⟩ 1) := by
  change Submodule.Quotient.mk (Finsupp.mapDomain _ (Finsupp.single D 1)) = _
  rw [Finsupp.mapDomain_single]

/-- Two cuts of one circular diagram have the same closure in `A^fr_n`: if the long diagram `E` is
the long diagram `D` cut one endpoint later, their classes in `(A^fr_n)_long` go to the same
element.
Catalogue: qt-con-closure-map-from-linear-to-circular-chord-diagrams. -/
theorem closeUp_eq_of_isRotation (R : Type*) [CommRing R] {n : ℕ} {D E : LinearChordDiagram}
    (hD : D.degree = n) (hE : E.degree = n) (h : IsCutShift D E) :
    LinearChordDiagram.closeUp R n (Submodule.Quotient.mk (Finsupp.single ⟨D, hD⟩ 1)) =
      LinearChordDiagram.closeUp R n (Submodule.Quotient.mk (Finsupp.single ⟨E, hE⟩ 1)) := by
  rw [closeUp_mk, closeUp_mk]
  have e : (⟨ChordDiagram.mk D, hD⟩ : {C : ChordDiagram // C.degree = n}) =
      ⟨ChordDiagram.mk E, hE⟩ := Subtype.ext (Quot.sound h)
  rw [e]

end ChordDiagramLongSanity

namespace ChordDiagramLongSanity

open LinearChordDiagram AliasAgreement.LongChord

/-- The class of a linear chord diagram in `(A^fr)_long`, placed in the summand of its
degree. -/
def diagramClass (R : Type*) [CommRing R] (D : LinearChordDiagram) : GradedFramedModule R :=
  DirectSum.of (FramedModule R) D.degree (Submodule.Quotient.mk (Finsupp.single ⟨D, rfl⟩ 1))

/-- The class of a diagram may be read in any summand whose index is its degree. -/
theorem diagramClass_eq (R : Type*) [CommRing R] {n : ℕ} (D : LinearChordDiagram)
    (h : D.degree = n) :
    diagramClass R D =
      DirectSum.of (FramedModule R) n (Submodule.Quotient.mk (Finsupp.single ⟨D, h⟩ 1)) := by
  subst h
  rfl

/-- The four-term relation holds in `(A^fr)_long`: for a four-term quadruple of linear chord
diagrams, `D₂ + D₄ = D₁ + D₃`, over any commutative ring. -/
theorem diagramClass_fourTerm (R : Type*) [CommRing R] {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : IsFourTerm D₁ D₂ D₃ D₄) :
    diagramClass R D₂ + diagramClass R D₄ = diagramClass R D₁ + diagramClass R D₃ := by
  obtain ⟨h2, h3, h4, -⟩ := id h
  have hx : (Finsupp.single ⟨D₂, h2⟩ 1 - Finsupp.single ⟨D₁, rfl⟩ 1 +
      Finsupp.single ⟨D₄, h4⟩ 1 - Finsupp.single ⟨D₃, h3⟩ 1 :
        {D : LinearChordDiagram // D.degree = D₁.degree} →₀ R) ∈ fourTermRelators R D₁.degree :=
    Submodule.subset_span ⟨![D₁, D₂, D₃, D₄], fun i => by
      fin_cases i <;> simp [h2, h3, h4], h, rfl⟩
  have key := (Submodule.Quotient.mk_eq_zero _).2 hx
  rw [diagramClass_eq R D₂ h2, diagramClass_eq R D₃ h3, diagramClass_eq R D₄ h4,
    diagramClass_eq R D₁ rfl, ← map_add, ← map_add]
  refine congrArg _ ?_
  rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
  convert hx using 1
  abel

/-- Two linear maps out of `(A^fr)_long` agree once they agree on the diagrams. -/
theorem gradedFramedModule_hom_ext (R : Type*) [CommRing R] {M : Type*} [AddCommMonoid M]
    [Module R M] {φ ψ : GradedFramedModule R →ₗ[R] M}
    (h : ∀ D, φ (diagramClass R D) = ψ (diagramClass R D)) : φ = ψ := by
  refine DirectSum.linearMap_ext R fun n => LinearMap.ext fun y => ?_
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  induction f using Finsupp.induction_linear with
  | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
  | add f g hf hg => rw [Submodule.Quotient.mk_add, map_add, map_add, hf, hg]
  | single D r =>
    rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, map_smul, map_smul]
    have e := h D.1
    rw [diagramClass_eq R D.1 D.2, ← DirectSum.lof_eq_of R] at e
    exact congrArg (r • ·) e

/-- The linear map out of `(A^fr)_long` with prescribed values on the diagrams, for values
that satisfy the four-term relations. -/
def gradedLift (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (w : LinearChordDiagram → M)
    (hw : ∀ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ → w D₂ + w D₄ = w D₁ + w D₃) :
    GradedFramedModule R →ₗ[R] M :=
  DirectSum.toModule R ℕ M fun n => (fourTermRelators R n).liftQ
    (Finsupp.linearCombination R fun D => w D.1) <| Submodule.span_le.2 <| by
      rintro _ ⟨D, h, h4, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
        Finsupp.linearCombination_single, one_smul]
      rw [show ∀ a b c d : M, a - b + c - d = (a + c) - (b + d) from fun _ _ _ _ => by abel,
        hw _ _ _ _ h4, sub_self]

/-- The value of `gradedLift` on a diagram. -/
theorem gradedLift_diagramClass (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (w : LinearChordDiagram → M)
    (hw : ∀ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ → w D₂ + w D₄ = w D₁ + w D₃)
    (D : LinearChordDiagram) : gradedLift R w hw (diagramClass R D) = w D := by
  rw [gradedLift, diagramClass, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  change Finsupp.linearCombination R (fun D : {E : LinearChordDiagram // E.degree = D.degree} =>
    w D.1) (Finsupp.single ⟨D, rfl⟩ 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- The universal property of `(A^fr)_long`: a function `w` on linear chord diagrams with values
in an `R`-module that satisfies every four-term relation, `w D₂ + w D₄ = w D₁ + w D₃`, extends in
exactly one way to a linear map on `(A^fr)_long`. So the module is spanned by the diagrams and
subject to no relation beyond the four-term ones. -/
theorem gradedFramedModule_existsUnique_lift (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] (w : LinearChordDiagram → M)
    (hw : ∀ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ → w D₂ + w D₄ = w D₁ + w D₃) :
    ∃! φ : GradedFramedModule R →ₗ[R] M, ∀ D, φ (diagramClass R D) = w D :=
  ⟨gradedLift R w hw, gradedLift_diagramClass R w hw, fun _ hψ =>
    gradedFramedModule_hom_ext R fun D => (hψ D).trans (gradedLift_diagramClass R w hw D).symm⟩

/-- Conversely, the values of a linear map on `(A^fr)_long` at the diagrams satisfy every
four-term relation. -/
theorem fourTerm_of_gradedFramedModule_hom (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] (φ : GradedFramedModule R →ₗ[R] M) {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : IsFourTerm D₁ D₂ D₃ D₄) :
    φ (diagramClass R D₂) + φ (diagramClass R D₄) =
      φ (diagramClass R D₁) + φ (diagramClass R D₃) := by
  rw [← map_add, ← map_add, diagramClass_fourTerm R h]

/-- The classes of the linear chord diagrams span `(A^fr)_long`. -/
theorem span_range_diagramClass (R : Type*) [CommRing R] :
    Submodule.span R (Set.range (diagramClass R)) = ⊤ := by
  suffices h : ∀ x : GradedFramedModule R, x ∈ Submodule.span R (Set.range (diagramClass R)) from
    eq_top_iff.2 fun x _ => h x
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of n y =>
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    induction f using Finsupp.induction_linear with
    | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero]
      exact zero_mem _
    | add f g hf hg =>
      rw [Submodule.Quotient.mk_add, map_add]
      exact add_mem hf hg
    | single D r =>
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, ← DirectSum.lof_eq_of R,
        map_smul, DirectSum.lof_eq_of R, ← diagramClass_eq R D.1 D.2]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨D.1, rfl⟩)
  | add x y hx hy => exact add_mem hx hy

/-- The class of a diagram with `n` chords has no component in any other degree. -/
theorem diagramClass_apply_of_ne (R : Type*) [CommRing R] (D : LinearChordDiagram) {n : ℕ}
    (h : D.degree ≠ n) : diagramClass R D n = 0 :=
  DirectSum.of_eq_of_ne _ _ _ h.symm

/-- In `(A^fr)_long` over `ℚ` the parallel diagram `{0, 1}, {2, 3}` and the nested diagram
`{0, 3}, {1, 2}` are equal: the four-term relation on the chord `{1, 2}` of the nested diagram,
whose two crossed terms cancel. -/
theorem diagramClass_parallel_eq_nested :
    diagramClass ℚ (isolatedChords 2) = diagramClass ℚ nested :=
  congrArg (DirectSum.of (FramedModule ℚ) 2) parallel_eq_nested_framedModule

/-- The number of intersecting pairs of chords is a linear functional on `(A^fr)_long` over `ℚ`:
it respects the four-term relations with their signs. -/
theorem exists_intersectionNumber_gradedFramedModule :
    ∃ φ : GradedFramedModule ℚ →ₗ[ℚ] ℚ, ∀ D, φ (diagramClass ℚ D) = D.intersectionNumber :=
  ⟨gradedLift ℚ (fun D => (D.intersectionNumber : ℚ)) fun D₁ D₂ D₃ D₄ h => by
      have e := intersectionNumber_fourTerm h
      have e' : ((D₂.intersectionNumber : ℤ) : ℚ) - D₁.intersectionNumber +
          D₄.intersectionNumber - D₃.intersectionNumber = 0 := by exact_mod_cast e
      push_cast at e'
      linarith, gradedLift_diagramClass ℚ _ _⟩

/-- In `(A^fr)_long` over `ℚ` the crossed diagram `{0, 2}, {1, 3}` differs from the nested one,
and the relation with the sign of the second difference reversed, `2 · crossed = nested + parallel`,
fails: the number of intersecting pairs of chords is `1` on the crossed diagram and `0` on the
other two. -/
theorem diagramClass_crossed_ne :
    diagramClass ℚ crossed ≠ diagramClass ℚ nested ∧
      diagramClass ℚ crossed + diagramClass ℚ crossed ≠
        diagramClass ℚ nested + diagramClass ℚ (isolatedChords 2) := by
  obtain ⟨φ, hφ⟩ := exists_intersectionNumber_gradedFramedModule
  rw [← diagramClass_parallel_eq_nested]
  constructor
  · intro h
    have e := congrArg φ h
    rw [hφ, hφ, intersectionNumber_crossed, intersectionNumber_parallel] at e
    norm_num at e
  · intro h
    have e := congrArg φ h
    rw [map_add, map_add, hφ, hφ, intersectionNumber_crossed, intersectionNumber_parallel] at e
    norm_num at e

/-- No diagram vanishes in `(A^fr)_long` over `ℚ`, not even one with an isolated chord: no
one-term relation is imposed (the sum of the coefficients is a linear functional). -/
theorem diagramClass_ne_zero (D : LinearChordDiagram) : diagramClass ℚ D ≠ 0 := by
  intro h
  have e := congrArg (gradedLift ℚ (fun _ => (1 : ℚ)) fun _ _ _ _ _ => rfl) h
  rw [gradedLift_diagramClass, map_zero] at e
  exact one_ne_zero e

/-- The additive group of `(A^fr)_long`, summand by summand. -/
abbrev gradedAddCommGroup (R : Type*) [CommRing R] : AddCommGroup (GradedFramedModule R) :=
  @DirectSum.instAddCommGroup ℕ (FramedModule R) fun _ => inferInstance

/-- From all linear chord diagrams modulo the 4T relators to the direct sum, a diagram to
its class in the summand of its degree. -/
def printedToGraded (R : Type*) [CommRing R] : Printed R →ₗ[R] GradedFramedModule R :=
  letI := gradedAddCommGroup R
  (printedRelators R).liftQ (Finsupp.linearCombination R (diagramClass R)) <|
    Submodule.span_le.2 <| by
      rintro _ ⟨D₁, D₂, D₃, D₄, h, rfl⟩
      have key : (Finsupp.single D₂ 1 + Finsupp.single D₄ 1 : LinearChordDiagram →₀ R) =
          (Finsupp.single D₂ 1 - Finsupp.single D₁ 1 + Finsupp.single D₄ 1 -
            Finsupp.single D₃ 1) + (Finsupp.single D₁ 1 + Finsupp.single D₃ 1) := by abel
      have e := congrArg (Finsupp.linearCombination R (diagramClass R)) key
      simp only [map_add, Finsupp.linearCombination_single, one_smul] at e
      rw [diagramClass_fourTerm R h] at e
      exact (add_eq_right.1 e.symm)

/-- The value of `printedToGraded` on a diagram. -/
theorem printedToGraded_mk (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    printedToGraded R (Submodule.Quotient.mk (.single D 1)) = diagramClass R D :=
  (Finsupp.linearCombination_single R (1 : R) D).trans (one_smul R _)

/-- From the direct sum to all linear chord diagrams modulo the 4T relators. -/
def gradedToPrinted (R : Type*) [CommRing R] : GradedFramedModule R →ₗ[R] Printed R :=
  gradedLift R (fun D => Submodule.Quotient.mk (.single D 1)) fun D₁ D₂ D₃ D₄ h => by
    have e := (Submodule.Quotient.mk_eq_zero _).2 (relator_mem R h)
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub] at e
    rw [← sub_eq_zero, ← e]
    abel

/-- The value of `gradedToPrinted` on a diagram. -/
theorem gradedToPrinted_diagramClass (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    gradedToPrinted R (diagramClass R D) = Submodule.Quotient.mk (.single D 1) :=
  gradedLift_diagramClass R _ _ D

/-- `gradedToPrinted` undoes `printedToGraded`. -/
theorem gradedToPrinted_comp (R : Type*) [CommRing R] :
    gradedToPrinted R ∘ₗ printedToGraded R = LinearMap.id :=
  printed_ext R fun D => by
    rw [LinearMap.comp_apply, printedToGraded_mk, gradedToPrinted_diagramClass]
    rfl

/-- `printedToGraded` undoes `gradedToPrinted`. -/
theorem printedToGraded_comp (R : Type*) [CommRing R] :
    printedToGraded R ∘ₗ gradedToPrinted R = LinearMap.id :=
  gradedFramedModule_hom_ext R fun D => by
    rw [LinearMap.comp_apply, gradedToPrinted_diagramClass, printedToGraded_mk]
    rfl

/-- The direct sum of the spaces `(A^fr_n)_long` is linearly equivalent to all linear
chord diagrams modulo the 4T relators. -/
def gradedEquivPrinted (R : Type*) [CommRing R] : GradedFramedModule R ≃ₗ[R] Printed R :=
  LinearEquiv.ofLinearMap (gradedToPrinted R) (printedToGraded R) (gradedToPrinted_comp R)
    (printedToGraded_comp R)

/-- The direct sum of the spaces `(A^fr_n)_long` is linearly equivalent to `A(↑)`. -/
def gradedEquivAlgebra (R : Type*) [CommRing R] :
    GradedFramedModule R ≃ₗ[R] LinearChordDiagramAlgebra R :=
  (gradedEquivPrinted R).trans (printedEquivAlgebra R)

/-- The equivalence sends a diagram to its class in `A(↑)`. -/
theorem gradedEquivAlgebra_diagramClass (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    gradedEquivAlgebra R (diagramClass R D) = LinearChordDiagramAlgebra.mk R D :=
  (congrArg (printedToAlgebra R) (gradedToPrinted_diagramClass R D)).trans
    (printedToAlgebra_mk R D)

/-- `(A^fr)_long` is the module underlying the algebra `A(↑)` of linear chord diagrams: a linear
equivalence takes each diagram to its class, the concatenation of two lines to the product, and
the empty diagram to the unit. -/
theorem exists_gradedFramedModule_equiv_algebra (R : Type*) [CommRing R] :
    ∃ e : GradedFramedModule R ≃ₗ[R] LinearChordDiagramAlgebra R,
      (∀ D, e (diagramClass R D) = LinearChordDiagramAlgebra.mk R D) ∧
      (∀ D E, e (diagramClass R (D.concat E)) = e (diagramClass R D) * e (diagramClass R E)) ∧
      e (diagramClass R empty) = 1 := by
  refine ⟨gradedEquivAlgebra R, gradedEquivAlgebra_diagramClass R, fun D E => ?_, ?_⟩
  · rw [gradedEquivAlgebra_diagramClass, gradedEquivAlgebra_diagramClass,
      gradedEquivAlgebra_diagramClass]
    exact (congrArg _ (LinearChordDiagram.of_concat R D E)).trans (map_mul _ _ _)
  · rw [gradedEquivAlgebra_diagramClass]
    exact (congrArg _ (LinearChordDiagram.of_empty R)).trans (map_one _)

/-- The multiplication of `(A^fr)_long`: exactly one bilinear map sends two linear chord diagrams
to their concatenation (one oriented line placed after the other). -/
theorem gradedFramedModule_existsUnique_concat (R : Type*) [CommRing R] :
    ∃! m : GradedFramedModule R →ₗ[R] GradedFramedModule R →ₗ[R] GradedFramedModule R,
      ∀ D E, m (diagramClass R D) (diagramClass R E) = diagramClass R (D.concat E) := by
  refine ⟨LinearMap.compr₂ (LinearMap.compl₁₂ (LinearMap.mul R (LinearChordDiagramAlgebra R))
    (gradedEquivAlgebra R).toLinearMap (gradedEquivAlgebra R).toLinearMap)
      (gradedEquivAlgebra R).symm.toLinearMap, fun D E => ?_, fun m hm => ?_⟩
  · change (gradedEquivAlgebra R).symm (gradedEquivAlgebra R (diagramClass R D) *
      gradedEquivAlgebra R (diagramClass R E)) = _
    rw [LinearEquiv.symm_apply_eq, gradedEquivAlgebra_diagramClass,
      gradedEquivAlgebra_diagramClass, gradedEquivAlgebra_diagramClass]
    exact ((congrArg _ (LinearChordDiagram.of_concat R D E)).trans (map_mul _ _ _)).symm
  · refine gradedFramedModule_hom_ext R fun D => gradedFramedModule_hom_ext R fun E => ?_
    rw [hm]
    change _ = (gradedEquivAlgebra R).symm (gradedEquivAlgebra R (diagramClass R D) *
      gradedEquivAlgebra R (diagramClass R E))
    rw [eq_comm, LinearEquiv.symm_apply_eq, gradedEquivAlgebra_diagramClass,
      gradedEquivAlgebra_diagramClass, gradedEquivAlgebra_diagramClass]
    exact ((congrArg _ (LinearChordDiagram.of_concat R D E)).trans (map_mul _ _ _)).symm

/-! ### The counit of `A(↑)`: its values and the counit laws -/

/-- The counit on the class of a diagram: `1` on the diagram without chords and `0` on every
diagram with a chord. In particular it is not a character that is nonzero in a positive
degree. -/
theorem counit_mk (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    ((ChordDiagramAlgebra.counit R).comp (algebraCloseUp R))
      (LinearChordDiagramAlgebra.mk R D) =
      if D.degree = 0 then 1 else 0 := by
  rw [AlgHom.comp_apply, algebraCloseUp, LinearChordDiagramAlgebra.mk,
    RingQuot.liftAlgHom_mkAlgHom_apply, ChordDiagramAlgebra.counit,
    RingQuot.liftAlgHom_mkAlgHom_apply, LinearChordDiagram.liftMul_of]

/-- The counit vanishes on the crossed diagram of degree `2`. -/
theorem counit_crossed :
    ((ChordDiagramAlgebra.counit ℚ).comp (algebraCloseUp ℚ))
      (LinearChordDiagramAlgebra.mk ℚ crossed) = 0 := by
  rw [counit_mk, if_neg (by decide)]

/-- The counit is `1` on the class of the empty diagram, the unit of `A(↑)`. -/
theorem counit_empty (R : Type*) [CommRing R] :
    ((ChordDiagramAlgebra.counit R).comp (algebraCloseUp R))
      (LinearChordDiagramAlgebra.mk R empty) = 1 := by
  rw [counit_mk]
  exact if_pos rfl

/-- The left counit law on a diagram: `(ε ⊗ id)` of `δ(D) = ∑_J D_J ⊗ D_{J'}` is `D`; only the
term with `J = ∅` survives. -/
theorem lid_map_counit_diagramComul (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    Algebra.TensorProduct.lid R (LinearChordDiagramAlgebra R)
      (Algebra.TensorProduct.map
        ((ChordDiagramAlgebra.counit R).comp (algebraCloseUp R))
        (AlgHom.id R (LinearChordDiagramAlgebra R))
        (LinearChordDiagramAlgebra.diagramComul R D)) = LinearChordDiagramAlgebra.mk R D := by
  rw [LinearChordDiagramAlgebra.diagramComul, map_sum, map_sum,
    Finset.sum_eq_single (∅ : Finset ℕ)]
  · rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, counit_mk,
      if_pos (by rw [ChordDiagramBialgebraAgreement.degree_restrict D (Finset.empty_subset _),
        Finset.card_empty]), one_smul, Finset.sdiff_empty,
      ChordDiagramBialgebraAgreement.restrict_chords, AlgHom.id_apply]
  · intro J hJ hne
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, counit_mk,
      if_neg (by
        rw [ChordDiagramBialgebraAgreement.degree_restrict D (Finset.mem_powerset.1 hJ)]
        exact fun h => hne (Finset.card_eq_zero.1 h)), zero_smul]
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

/-- The right counit law on a diagram: `(id ⊗ ε)` of `δ(D)` is `D`; only the term with
`J` all chords survives. -/
theorem rid_map_counit_diagramComul (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    Algebra.TensorProduct.rid R R (LinearChordDiagramAlgebra R)
      (Algebra.TensorProduct.map (AlgHom.id R (LinearChordDiagramAlgebra R))
        ((ChordDiagramAlgebra.counit R).comp (algebraCloseUp R))
        (LinearChordDiagramAlgebra.diagramComul R D)) = LinearChordDiagramAlgebra.mk R D := by
  rw [LinearChordDiagramAlgebra.diagramComul, map_sum, map_sum,
    Finset.sum_eq_single D.chords]
  · rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.rid_tmul, counit_mk,
      if_pos (by rw [ChordDiagramBialgebraAgreement.degree_restrict D Finset.sdiff_subset,
        Finset.sdiff_self, Finset.card_empty]), one_smul,
      ChordDiagramBialgebraAgreement.restrict_chords, AlgHom.id_apply]
  · intro J hJ hne
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.rid_tmul, counit_mk,
      if_neg (by
        rw [ChordDiagramBialgebraAgreement.degree_restrict D Finset.sdiff_subset]
        intro h
        exact hne (Finset.Subset.antisymm (Finset.mem_powerset.1 hJ)
          (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h)))), zero_smul]
  · intro h
    exact absurd (Finset.mem_powerset_self _) h

end ChordDiagramLongSanity

namespace ChordDiagramLongSanity

open LinearChordDiagram

/-- The counit is determined by the coproduct: a linear functional on `A(↑)` which satisfies the
left counit law on every diagram takes the same value as the counit on every diagram. -/
theorem eq_counit_of_sum_restrict_left (R : Type*) [CommRing R]
    (ε : LinearChordDiagramAlgebra R →ₗ[R] R)
    (h : ∀ D : LinearChordDiagram,
      TensorProduct.lid R (LinearChordDiagramAlgebra R)
        (TensorProduct.map ε LinearMap.id
          (∑ J ∈ D.chords.powerset, LinearChordDiagramAlgebra.mk R (D.restrict J) ⊗ₜ[R]
            LinearChordDiagramAlgebra.mk R (D.restrict (D.chords \ J)))) =
        LinearChordDiagramAlgebra.mk R D)
    (D : LinearChordDiagram) :
    ε (LinearChordDiagramAlgebra.mk R D) =
      ((ChordDiagramAlgebra.counit R).comp (algebraCloseUp R))
        (LinearChordDiagramAlgebra.mk R D) := by
  have h1 := congrArg
    ((ChordDiagramAlgebra.counit R).comp (algebraCloseUp R)) (h D)
  rw [map_sum, map_sum, map_sum, Finset.sum_eq_single D.chords] at h1
  · rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, map_smul, LinearMap.id_apply, counit_mk,
      if_pos (by rw [ChordDiagramBialgebraAgreement.degree_restrict D Finset.sdiff_subset,
        Finset.sdiff_self, Finset.card_empty]), smul_eq_mul, mul_one,
      ChordDiagramBialgebraAgreement.restrict_chords] at h1
    exact h1
  · intro J hJ hne
    rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, map_smul, LinearMap.id_apply, counit_mk,
      if_neg (by
        rw [ChordDiagramBialgebraAgreement.degree_restrict D Finset.sdiff_subset,
          Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
        exact fun h => hne (Finset.Subset.antisymm (Finset.mem_powerset.1 hJ) h)), smul_zero]
  · intro h
    exact absurd (Finset.mem_powerset.2 (Finset.Subset.refl _)) h

/-- The character of `A(↑)` which forgets the chords and sends every diagram to `1`. -/
def forgetChords : LinearChordDiagramAlgebra ℚ →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨LinearChordDiagram.liftMul ℚ (fun _ : LinearChordDiagram => (1 : ℚ))
    rfl (fun _ _ => (one_mul _).symm), fun x y h => by
      refine h.map_eq _ ?_
      intros
      simp only [LinearChordDiagram.liftMul_of]⟩

/-- Not every character of `A(↑)` is the counit: the one which sends every diagram to `1` is
another algebra homomorphism to the ground ring, and it breaks the left counit law on the
one-chord diagram, where it gives `Θ + 1` instead of `Θ`. -/
theorem forgetChords_ne_counit :
    forgetChords ≠ ((ChordDiagramAlgebra.counit ℚ).comp (algebraCloseUp ℚ)) ∧
      ¬ ∀ D : LinearChordDiagram,
        Algebra.TensorProduct.lid ℚ (LinearChordDiagramAlgebra ℚ)
          (Algebra.TensorProduct.map forgetChords (AlgHom.id ℚ (LinearChordDiagramAlgebra ℚ))
            (∑ J ∈ D.chords.powerset, LinearChordDiagramAlgebra.mk ℚ (D.restrict J) ⊗ₜ[ℚ]
              LinearChordDiagramAlgebra.mk ℚ (D.restrict (D.chords \ J)))) =
          LinearChordDiagramAlgebra.mk ℚ D := by
  have hf : forgetChords (LinearChordDiagramAlgebra.mk ℚ (isolatedChords 1)) = 1 := by
    rw [forgetChords, LinearChordDiagramAlgebra.mk, RingQuot.liftAlgHom_mkAlgHom_apply,
      LinearChordDiagram.liftMul_of]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := DFunLike.congr_fun h (LinearChordDiagramAlgebra.mk ℚ (isolatedChords 1))
    rw [hf, counit_theta] at h0
    exact one_ne_zero h0
  have h1 := h (isolatedChords 1)
  rw [show (∑ J ∈ (isolatedChords 1).chords.powerset,
      LinearChordDiagramAlgebra.mk ℚ ((isolatedChords 1).restrict J) ⊗ₜ[ℚ]
        LinearChordDiagramAlgebra.mk ℚ ((isolatedChords 1).restrict
          ((isolatedChords 1).chords \ J))) =
      LinearChordDiagramAlgebra.diagramComul ℚ (isolatedChords 1) from rfl,
    diagramComul_theta, map_add, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul,
    Algebra.TensorProduct.lid_tmul, hf, map_one, map_one, one_smul, one_smul, AlgHom.id_apply]
    at h1
  have h2 := congrArg
    ((ChordDiagramAlgebra.counit ℚ).comp (algebraCloseUp ℚ)) h1
  rw [map_add, map_one, counit_theta] at h2
  norm_num at h2

/-- The interlaced pairs of a concatenation are those of the first diagram and, moved
past it, those of the second. -/
theorem crossingPairs_concat (D E : LinearChordDiagram) :
    crossingPairs (D.concat E) = crossingPairs D ∪
      (crossingPairs E).image fun p => (p.1 + 2 * D.degree, p.2 + 2 * D.degree) := by
  have hc : ∀ k, (D.concat E).pair k =
      if k < 2 * D.degree then D.pair k else E.pair (k - 2 * D.degree) + 2 * D.degree :=
    fun k => rfl
  have hdeg : (D.concat E).degree = D.degree + E.degree := rfl
  ext ⟨i, j⟩
  rw [Finset.mem_union, mem_crossingPairs, mem_crossingPairs, Finset.mem_image, hdeg, hc i, hc j]
  constructor
  · rintro ⟨hi, hj, hij, hjp, hpp⟩
    by_cases h1 : i < 2 * D.degree
    · left
      have hpi := pair_lt D h1
      rw [if_pos h1] at hjp hpp
      have h2 : j < 2 * D.degree := by omega
      rw [if_pos h2] at hpp
      exact ⟨h1, h2, hij, hjp, hpp⟩
    · right
      have h2 : ¬ j < 2 * D.degree := by omega
      rw [if_neg h1] at hjp hpp
      rw [if_neg h2] at hpp
      refine ⟨(i - 2 * D.degree, j - 2 * D.degree),
        (mem_crossingPairs E _ _).2 ⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
      simp only [Prod.mk.injEq]
      omega
  · rintro (⟨hi, hj, hij, hjp, hpp⟩ | ⟨⟨a, b⟩, hab, hEq⟩)
    · rw [if_pos hi, if_pos hj]
      exact ⟨by omega, by omega, hij, hjp, hpp⟩
    · obtain ⟨ha, hb, hab', hbp, hpp⟩ := (mem_crossingPairs E a b).1 hab
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- The number of intersecting chord pairs adds up under concatenation of long diagrams
(no chord of the first meets a chord of the second). -/
theorem intersectionNumber_concat (D E : LinearChordDiagram) :
    (D.concat E).intersectionNumber = D.intersectionNumber + E.intersectionNumber := by
  rw [intersectionNumber_eq_card, intersectionNumber_eq_card, intersectionNumber_eq_card,
    crossingPairs_concat, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ hD hE
    obtain ⟨⟨a, b⟩, -, hEq⟩ := Finset.mem_image.1 hE
    have := (mem_crossingPairs D i j).1 hD
    simp only [Prod.mk.injEq] at hEq
    omega

/-- The long diagram without chords has no intersecting chord pairs. -/
theorem intersectionNumber_linear_empty : (empty : LinearChordDiagram).intersectionNumber = 0 := by
  rw [intersectionNumber_eq_card]
  rfl

/-- The algebra homomorphism `A(○) → ℚ[ε]/(ε²)` which sends the class of a diagram `D` to
`1 + ν(D) ε`, where `ν(D)` is the number of intersecting pairs of chords: `ν` adds up under
connected sum, vanishes on the empty diagram, satisfies the 4T relations and does not depend on
the cut. -/
def circleIntersectionHom : ChordDiagramAlgebra ℚ →ₐ[ℚ] DualNumber ℚ :=
  RingQuot.liftAlgHom ℚ
    ⟨LinearChordDiagram.liftMul ℚ
      (fun D : LinearChordDiagram => (1 : DualNumber ℚ) +
          (D.intersectionNumber : ℚ) • DualNumber.eps)
      (show (1 : DualNumber ℚ) + (LinearChordDiagram.empty.intersectionNumber : ℚ) • DualNumber.eps
          = 1 by
        simp only [intersectionNumber_linear_empty, Nat.cast_zero, zero_smul, add_zero])
      (show ∀ D E : LinearChordDiagram,
          (1 : DualNumber ℚ) + ((D.concat E).intersectionNumber : ℚ) • DualNumber.eps =
            (1 + (D.intersectionNumber : ℚ) • DualNumber.eps) *
              (1 + (E.intersectionNumber : ℚ) • DualNumber.eps) from fun D E => by
        simp only [intersectionNumber_concat, Nat.cast_add,
          add_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm,
          DualNumber.eps_mul_eps, smul_zero, add_zero]
        abel),
      fun x y h => by
        refine h.map_eq _ ?_ ?_
        · intro D₁ D₂ D₃ D₄ h
          have e := intersectionNumber_fourTerm h
          have e' : (D₂.intersectionNumber : ℚ) + D₄.intersectionNumber =
              D₁.intersectionNumber + D₃.intersectionNumber := by
            have e2 : (D₂.intersectionNumber : ℤ) + D₄.intersectionNumber =
                D₁.intersectionNumber + D₃.intersectionNumber := by linear_combination e
            exact_mod_cast e2
          simp only [LinearChordDiagram.liftMul_of]
          rw [add_add_add_comm, ← add_smul, e', add_smul]
          abel
        · intro D E h
          simp only [LinearChordDiagram.liftMul_of, intersectionNumber_rotation h]⟩

/-- `circleIntersectionHom` sends the class of a diagram `D` to `1 + ν(D) ε`. -/
theorem circleIntersectionHom_mk (D : LinearChordDiagram) :
    circleIntersectionHom (ChordDiagramAlgebra.mk ℚ D) =
      1 + (D.intersectionNumber : ℚ) • DualNumber.eps := by
  rw [circleIntersectionHom, ChordDiagramAlgebra.mk, RingQuot.liftAlgHom_mkAlgHom_apply,
    LinearChordDiagram.liftMul_of]

/-- Closing up keeps the arrangement of the chords: the closures in `A(○)` of the crossed and of
the parallel long diagrams with two chords differ (they are told apart by the number of
intersecting pairs of chords, `1` and `0`). A closure that remembers only the number of chords
fails. -/
theorem algebraCloseUp_crossed_ne :
    algebraCloseUp ℚ (LinearChordDiagramAlgebra.mk ℚ crossed) ≠
      algebraCloseUp ℚ (LinearChordDiagramAlgebra.mk ℚ (isolatedChords 2)) := by
  intro h
  have h2 := congrArg (fun x => TrivSqZeroExt.snd (circleIntersectionHom x)) h
  simp only [algebraCloseUp_mk, circleIntersectionHom_mk, intersectionNumber_crossed,
    intersectionNumber_parallel, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one,
    TrivSqZeroExt.snd_smul, DualNumber.snd_eps, Nat.cast_one, Nat.cast_zero, zero_smul,
    smul_eq_mul, mul_one, zero_add, add_zero] at h2
  exact one_ne_zero h2

/-- Closing up keeps the number of intersecting pairs of chords: the closure in `A(○)` of a long
diagram `D` goes to `1 + ν(D) ε` under the homomorphism `A(○) → ℚ[ε]/(ε²)`, class of a diagram
`↦ 1 + ν ε`. -/
theorem circleIntersectionHom_algebraCloseUp (D : LinearChordDiagram) :
    circleIntersectionHom
        (algebraCloseUp ℚ (LinearChordDiagramAlgebra.mk ℚ D)) =
      1 + (D.intersectionNumber : ℚ) • DualNumber.eps := by
  rw [algebraCloseUp_mk, circleIntersectionHom_mk]

end ChordDiagramLongSanity
