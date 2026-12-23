/-
Tests of the quivers of a mutation class.
-/
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic
import Canon.Published3.Cluster.MutationClass
import Canon.Cluster.ExceptionalQuiver

/-!
# The quivers of a mutation class, tested

A quiver is in the class of another exactly when both have the same exchange type, and a class is
finite exactly when the quivers are mutation-finite.  A single arrow is alone in its class, and the
class of `X₇` has two quivers, as computed by Felikson, Shapiro and Tumarkin.
-/

namespace Published3.MutationClassSanity

open Matrix

variable {V : Type*} [DecidableEq V]

/-! ### Isomorphism -/

omit [DecidableEq V] in
/-- Two quivers are isomorphic when some renaming of the vertices keeps all the numbers of arrows.
-/
theorem mk_eq_mk_iff (B B' : Matrix V V ℤ) :
    Quotient.mk (quiverIso V) B = Quotient.mk (quiverIso V) B' ↔
      ∃ e : Equiv.Perm V, ∀ i j, B' (e i) (e j) = B i j := by
  refine Quotient.eq.trans (exists_congr fun e => ⟨?_, fun h => ?_⟩)
  · rintro rfl i j
    simp
  · ext i j
    simpa using (h (e.symm i) (e.symm j)).symm

omit [DecidableEq V] in
/-- Isomorphic matrices have the same trace. -/
theorem trace_eq [Fintype V] {B B' : Matrix V V ℤ}
    (h : Quotient.mk (quiverIso V) B = Quotient.mk (quiverIso V) B') : B.trace = B'.trace := by
  obtain ⟨e, he⟩ := (mk_eq_mk_iff B B').mp h
  exact (Finset.sum_congr rfl fun i _ => (he i i).symm).trans (Equiv.sum_comp e fun i => B' i i)

/-- The two arrows out of a common source and the two arrows into a common sink form quivers that
are not isomorphic, although one is the opposite of the other. -/
theorem mk_source_ne_mk_sink :
    Quotient.mk (quiverIso (Fin 3)) !![0, 1, 1; -1, 0, 0; -1, 0, 0] ≠
      Quotient.mk (quiverIso (Fin 3)) !![0, -1, -1; 1, 0, 0; 1, 0, 0] := by
  intro h
  obtain ⟨e, he⟩ := (mk_eq_mk_iff _ _).mp h
  have key : ∀ i j : Fin 3, !![0, -1, -1; 1, 0, 0; 1, 0, 0] i j = (1 : ℤ) → j = 0 := by
    rw [← Prod.forall']
    decide
  exact absurd (e.injective ((key _ _ (he 0 1)).trans (key _ _ (he 0 2)).symm)) (by decide)

/-! ### The class -/

/-- Mutation commutes with renaming the vertices. -/
theorem matrixMutation_reindex (e : Equiv.Perm V) (B : Matrix V V ℤ) (k : V) :
    Cluster.matrixMutation id (reindex e e B) (e k) =
      reindex e e (Cluster.matrixMutation id B k) := by
  ext i j
  simp only [Cluster.matrixMutation, reindex_apply, submatrix_apply, of_apply, id_eq,
    Equiv.symm_apply_apply, Equiv.symm_apply_eq]

/-- The quiver itself is in its class. -/
theorem mk_mem (B : Matrix V V ℤ) : Quotient.mk (quiverIso V) B ∈ mutationQuivers B :=
  ⟨B, .refl, rfl⟩

/-- A set of isomorphism classes that contains the quiver and is stable under mutation contains the
whole class. -/
theorem mutationQuivers_subset {B : Matrix V V ℤ} {S : Set (Quotient (quiverIso V))}
    (hB : Quotient.mk (quiverIso V) B ∈ S)
    (hS : ∀ B' k, Quotient.mk (quiverIso V) B' ∈ S →
      Quotient.mk (quiverIso V) (Cluster.matrixMutation id B' k) ∈ S) :
    mutationQuivers B ⊆ S := by
  rintro _ ⟨B', hB', rfl⟩
  induction hB' with
  | refl => exact hB
  | tail _ h ih =>
    obtain ⟨k, rfl⟩ := h
    exact hS _ k ih

/-- The class is stable under mutation. -/
theorem mk_matrixMutation_mem {B B' : Matrix V V ℤ} (k : V)
    (h : Quotient.mk (quiverIso V) B' ∈ mutationQuivers B) :
    Quotient.mk (quiverIso V) (Cluster.matrixMutation id B' k) ∈ mutationQuivers B := by
  obtain ⟨C, hC, hCB⟩ := h
  obtain ⟨e, rfl⟩ := Quotient.exact hCB
  refine ⟨Cluster.matrixMutation id C (e.symm k), hC.tail ⟨_, rfl⟩, Quotient.sound ⟨e, ?_⟩⟩
  rw [← matrixMutation_reindex, Equiv.apply_symm_apply]

/-- A quiver is in the class of `B`, up to isomorphism, exactly when it has the exchange type of
`B`. -/
theorem mk_mem_iff (B B' : Matrix V V ℤ) :
    Quotient.mk (quiverIso V) B' ∈ mutationQuivers B ↔ Cluster.SameExchangeType B B' := by
  constructor
  · rintro ⟨C, hC, hCB⟩
    obtain ⟨e, rfl⟩ := Quotient.exact hCB
    refine ⟨e, ?_⟩
    induction hC with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨k, rfl⟩ := h
      exact (ih (Quotient.sound ⟨e, rfl⟩)).tail ⟨e k, (matrixMutation_reindex e _ k).symm⟩
  · rintro ⟨e, h⟩
    induction h with
    | refl => exact ⟨B, .refl, Quotient.sound ⟨e, rfl⟩⟩
    | tail _ h ih =>
      obtain ⟨k, rfl⟩ := h
      exact mk_matrixMutation_mem k ih

/-- For finitely many vertices the class is finite exactly when the quiver is mutation-finite. -/
theorem finite_mutationQuivers_iff [Finite V] (B : Matrix V V ℤ) :
    (mutationQuivers B).Finite ↔ Cluster.IsMutationFinite B := by
  refine ⟨fun h => ?_, fun h => h.image _⟩
  refine (h.preimage' fun q _ => ?_).subset fun B' hB' => (⟨B', hB', rfl⟩ : _ ∈ mutationQuivers B)
  obtain ⟨C, rfl⟩ := Quotient.exists_rep q
  refine (Set.finite_range fun e : Equiv.Perm V => reindex e e C).subset fun B' hB' => ?_
  obtain ⟨e, he⟩ := Quotient.exact (Set.mem_singleton_iff.mp hB').symm
  exact ⟨e, he⟩

/-- Isomorphic quivers have isomorphic mutations. -/
theorem exists_mk_matrixMutation {B B' : Matrix V V ℤ}
    (h : Quotient.mk (quiverIso V) B = Quotient.mk (quiverIso V) B') (k : V) :
    ∃ k', Quotient.mk (quiverIso V) (Cluster.matrixMutation id B k) =
      Quotient.mk (quiverIso V) (Cluster.matrixMutation id B' k') := by
  obtain ⟨e, rfl⟩ := Quotient.exact h
  exact ⟨e k, Quotient.sound ⟨e, (matrixMutation_reindex e B k).symm⟩⟩

/-! ### Values -/

/-- A single arrow is the only quiver of its class: mutation turns it round. -/
theorem mutationQuivers_arrow :
    mutationQuivers !![0, 1; -1, 0] = {Quotient.mk (quiverIso (Fin 2)) !![0, 1; -1, 0]} := by
  refine Set.Subset.antisymm (mutationQuivers_subset rfl fun B' k h => ?_)
    (Set.singleton_subset_iff.mpr (mk_mem _))
  obtain ⟨k', hk'⟩ := exists_mk_matrixMutation (Set.mem_singleton_iff.mp h) k
  refine hk'.trans ((mk_eq_mk_iff _ _).mpr ⟨Equiv.swap 0 1, ?_⟩)
  rw [← Prod.forall']
  clear hk'
  decide +revert

/-- The quiver `X₇` of Derksen and Owen: three double arrows `1 ⇒ 2`, `3 ⇒ 4`, `5 ⇒ 6`, each in an
oriented triangle with the vertex `0`. -/
def quiverX₇ : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 1, -1, 1, -1, 1, -1; -1, 0, 2, 0, 0, 0, 0; 1, -2, 0, 0, 0, 0, 0; -1, 0, 0, 0, 2, 0, 0;
    1, 0, 0, -2, 0, 0, 0; -1, 0, 0, 0, 0, 0, 2; 1, 0, 0, 0, 0, -2, 0]

/-- The mutation of `X₇` at the vertex `0`. -/
def quiverX₇' : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, -1, 1, -1, 1, -1, 1; 1, 0, 1, 0, -1, 0, -1; -1, -1, 0, 1, 0, 1, 0; 1, 0, -1, 0, 1, 0, -1;
    -1, 1, 0, -1, 0, 1, 0; 1, 0, -1, 0, -1, 0, 1; -1, 1, 0, 1, 0, -1, 0]

/-- The first quiver is of the exceptional type `X₇`. -/
theorem isExceptionalQuiver_quiverX₇ : Cluster.IsExceptionalQuiver .X₇ quiverX₇ := by
  refine ⟨Equiv.refl _, ?_, ?_⟩
  · rw [← Prod.forall']
    decide +kernel
  · intro i j k
    revert i j k
    simp only [← Prod.forall']
    decide +kernel

/-- The mutations of `X₇`: at `0` the second quiver, elsewhere `X₇` with the ends of a double arrow
exchanged. -/
theorem matrixMutation_quiverX₇ (k : Fin 7) :
    Quotient.mk (quiverIso (Fin 7)) (Cluster.matrixMutation id quiverX₇ k) =
      if k = 0 then Quotient.mk (quiverIso (Fin 7)) quiverX₇'
      else Quotient.mk (quiverIso (Fin 7)) quiverX₇ := by
  split_ifs with hk
  · subst hk
    exact (mk_eq_mk_iff _ _).mpr ⟨1, by rw [← Prod.forall']; decide +kernel⟩
  · refine (mk_eq_mk_iff _ _).mpr ⟨(![1, Equiv.swap 1 2, Equiv.swap 1 2, Equiv.swap 3 4,
      Equiv.swap 3 4, Equiv.swap 5 6, Equiv.swap 5 6] : Fin 7 → Equiv.Perm (Fin 7)) k, ?_⟩
    rw [← Prod.forall']
    decide +kernel +revert

/-- The mutations of the second quiver: at `0` it is `X₇`, elsewhere it is the second quiver
again. -/
theorem matrixMutation_quiverX₇' (k : Fin 7) :
    Quotient.mk (quiverIso (Fin 7)) (Cluster.matrixMutation id quiverX₇' k) =
      if k = 0 then Quotient.mk (quiverIso (Fin 7)) quiverX₇
      else Quotient.mk (quiverIso (Fin 7)) quiverX₇' := by
  split_ifs with hk
  · subst hk
    exact (mk_eq_mk_iff _ _).mpr ⟨1, by rw [← Prod.forall']; decide +kernel⟩
  · refine (mk_eq_mk_iff _ _).mpr ⟨(![1, c[0, 1, 2] * c[3, 4, 5, 6], c[0, 2, 1] * c[3, 4, 5, 6],
      c[0, 1, 4] * c[2, 5, 6, 3], c[0, 2, 5, 6, 3] * c[1, 4], c[0, 1, 4, 3, 6] * c[2, 5],
      c[0, 2, 5] * c[1, 4, 3, 6]] :
        Fin 7 → Equiv.Perm (Fin 7)) k, ?_⟩
    rw [← Prod.forall']
    decide +kernel +revert

/-- The class of `X₇` consists of two quivers. -/
theorem ncard_mutationQuivers_X₇ : (mutationQuivers quiverX₇).ncard = 2 := by
  have h : mutationQuivers quiverX₇ = {Quotient.mk (quiverIso (Fin 7)) quiverX₇,
      Quotient.mk (quiverIso (Fin 7)) quiverX₇'} := by
    refine Set.Subset.antisymm (mutationQuivers_subset (.inl rfl) fun B' k h => ?_) ?_
    · obtain h | h := h
      · obtain ⟨k', hk'⟩ := exists_mk_matrixMutation h k
        rw [hk', matrixMutation_quiverX₇]
        split_ifs
        exacts [.inr rfl, .inl rfl]
      · obtain ⟨k', hk'⟩ := exists_mk_matrixMutation h k
        rw [hk', matrixMutation_quiverX₇']
        split_ifs
        exacts [.inl rfl, .inr rfl]
    · rintro _ (rfl | rfl)
      · exact mk_mem _
      · have := mk_matrixMutation_mem 0 (mk_mem quiverX₇)
        rwa [matrixMutation_quiverX₇, if_pos rfl] at this
  rw [h, Set.ncard_pair]
  intro h
  obtain ⟨e, he⟩ := (mk_eq_mk_iff _ _).mp h
  have h2 : ∀ i j, quiverX₇' i j ≠ 2 := by
    rw [← Prod.forall']
    decide +kernel
  exact h2 _ _ ((he 1 2).trans (by decide +kernel))

end Published3.MutationClassSanity
