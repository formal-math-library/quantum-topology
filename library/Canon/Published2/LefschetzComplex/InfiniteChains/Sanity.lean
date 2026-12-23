import Canon.Lemmas.Links2.LefschetzComplex
import Canon.Published2.LefschetzComplex.InfiniteChains
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Tests for infinite chains

On finite chains the boundary map for infinite chains is the usual one, and it squares to zero. The
line, divided at the integers, is star finite, and the sum of all its edges is an infinite cycle.
Infinitely many edges with a common end are not of locally finite type. The infinite-dimensional
sphere is of locally finite type, but not star finite.
-/

namespace Published2.InfiniteChainsTests

open LefschetzComplex Finsupp

universe u v

section General

variable {R : Type u} [CommRing R] {K : LefschetzComplex.{u, v} R} (h : K.IsOfLocallyFiniteType)

/-- On finite chains this is the boundary map of the complex. -/
theorem infiniteBoundary_coe (n : ℕ) (x : K.Cell (n + 1) →₀ R) :
    infiniteBoundary h n ⇑x = ⇑(K.boundary n x) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [coe_zero, map_zero, map_zero, coe_zero]
  | add x y hx hy => rw [coe_add, map_add, hx, hy, map_add, coe_add]
  | single a r =>
    ext b
    rw [boundary_single, smul_apply, smul_eq_mul, infiniteBoundary, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_eq_single a]
    · rw [single_eq_same]
    · intro a' _ ha'
      rw [single_eq_of_ne ha', zero_mul]
    · intro ha
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at ha
      rw [ha, mul_zero]

/-- The boundary of a boundary vanishes. -/
theorem infiniteBoundary_infiniteBoundary (n : ℕ) (f : K.Cell (n + 2) → R) :
    infiniteBoundary h n (infiniteBoundary h (n + 1) f) = 0 := by
  classical
  ext c
  set B := (h n c).toFinset with hB
  set A := B.biUnion fun b => (h (n + 1) b).toFinset with hA
  have key (b) (hb : b ∈ B) : infiniteBoundary h (n + 1) f b =
      ∑ a ∈ A, f a * K.incidence (n + 1) a b := by
    refine Finset.sum_subset (Finset.subset_biUnion_of_mem
      (fun b => (h (n + 1) b).toFinset) hb) fun a _ ha => ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at ha
    rw [ha, mul_zero]
  have zero (a : K.Cell (n + 2)) :
      ∑ b ∈ B, K.incidence (n + 1) a b * K.incidence n b c = 0 := by
    rw [← K.sum_incidence n a c, Finsupp.sum]
    refine Finset.sum_congr_of_eq_on_inter (fun b _ hb => ?_) (fun b _ hb => ?_) fun _ _ _ => rfl
    · rw [notMem_support_iff.1 hb, zero_mul]
    · rw [hB, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hb
      rw [hb, mul_zero]
  change ∑ b ∈ B, infiniteBoundary h (n + 1) f b * K.incidence n b c = 0
  rw [Finset.sum_congr rfl fun b hb => by rw [key b hb, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, zero, mul_zero]

/-- Going up one dimension in a star. -/
theorem mem_star_of_incidence {b : Σ n, K.Cell n} {n : ℕ} {x : K.Cell n} {y : K.Cell (n + 1)}
    (hx : ⟨n, x⟩ ∈ K.star b) (h : K.incidence n y x ≠ 0) : ⟨n + 1, y⟩ ∈ K.star b :=
  Relation.ReflTransGen.tail hx ⟨n, x, y, rfl, rfl, h⟩

/-- A star finite complex is of locally finite type. -/
theorem isOfLocallyFiniteType_of_isStarFinite (hK : K.IsStarFinite) : K.IsOfLocallyFiniteType :=
  fun n b => ((hK ⟨n, b⟩).preimage (f := fun a : K.Cell (n + 1) => (⟨n + 1, a⟩ : Σ n, K.Cell n))
    sigma_mk_injective.injOn).subset fun _ ha => mem_star_of_incidence .refl ha

include h in
/-- In a complex of locally finite type each skeleton is star finite: the star of a cell has only
finitely many cells of dimension at most `k`. -/
theorem finite_star_le (b : Σ n, K.Cell n) (k : ℕ) : {a ∈ K.star b | a.1 ≤ k}.Finite := by
  have key (k : ℕ) (S : Set (Σ n, K.Cell n)) (hS : S.Finite)
      (hk : ∀ a ∈ K.star b, a.1 < k → a ∈ S) : {a ∈ K.star b | a.1 ≤ k}.Finite := by
    refine ((Set.finite_singleton b).union (hS.biUnion fun c _ =>
      (h c.1 c.2).image fun a => (⟨c.1 + 1, a⟩ : Σ n, K.Cell n))).subset fun a ⟨ha, hn⟩ => ?_
    rcases Relation.ReflTransGen.cases_tail ha with rfl | ⟨c, hc, n, x, y, rfl, rfl, hxy⟩
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_biUnion (hk _ hc hn) ⟨y, hxy, rfl⟩)
  induction k with
  | zero => exact key 0 ∅ Set.finite_empty fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ k ih => exact key (k + 1) _ ih fun a ha hk => ⟨ha, Nat.le_of_lt_succ hk⟩

include h in
/-- A finite-dimensional complex of locally finite type is star finite. -/
theorem isStarFinite_of_isEmpty {k : ℕ} (hk : ∀ n, k < n → IsEmpty (K.Cell n)) :
    K.IsStarFinite := fun b => (finite_star_le h b k).subset fun a ha =>
  ⟨ha, not_lt.1 fun hlt => (hk _ hlt).elim a.2⟩

end General

/-- The line as a complex: the integers are its vertices, and the edge `n` runs from `n` to `n + 1`.
-/
noncomputable abbrev line : LefschetzComplex.{0, 0} ℤ where
  Cell n := {_m : ℤ // n ≤ 1}
  incidence n a := single ⟨a.1 + 1, by have := a.2; omega⟩ 1 - single ⟨a.1, by have := a.2; omega⟩ 1
  sum_incidence n a _ := absurd a.2 (by omega)

/-- A vertex of the line is incident with the two edges on its sides only. -/
theorem line_incidence {n : ℕ} {a : line.Cell (n + 1)} {b : line.Cell n}
    (h : line.incidence n a b ≠ 0) : a.1 = b.1 ∨ a.1 = b.1 - 1 := by
  by_contra hab
  rw [not_or] at hab
  refine h ?_
  rw [sub_apply, single_eq_of_ne fun e => hab.2 ?_, single_eq_of_ne fun e => hab.1 ?_, sub_zero]
  · exact (congrArg Subtype.val e).symm
  · rw [e, add_sub_cancel_right]

/-- The line is of locally finite type. -/
theorem line_isOfLocallyFiniteType : line.IsOfLocallyFiniteType := fun _ b =>
  ((Set.toFinite {b.1, b.1 - 1}).preimage Subtype.val_injective.injOn).subset
    fun _ ha => line_incidence ha

/-- The line is star finite. -/
theorem line_isStarFinite : line.IsStarFinite :=
  isStarFinite_of_isEmpty line_isOfLocallyFiniteType (k := 1) fun _ hn =>
    ⟨fun a => absurd a.2 (not_le.2 hn)⟩

/-- The sum of all edges of the line is an infinite cycle. -/
theorem infiniteBoundary_line : infiniteBoundary line_isOfLocallyFiniteType 0 1 = 0 := by
  ext b
  have h : (⟨b.1, le_rfl⟩ : line.Cell 1) ≠ ⟨b.1 - 1, le_rfl⟩ := fun e => by
    have := congrArg Subtype.val e
    dsimp only at this
    omega
  refine (Finset.sum_subset (s₂ := {⟨b.1, le_rfl⟩, ⟨b.1 - 1, le_rfl⟩}) (fun a ha => ?_)
    fun a _ ha => ?_).trans ((Finset.sum_pair h).trans ?_)
  · rw [Finset.mem_insert, Finset.mem_singleton]
    exact (line_incidence ((Set.Finite.mem_toFinset _).1 ha)).imp Subtype.ext Subtype.ext
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at ha
    rw [ha, mul_zero]
  · simp [Subtype.ext_iff]

/-- Infinitely many edges, from the vertex `0` to the vertices `a + 1`. -/
noncomputable abbrev star : LefschetzComplex.{0, 0} ℤ where
  Cell n := {_m : ℕ // n ≤ 1}
  incidence n a := single ⟨a.1 + 1, by have := a.2; omega⟩ 1 - single ⟨0, by have := a.2; omega⟩ 1
  sum_incidence n a _ := absurd a.2 (by omega)

/-- Infinitely many edges with a common end are not of locally finite type. -/
theorem star_not_isOfLocallyFiniteType : ¬ star.IsOfLocallyFiniteType := by
  intro h
  refine Set.infinite_range_of_injective (f := fun m : ℕ => (⟨m, le_rfl⟩ : star.Cell 1))
    (fun m n e => congrArg Subtype.val e) ((h 0 ⟨0, zero_le_one⟩).subset ?_)
  rintro _ ⟨m, rfl⟩
  simp

/-- The infinite-dimensional sphere with two cells in each dimension, modulo two. -/
noncomputable abbrev infiniteSphere : LefschetzComplex.{0, 0} (ZMod 2) where
  Cell _ := Fin 2
  incidence _ _ := equivFunOnFinite.symm 1
  sum_incidence _ _ _ := by
    rw [sum_fintype _ _ fun _ => zero_mul _, Fin.sum_univ_two]
    exact CharTwo.add_self_eq_zero _

/-- The infinite-dimensional sphere is of locally finite type, but not star finite: every cell is a
face of all cells of higher dimension. -/
theorem exists_isOfLocallyFiniteType_not_isStarFinite :
    ∃ K : LefschetzComplex.{0, 0} (ZMod 2), K.IsOfLocallyFiniteType ∧ ¬ K.IsStarFinite := by
  refine ⟨infiniteSphere, fun _ _ => Set.toFinite _, fun h => ?_⟩
  have hf (n : ℕ) : (⟨n, 0⟩ : Σ _ : ℕ, Fin 2) ∈ infiniteSphere.star ⟨0, 0⟩ := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact mem_star_of_incidence ih (by simp)
  exact Set.infinite_range_of_injective (f := fun n : ℕ => (⟨n, 0⟩ : Σ _ : ℕ, Fin 2))
    (fun m n e => congrArg Sigma.fst e) ((h ⟨0, 0⟩).subset (Set.range_subset_iff.2 hf))

end Published2.InfiniteChainsTests
