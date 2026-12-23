/-
Tests for `Canon.Vassiliev.NEquivalence`: the `n`-equivalence of knots.
-/
import Canon.Vassiliev.NEquivalence
import Canon.Lemmas.Vassiliev.NEquivalence

/-!
# Tests for `n`-equivalence of knots

* The criterion of the source: two knot types are `n`-equivalent exactly when their difference
  lies in `𝒦_{n+1}`; hence the groups of values may be taken in any universe.
* The link with the Vassiliev invariants of knots in `ℝ³`: two knots have `n`-equivalent knot
  types exactly when every Vassiliev invariant of order at most `n` with values in an abelian
  group takes the same value on both; isotopic knots are `n`-equivalent for every `n`.
* `n`-equivalence is an equivalence relation, and it implies `m`-equivalence for `m ≤ n`.
* Examples: any two knots are `1`-equivalent, so every knot is `1`-trivial; the left trefoil is
  not `2`-equivalent to the trivial knot, so it is not `2`-trivial.
* The trivial knot is `n`-trivial for every `n`, and two `n`-trivial knots are `n`-equivalent.
-/

namespace Vassiliev

namespace NEquivalenceSanity

open scoped Manifold

open Knot

universe u

variable {n : ℕ} {K₁ K₂ K : KnotType}

/-! ### `n`-equivalence -/

/-- The criterion of the source: two knot types are `n`-equivalent exactly when their difference
in the algebra of knots lies in `𝒦_{n+1}`. -/
theorem nEquivalent_iff_sub_mem :
    NEquivalent n K₁ K₂ ↔
      KnotAlgebra.of K₁ - KnotAlgebra.of K₂ ∈ singularKnotFiltration (n + 1) :=
  Vassiliev.nEquivalent_iff_sub_mem

/-- The groups of values may be taken in any universe: two knot types are `n`-equivalent exactly
when every additive function on the algebra of knots that vanishes on `𝒦_{n+1}`, with values in an
abelian group of the universe `u`, takes the same value on both. -/
theorem nEquivalent_iff_forall_linearMap :
    NEquivalent n K₁ K₂ ↔ ∀ (A : Type u) [AddCommGroup A] (v : KnotAlgebra →ₗ[ℤ] A),
      singularKnotFiltration (n + 1) ≤ LinearMap.ker v →
        v (KnotAlgebra.of K₁) = v (KnotAlgebra.of K₂) :=
  Vassiliev.nEquivalent_iff_forall_linearMap

/-- Two knots in `ℝ³` have `n`-equivalent knot types exactly when every Vassiliev invariant of
knots of order at most `n` with values in an abelian group takes the same value on both. -/
theorem nEquivalent_knotType_iff
    {L₁ L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    NEquivalent n L₁.knotType L₂.knotType ↔ ∀ (A : Type u) [AddCommGroup A]
      (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A),
      Link.IsVassilievOfOrderLE n v → v L₁ = v L₂ :=
  Vassiliev.nEquivalent_knotType_iff

/-- Isotopic knots have `n`-equivalent knot types for every `n`. -/
theorem nEquivalent_knotType_of_isotopicB
    {L₁ L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : L₁.IsotopicB L₂) (n : ℕ) : NEquivalent n L₁.knotType L₂.knotType := by
  rw [h.knotType_eq]
  exact fun _ _ _ _ => rfl

/-- `n`-equivalence is an equivalence relation on the knot types. -/
theorem equivalence_nEquivalent (n : ℕ) : Equivalence (NEquivalent n) where
  refl _ := fun _ _ _ _ => rfl
  symm h := fun A _ v hv => (h A v hv).symm
  trans h h' := fun A _ v hv => (h A v hv).trans (h' A v hv)

/-- `n`-equivalent knot types are `m`-equivalent for every `m ≤ n`. -/
theorem nEquivalent_of_le {m : ℕ} (hmn : m ≤ n) (h : NEquivalent n K₁ K₂) :
    NEquivalent m K₁ K₂ := by
  rw [Vassiliev.nEquivalent_iff_sub_mem] at h ⊢
  exact singularKnotFiltration_antitone (Nat.succ_le_succ hmn) h

/-- Any two knot types are `1`-equivalent: a Vassiliev invariant of order at most one is
constant. -/
theorem nEquivalent_one (K₁ K₂ : KnotType) : NEquivalent 1 K₁ K₂ :=
  Vassiliev.nEquivalent_iff_sub_mem.2 (of_sub_of_mem_singularKnotFiltration_two K₁ K₂)

/-- Any two knot types are `0`-equivalent. -/
theorem nEquivalent_zero (K₁ K₂ : KnotType) : NEquivalent 0 K₁ K₂ :=
  nEquivalent_of_le (Nat.zero_le 1) (nEquivalent_one K₁ K₂)

/-- The left trefoil and the trivial knot are not `2`-equivalent: an invariant of order two tells
them apart. -/
theorem not_nEquivalent_two_leftTrefoil_unknot :
    ¬ NEquivalent 2 leftTrefoil.knotType KnotType.unknot := by
  rw [Vassiliev.nEquivalent_iff_sub_mem, ← knotType_unknot]
  exact of_leftTrefoil_sub_of_unknot_notMem_singularKnotFiltration_three

/-- Hence the left trefoil and the trivial knot are not `n`-equivalent for any `n ≥ 2`. -/
theorem not_nEquivalent_leftTrefoil_unknot (hn : 2 ≤ n) :
    ¬ NEquivalent n leftTrefoil.knotType KnotType.unknot :=
  fun h => not_nEquivalent_two_leftTrefoil_unknot (nEquivalent_of_le hn h)

/-! ### `n`-trivial knots -/

/-- A knot type is `n`-trivial exactly when it differs from the unit of the algebra of knots, the
trivial knot, by an element of `𝒦_{n+1}`. -/
theorem isNTrivial_iff_sub_one_mem :
    IsNTrivial n K ↔ KnotAlgebra.of K - 1 ∈ singularKnotFiltration (n + 1) := by
  rw [← KnotAlgebra.of_unknot]
  exact Vassiliev.nEquivalent_iff_sub_mem

/-- A knot in `ℝ³` has an `n`-trivial knot type exactly when every Vassiliev invariant of knots
of order at most `n` with values in an abelian group takes the same value on it and on the
trivial knot. -/
theorem isNTrivial_knotType_iff
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsNTrivial n L.knotType ↔ ∀ (A : Type u) [AddCommGroup A]
      (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A),
      Link.IsVassilievOfOrderLE n v → v L = v unknot := by
  unfold IsNTrivial
  rw [← knotType_unknot]
  exact Vassiliev.nEquivalent_knotType_iff

/-- The trivial knot is `n`-trivial for every `n`. -/
theorem isNTrivial_unknot (n : ℕ) : IsNTrivial n KnotType.unknot :=
  fun _ _ _ _ => rfl

/-- Two `n`-trivial knot types are `n`-equivalent. -/
theorem nEquivalent_of_isNTrivial (h₁ : IsNTrivial n K₁) (h₂ : IsNTrivial n K₂) :
    NEquivalent n K₁ K₂ :=
  fun A _ v hv => (h₁ A v hv).trans (h₂ A v hv).symm

/-- A knot type that is `n`-equivalent to an `n`-trivial one is `n`-trivial. -/
theorem isNTrivial_of_nEquivalent (h : NEquivalent n K₁ K₂) (h₂ : IsNTrivial n K₂) :
    IsNTrivial n K₁ :=
  fun A _ v hv => (h A v hv).trans (h₂ A v hv)

/-- An `n`-trivial knot type is `m`-trivial for every `m ≤ n`. -/
theorem isNTrivial_of_le {m : ℕ} (hmn : m ≤ n) (h : IsNTrivial n K) : IsNTrivial m K :=
  nEquivalent_of_le hmn h

/-- Every knot type is `1`-trivial. -/
theorem isNTrivial_one (K : KnotType) : IsNTrivial 1 K :=
  nEquivalent_one K KnotType.unknot

/-- The left trefoil is not `2`-trivial. -/
theorem not_isNTrivial_two_leftTrefoil : ¬ IsNTrivial 2 leftTrefoil.knotType :=
  not_nEquivalent_two_leftTrefoil_unknot

end NEquivalenceSanity

end Vassiliev
