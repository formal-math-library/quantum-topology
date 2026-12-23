/-
Tests for `Canon.Vassiliev.Tautological`: the tautological knot invariant on singular knots.
-/
import Canon.Vassiliev.Tautological
import Canon.Lemmas.Vassiliev.Tautological
import Canon.Lemmas.Knot.KnotTypeSum

/-!
# Tests for the tautological knot invariant

* On a knot the value is the class of the knot, so two knots have the same value exactly when
  they are isotopic; the value of the trivial knot is the unit of the algebra of knots, and the
  value of a connected sum of two knots is the product of their values.
* On a singular knot with `k` double points the value is the alternating sum of the `2 ^ k`
  knots of every positive complete resolution, and it satisfies the Vassiliev skein relation.
* The tautological invariant is universal: the extension of every knot invariant with values in
  an abelian group is an additive function of the tautological value.
* Examples: the singular knot with one double point between the trivial knot and the left
  trefoil has the value `1 - T`, one with two double points has the value `T - 1`, and neither
  is zero; the coefficients of the value of a singular knot with a double point add up to zero.
-/

namespace Vassiliev

namespace TautologicalSanity

open scoped Manifold

open Knot Knot.MarkedSingularLink

variable {A : Type*} [AddCommGroup A] {k : ℕ}

/-- On a knot, a singular knot without double points, the tautological invariant takes the class
of the knot as its value. -/
theorem tautological_ofLink
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    tautological (ofLink L) = KnotAlgebra.of L.knotType :=
  Vassiliev.tautological_ofLink L

/-- Two knots have the same tautological value exactly when they are isotopic. -/
theorem tautological_ofLink_eq_iff
    (L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    tautological (ofLink L) = tautological (ofLink L') ↔ L.IsotopicB L' := by
  rw [tautological_ofLink, tautological_ofLink, KnotAlgebra.of_injective.eq_iff,
    Link.knotType_eq_iff]

/-- The tautological value of the trivial knot is the unit of the algebra of knots. -/
theorem tautological_ofLink_unknot : tautological (ofLink unknot) = 1 := by
  rw [tautological_ofLink, knotType_unknot, KnotAlgebra.of_unknot]

/-- The tautological value of a connected sum of two knots is the product of their values in
the algebra of knots. -/
theorem tautological_ofLink_mul
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) :
    tautological (ofLink K₁) * tautological (ofLink K₂) = tautological (ofLink K) := by
  rw [tautological_ofLink, tautological_ofLink, tautological_ofLink]
  exact KnotAlgebra.of_mul_of (KnotType.isConnectedSum_knotType_iff.2 h)

/-- The value at a singular knot with `k` double points is the alternating sum of the `2 ^ k`
knots of every positive complete resolution, a knot with `m` negative crossings having the sign
`(-1) ^ m`. -/
theorem tautological_eq_sum
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) :
    tautological K = ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        KnotAlgebra.of (T ε).knotType :=
  Vassiliev.tautological_eq_sum hT

/-- The value depends on the singular knot alone: two markings of one singular knot give the same
tautological value. -/
theorem tautological_eq_of_toFun_eq
    {K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    (h : ∀ i t, K' i t = K i t) : tautological K' = tautological K :=
  skeinExtension_eq_of_toFun_eq _ h

/-- The Vassiliev skein relation: the value at a singular knot is the value at the singular knot
with a positive crossing in place of the `j`-th double point minus the value at the one with a
negative crossing there. -/
theorem tautological_eq_sub
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (k + 1)}
    {T : (Fin (k + 1) → Bool) →
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) (j : Fin (k + 1))
    {Kp Kn : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    (hp : Kp.IsPositiveResolution fun ε => T (j.insertNth true ε))
    (hn : Kn.IsPositiveResolution fun ε => T (j.insertNth false ε)) :
    tautological K = tautological Kp - tautological Kn :=
  Vassiliev.tautological_eq_sub hT j hp hn

/-- The tautological invariant is universal. For every knot invariant `v` with values in an
abelian group there is an additive function on the algebra of knots whose value on the
tautological value of every singular knot is the value of the extension of `v`. -/
theorem exists_linearMap_tautological_eq_skeinExtension
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A) :
    ∃ φ : KnotAlgebra →ₗ[ℤ] A, ∀ (k : ℕ)
      (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k),
      φ (tautological K) = skeinExtension v K := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_of_quot v
  exact ⟨φ, fun k K => map_tautological φ.toAddMonoidHom v hφ K⟩

/-- The singular knot with one double point between the trivial knot and the left trefoil has
the tautological value `1 - T`, with `T` the class of the left trefoil, and this is not zero. -/
theorem tautological_trefoilCrossingSingular :
    tautological trefoilCrossingSingular = 1 - KnotAlgebra.of leftTrefoil.knotType ∧
      tautological trefoilCrossingSingular ≠ 0 := by
  have h : tautological trefoilCrossingSingular = 1 - KnotAlgebra.of leftTrefoil.knotType := by
    rw [Vassiliev.tautological_trefoilCrossingSingular, knotType_unknot, KnotAlgebra.of_unknot]
  refine ⟨h, fun h0 => of_knotType_leftTrefoil_ne ?_⟩
  rw [h, sub_eq_zero] at h0
  rw [knotType_unknot, KnotAlgebra.of_unknot, ← h0]

/-- The singular knot with two double points whose positive resolution consists of the left
trefoil and three trivial knots has the tautological value `T - 1`. -/
theorem tautological_trefoilUnfoldSingular :
    tautological trefoilUnfoldSingular = KnotAlgebra.of leftTrefoil.knotType - 1 := by
  rw [Vassiliev.tautological_trefoilUnfoldSingular, knotType_unknot, KnotAlgebra.of_unknot]

/-- The coefficients of the tautological value of a singular knot that has a double point add
up to zero: an additive function on the algebra of knots that is one on every knot vanishes on
it. On a knot such a function is one. -/
theorem map_tautological_eq_zero (φ : KnotAlgebra →+ ℤ) (h : ∀ K, φ (KnotAlgebra.of K) = 1)
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (k + 1)) :
    φ (tautological K) = 0 := by
  rw [map_tautological φ (fun _ => 1) (fun L => h _) K]
  exact Cube.sum_const_eq_zero (1 : ℤ)

end TautologicalSanity

end Vassiliev
