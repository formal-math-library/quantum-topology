import Canon.RingTheory.RankOverCenter
import Canon.Lemmas.RingTheory.RankOverCenter
import Mathlib.Algebra.Central.End
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for `Ring.rankOverCenterB`

The rank over the centre is the rank of the ring as a module over its centre, and for every
field of fractions `K` of the centre `Z` it is the dimension of `K ⊗[Z] R` over `K`. It is
`n ^ 2` for `n × n` matrices over a commutative ring, `4` for Hamilton's quaternions and `1`
for commutative rings; it is not a dimension over a base field, it is at least `1`, it is
invariant under ring isomorphisms, and it can be infinite. A non-zero ring generated as a module
over its centre by `r` elements has rank at most `r`.
-/

namespace RankOverCenterSanity

universe u v

open Cardinal TensorProduct

/-- For every ring the rank over the centre is the rank of the ring as a module over its
centre, that is the supremum of the cardinalities of the families of elements that are
linearly independent over the centre: tensoring with the ring of fractions of the centre does
not change it. -/
theorem rankOverCenter_eq_rank_center (R : Type*) [Ring R] :
    Ring.rankOverCenterB R = Module.rank (Subring.center R) R :=
  Ring.rankOverCenter_eq_rank_center R

/-- The notion of the source: when the centre `Z` has a field of fractions `K`, whichever it
is, the rank over the centre is the dimension of the `K`-vector space `K ⊗[Z] R`. -/
theorem rankOverCenter_eq_rank_of_isFractionRing (R : Type u) [Ring R] (K : Type v) [Field K]
    [Algebra (Subring.center R) K] [IsFractionRing (Subring.center R) K] :
    Cardinal.lift.{v} (Ring.rankOverCenterB R) = Module.rank K (K ⊗[Subring.center R] R) :=
  Ring.rankOverCenter_eq_rank_of_isFractionRing R K

/-- For an algebra `A` whose centre is the image of the base ring `K`, mapped injectively, the
rank over the centre is the rank of `A` over `K`. -/
theorem rankOverCenter_eq_rank_of_isCentral (K A : Type*) [CommRing K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] (hinj : Function.Injective (algebraMap K A)) :
    Ring.rankOverCenterB A = Module.rank K A :=
  Ring.rankOverCenter_eq_rank_of_isCentral K A hinj

/-- The rank over the centre of the ring of `n × n` matrices over a commutative ring `D`
is `n ^ 2`, for `n ≥ 1`. The centre consists of the scalar matrices and need not be a field. -/
theorem rankOverCenter_matrix (D : Type*) [CommRing D] [Nontrivial D] (n : ℕ) :
    Ring.rankOverCenterB (Matrix (Fin (n + 1)) (Fin (n + 1)) D) =
      (((n + 1) ^ 2 : ℕ) : Cardinal) := by
  simpa using Ring.rankOverCenter_matrix D (Fin (n + 1))

/-- The rank over the centre of a ring of integer matrices: the centre `ℤ` is not a field, and
the rank is the dimension of the rational matrix algebra over `ℚ`. -/
theorem rankOverCenter_matrix_two_int :
    Ring.rankOverCenterB (Matrix (Fin 2) (Fin 2) ℤ) = 4 := by
  simpa using Ring.rankOverCenter_matrix ℤ (Fin 2)

/-- The `3 × 3` matrices over the complex polynomials, a prime algebra of finite type that is
a finite module over its centre `ℂ[X]`, have rank `9` over their centre. -/
theorem rankOverCenter_matrix_three_polynomial :
    Ring.rankOverCenterB (Matrix (Fin 3) (Fin 3) (Polynomial ℂ)) = 9 := by
  simpa using Ring.rankOverCenter_matrix (Polynomial ℂ) (Fin 3)

/-- A commutative ring has rank `1` over its centre, which is the ring itself. -/
theorem rankOverCenter_of_commRing (R : Type*) [CommRing R] : Ring.rankOverCenterB R = 1 :=
  Ring.rankOverCenter_of_commRing R

/-- The field of complex numbers has rank `1` over its centre, not its dimension `2` over the
real numbers: the rank is taken over the whole centre and not over a base field. -/
theorem rankOverCenter_complex : Ring.rankOverCenterB ℂ = 1 ∧ Module.finrank ℝ ℂ = 2 :=
  ⟨Ring.rankOverCenter_of_commRing ℂ, Complex.finrank_real_complex⟩

/-- Hamilton's quaternions, a division ring with centre `ℝ`, have rank `4` over their
centre. -/
theorem rankOverCenter_quaternion : Ring.rankOverCenterB (Quaternion ℝ) = 4 :=
  Ring.rankOverCenter_quaternion ℝ

/-- The rank over the centre is at least `1`, for every ring. -/
theorem one_le_rankOverCenter (R : Type*) [Ring R] : 1 ≤ Ring.rankOverCenterB R :=
  Ring.one_le_rankOverCenter R

/-- The convention outside the source's domain: over the zero ring, whose centre is not an
integral domain, the value is `1`. -/
theorem rankOverCenter_of_subsingleton (R : Type*) [Ring R] [Subsingleton R] :
    Ring.rankOverCenterB R = 1 := by
  rw [Ring.rankOverCenter_eq_rank_center]
  exact rank_subsingleton (Subring.center R) R

/-- The rank over the centre may be infinite: the ring of all linear endomorphisms of a
vector space of countably infinite dimension has centre the scalars and is not of finite rank
over it. -/
theorem aleph0_le_rankOverCenter_end :
    Cardinal.aleph0 ≤ Ring.rankOverCenterB (Module.End ℚ (ℕ →₀ ℚ)) := by
  rw [Ring.rankOverCenter_eq_rank_of_isCentral ℚ (Module.End ℚ (ℕ →₀ ℚ))
    (algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ))).injective]
  let g : (ℕ →₀ ℚ) →ₗ[ℚ] Module.End ℚ (ℕ →₀ ℚ) :=
    LinearMap.smulRightₗ (Finsupp.lapply 0 : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ)
  have hg : Function.Injective g := by
    intro v w h
    have := congrArg (fun f : Module.End ℚ (ℕ →₀ ℚ) => f (Finsupp.single 0 1)) h
    simpa [g] using this
  have := LinearMap.rank_le_of_injective g hg
  simpa using this

/-- Isomorphic rings have the same rank over their centres. -/
theorem rankOverCenter_congr {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.rankOverCenterB R = Ring.rankOverCenterB S :=
  Ring.rankOverCenter_congr e

/-- A non-zero ring that is generated as a module over its centre by `r` elements has rank at
most `r` over its centre: this is the bound `N ^ 2 ≤ r` of the source, whose `N` is the square
root of the rank. The zero ring is left out: it is generated by no element, and its rank is `1`
by the convention above. -/
theorem rankOverCenter_le_card_of_span_eq_top (R : Type*) [Ring R] [Nontrivial R]
    (s : Finset R) (hs : Submodule.span (Subring.center R) (s : Set R) = ⊤) :
    Ring.rankOverCenterB R ≤ s.card := by
  rw [Ring.rankOverCenter_eq_rank_center, ← rank_top (Subring.center R) R, ← hs]
  exact rank_span_finset_le s

/-- A non-zero ring that is a finitely generated module over its centre has finite rank over
its centre. -/
theorem rankOverCenter_lt_aleph0_of_finite (R : Type*) [Ring R] [Nontrivial R]
    [Module.Finite (Subring.center R) R] : Ring.rankOverCenterB R < Cardinal.aleph0 := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule (Subring.center R) R).FG)
  exact (rankOverCenter_le_card_of_span_eq_top R s hs).trans_lt Cardinal.natCast_lt_aleph0

end RankOverCenterSanity
