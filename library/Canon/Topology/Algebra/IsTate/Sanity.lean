/-
Tests of the Tate algebras over a complete nonarchimedean field.
-/
import Canon.Topology.Algebra.IsTate
import Canon.Topology.Algebra.HuberRing.TateAlgebra.PowerBounded
import Canon.Topology.Algebra.HuberRing.TateAlgebra.Sanity
import Canon.Lemmas.Topology.UnitsSmulBasis

/-!
# Tests of the Tate algebras over a complete nonarchimedean field

* `Algebra.isTate_iff_isTateAlgebra` links `Algebra.IsTate` with the class `IsTateAlgebra`, said
  over a topological field whose topology comes from a complete nonarchimedean absolute value.
* Examples: `ℚ_p` over itself, with ring of definition `ℤ_p`, and the algebra `ℚ₂⟨T⟩` of
  restricted power series with the topology of the Gauss norm.
* Two algebras that are not Tate: the product `ℕ → ℚ₂`, which has no ring of definition, and
  `ℚ₂` with the topology induced by `x ↦ x²`, which is no topological ring.
* In a Tate algebra the bounded subsets are the subsets of the sets `a R₀`, the power-bounded
  elements are those whose powers lie in one `a R₀`, among them the elements of `R₀`, they form
  a subring, and the elements of `k` of norm less than `1` are topologically nilpotent in `R`.
  In `ℚ_p` the power-bounded elements are the `p`-adic integers.
-/

namespace Algebra

open Filter Topology Pointwise

section General

variable {k : Type*} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
variable {R : Type*} [CommRing R] [TopologicalSpace R] [Algebra k R]

/-- A complete nontrivially normed field with an ultrametric distance is a nonarchimedean field
in the sense of the class `IsNonarchimedeanField`. -/
local instance : IsNonarchimedeanField k := IsNonarchimedeanField.of_normed k

/-- The link with the class `IsTateAlgebra`, which is said over a topological field whose
topology comes from a complete nonarchimedean absolute value, with the basis indexed by the
elements `a ≠ 0`: the two notions agree. -/
theorem isTate_iff_isTateAlgebra : Algebra.IsTate k R ↔ IsTateAlgebra k R := by
  constructor
  · rintro ⟨h1, h2, R₀, hO, hB⟩
    exact ⟨h1, h2, R₀, Filter.hasBasis_units_smul_iff.1 hB, fun a ha => hO (Units.mk0 a ha)⟩
  · rintro ⟨h1, h2, R₀, hB, hO⟩
    exact ⟨h1, h2, R₀, fun a => hO a a.ne_zero, Filter.hasBasis_units_smul_iff.2 hB⟩

/-- Openness comes for free: a topological ring with continuous scalar multiplication is a Tate
algebra as soon as the sets `a • R₀`, `a ≠ 0`, form a basis of neighbourhoods of `0`. -/
theorem isTate_iff_exists_hasBasis_smul :
    Algebra.IsTate k R ↔ IsTopologicalRing R ∧ ContinuousSMul k R ∧ ∃ R₀ : Subring R,
      (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0) fun a => a • (R₀ : Set R) :=
  isTate_iff_isTateAlgebra.trans TateAlgebraSanity.isTateAlgebra_iff

/-- A Tate `k`-algebra is a Tate ring: a Huber ring with a topologically nilpotent unit. -/
theorem IsTate.isTateRing (h : Algebra.IsTate k R) : IsTateRing R :=
  TateAlgebraSanity.isTateRing (isTate_iff_isTateAlgebra.1 h)

/-- The structure map `k → R` of a Tate `k`-algebra is continuous. -/
theorem IsTate.continuous_algebraMap (h : Algebra.IsTate k R) : Continuous (algebraMap k R) :=
  TateAlgebraSanity.continuous_algebraMap_of_isTateAlgebra (isTate_iff_isTateAlgebra.1 h)

/-- In a Tate `k`-algebra the image of an element of `k` of norm less than `1` is topologically
nilpotent: its powers tend to `0`. -/
theorem IsTate.isTopologicallyNilpotent_algebraMap (h : Algebra.IsTate k R) {ϖ : k}
    (hϖ : ‖ϖ‖ < 1) : IsTopologicallyNilpotent (algebraMap k R ϖ) := by
  have h0 : Tendsto (algebraMap k R) (𝓝 0) (𝓝 0) := by
    have := h.continuous_algebraMap.tendsto 0
    rwa [map_zero] at this
  refine (h0.comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ)).congr fun n => ?_
  rw [Function.comp_apply, map_pow]

/-- The bounded subsets of a Tate `k`-algebra, for any ring of definition `R₀`: a subset lies in
one of the sets `a • R₀`, `a ∈ kˣ`, exactly when it is bounded in the topological ring `R`. -/
theorem IsTate.exists_subset_smul_iff_isBounded (h : Algebra.IsTate k R) (R₀ : Subring R)
    (hB : (𝓝 (0 : R)).HasBasis (fun _ : kˣ => True) fun a => (a : k) • (R₀ : Set R))
    (M : Set R) : (∃ a : kˣ, M ⊆ (a : k) • (R₀ : Set R)) ↔ TopologicalRing.IsBounded M := by
  rw [← TateAlgebraSanity.exists_smul_iff_isBounded (isTate_iff_isTateAlgebra.1 h) R₀
    (Filter.hasBasis_units_smul_iff.1 hB) M]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, a.ne_zero, ha⟩, fun ⟨a, ha0, ha⟩ => ⟨Units.mk0 a ha0, ha⟩⟩

/-- The power-bounded elements of a Tate `k`-algebra, for any ring of definition `R₀`: an element
is power-bounded exactly when all its powers lie in one of the sets `a • R₀`, `a ∈ kˣ`. -/
theorem IsTate.isPowerBounded_iff (h : Algebra.IsTate k R) (R₀ : Subring R)
    (hB : (𝓝 (0 : R)).HasBasis (fun _ : kˣ => True) fun a => (a : k) • (R₀ : Set R)) (x : R) :
    IsPowerBounded x ↔ ∃ a : kˣ, ∀ n : ℕ, x ^ n ∈ (a : k) • (R₀ : Set R) := by
  rw [IsPowerBounded, ← h.exists_subset_smul_iff_isBounded R₀ hB]
  exact exists_congr fun a => Set.range_subset_iff

/-- A ring of definition `R₀` of a Tate `k`-algebra consists of power-bounded elements: it lies
in `R°`. -/
theorem IsTate.subset_powerBounded (h : Algebra.IsTate k R) (R₀ : Subring R)
    (hB : (𝓝 (0 : R)).HasBasis (fun _ : kˣ => True) fun a => (a : k) • (R₀ : Set R)) :
    (R₀ : Set R) ⊆ powerBounded R := fun x hx =>
  (h.isPowerBounded_iff R₀ hB x).2 ⟨1, fun n => by
    rw [Units.val_one, one_smul]
    exact R₀.pow_mem hx n⟩

/-- The power-bounded elements of a Tate `k`-algebra are closed under sums and products: they
form a subring of `R`, the ring `R°`. -/
theorem IsTate.exists_subring_eq_powerBounded (h : Algebra.IsTate k R) :
    ∃ S : Subring R, (S : Set R) = powerBounded R := by
  have := (isTate_iff_isTateAlgebra.1 h).nonarchimedeanRing
  exact ⟨powerBoundedSubring R, rfl⟩

end General

section Padic

/-- The multiples `a • ℤ_p`, `a ∈ ℚ_pˣ`, of the ring of `p`-adic integers are open in `ℚ_p` and
form a basis of neighbourhoods of `0`: they are the closed balls of radius `‖a‖`. -/
theorem isOpen_smul_padicInt_and_hasBasis (p : ℕ) [Fact p.Prime] :
    (∀ a : ℚ_[p]ˣ, IsOpen ((a : ℚ_[p]) • (PadicInt.subring p : Set ℚ_[p]))) ∧
      (𝓝 (0 : ℚ_[p])).HasBasis (fun _ : ℚ_[p]ˣ => True)
        fun a => (a : ℚ_[p]) • (PadicInt.subring p : Set ℚ_[p]) := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨fun a => ?_, ?_⟩
  · rw [Padic.smul_subring_eq_closedBall p a.ne_zero]
    exact IsUltrametricDist.isOpen_closedBall 0 (norm_pos_iff.2 a.ne_zero).ne'
  · refine (Metric.nhds_basis_closedBall (x := (0 : ℚ_[p]))).to_hasBasis (fun ε hε => ?_)
      fun a _ => ⟨‖(a : ℚ_[p])‖, norm_pos_iff.2 a.ne_zero,
        (Padic.smul_subring_eq_closedBall p a.ne_zero).ge⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
    refine ⟨Units.mk0 ((p : ℚ_[p]) ^ n) (pow_ne_zero n hp), trivial, ?_⟩
    rw [Units.val_mk0, Padic.smul_subring_eq_closedBall p (pow_ne_zero n hp)]
    exact Metric.closedBall_subset_closedBall (by rw [norm_pow]; exact hn.le)

/-- The field `ℚ_p` is a Tate `ℚ_p`-algebra; the proof's ring of definition is `ℤ_p`. -/
theorem isTate_padic (p : ℕ) [Fact p.Prime] : Algebra.IsTate ℚ_[p] ℚ_[p] :=
  ⟨inferInstance, inferInstance, PadicInt.subring p, isOpen_smul_padicInt_and_hasBasis p⟩

/-- In the Tate algebra `ℚ_p` the power-bounded elements are the `p`-adic integers:
`R° = ℤ_p`. -/
theorem isTate_padic_and_powerBounded_eq (p : ℕ) [Fact p.Prime] :
    Algebra.IsTate ℚ_[p] ℚ_[p] ∧ powerBounded ℚ_[p] = (PadicInt.subring p : Set ℚ_[p]) := by
  refine ⟨isTate_padic p, Set.ext fun x => ?_⟩
  show IsPowerBounded x ↔ _
  rw [(isTate_padic p).isPowerBounded_iff _ (isOpen_smul_padicInt_and_hasBasis p).2,
    SetLike.mem_coe, PadicInt.mem_subring_iff]
  constructor
  · rintro ⟨a, ha⟩
    by_contra hx
    rw [not_le] at hx
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖(a : ℚ_[p])‖ hx
    have hmem := ha n
    rw [Padic.smul_subring_eq_closedBall p a.ne_zero, mem_closedBall_zero_iff, norm_pow] at hmem
    exact absurd hmem (not_le.2 hn)
  · intro hx
    refine ⟨1, fun n => ?_⟩
    rw [Units.val_one, one_smul, SetLike.mem_coe, PadicInt.mem_subring_iff, norm_pow]
    exact pow_le_one₀ (norm_nonneg x) hx

/-- The field `ℚ₂` is a Tate `ℚ₂`-algebra.  Were the basis indexed by all the elements of the
field, zero included, it would not be: `0 • R₀ = {0}` is no neighbourhood of `0` in `ℚ₂`. -/
theorem isTate_padic_two : Algebra.IsTate ℚ_[2] ℚ_[2] :=
  isTate_padic 2

/-- The product `ℕ → ℚ₂`, a topological `ℚ₂`-algebra with continuous scalar multiplication, is
no Tate `ℚ₂`-algebra: it has no ring of definition, although the multiples of the whole ring
are open. -/
theorem not_isTate_pi_padic_two : ¬ Algebra.IsTate ℚ_[2] (ℕ → ℚ_[2]) :=
  fun h => TateAlgebraSanity.not_isTateAlgebra_pi_padic_two (isTate_iff_isTateAlgebra.1 h)

/-- The algebra `ℚ₂` with the topology induced by `x ↦ x²` has continuous scalar multiplication
and the subring `ℤ₂`, whose multiples `a • ℤ₂`, `a ∈ ℚ₂ˣ`, are open and form a basis of
neighbourhoods of `0`; yet it is no topological ring, and no Tate `ℚ₂`-algebra. -/
theorem continuousSMul_and_exists_subring_and_not_isTate_squareTopPadic_two :
    ContinuousSMul ℚ_[2] (SquareTopPadic 2) ∧
      (∃ R₀ : Subring (SquareTopPadic 2),
        (∀ a : ℚ_[2]ˣ, IsOpen ((a : ℚ_[2]) • (R₀ : Set (SquareTopPadic 2)))) ∧
          (𝓝 (0 : SquareTopPadic 2)).HasBasis (fun _ : ℚ_[2]ˣ => True)
            fun a => (a : ℚ_[2]) • (R₀ : Set (SquareTopPadic 2))) ∧
      ¬ IsTopologicalRing (SquareTopPadic 2) ∧ ¬ Algebra.IsTate ℚ_[2] (SquareTopPadic 2) :=
  ⟨inferInstance, ⟨SquareTopPadic.integers 2, fun a => SquareTopPadic.isOpen_smul_integers 2
      a.ne_zero, Filter.hasBasis_units_smul_iff.2 (SquareTopPadic.hasBasis_nhds_zero 2)⟩,
    SquareTopPadic.not_isTopologicalRing 2,
    fun h => SquareTopPadic.not_isTopologicalRing 2 h.isTopologicalRing⟩

end Padic

section RestrictedSeries

open AlgebraHuberRingPrintModels MvPowerSeries

attribute [local instance] gaussTateTop TateAlgebraSanity.ratTateAlgebra

/-- The algebra `ℚ₂⟨T⟩` of restricted power series, the series `Σ aₙ Tⁿ` over `ℚ₂` with
`aₙ → 0`, with the topology of the Gauss norm `sup ‖aₙ‖`, is a Tate `ℚ₂`-algebra; in it the
variable `T` is power-bounded and the scalar `1 / 2` is not. -/
theorem isTate_ratTate_and_isPowerBounded :
    Algebra.IsTate ℚ_[2] (ratTate 2 (Fin 1)) ∧ IsPowerBounded TateAlgebraSanity.ratTateT ∧
      ¬ IsPowerBounded (algebraMap ℚ_[2] (ratTate 2 (Fin 1)) 2⁻¹) :=
  ⟨isTate_iff_isTateAlgebra.2 TateAlgebraSanity.isTateAlgebra_ratTate,
    TateAlgebraSanity.isTateAlgebra_ratTate_and_isPowerBounded.2⟩

end RestrictedSeries

end Algebra
