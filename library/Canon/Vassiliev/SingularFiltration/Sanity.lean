/-
Tests for `Canon.Vassiliev.SingularFiltration`: the singular knot filtration.
-/
import Canon.Vassiliev.SingularFiltration
import Canon.Lemmas.Vassiliev.SingularFiltration

/-!
# Tests for the singular knot filtration

* The generators: `𝒦_n` contains the alternating sum of the `2 ^ n` knots of every positive
  complete resolution of a singular knot with `n` double points; for one double point this is the
  difference of two knots that differ by a crossing change, such as `1 - T` for the left trefoil
  `T`.
* The properties stated with the definition: `𝒦_0` is the whole algebra of knots, and each term
  contains the next.
* The example: two singular knots with `n` double points and the same chord diagram differ by an
  element of `𝒦_{n+1}`.
* The link with Vassiliev invariants: an additive function on the algebra of knots vanishes on
  `𝒦_{n+1}` exactly when it restricts to a Vassiliev invariant of order at most `n` on knots, and
  every such invariant arises from exactly one such function.
* The first terms: `𝒦_1` consists of the elements whose coefficients add up to zero, so it
  contains no knot and is an ideal; `𝒦_2 = 𝒦_1`; and `T - 1` lies in `𝒦_2` but not in `𝒦_3`.
-/

namespace Vassiliev

namespace SingularFiltrationSanity

open scoped Manifold

open Knot Knot.MarkedSingularLink

variable {A : Type*} [AddCommGroup A] {n : ℕ}

/-! ### Generators -/

/-- The alternating sum of the knots of a positive complete resolution of a singular knot with
`n` double points lies in `𝒦_n`; a knot with `m` negative crossings in place of double points
has the sign `(-1) ^ m`. -/
theorem sum_mem_singularKnotFiltration
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 n}
    {T : (Fin n → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) :
    ∑ ε : Fin n → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      KnotAlgebra.of (T ε).knotType ∈ singularKnotFiltration n := by
  rw [← tautological_eq_sum hT]
  exact tautological_mem_singularKnotFiltration K

/-- For a singular knot with one double point, the knot with the positive crossing minus the knot
with the negative crossing lies in `𝒦_1`. -/
theorem of_sub_of_mem_singularKnotFiltration_one
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1}
    {T : (Fin 1 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) :
    KnotAlgebra.of (T fun _ => true).knotType - KnotAlgebra.of (T fun _ => false).knotType ∈
      singularKnotFiltration 1 := by
  have h := sum_mem_singularKnotFiltration hT
  have e : ∑ ε : Fin 1 → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      KnotAlgebra.of (T ε).knotType =
        KnotAlgebra.of (T fun _ => true).knotType - KnotAlgebra.of (T fun _ => false).knotType :=
    Cube.sum_fin_one fun ε => KnotAlgebra.of (T ε).knotType
  rwa [e] at h

/-- The trivial knot minus the left trefoil, which differ by a crossing change, lies in `𝒦_1`:
it is the value of a singular knot with one double point. -/
theorem one_sub_of_leftTrefoil_mem_singularKnotFiltration_one :
    1 - KnotAlgebra.of leftTrefoil.knotType ∈ singularKnotFiltration 1 := by
  have h := tautological_mem_singularKnotFiltration trefoilCrossingSingular
  rwa [tautological_trefoilCrossingSingular, knotType_unknot, KnotAlgebra.of_unknot] at h

/-! ### The filtration -/

/-- The filtration starts with the whole algebra of knots: `𝒦_0 = ℤ𝒦`. -/
theorem singularKnotFiltration_zero : singularKnotFiltration 0 = ⊤ :=
  Vassiliev.singularKnotFiltration_zero

/-- Every knot type lies in `𝒦_0`. -/
theorem of_mem_singularKnotFiltration_zero (K : KnotType) :
    KnotAlgebra.of K ∈ singularKnotFiltration 0 := by
  rw [Vassiliev.singularKnotFiltration_zero]
  exact Submodule.mem_top

/-- Each term contains the next: `𝒦_{n+1} ⊆ 𝒦_n`. -/
theorem singularKnotFiltration_succ_le (n : ℕ) :
    singularKnotFiltration (n + 1) ≤ singularKnotFiltration n :=
  Vassiliev.singularKnotFiltration_succ_le n

/-- The filtration descends: `𝒦_n ⊆ 𝒦_m` for `m ≤ n`. -/
theorem singularKnotFiltration_le_of_le {m n : ℕ} (h : m ≤ n) :
    singularKnotFiltration n ≤ singularKnotFiltration m :=
  singularKnotFiltration_antitone h

/-- The example: the tautological values of two singular knots with `n` double points and the
same chord diagram differ by an element of `𝒦_{n+1}`. -/
theorem tautological_sub_mem_of_chordDiagram_eq
    {K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 n}
    (h : K.chordDiagram = K'.chordDiagram) :
    tautological K - tautological K' ∈ singularKnotFiltration (n + 1) :=
  tautological_sub_mem_singularKnotFiltration_succ h

/-! ### Vassiliev invariants -/

/-- An additive function on the algebra of knots vanishes on `𝒦_{n+1}` exactly when its
restriction to knots is a Vassiliev invariant of order at most `n`. -/
theorem le_ker_iff_isVassilievOfOrderLE (n : ℕ) (φ : KnotAlgebra →ₗ[ℤ] A) :
    singularKnotFiltration (n + 1) ≤ LinearMap.ker φ ↔
      Link.IsVassilievOfOrderLE n
        fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
          φ (KnotAlgebra.of L.knotType) :=
  singularKnotFiltration_succ_le_ker_iff n φ

/-- Every Vassiliev invariant of knots of order at most `n` with values in an abelian group is the
restriction of exactly one additive function on the algebra of knots that vanishes on
`𝒦_{n+1}`. -/
theorem existsUnique_linearMap_of_isVassilievOfOrderLE
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE n v) :
    ∃! φ : KnotAlgebra →ₗ[ℤ] A, singularKnotFiltration (n + 1) ≤ LinearMap.ker φ ∧
      ∀ L, φ (KnotAlgebra.of L.knotType) = v L := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_of_quot (Quot.lift v fun a b h => hv.1 a b h)
  refine ⟨φ, ⟨(singularKnotFiltration_succ_le_ker_iff n φ).2 ?_, hφ⟩, fun ψ hψ => ?_⟩
  · rw [show (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
      φ (KnotAlgebra.of L.knotType)) = v from funext hφ]
    exact hv
  · refine LinearMap.ext_on KnotAlgebra.span_range_of ?_
    rintro _ ⟨T, rfl⟩
    obtain ⟨L, rfl⟩ := Link.knotType_surjective T
    rw [hψ.2 L, hφ L]

/-! ### The first terms -/

/-- The term `𝒦_1` consists of the elements whose coefficients add up to zero: it is the kernel
of the additive function on the algebra of knots that is one on every knot type. -/
theorem singularKnotFiltration_one_eq_ker (φ : KnotAlgebra →ₗ[ℤ] ℤ)
    (h : ∀ K, φ (KnotAlgebra.of K) = 1) : singularKnotFiltration 1 = LinearMap.ker φ :=
  Vassiliev.singularKnotFiltration_one_eq_ker φ h

/-- No knot type lies in `𝒦_{n+1}`, and in particular `𝒦_1` is not the whole algebra of knots. -/
theorem of_notMem_singularKnotFiltration_succ (n : ℕ) (K : KnotType) :
    KnotAlgebra.of K ∉ singularKnotFiltration (n + 1) :=
  Vassiliev.of_notMem_singularKnotFiltration_succ n K

/-- The first step of the filtration is proper: `𝒦_1 ⊊ 𝒦_0`. -/
theorem singularKnotFiltration_one_lt_zero :
    singularKnotFiltration 1 < singularKnotFiltration 0 := by
  refine lt_of_le_of_ne (Vassiliev.singularKnotFiltration_succ_le 0) fun h => ?_
  exact Vassiliev.of_notMem_singularKnotFiltration_succ 0 KnotType.unknot
    (h ▸ of_mem_singularKnotFiltration_zero _)

/-- The term `𝒦_1` is an ideal of the algebra of knots. -/
theorem mul_mem_singularKnotFiltration_one (x : KnotAlgebra) {y : KnotAlgebra}
    (hy : y ∈ singularKnotFiltration 1) : x * y ∈ singularKnotFiltration 1 := by
  have h : ∀ K, (MonoidAlgebra.lift ℤ ℤ KnotMonoid 1).toLinearMap (KnotAlgebra.of K) = 1 :=
    fun K => MonoidAlgebra.lift_of _ _
  rw [Vassiliev.singularKnotFiltration_one_eq_ker _ h, LinearMap.mem_ker] at hy ⊢
  rw [AlgHom.toLinearMap_apply] at hy ⊢
  rw [map_mul, hy, mul_zero]

/-- The second step is not proper: `𝒦_2 = 𝒦_1`. -/
theorem singularKnotFiltration_two_eq_one :
    singularKnotFiltration 2 = singularKnotFiltration 1 :=
  singularKnotFiltration_one_eq_two.symm

/-- The left trefoil minus the trivial knot lies in `𝒦_2`, being the value of a singular knot with
two double points, and does not lie in `𝒦_3`. -/
theorem of_leftTrefoil_sub_one_mem_two_and_notMem_three :
    KnotAlgebra.of leftTrefoil.knotType - 1 ∈ singularKnotFiltration 2 ∧
      KnotAlgebra.of leftTrefoil.knotType - 1 ∉ singularKnotFiltration 3 := by
  have h2 := of_leftTrefoil_sub_of_unknot_mem_singularKnotFiltration_two
  have h3 := of_leftTrefoil_sub_of_unknot_notMem_singularKnotFiltration_three
  rw [knotType_unknot, KnotAlgebra.of_unknot] at h2 h3
  exact ⟨h2, h3⟩

/-- The third step is proper: `𝒦_3 ⊊ 𝒦_2`. -/
theorem singularKnotFiltration_three_lt_two :
    singularKnotFiltration 3 < singularKnotFiltration 2 := by
  refine lt_of_le_of_ne (Vassiliev.singularKnotFiltration_succ_le 2) fun h => ?_
  exact of_leftTrefoil_sub_one_mem_two_and_notMem_three.2
    (h ▸ of_leftTrefoil_sub_one_mem_two_and_notMem_three.1)

end SingularFiltrationSanity

end Vassiliev
