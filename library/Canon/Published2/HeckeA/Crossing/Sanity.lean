import Canon.Braid.Torus
import Canon.Hecke.BraidHom
import Canon.Hecke.Tower
import Canon.Homfly.SkeinHecke
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Braid.Torus
import Canon.Published2.HeckeA.Crossing
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the crossings in the Hecke algebra

Crossing: the framed skein relation and the braid relations; the values `x s` and `-x s⁻¹` in the
two one-dimensional representations; for `x = s` it is the generator `T i`, and for `x = 1` it is
not.

Homomorphism: the standard isomorphism from the skein algebra of braids takes the class of a braid
to its image; dividing the generators by `s` takes it to the library's homomorphism into the Hecke
algebra with `T ^ 2 = (s - s⁻¹) T + 1`; the inverse crossing is not the value.

Full twist: it is central, it is the image of the torus braid with `n` twists, on two strands it is
`x² (1 + (1 - s⁻²) T)`, and it acts by `(x s) ^ (n (n - 1))` in the trivial representation.
-/

namespace Published2.HeckeACrossingSanity

open Published2.HeckeA

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The one-dimensional representation of the Hecke algebra in which every generator is a given root
`t` of the quadratic relation. -/
def character (s : Rˣ) (n : ℕ) (t : R) (ht : t * t = ((s : R) ^ 2 - 1) * t + (s : R) ^ 2) :
    HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n →ₐ[R] R :=
  HeckeAlgebraB.lift _ _ (fun _ => t) (fun _ => by simpa using ht) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)

/-- The trivial representation, in which the generators are `q = s ^ 2`. -/
def trivialRep (s : Rˣ) (n : ℕ) : HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n →ₐ[R] R :=
  character s n ((s : R) ^ 2) (by ring)

/-- The sign representation, in which the generators are `-1`. -/
def signRep (s : Rˣ) (n : ℕ) : HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n →ₐ[R] R :=
  character s n (-1) (by ring)

/-- In the trivial representation a generator is `s ^ 2`. -/
theorem trivialRep_T (s : Rˣ) (i : Fin (n - 1)) :
    trivialRep s n (HeckeAlgebraB.T _ _ i) = (s : R) ^ 2 := by
  rw [trivialRep, character, HeckeAlgebraB.lift_T]

/-- In the trivial representation a crossing is `x s`. -/
theorem trivialRep_crossing (s x : Rˣ) (i : Fin (n - 1)) :
    trivialRep s n (crossing s x i) = x * s := by
  rw [crossing, map_smul, trivialRep_T, smul_eq_mul, sq, mul_assoc, Units.inv_mul_cancel_left]

/-- In the sign representation a crossing is `-x s⁻¹`. -/
theorem signRep_crossing (s x : Rˣ) (i : Fin (n - 1)) :
    signRep s n (crossing s x i) = -(x * ↑s⁻¹) := by
  rw [crossing, map_smul, signRep, character, HeckeAlgebraB.lift_T, smul_eq_mul, mul_neg_one]

/-- The framed skein relation `x⁻¹ σ - x σ⁻¹ = s - s⁻¹`. -/
theorem skein_relation (s x : Rˣ) (i : Fin (n - 1)) :
    (↑x⁻¹ : R) • (crossing s x i : HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n) -
      (x : R) • ↑(crossing s x i)⁻¹ = algebraMap R _ ((s : R) - ↑s⁻¹) := by
  change (↑x⁻¹ : R) • (x * ↑s⁻¹ : R) • _ - (x : R) • (↑x⁻¹ : R) • (_ - _) = _
  rw [smul_smul, smul_smul, Units.mul_inv, Units.inv_mul_cancel_left, one_smul, sub_sub_cancel,
    Algebra.algebraMap_eq_smul_one]

/-- For the framing parameter `s` the crossing is the generator `T i`. -/
theorem crossing_self (s : Rˣ) (i : Fin (n - 1)) :
    (crossing s s i : HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n) =
      HeckeAlgebraB.T _ _ i := by
  change (s * ↑s⁻¹ : R) • _ = _
  rw [Units.mul_inv, one_smul]

/-- The normalised generator is not the generator: for `s = 2` on two strands they differ. -/
theorem crossing_one_ne (u : ℚˣ) (hu : (u : ℚ) = 2) :
    (crossing u 1 (0 : Fin (2 - 1)) : HeckeAlgebraB ℚ ((u : ℚ) ^ 2 - 1) ((u : ℚ) ^ 2) 2) ≠
      HeckeAlgebraB.T _ _ 0 := by
  intro h
  have h' := congrArg (trivialRep u 2) h
  rw [trivialRep_crossing, trivialRep_T, hu] at h'
  norm_num at h'

/-- The generators of the braid group go to the crossings. -/
theorem crossingHom_σ (s x : Rˣ) (i : Fin (n - 1)) :
    crossingHom s x n (Braid.BraidGroup.σ i) = crossing s x i :=
  Braid.BraidGroup.lift_σ ..

/-- The standard isomorphism from the skein algebra of braids onto the Hecke algebra sends the class
of a braid to its image under the homomorphism. -/
theorem standardIso_ofBraid {K : Type*} [Field K] (s t : Kˣ)
    (φ : Homfly.SkeinAlgebra K t ((s : K) - (s : K)⁻¹) n ≃ₐ[K]
      HeckeAlgebraB K ((s : K) ^ 2 - 1) ((s : K) ^ 2) n)
    (hφ : Homfly.IsStandardIso (t : K) (s : K) φ) (β : Braid.BraidGroup n) :
    φ (Homfly.SkeinAlgebra.ofBraid _ _ β) = crossingHom s t⁻¹ n β := by
  have h : (((φ : _ →* HeckeAlgebraB K ((s : K) ^ 2 - 1) ((s : K) ^ 2) n).comp
      (Homfly.SkeinAlgebra.ofBraid (t : K) ((s : K) - (s : K)⁻¹))).toHomUnits) =
        crossingHom s t⁻¹ n := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    rw [crossingHom_σ]
    simpa [crossing] using hφ.2.2 i
  exact congrArg Units.val (DFunLike.congr_fun h β)

/-- The change of normalisation from `T ^ 2 = (s ^ 2 - 1) T + s ^ 2` to `T ^ 2 = (s - s⁻¹) T + 1`:
it sends each generator to `s` times the generator. -/
def rescale (s : Rˣ) (n : ℕ) : HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n →ₐ[R]
    HeckeAlgebraB R ((s : R) - ↑s⁻¹) 1 n :=
  HeckeAlgebraB.lift _ _ (fun i => (s : R) • HeckeAlgebraB.T _ _ i)
    (fun i => by
      have h : (s : R) * s * (s - ↑s⁻¹) = (s ^ 2 - 1) * s := by
        rw [mul_sub, mul_assoc (s : R) s ↑s⁻¹, Units.mul_inv]
        ring
      rw [smul_mul_smul_comm, HeckeAlgebraB.T_mul_self, smul_add, smul_smul, h, map_one, ← sq,
        smul_smul, Algebra.algebraMap_eq_smul_one])
    (fun i j h => by simp only [smul_mul_smul_comm, HeckeAlgebraB.T_braid _ _ i j h])
    (fun i j h => by simp only [smul_mul_smul_comm, HeckeAlgebraB.T_comm _ _ i j h])

/-- After the change of normalisation the homomorphism with `x = 1` is the library's homomorphism
from the braid group to the Hecke algebra with `T ^ 2 = (s - s⁻¹) T + 1`. -/
theorem rescale_crossingHom [Invertible (1 : R)] (s : Rˣ) (β : Braid.BraidGroup n) :
    rescale s n (crossingHom s 1 n β) = HeckeAlgebraB.braidHom ((s : R) - ↑s⁻¹) 1 n β := by
  have h : (Units.map (rescale s n : _ →* HeckeAlgebraB R ((s : R) - ↑s⁻¹) 1 n)).comp
      (crossingHom s 1 n) = HeckeAlgebraB.braidUnitHom ((s : R) - ↑s⁻¹) 1 n := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    rw [MonoidHom.comp_apply, crossingHom_σ, HeckeAlgebraB.braidUnitHom, Braid.BraidGroup.lift_σ]
    change rescale s n ((↑(1 : Rˣ) * ↑s⁻¹ : R) • HeckeAlgebraB.T _ _ i) = HeckeAlgebraB.T _ _ i
    rw [map_smul, rescale, HeckeAlgebraB.lift_T, smul_smul, Units.val_one, one_mul, Units.inv_mul,
      one_smul]
  exact congrArg Units.val (DFunLike.congr_fun h β)

/-- In the trivial representation the image of a braid is `x s` to the exponent sum of the braid. -/
theorem trivialRep_crossingHom (s x : Rˣ) (β : Braid.BraidGroup n) :
    trivialRep s n (crossingHom s x n β) =
      ↑((x * s) ^ (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β))) := by
  have h : (Units.map (trivialRep s n : _ →* R)).comp (crossingHom s x n) =
      (zpowersHom Rˣ (x * s)).comp (Braid.BraidGroup.exponentSum n) := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    rw [MonoidHom.comp_apply, crossingHom_σ, MonoidHom.comp_apply, Braid.BraidGroup.exponentSum_σ]
    simpa using trivialRep_crossing s x i
  exact congrArg Units.val (DFunLike.congr_fun h β)

/-- The full twist is central. -/
theorem fullTwist_comm (s x : Rˣ) (y : HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n) :
    ↑(fullTwist s x n) * y = y * ↑(fullTwist s x n) := by
  induction y using HeckeAlgebraB.induction_on with
  | scalar r => exact (Algebra.commutes r _).symm
  | add y z hy hz => rw [mul_add, add_mul, hy, hz]
  | mul y z hy hz => rw [← mul_assoc, hy, mul_assoc, hz, mul_assoc]
  | gen i =>
    have h : fullTwist s x n * crossing s x i = crossing s x i * fullTwist s x n := by
      rw [← crossingHom_σ, fullTwist, ← map_mul, ← map_mul,
        Subgroup.mem_center_iff.1 (Braid.garside_sq_mem_center n)]
    have h' := congrArg (fun u => (↑(s * x⁻¹) : R) • u.val) h
    have hsx : (s * ↑x⁻¹ * (x * ↑s⁻¹) : R) = 1 := by
      rw [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv]
    simpa only [Units.val_mul, crossing, mul_smul_comm, smul_mul_assoc, smul_smul, hsx,
      one_smul] using h'

/-- The full twist is the image of the torus braid with `n` twists. -/
theorem fullTwist_eq_torusBraid (s x : Rˣ) (n : ℕ) :
    fullTwist s x n = crossingHom s x n (Braid.torusBraid n n) := by
  rw [fullTwist, Braid.torusBraid_self]

/-- On two strands the full twist is `x² (1 + (1 - s⁻²) T)`. -/
theorem fullTwist_two (s x : Rˣ) :
    (fullTwist s x 2 : HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) 2) =
      (x : R) ^ 2 • (1 + (1 - (↑s⁻¹ : R) ^ 2) • HeckeAlgebraB.T _ _ 0) := by
  have hg : crossingHom s x 2 (Braid.garside 2) = crossing s x 0 := crossingHom_σ s x 0
  have h : (↑s⁻¹ : R) ^ 2 * (s : R) ^ 2 = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
  have h1 : (x * ↑s⁻¹ * (x * ↑s⁻¹) : R) * ((s : R) ^ 2 - 1) =
      (x : R) ^ 2 * (1 - (↑s⁻¹ : R) ^ 2) := by
    linear_combination (x : R) ^ 2 * h
  have h2 : (x * ↑s⁻¹ * (x * ↑s⁻¹) : R) * (s : R) ^ 2 = (x : R) ^ 2 := by
    linear_combination (x : R) ^ 2 * h
  rw [fullTwist, map_pow, hg, sq (crossing s x 0), Units.val_mul]
  change (x * ↑s⁻¹ : R) • HeckeAlgebraB.T _ _ 0 * (x * ↑s⁻¹ : R) • HeckeAlgebraB.T _ _ 0 = _
  rw [smul_mul_smul_comm, HeckeAlgebraB.T_mul_self, Algebra.algebraMap_eq_smul_one, smul_add,
    smul_add, smul_smul, smul_smul, smul_smul, h1, h2, add_comm]

/-- In the trivial representation the full twist is `(x s) ^ (n (n - 1))`. -/
theorem trivialRep_fullTwist (s x : Rˣ) (n : ℕ) :
    trivialRep s n (fullTwist s x n) = (x * s : R) ^ (n * (n - 1)) := by
  have h : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rw [fullTwist, trivialRep_crossingHom, map_pow, toAdd_pow, Braid.toAdd_exponentSum_garside,
    nsmul_eq_mul, ← Nat.cast_mul, h, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mul]

end Published2.HeckeACrossingSanity
