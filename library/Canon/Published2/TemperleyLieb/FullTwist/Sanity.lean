/-
The full twist of a few strands, its eigenvalue on the Jones–Wenzl idempotents, and its centrality.
-/
import Canon.Lemmas.BraidGroup.TorusBraid
import Canon.Published2.TemperleyLieb.Crossing.Sanity
import Canon.Published2.TemperleyLieb.FullTwist
import Canon.TemperleyLieb.JonesWenzl

/-!
# Tests of the full twist in the Temperley–Lieb algebra
-/

namespace Published2.TemperleyLieb.FullTwistSanity

open TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] (A : kˣ) {n : ℕ}

/-- The full twist of one strand is the factor `-A³`. -/
theorem fullTwist_one : fullTwist A 1 = (-(A : k) ^ 3) • (1 : TL k (bracketLoop A) 1) := by
  simp [fullTwist]

private theorem fullTwist_mul_of_crossing_mul {x : TL k (bracketLoop A) n} {c : k}
    (h : ∀ i hi, crossing A i hi * x = c • x) :
    fullTwist A n * x = ((-(A : k) ^ 3) ^ n * (c ^ (n - 1)) ^ n) • x := by
  have h1 (l : List (Fin (n - 1))) :
      (l.map fun i : Fin (n - 1) => crossing A i (Nat.add_lt_of_lt_sub i.2)).prod * x =
        c ^ l.length • x := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm, h, smul_smul,
        List.length_cons, pow_succ]
  have h2 (y : TL k (bracketLoop A) n) (b : k) (hy : y * x = b • x) (m : ℕ) :
      y ^ m * x = b ^ m • x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, hy, mul_smul_comm, ih, smul_smul, pow_succ']
  rw [fullTwist, smul_mul_assoc, h2 _ _ (h1 _), List.length_finRange, smul_smul]

/-- The full twist of two strands is absorbed by an arc: a band that ends in an arc can be
untwisted. -/
theorem fullTwist_two_mul_gen : fullTwist A 2 * TL.gen k (bracketLoop A) 0 (by decide) =
    TL.gen k (bracketLoop A) 0 (by decide) := by
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  have h := fullTwist_mul_of_crossing_mul A (n := 2) (x := TL.gen k (bracketLoop A) 0 (by decide))
    fun i hi => by
      obtain rfl : i = 0 := by omega
      exact TemperleyLiebCrossingSanity.crossing_mul_gen A 0 hi
  have h2 : (-(A : k) ^ 3) ^ 2 * ((-((A⁻¹ : kˣ) : k) ^ 3) ^ (2 - 1)) ^ 2 =
      ((A : k) * ((A⁻¹ : kˣ) : k)) ^ 6 := by ring
  rw [h, h2, hA, one_pow, one_smul]

/-- The full twist acts on a Jones–Wenzl idempotent by `(-1) ^ n A ^ (n (n + 2))`. -/
theorem fullTwist_mul_jonesWenzl {f : TL k (bracketLoop A) n} (hf : IsJonesWenzlIdempotent f) :
    fullTwist A n * f = ((-1) ^ n * (A : k) ^ (n * (n + 2))) • f := by
  rw [fullTwist_mul_of_crossing_mul A (c := (A : k)) fun i hi => by
    rw [TemperleyLiebCrossingSanity.crossing_eq, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
      (hf.2.2 i hi).1, smul_zero, add_zero]]
  congr 1
  rw [← neg_one_mul, mul_pow, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
  congr 2
  rcases n with _ | n
  · rfl
  · rw [Nat.add_sub_cancel]
    ring

/-- Without the framing, the full twist is the image of the torus braid with `n` strands and `n`
twists under the homomorphism from the braid group that sends the generators to the crossings. -/
theorem exists_hom_torusBraid (n : ℕ) : ∃ ψ : BraidGroup n →* TL k (bracketLoop A) n,
    (∀ i : Fin (n - 1), ψ (BraidGroup.sigma i) = crossing A i (Nat.add_lt_of_lt_sub i.2)) ∧
      fullTwist A n = (-(A : k) ^ 3) ^ n • ψ (BraidGroup.torusBraid n n) := by
  obtain ⟨φ, -, h⟩ := TemperleyLiebCrossingSanity.exists_braidRep_eq_crossing A n
  refine ⟨φ.toMulEquiv.toMonoidHom.comp
    ((Units.coeHom (_root_.TemperleyLieb k (bracketLoop A) n)).comp
      (_root_.TemperleyLieb.braidRep n A)), h, ?_⟩
  rw [fullTwist, BraidGroup.torusBraid, zpow_natCast, map_pow, map_list_prod, List.map_map]
  congr 4
  funext i
  exact (h i).symm

/-- The full twist is central. -/
theorem fullTwist_comm (x : TL k (bracketLoop A) n) : Commute (fullTwist A n) x := by
  obtain ⟨φ, h, -⟩ := TemperleyLiebCrossingSanity.exists_braidRep_eq_crossing A n
  obtain ⟨ψ, hψ, hF⟩ := exists_hom_torusBraid A n
  obtain ⟨y, rfl⟩ := φ.surjective x
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k
    (_root_.TemperleyLieb.Rel k (bracketLoop A) n) y
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgEquiv.commutes]
    exact (Algebra.commutes r _).symm
  | add a b ha hb =>
    rw [map_add, map_add]
    exact ha.add_right hb
  | mul a b ha hb =>
    rw [map_mul, map_mul]
    exact ha.mul_right hb
  | grade1 i =>
    have h1 : φ (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k i)) =
        TL.gen k (bracketLoop A) i (Nat.add_lt_of_lt_sub i.2) := h i
    have h2 : Commute (ψ (BraidGroup.torusBraid n n)) (ψ (BraidGroup.sigma i)) :=
      .map (Subgroup.mem_center_iff.1 (by
        simpa using BraidGroup.torusBraid_mul_mem_center n 1) (BraidGroup.sigma i)).symm ψ
    rw [h1, EncircleSanity.gen_eq_bracketCrossing, hF]
    rw [hψ] at h2
    exact (((h2.smul_right _).sub_right ((Commute.one_right _).smul_right _))).smul_left _

end Published2.TemperleyLieb.FullTwistSanity
