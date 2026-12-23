import Canon.Skein.Braid.Representation
import Canon.Skein.Braid.Representation.Widening.ExampleCellModule
import Canon.Lemmas.TemperleyLieb.Models
import Canon.Lemmas.TemperleyLieb.VertexModel
import Canon.Lemmas.BraidGroup.SigmaWord
import Canon.Lemmas.Coxeter.ArtinTits

/-!
# Tests for the Temperley–Lieb representation of the braid group and its standard modules

* Values of `TemperleyLieb.braidRep`: the images of `σ_i` and `σ_i⁻¹`, the skein relation between
  them, the quadratic relation with eigenvalues `A` and `-A⁻³`, the images under the characters
  `e_j ↦ 0` (giving `A ^ (exponent sum)`) and `e_1 ↦ δ` on two strands, and the reduced Burau
  matrices on three strands.
* Examples: the representation is faithful on two strands when `A` is not a root of unity, its
  image on three strands is not commutative, and it is not faithful when `A ^ 2 = 1`.
* Values of `TemperleyLieb.standardRep`: the modules with no cup (rank one, `σ_i ↦ A`), with one
  cup on two and three strands (free of ranks one and two, with the matrices of `σ_1`, `σ_2` in
  the basis: `standardRep_two_one_free`, `standardRep_three_one_burau`), with two cups on four
  strands (free of rank two, with the matrices of `σ_1`, `σ_2`, `σ_3`: `standardRep_four_two`),
  and the zero modules outside the range `2k ≤ n`.
* The relation that a turn at the bottom is zero: the module with one cup on four strands (free of
  rank three, with the matrices of the three generators: `standardRep_four_one`), the modules
  `V^6_2`, `V^5_1`, and in every degree the class of the identity, which is not zero and on which
  `σ_{2k+1}` acts by `A` (`standardRep_turn_at_bottom`).
-/

namespace BraidRepresentationSanity

open TemperleyLieb TemperleyLieb.Model

variable {R : Type} [CommRing R] (A : Rˣ)

/-- The Temperley–Lieb representation sends the generator `σ_i` to `A + A⁻¹ e_i`. -/
theorem braidRep_sigma (n : ℕ) (i : Fin (n - 1)) :
    (braidRep n A (BraidGroup.sigma i)).val =
      (A : R) • 1 + ((A⁻¹ : Rˣ) : R) • e R _ n i := by
  have hg : braidRep n A (BraidGroup.sigma i) = braidGenerator n A i := PresentedGroup.toGroup.of _
  rw [hg]
  rfl

/-- The Temperley–Lieb representation sends `σ_i⁻¹` to `A⁻¹ + A e_i`. -/
theorem braidRep_sigma_inv (n : ℕ) (i : Fin (n - 1)) :
    (braidRep n A (BraidGroup.sigma i)⁻¹).val =
      ((A⁻¹ : Rˣ) : R) • 1 + (A : R) • e R _ n i := by
  have hg : braidRep n A (BraidGroup.sigma i) = braidGenerator n A i := PresentedGroup.toGroup.of _
  rw [map_inv, hg]
  rfl

/-- The Kauffman skein relation `A σ_i - A⁻¹ σ_i⁻¹ = (A² - A⁻²) · 1` holds in the image. -/
theorem braidRep_skein (n : ℕ) (i : Fin (n - 1)) :
    (A : R) • (braidRep n A (BraidGroup.sigma i)).val -
      ((A⁻¹ : Rˣ) : R) • (braidRep n A (BraidGroup.sigma i)⁻¹).val =
      ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • 1 := by
  rw [braidRep_sigma, braidRep_sigma_inv]
  module

/-- The image of `σ_i` satisfies the quadratic relation `(σ_i - A)(σ_i + A⁻³) = 0`: its
eigenvalues are `A` and `-A⁻³`. -/
theorem braidRep_quadratic (n : ℕ) (i : Fin (n - 1)) :
    ((braidRep n A (BraidGroup.sigma i)).val -
        (A : R) • 1) *
      ((braidRep n A (BraidGroup.sigma i)).val +
        ((A⁻¹ : Rˣ) : R) ^ 3 • 1) = 0 := by
  have hE := e_mul_self (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n i
  rw [braidRep_sigma, add_sub_cancel_left]
  simp only [mul_add, smul_mul_smul_comm, mul_one, hE]
  linear_combination (norm := module)
    (-(((A⁻¹ : Rˣ) : R) * (A : R)) * A.inv_mul) •
      e R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n i

/-- Under the character `e_j ↦ 0` the image of `σ_i` is `A`. -/
theorem zeroChar_braidRep_sigma (n : ℕ) (i : Fin (n - 1)) :
    zeroChar _ n (braidRep n A (BraidGroup.sigma i)).val = A := by
  rw [braidRep_sigma, map_add, map_smul, map_smul, zeroChar_e, map_one, smul_zero, add_zero,
    smul_eq_mul, mul_one]

/-- On two strands, under the character `e_1 ↦ δ` the image of `σ_1` is `-A⁻³`, the factor by
which a kink changes the Kauffman bracket. -/
theorem loopChar_braidRep_sigma :
    loopChar _ (braidRep 2 A (BraidGroup.sigma 0)).val = -((A⁻¹ : Rˣ) : R) ^ 3 := by
  rw [braidRep_sigma, map_add, map_smul, map_smul, loopChar_e, map_one, smul_eq_mul, mul_one,
    smul_eq_mul]
  linear_combination (-(A : R)) * A.mul_inv

/-- The character `e_j ↦ 0` turns the Temperley–Lieb representation into `β ↦ A ^ (exponent sum
of β)`: in particular the representation is not trivial unless `A = 1`. -/
theorem zeroChar_braidRep (n : ℕ) (β : BraidGroup n) :
    Units.map (zeroChar (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n).toMonoidHom (braidRep n A β) =
      A ^ (BraidGroup.SigmaWord.exponentSum n β).toAdd := by
  have h : (Units.map
      (zeroChar (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n).toMonoidHom).comp (braidRep n A) =
      (zpowersHom Rˣ A).comp (BraidGroup.SigmaWord.exponentSum n) := by
    refine CoxeterMatrix.BraidGroup.hom_ext fun i => Units.ext ?_
    have hs : BraidGroup.SigmaWord.exponentSum n (BraidGroup.sigma i) =
        Multiplicative.ofAdd 1 := BraidGroup.SigmaWord.exponentSum_sigma i
    show zeroChar (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n
        (braidRep n A (BraidGroup.sigma i)).val =
      ((zpowersHom Rˣ A (BraidGroup.SigmaWord.exponentSum n (BraidGroup.sigma i)) : Rˣ) : R)
    rw [hs]
    simpa using zeroChar_braidRep_sigma A n i
  simpa using DFunLike.congr_fun h β

/-- Every braid on two strands is a power of `σ_1`. -/
theorem exists_zpow_eq_of_two (β : BraidGroup 2) :
    ∃ k : ℤ, BraidGroup.sigma (0 : Fin 1) ^ k = β := by
  have h : β ∈ Subgroup.closure (Set.range (CoxeterMatrix.A (2 - 1)).braidGenerator) := by
    rw [CoxeterMatrix.closure_range_braidGenerator]; trivial
  have h2 : Set.range (CoxeterMatrix.A (2 - 1)).braidGenerator =
      {BraidGroup.sigma (0 : Fin 1)} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rw [hi]; rfl
    · rintro rfl
      exact ⟨0, rfl⟩
  rw [h2, ← Subgroup.zpowers_eq_closure] at h
  exact Subgroup.mem_zpowers_iff.1 h

/-- The source's example: on two strands the Temperley–Lieb representation is faithful as soon
as `A` is not a root of unity. -/
theorem braidRep_two_injective (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) :
    Function.Injective (braidRep 2 A) := by
  refine (injective_iff_map_eq_one _).2 fun β hβ => ?_
  obtain ⟨k, rfl⟩ := exists_zpow_eq_of_two β
  have h := zeroChar_braidRep A 2 (BraidGroup.sigma (0 : Fin 1) ^ k)
  rw [hβ, map_one, BraidGroup.SigmaWord.toAdd_exponentSum_sigma_zpow] at h
  rw [hA k h.symm, zpow_zero]

/-- When `A ^ 2 = 1` (loop value `-2`) the representation is not faithful: it kills `σ_i ^ 2`,
which is not the trivial braid. -/
theorem braidRep_sigma_sq_of_sq_eq_one (hA : A ^ 2 = 1) (n : ℕ) (i : Fin (n - 1)) :
    braidRep n A (BraidGroup.sigma i ^ 2) = 1 ∧ BraidGroup.sigma i ^ 2 ≠ (1 : BraidGroup n) := by
  constructor
  · refine Units.ext ?_
    have hE := e_mul_self (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n i
    have h1 : (A : R) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hA, Units.val_one]
    have h3 : ((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, inv_pow, hA, inv_one, Units.val_one]
    have h2 : ∀ x : TemperleyLieb R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n, x ^ 2 = x * x :=
      fun x => sq x
    rw [map_pow, Units.val_pow_eq_pow_val, braidRep_sigma, h2, Units.val_one]
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hE]
    linear_combination (norm := module)
      h1 • (1 : TemperleyLieb R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n) +
      ((2 - ((A : R) * ((A⁻¹ : Rˣ) : R) + 1)) * A.mul_inv -
        (((A⁻¹ : Rˣ) : R) ^ 2 + 1) * h3) • e R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n i
  · intro h
    have h2 := congrArg (fun β => (BraidGroup.SigmaWord.exponentSum n β).toAdd) h
    simp only [BraidGroup.SigmaWord.toAdd_exponentSum_sigma_pow] at h2
    simp at h2

/-- On three strands the matrix model `e_1 ↦ [[δ, 1], [0, 0]]`, `e_2 ↦ [[0, 0], [1, δ]]` turns the
Temperley–Lieb representation into the reduced Burau matrices
`σ_1 ↦ [[-A⁻³, A⁻¹], [0, A]]`, `σ_2 ↦ [[A, 0], [A⁻¹, -A⁻³]]`. -/
theorem planar_braidRep_sigma :
    planar _ (braidRep 3 A (BraidGroup.sigma ⟨0, by norm_num⟩)).val =
      !![-((A⁻¹ : Rˣ) : R) ^ 3, ((A⁻¹ : Rˣ) : R); 0, (A : R)] ∧
    planar _ (braidRep 3 A (BraidGroup.sigma ⟨1, by norm_num⟩)).val =
      !![(A : R), 0; ((A⁻¹ : Rˣ) : R), -((A⁻¹ : Rˣ) : R) ^ 3] := by
  have hA : (A : R) + ((A⁻¹ : Rˣ) : R) * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) =
      -((A⁻¹ : Rˣ) : R) ^ 3 := by
    linear_combination (-(A : R)) * A.mul_inv
  constructor
  · rw [braidRep_sigma, map_add, map_smul, map_smul, map_one, planar_e_zero, ← hA]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  · rw [braidRep_sigma, map_add, map_smul, map_smul, map_one, planar_e_one, ← hA]
    ext a b
    fin_cases a <;> fin_cases b <;> simp

/-- The unit `2` of `ℚ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- On three strands the image of the Temperley–Lieb representation is not commutative: over `ℚ`
at `A = 2` the images of `σ_1` and `σ_2` do not commute. -/
theorem braidRep_three_not_commute :
    braidRep 3 two (BraidGroup.sigma ⟨0, by norm_num⟩) *
        braidRep 3 two (BraidGroup.sigma ⟨1, by norm_num⟩) ≠
      braidRep 3 two (BraidGroup.sigma ⟨1, by norm_num⟩) *
        braidRep 3 two (BraidGroup.sigma ⟨0, by norm_num⟩) := by
  intro h
  obtain ⟨h0, h1⟩ := planar_braidRep_sigma two
  have hm := congrArg (fun u : (TemperleyLieb ℚ (-(two : ℚ) ^ 2 - ((two⁻¹ : ℚˣ) : ℚ) ^ 2) 3)ˣ =>
    planar (-(two : ℚ) ^ 2 - ((two⁻¹ : ℚˣ) : ℚ) ^ 2)
      (u : TemperleyLieb ℚ (-(two : ℚ) ^ 2 - ((two⁻¹ : ℚˣ) : ℚ) ^ 2) 3)) h
  simp only [Units.val_mul, map_mul] at hm
  rw [h0, h1] at hm
  have h00 := congrFun (congrFun hm 0) 0
  have h2 : (two : ℚ) = 2 := rfl
  have h2' : ((two⁻¹ : ℚˣ) : ℚ) = 2⁻¹ := rfl
  simp [Matrix.mul_apply, Fin.sum_univ_two, h2, h2'] at h00
  norm_num at h00

/-- The source's setting: over `ℂ`, for `A ≠ 0` and `τ = -A² - A⁻²`, the representation takes
values in the units of `TL_n(τ)` and sends `σ_i` to `A + A⁻¹ e_i`. -/
theorem braidRep_complex (n : ℕ) (A : ℂ) (hA : A ≠ 0) (i : Fin (n - 1)) :
    Units.val (α := TemperleyLieb ℂ (-A ^ 2 - A⁻¹ ^ 2) n)
        (braidRep n (Units.mk0 A hA) (BraidGroup.sigma i)) =
      A • 1 + A⁻¹ • e ℂ (-A ^ 2 - A⁻¹ ^ 2) n i :=
  braidRep_sigma (Units.mk0 A hA) n i

section StandardModule

variable (δ : R) (n : ℕ)

/-- `f_0 = 1`: no cups. -/
theorem cupCap_zero : cupCap R δ n 0 = 1 := by
  rw [cupCap, dif_pos (by omega), List.ofFn_zero, List.prod_nil]

/-- The two-sided ideal generated by `f_1`, as the left ideal spanned by the elements `f_1 y`. -/
def cupIdeal : Submodule (TemperleyLieb R δ n) (TemperleyLieb R δ n) :=
  Submodule.span _ (Set.range fun y => cupCap R δ n 1 * y)

/-- The ideal spanned by the elements `f_1 y` is closed under right multiplication. -/
theorem mul_mem_cupIdeal {x : TemperleyLieb R δ n} (hx : x ∈ cupIdeal δ n)
    (b : TemperleyLieb R δ n) : x * b ∈ cupIdeal δ n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    rw [mul_assoc]
    exact Submodule.subset_span ⟨y * b, rfl⟩
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [add_mul]; exact Submodule.add_mem _ hu hv
  | smul a u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hu

/-- The module `V^n_n` is the quotient of `TL_n` by the two-sided ideal generated by `e_1`. -/
theorem mem_standardIdeal_zero (x : TemperleyLieb R δ n) :
    x ∈ standardIdeal R δ n 0 ↔ x ∈ cupIdeal δ n := by
  rw [standardIdeal, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, cupCap_zero,
    smul_eq_mul, mul_one]
  rfl

/-- Every generator `e_i` lies in the two-sided ideal generated by `e_1`. -/
theorem e_mem_cupIdeal (i : Fin (n - 1)) : e R δ n i ∈ cupIdeal δ n := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
    have h := BraidRepresentationCellExample.cupCap_one (R := R) (δ := δ) (n := n) (by omega)
    exact Submodule.subset_span ⟨1, by show cupCap R δ n 1 * 1 = _; rw [mul_one, h]⟩
  | succ k ih =>
    have hk' : k < n - 1 := by omega
    rw [← e_mul_e_mul_e δ n ⟨k + 1, hk⟩ ⟨k, hk'⟩ (Or.inr rfl)]
    exact mul_mem_cupIdeal δ n (Submodule.smul_mem _ _ (ih hk')) _

/-- The character `e_i ↦ 0` vanishes on the two-sided ideal generated by `f_1`. -/
theorem zeroChar_eq_zero_of_mem_cupIdeal {x : TemperleyLieb R δ n} (hx : x ∈ cupIdeal δ n) :
    zeroChar δ n x = 0 := by
  have hc : zeroChar δ n (cupCap R δ n 1) = 0 := by
    rw [cupCap]
    split_ifs with h
    · rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, map_mul,
        zeroChar_e, zero_mul]
    · exact map_zero _
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    rw [map_mul, hc, zero_mul]
  | zero => exact map_zero _
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul a u _ hu => rw [smul_eq_mul, map_mul, hu, mul_zero]

/-- Modulo the two-sided ideal generated by `e_1`, every element of `TL_n` is the scalar given by
the character `e_i ↦ 0`. -/
theorem sub_zeroChar_mem_cupIdeal (x : TemperleyLieb R δ n) :
    x - zeroChar δ n x • 1 ∈ cupIdeal δ n := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R δ n) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, sub_self]
    exact Submodule.zero_mem _
  | grade1 i =>
    have h : RingQuot.mkAlgHom R (Rel R δ n) (FreeAlgebra.ι R i) = e R δ n i := rfl
    rw [h, zeroChar_e, zero_smul, sub_zero]
    exact e_mem_cupIdeal δ n i
  | mul a b ha hb =>
    set x := RingQuot.mkAlgHom R (Rel R δ n) a
    set y := RingQuot.mkAlgHom R (Rel R δ n) b
    have h : x * y - zeroChar δ n (x * y) • 1 =
        (x - zeroChar δ n x • 1) * y + (zeroChar δ n x • (1 : TemperleyLieb R δ n)) •
          (y - zeroChar δ n y • 1) := by
      rw [map_mul, smul_eq_mul, sub_mul, mul_sub, smul_mul_assoc, one_mul, smul_mul_assoc,
        one_mul, smul_smul]
      abel
    rw [map_mul, h]
    exact Submodule.add_mem _ (mul_mem_cupIdeal δ n ha _) (Submodule.smul_mem _ _ hb)
  | add a b ha hb =>
    have h : ∀ x y : TemperleyLieb R δ n, x + y - zeroChar δ n (x + y) • 1 =
        (x - zeroChar δ n x • 1) + (y - zeroChar δ n y • 1) := fun x y => by
      rw [map_add, add_smul]; abel
    rw [map_add, h]
    exact Submodule.add_mem _ ha hb

/-- The source's example `V^n_n`: it is free of rank one on `[1]`, for every commutative ring,
every loop value and every `n`. -/
theorem standardModule_zero_bijective :
    Function.Bijective fun r : R =>
      r • (Submodule.Quotient.mk 1 : StandardModule R δ n 0) := by
  constructor
  · intro r s hrs
    have h : (Submodule.Quotient.mk (r • 1) : StandardModule R δ n 0) =
        Submodule.Quotient.mk (s • 1) := by
      rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]
      exact hrs
    rw [Submodule.Quotient.eq, mem_standardIdeal_zero] at h
    have h0 := zeroChar_eq_zero_of_mem_cupIdeal δ n h
    rw [map_sub, map_smul, map_smul, map_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      sub_eq_zero] at h0
    exact h0
  · intro v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine ⟨zeroChar δ n x, ?_⟩
    show zeroChar δ n x • Submodule.Quotient.mk 1 = Submodule.Quotient.mk x
    rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq, mem_standardIdeal_zero]
    exact sub_zeroChar_mem_cupIdeal δ n x

end StandardModule

/-- The source's example `V^n_n`, the one-dimensional module: every braid generator `σ_i` acts
on it by the scalar `A`. -/
theorem standardRep_zero_sigma (n : ℕ) (i : Fin (n - 1))
    (v : StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n 0) :
    standardRep n A 0 (BraidGroup.sigma i) v = (A : R) • v := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  show (braidRep n A (BraidGroup.sigma i)).val •
    (Submodule.Quotient.mk x : StandardModule R _ n 0) = _
  rw [braidRep_sigma, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq, mem_standardIdeal_zero]
  have h : ((A : R) • (1 : TemperleyLieb R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n) +
      ((A⁻¹ : Rˣ) : R) • e R _ n i) • x - (A : R) • x = ((A⁻¹ : Rˣ) : R) • (e R _ n i * x) := by
    rw [add_smul, smul_assoc, one_smul, smul_assoc, smul_eq_mul, add_sub_cancel_left]
  rw [h]
  have hm := mul_mem_cupIdeal _ n (e_mem_cupIdeal (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n i) x
  have hs := Submodule.smul_mem (cupIdeal _ n) (((A⁻¹ : Rˣ) : R) • (1 : TemperleyLieb R _ n)) hm
  rwa [smul_assoc, one_smul] at hs

/-- Scalars act on a standard module through the ground ring. -/
theorem smul_add_smul_smul (a b c : R) {δ : R} {n k : ℕ} (v : StandardModule R δ n k) :
    a • v + b • c • v = (a + b * c) • v :=
  ((add_smul a (b * c) v).trans (congrArg (fun t => a • v + t) (mul_smul b c v))).symm

/-- The source's example `V^2_0` (one cup): it is free of rank one on `[1]`. -/
theorem standardModule_two_one_bijective (δ : R) :
    Function.Bijective fun r : R => r • (Submodule.Quotient.mk 1 : StandardModule R δ 2 1) :=
  BraidRepresentationCellExample.standardModule_two_one_bijective δ

/-- On `V^2_0` the generator `σ_1` acts by the kink factor `-A⁻³`, whereas on `V^2_2` it acts by
`A`. -/
theorem standardRep_two_one_sigma :
    standardRep 2 A 1 (BraidGroup.sigma ⟨0, by norm_num⟩) (Submodule.Quotient.mk 1) =
      (-((A⁻¹ : Rˣ) : R) ^ 3) • (Submodule.Quotient.mk 1 : StandardModule R _ 2 1) :=
  BraidRepresentationCellExample.standardRep_two_one_sigma A

/-- The source's example `V^3_1`, the reduced Burau representation of `B_3`: the module is free
of rank two on `[1]`, `[e_2]`. -/
theorem standardModule_three_one_bijective (δ : R) :
    Function.Bijective fun p : R × R =>
      p.1 • (Submodule.Quotient.mk 1 : StandardModule R δ 3 1) +
        p.2 • (Submodule.Quotient.mk (e R δ 3 ⟨1, by norm_num⟩) : StandardModule R δ 3 1) :=
  BraidRepresentationCellExample.standardModule_three_one_bijective δ

/-- The reduced Burau matrices on `V^3_1` in the basis `[1]`, `[e_2]`:
`σ_1 [1] = -A⁻³ [1]`, `σ_1 [e_2] = A⁻¹ [1] + A [e_2]`,
`σ_2 [1] = A [1] + A⁻¹ [e_2]`, `σ_2 [e_2] = -A⁻³ [e_2]`. -/
theorem standardRep_three_one_sigma :
    standardRep 3 A 1 (BraidGroup.sigma ⟨0, by norm_num⟩) (Submodule.Quotient.mk 1) =
      (-((A⁻¹ : Rˣ) : R) ^ 3) • (Submodule.Quotient.mk 1 : StandardModule R _ 3 1) ∧
    standardRep 3 A 1 (BraidGroup.sigma ⟨0, by norm_num⟩)
        (Submodule.Quotient.mk (e R _ 3 ⟨1, by norm_num⟩)) =
      ((A⁻¹ : Rˣ) : R) • (Submodule.Quotient.mk 1 : StandardModule R _ 3 1) +
        (A : R) • (Submodule.Quotient.mk (e R _ 3 ⟨1, by norm_num⟩) :
          StandardModule R _ 3 1) ∧
    standardRep 3 A 1 (BraidGroup.sigma ⟨1, by norm_num⟩) (Submodule.Quotient.mk 1) =
      (A : R) • (Submodule.Quotient.mk 1 : StandardModule R _ 3 1) +
        ((A⁻¹ : Rˣ) : R) • (Submodule.Quotient.mk (e R _ 3 ⟨1, by norm_num⟩) :
          StandardModule R _ 3 1) ∧
    standardRep 3 A 1 (BraidGroup.sigma ⟨1, by norm_num⟩)
        (Submodule.Quotient.mk (e R _ 3 ⟨1, by norm_num⟩)) =
      (-((A⁻¹ : Rˣ) : R) ^ 3) • (Submodule.Quotient.mk (e R _ 3 ⟨1, by norm_num⟩) :
          StandardModule R _ 3 1) := by
  obtain ⟨h00, -, -, h11⟩ :=
    BraidRepresentationCellExample.e_smul_standardModule_three_one (R := R)
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)
  obtain ⟨h01, h10⟩ := BraidRepresentationCellExample.standardRep_three_one_sigma A
  have hA : (A : R) + ((A⁻¹ : Rˣ) : R) * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) =
      -((A⁻¹ : Rˣ) : R) ^ 3 := by
    linear_combination (-(A : R)) * A.mul_inv
  refine ⟨?_, h01, h10, ?_⟩
  · show (braidRep 3 A (BraidGroup.sigma ⟨0, by norm_num⟩)).val •
      (Submodule.Quotient.mk 1 :
        StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) 3 1) = _
    rw [braidRep_sigma, add_smul, smul_assoc, one_smul, smul_assoc, h00, ← hA]
    exact smul_add_smul_smul ..
  · show (braidRep 3 A (BraidGroup.sigma ⟨1, by norm_num⟩)).val •
      (Submodule.Quotient.mk (e R _ 3 ⟨1, by norm_num⟩) :
        StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) 3 1) = _
    rw [braidRep_sigma, add_smul, smul_assoc, one_smul, smul_assoc, h11, ← hA]
    exact smul_add_smul_smul ..

/-- The source's example `V^2_0` in full: the module of `standardRep 2 A 1` is free of rank one
on `[1]`, and `σ_1` acts on it by the kink factor `-A⁻³`. -/
theorem standardRep_two_one_free :
    (Function.Bijective fun r : R => r •
      (Submodule.Quotient.mk 1 : StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) 2 1)) ∧
    ∀ v : StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) 2 1,
      standardRep 2 A 1 (BraidGroup.sigma ⟨0, by norm_num⟩) v = (-((A⁻¹ : Rˣ) : R) ^ 3) • v := by
  have hb := standardModule_two_one_bijective (R := R) (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)
  refine ⟨hb, fun v => ?_⟩
  obtain ⟨r, rfl⟩ := hb.2 v
  show standardRep 2 A 1 (BraidGroup.sigma ⟨0, by norm_num⟩)
    (r • (Submodule.Quotient.mk 1 : StandardModule R _ 2 1)) = _
  rw [map_smul, standardRep_two_one_sigma, smul_comm]

/-- The source's example `V^3_1` in full, the reduced Burau representation of `B_3`: the module
of `standardRep 3 A 1` is free of rank two on `[1]`, `[e_2]`, and on the vector with coordinates
`(a, b)` the generators act by `σ_1 (a, b) = (-A⁻³ a + A⁻¹ b, A b)` and
`σ_2 (a, b) = (A a, A⁻¹ a - A⁻³ b)`. -/
theorem standardRep_three_one_burau :
    (Function.Bijective fun p : R × R =>
      p.1 • (Submodule.Quotient.mk 1 :
        StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) 3 1) +
      p.2 • (Submodule.Quotient.mk (e R _ 3 ⟨1, by norm_num⟩) : StandardModule R _ 3 1)) ∧
    ∀ a b : R,
      standardRep 3 A 1 (BraidGroup.sigma ⟨0, by norm_num⟩)
          (a • (Submodule.Quotient.mk 1 : StandardModule R _ 3 1) +
            b • (Submodule.Quotient.mk (e R _ 3 ⟨1, by norm_num⟩) : StandardModule R _ 3 1)) =
        (-((A⁻¹ : Rˣ) : R) ^ 3 * a + ((A⁻¹ : Rˣ) : R) * b) •
            (Submodule.Quotient.mk 1 : StandardModule R _ 3 1) +
          ((A : R) * b) •
            (Submodule.Quotient.mk (e R _ 3 ⟨1, by norm_num⟩) : StandardModule R _ 3 1) ∧
      standardRep 3 A 1 (BraidGroup.sigma ⟨1, by norm_num⟩)
          (a • (Submodule.Quotient.mk 1 : StandardModule R _ 3 1) +
            b • (Submodule.Quotient.mk (e R _ 3 ⟨1, by norm_num⟩) : StandardModule R _ 3 1)) =
        ((A : R) * a) • (Submodule.Quotient.mk 1 : StandardModule R _ 3 1) +
          (((A⁻¹ : Rˣ) : R) * a - ((A⁻¹ : Rˣ) : R) ^ 3 * b) •
            (Submodule.Quotient.mk (e R _ 3 ⟨1, by norm_num⟩) : StandardModule R _ 3 1) := by
  obtain ⟨h00, h01, h10, h11⟩ := standardRep_three_one_sigma A
  refine ⟨standardModule_three_one_bijective _, fun a b => ⟨?_, ?_⟩⟩
  · rw [map_add, map_smul, map_smul, h00, h01]
    module
  · rw [map_add, map_smul, map_smul, h10, h11]
    module

/-- The source's kind of example with two cups: `V^4_0` is free of rank two on `[1]`, `[e_2]`
over a domain with nonzero loop value. -/
theorem standardModule_four_two_bijective [IsDomain R] (δ : R) (hδ : δ ≠ 0) :
    Function.Bijective fun p : R × R =>
      p.1 • (Submodule.Quotient.mk 1 : StandardModule R δ 4 2) +
        p.2 • (Submodule.Quotient.mk (e R δ 4 ⟨1, by norm_num⟩) : StandardModule R δ 4 2) :=
  BraidRepresentationCellExample.standardModule_four_two_bijective δ hδ

/-- The source's kind of example with two cups in full, `V^4_0`: over a domain in which the loop
value `-A² - A⁻²` is not zero, the module of `standardRep 4 A 2` is free of rank two on `[1]`,
`[e_2]`, the two diagrams with two cups, and on the vector with coordinates `(a, b)` the
generators act by `σ_1 (a, b) = σ_3 (a, b) = (-A⁻³ a + A⁻¹ b, A b)` and
`σ_2 (a, b) = (A a, A⁻¹ a - A⁻³ b)`: the first and the last generator act alike, as the two
cups of `[1]` stand on the points `1, 2` and `3, 4`. -/
theorem standardRep_four_two [IsDomain R]
    (hδ : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 ≠ 0) :
    (Function.Bijective fun p : R × R =>
      p.1 • (Submodule.Quotient.mk 1 :
        StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) 4 2) +
      p.2 • (Submodule.Quotient.mk (e R _ 4 ⟨1, by norm_num⟩) : StandardModule R _ 4 2)) ∧
    ∀ a b : R,
      standardRep 4 A 2 (BraidGroup.sigma ⟨0, by norm_num⟩)
          (a • (Submodule.Quotient.mk 1 : StandardModule R _ 4 2) +
            b • (Submodule.Quotient.mk (e R _ 4 ⟨1, by norm_num⟩) : StandardModule R _ 4 2)) =
        (-((A⁻¹ : Rˣ) : R) ^ 3 * a + ((A⁻¹ : Rˣ) : R) * b) •
            (Submodule.Quotient.mk 1 : StandardModule R _ 4 2) +
          ((A : R) * b) •
            (Submodule.Quotient.mk (e R _ 4 ⟨1, by norm_num⟩) : StandardModule R _ 4 2) ∧
      standardRep 4 A 2 (BraidGroup.sigma ⟨1, by norm_num⟩)
          (a • (Submodule.Quotient.mk 1 : StandardModule R _ 4 2) +
            b • (Submodule.Quotient.mk (e R _ 4 ⟨1, by norm_num⟩) : StandardModule R _ 4 2)) =
        ((A : R) * a) • (Submodule.Quotient.mk 1 : StandardModule R _ 4 2) +
          (((A⁻¹ : Rˣ) : R) * a - ((A⁻¹ : Rˣ) : R) ^ 3 * b) •
            (Submodule.Quotient.mk (e R _ 4 ⟨1, by norm_num⟩) : StandardModule R _ 4 2) ∧
      standardRep 4 A 2 (BraidGroup.sigma ⟨2, by norm_num⟩)
          (a • (Submodule.Quotient.mk 1 : StandardModule R _ 4 2) +
            b • (Submodule.Quotient.mk (e R _ 4 ⟨1, by norm_num⟩) : StandardModule R _ 4 2)) =
        (-((A⁻¹ : Rˣ) : R) ^ 3 * a + ((A⁻¹ : Rˣ) : R) * b) •
            (Submodule.Quotient.mk 1 : StandardModule R _ 4 2) +
          ((A : R) * b) •
            (Submodule.Quotient.mk (e R _ 4 ⟨1, by norm_num⟩) : StandardModule R _ 4 2) := by
  obtain ⟨h0u, h2u, h0w, h2w⟩ :=
    BraidRepresentationCellExample.e_smul_standardModule_four_two (R := R)
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)
  have h1u : e R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) 4 ⟨1, by norm_num⟩ •
      (Submodule.Quotient.mk 1 :
        StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) 4 2) =
      (Submodule.Quotient.mk (e R _ 4 ⟨1, by norm_num⟩) : StandardModule R _ 4 2) := by
    refine (Submodule.Quotient.mk_smul _ _ _).symm.trans ?_
    rw [smul_eq_mul, mul_one]
  have h1w : e R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) 4 ⟨1, by norm_num⟩ •
      (Submodule.Quotient.mk (e R _ 4 ⟨1, by norm_num⟩) :
        StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) 4 2) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) •
        (Submodule.Quotient.mk (e R _ 4 ⟨1, by norm_num⟩) : StandardModule R _ 4 2) := by
    refine (Submodule.Quotient.mk_smul _ _ _).symm.trans ?_
    rw [smul_eq_mul, e_mul_self, Submodule.Quotient.mk_smul]
  have hA : (A : R) + ((A⁻¹ : Rˣ) : R) * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) =
      -((A⁻¹ : Rˣ) : R) ^ 3 := by
    linear_combination (-(A : R)) * A.mul_inv
  have hact : ∀ (i : Fin (4 - 1)) (v : StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) 4 2),
      standardRep 4 A 2 (BraidGroup.sigma i) v =
        (A : R) • v + ((A⁻¹ : Rˣ) : R) • e R _ 4 i • v := fun i v => by
    show (braidRep 4 A (BraidGroup.sigma i)).val • v = _
    rw [braidRep_sigma, add_smul, smul_assoc, one_smul, smul_assoc]
  have hu0 := hact ⟨0, by norm_num⟩ (Submodule.Quotient.mk 1)
  have hw0 := hact ⟨0, by norm_num⟩ (Submodule.Quotient.mk (e R _ 4 ⟨1, by norm_num⟩))
  have hu1 := hact ⟨1, by norm_num⟩ (Submodule.Quotient.mk 1)
  have hw1 := hact ⟨1, by norm_num⟩ (Submodule.Quotient.mk (e R _ 4 ⟨1, by norm_num⟩))
  have hu2 := hact ⟨2, by norm_num⟩ (Submodule.Quotient.mk 1)
  have hw2 := hact ⟨2, by norm_num⟩ (Submodule.Quotient.mk (e R _ 4 ⟨1, by norm_num⟩))
  rw [h0u, smul_add_smul_smul, hA] at hu0
  rw [h0w] at hw0
  rw [h1u] at hu1
  rw [h1w, smul_add_smul_smul, hA] at hw1
  rw [h2u, smul_add_smul_smul, hA] at hu2
  rw [h2w] at hw2
  refine ⟨standardModule_four_two_bijective _ hδ, fun a b => ⟨?_, ?_, ?_⟩⟩
  · rw [map_add, map_smul, map_smul, hu0, hw0]
    module
  · rw [map_add, map_smul, map_smul, hu1, hw1]
    module
  · rw [map_add, map_smul, map_smul, hu2, hw2]
    module

/-- The source's example `V^n_n` in full: the module of `standardRep n A 0` is free of rank one on
`[1]` and every generator acts on it by `A`. -/
theorem standardRep_zero_free (n : ℕ) :
    (Function.Bijective fun r : R => r •
      (Submodule.Quotient.mk 1 : StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n 0)) ∧
    ∀ (i : Fin (n - 1)) (v : StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n 0),
      standardRep n A 0 (BraidGroup.sigma i) v = (A : R) • v :=
  ⟨standardModule_zero_bijective _ n, standardRep_zero_sigma A n⟩

/-- A generator `σ_i` acts on every standard module as `A + A⁻¹ e_i`. -/
theorem standardRep_sigma (n k : ℕ) (i : Fin (n - 1))
    (v : StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n k) :
    standardRep n A k (BraidGroup.sigma i) v =
      (A : R) • v + ((A⁻¹ : Rˣ) : R) • e R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n i • v := by
  show (braidRep n A (BraidGroup.sigma i)).val • v = _
  rw [braidRep_sigma, add_smul, smul_assoc, one_smul, smul_assoc]

/-- A diagram with a turn at the bottom is zero, in every degree: `σ_{2k+1}` acts by `A` on the
class of the identity in `V^n_{n-2k}` when two lower points are left to turn. -/
theorem standardRep_turn_at_bottom {n k : ℕ} (h : 2 * (k + 1) ≤ n) :
    standardRep n A k (BraidGroup.sigma ⟨2 * k, by omega⟩) (Submodule.Quotient.mk 1) =
      (A : R) • (Submodule.Quotient.mk 1 : StandardModule R _ n k) := by
  rw [standardRep_sigma, e_smul_mk_one_eq_zero _ h]
  module

/-- The cups of `[1]` give the kink factor: `σ_{2j+1}` acts on it by `-A⁻³` for `j < k`. -/
theorem standardRep_cup {n k j : ℕ} (hj : j < k) (hk : 2 * k ≤ n) :
    standardRep n A k (BraidGroup.sigma ⟨2 * j, by omega⟩) (Submodule.Quotient.mk 1) =
      (-((A⁻¹ : Rˣ) : R) ^ 3) • (Submodule.Quotient.mk 1 : StandardModule R _ n k) := by
  rw [standardRep_sigma, e_smul_mk_one_of_lt _ hj hk]
  refine (smul_add_smul_smul _ _ _ _).trans ?_
  congr 1
  linear_combination (-(A : R)) * A.mul_inv

/-- No standard module in the source's range `2k ≤ n` is zero: the class of the identity is not
zero. -/
theorem standardModule_mk_one_ne_zero [Nontrivial R] {n k : ℕ} (hk : 2 * k ≤ n) :
    (Submodule.Quotient.mk 1 :
      StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n k) ≠ 0 := by
  have h : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 = -(A : R) ^ 2 + -(((A⁻¹ : Rˣ) : R) ^ 2) :=
    sub_eq_add_neg _ _
  rw [h]
  exact VertexModel.mk_one_ne_zero _ _
    (by rw [neg_mul_neg, ← mul_pow, A.mul_inv, one_pow]) hk

/-- The source's example `V^6_2`: `[1]`, two cups beside two through strands, is not zero,
`σ_1` and `σ_3` multiply it by the kink factor, and `σ_5`, which joins the two through strands,
by `A`. -/
theorem standardRep_six_two [Nontrivial R] :
    (Submodule.Quotient.mk 1 :
      StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) 6 2) ≠ 0 ∧
    standardRep 6 A 2 (BraidGroup.sigma ⟨0, by norm_num⟩) (Submodule.Quotient.mk 1) =
      (-((A⁻¹ : Rˣ) : R) ^ 3) • (Submodule.Quotient.mk 1 : StandardModule R _ 6 2) ∧
    standardRep 6 A 2 (BraidGroup.sigma ⟨2, by norm_num⟩) (Submodule.Quotient.mk 1) =
      (-((A⁻¹ : Rˣ) : R) ^ 3) • (Submodule.Quotient.mk 1 : StandardModule R _ 6 2) ∧
    standardRep 6 A 2 (BraidGroup.sigma ⟨4, by norm_num⟩) (Submodule.Quotient.mk 1) =
      (A : R) • (Submodule.Quotient.mk 1 : StandardModule R _ 6 2) :=
  ⟨standardModule_mk_one_ne_zero A (by norm_num),
    standardRep_cup A (j := 0) (by norm_num) (by norm_num),
    standardRep_cup A (j := 1) (by norm_num) (by norm_num),
    standardRep_turn_at_bottom A (by norm_num)⟩

/-- The source's example `V^5_1`: `[1]` is not zero, its cups give the kink factor and `σ_4`
sends it to `A [1] + A⁻¹ [e_4]`. -/
theorem standardRep_five_two [Nontrivial R] :
    (Submodule.Quotient.mk 1 :
      StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) 5 2) ≠ 0 ∧
    standardRep 5 A 2 (BraidGroup.sigma ⟨0, by norm_num⟩) (Submodule.Quotient.mk 1) =
      (-((A⁻¹ : Rˣ) : R) ^ 3) • (Submodule.Quotient.mk 1 : StandardModule R _ 5 2) ∧
    standardRep 5 A 2 (BraidGroup.sigma ⟨2, by norm_num⟩) (Submodule.Quotient.mk 1) =
      (-((A⁻¹ : Rˣ) : R) ^ 3) • (Submodule.Quotient.mk 1 : StandardModule R _ 5 2) ∧
    standardRep 5 A 2 (BraidGroup.sigma ⟨3, by norm_num⟩) (Submodule.Quotient.mk 1) =
      (A : R) • (Submodule.Quotient.mk 1 : StandardModule R _ 5 2) +
        ((A⁻¹ : Rˣ) : R) •
          (Submodule.Quotient.mk (e R _ 5 ⟨3, by norm_num⟩) : StandardModule R _ 5 2) := by
  refine ⟨standardModule_mk_one_ne_zero A (by norm_num),
    standardRep_cup A (j := 0) (by norm_num) (by norm_num),
    standardRep_cup A (j := 1) (by norm_num) (by norm_num), ?_⟩
  rw [standardRep_sigma]
  congr 2
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- On four strands `x ↦ x [1]` turns the kernel into the elements killed by `oneCup` at `e_1`. -/
theorem oneCup_mul_eq_zero {δ : R} {x : TemperleyLieb R δ 4} (hx : x ∈ standardIdeal R δ 4 1) :
    oneCup δ (x * e R δ 4 ⟨0, by norm_num⟩) = 0 := by
  rw [standardIdeal, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul,
    BraidRepresentationCellExample.cupCap_one (by norm_num)] at hx
  generalize x * e R δ 4 ⟨0, _⟩ = y at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    show oneCup δ (cupCap R δ 4 (1 + 1) * z) = 0
    have h2 : oneCup δ (cupCap R δ 4 (1 + 1)) = 0 := by
      rw [cupCap_succ δ 4 (by norm_num), BraidRepresentationCellExample.cupCap_one (by norm_num),
        map_mul, oneCup, lift_e, lift_e]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [oneCupMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    rw [map_mul, h2, zero_mul]
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul a y _ hy => rw [smul_eq_mul, map_mul, hy, mul_zero]

/-- The three diagrams with one cup of `V^4_2`. -/
def fourOneBasis (δ : R) : Fin 3 → StandardModule R δ 4 1 :=
  ![Submodule.Quotient.mk 1, Submodule.Quotient.mk (e R δ 4 ⟨1, by norm_num⟩),
    Submodule.Quotient.mk (e R δ 4 ⟨2, by norm_num⟩ * e R δ 4 ⟨1, by norm_num⟩)]

/-- The action of the generators of `TL_4` on `[1]`, `[e_2]`, `[e_3 e_2]` in `V^4_2`. -/
theorem e_smul_standardModule_four_one (δ : R) :
    let w := fourOneBasis δ
    e R δ 4 ⟨0, by norm_num⟩ • w 0 = δ • w 0 ∧ e R δ 4 ⟨0, by norm_num⟩ • w 1 = w 0 ∧
    e R δ 4 ⟨0, by norm_num⟩ • w 2 = 0 ∧
    e R δ 4 ⟨1, by norm_num⟩ • w 0 = w 1 ∧ e R δ 4 ⟨1, by norm_num⟩ • w 1 = δ • w 1 ∧
    e R δ 4 ⟨1, by norm_num⟩ • w 2 = w 1 ∧
    e R δ 4 ⟨2, by norm_num⟩ • w 0 = 0 ∧ e R δ 4 ⟨2, by norm_num⟩ • w 1 = w 2 ∧
    e R δ 4 ⟨2, by norm_num⟩ • w 2 = δ • w 2 := by
  intro w
  have hmk : ∀ y : TemperleyLieb R δ 4, (Submodule.Quotient.mk y : StandardModule R δ 4 1) =
      y • (Submodule.Quotient.mk 1 : StandardModule R δ 4 1) := fun y => by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have hkill : e R δ 4 ⟨2, by norm_num⟩ •
      (Submodule.Quotient.mk 1 : StandardModule R δ 4 1) = 0 :=
    e_smul_mk_one_eq_zero (k := 1) δ (by norm_num)
  have hloop : e R δ 4 ⟨0, by norm_num⟩ •
      (Submodule.Quotient.mk 1 : StandardModule R δ 4 1) = δ • Submodule.Quotient.mk 1 :=
    e_smul_mk_one_of_lt (j := 0) δ (by norm_num) (by norm_num)
  have hback : e R δ 4 ⟨0, by norm_num⟩ • w 1 = w 0 := by
    show e R δ 4 ⟨0, by norm_num⟩ • Submodule.Quotient.mk _ = _
    rw [← Submodule.Quotient.mk_smul]
    refine (Submodule.Quotient.eq _).2 ?_
    rw [standardIdeal, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul,
      smul_eq_mul, BraidRepresentationCellExample.cupCap_one (by norm_num), sub_mul, one_mul,
      e_mul_e_mul_e δ 4 _ _ (Or.inl rfl), sub_self]
    exact Submodule.zero_mem _
  refine ⟨hloop, hback, ?_, ?_, ?_, ?_, hkill, ?_, ?_⟩
  · show e R δ 4 ⟨0, by norm_num⟩ • Submodule.Quotient.mk _ = _
    rw [hmk, ← mul_smul, ← mul_assoc, e_comm δ 4 (by simp), mul_assoc, mul_smul,
      mul_smul, ← hmk (e R δ 4 ⟨1, by norm_num⟩)]
    exact (congrArg _ hback).trans hkill
  · exact (hmk _).symm
  · show e R δ 4 ⟨1, by norm_num⟩ • Submodule.Quotient.mk _ = δ • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, e_mul_self]
  · show e R δ 4 ⟨1, by norm_num⟩ • Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, ← mul_assoc,
      e_mul_e_mul_e δ 4 _ _ (Or.inl rfl)]
  · exact (Submodule.Quotient.mk_smul _ _ _).symm
  · show e R δ 4 ⟨2, by norm_num⟩ • Submodule.Quotient.mk _ = δ • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, ← mul_assoc,
      e_mul_self, smul_mul_assoc]

/-- The source's kind of example where the relation on turns at the bottom matters, `V^4_2`: the
module of `standardRep 4 A 1` is free of rank three on `[1]`, `[e_2]`, `[e_3 e_2]`, the three
diagrams with one cup, and on the vector with coordinates `(a, b, c)` the generators act by
`σ_1 (a, b, c) = (-A⁻³ a + A⁻¹ b, A b, A c)`,
`σ_2 (a, b, c) = (A a, A⁻¹ a - A⁻³ b + A⁻¹ c, A c)`,
`σ_3 (a, b, c) = (A a, A b, A⁻¹ b - A⁻³ c)`. -/
theorem standardRep_four_one :
    let w := fourOneBasis (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)
    (Function.Bijective fun c : Fin 3 → R => c 0 • w 0 + c 1 • w 1 + c 2 • w 2) ∧
    ∀ a b c : R,
      standardRep 4 A 1 (BraidGroup.sigma ⟨0, by norm_num⟩) (a • w 0 + b • w 1 + c • w 2) =
        (-((A⁻¹ : Rˣ) : R) ^ 3 * a + ((A⁻¹ : Rˣ) : R) * b) • w 0 + ((A : R) * b) • w 1 +
          ((A : R) * c) • w 2 ∧
      standardRep 4 A 1 (BraidGroup.sigma ⟨1, by norm_num⟩) (a • w 0 + b • w 1 + c • w 2) =
        ((A : R) * a) • w 0 + (((A⁻¹ : Rˣ) : R) * a - ((A⁻¹ : Rˣ) : R) ^ 3 * b +
          ((A⁻¹ : Rˣ) : R) * c) • w 1 + ((A : R) * c) • w 2 ∧
      standardRep 4 A 1 (BraidGroup.sigma ⟨2, by norm_num⟩) (a • w 0 + b • w 1 + c • w 2) =
        ((A : R) * a) • w 0 + ((A : R) * b) • w 1 +
          (((A⁻¹ : Rˣ) : R) * b - ((A⁻¹ : Rˣ) : R) ^ 3 * c) • w 2 := by
  intro w
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    e_smul_standardModule_four_one (R := R) (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)
  have hA : (A : R) + ((A⁻¹ : Rˣ) : R) * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) =
      -((A⁻¹ : Rˣ) : R) ^ 3 := by
    linear_combination (-(A : R)) * A.mul_inv
  refine ⟨⟨fun p q hpq => ?_, fun v => ?_⟩, fun a b c => ⟨?_, ?_, ?_⟩⟩
  · rw [← sub_eq_zero]
    set r := p - q with hr
    have h : r 0 • w 0 + r 1 • w 1 + r 2 • w 2 = 0 := by
      simp only [hr, Pi.sub_apply]
      linear_combination (norm := module) hpq
    simp only [w, fourOneBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
      at h
    have hm := oneCup_mul_eq_zero h
    simp only [oneCup, add_mul, smul_mul_assoc, one_mul, map_add, map_smul, map_mul,
      lift_e] at hm
    funext i
    have hi := congrFun (congrFun hm i) 1
    fin_cases i <;>
      simpa [oneCupMatrix, Matrix.mul_apply, Fin.sum_univ_three] using hi
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    set W := Submodule.span R (Set.range w)
    suffices h : ∀ u ∈ W, x • u ∈ W by
      have h1 := h (w 0) (Submodule.subset_span ⟨0, rfl⟩)
      rw [show x • w 0 = Submodule.Quotient.mk x from
        (Submodule.Quotient.mk_smul _ _ _).symm.trans (by rw [smul_eq_mul, mul_one])] at h1
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 h1
      exact ⟨c, by rw [← hc, Fin.sum_univ_three]⟩
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R _ 4) x
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      intro u hu
      rw [AlgHom.commutes, algebraMap_smul]
      exact W.smul_mem r hu
    | grade1 i =>
      intro u hu
      show e R _ 4 i • u ∈ W
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨j, rfl⟩ := hu
        have hw : ∀ j, w j ∈ W := fun j => Submodule.subset_span ⟨j, rfl⟩
        fin_cases i <;> fin_cases j
        all_goals simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
        · exact h00 ▸ W.smul_mem _ (hw 0)
        · exact h01 ▸ hw 0
        · exact h02 ▸ W.zero_mem
        · exact h10 ▸ hw 1
        · exact h11 ▸ W.smul_mem _ (hw 1)
        · exact h12 ▸ hw 1
        · exact h20 ▸ W.zero_mem
        · exact h21 ▸ hw 2
        · exact h22 ▸ W.smul_mem _ (hw 2)
      | zero => rw [smul_zero]; exact W.zero_mem
      | add u v _ _ hu hv => rw [smul_add]; exact W.add_mem hu hv
      | smul r u _ hu => rw [smul_comm]; exact W.smul_mem r hu
    | mul p q hp hq =>
      intro u hu
      rw [map_mul, mul_smul]
      exact hp _ (hq u hu)
    | add p q hp hq =>
      intro u hu
      rw [map_add, add_smul]
      exact W.add_mem (hp u hu) (hq u hu)
  · simp only [map_add, map_smul, standardRep_sigma]
    erw [h00, h01, h02]
    linear_combination (norm := module) (a * hA) • w 0
  · simp only [map_add, map_smul, standardRep_sigma]
    erw [h10, h11, h12]
    linear_combination (norm := module) (b * hA) • w 1
  · simp only [map_add, map_smul, standardRep_sigma]
    erw [h20, h21, h22]
    linear_combination (norm := module) (c * hA) • w 2

/-- Outside the source's range `2k ≤ n` there are no diagrams with `k` cups: the standard module
is zero. -/
theorem standardModule_subsingleton (δ : R) {n k : ℕ} (h : n < 2 * k) :
    Subsingleton (StandardModule R δ n k) := by
  have hc : cupCap R δ n k = 0 := dif_neg (by omega)
  refine ⟨fun v w => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [Submodule.Quotient.eq, standardIdeal, Submodule.mem_comap, LinearMap.toSpanSingleton_apply,
    hc, smul_zero]
  exact Submodule.zero_mem _

end BraidRepresentationSanity
