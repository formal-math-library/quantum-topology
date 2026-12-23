import Canon.Skein.CharacterVariety.Trace
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The character ring of a group of order two in characteristic two

Over an infinite field `K` of characteristic two, the only conjugation-invariant functions on
the `SL₂`-representations of the group `ℤˣ` of order two are the constants:
`Skein.characterRing K 2 ℤˣ = ⊥`.

The representation ring is `K[b, c][x] / (x² - bc)`: the image `M` of `-1` is an involution of
determinant one, which in characteristic two forces `M = !![x + 1, b; c, x + 1]` with
`x² = bc`. The generic involution `!![1 + sz, s²; z², 1 + sz]` over `K[s, z]` embeds this ring in
`K[s, z]`, and all its specialisations with `s ≠ 0` are conjugate, so an invariant function is
constant on a dense set of representations.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

noncomputable section

namespace Skein

section Universal

variable {R : Type*} [CommRing R] {n : ℕ} {G : Type*} [Group G]
  {S : Type*} [CommRing S] [Algebra R S]

/-- The classifying map of `ρ` sends the entries of the universal representation to those of
`ρ`. -/
private theorem lift_entry (ρ : G →* SL(n, S)) (g : G) (i j : Fin n) :
    SLRepRing.lift ρ ((universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j) =
      (ρ g : Matrix (Fin n) (Fin n) S) i j :=
  aeval_X (R := R) (fun y : G × Fin n × Fin n => (ρ y.1 : Matrix (Fin n) (Fin n) S) y.2.1 y.2.2)
    (g, i, j)

/-- Algebra maps out of the representation ring agree once they agree on the entries of the
universal representation. -/
private theorem hom_ext {f f' : SLRepRing R n G →ₐ[R] S}
    (h : ∀ g i j, f ((universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j) =
      f' ((universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j)) : f = f' :=
  Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun x => h x.1 x.2.1 x.2.2)

/-- An invariant function takes the same value at a representation and at its conjugates. -/
private theorem lift_conjRep_of_mem (ρ : G →* SL(n, S)) (A : GL (Fin n) R)
    {f : SLRepRing R n G} (hf : f ∈ characterRing R n G) :
    SLRepRing.lift (conjRep A ρ) f = SLRepRing.lift ρ f := by
  have key : (SLRepRing.lift ρ).comp (conjAction R n G A) = SLRepRing.lift (conjRep A ρ) :=
    hom_ext fun g i j => by
      rw [AlgHom.comp_apply, conjAction, lift_entry, lift_entry]
      change SLRepRing.lift ρ
          (((((GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A)⁻¹ :
            GL (Fin n) (SLRepRing R n G)) : Matrix (Fin n) (Fin n) (SLRepRing R n G)) *
          (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) *
          ((GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A :
            GL (Fin n) (SLRepRing R n G)) : Matrix (Fin n) (Fin n) (SLRepRing R n G))) i j) =
        ((((GeneralLinearGroup.map (algebraMap R S) A)⁻¹ : GL (Fin n) S) :
            Matrix (Fin n) (Fin n) S) * (ρ g : Matrix (Fin n) (Fin n) S) *
          ((GeneralLinearGroup.map (algebraMap R S) A : GL (Fin n) S) :
            Matrix (Fin n) (Fin n) S)) i j
      simp only [← Matrix.GeneralLinearGroup.map_inv, Matrix.mul_apply, map_sum, map_mul,
        GeneralLinearGroup.map_apply, AlgHom.commutes, lift_entry]
  rw [← key, AlgHom.comp_apply, (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 hf A),
    AlgHom.id_apply]

end Universal

section OrderTwo

variable {H : Type*} [Group H]

/-- The homomorphism from the group `ℤˣ` of order two sending `-1` to a given involution. -/
private def ofInvolution (h : H) (hh : h * h = 1) : ℤˣ →* H :=
  MonoidHom.mk' (fun g => if g = 1 then 1 else h) fun a b => by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> simp [hh]

private theorem ofInvolution_neg_one (h : H) (hh : h * h = 1) : ofInvolution h hh (-1) = h := by
  simp [ofInvolution]

private theorem units_int_hom_ext {f f' : ℤˣ →* H} (h : f (-1) = f' (-1)) : f = f' := by
  ext g
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [map_one, map_one]
  · exact h

end OrderTwo

section Involution

variable {S : Type*} [CommRing S] [CharP S 2]

/-- The involution `1 + v (Jv)ᵀ` of determinant one attached to `v = (s, z)` in characteristic
two. -/
private def invMatrix (s z : S) : SL(2, S) :=
  ⟨!![1 + s * z, s ^ 2; z ^ 2, 1 + s * z], by
    rw [Matrix.det_fin_two_of]
    linear_combination (s * z) * CharTwo.two_eq_zero (R := S)⟩

private theorem invMatrix_mul_self (s z : S) : invMatrix s z * invMatrix s z = 1 := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [invMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (s * z + s ^ 2 * z ^ 2) * h2
  · linear_combination (s ^ 2 * (1 + s * z)) * h2
  · linear_combination (z ^ 2 * (1 + s * z)) * h2
  · linear_combination (s * z + s ^ 2 * z ^ 2) * h2

/-- The representation of the group of order two attached to `v = (s, z)`. -/
private def invRep (s z : S) : ℤˣ →* SL(2, S) :=
  ofInvolution (invMatrix s z) (invMatrix_mul_self s z)

private theorem map_invRep {S' : Type*} [CommRing S'] [CharP S' 2] (ψ : S →+* S') (s z : S)
    (g : ℤˣ) (i j : Fin 2) :
    ψ ((invRep s z g : Matrix (Fin 2) (Fin 2) S) i j) =
      (invRep (ψ s) (ψ z) g : Matrix (Fin 2) (Fin 2) S') i j := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp [Matrix.one_apply, apply_ite ψ]
  · rw [invRep, invRep, ofInvolution_neg_one, ofInvolution_neg_one]
    fin_cases i <;> fin_cases j <;> simp [invMatrix]

end Involution

section NormalForm

variable (K : Type*) [Field K] [CharP K 2]

/-- The element `q₀(b, c) + x q₁(b, c)` of the representation ring, where
`!![x + 1, b; c, d]` is the universal involution. -/
private def nf (q : MvPolynomial (Fin 2) K × MvPolynomial (Fin 2) K) : SLRepRing K 2 ℤˣ :=
  aeval ![(universalRep K 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing K 2 ℤˣ)) 0 1,
      (universalRep K 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing K 2 ℤˣ)) 1 0] q.1 +
    ((universalRep K 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing K 2 ℤˣ)) 0 0 + 1) *
      aeval ![(universalRep K 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing K 2 ℤˣ)) 0 1,
        (universalRep K 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing K 2 ℤˣ)) 1 0] q.2

/-- Every function on the representations of the group of order two has the form
`q₀(b, c) + x q₁(b, c)`. -/
private theorem nf_surjective : Function.Surjective (nf K) := by
  have h2 : (2 : SLRepRing K 2 ℤˣ) = 0 := by
    have h := congrArg (algebraMap K (SLRepRing K 2 ℤˣ)) (CharTwo.two_eq_zero (R := K))
    rwa [map_ofNat, map_zero] at h
  have hsq : (universalRep K 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing K 2 ℤˣ)) *
      (universalRep K 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing K 2 ℤˣ)) = 1 := by
    rw [← SpecialLinearGroup.coe_mul, ← map_mul]
    simp
  have hdet := (universalRep K 2 ℤˣ (-1)).det_coe
  rw [Matrix.det_fin_two] at hdet
  have h00 := congrFun (congrFun hsq 0) 0
  have h01 := congrFun (congrFun hsq 0) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h00
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne zero_ne_one] at h01
  generalize hM : (universalRep K 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing K 2 ℤˣ)) = M
    at hdet h00 h01
  have htr : M 1 1 = M 0 0 := by
    linear_combination (-(M 0 0 + M 1 1)) * hdet + M 1 1 * h00 + M 1 1 * hdet - M 1 0 * h01 +
      (M 1 1 - M 0 0) * h2
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨(C r, 0), ?_⟩
    simp [nf]
    rfl
  | add p p' hp hp' =>
    obtain ⟨q, hq⟩ := hp
    obtain ⟨q', hq'⟩ := hp'
    refine ⟨q + q', ?_⟩
    rw [map_add, ← hq, ← hq']
    simp only [nf, Prod.fst_add, Prod.snd_add, map_add]
    ring
  | mul_X p x hp =>
    obtain ⟨⟨q0, q1⟩, hq⟩ := hp
    obtain ⟨g, i, j⟩ := x
    have hgen : Ideal.Quotient.mk (slRepIdeal K 2 ℤˣ) (X (g, i, j)) =
        (universalRep K 2 ℤˣ g : Matrix (Fin 2) (Fin 2) (SLRepRing K 2 ℤˣ)) i j := rfl
    rw [map_mul, ← hq, hgen]
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [map_one, SpecialLinearGroup.coe_one, Matrix.one_apply]
      split_ifs
      · exact ⟨(q0, q1), by rw [mul_one]⟩
      · exact ⟨(0, 0), by simp [nf]⟩
    · simp only [nf, hM]
      clear hgen
      fin_cases i <;> fin_cases j
      · refine ⟨(q0 + X 0 * X 1 * q1, q0 + q1), ?_⟩
        simp only [map_add, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
        change _ = _ * M 0 0
        linear_combination (aeval ![M 0 1, M 1 0] q0 +
          M 0 1 * M 1 0 * aeval ![M 0 1, M 1 0] q1) * h2 - aeval ![M 0 1, M 1 0] q1 * h00
      · refine ⟨(q0 * X 0, q1 * X 0), ?_⟩
        simp only [map_mul, aeval_X, Matrix.cons_val_zero]
        change _ = _ * M 0 1
        ring
      · refine ⟨(q0 * X 1, q1 * X 1), ?_⟩
        simp only [map_mul, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
        change _ = _ * M 1 0
        ring
      · refine ⟨(q0 + X 0 * X 1 * q1, q0 + q1), ?_⟩
        simp only [map_add, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
        change _ = _ * M 1 1
        rw [htr]
        linear_combination (aeval ![M 0 1, M 1 0] q0 +
          M 0 1 * M 1 0 * aeval ![M 0 1, M 1 0] q1) * h2 - aeval ![M 0 1, M 1 0] q1 * h00

end NormalForm

section Generic

variable (K : Type*) [Field K] [CharP K 2]

/-- The classifying map of the generic involution `!![1 + sz, s²; z², 1 + sz]` over `K[s, z]`. -/
private def generic : SLRepRing K 2 ℤˣ →ₐ[K] MvPolynomial (Fin 2) K :=
  SLRepRing.lift (invRep (X 0) (X 1))

private theorem generic_nf (q : MvPolynomial (Fin 2) K × MvPolynomial (Fin 2) K) :
    generic K (nf K q) = expand 2 q.1 + X 0 * X 1 * expand 2 q.2 := by
  have hπ : (generic K).comp (aeval
      ![(universalRep K 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing K 2 ℤˣ)) 0 1,
        (universalRep K 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing K 2 ℤˣ)) 1 0]) =
      expand 2 := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, aeval_X, expand_X]
    fin_cases i
    · change generic K
        ((universalRep K 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing K 2 ℤˣ)) 0 1) = X 0 ^ 2
      rw [generic, lift_entry, invRep, ofInvolution_neg_one]
      rfl
    · change generic K
        ((universalRep K 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing K 2 ℤˣ)) 1 0) = X 1 ^ 2
      rw [generic, lift_entry, invRep, ofInvolution_neg_one]
      rfl
  have hx : generic K
      ((universalRep K 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing K 2 ℤˣ)) 0 0 + 1) =
      X 0 * X 1 := by
    rw [map_add, map_one, generic, lift_entry, invRep, ofInvolution_neg_one]
    simp only [invMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    linear_combination CharTwo.two_eq_zero (R := MvPolynomial (Fin 2) K)
  rw [nf, map_add, map_mul, hx, ← AlgHom.comp_apply, ← AlgHom.comp_apply, hπ]

omit [CharP K 2] in
private theorem expand_add_eq_zero {q₀ q₁ : MvPolynomial (Fin 2) K}
    (h : expand 2 q₀ + X 0 * X 1 * expand 2 q₁ = 0) : q₀ = 0 ∧ q₁ = 0 := by
  have h₀ : q₀ = 0 := by
    ext m
    have hm := congrArg (coeff (2 • m)) h
    have h' : coeff (2 • m) (X 0 * X 1 * expand 2 q₁) = 0 := by
      rw [mul_assoc, coeff_X_mul']
      split_ifs with h0
      · rw [coeff_X_mul']
        split_ifs
        · refine coeff_expand_of_not_dvd (i := 0) _ ?_
          have : m 0 ≠ 0 := by simpa using h0
          simp
          omega
        · rfl
      · rfl
    rwa [coeff_add, coeff_expand_smul 2 two_ne_zero, h', add_zero] at hm
  subst h₀
  rw [map_zero, zero_add] at h
  exact ⟨rfl, (expand_eq_zero two_pos).1
    ((mul_eq_zero.1 h).resolve_left (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)))⟩

/-- The generic involution detects every function on representations. -/
private theorem generic_injective : Function.Injective (generic K) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨q, rfl⟩ := nf_surjective K y
  rw [generic_nf] at hy
  obtain ⟨h₀, h₁⟩ := expand_add_eq_zero K hy
  simp [nf, h₀, h₁]

private theorem eval_generic (v : Fin 2 → K) (f : SLRepRing K 2 ℤˣ) :
    eval v (generic K f) = SLRepRing.lift (invRep (v 0) (v 1)) f := by
  have key : (aeval v).comp (generic K) = SLRepRing.lift (invRep (v 0) (v 1)) :=
    hom_ext fun g i j => by
      rw [AlgHom.comp_apply, generic, lift_entry, lift_entry]
      simpa using map_invRep (eval v) (X 0) (X 1) g i j
  exact DFunLike.congr_fun key f

variable {K} in
/-- Over a field of characteristic two, the involutions attached to `(s, z)` with `s ≠ 0` are all
conjugate to the one attached to `(1, 0)`. -/
private theorem exists_conjRep_invRep {s : K} (hs : s ≠ 0) (z : K) :
    ∃ A : GL (Fin 2) K, conjRep A (invRep s z) = invRep 1 0 := by
  have hdet : (!![s, 0; z, s⁻¹] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]
    simp [hs]
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hdet, units_int_hom_ext (Subtype.ext ?_)⟩
  generalize hA : GeneralLinearGroup.mkOfDetNeZero _ hdet = A
  have hB : ((GeneralLinearGroup.map (algebraMap K K) A : GL (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) = !![s, 0; z, s⁻¹] := by
    rw [← hA]
    rfl
  have hcomm : (invRep s z (-1) : Matrix (Fin 2) (Fin 2) K) * !![s, 0; z, s⁻¹] =
      !![s, 0; z, s⁻¹] * (invRep (1 : K) 0 (-1) : Matrix (Fin 2) (Fin 2) K) := by
    rw [invRep, invRep, ofInvolution_neg_one, ofInvolution_neg_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [invMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (s ^ 2 * z) * h2
    · rw [sq, mul_assoc, mul_inv_cancel₀ hs, mul_one]
    · linear_combination (s * z ^ 2) * h2
    · rw [add_mul, one_mul, mul_right_comm, mul_inv_cancel₀ hs, one_mul, add_comm]
  change (((GeneralLinearGroup.map (algebraMap K K) A)⁻¹ : GL (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) * (invRep s z (-1) : Matrix (Fin 2) (Fin 2) K) *
      ((GeneralLinearGroup.map (algebraMap K K) A : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
    (invRep (1 : K) 0 (-1) : Matrix (Fin 2) (Fin 2) K)
  rw [mul_assoc, hB, hcomm, ← hB, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_mul]

end Generic

/-- Over an infinite field of characteristic two, the invariant functions on the
`SL₂`-representations of the group of order two are the constants, although the representation
ring itself is two-dimensional (`K[b, c][x] / (x² - bc)`). -/
theorem characterRing_units_int_eq_bot (K : Type*) [Field K] [CharP K 2] [Infinite K] :
    characterRing K 2 ℤˣ = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  have key : generic K f = C (SLRepRing.lift (invRep (1 : K) 0) f) := by
    have h0 : X 0 * (generic K f - C (SLRepRing.lift (invRep (1 : K) 0) f)) = 0 :=
      MvPolynomial.funext fun v => by
        rw [map_mul, eval_X, map_sub, eval_C, map_zero, eval_generic]
        rcases eq_or_ne (v 0) 0 with hv | hv
        · rw [hv, zero_mul]
        · obtain ⟨A, hA⟩ := exists_conjRep_invRep hv (v 1)
          rw [← hA, lift_conjRep_of_mem _ A hf, sub_self, mul_zero]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (X_ne_zero 0))
  refine Algebra.mem_bot.2 ⟨SLRepRing.lift (invRep (1 : K) 0) f, generic_injective K ?_⟩
  rw [key, AlgHom.commutes]
  rfl

end Skein
