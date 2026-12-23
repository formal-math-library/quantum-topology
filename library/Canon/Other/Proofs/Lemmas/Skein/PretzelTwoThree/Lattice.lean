import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.Columns
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The two lattices of curves at the top of the pretzel model

At the top level the graph curves form a family in two integers, the turns in `y` and in `z`, and
the curves made from the meridian form a family in one. Resolving the crossings with the core
loops gives linear recursions in these integers, both when a core is outer and when it is inner.
So the values of all the curves beside any monomial of the cores are given by four values of graph
curves and two of meridian curves. Here `y` and `z` are the inner and the outer variable of
`R[X][X]` and `x` is a scalar.

## Main definitions

* `Canon.PretzelTwoThree.latticeSeq`
* `Canon.PretzelTwoThree.graphValue`, `Canon.PretzelTwoThree.graphBeside`
* `Canon.PretzelTwoThree.meridianValue`, `Canon.PretzelTwoThree.meridianBeside`
* `Canon.PretzelTwoThree.bandRelation`, `Canon.PretzelTwoThree.meridianRelation`

## Main results

* `Canon.PretzelTwoThree.bandRelation_X_mul`, `Canon.PretzelTwoThree.X_mul_bandRelation`: the
  twist recursions.
* `Canon.PretzelTwoThree.isTriangular_meridianRelation`
-/

noncomputable section

open Polynomial

namespace Canon.PretzelTwoThree

section latticeSeq

variable {S : Type*} [CommRing S] (t : Sˣ) (z : S) (s : ℤ → S) (a b : S)

/-- The values at `k` and `k + 1` of the sequence `latticeSeq`. -/
def latticeUp : ℕ → S × S
  | 0 => (a, b)
  | k + 1 =>
    ((latticeUp k).2, t * (z * (latticeUp k).2 - t * (latticeUp k).1 - s (k + 1)))

/-- The values at `-k` and `-k + 1` of the sequence `latticeSeq`. -/
def latticeDown : ℕ → S × S
  | 0 => (a, b)
  | k + 1 =>
    (↑t⁻¹ * (z * (latticeDown k).1 - ↑t⁻¹ * (latticeDown k).2 - s (-k)), (latticeDown k).1)

/-- The sequence `u` in an integer with `u 0 = a`, `u 1 = b` and
`z * u k = t⁻¹ * u (k + 1) + t * u (k - 1) + s k`. -/
def latticeSeq : ℤ → S
  | (k : ℕ) => (latticeUp t z s a b k).1
  | Int.negSucc k => (latticeDown t z s a b (k + 1)).1

theorem latticeSeq_zero : latticeSeq t z s a b 0 = a := rfl

theorem latticeSeq_one : latticeSeq t z s a b 1 = b := rfl

theorem latticeSeq_recursion (k : ℤ) :
    z * latticeSeq t z s a b k =
      ↑t⁻¹ * latticeSeq t z s a b (k + 1) + t * latticeSeq t z s a b (k - 1) + s k := by
  rcases k with (_ | k) | k
  · show z * a = ↑t⁻¹ * b + t * (↑t⁻¹ * (z * a - ↑t⁻¹ * b - s (-0))) + s 0
    rw [← mul_assoc (t : S), Units.mul_inv, neg_zero]
    ring
  · rw [show Int.ofNat (k + 1) + 1 = ((k + 2 : ℕ) : ℤ) by simp; ring,
      show Int.ofNat (k + 1) - 1 = ((k : ℕ) : ℤ) by simp,
      show Int.ofNat (k + 1) = ((k + 1 : ℕ) : ℤ) from rfl]
    show z * (latticeUp t z s a b k).2 = ↑t⁻¹ * (t * (z * (latticeUp t z s a b k).2 -
      t * (latticeUp t z s a b k).1 - s (k + 1))) + t * (latticeUp t z s a b k).1 + s (k + 1)
    rw [← mul_assoc (↑t⁻¹ : S), Units.inv_mul]
    ring
  · have h : latticeSeq t z s a b (Int.negSucc k + 1) = (latticeDown t z s a b (k + 1)).2 := by
      rcases k with - | k <;> rfl
    rw [h, show Int.negSucc k - 1 = Int.negSucc (k + 1) by omega,
      show Int.negSucc k = -((k + 1 : ℕ) : ℤ) from rfl]
    show z * (latticeDown t z s a b (k + 1)).1 = ↑t⁻¹ * (latticeDown t z s a b (k + 1)).2 +
      t * (↑t⁻¹ * (z * (latticeDown t z s a b (k + 1)).1 -
        ↑t⁻¹ * (latticeDown t z s a b (k + 1)).2 - s (-((k + 1 : ℕ) : ℤ)))) + s (-((k + 1 : ℕ) : ℤ))
    rw [← mul_assoc (t : S), Units.mul_inv]
    ring

end latticeSeq

variable {R : Type*} [CommRing R]

/-- A unit of the scalars as a unit of the polynomials in the two variables. -/
def scalarUnit (A : Rˣ) : R[X][X]ˣ := Units.map (C.comp C : R →+* R[X][X]).toMonoidHom A

variable (A : Rˣ) (x : R)

/-- The value of the loop that bounds a disc. -/
def loopValue : R[X][X] := C (C (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2))

/-- The values of the graph curves with `i` turns in `y` and `j` turns in `z`. -/
def graphValue (i j : ℤ) : R[X][X] :=
  let p a b := latticeSeq (scalarUnit A) (C X : R[X][X]) (fun _ => 0) a b i
  let q a b := latticeSeq (scalarUnit A) (X : R[X][X]) (fun _ => 0) a b j
  p 1 0 * (q 1 0 * loopValue A + q 0 1 * (C (C (-(A : R) ^ 3)) * X)) +
    p 0 1 * (q 1 0 * (C (C (-(A : R) ^ 3)) * C X) +
      q 0 1 * (C (C (-(A : R) ^ 4)) * (C X * X) + C (C (-(A : R) ^ 2 * x))))

/-- The shifts of the turns that a monomial of inner cores makes. -/
def coreShift : R[X][X] →ₐ[R] AddMonoidAlgebra R (ℤ × ℤ) :=
  aevalTower (aeval (AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) (A : R) +
      AddMonoidAlgebra.single (-1, 0) (↑A⁻¹ : R)))
    (AddMonoidAlgebra.single ((0, 1) : ℤ × ℤ) (A : R) +
      AddMonoidAlgebra.single (0, -1) (↑A⁻¹ : R))

/-- The values near `v` of the graph curves, paired with shifts of the turns. -/
def graphPairing (v : ℤ × ℤ) : AddMonoidAlgebra R (ℤ × ℤ) →ₗ[R] R[X][X] :=
  (Finsupp.linearCombination R fun d : ℤ × ℤ => graphValue A x (v + d).1 (v + d).2).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The values of the graph curves beside inner cores. -/
def graphBeside (v : ℤ × ℤ) : R[X][X] →ₗ[R] R[X][X] :=
  (graphPairing A x v).comp (coreShift A).toLinearMap

/-- The band relation at the parameter `n`. -/
def bandRelation (n : ℤ) : R[X][X] →ₗ[R] R[X][X] :=
  ((↑A⁻¹ : R) * x) • graphBeside A x (n - 1, 1) + (A : R) • graphBeside A x (n - 2, 2) -
    graphBeside A x (n - 3, 2)

variable {A x}

theorem graphPairing_single (v d : ℤ × ℤ) (c : R) :
    graphPairing A x v (AddMonoidAlgebra.single d c) =
      c • graphValue A x (v + d).1 (v + d).2 :=
  by simp [graphPairing]

theorem graphPairing_single_mul (v d : ℤ × ℤ) (c : R) (g : AddMonoidAlgebra R (ℤ × ℤ)) :
    graphPairing A x v (AddMonoidAlgebra.single d c * g) = c • graphPairing A x (v + d) g := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [mul_add, map_add, hf, hg, map_add, smul_add]
  | single e r =>
    rw [AddMonoidAlgebra.single_mul_single, graphPairing_single, graphPairing_single, add_assoc,
      mul_smul]

theorem graphValue_succ (i j : ℤ) :
    C X * graphValue A x i j =
      C (C (↑A⁻¹ : R)) * graphValue A x (i + 1) j + C (C (A : R)) * graphValue A x (i - 1) j := by
  have h := fun a b => latticeSeq_recursion (scalarUnit A) (C X : R[X][X]) (fun _ => 0) a b i
  simp only [graphValue, mul_add, ← mul_assoc (C X : R[X][X]), h, add_zero]
  simp only [scalarUnit, Units.coe_map, Units.coe_map_inv, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply]
  ring

theorem graphBeside_X_mul (v : ℤ × ℤ) (f : R[X][X]) :
    graphBeside A x v (C X * f) = (A : R) • graphBeside A x (v + (1, 0)) f +
      (↑A⁻¹ : R) • graphBeside A x (v + (-1, 0)) f := by
  simp only [graphBeside, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  rw [show coreShift A (C X) = AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) (A : R) +
      AddMonoidAlgebra.single (-1, 0) (↑A⁻¹ : R) by simp [coreShift],
    add_mul, map_add, graphPairing_single_mul, graphPairing_single_mul]

theorem X_mul_graphBeside (v : ℤ × ℤ) (f : R[X][X]) :
    C X * graphBeside A x v f = (↑A⁻¹ : R) • graphBeside A x (v + (1, 0)) f +
      (A : R) • graphBeside A x (v + (-1, 0)) f := by
  simp only [graphBeside, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  generalize coreShift A f = g
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, mul_add, hf, hg, smul_add]; abel
  | single e r =>
    have e₁ : v + (1, 0) + e = ((v + e).1 + 1, (v + e).2) :=
      Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)
    have e₂ : v + (-1, 0) + e = ((v + e).1 - 1, (v + e).2) :=
      Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)
    rw [graphPairing_single, graphPairing_single, graphPairing_single, mul_smul_comm,
      graphValue_succ, e₁, e₂, smul_add, smul_comm (↑A⁻¹ : R) r, smul_comm (A : R) r]
    simp only [Algebra.smul_def]
    rfl

/-- The twist recursion of the band relation in its argument. -/
theorem bandRelation_X_mul (n : ℤ) (f : R[X][X]) :
    bandRelation A x n (C X * f) = (A : R) • bandRelation A x (n + 1) f +
      (↑A⁻¹ : R) • bandRelation A x (n - 1) f := by
  simp only [bandRelation, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    graphBeside_X_mul, Prod.mk_add_mk, add_zero, smul_add, smul_sub]
  ring_nf
  module

/-- The twist recursion of the band relation under multiplication by `y`. -/
theorem X_mul_bandRelation (n : ℤ) (f : R[X][X]) :
    C X * bandRelation A x n f = (A : R) • bandRelation A x (n - 1) f +
      (↑A⁻¹ : R) • bandRelation A x (n + 1) f := by
  simp only [bandRelation, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    mul_sub, mul_add, mul_smul_comm, X_mul_graphBeside, Prod.mk_add_mk, add_zero, smul_add,
    smul_sub]
  ring_nf
  module

variable (A x)

/-- The sum of the two states with two components, by the parity of the meridian curve. -/
def pairValue (k : ℤ) : R[X][X] :=
  if Even k then C (C (x ^ 2) + X ^ 2) else C (C (2 * x) * X)

/-- The values of the meridian curves. -/
def meridianValue (k : ℤ) : R[X][X] :=
  latticeSeq (scalarUnit (A ^ 2)) X (fun i => pairValue x (i - 3)) (loopValue A)
    (C (C (-(A : R) ^ 4)) * X + C (C (-(A : R) ^ 2 * x) * X)) (k + 3)

/-- The values of the meridian curves beside powers of the inner core `z`. -/
def meridianBeside : ℤ → ℕ → R[X][X]
  | k, 0 => meridianValue A x k
  | k, b + 1 => C (C ((A : R) ^ 2)) * meridianBeside (k + 1) b +
      C (C ((↑A⁻¹ : R) ^ 2)) * meridianBeside (k - 1) b + pairValue x k * X ^ b

/-- The meridian relation beside a power of the inner core `z`. -/
def meridianRelation (b : ℕ) : R[X][X] := meridianBeside A x 0 b - C (C x) * X ^ b

variable {A x}

theorem meridianValue_succ (k : ℤ) :
    meridianValue A x (k + 1) = C (C ((A : R) ^ 2)) *
      (X * meridianValue A x k - C (C ((A : R) ^ 2)) * meridianValue A x (k - 1) - pairValue x k) :=
          by
  have h := latticeSeq_recursion (scalarUnit (A ^ 2)) (X : R[X][X]) (fun i => pairValue x (i - 3))
    (loopValue A) (C (C (-(A : R) ^ 4)) * X + C (C (-(A : R) ^ 2 * x) * X)) (k + 3)
  rw [add_sub_cancel_right, show k + 3 + 1 = k + 1 + 3 by ring,
    show k + 3 - 1 = k - 1 + 3 by ring] at h
  change X * meridianValue A x k = _ * meridianValue A x (k + 1) +
    _ * meridianValue A x (k - 1) + _ at h
  have e : ((scalarUnit (A ^ 2) : R[X][X]ˣ) : R[X][X]) = C (C ((A : R) ^ 2)) := by simp [scalarUnit]
  rw [← e, h]
  linear_combination (-meridianValue A x (k + 1)) * (scalarUnit (A ^ 2) : R[X][X]ˣ).mul_inv

theorem natDegree_pairValue (k : ℤ) : (pairValue x k).natDegree = 0 := by
  unfold pairValue
  split_ifs <;> exact natDegree_C _

theorem natDegree_meridianValue_le (k : ℤ) :
    (meridianValue A x k).natDegree ≤ (k + 3).natAbs ∧
      (-2 ≤ k → IsUnit ((meridianValue A x k).coeff (k + 3).natAbs)) := by
  have h0 : meridianValue A x (-3) = loopValue A := rfl
  have h1 : meridianValue A x (-2) =
      C (C (-(A : R) ^ 4)) * X + C (C (-(A : R) ^ 2 * x) * X) := rfl
  have hdeg : ∀ (c : R[X]) (f g h : R[X][X]) (d : ℕ), f.natDegree ≤ d → g.natDegree ≤ d + 1 →
      h.natDegree ≤ d + 1 → (C c * (X * f - g - h)).natDegree ≤ d + 1 := fun c f g h d hf hg hh =>
    (natDegree_C_mul_le _ _).trans
        ((natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_mul_le.trans (by have := natDegree_X_le (R := R[X]); omega)) hg)) hh))
  have up : ∀ d : ℕ, (meridianValue A x (d - 3)).natDegree ≤ d ∧
      (meridianValue A x (d + 1 - 3)).natDegree ≤ d + 1 ∧
      IsUnit ((meridianValue A x (d + 1 - 3)).coeff (d + 1)) := by
    intro d
    induction d with
    | zero =>
      rw [show ((0 : ℕ) : ℤ) - 3 = -3 by norm_num,
        show ((0 : ℕ) : ℤ) + 1 - 3 = -2 by norm_num, h0, h1]
      refine ⟨(natDegree_C _).le, (natDegree_add_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans natDegree_X_le) ((natDegree_C _).le.trans (by omega))), ?_⟩
      rw [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C, if_neg (by omega), add_zero]
      exact ((A.isUnit.pow 4).neg).map C
    | succ d ih =>
      obtain ⟨hd, hd1, hu⟩ := ih
      push_cast
      refine ⟨hd1, ?_⟩
      have hs := meridianValue_succ (A := A) (x := x) (d + 1 - 3)
      rw [show (d : ℤ) + 1 + 1 - 3 = (d + 1 - 3) + 1 by ring, hs,
        show (d : ℤ) + 1 - 3 - 1 = d - 3 by ring]
      refine ⟨hdeg _ _ _ _ _ hd1 ((natDegree_C_mul_le _ _).trans (by omega))
        (by rw [natDegree_pairValue]; omega), ?_⟩
      rw [coeff_C_mul, coeff_sub, coeff_sub, coeff_X_mul, coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega)), mul_zero, sub_zero,
        coeff_eq_zero_of_natDegree_lt (show (pairValue x ((d : ℤ) + 1 - 3)).natDegree < d + 1 + 1
          by rw [natDegree_pairValue]; omega), sub_zero]
      exact IsUnit.mul ((A.isUnit.pow 2).map C) hu
  refine ⟨?_, fun hk => ?_⟩
  · have down : ∀ d : ℕ, (meridianValue A x (-3 - d)).natDegree ≤ d ∧
        (meridianValue A x (-3 - d + 1)).natDegree ≤ d + 1 := by
      intro d
      induction d with
      | zero => exact ⟨by simpa using (up 0).1, by simpa using (up 0).2.1⟩
      | succ d ih =>
        obtain ⟨hd, hd1⟩ := ih
        push_cast
        rw [show (-3 : ℤ) - (d + 1) + 1 = -3 - d by ring,
          show (-3 : ℤ) - (d + 1) = -3 - d - 1 by ring]
        refine ⟨?_, hd.trans (by omega)⟩
        have hs := meridianValue_succ (A := A) (x := x) (-3 - d)
        have e : meridianValue A x (-3 - d - 1) = C (C ((↑A⁻¹ : R) ^ 2)) *
            (X * meridianValue A x (-3 - d) - C (C ((↑A⁻¹ : R) ^ 2)) * meridianValue A x
                (-3 - d + 1) -
              pairValue x (-3 - d)) := by
          have hu : C (C ((↑A⁻¹ : R) ^ 2)) * C (C ((A : R) ^ 2)) = (1 : R[X][X]) := by
            simp [← map_mul, ← mul_pow]
          linear_combination (C (C ((↑A⁻¹ : R) ^ 2)) * C (C ((↑A⁻¹ : R) ^ 2))) * hs +
            (C (C ((↑A⁻¹ : R) ^ 2)) * (X * meridianValue A x (-3 - d) - pairValue x (-3 - d)) -
              meridianValue A x (-3 - d - 1) *
                (1 + C (C ((↑A⁻¹ : R) ^ 2)) * C (C ((A : R) ^ 2)))) * hu
        rw [e]
        exact hdeg _ _ _ _ _ hd ((natDegree_C_mul_le _ _).trans hd1)
          (by rw [natDegree_pairValue]; omega)
    rcases le_or_gt (-3) k with h | h
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + 3 by omega)
      rw [hd, show k = (d : ℤ) - 3 by omega, Int.natAbs_natCast]
      exact (up d).1
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -3 - k by omega)
      rw [show k + 3 = -(d : ℤ) by omega, show k = -3 - (d : ℤ) by omega, Int.natAbs_neg,
        Int.natAbs_natCast]
      exact (down d).1
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + 2 by omega)
    rw [show k = (d : ℤ) + 1 - 3 by omega, show ((d : ℤ) + 1 - 3 + 3).natAbs = d + 1 by omega]
    exact (up d).2.2

theorem natDegree_meridianBeside_le (b : ℕ) (k : ℤ) :
    (meridianBeside A x k b).natDegree ≤ (k + 3).natAbs + b ∧
      (-2 ≤ k → IsUnit ((meridianBeside A x k b).coeff ((k + 3).natAbs + b))) := by
  induction b generalizing k with
  | zero => exact natDegree_meridianValue_le k
  | succ b ih =>
    have hp : (pairValue x k * X ^ b).natDegree ≤ b :=
      natDegree_mul_le.trans
        (by rw [natDegree_pairValue, zero_add]; exact natDegree_X_pow_le b)
    refine ⟨(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans ((ih _).1.trans (by omega)))
      ((natDegree_C_mul_le _ _).trans ((ih _).1.trans (by omega))))) (hp.trans (by omega))),
      fun hk => ?_⟩
    rw [meridianBeside, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega)), add_zero,
      coeff_eq_zero_of_natDegree_lt ((ih (k - 1)).1.trans_lt (by omega)), mul_zero, add_zero,
      show (k + 3).natAbs + (b + 1) = (k + 1 + 3).natAbs + b by omega]
    exact IsUnit.mul ((A.isUnit.pow 2).map C) ((ih (k + 1)).2 (by omega))

theorem isTriangular_meridianRelation : IsTriangular (meridianRelation A x) where
  natDegree_le b := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_meridianBeside_le b 0).1.trans (by omega))
    ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le b).trans (by omega))))
  isUnit_coeff b := by
    rw [meridianRelation, coeff_sub, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero,
      sub_zero, show b + 3 = ((0 : ℤ) + 3).natAbs + b by omega]
    exact (natDegree_meridianBeside_le b 0).2 (by norm_num)

end Canon.PretzelTwoThree

end
