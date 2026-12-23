import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Integral
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.RootOfUnity
import Canon.Other.Proofs.QuantumInvariant.HabiroRing
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Cell
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogExponent

/-!
# Interpolation of the summand of a q-Pochhammer sum

A summand of the Kashaev invariant of a small knot is a product of powers of symbols `(q)_L` at
`q = exp (2π i / N)`, the index `L` affine in the summation indices `k` and in `N`, and a Gaussian
phase.  Through Faddeev's quantum dilogarithm it is the exponential of a holomorphic function of
level `N` at the cell centre `(k + 1/2) / N`, and that function is `N` times the potential plus a
series in `1/N`, uniformly on compact sets.

## Main definitions

* `VolumeConjecture.Expansion.DilogTerm`, `VolumeConjecture.Expansion.DilogData`: the data.
* `DilogData.summand`, `DilogData.potential`, `DilogData.exponent`, `DilogData.expCoeff`.

## Main results

* `DilogData.summand_eq`: the summand is the interpolation at the cell centre.
* `DilogData.hasExponentExpansion_exponent`: the uniform expansion of the exponent.
-/

noncomputable section

open Complex Finset Canon Canon.QuantumDilog
open Canon.FiveTwo (strip isOpen_strip)

namespace VolumeConjecture.Expansion

/-- The symbol `(q)_L` to the power `sign`, where `L = coeff · k + atN N + offset`. -/
structure DilogTerm (n : ℕ) where
  /-- The exponent of the symbol. -/
  sign : ℤ
  /-- The linear part of the index. -/
  coeff : Fin n → ℤ
  /-- The coefficient of `N` in the index. -/
  atN : ℤ
  /-- The constant part of the index. -/
  offset : ℤ

/-- The data of a q-Pochhammer sum in `n` indices: its symbols and the phase
`exp (2π i (k · quad k + (N linN + lin) · k) / N)`. -/
structure DilogData (n : ℕ) where
  /-- The number of symbols. -/
  numTerms : ℕ
  /-- The symbols. -/
  term : Fin numTerms → DilogTerm n
  /-- The quadratic part of the phase. -/
  quad : Fin n → Fin n → ℚ
  /-- The linear part of the phase that is multiplied by `N`. -/
  linN : Fin n → ℚ
  /-- The linear part of the phase. -/
  lin : Fin n → ℚ

variable {n : ℕ} {N : ℕ}

namespace DilogTerm

variable (T : DilogTerm n)

/-- The index of the symbol. -/
def index (N : ℕ) (k : Fin n → ℤ) : ℤ := ∑ i, T.coeff i * k i + T.atN * N + T.offset

/-- The argument of the dilogarithm of the symbol. -/
def arg (z : Fin n → ℂ) : ℂ := ∑ i, (T.coeff i : ℂ) * z i + T.atN

/-- The displacement of the argument, in units of `1 / N`. -/
def shift : ℂ := ((2 * T.offset + 1 - ∑ i, T.coeff i : ℤ) : ℂ) / 2

theorem differentiable_arg : Differentiable ℂ T.arg := by
  unfold arg
  fun_prop

/-- At a cell centre the displaced argument is the half-integral point of the index. -/
theorem arg_cellCenter (hN : 0 < N) (k : Fin n → ℤ) :
    T.arg (complexPoint (cellCenter N k) 0) + T.shift / N =
      (2 * (T.index N k : ℂ) + 1) / (2 * N) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have e : ∑ i, (T.coeff i : ℂ) * complexPoint (cellCenter N k) 0 i =
      (∑ i, (T.coeff i : ℂ) * (2 * (k i : ℂ) + 1)) / (2 * N) := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by simp [cellCenter, mul_div_assoc]
  rw [arg, shift, e, index]
  push_cast
  simp only [mul_add, mul_one, sum_add_distrib, mul_left_comm _ (2 : ℂ), ← mul_sum]
  field_simp
  ring

end DilogTerm

namespace DilogData

variable (D : DilogData n)

/-- The indices of the sum: those in the box `0 ≤ k < N` with all symbols in range. -/
def indices (N : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) N).filter fun k =>
    ∀ j, 0 ≤ (D.term j).index N k ∧ (D.term j).index N k < N

/-- The numerator of the phase. -/
def phase (N : ℕ) (k : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, (D.quad i j : ℂ) * k i * k j + ∑ i, (N * (D.linN i : ℂ) + D.lin i) * k i

/-- The summand at the index `k`. -/
def summand (N : ℕ) (k : Fin n → ℤ) : ℂ :=
  (∏ j, qPochhammer (root N) ((D.term j).index N k).toNat ^ (D.term j).sign) *
    exp (2 * Real.pi * I / N * D.phase N fun i => (k i : ℂ))

/-- The potential, normalised by the value of the dilogarithm at `1/2`. -/
def potential (z : Fin n → ℂ) : ℂ :=
  -∑ j, ((D.term j).sign : ℂ) * (dilog ((D.term j).arg z) - dilog (1 / 2)) +
    2 * Real.pi * I * (∑ i, ∑ j, (D.quad i j : ℂ) * z i * z j + ∑ i, (D.linN i : ℂ) * z i)

/-- The domain of the potential. -/
def domain : Set (Fin n → ℂ) := {z | ∀ j, (D.term j).arg z ∈ strip}

/-- The exponent of level `N`. -/
def exponent (N : ℕ) (z : Fin n → ℂ) : ℂ :=
  -∑ j, ((D.term j).sign : ℂ) *
      (qdilog N ((D.term j).arg z + (D.term j).shift / N) - N * dilog (1 / 2)) +
    2 * Real.pi * I / N * D.phase N fun i => N * z i - 1 / 2

/-- The factor common to all summands. -/
def prefactor (N : ℕ) : ℂ :=
  exp ((∑ j, ((D.term j).sign : ℂ)) * (qdilog N (1 / (2 * N)) - N * dilog (1 / 2)))

/-- The phase part of the coefficient of `N⁻ⁱ` of the exponent. -/
def phaseCoeff : ℕ → (Fin n → ℂ) → ℂ
  | 0, z => 2 * Real.pi * I * (-(∑ i, ∑ j, (D.quad i j : ℂ) * (z i + z j)) / 2 +
      ∑ i, ((D.lin i : ℂ) * z i - (D.linN i : ℂ) / 2))
  | 1, _ => 2 * Real.pi * I * ((∑ i, ∑ j, (D.quad i j : ℂ)) / 4 - (∑ i, (D.lin i : ℂ)) / 2)
  | _ + 2, _ => 0

/-- The coefficient of `N⁻ⁱ` of the exponent. -/
def expCoeff (i : ℕ) (z : Fin n → ℂ) : ℂ :=
  -∑ j, ((D.term j).sign : ℂ) *
      translateCoeff (D.term j).shift dilog dilogCoeff i ((D.term j).arg z) +
    D.phaseCoeff i z

theorem isOpen_domain : IsOpen D.domain := by
  simp only [domain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_strip.preimage (D.term j).differentiable_arg.continuous

/-- The potential is holomorphic. -/
theorem differentiableOn_potential : DifferentiableOn ℂ D.potential D.domain :=
  ((DifferentiableOn.fun_sum fun j _ => ((differentiableOn_dilog.comp
    (D.term j).differentiable_arg.differentiableOn
      fun z (hz : z ∈ D.domain) => hz j).sub_const _).const_mul _).neg).add
      (Differentiable.differentiableOn (by fun_prop))

/-- The coefficients of the exponent are holomorphic. -/
theorem differentiableOn_expCoeff (i : ℕ) : DifferentiableOn ℂ (D.expCoeff i) D.domain := by
  refine ((DifferentiableOn.fun_sum fun j _ => ((differentiableOn_translateCoeff isOpen_strip
      differentiableOn_dilog differentiableOn_dilogCoeff _ i).comp
    (D.term j).differentiable_arg.differentiableOn
      fun z (hz : z ∈ D.domain) => hz j).const_mul _).neg).add
      (Differentiable.differentiableOn ?_)
  rcases i with - | - | i <;> unfold phaseCoeff <;> fun_prop

/-- A summand whose symbols are in range is the interpolation at its cell centre. -/
theorem summand_eq_of_index (hN : N ≠ 0) {k : Fin n → ℤ}
    (hk : ∀ j, 0 ≤ (D.term j).index N k ∧ (D.term j).index N k < N) :
    D.summand N k = D.prefactor N * exp (D.exponent N (complexPoint (cellCenter N k) 0)) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hterm : ∀ j, qPochhammer (root N) ((D.term j).index N k).toNat ^ (D.term j).sign =
      exp (((D.term j).sign : ℂ) * (qdilog N (1 / (2 * N)) - N * dilog (1 / 2)) -
        ((D.term j).sign : ℂ) * (qdilog N ((D.term j).arg (complexPoint (cellCenter N k) 0) +
          (D.term j).shift / N) - N * dilog (1 / 2))) := fun j => by
    obtain ⟨h0, h1⟩ := hk j
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hm, Int.toNat_natCast, qPochhammer, root, prod_one_sub_eq (by omega), ← exp_int_mul,
      (D.term j).arg_cellCenter (Nat.pos_of_ne_zero hN), hm, Int.cast_natCast]
    congr 1
    ring
  have hphase : (fun i => (N : ℂ) * complexPoint (cellCenter N k) 0 i - 1 / 2) =
      fun i => (k i : ℂ) := by
    funext i
    simp [cellCenter]
    field_simp
    ring
  rw [summand, prod_congr rfl fun j _ => hterm j, ← exp_sum, ← exp_add, prefactor, ← exp_add,
    exponent, hphase, sum_sub_distrib, ← sum_mul]
  congr 1
  ring

/-- A summand is the interpolation at its cell centre. -/
theorem summand_eq {k : Fin n → ℤ} (hk : k ∈ D.indices N) :
    D.summand N k = D.prefactor N * exp (D.exponent N (complexPoint (cellCenter N k) 0)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · obtain ⟨h, h'⟩ := mem_filter.1 hk
    rcases n.eq_zero_or_pos with rfl | hn
    · rcases isEmpty_or_nonempty (Fin D.numTerms) with hj | ⟨⟨j⟩⟩
      · simp [summand, prefactor, exponent, phase]
      · have := h' j; omega
    · have := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 h ⟨0, hn⟩); omega
  exact D.summand_eq_of_index hN (mem_filter.1 hk).2

/-- On a compact subset of the domain the displaced arguments eventually lie in the strip. -/
theorem eventually_arg_add_mem {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hKU : K ⊆ D.domain) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ z ∈ K, ∀ j, (D.term j).arg z + (D.term j).shift / N ∈ strip := by
  filter_upwards [Filter.eventually_all.2 fun j => eventually_add_div_mem isOpen_strip
    (hK.image (D.term j).differentiable_arg.continuous)
    (Set.image_subset_iff.2 fun z hz => hKU hz j) (D.term j).shift] with N hN z hz j
  exact hN j _ ⟨z, hz, rfl⟩

/-- The exponent is eventually holomorphic on a set inside a compact subset of the domain. -/
theorem eventually_differentiableOn_exponent {U K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKU : K ⊆ D.domain) (hUK : U ⊆ K) :
    ∀ᶠ N : ℕ in Filter.atTop, DifferentiableOn ℂ (D.exponent N) U := by
  filter_upwards [D.eventually_arg_add_mem hK hKU, Filter.eventually_gt_atTop 0] with N hN hN0
  have hq : DifferentiableOn ℂ (qdilog N) strip := levelDilog_natCast N ▸
    differentiableOn_levelDilog (Nat.one_le_cast.2 hN0)
  exact ((DifferentiableOn.fun_sum fun j _ => ((hq.comp
    (((D.term j).differentiable_arg.add_const _).differentiableOn)
    fun z hz => hN z (hUK hz) j).sub_const _).const_mul _).neg).add
      (Differentiable.differentiableOn (by unfold phase; fun_prop))

/-- The phase at a cell centre is `N` times its limit plus two corrections. -/
theorem two_pi_I_div_mul_phase (hN : 0 < N) (z : Fin n → ℂ) :
    2 * Real.pi * I / N * D.phase N (fun i => N * z i - 1 / 2) =
      N * (2 * Real.pi * I * (∑ i, ∑ j, (D.quad i j : ℂ) * z i * z j +
        ∑ i, (D.linN i : ℂ) * z i)) + D.phaseCoeff 0 z + D.phaseCoeff 1 0 / N := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h2 : ∑ i, ∑ j, (D.quad i j : ℂ) * (N * z i - 1 / 2) * (N * z j - 1 / 2) =
      (N : ℂ) ^ 2 * (∑ i, ∑ j, (D.quad i j : ℂ) * z i * z j) -
        N * (∑ i, ∑ j, (D.quad i j : ℂ) * (z i + z j)) / 2 +
          (∑ i, ∑ j, (D.quad i j : ℂ)) / 4 := by
    simp only [mul_sum, sum_div, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h1 : ∑ i, (N * (D.linN i : ℂ) + D.lin i) * (N * z i - 1 / 2) =
      (N : ℂ) ^ 2 * (∑ i, (D.linN i : ℂ) * z i) +
        N * (∑ i, ((D.lin i : ℂ) * z i - (D.linN i : ℂ) / 2)) - (∑ i, (D.lin i : ℂ)) / 2 := by
    simp only [mul_sum, sum_div, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [phase, phaseCoeff, h1, h2]
  field_simp
  ring

/-- The exponent is `N` times the potential plus the series of the coefficients. -/
theorem hasExponentExpansion_exponent :
    HasExponentExpansion D.domain D.exponent D.potential D.expCoeff := by
  have hterm := fun j => (((hasExponentExpansion_qdilog.shift isOpen_strip differentiableOn_dilog
    differentiableOn_dilogCoeff (D.term j).shift).comp
      (D.term j).differentiable_arg.continuous.continuousOn
      fun z (hz : z ∈ D.domain) => hz j).sub
        (hasExponentExpansion_mul_add D.domain (fun _ => dilog (1 / 2)) 0)).const_mul
          ((D.term j).sign : ℂ)
  have hphase := (hasExponentExpansion_mul_add D.domain
    (fun z => 2 * Real.pi * I *
      (∑ i, ∑ j, (D.quad i j : ℂ) * z i * z j + ∑ i, (D.linN i : ℂ) * z i))
    (D.phaseCoeff 0)).add (hasExponentExpansion_const_div D.domain (D.phaseCoeff 1 0))
  refine (((HasExponentExpansion.sum univ fun j _ => hterm j).const_mul (-1)).add hphase).congr
    ?_ ?_ fun i => ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with N hN z _
    simp only [exponent, D.two_pi_I_div_mul_phase hN z, Pi.zero_apply, add_zero, neg_one_mul]
  · intro z _
    simp only [potential, Pi.zero_apply, neg_one_mul, add_zero]
  · intro z _
    rcases i with - | - | i <;> simp [expCoeff, phaseCoeff]

end DilogData

end VolumeConjecture.Expansion

end
