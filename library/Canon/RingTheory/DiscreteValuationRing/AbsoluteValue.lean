import Canon.NumberTheory.AbsoluteValue.Basic
import Canon.NumberTheory.NumberField.SUnits.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.RingTheory.DiscreteValuationRing.Basic

noncomputable section

namespace AddValuation

variable {K : Type*} [Field K]

/-- A *discrete valuation* on the field `K`: an additive valuation `v : K → ℤ ∪ {∞}` (so a
homomorphism `K^× → ℤ` with `v(a + b) ≥ min(v a, v b)` and `v 0 = ∞`) that is nonzero on `K^×`.
See more: Stevenhagen, Number Rings, §2, prose after 2.17; normalised (surjective) case: Sharifi,
Algebraic Number Theory, Definition 2.3.6; Kindler and Rülling, Introductory course on ℓ-adic
sheaves and their ramification theory on curves, arXiv:1409.6899, Definition 3.1.
See more: Webb, A Course in Finite Group Representation Theory, p. 256, unnumbered.
Catalogue: nt-def-discrete-valuation. -/
def IsDiscreteIntValuation (v : AddValuation K (WithTop ℤ)) : Prop :=
  ∃ x : K, x ≠ 0 ∧ v x ≠ 0

/-- A discrete valuation `v : K → ℤ ∪ {∞}` is *normalised* if it is surjective, i.e. its value
group `v(K^×)` is all of `ℤ` (`ord`, e.g. `ord_p`); in particular it is nonzero on `K^×`.
See more: Stevenhagen, Number Rings, §2, prose after 2.17; normalised (surjective) case: Sharifi,
Algebraic Number Theory, Definition 2.3.6; Kindler and Rülling, Introductory course on ℓ-adic
sheaves and their ramification theory on curves, arXiv:1409.6899, Definition 3.1.
See more: Sutherland, MIT 18.785 Number theory I, Definition 1.10, unnumbered.
Catalogue: nt-def-normalized-discrete-valuation. -/
def IsNormalized (v : AddValuation K (WithTop ℤ)) : Prop :=
  Function.Surjective v

/-- The nonarchimedean absolute value `|a| = (1/e)^{ord a}` (`|0| = 0`) attached to a valuation
`ord : K → ℤ ∪ {∞}` and a real base `e > 1`: Canon's `AddValuation.toAbsoluteValue` at `c = e⁻¹`
for `ord` read in `ℝ ∪ {∞}`.
See more: Sharifi, Algebraic Number Theory, Lemma 5.2.12.
Catalogue: nt-con-nonarchimedean-absolute-value-associated-to-a-discrete-valua. -/
def absoluteValue (v : AddValuation K (WithTop ℤ)) (e : ℝ) (he : 1 < e) : AbsoluteValue K ℝ :=
  (v.map (Int.castAddHom ℝ).withTopMap rfl
      (WithTop.monotone_map_iff.2 fun _ _ h => Int.cast_le.2 h)).toAbsoluteValue e⁻¹
    (inv_pos.2 (zero_lt_one.trans he)) (inv_lt_one_of_one_lt₀ he)

end AddValuation

namespace AbsoluteValue

variable {K : Type*} [Field K]

/-- An absolute value `|·|` on the field `K` is *discrete* if `|K^×|` is a discrete subset of
`ℝ_{>0}` (equivalently of `ℝ`, as `ℝ_{>0}` is open in `ℝ`).
See more: Sharifi, Algebraic Number Theory, Definition 5.2.14.
Catalogue: nt-def-discrete-absolute-value. -/
def IsDiscreteValueSet (v : AbsoluteValue K ℝ) : Prop :=
  DiscreteTopology (Set.range fun x : Kˣ => v x)

/-- Milne's convention from §7 on: a *discrete absolute value* is a discrete nonarchimedean one.
Original citation: Milne, Algebraic Number Theory, p. 124.
See more: Wikipedia, Valuation (algebra); Wikipedia, Absolute value (algebra).
Catalogue: nt-not-convention-discrete-absolute-value-means-discrete-nonarchime. -/
def IsDiscreteNonarchimedean (v : AbsoluteValue K ℝ) : Prop :=
  v.IsDiscreteValueSet ∧ IsNonarchimedean v

/-- The ring `Â = {a ∈ K̂ : |a| ≤ 1}` of the completion `K̂ = v.Completion` of `K` at a
nonarchimedean absolute value `v` (the extension of `|·|` to `K̂` is its norm).
See more: Sharifi, Algebraic Number Theory, Lemma 5.2.18.
Catalogue: nt-def-ring-of-integers-and-maximal-ideal-of-the-completion-of-a-di. -/
def completionIntegers (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    Subring v.Completion where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) := by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg b) hb
  one_mem' := by
    change ‖(1 : v.Completion)‖ ≤ 1
    rw [norm_one]
  add_mem' {a b} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) := by
    change ‖a + b‖ ≤ 1
    refine le_trans ?_ (max_le ha hb)
    refine UniformSpace.Completion.induction_on₂ (p := fun a b => ‖a + b‖ ≤ max ‖a‖ ‖b‖) a b
      (isClosed_le (by fun_prop) (by fun_prop)) fun x y => ?_
    rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact hv x.ofAbs y.ofAbs
  zero_mem' := by
    change ‖(0 : v.Completion)‖ ≤ 1
    rw [norm_zero]
    exact zero_le_one
  neg_mem' {a} (ha : ‖a‖ ≤ 1) := by
    change ‖-a‖ ≤ 1
    rwa [norm_neg]

/-- The maximal ideal `m̂ = {a ∈ K̂ : |a| < 1}` of the ring `Â` of the completion `K̂` of `K` at a
nonarchimedean absolute value `v`.
See more: Sharifi, Algebraic Number Theory, Lemma 5.2.18.
Catalogue: nt-def-ring-of-integers-and-maximal-ideal-of-the-completion-of-a-di. -/
def completionMaximalIdeal (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    Ideal (v.completionIntegers hv) where
  carrier := {x | ‖(x : v.Completion)‖ < 1}
  add_mem' {a b} (ha : ‖(a : v.Completion)‖ < 1) (hb : ‖(b : v.Completion)‖ < 1) := by
    change ‖(a : v.Completion) + b‖ < 1
    refine lt_of_le_of_lt ?_ (max_lt ha hb)
    refine UniformSpace.Completion.induction_on₂
      (p := fun a b : v.Completion => ‖a + b‖ ≤ max ‖a‖ ‖b‖) a b
      (isClosed_le (by fun_prop) (by fun_prop)) fun x y => ?_
    rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact hv x.ofAbs y.ofAbs
  zero_mem' := by
    change ‖(0 : v.Completion)‖ < 1
    rw [norm_zero]
    exact zero_lt_one
  smul_mem' c {x} (hx : ‖(x : v.Completion)‖ < 1) := by
    change ‖(c : v.Completion) * x‖ < 1
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c.2) hx

end AbsoluteValue

namespace NumberField.Place

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The prime `w` of `L` *divides* (*lies over*) the prime `v` of `K`, `w ∣ v`, when the
restriction of `|·|_w` to `K` is equivalent to `|·|_v`. For finite primes this says
`𝔓_w ∩ 𝒪_K = 𝔭_v`; for infinite ones that the embedding of `w` extends that of `v` or its
conjugate.
Original citation: Milne, Algebraic Number Theory, §7.
See more: Sutherland, 18.785 Number Theory I, Lecture 13 (Fall 2019), Definition 13.4.
Catalogue: nt-not-notation-for-primes-of-a-number-field-finite-infinite-p-v-v. -/
def LiesOver (w : Place L) (v : Place K) : Prop :=
  (w.1.comp (algebraMap K L).injective).IsEquiv v.1

end NumberField.Place
