import Canon.Other.Proofs.Algebra.AdicSum
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.PBW
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RootExtension
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.StandardData
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The core subalgebra of the quantum group over series in a square root of the parameter

For standard data the rescaled PBW monomials `(√ℏ) ^ ‖n‖ e(n)` of `U_√ℏ` span
topologically the core subalgebra `X_ℏ`. A second family is dual to them for the clasp form,
which takes sums of that family with arbitrary coefficients in its first place.

## Main definitions

* `Canon.FormalQuantumGroup.coreTensorBasis`: the rescaled monomials in tensor powers.
* `Canon.FormalQuantumGroup.coreTensorPower`: the completed tensor powers of `X_ℏ`.
* `Canon.FormalQuantumGroup.claspDual`: the family dual to the rescaled monomials.
* `Canon.FormalQuantumGroup.IsClaspValue`: the clasp form.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  (D : CartanDatum I) (d : I → kˣ) (w : List I)

/-- An index `(m, κ, n)` of a PBW monomial of a word. -/
abbrev PBWIndex : Type _ := (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)

variable {w} in
/-- The total degree `‖(m, κ, n)‖`, the sum of all entries. -/
def PBWIndex.degree (J : PBWIndex w) : ℕ := (∑ r, J.1 r) + (∑ i, J.2.1 i) + ∑ r, J.2.2 r

/-- The monomial `(√ℏ) ^ ‖J‖ e(J₁) ⊗ ⋯ ⊗ e(Jₙ)` of the `n`-th completed tensor power of `U_√ℏ`,
with `e(m, κ, n) = F^(m) K_m H^κ E^(n)`, for standard data; the core subalgebra and its tensor
powers are spanned topologically by these monomials.


-/
@[nolint unusedArguments]
def coreTensorBasis (_h : IsStandardData D d w) {n : ℕ} (J : Fin n → PBWIndex w) :
    RootPower D.a d n :=
  ((PowerSeries.X : PowerSeries k) ^ ∑ i, (J i).degree) •
    (List.ofFn fun i ↦ rootLeg D.a d i (pbwMonomial D d w (J i).1 (J i).2.1 (J i).2.2)).prod

/-- The `n`-th completed tensor power of the core subalgebra `X_ℏ` of a word, inside that of
`U_√ℏ`: the sums of rescaled monomials with coefficients tending to zero. For `n = 1` it is
`X_ℏ`.


-/
def coreTensorPower (h : IsStandardData D d w) (n : ℕ) : Submodule (PowerSeries k) (RootPower D.a d n) where
  carrier := {x | ∃ c : (Fin n → PBWIndex w) → PowerSeries k,
    IsAdicNull (PowerSeries.X : PowerSeries k) c ∧
      HasAdicSum (PowerSeries.X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h J) x}
  add_mem' := by
    rintro x y ⟨c, hc, hx⟩ ⟨e, he, hy⟩
    refine ⟨c + e, hc.add he, ?_⟩
    simpa [Pi.add_def, add_smul] using hx.add hy
  zero_mem' := ⟨0, IsAdicNull.zero, by simpa [Pi.zero_def] using HasAdicSum.zero⟩
  smul_mem' := by
    rintro r x ⟨c, hc, hx⟩
    refine ⟨r • c, hc.smul r, ?_⟩
    simpa [Pi.smul_def, smul_smul] using hx.smul r

/-- The element `H̆_i` of the `i`-th fundamental weight, dual to `H_{α_j} / d_j` for the invariant
form: `∑ C i j H j` with `C` inverse to the Gram matrix of the coroots. -/
def fundamentalH (i : I) : FormalQuantumGroup D.a d :=
  ∑ j, (gramMatrix D.a d)⁻¹ i j • H D.a d j

omit [DecidableEq I] in
/-- Combinations of the Cartan generators commute. -/
theorem commute_sum_H (u v : I → k) :
    Commute (∑ i, u i • H D.a d i) (∑ j, v j • H D.a d j) :=
  Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    ((commute_H D.a d i j).smul_left (u i)).smul_right (v j)

/-- The monomial `H̆^κ = ∏ H̆_i ^ κ i` in the elements of the fundamental weights. -/
def fundamentalMonomial (κ : I → ℕ) : FormalQuantumGroup D.a d :=
  Finset.univ.noncommProd (fun i ↦ fundamentalH D d i ^ κ i) fun i _ j _ _ ↦
    (commute_sum_H D d _ _).pow_pow _ _

/-- The unit `u''(m) = ∏ v_r ^ (-m_r²) (q_r; q_r)_{m_r} / ℏ ^ m_r`, with `v_r = exp (ℏ d / 2)` at
the `r`-th letter and `q_r = v_r²`. -/
def claspFactor (m : Fin w.length → ℕ) : PowerSeries k :=
  ∏ r, ((q d (w.get r) ^ (-((m r : ℤ) ^ 2)) : (PowerSeries k)ˣ) : PowerSeries k) *
    ∏ j ∈ Finset.range (m r),
      divX (1 - ((q d (w.get r) ^ (2 * (j + 1)) : (PowerSeries k)ˣ) : PowerSeries k))

/-- The unit `u(m, κ, n) = q ^ -(ρ, |E_n|) u''(m) u'(κ) u''(n)` of the clasp element, where
`u'(κ) = ∏ (-1) ^ κ_i / (κ_i! d_i ^ κ_i)` and `q = exp ℏ`. -/
def claspUnit (J : PBWIndex w) : PowerSeries k :=
  (QuantumGroup.formalExp
      (-(∑ r, (J.2.2 r : k) * ∑ i, (D.wordRoot w r i : k) * (d i : k))) : (PowerSeries k)ˣ) *
    (claspFactor d w J.1 *
      PowerSeries.C (∏ i, algebraMap ℚ k ((-1) ^ J.2.1 i / (J.2.1 i).factorial) *
        (((d i)⁻¹ ^ J.2.1 i : kˣ) : k)) * claspFactor d w J.2.2)

/-- The element `c''(m, κ, n) = u(m, κ, n) (√ℏ) ^ ‖(m, κ, n)‖ F^(n) K_n H̆^κ E^(m)` of `U_√ℏ`,
paired by the clasp form with the rescaled monomial of the same index.


-/
@[nolint unusedArguments]
def claspDual (_h : IsStandardData D d w) (J : PBWIndex w) : RootPower D.a d 1 :=
  (HAdic.squareParameter (k := k) (claspUnit D d w J) * PowerSeries.X ^ J.degree) •
    rootLeg D.a d 0 (pbwMonomial D d w J.2.2 0 0 * fundamentalMonomial D d J.2.1 *
      pbwMonomial D d w 0 0 J.1)

/-- `z` is the value `L(x ⊗ y)` of the clasp form at `x` in the closure of the core subalgebra
and `y` in it: `z = ∑ x_J y_J`, where `x = ∑ x_J c''(J)` with any coefficients and
`y = ∑ y_J c'(J)` with coefficients tending to zero, so that `L(c''(J) ⊗ c'(J'))` is `1` if
`J = J'` and `0` otherwise.


-/
def IsClaspValue (x y : RootPower D.a d 1) (z : PowerSeries k) : Prop :=
  ∃ (h : IsStandardData D d w) (e c : PBWIndex w → PowerSeries k),
    HasAdicSum (PowerSeries.X : PowerSeries k) (fun J ↦ e J • claspDual D d w h J) x ∧
      IsAdicNull (PowerSeries.X : PowerSeries k) c ∧
      HasAdicSum (PowerSeries.X : PowerSeries k)
        (fun J ↦ c J • coreTensorBasis D d w h (fun _ ↦ J)) y ∧
      HasAdicSum (PowerSeries.X : PowerSeries k) (fun J ↦ e J * c J) z

end Canon.FormalQuantumGroup

end
