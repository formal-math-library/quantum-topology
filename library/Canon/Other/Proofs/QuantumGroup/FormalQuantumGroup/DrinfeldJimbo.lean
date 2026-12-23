import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RMatrix
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.TensorPower
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Drinfeld–Jimbo R-matrix

The quantum group `U_h` with `K_i = exp (h d_i H_i)`, `q_i = exp (h d_i)` and comultiplication
`E_i ↦ E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, and its R-matrix: the ordered product of q-exponentials of the root
vectors, followed by the exponential of the Cartan part.

## Main definitions

* `Canon.CartanDatum.doubledScaling`: the scalings `2 d_i`.
* `Canon.FormalQuantumGroup.drinfeldJimboComul`: the comultiplication.
* `Canon.FormalQuantumGroup.qExp`: the q-exponential.
* `Canon.FormalQuantumGroup.drinfeldJimboRMatrix`: the R-matrix of a word.
* `Canon.FormalQuantumGroup.IsUniversalRMatrixFor`: universal R-matrices of `U_h` for a
  comultiplication.
-/

open scoped TensorProduct

noncomputable section

namespace Canon

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k]

variable (k) in
/-- The scalings `2 d_i`: at these the quantum group over power series has `q_i = exp (ℏ d_i)` and
`K_i = exp (ℏ d_i H_i)`.


-/
def CartanDatum.doubledScaling (D : CartanDatum I) (i : I) : kˣ :=
  Units.map (algebraMap ℚ k).toMonoidHom
    (Units.mk0 (2 * (D.d i : ℚ)) (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (D.d_pos i).ne')))

namespace FormalQuantumGroup

/-- The comultiplication on the symbols with the Cartan factors on the inverse side to `comul`:
`ΔH = H ⊗ 1 + 1 ⊗ H`, `ΔE_i = E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, `ΔF_i = F_i ⊗ K_i + 1 ⊗ F_i`.


-/
def drinfeldJimboComul (d : I → kˣ) : Free I k →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  FreeAlgebra.lift k (Sum.elim
    (fun i ↦ legSeries 0 (PowerSeries.C (freeH i)) + legSeries 1 (PowerSeries.C (freeH i)))
    (Sum.elim
      (fun i ↦ legSeries 0 (PowerSeries.C (freeE i)) +
        legSeries 0 (kSeries d i (-freeH i)) * legSeries 1 (PowerSeries.C (freeE i)))
      (fun i ↦ legSeries 0 (PowerSeries.C (freeF i)) * legSeries 1 (kSeries d i (freeH i)) +
        legSeries 1 (PowerSeries.C (freeF i)))))

/-- A universal R-matrix of the quantum group over power series for its comultiplication
`Δ : U_ℏ → U_ℏ ⊗̂ U_ℏ`, an algebra map over `k[[ℏ]]` given on the symbols by `Δ₀`: the element `R`
of `U_ℏ ⊗̂ U_ℏ` is invertible, `Δᵒᵖ(x) R = R Δ(x)` for every element `x`, `(Δ ⊗ id) R = R₁₃ R₂₃`
and `(id ⊗ Δ) R = R₁₃ R₁₂` in `U_ℏ ⊗̂ U_ℏ ⊗̂ U_ℏ`.



-/
structure IsUniversalRMatrixFor (a : I → I → ℤ) (d : I → kˣ)
    (Δ₀ : Free I k →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k))
    (R : TensorPower a d 2)
    (Δ : FormalQuantumGroup a d →ₐ[PowerSeries k] TensorPower a d 2) : Prop where
  /-- `Δ` is the comultiplication given by `Δ₀`. -/
  comul_mk : ∀ u, Δ (mk a d u) = tensorMk a d (HAdic.extend Δ₀ u)
  /-- `R` is invertible. -/
  isUnit : IsUnit R
  /-- `Δᵒᵖ(x) R = R Δ(x)` for every `x`. -/
  flip_comul_mul : ∀ u : PowerSeries (Free I k),
    tensorMk a d (HAdic.flip (HAdic.extend Δ₀ u)) * R = R * tensorMk a d (HAdic.extend Δ₀ u)
  /-- `(Δ ⊗ id) R = R₁₃ R₂₃`. -/
  comul_first : ∀ r, tensorMk a d r = R → tensorMk a d (HAdic.extend (comulFirst Δ₀) r) =
    tensorMk a d (HAdic.leg13 r) * tensorMk a d (HAdic.leg23 r)
  /-- `(id ⊗ Δ) R = R₁₃ R₁₂`. -/
  comul_second : ∀ r, tensorMk a d r = R → tensorMk a d (HAdic.extend (comulSecond Δ₀) r) =
    tensorMk a d (HAdic.leg13 r) * tensorMk a d (HAdic.leg12 r)

/-- The q-exponential `exp_p x = ∑ x^m / (m)_p!`, with `(m)_p = 1 + p + ⋯ + p^(m-1)`, of a series
`x` without constant term.


-/
def qExp {A : Type*} [Ring A] [Algebra k A] (p : PowerSeries k) (x : PowerSeries A) :
    PowerSeries A :=
  PowerSeries.mk fun N ↦ PowerSeries.coeff N (∑ m ∈ Finset.range (N + 1),
    scalarSeries (Ring.inverse (∏ j ∈ Finset.range m, ∑ s ∈ Finset.range (j + 1), p ^ s)) * x ^ m)

variable [Fintype I] [DecidableEq I] (k)

/-- The series `R̃ R̊` over the tensor square of the free algebra that represents the R-matrix of a
word: the ordered product of the q-exponentials at the root vectors, times the Cartan factor. -/
def drinfeldJimboRSeries (D : CartanDatum I) (w : List I) :
    PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  (List.ofFn fun r : Fin w.length ↦
      qExp (((q (D.doubledScaling k) (w.get r))⁻¹ ^ 2 : (PowerSeries k)ˣ) : PowerSeries k)
        (scalarSeries ((q (D.doubledScaling k) (w.get r) : PowerSeries k) -
            (((q (D.doubledScaling k) (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) *
          (legSeries 0 (braidWord D.a (D.doubledScaling k) (w.take r) (freeE (w.get r))) *
            legSeries 1 (braidWord D.a (D.doubledScaling k) (w.take r) (freeF (w.get r)))))).prod *
    expSeries (k := k) (∑ i, ∑ j,
      algebraMap ℚ k ((D.d i : ℚ) * (Matrix.of fun i j ↦ ((D.d i : ℤ) * D.a i j : ℚ))⁻¹ i j *
        D.d j) • cartanPair i j)

/-- The R-matrix `R = R̃ R̊` in `U_h ⊗̂ U_h` of a word `i₁ ⋯ iₜ`: `R̃` is the product, in increasing
order of the positions, of `exp_{q_β⁻²} ((q_β - q_β⁻¹) E_β ⊗ F_β)` at the root vectors of the word,
with `q_β = exp (h d_{i_r})` at the `r`-th position, and
`R̊ = exp (h ∑ d_i c_ij d_j H_i ⊗ H_j)` with `c` the inverse of the matrix `d_i a_ij`.



-/
def drinfeldJimboRMatrix (D : CartanDatum I) (w : List I) :
    TensorPower D.a (D.doubledScaling k) 2 :=
  tensorMk D.a (D.doubledScaling k) (drinfeldJimboRSeries k D w)

end FormalQuantumGroup

end Canon

end
