import Canon.Other.Proofs.Algebra.CompletedRMatrix
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup
import Canon.Other.Proofs.QuantumGroup.WeylGroup
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# The universal R-matrix of the quantum group over formal power series

The universal R-matrix of `U_ℏ` is `R = D Θ⁻¹`, where `D` is the exponential of the Cartan part of
the invariant form and `Θ` is the quasi-R-matrix, written in the root vectors of a reduced word of
the longest element of the Weyl group.

## Main definitions

* `Canon.FormalQuantumGroup.quasiRMatrix`: the quasi-R-matrix of a word.
* `Canon.FormalQuantumGroup.IsStandardRMatrix`: the standard R-matrix `D Θ⁻¹`.
* `Canon.FormalQuantumGroup.IsQuasitriangularIso`: isomorphisms with `U_ℏ` and its R-matrix.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  (a : I → I → ℤ) (d : I → kˣ)

/-- The Gram matrix of the coroots for the invariant form with `(E i, F i) = 1 / d i`:
`(H i, H j) = a j i / d i`. -/
def gramMatrix : Matrix I I k := Matrix.of fun i j ↦ (a j i : k) * ↑(d i)⁻¹

/-- The element `H i ⊗ H j` of the tensor square. -/
def cartanPair (i j : I) : ⨂[k] _ : Fin 2, Free I k :=
  PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 (freeH i) *
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 1 (freeH j)

/-- The series `exp (ℏ ∑ C i j H i ⊗ H j / 2)`. -/
def cartanFactor (C : Matrix I I k) : PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  expSeries (k := k) (algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, C i j • cartanPair i j)

/-- The inverse of the quantum factorial `[n]!` at `q_i`; it is a unit, as `ℚ` maps to `k`. -/
def invFactorial (i : I) (n : ℕ) : PowerSeries k := Ring.inverse (qFactorial (q d i) n)

/-- The symmetry `T_i` on the symbols: `H j ↦ H j - a_ji H i`, `E i ↦ -F i K_i`,
`F i ↦ -K_i⁻¹ E i` and, for `j ≠ i` and `r = -a_ij`,
`E j ↦ ∑ (-1)^s q_i^(-s) E i^(r-s) E j E i^(s)`, `F j ↦ ∑ (-1)^s q_i^s F i^(s) F j F i^(r-s)`, the
exponents being divided powers. -/
def braidSymmetry (i : I) : Free I k →ₐ[k] PowerSeries (Free I k) :=
  FreeAlgebra.lift k <| Sum.elim (fun j ↦ PowerSeries.C (freeH j - (a j i : k) • freeH i)) <|
    Sum.elim
      (fun j ↦ if j = i then -(PowerSeries.C (freeF i) * kSeries d i (freeH i)) else
        ∑ s ∈ Finset.range ((-a i j).toNat + 1),
          scalarSeries ((-1) ^ s * ((q d i ^ (-(s : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
              (invFactorial d i ((-a i j).toNat - s) * invFactorial d i s)) *
            PowerSeries.C (freeE i ^ ((-a i j).toNat - s) * freeE j * freeE i ^ s))
      (fun j ↦ if j = i then -(kSeries d i (-freeH i) * PowerSeries.C (freeE i)) else
        ∑ s ∈ Finset.range ((-a i j).toNat + 1),
          scalarSeries ((-1) ^ s * ((q d i ^ (s : ℤ) : (PowerSeries k)ˣ) : PowerSeries k) *
              (invFactorial d i s * invFactorial d i ((-a i j).toNat - s))) *
            PowerSeries.C (freeF i ^ s * freeF j * freeF i ^ ((-a i j).toNat - s)))

/-- The composite `T_{i₁} ⋯ T_{iₙ}` along a word; the rightmost letter acts first. -/
def braidWord (w : List I) : Free I k →ₐ[k] PowerSeries (Free I k) :=
  w.foldr (fun i f ↦ (HAdic.extend (braidSymmetry a d i)).comp f) (constSeries k (Free I k))

/-- The term `F_n ⊗ E_n` of the quasi-R-matrix of a word: `E_n` is the product of the
`(q_r - q_r⁻¹) ^ n_r E_r ^ n_r` and `F_n` that of the
`(-1) ^ n_r q_r ^ (-n_r (n_r - 1) / 2) F_r ^ n_r / [n_r]!`, both in decreasing order of `r`, where
`E_r`, `F_r` are the root vectors of the word and `q_r` is `q` at its `r`-th letter. -/
def quasiRTerm (w : List I) (n : Fin w.length → ℕ) : PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  scalarSeries (∏ r, (-1) ^ n r *
      ((q d (w.get r) ^ (-((n r).choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
      invFactorial d (w.get r) (n r) *
      ((q d (w.get r) : PowerSeries k) -
        (((q d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) ^ n r) *
    (legSeries 0 (List.ofFn fun r : Fin w.length ↦
        braidWord a d (w.take r) (freeF (w.get r)) ^ n r).reverse.prod *
      legSeries 1 (List.ofFn fun r : Fin w.length ↦
        braidWord a d (w.take r) (freeE (w.get r)) ^ n r).reverse.prod)

/-- The quasi-R-matrix `Θ = ∑ F_n ⊗ E_n` of a word. The term of `n` is divisible by `ℏ` to the
power `∑ n_r`, so the coefficient of `ℏ^N` only needs the terms with all `n_r ≤ N`.


-/
def quasiRMatrix (w : List I) : PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  PowerSeries.mk fun N ↦ ∑ n : Fin w.length → Fin (N + 1),
    PowerSeries.coeff N (quasiRTerm a d w fun r ↦ n r)

/-- The standard R-matrix `R = D Θ⁻¹` of `U_ℏ`, which is its universal R-matrix, for `D = exp (ℏ ∑ C i j H i ⊗ H j / 2)` with `C`
inverse to the Gram matrix `a j i / d i` of the coroots and `Θ` the quasi-R-matrix
`∑ F_n ⊗ E_n` of a reduced word of the longest element of the Weyl group: modulo the relations
`R Θ = D`.


-/
structure IsStandardRMatrix {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k]
    [Algebra ℚ k] (a : I → I → ℤ) (d : I → kˣ)
    (R : PowerSeries (⨂[k] _ : Fin 2, Free I k)) : Prop where
  /-- A reduced word of the longest element exists. -/
  exists_word : ∃ (D : CartanDatum I) (w : List I), D.a = a ∧ D.IsLongestWord w
  /-- The R-matrix times the quasi-R-matrix is the Cartan part. -/
  mul_quasiRMatrix : ∃ C : Matrix I I k, gramMatrix a d * C = 1 ∧
    ∀ (D : CartanDatum I) (w : List I), D.a = a → D.IsLongestWord w →
      R * quasiRMatrix a d w - cartanFactor C ∈ relationIdeal d a 2
  /-- The scalings symmetrise the matrix. -/
  symmetrizes : ∀ i j, (d i : k) * a i j = d j * a j i

variable {A : Type*} [Ring A] [Algebra k A] {a d}

/-- The values on the symbols of an algebra map out of the quantum group. -/
def symbolMap (e : FormalQuantumGroup a d ≃ₐ[k] PowerSeries A) : Free I k →ₐ[k] PowerSeries A :=
  e.toAlgHom.comp ((mk a d).comp (constSeries k (Free I k)))

variable (d) in
/-- The map `s` given on the symbols, extended to all series in them, intertwines their
comultiplication with `Δ`. -/
def PreservesComul (s : Free I k →ₐ[k] PowerSeries A)
    (Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)) : Prop :=
  ∀ u, HAdic.extend (powerMap s 2) (HAdic.extend (comul d) u) = HAdic.extend Δ (HAdic.extend s u)

/-- The map `s` given on the symbols, extended to all series in them, intertwines their counit
with `ε`, given on `A` with values in `k[[ℏ]]` and extended continuously. -/
def PreservesCounit (s : Free I k →ₐ[k] PowerSeries A) (ε : A →ₐ[k] PowerSeries k) : Prop :=
  ∀ u, HAdic.extend ε (HAdic.extend s u) = PowerSeries.mapAlgHom (counit I k) u

/-- An isomorphism of quasitriangular Hopf algebras over `k[[ℏ]]` from `U_ℏ`, with its
comultiplication, counit and universal R-matrix, to `A[[ℏ]]` with comultiplication `Δ`, counit `ε`
and R-matrix `R`: an isomorphism of algebras which is `k[[ℏ]]`-linear and continuous, so is on
every element the extension of its values on the symbols, respects comultiplication and counit on
every element and sends the universal R-matrix of `U_ℏ` to `R`.


-/
structure IsQuasitriangularIso (e : FormalQuantumGroup a d ≃ₐ[k] PowerSeries A)
    (Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)) (ε : A →ₐ[k] PowerSeries k)
    (R : PowerSeries (⨂[k] _ : Fin 2, A)) : Prop where
  /-- On every element it is given by its values on the symbols, `ℏ`-adically extended. -/
  map_series : ∀ u, e (mk a d u) = HAdic.extend (symbolMap e) u
  /-- The comultiplications agree on every element. -/
  map_comul : PreservesComul d (symbolMap e) Δ
  /-- The counits agree on every element. -/
  map_counit : PreservesCounit (symbolMap e) ε
  /-- The universal R-matrix goes to `R`. -/
  map_rMatrix : ∃ R', IsStandardRMatrix a d R' ∧ HAdic.extend (powerMap (symbolMap e) 2) R' = R

end Canon.FormalQuantumGroup

end
