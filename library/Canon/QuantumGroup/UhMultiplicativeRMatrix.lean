/-
The multiplicative formula for Drinfeld's universal R-matrix of the h-adic quantum group.
-/
import Canon.QuantumGroup.UhRMatrix
import Canon.QuantumGroup.UhHopf
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.QuantumGroup.UhHopf

/-!
# The multiplicative formula for the universal R-matrix of `U_h(𝔤)`

Let `C` be a Cartan datum and `UhB k C t` its `h`-adic quantum group, with `q = e^{t h}` and
`K_i = e^{d_i t h H_i}`.  For the coproduct with `Δ E_i = E_i ⊗̂ K_i + 1 ⊗̂ E_i` and
`Δ F_i = F_i ⊗̂ 1 + K_i⁻¹ ⊗̂ F_i`, Drinfeld's universal R-matrix has a leading factor in the
Cartan subalgebra followed by a series in the products of the `E_i` tensor the products of the
`F_i`.  Kirillov–Reshetikhin, Levendorskii–Soibelman and Khoroshkin–Tolstoy write it as a product
of `q`-exponentials of the root vectors of a reduced word of the longest element of the Weyl
group.

## Main definitions

* `QuantumGroup.UhB.drinfeldJimboComul k C t`: the coproduct `Δ` with
  `Δ E_i = E_i ⊗̂ K_i + 1 ⊗̂ E_i`.
* `QuantumGroup.UhB.multiplicativeRMatrix k C t hC w`: the product
  `D · X_1 X_2 ⋯ X_N` along a word `w` with `N` letters.
* `QuantumGroup.UhB.HasDrinfeldForm k C t hC R`: `R` is the Cartan part `D` times `1 ⊗̂ 1` plus
  a series in products of the `E_i` tensor products of the `F_i` of opposite non-zero weight.
* `QuantumGroup.UhB.IsDrinfeldRMatrix k C t hC R`: `R` is Drinfeld's universal R-matrix, the
  universal R-matrix with that leading term.
-/

namespace QuantumGroup

open PowerSeries

namespace UhB

section

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The values `E_i ⊗̂ K_i + 1 ⊗̂ E_i`, `F_i ⊗̂ 1 + K_i⁻¹ ⊗̂ F_i` and `H_i ⊗̂ 1 + 1 ⊗̂ H_i`
satisfy the defining relations. -/
theorem drinfeldJimboComul_relations :
    ∀ r ∈ relators k t C, preEval k
      (fun i => Hadic.tmul k (E k C t i) (K k C t i : UhB k C t) + Hadic.tmul k 1 (E k C t i))
      (fun i => Hadic.tmul k (F k C t i) 1 +
        Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (F k C t i))
      (fun i => Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) r = 0 := by
  have h := preEval_algHom_eq_zero
    ((Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).comp (comul k C t))
  simp only [AlgHom.comp_apply, comul_E, comul_F, comul_H, map_add,
    Hadic.completedTensorComm_tmul] at h
  intro r hr
  convert h r hr using 1
  congr <;> funext i <;> exact add_comm _ _

/-- The coproduct `Δ` of the `h`-adic quantum group `UhB k C t` in the convention of Drinfeld's
universal R-matrix: the algebra homomorphism into the completed tensor square with

* `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`,
* `Δ(E_i) = E_i ⊗̂ K_i + 1 ⊗̂ E_i`,
* `Δ(F_i) = F_i ⊗̂ 1 + K_i⁻¹ ⊗̂ F_i`.

See more: jackson-kerler-lkb-representations-braid p.5
See more: ckm-webs-quantum-skew p.9
See more: lyubashenko-invariants-mcg p.23
Convention: the sources differ on the placement of `K`; this is Lyubashenko's `Δ̃` of p.23, also Chari–Pressley's and that of the theorem on the universal R-matrix. Lyubashenko's own `Δ` is another, and Drinfeld's symmetric `X ⊗ K^(1/2) + K^(-1/2) ⊗ X` is this one in the generators `E K^(-1/2)`, `K^(1/2) F`. -/
noncomputable def drinfeldJimboComul :
    UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  lift k C t
    (fun i => Hadic.tmul k (E k C t i) (K k C t i : UhB k C t) + Hadic.tmul k 1 (E k C t i))
    (fun i => Hadic.tmul k (F k C t i) 1 +
      Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (F k C t i))
    (fun i => Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i))
    (drinfeldJimboComul_relations k C t)

/-- It is the coproduct `comul k C t` of the other convention followed by the exchange of the two
tensor factors. -/
theorem drinfeldJimboComul_eq :
    drinfeldJimboComul k C t =
      (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).comp (comul k C t) := by
  refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [drinfeldJimboComul, lift_E, AlgHom.comp_apply, comul_E, map_add,
      Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul, add_comm]
  · rw [drinfeldJimboComul, lift_F, AlgHom.comp_apply, comul_F, map_add,
      Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul, add_comm]
  · rw [drinfeldJimboComul, lift_H, AlgHom.comp_apply, comul_H, map_add,
      Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul, add_comm]

variable [Fintype I] [DecidableEq I]

/-- The multiplicative universal R-matrix of the `h`-adic quantum group `UhB k C t` of a Cartan
datum `C` of finite type along a word `w = [i_1, …, i_N]`, an element of the completed tensor
square:

`R = exp (t h • ∑_{i,j} (B⁻¹)_ij H_i ⊗̂ H_j) · X_1 X_2 ⋯ X_N`,
`X_r = exp_{q_r} ((q_r - q_r⁻¹) • E_r ⊗̂ F_r)`,

with `B_ij = a_ij / d_j`, so that the first factor is `diagonalPart k C t hC`, and with
`q_r = q ^ d (i_r)`, the root vectors `E_r = T_(i_1) ⋯ T_(i_(r-1)) (E_(i_r))` and
`F_r = T_(i_1) ⋯ T_(i_(r-1)) (F_(i_r))` of Lusztig's `T''_{i,1}`, and
`exp_v x = ∑_m v^(m(m-1)/2) x^m / [m]_v!`.  The factors stand from left to right in the order
`r = 1, …, N`.  The series `exp_v` is the `q`-exponential `Hadic.qExp` at the base `v⁻²`, as
`(m)_{v⁻²}! = v^(-m(m-1)/2) [m]_v!`.

See more: standard textbooks
Convention: the formula is that of Chari–Pressley, Theorem 8.3.9, in Lusztig's `T''_{i,1}` with the first root leftmost; their case is `t = 1` and a reduced word of the longest element, and any word is allowed here. -/
noncomputable def multiplicativeRMatrix (hC : C.IsFiniteType) (w : List I) :
    Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  ↑(diagonalPart k C t hC) *
    (List.ofFn fun r : Fin w.length =>
      Hadic.qExp k (((q k t ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k (posRootVector k C t w r) (negRootVector k C t w r))).prod

/-- An element `R` of the completed tensor square of `UhB k C t` has Drinfeld's form when it is
`D Θ`, with `D = diagonalPart k C t hC` the Cartan part and `Θ - 1` in the `h`-adic closure of
the span of the `E_(i_1) ⋯ E_(i_m) ⊗̂ F_(j_1) ⋯ F_(j_m)`, `m ≥ 1`, whose two lists of indices are
rearrangements of one another.  Thus `Θ = 1 ⊗̂ 1 + ∑_β Θ_β` over the non-zero sums `β` of simple
roots, with `Θ_β` of weight `β` in the `E` and `-β` in the `F`.  Among the universal R-matrices
for the coproduct `drinfeldJimboComul k C t`, this is the normalisation that singles out
Drinfeld's.  Over a field of characteristic zero at `t = 1` a universal R-matrix has this form
exactly when it is that product.

See more: standard notion (Drinfeld, Quantum groups, Proc. ICM 1986, §13; Chari–Pressley 8.3; Lusztig 4.1)
Convention: Drinfeld's normalisation `D (1 + ∑_β Θ_β)`, Cartan part on the left as `drinfeldJimboComul` needs (Lyubashenko's `R̃ R̊` conjugated by `R̊` is `R̊ R̃`); only the leading term `1 ⊗̂ 1` and opposite non-zero weights are fixed, no coefficient; the root-vector product is `multiplicativeRMatrix`. -/
def HasDrinfeldForm (hC : C.IsFiniteType)
    (R : Hadic.completedTensor k (UhB k C t) (UhB k C t)) : Prop :=
  ∃ Θ : Hadic.completedTensor k (UhB k C t) (UhB k C t),
    Θ - 1 ∈ Hadic.closure k (Submodule.span k⟦X⟧
      {x | ∃ v w : List I, v ≠ [] ∧ v.Perm w ∧
        x = Hadic.tmul k (v.map (E k C t)).prod (w.map (F k C t)).prod}) ∧
    R = ↑(diagonalPart k C t hC) * Θ

end

/-- An element `R` of the completed tensor square of `UhB k C t` is **Drinfeld's universal
R-matrix** when it is a universal R-matrix for the coproduct `drinfeldJimboComul k C t` and

`R = exp (t h • ∑_{i,j} (B⁻¹)_ij H_i ⊗̂ H_j) · (1 ⊗̂ 1 + ∑_β Θ_β)`, `B_ij = a_ij / d_j`,

where `β` runs over the non-zero sums of simple roots and each `Θ_β` is a combination of products
of the `E_i` of weight `β`, tensor products of the `F_i` of weight `-β`, the series converging
`h`-adically.  This is Drinfeld's description of his R-matrix of `U_h(𝔤)`: the Cartan exponential
times a series without further Cartan terms, with leading term `1 ⊗̂ 1`.  Over a field of
characteristic zero at `t = 1` there is exactly one such element, the ordered product of
`q`-exponentials of root vectors `multiplicativeRMatrix` along any reduced word of the longest
element.

See more: standard notion (Drinfeld, Quantum groups, Proc. ICM 1986, §13; Tingley, A formula for the R-matrix
using a system of weight preserving endomorphisms, arXiv:0711.4853; Isaev, Lectures on quantum
groups and Yang-Baxter equations, arXiv:2206.08902; Habiro, Lê, Unified quantum invariants for
integral homology spheres associated with simple Lie algebras, arXiv:1503.03549, 3).
Convention: the coproduct is `drinfeldJimboComul`, so the Cartan exponential stands on the left and the `E` in the left factor; Drinfeld's is the case `k = ℂ`, `t = 1`, and any `ℚ`-algebra `k` and series `t` are allowed here, without a claim of uniqueness. -/
structure IsDrinfeldRMatrix {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k]
    (C : CartanDatum I) (t : k⟦X⟧) [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (R : Hadic.completedTensor k (UhB k C t) (UhB k C t)) : Prop where
  /-- `R` is invertible, intertwines `Δ` with its opposite and satisfies both hexagon identities. -/
  isUniversalRMatrix : Hadic.IsUniversalRMatrix k (drinfeldJimboComul k C t) R
  /-- `R = D Θ`, with `Θ - 1 ⊗̂ 1` a series in products of the `E_i` tensor products of the `F_i`
  with the same non-zero multiset of indices. -/
  exists_eq_diagonalPart_mul : ∃ Θ : Hadic.completedTensor k (UhB k C t) (UhB k C t),
    Θ - 1 ∈ Hadic.closure k (Submodule.span k⟦X⟧
      {x | ∃ v w : List I, v ≠ [] ∧ v.Perm w ∧
        x = Hadic.tmul k (v.map (E k C t)).prod (w.map (F k C t)).prod}) ∧
    R = ↑(diagonalPart k C t hC) * Θ

end UhB

end QuantumGroup
