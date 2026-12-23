/-
Mutation intertwiners between representations of quantum cluster X-tori.
-/
import Canon.Analysis.UnitaryGroup.FunctionalCalculus
import Canon.Cluster.SaturatedModularGroup
import Canon.Lemmas.Cluster.QuantumIntertwiner
import Canon.StateIntegral.FockGoncharovLine

/-!
# Mutation intertwiners of quantum cluster X-varieties

The logarithms `x_p` of the coordinates of the `X`-torus of a feed `(I, ε, d)` generate a
Heisenberg algebra, with `[x_p, x_q] = 2πiħ ε_pq / d_q`. A mutation in the direction `k` gives a
unitary operator from a representation for the mutated feed to one for the feed: an operator that
moves the generators by the monomial part of the mutation, followed by the quantum dilogarithm of
`x_k`.

## Main definitions

* `Published.Cluster.IsHeisenbergRepresentation`: the representations of the Heisenberg algebra.
* `Published.Cluster.IsMonomialIntertwiner`: the operators `K'` of the monomial part.
* `Published.Cluster.xMutationIntertwiner`: the operators `K = Φ(x_k) ∘ K'` of a mutation.
-/

noncomputable section

open Cluster

namespace Published.Cluster

universe u

variable {I J : Type u} [Fintype I] [Fintype J] {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- The operators `W v`, for `v` in `ℝ^I`, form a *representation of the Heisenberg algebra* of the
`X`-torus of a feed `(I, ε, d)` on a Hilbert space, for `ħ > 0`: they are a strongly continuous
family of isometries with `W u W v = exp (-πiħ ∑ u_p v_q ε_pq / d_q) W (u + v)`. So
`W v = exp (i ∑ v_p x_p)` for self-adjoint operators `x_p` with `[x_p, x_q] = 2πiħ ε_pq / d_q`.

See more: fock-goncharov-quantum-dilogarithm p.8
Convention: a representation by unbounded self-adjoint operators `x_p` is given in Weyl's form, by the unitary operators `exp (i ∑ v_p x_p)`. -/
structure IsHeisenbergRepresentation [CompleteSpace H] (f : RationalFeed I) (ħ : ℝ)
    (W : (I → ℝ) → H →L[ℂ] H) : Prop where
  /-- The parameter is positive. -/
  hbar_pos : 0 < ħ
  /-- Every operator is an isometry. -/
  norm_map : ∀ v x, ‖W v x‖ = ‖x‖
  /-- The relations of Weyl. -/
  map_mul : ∀ u v, W u * W v =
    Complex.exp ((-(Real.pi * ħ * ∑ p, ∑ q, u p * v q * (f.ε p q / f.d q)) : ℝ) * Complex.I) •
      W (u + v)
  /-- Strong continuity. -/
  continuous : ∀ x, Continuous fun v => W v x

variable [CompleteSpace H] [CompleteSpace H']

/-- The operator of the vector zero is the identity. -/
theorem IsHeisenbergRepresentation.map_zero {f : RationalFeed I} {ħ : ℝ}
    {W : (I → ℝ) → H →L[ℂ] H} (hW : IsHeisenbergRepresentation f ħ W) : W 0 = 1 := by
  ext x
  have h := DFunLike.congr_fun (hW.map_mul 0 0) x
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, neg_zero,
    Complex.ofReal_zero, Complex.exp_zero, one_smul, add_zero, mul_apply_eq_comp] at h
  refine sub_eq_zero.1 (norm_eq_zero.1 ?_)
  rw [← hW.norm_map 0, map_sub, h, one_apply_eq_self, sub_self, norm_zero]

variable [DecidableEq I]

/-- The operators `exp (i t x_k)` form a one-parameter unitary group. -/
theorem IsHeisenbergRepresentation.unitaryGroup {f : RationalFeed I} {ħ : ℝ}
    {W : (I → ℝ) → H →L[ℂ] H} (hW : IsHeisenbergRepresentation f ħ W) (k : I) :
    UnitaryGroup fun t : ℝ => W (t • Pi.single k 1) where
  map_zero := by rw [zero_smul, hW.map_zero]
  map_add s t := by
    rw [hW.map_mul, ← add_smul]
    simp [Pi.single_apply, f.exchange_self]
  norm_map t := hW.norm_map _
  continuous x := (hW.continuous x).comp (continuous_id.smul continuous_const)

/-- The combination of the generators of a feed that the monomial part of the mutation in the
direction `k` puts in the place of the generator with the index `i` of the mutated feed: `-x_k` for
`i = k`, and `x_i + [ε_ik]₊ x_k` for `i ≠ k`. -/
def monomialImage (f : RationalFeed I) (k i : I) : I → ℝ :=
  if i = k then -Pi.single k 1
  else Pi.single i 1 + ((max (f.ε i k) 0 : ℤ) : ℝ) • Pi.single k 1

/-- The unitary operator `K'` from the space of `W'` to that of `W` is an *intertwiner of the
monomial part* `X'_k ↦ X_k⁻¹`, `X'_i ↦ X_i X_k ^ [ε_ik]₊` of the mutation of a feed in the direction
`k`: it carries the generator `x'_k` to `-x_k` and `x'_i`, for `i ≠ k`, to `x_i + [ε_ik]₊ x_k`. Here
`W` and `W'` are representations for the feed and for the mutated feed, and `μ` is the bijection
of their index sets.

See more: fock-goncharov-quantum-dilogarithm p.9
See more: fock-goncharov-quantum-dilogarithm p.19
Convention: the identity `K' x' K'⁻¹ = x` of self-adjoint operators is that of the groups `exp (i t x')` and `exp (i t x)`. -/
def IsMonomialIntertwiner (f : RationalFeed I) (k : I) (μ : I ≃ J) [DecidableEq J]
    (W : (I → ℝ) → H →L[ℂ] H) (W' : (J → ℝ) → H' →L[ℂ] H') (K' : H' ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ (i : I) (t : ℝ) (x : H'),
    K' (W' (t • Pi.single (μ i) 1) x) = W (t • monomialImage f k i) (K' x)

/-- The *mutation intertwiner* `K = K♯ ∘ K'` of the mutation of a feed in the direction `k`, from
the space of a representation `W'` for the mutated feed to that of a representation `W` for the
feed: `K'` is an intertwiner of the monomial part and `K♯ = Φ^(ħ_k)(x_k)` is the quantum
dilogarithm of the generator `x_k`, with `ħ_k = ħ / d_k`.

See more: fock-goncharov-quantum-dilogarithm p.9
See more: fock-goncharov-quantum-dilogarithm p.33
Convention: the parameter of the dilogarithm is the `ħ_k` of page 33, which is the `ħ` of page 9 where `d_k = 1`. Any representations are allowed; between irreducible ones with corresponding central characters there is one `K'` up to a phase, and so one `K`. -/
def xMutationIntertwiner {f : RationalFeed I} {f' : RationalFeed J} {ħ : ℝ} {k : I} {μ : I ≃ J}
    [DecidableEq J] (_hμ : f.IsMutation f' k μ) {W : (I → ℝ) → H →L[ℂ] H}
    (hW : IsHeisenbergRepresentation f ħ W) {W' : (J → ℝ) → H' →L[ℂ] H'}
    (_hW' : IsHeisenbergRepresentation f' ħ W') {K' : H' ≃ₗᵢ[ℂ] H}
    (_hK' : IsMonomialIntertwiner f k μ W W' K') : H' →L[ℂ] H :=
  (hW.unitaryGroup k).functionalCalculus (Complex.fockGoncharovPhiLine (ħ / f.d k)) ∘L
    K'.toContinuousLinearEquiv

end Published.Cluster
