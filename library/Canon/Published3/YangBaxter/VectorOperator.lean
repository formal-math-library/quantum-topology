import Canon.Lemmas.Links3.YangBaxter.VectorKauffman
import Canon.Published3.YangBaxter.KauffmanEnhanced

/-!
# The operators of the vector representations of the orthogonal and symplectic quantum groups

On its vector representation the quantum group of `so_N` or `sp_N` gives a solution of the Kauffman
skein relations, and with the operator `K_{-2ρ}` an enhanced Yang–Baxter operator.

## Main definitions

* `Published3.vectorTwist`: the value of a kink.
* `Published3.vectorKauffman`: the braiding, the cup and the cap, as a Kauffman braiding.
* `Published3.vectorOperator`: the enhanced Yang–Baxter operator.
-/

open TensorProduct

namespace Published3

/-- The **kink value** `r = ε q ^ (N - ε)` of the vector representation of the quantum group of the
orthogonal Lie algebra `so_N` (`ε = 1`) or of the symplectic Lie algebra `sp_N` (`ε = -1`, `N` even)
in the Kauffman skein relations: it is `q ^ (N - 1)` for `so_N` and `-q ^ (N + 1)` for `sp_N`.

See more: tuba-wenzl-braided p.21
Convention: `N` is the dimension of the vector representation, so `sp_N` belongs to the source's `Sp(N/2)`; `q` is any unit of a field. -/
def vectorTwist {K : Type*} [Field K] (ε : ℤˣ) (N : ℕ) (q : Kˣ) : Kˣ :=
  signUnit K ε * q ^ ((N : ℤ) - ε)

/-- The **Kauffman braiding of the vector representation** `V` of the quantum group of the orthogonal
Lie algebra `so_N` (`ε = 1`) or of the symplectic Lie algebra `sp_N` (`ε = -1`, `N` even): the
braiding of `V ⊗ V`, the invariant tensor `vectorCup` and the invariant form `vectorCap` satisfy the
Kauffman skein relations with the parameters `q` and `r = ε q ^ (N - ε)`.

See more: tuba-wenzl-braided p.21
See more: tuba-wenzl-braided p.17
Convention: `V` has the basis and the braiding of `YangBaxter.vectorBraiding`; `sp_N` is the algebra of `N × N` matrices, the source's `Sp(N/2)`; `q` is any unit of a field, a root of unity or `1` included. -/
noncomputable def vectorKauffman {K : Type*} [Field K] (ε : ℤˣ) (N : ℕ) (q : Kˣ)
    (h : ε = 1 ∨ Even N) :
    KauffmanBraiding K (Fin N → K) q (vectorTwist ε N q) where
  crossing := vectorCrossing q.ne_zero h
  cup := vectorCup ε N q
  cap := vectorCap ε N q
  capLeft_cup := capLeft_vectorCup q.ne_zero
  capRight_cup := capRight_vectorCup q.ne_zero
  yang_baxter := vectorCrossing_yang_baxter q.ne_zero h
  cap_slide := vectorCrossing_cap_slide q.ne_zero h
  skein := vectorCrossing_sub_symm q.ne_zero h
  crossing_cup := by
    rw [vectorCrossing_vectorCup, vectorTwist, Units.val_mul, Units.val_zpow_eq_zpow_val]
    rfl

/-- The charge of the vector representation is `ε K_{-2ρ}`. -/
theorem charge_vectorKauffman {K : Type*} [Field K] (ε : ℤˣ) (N : ℕ) (q : Kˣ)
    (h : ε = 1 ∨ Even N) (v : Fin N → K) :
    (vectorKauffman ε N q h).charge v =
      fun i => ((ε : ℤ) : K) * (q : K) ^ (-YangBaxter.vectorRho ε N i) * v i := by
  refine (vectorKauffman ε N q h).eq_of_cap_left fun w => ?_
  rw [KauffmanBraiding.cap_charge]
  change vectorCap ε N (q : K) (v ⊗ₜ w) = vectorCap ε N (q : K) (w ⊗ₜ _)
  rw [vectorCap_tmul, vectorCap_tmul, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := vectorWeight_rev_mul_inv (q := (q : K)) h (Fin.rev i)
  rw [Fin.rev_rev] at h1
  have h2 := vectorWeight_ne_zero (ε := ε) q.ne_zero i
  rw [Fin.revPerm_apply, Fin.rev_rev, ← h1]
  field_simp

/-- The action of `K_{-2ρ}` on the vector representation: the basis vector `e_i` is multiplied by
`q ^ (-2 (ρ, wt e_i))`. -/
noncomputable def vectorCharge (ε : ℤˣ) (N : ℕ) (q : ℂˣ) : (Fin N → ℂ) ≃ₗ[ℂ] Fin N → ℂ :=
  LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (q ^ (-YangBaxter.vectorRho ε N i))

/-- The action of `K_{-2ρ}` is the charge of the vector representation with the sign `ε`. -/
theorem enhanced_vectorKauffman_μ (ε : ℤˣ) (N : ℕ) (q : ℂˣ) (h : ε = 1 ∨ Even N) :
    ((vectorKauffman ε N q h).enhanced ε).μ = vectorCharge ε N q := by
  refine LinearEquiv.ext fun v => funext fun i => ?_
  change ((signUnit ℂ ε : ℂˣ) : ℂ) * (vectorKauffman ε N q h).charge v i =
    ((q ^ (-YangBaxter.vectorRho ε N i) : ℂˣ) : ℂ) * v i
  rw [charge_vectorKauffman, Units.val_zpow_eq_zpow_val]
  change ((signUnit ℂ ε : ℂˣ) : ℂ) * (((signUnit ℂ ε : ℂˣ) : ℂ) *
    (q : ℂ) ^ (-YangBaxter.vectorRho ε N i) * v i) = _
  rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, signUnit_mul_self, Units.val_one, one_mul]

/-- The first scalar of the enhanced Yang–Baxter operator of the vector representation. -/
theorem enhanced_vectorKauffman_a (ε : ℤˣ) (N : ℕ) (q : ℂˣ) (h : ε = 1 ∨ Even N) :
    ((vectorKauffman ε N q h).enhanced ε).a = q ^ ((N : ℤ) - ε) := by
  change signUnit ℂ ε * (signUnit ℂ ε * q ^ ((N : ℤ) - ε)) = _
  rw [← mul_assoc, signUnit_mul_self, one_mul]

/-- The **enhanced Yang–Baxter operator** `(R, μ, a, b)` **of the vector representation** `V` of the
quantum group of `so_N` (`ε = 1`) or `sp_N` (`ε = -1`, `N` even) with parameter `q`: `R` is the
braiding of `V ⊗ V`, `μ` is the action of `K_{-2ρ}`, which multiplies the basis vector `e_i` by
`q ^ (-2 (ρ, wt e_i))`, `a = q ^ (N - ε)` and `b = 1`.  Its invariant of a link is the quantum
`(so_N, V)` or `(sp_N, V)` invariant.

See more: standard notion (Massuyeau and Nichita, Yang-Baxter operators arising from algebra structures and the
Alexander polynomial of knots, arXiv:math/0404010, Definition 3.1; Chen and Chen, Orthogonal quantum
group invariants of links, arXiv:1007.1656, §3 (after Turaev, 1988), the series B, C and D)
Convention: `R` is the matrix `YangBaxter.vectorBraiding ε N q` in the basis `e_a ⊗ e_b`, for which the trace needs `K_{-2ρ}` in place of `K_{2ρ}`; `q` may be a root of unity or `1`, as no other representation enters. -/
noncomputable def vectorOperator (ε : ℤˣ) (N : ℕ) (q : ℂˣ) (h : ε = 1 ∨ Even N) :
    YangBaxter.EnhancedYangBaxterOperator (Fin N → ℂ) where
  R := vectorCrossing q.ne_zero h
  μ := vectorCharge ε N q
  a := q ^ ((N : ℤ) - ε)
  b := 1
  yang_baxter := ((vectorKauffman ε N q h).enhanced ε).yang_baxter
  comm := by
    rw [← enhanced_vectorKauffman_μ ε N q h]
    exact ((vectorKauffman ε N q h).enhanced ε).comm
  trace_R := by
    rw [← enhanced_vectorKauffman_μ ε N q h]
    refine ((vectorKauffman ε N q h).enhanced ε).trace_R.trans ?_
    rw [enhanced_vectorKauffman_a]
    rfl
  trace_R_symm := by
    rw [← enhanced_vectorKauffman_μ ε N q h]
    refine ((vectorKauffman ε N q h).enhanced ε).trace_R_symm.trans ?_
    rw [enhanced_vectorKauffman_a]
    rfl

end Published3
