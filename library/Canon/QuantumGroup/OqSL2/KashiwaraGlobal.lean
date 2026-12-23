/-
The integral form and the upper global basis of Kashiwara's quantized coordinate ring of `SL₂`.
-/
import Canon.QuantumGroup.OqSL2.KashiwaraRing
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.IntegralProduct

/-!
# The upper global basis of Kashiwara's quantized coordinate ring `A_v(sl₂)`

Let `A₀` be the ring of rational functions regular at `v = 0` and `A = ℤ[v, v⁻¹]`. Kashiwara's
quantized coordinate ring `A_v(sl₂)` has

* an `A`-form, of the elements with values in `A` on the integral form `U_A` of the quantum group;
* an upper crystal lattice `L` over `A₀`, spanned by the `Φ_n (ξ ⊗ w)` with `ξ` and `w` in the upper
  crystal lattices of `V(n)*` and of `V(n)`;
* a crystal `B`, a basis of `L / v L`: the classes of the `Φ_n (ξ ⊗ w)` with `ξ` and `w` in bases of
  the upper crystal lattices of `V(n)*` and of `V(n)` that represent their crystals;
* a bar involution, transposed to the bar involution of the quantum group.

The element `G^up(b)` of the upper global basis, for `b` in `B`, lies in the `A`-form and in `L`, is
fixed by the bar involution, and has the class `b` in `L / v L`.

## Main definitions

* `ComparisonTheorems.KashiwaraBasis.kashiwaraForm`: the `A`-form of `A_v(sl₂)`.
* `ComparisonTheorems.KashiwaraBasis.IsUpperGlobal n k l φ`: the element `φ` is `G^up(b)` for the element
  `b` of the crystal with the indices `n`, `k`, `l`.
-/

noncomputable section

open QuantumGroup QuantumSlTwo

open scoped TensorProduct Pointwise

namespace ComparisonTheorems.KashiwaraBasis

/-- The counit of the quantum group has values in `ℤ[v, v⁻¹]` on its integral form. -/
theorem counit_mem_laurentSubalgebra {x : QuantumSlTwo (genericParameter ℚ)}
    (hx : x ∈ integralForm) : counitAlgHom (genericParameter ℚ) x ∈ laurentSubalgebra ℤ ℚ := by
  have h0 (n : ℕ) : dividedPowerB (genericParameter ℚ) (0 : RatFunc ℚ) n ∈
      laurentSubalgebra ℤ ℚ := by
    obtain ⟨c, hc⟩ := Uq.dividedPower_zero_mem_range (A := laurentSubalgebra ℤ ℚ)
      (genericParameter ℚ) n
    exact hc ▸ c.2
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨n, rfl⟩ | ⟨n, rfl⟩) | (rfl | rfl)
    · rw [map_dividedPower, counitAlgHom_E]
      exact h0 n
    · rw [map_dividedPower, counitAlgHom_F]
      exact h0 n
    · rw [counitAlgHom_K]
      exact one_mem _
    · rw [counitAlgHom_Kinv]
      exact one_mem _
  | algebraMap r =>
    exact (AlgHom.commutes (counitAlgHom (genericParameter ℚ)) (r : RatFunc ℚ)) ▸ r.2
  | add y z _ _ hy hz => exact map_add (counitAlgHom (genericParameter ℚ)) y z ▸ add_mem hy hz
  | mul y z _ _ hy hz => exact map_mul (counitAlgHom (genericParameter ℚ)) y z ▸ mul_mem hy hz

/-- The form of Kashiwara's quantized coordinate ring `A_v(sl₂)` over `A = ℤ[v, v⁻¹]`: the
`A`-algebra of the elements `φ` with `φ(U_A) ⊆ A`, where `U_A` is the `A`-subalgebra of the quantum
group that the divided powers `e^(k)` and `f^(k)` and `t`, `t⁻¹` generate.

Original citation: Kashiwara, Global crystal bases of quantum groups.
See more: Oya, Qin, Yakimov, Integral cluster structures on quantized coordinate rings,
arXiv:2512.05228, §2.3 and Appendix A; Kang, Kashiwara, Kim, Oh, Monoidal categorification of
cluster algebras II, arXiv:1502.06714, §2.1 (after Kashiwara, 1993) -/
def kashiwaraForm : Subalgebra (laurentSubalgebra ℤ ℚ) kashiwaraRing where
  carrier := {φ | ∀ x ∈ integralForm, φ x ∈ laurentSubalgebra ℤ ℚ}
  mul_mem' {φ ψ} hφ hψ x hx := mul_apply_mem_laurentSubalgebra (comulHom_E _)
    (comulHom_F _) (comulHom_K _) (φ := toDual φ) (ψ := toDual ψ) hφ hψ hx
  add_mem' {φ ψ} hφ hψ x hx := by
    change toDual (φ + ψ) x ∈ _
    rw [map_add]
    exact add_mem (hφ x hx) (hψ x hx)
  algebraMap_mem' c x hx := by
    refine (Hopf.DualSubalgebra.val_algebraMap (O := coordinateSubalgebra) (c : RatFunc ℚ)
      (kashiwaraSlTwo.ofAlgebra x)).symm ▸ ?_
    exact mul_mem c.2 (counit_mem_laurentSubalgebra hx)

/-- The upper crystal lattice `L` of the coordinate ring: the span, over the ring `A₀` of rational
functions regular at `v = 0`, of the `Φ_n (ξ ⊗ w)` with `ξ` in the upper crystal lattice of `V(n)*`
and `w` in the upper crystal lattice of `V(n)`. -/
def crystalLattice : Submodule Crystal.regularAtZero kashiwaraRing :=
  Submodule.span Crystal.regularAtZero
    {φ | ∃ n, ∃ ξ ∈ dualLattice n, ∃ w ∈ upperLattice n, φ = matrixCoefficient n (ξ ⊗ₜ w)}

/-- The element `φ` of Kashiwara's quantized coordinate ring `A_v(sl₂)` is the element `G^up(b)` of
the upper global basis, where `b` is the element with the indices `n`, `k`, `l` of the crystal `B`:
`φ` lies in the form over `ℤ[v, v⁻¹]` and in the upper crystal lattice `L`, it is fixed by the bar
involution, and its class in `L / v L` is `b`. There is exactly one such `φ`. It is also the only
element of the class `b` that lies in the form, in `L` and in the image `bar L` of `L` under the bar
involution.

The crystal `B` is the union over `n ≥ 0` of the `B(n)^r ⊗ B(n)`. Here `B(n)` consists of the
classes of the vectors `v ^ (l (n - l)) f^(l) u`, `0 ≤ l ≤ n`, of the upper crystal lattice of
`V(n)`, for the highest weight vector `u`, and `B(n)^r` consists of the classes of the coordinate
forms for the basis `f^(k) u`, `0 ≤ k ≤ n`. So `b` is the class of `Φ_n (ξ ⊗ w)`, for the `k`-th
coordinate form `ξ` and the vector `w = v ^ (l (n - l)) f^(l) u`. The bar involution of `A_v(sl₂)`
sends `φ` to the linear form whose value at `x` is the image of `φ x̄` under `v ↦ v⁻¹`, where
`x ↦ x̄` is the bar involution of the quantum group.

Original citation: Kashiwara, Global crystal bases of quantum groups.
See more: Kang, Kashiwara, Kim, Oh, Monoidal categorification of cluster algebras, arXiv:1801.05145,
§8.1, after Proposition 8.1.2 (after Kashiwara, 1993); Kashiwara, Crystal bases and
categorifications, arXiv:1809.00114; Saito, Quantized coordinate rings, PBW-type bases and q-boson
algebras, arXiv:1411.7824
Convention: `V(n)` carries its upper crystal lattice, which the vectors `v ^ (l (n - l)) f^(l) u` span, and the dual of `V(n)` the lattice dual to the lower one, which the `f^(k) u` span. -/
def IsUpperGlobal (n : ℕ) (k l : Fin n.succ) (φ : kashiwaraRing) : Prop :=
  φ ∈ kashiwaraForm ∧ φ ∈ crystalLattice ∧ (∀ x, φ x = ratFuncBar (φ (barInvolution x))) ∧
    φ - matrixCoefficient n (LinearMap.proj k ⊗ₜ upperVector n l) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice

end ComparisonTheorems.KashiwaraBasis
