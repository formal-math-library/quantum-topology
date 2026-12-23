import Canon.RepresentationTheory.QuantumGroup.SlTwo.IntegralForm
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section

open PowerSeries

namespace QuantumSl2

/-- The coefficient sequences of `F_m(Z(U_q^{ev}))`: finitely supported `a : ℕ → ℤ[q, q⁻¹]` such
that for `0 ≤ k ≤ m`, `a_k` is divisible by `{2m+1}_{q,m+1} / {2k+1}_{q,k+1}` in `ℤ[q, q⁻¹]`,
i.e. `a_k {2k+1}_{q,k+1} = b {2m+1}_{q,m+1}` for some `b ∈ ℤ[q, q⁻¹]`.
See more: habiro-unified-wrt, §15.1, unnumbered.
Catalogue: qt-def-filtration-f-m-z-u-q-ev. -/
def evenCenterFiltrationCoeffs (m : ℕ) : Submodule laurentRing (ℕ →₀ laurentRing) where
  carrier := {a | ∀ k ≤ m, ∃ b : laurentRing,
    (a k : ℚ⟦X⟧) * qFallingProd qUnit ((2 * k + 1 : ℕ) : ℤ) (k + 1) =
      (b : ℚ⟦X⟧) * qFallingProd qUnit ((2 * m + 1 : ℕ) : ℤ) (m + 1)}
  zero_mem' k _ := ⟨0, by simp⟩
  add_mem' {a a'} ha ha' k hk := by
    obtain ⟨b, hb⟩ := ha k hk
    obtain ⟨b', hb'⟩ := ha' k hk
    exact ⟨b + b', by simp only [Finsupp.add_apply, Subalgebra.coe_add, add_mul, hb, hb']⟩
  smul_mem' c a ha k hk := by
    obtain ⟨b, hb⟩ := ha k hk
    exact ⟨c * b, by
      simp only [Finsupp.smul_apply, smul_eq_mul, Subalgebra.coe_mul, mul_assoc, hb]⟩

/-- The filtration `F_m(Z(U_q^{ev}))` of the centre `Z(U_q^{ev})` of `U_q^{ev}`: the central
elements equal in `U_h` to a finite sum `∑_k a_k σ_k` whose coefficients satisfy the
divisibility condition of `evenCenterFiltrationCoeffs m`.
See more: habiro-unified-wrt, §15.1, unnumbered.
Catalogue: qt-def-filtration-f-m-z-u-q-ev. -/
def evenCenterFiltration (m : ℕ) : Submodule laurentRing (Subalgebra.center laurentRing UqEv) :=
  ((evenCenterFiltrationCoeffs m).map (Finsupp.linearCombination laurentRing casimirSigma)).comap
    (UqEv.val.toLinearMap ∘ₗ (Subalgebra.center laurentRing UqEv).val.toLinearMap)

/-- The h-adic series span of `s : ℕ → V` with coefficients in `A ⊆ ℚ[[h]]`: the `x ∈ V` that are
h-adic limits of the partial sums `∑_{n<M} a_n s_n` for some `a : ℕ → A`, i.e. for every `p`,
`x - ∑_{n<M} a_n s_n ∈ hᵖ V` for all large `M`.
See more: habiro-unified-wrt, §15, unnumbered.
Catalogue: qt-def-completed-even-center-z-q-ev. -/
def hAdicSeriesSpan {V : Type*} [AddCommGroup V] [Module ℚ⟦X⟧ V]
    (A : Submodule laurentRing ℚ⟦X⟧) (s : ℕ → V) : Submodule laurentRing V where
  carrier := {x | ∃ a : ℕ → ℚ⟦X⟧, (∀ n, a n ∈ A) ∧ ∀ p : ℕ, ∃ N, ∀ M ≥ N,
    ∃ z : V, (X ^ p : ℚ⟦X⟧) • z = x - ∑ n ∈ Finset.range M, a n • s n}
  zero_mem' := ⟨0, fun _ => zero_mem A, fun _ => ⟨0, fun _ _ => ⟨0, by simp⟩⟩⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a + b, fun n => add_mem (ha n) (hb n), fun p => ?_⟩
    obtain ⟨N, hN⟩ := hx p
    obtain ⟨N', hN'⟩ := hy p
    refine ⟨max N N', fun M hM => ?_⟩
    obtain ⟨z, hz⟩ := hN M (le_of_max_le_left hM)
    obtain ⟨z', hz'⟩ := hN' M (le_of_max_le_right hM)
    refine ⟨z + z', ?_⟩
    simp only [smul_add, hz, hz', Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  smul_mem' := by
    rintro c x ⟨a, ha, hx⟩
    refine ⟨fun n => (c : ℚ⟦X⟧) * a n, fun n => A.smul_mem c (ha n), fun p => ?_⟩
    obtain ⟨N, hN⟩ := hx p
    refine ⟨N, fun M hM => ?_⟩
    obtain ⟨z, hz⟩ := hN M hM
    refine ⟨(c : ℚ⟦X⟧) • z, ?_⟩
    rw [smul_comm, hz, Subalgebra.smul_def, smul_sub, Finset.smul_sum]
    simp only [mul_smul]

/-- The image in `ℚ[[h]]` (`q = exp h`) of the Habiro ring `Ẑ[q] = lim_n ℤ[q]/((q)_n)`: the
h-adic sums `∑_{n ≥ 0} c_n {n}_q!` with `c_n ∈ ℤ[q, q⁻¹]`, `{n}_q! = (q - 1)⋯(qⁿ - 1)`.
See more: habiro-unified-wrt, §15, unnumbered.
Catalogue: qt-def-completed-even-center-z-q-ev. -/
def habiroSeries : Submodule laurentRing ℚ⟦X⟧ :=
  hAdicSeriesSpan (LinearMap.range (Algebra.linearMap laurentRing ℚ⟦X⟧))
    fun n => qFallingProd qUnit (n : ℤ) n

/-- The completed even centre `Z(Û_q^{ev})`: the infinite sums `∑_{n ≥ 0} a_n σ_n` in `U_h`
(h-adic limits of the partial sums) with `a_n ∈ Ẑ[q]` (`habiroSeries`).
See more: habiro-unified-wrt, §15, unnumbered.
Catalogue: qt-def-completed-even-center-z-q-ev. -/
def completedEvenCenter : Submodule laurentRing Uh :=
  hAdicSeriesSpan habiroSeries casimirSigma

end QuantumSl2

end
