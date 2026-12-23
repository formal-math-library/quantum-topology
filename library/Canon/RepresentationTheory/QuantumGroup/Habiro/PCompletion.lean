import Canon.Lemmas.QuantumSl2.HabiroPProduct

noncomputable section

open Polynomial

namespace QuantumSl2

variable {𝕜 : Type*} [Field 𝕜]

/-- Habiro's `P` as a `ℤ[q, q⁻¹]`-subalgebra of `R_𝕜 = 𝕜[V₁]`, for a unit `v` that is not a root
of unity: its elements are those of `pSubmodule v`, the span of the `P̃_n'`; they contain
`1 = P̃_0'` and are closed under multiplication by Lemma 8.1 of the source
(`mul_mem_pSubmodule`). -/
def pSubalgebra (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) : Subalgebra (qLaurentSubalgebra v) 𝕜[X] where
  carrier := pSubmodule v
  mul_mem' hp hr := mul_mem_pSubmodule v hv hp hr
  add_mem' hp hr := add_mem hp hr
  algebraMap_mem' c := by
    have h : (1 : 𝕜[X]) ∈ pSubmodule v := Submodule.subset_span
      ⟨0, by simp [habiroPTilde, habiroPPrime, habiroP, balancedFallingProd]⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c h

/-- The ideal `P_k` of Habiro's algebra `P`: the elements of `P` that lie in `pFiltration v k`,
the span of the `P̃_n'` with `n ≥ k`. It is an ideal by formula (8.1) of the source
(`mul_mem_pFiltration`). -/
def pIdeal (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (k : ℕ) : Ideal (pSubalgebra v hv) where
  carrier := {x | (x : 𝕜[X]) ∈ pFiltration v k}
  add_mem' hx hy := (pFiltration v k).add_mem hx hy
  zero_mem' := (pFiltration v k).zero_mem
  smul_mem' c _ hx := mul_mem_pFiltration v hv c.2 hx

theorem pIdeal_antitone (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) {j k : ℕ} (h : j ≤ k) :
    pIdeal v hv k ≤ pIdeal v hv j :=
  fun x (hx : (x : 𝕜[X]) ∈ pFiltration v k) =>
    (pFiltration_antitone v h hx : (x : 𝕜[X]) ∈ pFiltration v j)

/-- The quotient ring `P/P_k` of Habiro's algebra `P` by the `k`-th ideal of its filtration, a
commutative algebra over `ℤ[q, q⁻¹]` with the operations induced from those of `P`: the quotient
of the subalgebra `pSubalgebra v hv` of `R_𝕜 = 𝕜[V₁]` by its ideal `pIdeal v hv k`.
Convention: `𝕜` is any field and `v` any unit that is not a root of unity (`hv`), the source's case being `ℚ(v)` with its variable; at a root of unity `P` need not be closed under multiplication, and no quotient ring is defined there.
See more: habiro-unified-wrt p.28; habiro-unified-wrt p.28 -/
abbrev pQuotient (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (k : ℕ) : Type _ :=
  pSubalgebra v hv ⧸ pIdeal v hv k

/-- Habiro's completion `P̂ = lim_{k ≥ 0} P/P_k`, a commutative algebra over `ℤ[q, q⁻¹]` with the
operations induced from those of `P` on each quotient `P/P_k`: the subalgebra of the product of
the quotient rings `P/P_k` formed by the families `(x_k)_k` such that, for all `j ≤ k`, the
projection `P/P_k → P/P_j` sends `x_k` to `x_j`.
Convention: `𝕜` is any field and `v` any unit that is not a root of unity (`hv`), the source's case being `ℚ(v)` with its variable; compatibility is asked for all `j ≤ k`, which amounts to asking it for the projections `P/P_{k+1} → P/P_k`.
See more: habiro-unified-wrt p.28; habiro-unified-wrt p.28 -/
def pCompletion (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    Subalgebra (qLaurentSubalgebra v) (∀ k : ℕ, pQuotient v hv k) where
  carrier := {f | ∀ j k : ℕ, ∀ h : j ≤ k,
    Ideal.Quotient.factorₐ (qLaurentSubalgebra v) (pIdeal_antitone v hv h) (f k) = f j}
  mul_mem' {f g} hf hg j k h := by
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, hf j k h, hg j k h]
  add_mem' {f g} hf hg j k h := by
    rw [Pi.add_apply, Pi.add_apply, map_add, hf j k h, hg j k h]
  algebraMap_mem' c j k h := by
    rw [Pi.algebraMap_apply, Pi.algebraMap_apply, AlgHom.commutes]

end QuantumSl2

end
