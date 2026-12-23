import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.IndexBridge
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.Subfactor.TraceExpectation

/-!
# The algebraic data of a subfactor of finite index

For an inclusion `N ≤ M` of factors of type II₁ of finite Jones index this file collects what the
algebraic study of the tensor powers `M ⊗_N ⋯ ⊗_N M` uses: a trace of `M`, the conditional
expectation onto `N` that preserves it, and a Pimsner–Popa basis whose index `∑ b b⋆` is the
Jones index, both as maps of operators and as maps of the algebra `M`
(`Subfactor.exists_algebraic_data`).
-/

open scoped ENNReal

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The algebraic data of a subfactor of finite index**: a trace `τ` of `M`, the conditional
expectation `E₀` of `M` onto `N` that preserves it, and a Pimsner–Popa basis `b₀` with
`∑ b b⋆ = [M : N]`, at the level of operators; and the same data as linear maps `E`, `tr` and
elements `b`, `bs = b⋆` of the algebra `M`, where `E` is a map of bimodules over `N` into `N`
with `x = ∑ b E (b⋆ x) = ∑ E (x b) b⋆` and `tr` is a trace preserved by `E`. -/
theorem exists_algebraic_data (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hidx : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (τ : (H →L[ℂ] H) → ℂ) (E₀ : (H →L[ℂ] H) → (H →L[ℂ] H)) (n : ℕ)
      (b₀ : Fin n → H →L[ℂ] H) (r : ℝ),
      M.IsTrace τ ∧ IsPimsnerPopaBasis N M τ E₀ b₀ ∧ (∀ x ∈ M, E₀ (star x) = star (E₀ x)) ∧
      0 < r ∧ VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal r ∧
      ∑ j, b₀ j * star (b₀ j) = (r : ℂ) • (1 : H →L[ℂ] H) ∧
      ∃ (E : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra) (b bs : Fin n → ↥M.toSubalgebra)
        (tr : ↥M.toSubalgebra →ₗ[ℂ] ℂ),
        (∀ x, ((E x : ↥M.toSubalgebra) : H →L[ℂ] H) = E₀ x) ∧
        (∀ j, ((b j : ↥M.toSubalgebra) : H →L[ℂ] H) = b₀ j) ∧
        (∀ j, ((bs j : ↥M.toSubalgebra) : H →L[ℂ] H) = star (b₀ j)) ∧
        (∀ x : ↥M.toSubalgebra, tr x = τ x) ∧
        (∀ x, E x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x, E (a * x) = a * E x) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x, E (x * a) = E x * a) ∧
        (∀ x, ∑ j, b j * E (bs j * x) = x) ∧ (∀ x, ∑ j, E (x * b j) * bs j = x) ∧
        ∑ j, b j * bs j = (r : ℂ) • (1 : ↥M.toSubalgebra) ∧
        (∀ x y, tr (x * y) = tr (y * x)) ∧ ∀ x, tr (E x) = tr x := by
  have hMf := hM.1
  obtain ⟨τ, hτ⟩ := hM.2.2
  obtain ⟨n, b₀, hb⟩ :=
    VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hMf hNM hτ hidx
  have hE : IsExpectation N M (VonNeumannAlgebra.traceExpectation N τ) :=
    hτ.isExpectation_traceExpectation hNM
  have hEτ : ∀ x ∈ M, τ (VonNeumannAlgebra.traceExpectation N τ x) = τ x := fun x hx =>
    hτ.traceExpectation_trace hNM hx
  generalize VonNeumannAlgebra.traceExpectation N τ = E₀ at hb hE hEτ
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one hMf hE
  have hr' : ∑ j, b₀ j * star (b₀ j) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  have hidx' := jonesIndex_eq_of_isQuasiBasis_of_isFactor hN.1 hE hτ hEτ hb hr'
  have hbM : ∀ j, b₀ j ∈ M := hb.1
  have hr0 : 0 < (r : ℝ) := by
    rcases eq_or_lt_of_le r.coe_nonneg with h0 | h0
    · exfalso
      rw [← h0] at hr'
      simp only [Complex.ofReal_zero, zero_smul] at hr'
      have hb0 : ∀ j, b₀ j = 0 := by
        intro j
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => mul_star_self_nonneg (b₀ i))).mp hr' j (Finset.mem_univ j)
        exact (CStarRing.mul_star_self_eq_zero_iff (b₀ j)).mp h1
      have h2 := hb.2 1 (one_mem M)
      simp only [hb0, zero_mul, Finset.sum_const_zero] at h2
      exact zero_ne_one h2
    · exact h0
  have hstar : ∀ x ∈ M, E₀ (star x) = star (E₀ x) := fun x hx => hE.map_star hx
  refine ⟨τ, E₀, n, b₀, r, hτ,
    hb.isPimsnerPopaBasis hN hM hidx (hE.isConditionalExpectation hτ hEτ), hstar, hr0, hidx',
    hr', ?_⟩
  have hEM : ∀ x : ↥M.toSubalgebra, E₀ x ∈ M.toSubalgebra := fun x => hE.map_mem' x.2
  refine ⟨{ toFun := fun x => ⟨E₀ x, hEM x⟩
            map_add' := fun x y => Subtype.ext (hE.map_add x.2 y.2)
            map_smul' := fun c x => Subtype.ext (hE.map_smul c x.2) },
    fun j => ⟨b₀ j, hbM j⟩, fun j => ⟨star (b₀ j), (star_mem (hbM j) : star (b₀ j) ∈ M)⟩,
    { toFun := fun x => τ x
      map_add' := fun x y => hτ.map_add x.2 y.2
      map_smul' := fun c x => hτ.map_smul c x.2 },
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun x => hE.map_mem x.2,
    fun a ha x => Subtype.ext (hE.map_mul_left ha x.2),
    fun a ha x => Subtype.ext (hE.map_mul_right x.2 ha), fun x => ?_, fun x => ?_, ?_,
    fun x y => hτ.mul_comm x.2 y.2, fun x => hEτ x x.2⟩
  · apply Subtype.ext
    simpa using hb.2 x x.2
  · apply Subtype.ext
    have h1 := hb.2 (star (x : H →L[ℂ] H)) (star_mem x.2)
    have h2 := congrArg star h1
    rw [star_sum, star_star] at h2
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, LinearMap.coe_mk,
      AddHom.coe_mk]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h2
    rw [star_mul, ← hstar _ (mul_mem (star_mem (hbM j)) (star_mem x.2)), star_mul, star_star,
      star_star]
  · apply Subtype.ext
    simpa using hr'

end Subfactor
