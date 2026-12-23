import Canon.Lemmas.KashiwaraVergne.Cosimplicial

/-!
# The differential `δ̃` of Alekseev and Torossian

The differential `δ̃` sends a series `f` in `n` noncommuting variables to the alternating sum of
the series in `n + 1` variables that arise from `f` by leaving out the first variable, by putting
the Campbell–Hausdorff series of two neighbouring variables in place of one variable, and by
leaving out the last variable. It acts on Lie series and on cyclic words.

## Main definitions

* `Published2.KashiwaraVergne.twistedDifferential K n`: the differential on series; it maps Lie
  series to Lie series.
* `Published2.KashiwaraVergne.twistedDifferentialTr K n`: the differential on the spaces `tr` of
  cyclic words.
-/

namespace Published2.KashiwaraVergne

open KV KV.Ass

/-- The differential `δ̃` on formal series in noncommuting variables. For a series `f` in `n`
variables, `δ̃ f` is the series in the `n + 1` variables `x₁, …, xₙ₊₁`

`f(x₂, …, xₙ₊₁) + ∑ᵢ (-1)ⁱ f(x₁, …, ch(xᵢ, xᵢ₊₁), …, xₙ₊₁) + (-1)ⁿ⁺¹ f(x₁, …, xₙ)`,

where `i` runs from `1` to `n`, the `i`-th argument of `f` is the Campbell–Hausdorff series
`ch(xᵢ, xᵢ₊₁) = log (exp xᵢ * exp xᵢ₊₁)`, the arguments before it are `x₁, …, xᵢ₋₁` and those
after it are `xᵢ₊₂, …, xₙ₊₁`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.7
Convention: the formula is used for all series; the source uses it for Lie series, whose images are Lie series. In the code the variables are numbered from `0`. -/
noncomputable def twistedDifferential (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Ass K (Fin n) →ₗ[K] Ass K (Fin (n + 1)) :=
  subst (fun j : Fin n => (gen j.succ : Ass K (Fin (n + 1)))) +
    ∑ i : Fin n, (-1 : K) ^ (i.val + 1) • subst (fun j : Fin n =>
      if j < i then (gen j.castSucc : Ass K (Fin (n + 1)))
      else if j = i then ch (gen i.castSucc) (gen i.succ)
      else gen j.succ) +
    (-1 : K) ^ (n + 1) • subst (fun j : Fin n => (gen j.castSucc : Ass K (Fin (n + 1))))

/-- The differential maps the span of `1` and the commutators into the span of `1` and the
commutators. -/
private theorem trKer_le_ker (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    trKer K (Fin n) ≤ LinearMap.ker (tr.mk ∘ₗ twistedDifferential K n) := fun f hf => by
  have key (b : Fin n → Ass K (Fin (n + 1))) : tr.mk (subst b f) = 0 := by
    obtain ⟨S, hS⟩ := tr.exists_subst_lift (K := K) b
    rw [← hS, show tr.mk f = 0 from (Submodule.Quotient.mk_eq_zero _).2 hf, map_zero]
  simp [twistedDifferential, key]

/-- The differential `δ̃` on cyclic words: the linear map from `tr` in `n` variables to `tr` in
`n + 1` variables that sends the class of a series `f` to the class of the series `δ̃ f`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.7 -/
noncomputable def twistedDifferentialTr (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    tr K (Fin n) →ₗ[K] tr K (Fin (n + 1)) :=
  tr.lift (tr.mk ∘ₗ twistedDifferential K n) (trKer_le_ker K n)

end Published2.KashiwaraVergne
