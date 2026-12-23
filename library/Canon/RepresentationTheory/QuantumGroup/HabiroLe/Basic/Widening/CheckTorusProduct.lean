import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic

noncomputable section

namespace QuantumGroup.HabiroLeTorusProduct

open DrinfeldJimbo

section Relations

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

/-- `K_μ K_ν = K_{μ+ν}` in `DrinfeldJimbo k A P C`: the relation `Rel.K_add` in the quotient.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.5, unnumbered.
Catalogue: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem K_mul_K (μ ν : ι → ℤ) : (K μ * K ν : DrinfeldJimbo k A P C) = K (μ + ν) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.K_add (k := k) (A := A) (P := P) (C := C) μ ν)
  rw [map_mul] at h
  exact h

/-- `K_0 = 1` in `DrinfeldJimbo k A P C`: the relation `Rel.K_zero` in the quotient.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.5, unnumbered.
Catalogue: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem K_zero_eq_one : (K 0 : DrinfeldJimbo k A P C) = 1 := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.K_zero (k := k) (A := A) (P := P) (C := C))
  rw [map_one] at h
  exact h

/-- `μ = ∑_i μ_i e_i` in `ℤ^ι`, `e_i` the `i`-th row of the identity matrix (`α_i = C i` at
`C = 1`).
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.5, unnumbered.
Catalogue: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem eq_sum_zsmul_one_row (μ : ι → ℤ) :
    μ = ∑ i, μ i • ((1 : Matrix ι ι ℤ) i : ι → ℤ) := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Relations

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At `UqRoot k A` (`P = A`, `C = 1`), the source's `K_μ = ∏_i K_{α_i}^{μ_i}`: there are units
`u_i` with `u_i = K_{α_i} = K_{C i}` and `u_i⁻¹ = K_{-α_i}`, and for every `μ ∈ ℤ^ι` the
generator `K_μ` is the product over `i` of the integer powers `u_i ^ μ_i`. The algebra is not
commutative, so the product is the list product over `Finset.univ.toList`; the factors commute,
so any order gives the same element. The units are fixed by their values, so the statement
names no free datum.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.5, unnumbered.
Catalogue: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem uqRoot_K_eq_prod_zpow (A : Matrix ι ι ℤ) :
    ∃ u : ι → (UqRoot k A)ˣ,
      (∀ i, (u i : UqRoot k A) = K ((1 : Matrix ι ι ℤ) i) ∧
        (((u i)⁻¹ : (UqRoot k A)ˣ) : UqRoot k A) = K (-(1 : Matrix ι ι ℤ) i)) ∧
      ∀ μ : ι → ℤ, (K μ : UqRoot k A) =
        ((Finset.univ : Finset ι).toList.map
          fun i => ((u i ^ μ i : (UqRoot k A)ˣ) : UqRoot k A)).prod := by
  let φ : Multiplicative (ι → ℤ) →* (UqRoot k A)ˣ :=
    { toFun := fun μ => ⟨K (Multiplicative.toAdd μ), K (-Multiplicative.toAdd μ),
        by rw [K_mul_K, add_neg_cancel, K_zero_eq_one],
        by rw [K_mul_K, neg_add_cancel, K_zero_eq_one]⟩
      map_one' := Units.ext K_zero_eq_one
      map_mul' := fun μ ν => Units.ext (K_mul_K (Multiplicative.toAdd μ)
        (Multiplicative.toAdd ν)).symm }
  refine ⟨fun i => φ (Multiplicative.ofAdd ((1 : Matrix ι ι ℤ) i)), fun i => ⟨rfl, rfl⟩,
    fun μ => ?_⟩
  have hφ : (K μ : UqRoot k A) =
      Units.coeHom (UqRoot k A) (φ (Multiplicative.ofAdd μ)) := rfl
  rw [hφ]
  conv_lhs => rw [eq_sum_zsmul_one_row μ]
  rw [ofAdd_sum, ← Finset.prod_map_toList Finset.univ
      (fun i => Multiplicative.ofAdd (μ i • ((1 : Matrix ι ι ℤ) i : ι → ℤ))),
    map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, Function.comp_apply, Units.coeHom_apply, ofAdd_zsmul, map_zpow]

/-- An instance with exponents of both signs: at `ι = Fin 2` and `μ = (2, -1)`,
`K_μ = K_{α_0}^2 K_{α_1}^{-1}`, with `K_{α_1}^{-1} = K_{-α_1}`, in `UqRoot ℚ A` for every `A`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.5, unnumbered.
Catalogue: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem uqRoot_K_two_neg_one (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (K ![2, -1] : UqRoot ℚ A) =
      K ((1 : Matrix (Fin 2) (Fin 2) ℤ) 0) ^ 2 * K (-(1 : Matrix (Fin 2) (Fin 2) ℤ) 1) := by
  have hμ : (![2, -1] : Fin 2 → ℤ) = (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 +
      (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 + -(1 : Matrix (Fin 2) (Fin 2) ℤ) 1 := by
    funext j
    fin_cases j <;> decide
  rw [hμ, ← K_mul_K, ← K_mul_K, pow_two]

end QuantumGroup.HabiroLeTorusProduct
