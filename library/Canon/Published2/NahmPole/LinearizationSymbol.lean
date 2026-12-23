/-
The principal symbol of the linearised Kapustin–Witten equations.
-/
import Canon.Gauge.KapustinWitten

/-!
# The symbol of the linearised Kapustin–Witten equations

The linearisation of the Kapustin–Witten equations with gauge fixing is a first order operator from
pairs `(a, ϕ)` of one-forms with values in the adjoint bundle to two-forms and pairs of scalars with
values there.  Its principal symbol does not depend on the fields at which it is taken.

## Main definition

* `Published2.NahmPole.linearizationSymbol g ξ`: the symbol at the covector `ξ`, for the metric with
  Gram matrix `g`.
-/

namespace Published2.NahmPole

open KapustinWitten

variable {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸]

/-- The **principal symbol** at the covector `ξ` of the gauge-fixed linearisation of the
Kapustin–Witten equations, in oriented coordinates in which the metric has the Gram matrix `g`: the
linear map that sends a pair `(a, ϕ)` of one-forms, with values in an algebra of matrices, to the
two-form `ξ ∧ a + ⋆(ξ ∧ ϕ)` and the two scalars `⟨ξ, ϕ⟩` and `-⟨ξ, a⟩`.

See more: mazzeo-witten-nahm-pole-boundary p.6
Convention: no factor `i`; the source writes `⋆ϕ` for `ϕ`, and then this is the symbol of `d + d*` on odd forms; the four-form `ξ ∧ ⋆ϕ` is given by its multiple of the volume form, and the gauge condition has the sign of the formal adjoint, as in `KapustinWitten.linearization`. -/
noncomputable def linearizationSymbol (g : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Fin 4 → ℝ) :
    (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →ₗ[ℝ] Target 𝔸 where
  toFun p := (fun μ ν => ξ μ • p.1 ν - ξ ν • p.1 μ +
      starTwo g (fun κ l => ξ κ • p.2 l - ξ l • p.2 κ) μ ν,
    ∑ μ, ∑ ν, (g⁻¹ μ ν * ξ μ) • p.2 ν, -∑ μ, ∑ ν, (g⁻¹ μ ν * ξ μ) • p.1 ν)
  map_add' p q := by
    refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
    · simp only [starTwo, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, add_sub_add_comm,
        Finset.sum_add_distrib]
      abel
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, smul_add, Finset.sum_add_distrib,
        neg_add]
  map_smul' c p := by
    refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
    · simp only [starTwo, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_comm _ c, ← smul_sub,
        ← Finset.smul_sum, ← smul_add, RingHom.id_apply]
    · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum,
        RingHom.id_apply]
    · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum,
        RingHom.id_apply, smul_neg]

end Published2.NahmPole
