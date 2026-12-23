/-
The Grothendieck–Teichmüller Lie algebra.
-/
import Canon.GoldmanTuraev.KashiwaraVergne
import Canon.Lemmas.Links.Associator.IharaSeries

/-!
# The Grothendieck–Teichmüller Lie algebra

* `Published.Associator.grt`: the Grothendieck–Teichmüller Lie algebra, a Lie algebra of tangential
  derivations of the completed free Lie algebra in two variables.
-/

noncomputable section

open GoldmanTuraev KV

namespace Published.Associator

/-- The **Grothendieck–Teichmüller Lie algebra** `grt`: the Lie algebra of the tangential derivations
`(0, ψ)` of the completed free Lie algebra in `x` and `y`, with `x ↦ 0` and `y ↦ [y, ψ]`, for the
Lie series `ψ(x, y)` that satisfy

* `ψ(x, y) = -ψ(y, x)`;
* `ψ(x, y) + ψ(y, z) + ψ(z, x) = 0` for `z = -x - y`;
* `ψ(t₁₂, t₂₃ + t₂₄) + ψ(t₁₃ + t₂₃, t₃₄) = ψ(t₂₃, t₃₄) + ψ(t₁₂ + t₁₃, t₂₄ + t₃₄) + ψ(t₁₂, t₂₃)`
  in the Drinfeld–Kohno Lie algebra on four strands.

In terms of the series, the bracket of tangential derivations is the Ihara bracket
`(0, ψ)(φ) - (0, φ)(ψ) + [ψ, φ]` of `ψ` and `φ`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.15 -/
def grt (K : Type*) [Field K] [CharZero K] :
    letI : LieRing (Fin 2 → Ass K (Fin 2)) := tderLieRing
    letI : LieAlgebra K (Fin 2 → Ass K (Fin 2)) := { lie_smul := tderLieRing_lie_smul }
    LieSubalgebra K (Fin 2 → Ass K (Fin 2)) :=
  letI : LieRing (Fin 2 → Ass K (Fin 2)) := tderLieRing
  letI : LieAlgebra K (Fin 2 → Ass K (Fin 2)) := { lie_smul := tderLieRing_lie_smul }
  { carrier := {u | u 0 = 0 ∧ ∃ ψ ∈ grtSolutions K, ∀ n,
      GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) n (u 1) =
        FreeLieAlgebra.toFreeAlgebra K (Fin 2) (ψ n)}
    zero_mem' := ⟨rfl, 0, zero_mem _, fun n => by simp⟩
    add_mem' := by
      rintro u v ⟨hu, ψ, hψ, huψ⟩ ⟨hv, φ, hφ, hvφ⟩
      exact ⟨by simp [hu, hv], ψ + φ, add_mem hψ hφ, fun n => by
        rw [Pi.add_apply, Pi.add_apply, map_add, map_add, huψ, hvφ]⟩
    smul_mem' := by
      rintro c u ⟨hu, ψ, hψ, huψ⟩
      exact ⟨by simp [hu], c • ψ, Submodule.smul_mem _ c hψ, fun n => by
        rw [Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, huψ]⟩
    lie_mem' := by
      rintro u v ⟨hu, ψ, hψ, huψ⟩ ⟨hv, φ, hφ, hvφ⟩
      refine ⟨?_, Links.GrothendieckTeichmuller.exists_ihara_mem_grtSolutions hu hv hψ hφ huψ hvφ⟩
      simp [Bracket.bracket, hu, hv] }

end Published.Associator
