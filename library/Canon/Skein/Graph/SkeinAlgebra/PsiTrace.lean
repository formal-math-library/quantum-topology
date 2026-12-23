import Canon.LinearAlgebra.Matrix.TraceIdentity
import Canon.Skein.Graph.SkeinAlgebra.EmbeddingClosure

universe u v w

noncomputable section

namespace Skein

open TraceAlgebra MvPolynomial

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R] {n : ℕ} {x₀ : X}
  {I : Type w}

/-- The restriction `ψ : T → A_n(X)`, `Tr(X_{i₁} ⋯ X_{i_k}) ↦ ι*(T(E_{g_{i₁} ⋯ g_{i_k}}))`, standing
for Sikora's `EL_{g_{i₁} ⋯ g_{i_k}}`, with values in the image of `ι*`. Here `D` is a
`LoopData` on `A_n(X, x₀)` whose `E_γ` is the class of the edge graph of `γ` (`hloop`) and whose
closure is `T` followed by `ι*` (`hclose`); it supplies the generators `g_i` and the laws.
Regime: the source assumes `R` a field of characteristic `0`, `X` path connected, the `g_i` the
generators of a presentation of `π₁(X, x₀)` (`I` infinite, closed under inverses, positive
relations); here `R` is any commutative ring, `X` any space, `I` any type and the `g_i` any
elements; recovered by taking the source's `R`, `X` and presentation.
Not claimed: that such a `D` exists; that `ι*` is injective (Fact 3.4, when `1/n ∈ R`); that `ι*`
and `T` are Sikora's maps beyond their laws `ι*[f] = [ι f]` and `T[f] = [f̄]`; that `ι*(T(E_γ))`
is the class of `edgeLoopGraph n γ`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §5, p. 20, prose, (5.2).
Catalogue: qt-con-the-homomorphism-psi-t-xi-to-an-x-x0-and-its-restriction-psi. -/
def skeinPsiTrace (ι : SkeinEmbedding X R n x₀) (T : SkeinClosure X R n x₀)
    (D : LoopData R I (FundamentalGroup.Concat X x₀) (RelGraphSkeinAlgebra X R n x₀))
    (hloop : ∀ γ, D.loop γ = RelGraphSkeinAlgebra.of X R n x₀ (edgeGraph n γ))
    (hclose : D.close = ι.toAlgHom.toLinearMap ∘ₗ T.toLinearMap) :
    TraceAlgebra R I →ₐ[R] ι.toAlgHom.range :=
  have key : ∀ γ, ι.toAlgHom (T.toLinearMap (RelGraphSkeinAlgebra.of X R n x₀ (edgeGraph n γ))) =
      D.loopTrace γ := fun γ => by rw [LoopData.loopTrace, hloop, hclose]; rfl
  AlgHom.codRestrict ((Subalgebra.center R _).val.comp <| aeval <| cyclicLift
    (fun w => ⟨ι.toAlgHom (T.toLinearMap (RelGraphSkeinAlgebra.of X R n x₀
      (edgeGraph n (w.map D.gen).prod))), by rw [key]; exact D.close_mem_center _⟩)
    fun u v => Subtype.ext <| by
      simp only [key, LoopData.loopTrace, List.map_append, List.prod_append, map_mul]
      exact D.close_mul_comm _ _)
    ι.toAlgHom.range fun p => by
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        exact Subalgebra.algebraMap_mem _ a
      | add p q hp hq =>
        rw [map_add]
        exact add_mem hp hq
      | mul_X p c hp =>
        rw [map_mul]
        refine mul_mem hp ?_
        rw [AlgHom.comp_apply, aeval_X]
        induction c using Quot.ind
        exact ⟨_, rfl⟩

end Skein

end
