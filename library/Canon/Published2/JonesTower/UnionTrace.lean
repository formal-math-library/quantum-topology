import Canon.Lemmas.Links2.JonesTower.Bounded
import Canon.Published2.GNS

/-!
# The trace on the union of a Jones tower

The levels `N ⊆ M ⊆ M₁ ⊆ M₂ ⊆ ⋯` of the Jones tower of a subfactor have compatible traces, which
together are a trace on their union.

## Main definition

* `Published2.JonesTower.unionTrace h`: the trace on the union of the levels.
-/

open scoped ComplexOrder

namespace Published2.JonesTower

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The **trace on the union of a Jones tower** `N ⊆ M ⊆ M₁ ⊆ M₂ ⊆ ⋯` of a subfactor of finite
index: the functional on the `*`-algebra `⋃ k, M_k` whose restriction to every level is its trace.
Left multiplications are bounded for it, so the union acts on the Hilbert space `L²(⋃ k, M_k)`.

See more: banica-principles-operator-algebras p.305 -/
noncomputable def unionTrace (h : Subfactor.IsJonesTower N M T e tr) :
    AdmissibleFunctional ↥(⨆ k, T k) where
  toLinearMap := tr ∘ₗ (⨆ k, T k).subtype.toAlgHom.toLinearMap
  nonneg x := nonneg h x.2
  bounded x := by
    obtain ⟨k, hk⟩ := (mem_iSup_iff h).1 x.2
    obtain ⟨C, -, hC⟩ := isBounded h k hk
    exact ⟨C, fun y => hC y y.2⟩

end Published2.JonesTower
