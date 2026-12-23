/-
Differential forms that are equivariant under a group acting on the manifold and on the values.
-/
import Canon.Published2.DifferentialForm.Basic

/-!
# Equivariant differential forms

Let a group `Γ` act on a manifold `M` and on a vector space `V`.  If `M` is the universal cover of a
manifold `X` with group `Γ`, then the differential forms on `M` with values in `V` that are
equivariant are the differential forms on `X` with values in the flat vector bundle `(M × V) / Γ`.

## Main definitions

* `Published2.FlatForm.IsEquivariant I ρ η`: the form `η` is equivariant under the representation
  `ρ` of the group on the values.
-/

open scoped Manifold

namespace Published2.FlatForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Γ : Type*} [Group Γ] [MulAction Γ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The differential form `η` on the manifold `M` with values in `V` is **equivariant** under the
group `Γ`, which acts on `M` by diffeomorphisms and on `V` by the representation `ρ`, if
`g^* η = ρ(g) ∘ η` for every `g` in `Γ`.

See more: standard textbooks
Convention: these are the forms on the quotient of `M` by `Γ` with values in the flat bundle of `ρ`, if `Γ` acts by covering transformations. -/
def IsEquivariant (ρ : Γ →* V →L[ℝ] V) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) : Prop :=
  ∀ (g : Γ) (x : M), DifferentialForm.pullback I I (g • ·) η x =
    (ρ g).compContinuousAlternatingMap (η x)

end Published2.FlatForm
