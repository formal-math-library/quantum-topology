/-
The Reshetikhin–Turaev surgery invariant for a modular or a modularizable category.
-/
import Canon.ReshetikhinTuraev.Invariant
import Canon.TensorCat.Modularizable

/-!
# The Reshetikhin–Turaev surgery invariant

A connected closed oriented 3-manifold `M` is obtained from the 3-sphere by surgery along a
framed link `L`.  For a modular category `C` over a field `k` and a square root `D` of its
dimension, the Reshetikhin–Turaev surgery invariant of `M` is the scalar

`RT(M, C) = Δ ^ σ(L) * D ^ (-σ(L) - m - 1) * ∑_λ (∏_j d_(λ L_j)) * F(L, λ)`,

where `m` is the number of components of `L`, `σ(L)` is the signature of its linking matrix,
the sum is over the colourings `λ` of the components by simple objects, one from each
isomorphism class, `d_i` is the dimension of the simple object `i`, `F(L, λ)` is the invariant
of the coloured framed link and `Δ = ∑_i θ_i⁻¹ d_i ^ 2`.  Modularity is not needed: when `C` is
only modularizable, the invariant of `M` for `C` is the invariant of `M` for a modularization
of `C`, and the formula is not applied to `C` itself.

## Main definitions

* `ReshetikhinTuraev.IsSurgeryInvariant k θ D M o z`: the scalar `z` is the Reshetikhin–Turaev
  surgery invariant of the connected closed oriented 3-manifold `(M, o)` for the category with
  twist `θ`, modular or modularizable, computed with the square root `D`.
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory
open scoped Manifold

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The scalar `z` is the **Reshetikhin–Turaev surgery invariant** `RT(M, C)` of the connected
closed oriented 3-manifold `(M, o)` for the `k`-linear braided category `C` with duals and twist
`θ`, which is modular or modularizable, computed with the scalar `D`.

This means: `M` is connected, and one of the following holds.

* `C` with `θ` is modular, `D` is a square root of its dimension `∑_i d_i ^ 2`, and `z` is the
  Reshetikhin–Turaev invariant of `(M, o)` for `C` and `D`: the value
  `Δ ^ σ(L) * D ^ (-σ(L) - m - 1) * ∑_λ (∏_j d_(λ L_j)) * F(L, λ)` of a framed link `L` along
  which surgery on the 3-sphere gives `(M, o)`; `L` has `m` components and its linking matrix
  has signature `σ(L)`, the sum is over the colourings `λ` of the components of `L` by simple
  objects, one from each isomorphism class, and `Δ = ∑_i θ_i⁻¹ d_i ^ 2`.
* `C` with `θ` is not modular, and there is a modularization `F : C ⥤ C'` of `C`, a dominant
  linear ribbon functor to a modular category `C'` with twist `θ'`, such that `D` is a square
  root of the dimension of `C'` and `z` is the Reshetikhin–Turaev invariant of `(M, o)` for
  `C'` and `D`.

See more: muger-subfactors-categories-ii p.50
See more: ohtsuki-problems-invariants p.139
See more: muger-subfactors-categories-ii p.50
Convention: a relation; independence of the link and of the modularization is the theorem. Only modularizable `C`: the formula is applied to a modularization `C'`, in the universes of `C`, and `D ^ 2` is the dimension of `C'`, not of `C`. None unless `M` is connected. Normalisation: the 3-sphere has `D⁻¹`.
-/
def IsSurgeryInvariant (θ : 𝟭 C ≅ 𝟭 C) (D : k) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) (z : k) : Prop :=
  ConnectedSpace M ∧
    (IsInvariant k θ D M o z ∨
      ¬ TensorCat.IsModular k θ ∧
        ∃ (C' : Type u) (_ : Category.{v} C') (_ : Preadditive C') (_ : Linear k C')
          (_ : MonoidalCategory C') (_ : BraidedCategory C') (_ : RightRigidCategory C')
          (θ' : 𝟭 C' ≅ 𝟭 C') (F : C ⥤ C') (_ : F.Braided),
          TensorCat.IsModularization k θ θ' F ∧ IsInvariant k θ' D M o z)

end ReshetikhinTuraev
