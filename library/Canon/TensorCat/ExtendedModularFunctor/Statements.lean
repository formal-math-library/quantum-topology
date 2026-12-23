import Canon.TensorCat.ExtendedModularFunctor

/-!
# Modular tensor categories and modular functors

The statement that a modular tensor category `C` over `ℂ` determines a modular functor extended by
`C`, on surfaces with parametrised boundary and a Lagrangian subspace, in which the elementary
moves act by the structure of `C`, and that conversely the category of labels of a modular functor
is modular.
-/

universe v u

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Modular tensor categories and modular functors determine each other.**  Let `C` be a fusion
category over `ℂ` with a braiding and a ribbon structure `θ`.

* If `C` is modular, there is a square root `r` of the dimension of `C` and a modular functor
  extended by `C` on the extended surfaces with parametrised boundary, multiplicative on disjoint
  unions, satisfying the gluing axiom and normalised on spheres by `Hom(𝟙, V₁ ⊗ ⋯ ⊗ Vₙ)`, in which
  the twist, braiding, fusion and S-moves act by the twist, the braiding, the associators and the
  S-matrix divided by `r`.
* Conversely, if there is any modular functor with `C` as its category of the circle, one extended
  by `C`, then `C` is modular.  Nothing is asked of its S-move.

Convention: the category of the circle is given with its braided fusion and ribbon structure, which the axioms of `ExtendedModularFunctor` tie to the spaces of spheres; its unit is simple, as for fusion categories: without that the converse fails for a direct sum of two theories.
Catalogue: qt-thm-w-modular-tensor-categories-give-modular-functors
First proved or stated (we believe): Moore, Seiberg (1989), Classical and quantum conformal field theory; Walker (1991), On Witten's 3-manifold invariants [early version]; Turaev (1994), Quantum Invariants of Knots and 3-Manifolds. -/
theorem exists_extendedModularFunctor_of_isModular {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsPremodular ℂ θ) (hC : IsSemisimple C ∧ Finite (SimpleClass C)) :
    (IsModular ℂ θ → ∃ r : ℂ, r ^ 2 = premodularDim ℂ θ ∧
      ∃ τ : ExtendedModularFunctor C θ hθ.2 hC, τ.HasModularData r) ∧
    (Nonempty (ExtendedModularFunctor C θ hθ.2 hC) → IsModular ℂ θ) :=
  sorry

end TensorCat
