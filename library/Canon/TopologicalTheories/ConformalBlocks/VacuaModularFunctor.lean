/-
The vacua modular functor of `sl(N)` at level `K`.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor

/-!
# The vacua modular functor

A modular functor on the labels of level `K` is the one of conformal field theory when one
identification of its spaces with the covariantly constant sections of the twisted vacua
respects morphisms and disjoint unions and turns its glueing isomorphisms into sewing.

## Main definitions

* `FarTopology.ConformalBlocks.IsVacuaModularFunctor`: the vacua modular functors.
-/

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- **The vacua modular functor** of `sl(N)` at level `K`: a modular functor on `P_K` for which one
family of isomorphisms takes the space of each labelled marked surface `(Σ, L, λ)` to the
covariantly constant sections `flatSections hN λ L` of the vacua tensored with the power `c / 2` of
the abelian vacua, in the frame that the Lagrangian subgroup `L` fixes, so that morphisms act by
push-forward and the change of frame from `f_* L₁` to `L₂` with the anomaly, disjoint unions by
products and glueing by sewing (`IsVacuaIdentification`).  One exists for every `N ≥ 2` and every
level (`FarTopology.ConformalBlocks.exists_isVacuaIdentification_level`).  This fixes `V` up to
isomorphism and one nonzero scalar of the glueing for each label: given one such functor, the others
are exactly those isomorphic to it after such a rescaling
(`FarTopology.ConformalBlocks.VacuaClass.iff_exists_isomorphism_rescale`).

See more: andersen-ueno-rt-from-cft p.22
See more: Andersen, Ueno (2007), Geometric construction of modular functors from conformal field theory, Theorem 6.1
Convention: the twist by abelian vacua is read in the frame of `L`; the functor is fixed up to isomorphism and the one scalar of the sewing elements of each label, the pairing of `H λ` and `H λ†` being given up to a scalar (TUY); `L` is an integral subgroup of first cohomology, by Poincaré duality. -/
def IsVacuaModularFunctor (V : BordismB.ModularFunctor (LevelLabel hN K)) : Prop :=
  ∃ e : ∀ X : BordismB.MarkedSurface.Labeled (LevelLabel hN K),
      V.obj X ≃ₗ[ℂ] flatSections hN (labelWeight X) X.toMarkedSurface.lagrangian,
    IsVacuaIdentification V e

end FarTopology.ConformalBlocks

end
