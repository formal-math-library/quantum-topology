/-
The statement that the vacua of `sl(N)` at level `K` form a modular functor.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaModularFunctor

/-!
# Conformal blocks form a modular functor

* `FarTopology.ConformalBlocks.exists_isVacuaModularFunctor`: for `N ≥ 2` and `K ≥ 1` the covariantly
  constant sections of the twisted vacua of `sl(N)` at level `K` form a modular functor.
-/

namespace FarTopology.ConformalBlocks

/-- **The conformal blocks of `sl(N)` at level `K` form a modular functor** (Tsuchiya, Ueno and
Yamada; Andersen and Ueno): for `N ≥ 2` and `K ≥ 1` there is a modular functor on `P_K` with the
involution `λ ↦ -w₀ λ` which is the functor of the covariantly constant sections of the vacua
tensored with the power `c / 2` of the abelian vacua that the Lagrangian subgroup fixes, its
glueing isomorphisms being the sewing.  The spaces are `flatSections` for the Lagrangian of each
surface, constant for the product of the connections of the vacua and of that factor.

Catalogue: qt-thm-w-tuy-sl-n-conformal-blocks-at-level-k-form-a-modu
First proved or stated (we believe): Andersen, Ueno (2003), Geometric construction of modular functors from conformal field theory (published 2007).
See more: andersen-ueno-rt-from-cft p.4
See more: andersen-ueno-rt-from-cft p.22
Convention: marked surfaces are those of Definition 2.1 of the source, page 4: the Lagrangian is a subgroup of first integral homology, given in first cohomology by Poincaré duality. -/
theorem exists_isVacuaModularFunctor {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    ∃ V : BordismB.ModularFunctor (LevelLabel hN K), IsVacuaModularFunctor V := sorry

end FarTopology.ConformalBlocks
