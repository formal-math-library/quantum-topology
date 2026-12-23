/-
The statement that the skein and the vacua modular functors of sl(N) at level K are isomorphic.
-/
import Canon.Bordism.ModularFunctor.Isomorphism
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.TopologicalTheories.ConformalBlocks.VacuaModularFunctor
import Canon.FurtherNotions.SymmetricGlueing

/-!
# The skein and the vacua modular functor

* `FarTopology.ConformalBlocks.exists_isomorphism_skein_vacua`: for `N ≥ 2` and `K ≥ 1` the
  modular functor of Blanchet's category of `SU(N)` at level `K` is isomorphic to the vacua
  modular functor of `sl(N)` at level `K`.
-/

namespace FarTopology.ConformalBlocks

/-- **Andersen and Ueno's isomorphism between the skein and the vacua modular functors.**  For
`N ≥ 2` and `K ≥ 1` there are a modular functor on `P_K` which Turaev's construction gives for
Blanchet's category `H^{SU(N)}_K` and a vacua modular functor of `sl(N)` at level `K`, both with
symmetric glueing, and any two such functors are isomorphic, with their isomorphisms of disjoint
unions and of glueings.  Moreover every functor of the first kind, with symmetric glueing or not,
is isomorphic to one of the second kind.

Catalogue: qt-thm-w-andersenueno-isomorphism-between-the-skein-and-v
First proved or stated (we believe): Andersen, Ueno (2011), Construction of the Witten-Reshetikhin-Turaev TQFT from conformal field theory (published 2015).
See more: andersen-ueno-rt-from-cft p.2
See more: andersen-ueno-rt-from-cft p.4
See more: andersen-ueno-rt-from-cft p.5
Convention: both functors are relations up to isomorphism and per-label glueing scalars, which symmetric glueing determines up to isomorphism; labels are weights, standing for Young diagrams; Lagrangians are integral subgroups of `H¹` by Poincaré duality (p. 4); diffeomorphism classes replace homeomorphisms. -/
theorem exists_isomorphism_skein_vacua {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    (∃ V : BordismB.ModularFunctor (LevelLabel hN K),
      IsSkeinModularFunctor hN K V ∧ FurtherNotions.HasSymmetricGlueing V) ∧
    (∃ W : BordismB.ModularFunctor (LevelLabel hN K),
      IsVacuaModularFunctor W ∧ FurtherNotions.HasSymmetricGlueing W) ∧
    (∀ V W : BordismB.ModularFunctor (LevelLabel hN K),
      IsSkeinModularFunctor hN K V → FurtherNotions.HasSymmetricGlueing V →
        IsVacuaModularFunctor W → FurtherNotions.HasSymmetricGlueing W →
          Nonempty (BordismB.ModularFunctor.Isomorphism V W)) ∧
    ∀ V : BordismB.ModularFunctor (LevelLabel hN K), IsSkeinModularFunctor hN K V →
      ∃ W : BordismB.ModularFunctor (LevelLabel hN K), IsVacuaModularFunctor W ∧
        Nonempty (BordismB.ModularFunctor.Isomorphism V W) := sorry

end FarTopology.ConformalBlocks
