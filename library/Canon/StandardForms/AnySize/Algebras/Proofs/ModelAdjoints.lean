import Canon.StandardForms.AnySize.Algebras.Proofs.FamilyAdjoints
import Canon.StandardForms.AnySize.Algebras.Proofs.HomClauses
import Canon.StandardForms.AnySize.Algebras.Proofs.Model
import Canon.CobordismGeneral.Algebras.Proofs.NerveHomSpace
import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Completion

/-!
# Adjoints in a completion of the model are adjoints of bimodules

A completion of the model is a levelwise weak equivalence on spaces of arrows, so it reflects
adjoints of 1-morphisms; and the chain at the only label carries the adjoint pairs of the model to
adjoint pairs of chains.  So a 1-morphism of the model whose image in the completion has an adjoint
gives a bimodule that has one.

## Main results

* `StandardForms.AnySize.Algebras.exists_isAdjointPair_chain_right`,
  `exists_isAdjointPair_chain_left`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable (k : Type u) [Field k]

/-- From the 1- and 2-morphisms of the value of the model at `⟨1⟩` to those of the chains. -/
def modelChainCells :
    ((moritaModel k).obj (1 : ℕ)).cells 1 ⟶ levelNerves (chainFunctor k) :=
  (doubleNerveCellsIso ((familyFunctor k).obj (1 : ℕ))).hom ≫
    Functor.whiskerRight (singleChainMap k) isoNerveFunctor

variable {k}

/-- The point of chains under a 1-morphism of the model is that of its chain. -/
theorem modelChainCells_app_eq {g : ((((moritaModel k).obj (1 : ℕ)).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {F : Family k 1 1}
    (hg : (((doubleNerveCellsIso ((familyFunctor k).obj (1 : ℕ))).hom.app (op ⦋1⦌)).app
      (op ⦋0⦌)).app (op ⦋0⦌) g =
        isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋1⦌)) F) :
    (((modelChainCells k).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g =
      isoNervePoint (C := (chainFunctor k).obj (op ⦋1⦌)) ((onlyChain k 1).obj F) :=
  (congrArg ((((Functor.whiskerRight (singleChainMap k) isoNerveFunctor).app (op ⦋1⦌)).app
    (op ⦋0⦌)).app (op ⦋0⦌)) hg).trans (isoNerveMap_app_isoNervePoint _ F)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 2} (i : moritaModel k ⟶ C)
  (hi : IsCompletion (i.app (1 : ℕ)))
  {g : ((((moritaModel k).obj (1 : ℕ)).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌} {F : Family k 1 1}
  (hg : (((doubleNerveCellsIso ((familyFunctor k).obj (1 : ℕ))).hom.app (op ⦋1⦌)).app
    (op ⦋0⦌)).app (op ⦋0⦌) g =
      isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋1⦌)) F)

include hi hg

/-- A bimodule whose image in the completion has a right adjoint has one. -/
theorem exists_isAdjointPair_chain_right
    (h : ∃ r, AdmitsAdjoints.IsAdjointPair ((C.obj (1 : ℕ)).cells 1)
      ((((Bridge.cellsMap 1 (i.app (1 : ℕ))).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g) r) :
    ∃ r, AdmitsAdjoints.IsAdjointPair (levelNerves (chainFunctor k))
      (isoNervePoint (C := (chainFunctor k).obj (op ⦋1⦌)) ((onlyChain k 1).obj F)) r := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r₀, hr₀, -⟩ := exists_isAdjointPair_right_of_isCompletion hi
    (fun x y => isCompleteNFoldSegal_homSpace_doubleNerve liftsIsoPairs_familyFunctor x y) hr
  have h := exists_simplex_edges_map (modelChainCells k) (fun _ hω => UnitCounitCell.map _ hω)
    1 2 2 3 g r₀ hr₀
  rw [modelChainCells_app_eq hg] at h
  exact ⟨_, h⟩

/-- A bimodule whose image in the completion has a left adjoint has one. -/
theorem exists_isAdjointPair_chain_left
    (h : ∃ l, AdmitsAdjoints.IsAdjointPair ((C.obj (1 : ℕ)).cells 1) l
      ((((Bridge.cellsMap 1 (i.app (1 : ℕ))).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g)) :
    ∃ l, AdmitsAdjoints.IsAdjointPair (levelNerves (chainFunctor k)) l
      (isoNervePoint (C := (chainFunctor k).obj (op ⦋1⦌)) ((onlyChain k 1).obj F)) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l₀, hl₀, -⟩ := exists_isAdjointPair_left_of_isCompletion hi
    (fun x y => isCompleteNFoldSegal_homSpace_doubleNerve liftsIsoPairs_familyFunctor x y) hl
  have h := exists_simplex_edges_map (modelChainCells k) (fun _ hω => UnitCounitCell.map _ hω)
    1 2 2 3 l₀ g hl₀
  rw [modelChainCells_app_eq hg] at h
  exact ⟨_, h⟩

end StandardForms.AnySize.Algebras
