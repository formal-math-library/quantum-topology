import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.CobordismLurie.Completion.Proofs.Diagram

/-!
# Injectively fibrant models of symmetric monoidal complete fold Segal spaces

## Main results

* `TensorCat.exists_fibrantModel`
-/

universe w

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge

namespace TensorCat

open Canon

/-- A symmetric monoidal complete fold Segal space has an injectively fibrant model. -/
theorem exists_fibrantModel {n : ℕ} {A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (hA : IsSymmetricMonoidalComplete A) :
    ∃ (Z : GammaSpace.{w} n) (r : A ⟶ ofGammaSpace Z),
      (∀ m K, HigherCat.IsWeakEquivalence ((r.app m).app K)) ∧ IsInjectivelyFibrant Z ∧
        Z.IsSymmetricMonoidalCompleteNFoldSegalSpace := by
  have kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K) := fun m K ↦ (hA.2 m).2.1 K.unop
  obtain ⟨Z, η, -, hZ, hη⟩ := InjectiveReplacement.exists_replacement (Y := toGammaSpace A)
    fun p ↦ kA _ p.2
  refine ⟨Z, CobordismLurie.Completion.toDiagramAndBack A ≫
    Functor.whiskerLeft toCanonGamma (Functor.curry.map η), fun m K ↦ ?_, hZ,
    ⟨(CobordismLurie.Completion.isSymmetricMonoidal_toGammaSpace hA.1 kA).of_levelwise hη
      hZ.kanComplex_obj, fun m ↦ ?_⟩⟩
  · exact (HigherCat.isWeakEquivalence_of_isIso ((toGammaSpaceLevel A m).inv.app K)).comp
      ((isWeakEquivalence_iff _).1 (hη (SegalGamma.mk m, K)))
  · exact ((canon_isCompleteNFoldSegalSpace (hA.2 m)).of_levelwise
      (F := (toGammaSpaceLevel A m).inv) (fun K ↦ IsWeakEquivalence.of_isIso _)
        fun K ↦ kA m K).of_levelwise (F := (Functor.curry.map η).app (SegalGamma.mk m))
          (fun K ↦ hη (SegalGamma.mk m, K)) fun _ ↦ hZ.kanComplex_obj _

end TensorCat
