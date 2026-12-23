import Canon.PrTensor.Presentation.Proofs.Model4.Small.Collapse
import Canon.PrTensor.Presentation.Proofs.Model4.Small.GammaLevels
import Canon.PrTensor.Presentation.Proofs.Transport.Equivalence

/-!
# Small models of symmetric monoidal complete fold Segal spaces

A symmetric monoidal complete fold Segal space with small classes of cells maps by a levelwise
weak homotopy equivalence to the lift of a diagram of Kan complexes in the smaller universe.

## Main results

* `BraidedDualizability.BrTensModel.Small.isSymmetricMonoidalComplete_target`
* `BraidedDualizability.BrTensModel.Small.exists_smallGammaModel`
-/

universe w v

open CategoryTheory Simplicial Opposite Limits HigherCat

namespace BraidedDualizability.BrTensModel.Small

/-- A functor out of `Γ` with Kan levels under a levelwise weak equivalence from a symmetric
monoidal complete fold Segal space is one. -/
theorem isSymmetricMonoidalComplete_target {n : ℕ}
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} n} (φ : A ⟶ A')
    (kA' : ∀ (m : SegalGamma) M, SSet.KanComplex ((A'.obj m).obj M))
    (hφ : ∀ m M, IsWeakEquivalence ((φ.app m).app M)) (hA : IsSymmetricMonoidalComplete A) :
    IsSymmetricMonoidalComplete A' := by
  have kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M) := fun m M => (hA.2 m).2.1 _
  have hc : ∀ m, IsCompleteNFoldSegal (A'.obj m) := fun m =>
    (isCompleteNFoldSegal_iff_of_levelwise (φ.app m) (kA m) (kA' m) (hφ m)).1 (hA.2 m)
  refine ⟨⟨fun m => (hc m).1, fun m K => ?_⟩, hc⟩
  have := kA (1 : ℕ) K
  have := kA' (1 : ℕ) K
  refine (hφ (m : SegalGamma) K).of_comp_left ?_
  have e : (φ.app (m : SegalGamma)).app K ≫
      Pi.lift (fun β : Fin m => (A'.map (SegalGamma.segalMorphism m β)).app K) =
      Pi.lift (fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app K) ≫
        Limits.Pi.map (fun _ : Fin m => (φ.app (1 : ℕ)).app K) := by
    refine Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_π, Pi.lift_π_assoc,
      ← NatTrans.comp_app, ← φ.naturality, NatTrans.comp_app]
  exact e ▸ (hA.1.2 m K).comp (isWeakEquivalence_pi_map fun _ => hφ _ _)

/-- A symmetric monoidal complete fold Segal space with `w`-small classes of cells maps by a
levelwise weak homotopy equivalence to the lift of a diagram of Kan complexes in universe `w`. -/
theorem exists_smallGammaModel {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{max w v} n)
    (hA : IsSymmetricMonoidalComplete A) (h : HasSmallClasses.{w} (A.obj (1 : ℕ))) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
      (r : A ⟶ B ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v}),
      (∀ m K, SSet.KanComplex ((B.obj m).obj K)) ∧
        (∀ m K, SSet.KanComplex (SSet.uliftFunctor.{v}.obj ((B.obj m).obj K))) ∧
          ∀ m K, IsWeakEquivalence ((r.app m).app K) := by
  let D : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{max w v} := Functor.uncurry.obj A
  obtain ⟨B, r, hB, hB', hr⟩ := exists_collapse.{w, v} D (fun j => (hA.2 j.1).2.1 j.2.unop)
    fun j => isHoSmall_gammaLevel hA h j.1 j.2
  refine ⟨Functor.curry.obj B,
    { app := fun m => { app := fun K => r.app (m, K), naturality := ?_ }, naturality := ?_ },
    fun m K => hB (m, K), fun m K => hB' (m, K), fun m K => hr (m, K)⟩
  · intro K L φ
    simpa [D] using r.naturality (X := (m, K)) (Y := (m, L)) ((𝟙 m, φ) : _ × _)
  · intro m m' f
    ext1
    funext K
    simpa [D] using r.naturality (X := (m, K)) (Y := (m', K)) ((f, 𝟙 K) : _ × _)

end BraidedDualizability.BrTensModel.Small
