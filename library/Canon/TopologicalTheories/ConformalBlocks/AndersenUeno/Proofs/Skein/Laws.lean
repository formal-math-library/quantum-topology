/-
The laws of the handles of the field theory of a modular category.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Comm
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Comm.Assembly
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.HandleExists
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Natural
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.SumLaws

/-!
# The laws of handles

In the field theory of a modular category, for colours which list the simple objects once, every
glueing has an isomorphism given by handles, the isomorphisms respect morphisms, glueing maps and
disjoint unions, and two handles may be added in either order.  So `SU(N)` at level `K` has a
skein modular functor.

## Main results

* `FarTopology.ConformalBlocks.Skein.handleLaws`: the laws.
* `FarTopology.ConformalBlocks.exists_isSkeinModularFunctor_level`: the skein modular functor.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

namespace FarTopology.ConformalBlocks

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ} {Λ : Type}
  [ModularFunctor.LabelSet Λ] [Finite Λ] {col : Λ → C} {δ : ∀ S, SurfaceDecoration S}
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}

namespace Skein

/-- **The handles of the field theory of a modular category satisfy the laws**, for colours
which list the simple objects once. -/
theorem handleLaws (hθ : TensorCat.IsModular ℂ θ) (hr : r ^ 2 = TensorCat.premodularDim ℂ θ)
    (hZ : ReshetikhinTuraev.IsGraphTQFT ℂ θ r obj map μ ε) (σ : Λ ≃ TensorCat.SimpleClass C)
    (ψ : ∀ a, col a ≅ (σ a).out) (φ : ∀ a, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ)
    (hfin : ∀ X : Labeled Λ, Module.Finite ℂ (obj (decorationOf δ col X))) :
    HandleLaws φ hZ.1 hfin := by
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  obtain ⟨a, rfl⟩ := hθ.1.1.abelian
  have := hθ.1.1.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hθ.1.1.monoidalLinear
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  have := Finite.of_equiv Λ σ
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  refine
    { exists_glueing := exists_isHandleGlueing hθ hr hZ σ ψ φ hfin
      natural := fun _ _ _ _ f' f hf _ _ he he₂ => he.natural f' f hf he₂
      glueingMap := fun _ _ _ _ f' ι hι hf _ _ he he₂ => he.glueingMap f' ι hι hf he₂
      sum_left := isHandleGlueing_sum_left φ hZ.1 hfin
      sum_right := isHandleGlueing_sum_right φ hZ.1 hfin
      comm := ?_ }
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G₁ G₁₂ G₂ G₂₁ l ι hι ha hb hp hq hG i j _ _ _ _
    he₁ he₁₂ he₂ he₂₁ x
  refine isHandleGlueing_comm_of_square (exists_isHandleGlueing hθ hr hZ σ ψ φ hfin) ι
    (fun i j M₁ M₁₂ M₂ M₂₁ h₁ h₁₂ h₂ h₂₁ y => ?_) i j he₁ he₁₂ he₂ he₂₁ x
  obtain ⟨A, hA, hAy⟩ := exists_map_morphismFunctor_eq hZ.1 hfin (ι i j)
  rw [hAy y]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (map_handle_comm hθ hr hZ
    ⟨ha, hb, hp, hq, hG⟩ (hι i j) h₁ h₁₂ h₂ h₂₁ hA)) y

end Skein

/-- **`SU(N)` at level `K` has a skein modular functor.** -/
theorem exists_isSkeinModularFunctor_level {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    ∃ V : BordismB.ModularFunctor (LevelLabel hN K), IsSkeinModularFunctor hN K V := by
  obtain ⟨σ, hσ⟩ := QuantisationTheory.SkeinFunctor.exists_simpleClassEquiv_levelColour hN hK
  exact exists_isSkeinModularFunctor hN hK fun δ obj map μ ε hZ φ hfin =>
    Skein.handleLaws (QuantisationTheory.SkeinFunctor.isModular_levelTwist hN hK)
      (QuantisationTheory.SkeinFunctor.sq_positiveRoot_levelTwist hN hK).2 hZ σ
      (fun a => (hσ a).some.symm) φ hfin

end FarTopology.ConformalBlocks

end
