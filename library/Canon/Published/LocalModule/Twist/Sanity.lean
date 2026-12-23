/-
Tests for the twist of local modules.
-/
import Canon.Lemmas.ModularExtension.SVecSquareProduct
import Canon.Lemmas.TensorCat.TwistCentralize
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Published.LocalModule.Twist
import Canon.TensorCat.LocalModule.Braided

/-!
# Tests for the twist of local modules

Let `A` be an algebra in a braided monoidal category `C` with a twist `θ` such that `θ_A = id`.

* The twist of a local module is the twist of its underlying object, and on the free local module
  `X ⊗ A` it is `θ_X ⊗ id`.
* For a commutative algebra `A` it is a twist of the braided monoidal category of local modules.
* A right `A`-module `M` is local if and only if `θ_M` is a morphism of modules.
* Without `θ_A = id` the twist of `A` is not a morphism of modules.
* In the square of super vector spaces, with the diagonal algebra, the twist of the free local module
  on an odd line is `-1`.
-/

namespace Published.LocalModule

namespace TwistSanity

open CategoryTheory MonoidalCategory Limits MonObj

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- Value. The twist of a local module is the twist of its underlying object. -/
theorem twist_hom_app (hθ : TensorCat.IsTwist θ) (hA : θ.hom.app A = 𝟙 A)
    (M : TensorCat.LocalMod A) :
    ((twist A θ hθ hA).hom.app M).1 = θ.hom.app M.X :=
  rfl

/-- Value. The twist of the free local module `X ⊗ A` is the twist of `X` on the first factor. -/
theorem twist_free [IsCommMonObj A] (hθ : TensorCat.IsTwist θ) (hA : θ.hom.app A = 𝟙 A) (X : C)
    (h : TensorCat.Centralize X A) :
    ((twist A θ hθ hA).hom.app (TensorCat.LocalMod.free A X h)).1 = θ.hom.app X ▷ A := by
  rw [twist_hom_app, ← tensorHom_id, ← hA]
  exact hθ.app_tensor_of_centralize h

omit [MonObj A] in
/-- Property. A right module over `A` is local if and only if its twist is a morphism of modules. -/
theorem act_local_iff (hθ : TensorCat.IsTwist θ) (hA : θ.hom.app A = 𝟙 A) {X : C}
    (act : X ⊗ A ⟶ X) :
    (β_ X A).hom ≫ (β_ A X).hom ≫ act = act ↔
      act ≫ θ.hom.app X = θ.hom.app X ▷ A ≫ act := by
  have h1 : act ≫ θ.hom.app X = θ.hom.app (X ⊗ A) ≫ act := θ.hom.naturality act
  have h2 : θ.hom.app (X ⊗ A) ≫ act =
      θ.hom.app X ▷ A ≫ (β_ X A).hom ≫ (β_ A X).hom ≫ act := by
    simp [hθ X A, hA]
  rw [h1, h2, cancel_epi]

/-- Property. The local modules over a commutative algebra inherit the twist: the automorphism
satisfies the balancing axiom for their tensor product over `A` and their braiding. -/
theorem isTwist_twist [IsCommMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (hθ : TensorCat.IsTwist θ)
    (hA : θ.hom.app A = 𝟙 A) : TensorCat.IsTwist (twist A θ hθ hA) := by
  intro M N
  apply TensorCat.LocalMod.hom_ext
  rw [← cancel_epi (TensorCat.LocalMod.tensorπ M N)]
  have h1 : TensorCat.LocalMod.tensorπ M N ≫ θ.hom.app (M ⊗ N).X =
      θ.hom.app (M.X ⊗ N.X) ≫ TensorCat.LocalMod.tensorπ M N := θ.hom.naturality _
  have h2 (M N : TensorCat.LocalMod A) : TensorCat.LocalMod.tensorπ M N ≫ (β_ M N).hom.1 =
      (β_ M.X N.X).hom ≫ TensorCat.LocalMod.tensorπ N M :=
    TensorCat.LocalMod.tensorπ_braiding M N
  rw [twist_hom_app, h1, hθ M.X N.X, TensorCat.LocalMod.comp_val, TensorCat.LocalMod.comp_val,
    reassoc_of% h2, reassoc_of% h2, TensorCat.LocalMod.tensorπ_tensorHom]
  simp only [Category.assoc, twist_hom_app]
  rfl

/-- Non-example. The twist of the regular module `A` is a morphism of modules only if `θ_A = id`. -/
theorem app_eq_id_of_mul_comp (hθ : TensorCat.IsTwist θ)
    (h : μ[A] ≫ θ.hom.app A = θ.hom.app A ▷ A ≫ μ[A]) :
    θ.hom.app A = 𝟙 A := by
  have h1 : η[A] ≫ θ.hom.app A = η[A] := by
    simpa [hθ.app_unit] using θ.hom.naturality η[A]
  have h2 : η[A] ▷ A ≫ μ[A] ≫ θ.hom.app A = η[A] ▷ A ≫ μ[A] := by
    rw [h, ← comp_whiskerRight_assoc, h1]
  rw [one_mul_assoc, one_mul] at h2
  rw [← cancel_epi (λ_ A).hom, h2, Category.comp_id]

end General

section SuperSquare

open TensorCat.VecG

/-- The diagonal algebra of the square of super vector spaces has trivial twist. -/
theorem twist_sVecSqAlg :
    (TensorCat.VecG.twist sVecSqCocycle).hom.app sVecSqAlg = 𝟙 sVecSqAlg := by
  have h (a : Bool) : sVecSqCocycle.1.2 (sVecSqAlg.deg a) (sVecSqAlg.deg a) = 1 := by
    cases a
    · exact sVecSqCocycle.2.quad_one
    · exact sVecSqCocycle_diag
  apply TensorCat.VecG.hom_ext
  intro a b
  refine (mat_twist_hom_app sVecSqCocycle sVecSqAlg a b).trans ?_
  refine Eq.trans ?_ (mat_id_apply sVecSqAlg a b).symm
  exact if_congr Iff.rfl (congrArg Units.val (h a)) rfl

/-- Example. Over the diagonal algebra of the square of super vector spaces, the twist of the free
local module on the odd line of the first factor is `-1`. -/
theorem twist_free_odd :
    ((LocalModule.twist sVecSqAlg _ (TensorCat.VecG.isTwist_twist sVecSqCocycle) twist_sVecSqAlg).hom.app
      (TensorCat.LocalMod.free sVecSqAlg ((pushforward sVecSqFst.toCocycleHom).obj
        (single ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
          (Multiplicative.ofAdd 1))) (centralize_sVecSq _ _))).1 = -𝟙 _ := by
  have h1 : sVecSqCocycle.1.2 (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0)) = -1 :=
    zsign_one ℂ
  rw [twist_free]
  have h2 : (TensorCat.VecG.twist sVecSqCocycle).hom.app ((pushforward sVecSqFst.toCocycleHom).obj
        (single ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
          (Multiplicative.ofAdd 1))) = -𝟙 _ := by
    apply TensorCat.VecG.hom_ext
    intro a b
    refine (mat_twist_hom_app sVecSqCocycle _ a b).trans ?_
    refine ((if_pos rfl).trans (congrArg Units.val h1)).trans ?_
    exact congrArg Neg.neg (mat_id_apply_self _ a).symm
  rw [h2]
  exact ((tensorRight sVecSqAlg).map_neg).trans (congrArg Neg.neg (id_whiskerRight _ _))

end SuperSquare

end TwistSanity

end Published.LocalModule
