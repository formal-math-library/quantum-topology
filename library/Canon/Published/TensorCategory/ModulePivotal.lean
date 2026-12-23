/-
The pivotal structure on the modules over a commutative algebra with trivial twist.
-/
import Canon.Lemmas.Links.TensorCategory.ModulePairing
import Canon.Lemmas.Links.TensorCategory.PairingRotation

/-!
# The pivotal structure on the modules over a commutative algebra

Let `C` be a braided monoidal category with a twist `θ` and let `A` be a commutative algebra in `C`
with `θ_A = id`. The right `A`-modules form a monoidal category under `⊗_A`, which is not braided in
general. Nevertheless a pairing `N ⊗_A M ⟶ A` of modules can be turned into a pairing
`M ⊗_A N ⟶ A`, by the twist of `N` and the braiding of `C`. The evaluation of a dual `N` of `M` then
becomes an evaluation that makes `M` a dual of `N`, and so every module with a dual is isomorphic to
its double dual.

* `Published.TensorCategory.twistedModulePairing`: the pairing `M ⊗_A N ⟶ A` of `N ⊗_A M ⟶ A`.
* `Published.TensorCategory.moduleDoubleDualIso`: the isomorphism from a module to its double dual.
* `Published.TensorCategory.modulePivotal`: the pivotal structure on the category of `A`-modules,
  when every module has a dual.
-/

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj TensorCat TensorCat.RightMod
open Published.Links Published.Links.ModulePairing

namespace Published.TensorCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : C} [MonObj A] [IsCommMonObj A]
  (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A)

/-- The *twisted pairing* `M ⊗_A N ⟶ A` of a pairing `f : N ⊗_A M ⟶ A` of modules over a commutative
algebra `A` with trivial twist: on `M ⊗ N` it is the twist of `N`, followed by the braiding
`M ⊗ N ⟶ N ⊗ M` and by `f`. -/
noncomputable def twistedModulePairing {M N : RightMod A} (f : N ⊗ M ⟶ 𝟙_ (RightMod A)) :
    M ⊗ N ⟶ 𝟙_ (RightMod A) :=
  ofPairing (M.X ◁ θ.hom.app N.X ≫ (β_ M.X N.X).hom ≫ tensorπ N M ≫ f.1)
    (twisted_balanced (θ.hom.naturality N.act) (twist_app_tensor hθ hA N.X)
      (pairing_linear f) (pairing_balanced f))
    (twisted_linear (θ.hom.naturality N.act) (twist_app_tensor hθ hA N.X)
      (pairing_linear f) (pairing_balanced f))

/-- The defining formula of the twisted pairing. -/
theorem pairing_twistedModulePairing {M N : RightMod A} (f : N ⊗ M ⟶ 𝟙_ (RightMod A)) :
    pairing (twistedModulePairing θ hθ hA f) =
      M.X ◁ θ.hom.app N.X ≫ (β_ M.X N.X).hom ≫ pairing f :=
  pairing_ofPairing _ _ _

/-- Twisting a pairing twice gives it back, because the twist of `A` is trivial. -/
theorem twistedModulePairing_twistedModulePairing {M N : RightMod A}
    (f : N ⊗ M ⟶ 𝟙_ (RightMod A)) :
    twistedModulePairing θ hθ hA (twistedModulePairing θ hθ hA f) = f := by
  apply pairing_injective
  rw [pairing_twistedModulePairing, pairing_twistedModulePairing]
  have key : ∀ (s : M.X ⟶ M.X) (t : N.X ⟶ N.X) (e : N.X ⊗ M.X ⟶ A),
      N.X ◁ s ≫ (β_ N.X M.X).hom ≫ M.X ◁ t ≫ (β_ M.X N.X).hom ≫ e =
        ((β_ N.X M.X).hom ≫ (β_ M.X N.X).hom ≫ (t ⊗ₘ s)) ≫ e := by
    intro s t e
    rw [tensorHom_def', braiding_naturality_right_assoc, braiding_naturality_right_assoc,
      Category.assoc, Category.assoc, Category.assoc, ← braiding_naturality_left_assoc]
  have h := θ.hom.naturality (pairing f)
  rw [hA] at h
  refine (key _ _ _).trans ?_
  rw [← hθ N.X M.X]
  exact h.symm.trans (Category.comp_id _)

/-- The twisted pairing is natural in the module that is moved to the front. -/
theorem twistedModulePairing_whiskerLeft {M M' N : RightMod A} (g : M' ⟶ M)
    (f : N ⊗ M ⟶ 𝟙_ (RightMod A)) :
    twistedModulePairing θ hθ hA (N ◁ g ≫ f) = g ▷ N ≫ twistedModulePairing θ hθ hA f := by
  apply pairing_injective
  rw [pairing_twistedModulePairing, pairing_whiskerLeft_comp, pairing_whiskerRight_comp,
    pairing_twistedModulePairing]
  dsimp only [Functor.id_obj]
  rw [← whisker_exchange_assoc, braiding_naturality_left_assoc]

/-- A tensor product of modules is moved to the back one factor after the other. -/
theorem twistedModulePairing_tensor {M N K : RightMod A} (f : N ⊗ (K ⊗ M) ⟶ 𝟙_ (RightMod A)) :
    twistedModulePairing θ hθ hA ((α_ N K M).hom ≫ f) =
      (α_ M N K).inv ≫
        twistedModulePairing θ hθ hA ((α_ K M N).inv ≫ twistedModulePairing θ hθ hA f) := by
  apply pairing_injective
  have : Epi (M.X ◁ tensorπ N K) := inferInstanceAs (Epi ((tensorLeft M.X).map (tensorπ N K)))
  have hn : tensorπ N K ≫ θ.hom.app (N ⊗ K).X = θ.hom.app (N.X ⊗ K.X) ≫ tensorπ N K :=
    θ.hom.naturality (tensorπ N K)
  have h := twist_comp_braiding_tensor N.X K.X M.X (hθ N.X K.X)
  rw [← cancel_epi (M.X ◁ tensorπ N K), pairing_associator_inv_comp, pairing_twistedModulePairing,
    pairing_twistedModulePairing]
  dsimp only [Functor.id_obj]
  rw [← whisker_exchange_assoc, braiding_naturality_left_assoc, pairing_associator_inv_comp,
    pairing_twistedModulePairing]
  dsimp only [Functor.id_obj]
  rw [← whisker_exchange_assoc, braiding_naturality_left_assoc, ← whiskerLeft_comp_assoc, hn,
    whiskerLeft_comp_assoc, braiding_naturality_right_assoc, pairing_associator_comp]
  dsimp only [Functor.id_obj]
  rw [reassoc_of% h]

/-- Twisted pairings are a rotation of pairings on the category of modules. -/
noncomputable def moduleRotation : PairingRotation (RightMod A) where
  rot f := twistedModulePairing θ hθ hA f
  rot_rot f := twistedModulePairing_twistedModulePairing θ hθ hA f
  rot_whiskerLeft g f := twistedModulePairing_whiskerLeft θ hθ hA g f
  rot_tensor f := twistedModulePairing_tensor θ hθ hA f

/-- The isomorphism from a module `M` to its double dual: if `N` is a dual of `M` and `K` is a dual
of `N`, the twisted pairing `M ⊗_A N ⟶ A` of the evaluation `N ⊗_A M ⟶ A` corresponds to an
isomorphism `M ≅ K`. -/
noncomputable def moduleDoubleDualIso (M N K : RightMod A) [ExactPairing M N] [ExactPairing N K] :
    M ≅ K where
  hom := tensorRightHomEquiv M N K _ (twistedModulePairing θ hθ hA (ε_ M N)) ≫ (λ_ K).hom
  inv := tensorLeftHomEquiv K M N _ (twistedModulePairing θ hθ hA (ε_ N K)) ≫ (ρ_ M).hom
  hom_inv_id := (moduleRotation θ hθ hA).hom_inv_id M N K
  inv_hom_id := (moduleRotation θ hθ hA).inv_hom_id M N K

/-- The isomorphism from a module `M` to its double dual `K` carries the evaluation `K ⊗_A N ⟶ A` to
the twisted pairing of the evaluation `N ⊗_A M ⟶ A`. -/
theorem moduleDoubleDualIso_evaluation (M N K : RightMod A) [ExactPairing M N]
    [ExactPairing N K] :
    (moduleDoubleDualIso θ hθ hA M N K).hom ▷ N ≫ ε_ N K =
      twistedModulePairing θ hθ hA (ε_ M N) :=
  PairingRotation.tensorRightHomEquiv_evaluation _

/-- The *pivotal structure on the category of modules* over a commutative algebra `A` with trivial
twist, in a braided monoidal category with a twist `θ`, when every module has a dual: the
isomorphism `δ_M : M ≅ M**` is the one for which pairing `δ_M(m)` with an element of `M*` is pairing
that element with `m`, after the twist and the braiding of `C`.

See more: kirillov-ostrik-ade p.14
Convention: modules are right modules, where the source has left ones. It takes a rigid category `C` with a ribbon twist and a rigid algebra `A`, whose modules all have duals; here any twist with `θ_A = id` and any choice of duals in the category of modules is allowed. -/
@[instance_reducible]
noncomputable def modulePivotal [RightRigidCategory (RightMod A)] :
    PivotalCategoryB (RightMod A) where
  pivotalIso M := moduleDoubleDualIso θ hθ hA M (Mᘁ) ((Mᘁ)ᘁ)
  pivotalIso_naturality f := (moduleRotation θ hθ hA).naturality
    (fun M => moduleDoubleDualIso_evaluation θ hθ hA M (Mᘁ) ((Mᘁ)ᘁ)) f
  pivotalIso_tensor M N := (moduleRotation θ hθ hA).tensor
    (fun M => moduleDoubleDualIso_evaluation θ hθ hA M (Mᘁ) ((Mᘁ)ᘁ)) M N

end Published.TensorCategory
