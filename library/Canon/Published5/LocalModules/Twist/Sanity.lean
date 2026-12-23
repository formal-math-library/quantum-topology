import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.ToricRep
import Canon.Lemmas.TensorCat.TwistCentralize
import Canon.Published5.LocalModules.Twist
import Canon.TensorCat.RightModule

/-!
# The twist of local modules: tests

* `isLocal_iff_act_comp_twist`: for `θ_A = 𝟙`, the local modules are exactly the right modules
  whose twist is a module map; `app_eq_id_of_mul_comp`: without `θ_A = 𝟙` the regular module is a
  counterexample.
* `eq_twist`: no other automorphism of the identity functor lies over `θ`.
* `isTwist_twist`: it is a twist for the tensor product over `A` and the braiding of local modules.
* `twist_free`: on the free module `X ⊗ A` it is `θ_X ⊗ A`; `twist_free_unit_three`: over the unit
  object it is the given twist, here with the values `1`, `2`, `2` modulo `7`.
* `twist_free_m`: for the representations of two commuting involutions, twisted by the second of
  them, and the functions on two points that the first one exchanges, a module with twist `-1`.
-/

namespace Published5.LocalModules

open CategoryTheory MonoidalCategory MonObj Limits TensorCat

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] {θ : 𝟭 C ≅ 𝟭 C}

/-- The twist of a local module is the twist of its underlying object. -/
theorem twist_app_val (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) (M : LocalMod A) :
    ((twist hθ hA).hom.app M).1 = θ.hom.app M.X :=
  rfl

/-- It is the twist for which the dimensions of local modules are computed. -/
theorem twist_eq_twistIso (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) :
    twist hθ hA = LocalMod.twistIso hθ hA :=
  rfl

/-- No other automorphism of the identity functor of the local modules lies over `θ`. -/
theorem eq_twist (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) (t : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A))
    (h : ∀ M, (t.hom.app M).1 = θ.hom.app M.X) : t = twist hθ hA := by
  ext M
  exact Subtype.ext (h M)

/-- **The local modules are the right modules whose twist is a module map**, for an algebra `A`
with `θ_A = 𝟙`. -/
theorem isLocal_iff_act_comp_twist (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) (M : RightMod A) :
    RightMod.isLocal A M ↔ M.act ≫ θ.hom.app M.X = θ.hom.app M.X ▷ A ≫ M.act := by
  have h : M.act ≫ θ.hom.app M.X =
      θ.hom.app M.X ▷ A ≫ (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act := by
    have hn : M.act ≫ θ.hom.app M.X = θ.hom.app (M.X ⊗ A) ≫ M.act := θ.hom.naturality M.act
    rw [hn, hθ M.X A, hA]
    erw [tensorHom_id]
    simp only [Category.assoc]
    erw [← BraidedCategory.braiding_naturality_right_assoc,
      ← BraidedCategory.braiding_naturality_left_assoc]
    rfl
  have : IsIso (θ.hom.app M.X ▷ A) := inferInstance
  rw [h, cancel_epi]
  rfl

/-- The twist of `A` is a module map of the regular module only if it is the identity. -/
theorem app_eq_id_of_mul_comp (hθ : IsTwist θ)
    (h : μ[A] ≫ θ.hom.app A = θ.hom.app A ▷ A ≫ μ[A]) : θ.hom.app A = 𝟙 A := by
  have h1 : η[A] ≫ θ.hom.app A = η[A] := by
    have hn : η[A] ≫ θ.hom.app A = θ.hom.app (𝟙_ C) ≫ η[A] := θ.hom.naturality η[A]
    have hu : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) :=
      BalancedCategory.twist_unit_of_tensor (fun X => θ.app X) (fun f => θ.hom.naturality f) hθ
    rw [hn, hu]
    exact Category.id_comp _
  have h2 : η[A] ▷ A ≫ μ[A] ≫ θ.hom.app A = η[A] ▷ A ≫ μ[A] := by
    rw [h, ← comp_whiskerRight_assoc, h1]
  rw [one_mul_assoc, one_mul] at h2
  exact (cancel_epi (λ_ A).hom).1 (h2.trans (Category.comp_id _).symm)

/-- On the free module `X ⊗ A` the twist is `θ_X ⊗ A`. -/
theorem twist_free [IsCommMonObj A] (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) (X : C)
    (h : Centralize X A) :
    ((twist hθ hA).hom.app (LocalMod.free A X h)).1 = θ.hom.app X ▷ A := by
  have h1 : θ.hom.app (X ⊗ A) = θ.hom.app X ▷ A := by
    rw [hθ.app_tensor_of_centralize h, hA]
    exact tensorHom_id _ _
  exact h1

variable [IsCommMonObj A] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The twist of local modules is a twist for the tensor product over `A` and the braiding of
local modules. -/
theorem isTwist_twist (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) :
    IsTwist (twist (A := A) hθ hA) :=
  LocalMod.isTwist_twistIso hθ hA

end General

/-! ### Values over the unit object -/

section Pointed

open Pointed

/-- The quadratic form `2 ^ (x ^ 2)` on `ℤ/3` with values modulo `7` is a twist. -/
theorem isTwist_twistThree : IsTwist twistThree :=
  (isTwist_autOfUnits_iff _).2 (by decide)

/-- The twist of the unit object is the identity. -/
theorem twistThree_unit : twistThree.hom.app (𝟙_ (Pointed bicharThree)) = 𝟙 _ :=
  hom_ext (by decide)

/-- Over the unit object the twist of the free module on `x` is the twist of `x`: in the pointed
category of `2 ^ (x y)` on `ℤ/3` it has the values `1`, `2`, `2` modulo `7`. -/
theorem twist_free_unit_three (x : ZMod 3) :
    scalar ((twist isTwist_twistThree twistThree_unit).hom.app
      (LocalMod.free (𝟙_ (Pointed bicharThree)) ⟨x⟩ (centralize_unit_right _))).1 =
      if x = 0 then 1 else 2 := by
  revert x
  decide

end Pointed

/-! ### Representations of two commuting involutions -/

section Rep

open ToricRep

/-- The action of the second of two commuting involutions, as an automorphism of the identity
functor of their complex representations. -/
noncomputable def fluxTwist : 𝟭 (Rep.{0} ℂ (ℤˣ × ℤˣ)) ≅ 𝟭 (Rep.{0} ℂ (ℤˣ × ℤˣ)) :=
  NatIso.ofComponents (fun X =>
    { hom := X.applyAsHom (1, -1)
      inv := X.applyAsHom (1, -1)
      hom_inv_id := rep_applyAsHom_comp_self X _ (by decide)
      inv_hom_id := rep_applyAsHom_comp_self X _ (by decide) })
    fun f => (Rep.applyAsHom_comm f _).symm

/-- In the symmetric category of representations, the action of a central group element is a
twist. -/
theorem isTwist_fluxTwist : IsTwist fluxTwist := by
  intro X Y
  rw [SymmetricCategory.symmetry_assoc]
  ext : 2
  exact TensorProduct.ext' fun x y => rfl

/-- The algebra of functions on two points that the first involution exchanges. -/
noncomputable abbrev pointAlg : Rep.{0} ℂ (ℤˣ × ℤˣ) :=
  Rep.of chargeRep

noncomputable instance : MonObj pointAlg :=
  repMonObj chargeRep chargeRep_one chargeRep_mul

instance : IsCommMonObj pointAlg where
  mul_comm := braiding_comp_repMul chargeRep chargeRep chargeRep chargeRep_mul chargeRep_mul

/-- The second involution fixes the functions on the two points. -/
theorem fluxTwist_pointAlg : fluxTwist.hom.app pointAlg = 𝟙 pointAlg :=
  flux_chargeAlg

/-- The line on which only the second involution acts, by `-1`. -/
noncomputable abbrev fluxLine : Rep.{0} ℂ (ℤˣ × ℤˣ) :=
  Rep.of (scalarRep chi₂ ℂ)

/-- The free module on the line of sign `-1` over the functions on the two points has the twist
`-1`. -/
theorem twist_free_m :
    (twist isTwist_fluxTwist fluxTwist_pointAlg).hom.app
        (LocalMod.free pointAlg fluxLine (SymmetricCategory.symmetry _ _)) = -𝟙 _ := by
  refine Subtype.ext ((twist_free isTwist_fluxTwist fluxTwist_pointAlg fluxLine _).trans ?_)
  have h : fluxTwist.hom.app fluxLine = -𝟙 fluxLine := flux_m
  rw [h]
  exact ((tensorRight pointAlg).map_neg (f := 𝟙 fluxLine)).trans
    (congrArg Neg.neg ((tensorRight pointAlg).map_id fluxLine))

end Rep

end Published5.LocalModules
