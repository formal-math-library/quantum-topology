/-
Tests for the twist of two quasi-fibre functors.
-/
import Canon.Published2.QuasiFibreTwist
import Canon.Lemmas.QuasiHopf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Tests for the twist of two quasi-fibre functors

* Twists compose, and the comultiplications of the natural endomorphisms of `F` defined by the two
  structures are conjugate under the twist.
* Values: on the representations of a quasi-bialgebra `H` the twist is the action of the quotient of
  two invertible elements of `H ⊗ H`, and on vector spaces it is a quotient of scalars.
-/

namespace Published2.QuasiFibre.Sanity

open CategoryTheory MonoidalCategory

section General

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

/-- The twists of three structures compose. -/
theorem twist_mul_twist (J₁ J₂ J₃ : F.prod F ⋙ tensor D ≅ tensor C ⋙ F) :
    twist J₁ J₂ * twist J₂ J₃ = twist J₁ J₃ := by
  refine Iso.ext ?_
  change (J₃.hom ≫ J₂.inv) ≫ J₂.hom ≫ J₁.inv = J₃.hom ≫ J₁.inv
  simp

/-- A structure `J` gives the natural endomorphism `h` of the functor the comultiplication
`J⁻¹ h J`, a natural endomorphism of `F X ⊗ F Y`. Those of two structures are conjugate under the
twist `T`, that is `Δ₂ h = T⁻¹ (Δ₁ h) T`. -/
theorem comul_eq (J₁ J₂ : F.prod F ⋙ tensor D ≅ tensor C ⋙ F) (h : F ⟶ F) :
    J₂.hom ≫ (tensor C).whiskerLeft h ≫ J₂.inv =
      (twist J₁ J₂).hom ≫ (J₁.hom ≫ (tensor C).whiskerLeft h ≫ J₁.inv) ≫ (twist J₁ J₂).inv := by
  simp [twist]

/-- If two structures of a functor to vector spaces are proportional, then the twist is the
quotient of the scalars. -/
theorem app_eq_smul {k : Type*} [CommRing k] {F : C ⥤ ModuleCat k}
    {J J₁ J₂ : F.prod F ⋙ tensor (ModuleCat k) ≅ tensor C ⋙ F} {r s : kˣ}
    (h₁ : ∀ X, J₁.hom.app X = (r : k) • J.hom.app X)
    (h₂ : ∀ X, J₂.hom.app X = (s : k) • J.hom.app X) (X : C × C) :
    (twist J₁ J₂).hom.app X = ((r⁻¹ * s : kˣ) : k) • 𝟙 _ := by
  rw [← cancel_mono (J₁.hom.app X)]
  refine (?_ : _ = J₂.hom.app X).trans ?_
  · simp [twist]
  · rw [h₁, h₂, Linear.smul_comp, Category.id_comp, smul_smul, mul_comm r⁻¹, Units.val_mul,
      mul_assoc, Units.inv_mul, mul_one]

end General

section Representations

open TensorProduct Hopf Hopf.QuasiBialgebra

universe u

variable {k H : Type u} [Field k] [Ring H] [Algebra k H] (Q : QuasiBialgebra k H)

/-- The forgetful functor from the representations of a quasi-bialgebra to vector spaces. -/
noncomputable def forget : Rep Q ⥤ ModuleCat k where
  obj X := ModuleCat.of k X.V
  map f := ModuleCat.ofHom f.1

/-- An invertible element `J` of `H ⊗ H` makes the forgetful functor a quasi-fibre functor, with the
action of `J` on `X ⊗ Y`. -/
noncomputable def ofUnit (J : (H ⊗[k] H)ˣ) :
    (forget Q).prod (forget Q) ⋙ tensor (ModuleCat k) ≅ tensor (Rep Q) ⋙ forget Q :=
  NatIso.ofComponents (fun X => (LinearMap.GeneralLinearGroup.toLinearEquiv
    (Units.map (extTensorRep X.1.ρ X.2.ρ).toMonoidHom J)).toModuleIso)
    fun f => ModuleCat.hom_ext (IsRepHom.extTensor f.1.2 f.2.2 J.val).symm

/-- **Quasi-bialgebras.** The twist of the structures given by `J₁` and `J₂` is the action of the
element `J₁⁻¹ J₂` of `H ⊗ H`. -/
theorem twist_ofUnit (J₁ J₂ : (H ⊗[k] H)ˣ) (X Y : Rep Q) :
    (twist (ofUnit Q J₁) (ofUnit Q J₂)).hom.app (X, Y) =
      ModuleCat.ofHom (extTensorRep X.ρ Y.ρ (J₁⁻¹ * J₂ : (H ⊗[k] H)ˣ)) := by
  rw [Units.val_mul, map_mul]
  rfl

end Representations

end Published2.QuasiFibre.Sanity
