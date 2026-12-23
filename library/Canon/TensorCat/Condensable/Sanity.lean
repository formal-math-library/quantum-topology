import Canon.Lemmas.TensorCat.ToricRepFluxAlgebra
import Canon.TensorCat.Condensable
import Canon.TensorCat.Witnesses.ChargeFluxRep
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Tests for condensable algebras

General facts, in a braided linear monoidal category:

* the unit object is condensable as soon as its endomorphisms form a line;
* every morphism from the unit object to a condensable algebra is a scalar multiple of the unit
  of the algebra, which is not zero.

In the category of vector spaces, with the exchange of factors as braiding, the unit object is
condensable, and every condensable algebra is one-dimensional.

Examples in the toric code, the braided category `TensorCat.ChargeFluxRep` of representations of
`ℤˣ × ℤˣ` whose braiding is `x ⊗ y ↦ (-1)^{charge(x) flux(y)} y ⊗ x`:

* the algebra `𝟙 ⊕ e` of functions on two points exchanged by the charge operator is
  condensable, and so is the algebra `𝟙 ⊕ m` of functions on two points exchanged by the flux
  operator;
* the algebra `𝟙 ⊕ f` of the fermion is separable and connected, but not commutative;
* the algebra `𝟙 ⊕ 𝟙` is commutative and separable, but not connected;
* the dual numbers with a nilpotent of charge `-1` are commutative and connected, but not
  separable.
-/

namespace TensorCat

namespace CondensableSanity

open CategoryTheory MonoidalCategory MonObj

section General

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The unit object, with its canonical algebra structure, is condensable as soon as its
endomorphisms form a line. -/
theorem isCondensable_unit (h : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1) :
    IsCondensable k (𝟙_ C) := by
  refine ⟨inferInstance, ⟨(λ_ (𝟙_ C)).inv, ?_, ?_, ?_⟩, h⟩
  · simp
  · simp
    monoidal_coherence
  · simp
    monoidal_coherence

variable [MonoidalPreadditive C] {A : C} [MonObj A]

/-- The unit of a condensable algebra is not zero. -/
theorem one_ne_zero_of_isCondensable (h : IsCondensable k A) : η[A] ≠ 0 := by
  intro h0
  have hid : 𝟙 A = 0 := by
    have h1 := MonObj.mul_one A
    rw [h0, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp] at h1
    rw [← Iso.inv_hom_id (ρ_ A), ← h1, Limits.comp_zero]
  obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.1 h.2.2
  exact hv (by rw [← Category.comp_id v, hid, Limits.comp_zero])

/-- Every morphism from the unit object to a condensable algebra is a scalar multiple of the
unit of the algebra. -/
theorem exists_smul_one_eq_of_isCondensable (h : IsCondensable k A) (f : 𝟙_ C ⟶ A) :
    ∃ c : k, c • η[A] = f := by
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h.2.2
  obtain ⟨c₀, h₀⟩ := hv η[A]
  obtain ⟨c, hc⟩ := hv f
  have hc₀ : c₀ ≠ 0 := fun h0 => one_ne_zero_of_isCondensable h (by rw [← h₀, h0, zero_smul])
  refine ⟨c * c₀⁻¹, ?_⟩
  rw [← h₀, smul_smul, _root_.mul_assoc, inv_mul_cancel₀ hc₀, _root_.mul_one, hc]

end General

section Vec

universe u

variable {k : Type u} [Field k]

/-- The unit object of the category of vector spaces, the field itself, is condensable. -/
theorem isCondensable_unit_moduleCat : IsCondensable k (𝟙_ (ModuleCat.{u} k)) :=
  isCondensable_unit <| (((ModuleCat.homLinearEquiv (S := k)).trans
    (LinearMap.ringLmapEquivSelf k k k)).finrank_eq).trans (Module.finrank_self k)

/-- In the category of vector spaces a condensable algebra is one-dimensional: the morphisms
from the unit object to an algebra are its elements, so a connected algebra is the field. -/
theorem finrank_eq_one_of_isCondensable_moduleCat {A : ModuleCat.{u} k} [MonObj A]
    (h : IsCondensable k A) : Module.finrank k A = 1 := by
  rw [← h.2.2]
  exact (((ModuleCat.homLinearEquiv (S := k)).trans
    (LinearMap.ringLmapEquivSelf k k A)).finrank_eq).symm

end Vec

section Toric

open ChargeFluxRep

/-- In the toric code, the Drinfeld centre of `ℤ/2`-graded vector spaces, the algebra `𝟙 ⊕ e`
is condensable: it is the algebra of functions on the group `ℤ/2`, two points exchanged by the
charge operator, among the representations of `ℤ/2`, the objects of trivial flux. -/
theorem isCondensable_chargeAlg : IsCondensable ℂ chargeAlg :=
  ⟨inferInstance,
    ⟨ToricRep.permSection (MonoidHom.fst ℤˣ ℤˣ), ToricRep.permSection_comp_mul _,
      ToricRep.whiskerLeft_permSection _, ToricRep.permSection_whiskerRight _⟩,
    ToricRep.finrank_hom_unit_permAlg (MonoidHom.fst ℤˣ ℤˣ) (-1, 1) (by decide)⟩

/-- In the toric code the algebra `𝟙 ⊕ m`, the functions on two points exchanged by the flux
operator, is condensable as well: its charge is trivial, so the braiding on it is the exchange
of factors. -/
theorem isCondensable_fluxAlg : IsCondensable ℂ (permAlg (MonoidHom.snd ℤˣ ℤˣ)) :=
  ⟨⟨(ToricRep.isCommMonObj_permAlg_of_charge (MonoidHom.snd ℤˣ ℤˣ) rfl).mul_comm⟩,
    ⟨ToricRep.permSection (MonoidHom.snd ℤˣ ℤˣ), ToricRep.permSection_comp_mul _,
      ToricRep.whiskerLeft_permSection _, ToricRep.permSection_whiskerRight _⟩,
    ToricRep.finrank_hom_unit_permAlg (MonoidHom.snd ℤˣ ℤˣ) (1, -1) (by decide)⟩

/-- In the toric code the algebra `𝟙 ⊕ f` of the fermion is separable and connected, but it is
not condensable: it is not commutative. -/
theorem not_isCondensable_fermionAlg :
    IsSeparableAlgebra fermionAlg ∧ Module.finrank ℂ (𝟙_ ChargeFluxRep ⟶ fermionAlg) = 1 ∧
      ¬ IsCondensable ℂ fermionAlg :=
  ⟨⟨ToricRep.permSection ToricRep.fermionSign, ToricRep.permSection_comp_mul _,
      ToricRep.whiskerLeft_permSection _, ToricRep.permSection_whiskerRight _⟩,
    ToricRep.finrank_hom_unit_permAlg ToricRep.fermionSign (-1, 1) (by decide),
    fun h => ToricRep.not_isCommMonObj_permAlg_fermionSign ⟨h.1.mul_comm⟩⟩

/-- In the toric code the algebra `𝟙 ⊕ 𝟙` of functions on two points with trivial action is
commutative and separable, but it is not condensable: it is not connected. -/
theorem not_isCondensable_trivAlg :
    IsCommMonObj trivAlg ∧ IsSeparableAlgebra trivAlg ∧ ¬ IsCondensable ℂ trivAlg :=
  ⟨inferInstance,
    ⟨ToricRep.permSection 1, ToricRep.permSection_comp_mul _,
      ToricRep.whiskerLeft_permSection _, ToricRep.permSection_whiskerRight _⟩,
    fun h => ToricRep.finrank_hom_unit_permAlg_one h.2.2⟩

/-- In the toric code the dual numbers with a nilpotent of charge `-1` are commutative and
connected, but not condensable: they are not separable. -/
theorem not_isCondensable_dualAlg :
    IsCommMonObj dualAlg ∧ Module.finrank ℂ (𝟙_ ChargeFluxRep ⟶ dualAlg) = 1 ∧
      ¬ IsCondensable ℂ dualAlg :=
  ⟨inferInstance, ToricRep.finrank_hom_unit_dualAlg, fun h => by
    obtain ⟨s, hs, hl, hr⟩ := h.2.1
    exact ToricRep.dualAlg_no_section s hs hl hr⟩

end Toric

end CondensableSanity

end TensorCat
