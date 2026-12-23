/-
Valid lifts through unit pointings.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.MateValid
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.UnitPointing

/-!
# Valid lifts through unit pointings

A unit pointing `π : p ⟶ q ≫ K` between points identifies `p` followed by the left adjoint of `K`
with `q`. So when `p` is identified with `t ≫ K`, the factor of this identification through `π`
is a mate, hence a valid pointing of `t`.

* `BraidedDualizability.IsUnitPointing.exists_mate`: the factor is a mate.
* `BraidedDualizability.RigidField.exists_isValid_of_unitPointing`: it is valid.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability

namespace IsUnitPointing

variable {B : Type u'} [Bicategory.{w, w'} B] {o x y : B} {p : o ⟶ x} {q t : o ⟶ y} {K : y ⟶ x}
  {π : p ⟶ q ≫ K}

/-- The factor of an identification with `t ≫ K` through a unit pointing is the mate of its
transposes. -/
theorem exists_mate (h : IsUnitPointing π) (e : p ≅ t ≫ K) :
    ∃ (l : x ⟶ y) (adj : l ⊣ K) (u : p ≫ l ≅ q),
      π ≫ (u.inv ≫ e.hom ▷ l ≫ (α_ t K l).hom ≫ t ◁ adj.counit ≫ (ρ_ t).hom) ▷ K = e.hom := by
  obtain ⟨l, adj, hi⟩ := h
  refine ⟨l, adj, asIso (adj.homEquiv₂.symm π), adj.homEquiv₂.symm.injective ?_⟩
  have key : ∀ τ : q ⟶ t,
      adj.homEquiv₂.symm (π ≫ τ ▷ K) = adj.homEquiv₂.symm π ≫ τ := fun τ => by
    simp only [Bicategory.Adjunction.homEquiv₂, Equiv.coe_fn_symm_mk]
    calc _ = 𝟙 _ ⊗≫ π ▷ l ⊗≫ (τ ▷ (K ≫ l) ≫ t ◁ adj.counit) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  rw [key, asIso_inv, IsIso.hom_inv_id_assoc]
  simp [Bicategory.Adjunction.homEquiv₂]

end IsUnitPointing

namespace RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} {x y : B}
  {p : labelObj P C₀ (vectObj P C₀) ⟶ x} {q t : labelObj P C₀ (vectObj P C₀) ⟶ y} {K : y ⟶ x}

/-- **Lifts through unit pointings are valid.** -/
theorem exists_isValid_of_unitPointing (hC₀ : ∀ x y, (C₀.hom x y).EssSurj)
    (hA : FreeAdjoints P C₀) (hR : R.IsRigidBrTens) (hp : IsPoint P C₀ R p)
    (hq : IsPoint P C₀ R q) {π : p ⟶ q ≫ K} (hπ : IsUnitPointing π) (e : p ≅ t ≫ K) :
    ∃ τ : q ⟶ t, IsValid P C₀ R τ ∧ π ≫ τ ▷ K = e.hom := by
  obtain ⟨l, adj, u, h⟩ := hπ.exists_mate e
  exact ⟨_, isValid_mate hC₀ hA hR hp hq u adj e, h⟩

end RigidField

end BraidedDualizability

end
