import Canon.CategoryTheory.Monoidal.TensorOver
import Canon.Lemmas.CategoryTheory.Monoidal.RelativeTensor
import Canon.Published2.MomentMap.Component
import Canon.Published3.ModuleCategory.RelativeTensor
import Mathlib.CategoryTheory.Limits.Types.Coequalizers
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for relative tensor products in a module category

* `exists_desc_iff`: maps out of `P ⊗_F N` are the maps out of `P ⊙ N` that do not see on which side
  `F` acts.
* `tensorOver`: for an object `P` of `A` itself it is the tensor product of a right and a left
  module; `existsUnique_hom`: every right action on an object comes from exactly one map of
  algebras.
* `nonempty_regular_iso`, `isIso_proj_unit`: `P ⊗_F F = P` and `P ⊗_𝟙 N = P ⊙ N`.
* `exists_desc_iff_component`: over the coend algebra, which acts on `P` through a quantum moment
  map, `P ⊗_F 𝟙` is the largest quotient of `P` on which the moment map is the evaluation.
* `nonempty_equiv_orbits`: for a group that acts on a set, the tensor product with a point is the
  set of orbits; `card_self`: for a group that acts on itself it has one element.
-/

namespace Published3.RelativeTensorSanity

open CategoryTheory Limits MonoidalCategory MonoidalRightAction MonObj
open InternalEndAction (characterModule trivialModule)
open RelativeTensor (proj condition existsUnique_desc)

universe v u u'

section General

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {M : Type u'} [Category.{v} M]
  [MonoidalRightAction A M]

/-- If a map out of `P ⊙ F` does not see whether `F` acts on `P` or on itself, then it is determined
by its values at the unit of `F`. -/
theorem act_comp_unit {F : Mon A} {P Q : M} (p : P ⊙ᵣ F.X ⟶ P) (f : P ⊙ᵣ F.X ⟶ Q)
    (h : (αᵣ P F.X F.X).hom ≫ p ⊵ᵣ F.X ≫ f = P ⊴ᵣ μ[F.X] ≫ f) :
    p ≫ (ρᵣ P).inv ≫ P ⊴ᵣ η[F.X] ≫ f = f := by
  rw [← actionUnitIso_inv_naturality_assoc, ← action_exchange_assoc, (Iso.eq_inv_comp _).2 h,
    action_actionHomRight]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← actionHomRight_comp_assoc, MonObj.mul_one, actionHom_rightUnitor]
  simp

variable {F : Mon A} {P : M} [(actionLeft A P).IsLeftAdjoint]

/-- A right action of an algebra on an object comes from exactly one map of algebras to the internal
endomorphisms of the object. -/
theorem existsUnique_hom (p : P ⊙ᵣ F.X ⟶ P) (h₁ : P ⊴ᵣ η[F.X] ≫ p = (ρᵣ P).hom)
    (h₂ : P ⊴ᵣ μ[F.X] ≫ p = (αᵣ P F.X F.X).hom ≫ p ⊵ᵣ F.X ≫ p) :
    ∃! ρ : F ⟶ internalEnd P, P ⊴ᵣ ρ.hom ≫ internalHomEv P P = p :=
  InternalEndAction.existsUnique_hom p h₁ h₂

variable [HasCoequalizers M] (ρ : F ⟶ internalEnd P) (N : A) [ModObj F.X N]

/-- Maps out of the relative tensor product are the maps out of `P ⊙ N` that do not see on which
side `F` acts. -/
theorem exists_desc_iff {Q : M} (f : P ⊙ᵣ N ⟶ Q) :
    (∃! g : relativeTensor ρ N ⟶ Q, proj ρ N ≫ g = f) ↔
      (αᵣ P F.X N).hom ≫ (P ⊴ᵣ ρ.hom ≫ internalHomEv P P) ⊵ᵣ N ≫ f = P ⊴ᵣ γ[F.X, N] ≫ f := by
  refine ⟨?_, existsUnique_desc ρ N f⟩
  rintro ⟨g, rfl, -⟩
  exact (reassoc_of% (condition ρ N)) g

/-- The tensor product with the regular module is the object itself. -/
theorem nonempty_regular_iso :
    letI := ModObj.regular F.X
    Nonempty (relativeTensor ρ F.X ≅ P) := by
  let := ModObj.regular F.X
  obtain ⟨g, hg, -⟩ := existsUnique_desc ρ F.X _ (InternalEndAction.mul_act ρ).symm
  refine ⟨⟨g, (ρᵣ P).inv ≫ P ⊴ᵣ η[F.X] ≫ proj ρ F.X, coequalizer.hom_ext ?_, ?_⟩⟩
  · refine Eq.trans ?_ ((act_comp_unit _ _ (condition ρ F.X)).trans (Category.comp_id _).symm)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hg)
  · rw [Category.assoc, Category.assoc, hg, InternalEndAction.one_act, Iso.inv_hom_id]

/-- Over the unit object nothing is divided out. -/
theorem isIso_proj_unit (ρ : Mon.trivial A ⟶ internalEnd P) (N : A) :
    letI : ModObj (Mon.trivial A).X N := inferInstanceAs (ModObj (𝟙_ A) N)
    IsIso (proj ρ N) := by
  let : ModObj (Mon.trivial A).X N := inferInstanceAs (ModObj (𝟙_ A) N)
  obtain ⟨g, hg, -⟩ := existsUnique_desc ρ N (𝟙 _) (by
    have h : P ⊴ᵣ ρ.hom ≫ internalHomEv P P = (ρᵣ P).hom :=
      (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (actionHomRight_id _ _).symm).trans
        (InternalEndAction.one_act ρ))
    rw [h]
    exact ((reassoc_of% actionHom_leftUnitor (D := M) N P) _).symm)
  exact ⟨g, hg, coequalizer.hom_ext (by
    change proj ρ N ≫ g ≫ proj ρ N = proj ρ N ≫ 𝟙 _
    rw [reassoc_of% hg, Category.comp_id])⟩

end General

section Self

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [HasCoequalizers A] {F : Mon A} {P : A}
  [(actionLeft A P).IsLeftAdjoint] (ρ : F ⟶ internalEnd (A := A) P) (N : A) [ModObj F.X N]

/-- For an object `P` of `A` itself this is the tensor product of a right and a left module in the
sense of `TensorOver`. -/
noncomputable def tensorOver :
    TensorOver (P ◁ ρ.hom ≫ internalHomEv (A := A) P P) γ[F.X, N] where
  pt := relativeTensor (M := A) ρ N
  π := proj (M := A) ρ N
  condition := (Iso.inv_comp_eq _).1 (condition (M := A) ρ N)
  existsUnique_desc f hf := existsUnique_desc (M := A) ρ N f ((Iso.inv_comp_eq _).2 hf)

end Self

section MomentMap

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] {M : Type u'}
  [Category.{v} M] [MonoidalRightAction A M] [HasCoequalizers M]

/-- Let the coend algebra act on `P` through the quantum moment map of an automorphism `Γ` of the
action, and on the unit object through its counit.  The relative tensor product is the largest
quotient of `P` on which the components of the moment map are the evaluations. -/
theorem exists_desc_iff_component (F : BraidedCategory.CoendAlgebra A) {P : M}
    [(actionLeft A P).IsLeftAdjoint] (ρ : F.toMon ⟶ internalEnd P)
    (Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a) (h : IsMomentMap F P Γ ρ.hom)
    (ε : F.toMon ⟶ Mon.trivial A) (hε : F.IsCounit ε) {Q : M} (f : P ⟶ Q) :
    letI := characterModule ε
    (∃ g : relativeTensor ρ (𝟙_ A) ⟶ Q, proj ρ (𝟙_ A) ≫ g = (ρᵣ P).hom ≫ f) ↔
      ∀ (V : A) [HasRightDual V],
        (αᵣ P (Vᘁ : A) V).hom ≫ Published2.MomentMap.component Γ P V ≫ f =
          P ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ P).hom ≫ f := by
  refine (RelativeTensor.exists_desc_iff_coend F ρ ε hε f).trans (forall₂_congr fun V _ => ?_)
  rw [← Category.assoc (αᵣ P (Vᘁ : A) V).hom]
  exact iff_of_eq (congrArg (· ≫ f = _) (h.2 V))

end MomentMap

section Sets

attribute [local instance] InternalEndAction.isLeftAdjoint_type

/-- For a group that acts on a set from the right, the relative tensor product with a point is the
set of orbits. -/
theorem nonempty_equiv_orbits (G X : Type) [Group G] [MulAction Gᵐᵒᵖ X]
    (ρ : MonTypeEquivalenceMon.inverse.obj (MonCat.of G) ⟶ internalEnd (A := Type) X)
    (hρ : X ⊴ᵣ ρ.hom ≫ internalHomEv (A := Type) X X =
      ↾fun x : X × G => MulOpposite.op x.2 • x.1) :
    letI := trivialModule G PUnit
    Nonempty (relativeTensor (M := Type) ρ PUnit ≃ MulAction.orbitRel.Quotient Gᵐᵒᵖ X) := by
  let := trivialModule G PUnit
  have hc := condition (M := Type) ρ PUnit
  obtain ⟨f, hf, -⟩ := existsUnique_desc (M := Type) ρ PUnit
    (↾fun x : X × PUnit => (Quotient.mk'' x.1 : MulAction.orbitRel.Quotient Gᵐᵒᵖ X)) (by
      rw [hρ]
      ext ⟨x, g, _⟩
      exact Quotient.sound ⟨MulOpposite.op g, rfl⟩)
  rw [hρ] at hc
  have hs : Function.Surjective (proj (M := Type) ρ PUnit) :=
    (epi_iff_surjective _).1 (inferInstanceAs (Epi (coequalizer.π _ _)))
  have hf' (x : X) : f (proj (M := Type) ρ PUnit (x, ⟨⟩)) = Quotient.mk'' x :=
    ConcreteCategory.congr_hom (CC := fun X ↦ X) hf (x, ⟨⟩)
  refine ⟨Equiv.ofBijective f ⟨fun s t h => ?_, fun t => ?_⟩⟩
  · obtain ⟨⟨x, _⟩, rfl⟩ := hs s
    obtain ⟨⟨y, _⟩, rfl⟩ := hs t
    obtain ⟨g, rfl⟩ := Quotient.exact ((hf' x).symm.trans (h.trans (hf' y)))
    exact ConcreteCategory.congr_hom (CC := fun X ↦ X) hc (y, (g.unop, ⟨⟩))
  · obtain ⟨x, rfl⟩ := Quotient.mk''_surjective t
    exact ⟨_, hf' x⟩

/-- For a group that acts on itself the relative tensor product with a point is a point. -/
theorem card_self (G : Type) [Group G]
    (ρ : MonTypeEquivalenceMon.inverse.obj (MonCat.of G) ⟶ internalEnd (A := Type) G)
    (hρ : G ⊴ᵣ ρ.hom ≫ internalHomEv (A := Type) G G = ↾fun x : G × G => x.1 * x.2) :
    letI := trivialModule G PUnit
    Nat.card (relativeTensor (M := Type) ρ PUnit) = 1 := by
  obtain ⟨e⟩ := nonempty_equiv_orbits G G ρ hρ
  have : Nonempty (MulAction.orbitRel.Quotient Gᵐᵒᵖ G) := ⟨Quotient.mk'' 1⟩
  have : Subsingleton (MulAction.orbitRel.Quotient Gᵐᵒᵖ G) :=
    (MulAction.pretransitive_iff_subsingleton_quotient Gᵐᵒᵖ G).1 inferInstance
  rw [Nat.card_congr e]
  exact Nat.card_unique

end Sets

end Published3.RelativeTensorSanity
