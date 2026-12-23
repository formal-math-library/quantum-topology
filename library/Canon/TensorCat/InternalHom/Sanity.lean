/-
Tests for the notions of `Canon.TensorCat.InternalHom`.
-/
import Canon.TensorCat.InternalHom
import Canon.Lemmas.Ostrik.Lineator
import Canon.Lemmas.TensorCat.ActionAdjunction
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Tests for internal Homs and the algebra of internal endomorphisms

* Internal Homs: the universal property of the evaluation; uniqueness up to a unique
  isomorphism; functoriality in both variables, contravariant in the first; the multiplication
  of internal Homs is associative for four objects and the unit morphisms are units for it;
  multiplication and unit do not depend on the representing objects; for an action that is
  additive or linear in the acting variable the representing bijection is additive or linear.
* The algebra of internal endomorphisms: every internal Hom from `X` to `X` carries exactly one
  such algebra; the evaluation is multiplicative and unital, and this fixes multiplication and
  unit; morphisms that respect the evaluations are morphisms of monoid objects; the internal Hom
  from `X` to `Y` is a right module over it, the morphisms induced by the morphisms of `M` are
  morphisms of right modules, and for an object `Z` with a dual the isomorphism between
  `Z ⊗ Hom(X, Y)` and `Hom(X, Z ⊙ₗ Y)` is one.
* Examples: `Y ⊗ X'` for an object `X` with a dual `X'` in a monoidal category acting on
  itself, with the coevaluation as unit of `X ⊗ X'`; function types in the category of types,
  with the composition of functions as multiplication; the internal Homs from the two-element
  type to itself have four elements, none has two, and their algebras are not commutative;
  `Hom(M₁, M₂) ⊗ X'` is an internal Hom from `X ⊙ₗ M₁` to `M₂` and `X ⊗ Hom(M₁, M₂)` is one
  from `M₁` to `X ⊙ₗ M₂`; in finite-dimensional vector spaces internal Homs exist and have the
  product of the dimensions as dimension; for an action through a monoidal functor `F` with a
  right adjoint `I`, the internal Hom from the unit object to `Y` is `I.obj Y`, and `I` of the
  unit object is an algebra.
* Mathlib: an internal Hom is the same as a representation, in the sense of
  `CategoryTheory.Functor.RepresentableBy`, of the functor `Z ↦ (Z ⊙ₗ X ⟶ Y)`; in a braided
  monoidal category acting on itself the internal hom `(ihom X).obj Y` of a closed object is an
  internal Hom from `X` to `Y`.
-/

namespace TensorCat.InternalHomSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite

universe w v₁ u₁ v₂ u₂ u

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- The evaluation `h.ev` of an internal Hom is the morphism that its representing bijection
matches with the identity of its object. -/
theorem ev_eq {X Y : M} (h : InternalHom C X Y) : h.ev = (h.homEquiv h.obj).symm (𝟙 h.obj) :=
  rfl

/-- The multiplication `InternalHom.comp` of internal Homs is the morphism that the representing
bijection of `Hom(X, Z)` matches with the associativity constraint followed by the two
evaluations, the one of `Hom(X, Y)` first. -/
theorem comp_eq {X Y Z : M} (h₁₂ : InternalHom C X Y) (h₂₃ : InternalHom C Y Z)
    (h₁₃ : InternalHom C X Z) :
    InternalHom.comp h₁₂ h₂₃ h₁₃ = h₁₃.homEquiv (h₂₃.obj ⊗ h₁₂.obj)
      ((αₗ h₂₃.obj h₁₂.obj X).hom ≫ h₂₃.obj ⊴ₗ h₁₂.ev ≫ h₂₃.ev) :=
  rfl

/-- The unit morphism `h.unit` of an internal Hom from `X` to `X` is the morphism that its
representing bijection matches with the unit constraint of the action. -/
theorem unit_eq {X : M} (h : InternalHom C X X) : h.unit = h.homEquiv (𝟙_ C) (λₗ X).hom :=
  rfl

/-- The representing bijection is recovered from the evaluation: the morphism `Z ⊙ₗ X ⟶ Y`
matched with `f : Z ⟶ Hom(X, Y)` is `f` acting on `X`, followed by the evaluation. -/
theorem homEquiv_symm_apply {X Y : M} (h : InternalHom C X Y) {Z : C} (f : Z ⟶ h.obj) :
    (h.homEquiv Z).symm f = f ⊵ₗ X ≫ h.ev :=
  h.homEquiv_symm_apply f

/-- A morphism `g : Z ⊙ₗ X ⟶ Y` is the morphism matched with it, acting on `X` and followed by
the evaluation. -/
theorem homEquiv_actionHomLeft_comp_ev {X Y : M} (h : InternalHom C X Y) {Z : C}
    (g : Z ⊙ₗ X ⟶ Y) : h.homEquiv Z g ⊵ₗ X ≫ h.ev = g :=
  h.homEquiv_actionHomLeft_comp_ev g

/-- The universal property of the evaluation: every morphism `Z ⊙ₗ X ⟶ Y` factors through the
evaluation by a unique morphism `Z ⟶ Hom(X, Y)`. -/
theorem existsUnique_actionHomLeft_comp_ev {X Y : M} (h : InternalHom C X Y) {Z : C}
    (g : Z ⊙ₗ X ⟶ Y) : ∃! f : Z ⟶ h.obj, f ⊵ₗ X ≫ h.ev = g := by
  refine ⟨h.homEquiv Z g, homEquiv_actionHomLeft_comp_ev h g, fun f hf => ?_⟩
  rw [← hf, ← homEquiv_symm_apply, Equiv.apply_symm_apply]

/-- Two morphisms into an internal Hom agree as soon as they agree after evaluation. -/
theorem hom_ext_ev {X Y : M} (h : InternalHom C X Y) {Z : C} {f g : Z ⟶ h.obj}
    (w : f ⊵ₗ X ≫ h.ev = g ⊵ₗ X ≫ h.ev) : f = g :=
  h.hom_ext_ev w

/-- **An internal Hom is unique up to a unique isomorphism.**  Two internal Homs from `X` to `Y`
have isomorphic objects, by exactly one isomorphism that carries one evaluation to the other. -/
theorem existsUnique_iso_ev {X Y : M} (h h' : InternalHom C X Y) :
    ∃! i : h.obj ≅ h'.obj, i.hom ⊵ₗ X ≫ h'.ev = h.ev :=
  h.existsUnique_iso_ev h'

/-- The evaluation of a product: evaluating `Hom(Y, Z) ⊗ Hom(X, Y)` on `X` through the
multiplication is evaluating twice. -/
theorem comp_ev {X Y Z : M} (h₁₂ : InternalHom C X Y) (h₂₃ : InternalHom C Y Z)
    (h₁₃ : InternalHom C X Z) :
    InternalHom.comp h₁₂ h₂₃ h₁₃ ⊵ₗ X ≫ h₁₃.ev =
      (αₗ h₂₃.obj h₁₂.obj X).hom ≫ h₂₃.obj ⊴ₗ h₁₂.ev ≫ h₂₃.ev :=
  InternalHom.comp_ev h₁₂ h₂₃ h₁₃

/-- The unit morphism acts on `X` through the evaluation as the unit constraint. -/
theorem unit_ev {X : M} (h : InternalHom C X X) : h.unit ⊵ₗ X ≫ h.ev = (λₗ X).hom :=
  h.unit_ev

/-- The unit morphism of `Hom(Y, Y)` is a left unit for the multiplication of internal Homs. -/
theorem unit_comp {X Y : M} (h₁₂ : InternalHom C X Y) (h₂₂ : InternalHom C Y Y) :
    h₂₂.unit ▷ h₁₂.obj ≫ InternalHom.comp h₁₂ h₂₂ h₁₂ = (λ_ h₁₂.obj).hom :=
  InternalHom.unit_comp h₁₂ h₂₂

/-- The unit morphism of `Hom(X, X)` is a right unit for the multiplication of internal Homs. -/
theorem comp_unit {X Y : M} (h₁₁ : InternalHom C X X) (h₁₂ : InternalHom C X Y) :
    h₁₂.obj ◁ h₁₁.unit ≫ InternalHom.comp h₁₁ h₁₂ h₁₂ = (ρ_ h₁₂.obj).hom :=
  InternalHom.comp_unit h₁₁ h₁₂

/-- The multiplication of internal Homs is associative. -/
theorem comp_assoc {W X Y Z : M} (h₁₂ : InternalHom C W X) (h₂₃ : InternalHom C X Y)
    (h₃₄ : InternalHom C Y Z) (h₁₃ : InternalHom C W Y) (h₂₄ : InternalHom C X Z)
    (h₁₄ : InternalHom C W Z) :
    InternalHom.comp h₂₃ h₃₄ h₂₄ ▷ h₁₂.obj ≫ InternalHom.comp h₁₂ h₂₄ h₁₄ =
      (α_ h₃₄.obj h₂₃.obj h₁₂.obj).hom ≫ h₃₄.obj ◁ InternalHom.comp h₁₂ h₂₃ h₁₃ ≫
        InternalHom.comp h₁₃ h₃₄ h₁₄ :=
  InternalHom.comp_assoc h₁₂ h₂₃ h₃₄ h₁₃ h₂₄ h₁₄

/-- The unit morphism does not depend on the internal Hom chosen: a morphism between two
internal Homs from `X` to `X` that respects the evaluations carries unit to unit. -/
theorem unit_comp_eq_of_ev {X : M} (h h' : InternalHom C X X) (i : h.obj ⟶ h'.obj)
    (w : i ⊵ₗ X ≫ h'.ev = h.ev) : h.unit ≫ i = h'.unit := by
  apply hom_ext_ev h'
  rw [comp_actionHomLeft, Category.assoc, w, unit_ev, unit_ev]

/-- The multiplication does not depend on the internal Homs chosen: morphisms between internal
Homs that respect the evaluations carry multiplication to multiplication. -/
theorem comp_comp_eq_of_ev {X Y Z : M} (h₁₂ h₁₂' : InternalHom C X Y)
    (h₂₃ h₂₃' : InternalHom C Y Z) (h₁₃ h₁₃' : InternalHom C X Z) (i₁₂ : h₁₂.obj ⟶ h₁₂'.obj)
    (i₂₃ : h₂₃.obj ⟶ h₂₃'.obj) (i₁₃ : h₁₃.obj ⟶ h₁₃'.obj)
    (w₁₂ : i₁₂ ⊵ₗ X ≫ h₁₂'.ev = h₁₂.ev) (w₂₃ : i₂₃ ⊵ₗ Y ≫ h₂₃'.ev = h₂₃.ev)
    (w₁₃ : i₁₃ ⊵ₗ X ≫ h₁₃'.ev = h₁₃.ev) :
    InternalHom.comp h₁₂ h₂₃ h₁₃ ≫ i₁₃ = (i₂₃ ⊗ₘ i₁₂) ≫ InternalHom.comp h₁₂' h₂₃' h₁₃' := by
  apply hom_ext_ev h₁₃'
  rw [comp_actionHomLeft, Category.assoc, w₁₃, comp_ev, comp_actionHomLeft, Category.assoc,
    comp_ev, ← actionHom_id, actionAssocIso_hom_naturality_assoc, actionHom_id, actionHom_def,
    Category.assoc, ← actionHomRight_comp_assoc, w₁₂, ← action_exchange_assoc, w₂₃]

/-! ### Functoriality in both variables -/

/-- Functoriality in the second variable: a morphism `f : Y ⟶ Y'` induces exactly one morphism
`Hom(X, Y) ⟶ Hom(X, Y')` that carries the evaluation to the evaluation followed by `f`. -/
theorem existsUnique_postcomp_ev {X Y Y' : M} (h : InternalHom C X Y) (h' : InternalHom C X Y')
    (f : Y ⟶ Y') : ∃! φ : h.obj ⟶ h'.obj, φ ⊵ₗ X ≫ h'.ev = h.ev ≫ f :=
  existsUnique_actionHomLeft_comp_ev h' _

/-- Functoriality in the first variable, which is contravariant: a morphism `g : X' ⟶ X`
induces exactly one morphism `Hom(X, Y) ⟶ Hom(X', Y)` under which evaluating on `X'` is
applying `g` and evaluating on `X`. -/
theorem existsUnique_precomp_ev {X X' Y : M} (h : InternalHom C X Y) (h' : InternalHom C X' Y)
    (g : X' ⟶ X) : ∃! φ : h.obj ⟶ h'.obj, φ ⊵ₗ X' ≫ h'.ev = h.obj ⊴ₗ g ≫ h.ev :=
  existsUnique_actionHomLeft_comp_ev h' _

/-- The induced morphisms in the second variable compose, and the one induced by an identity is
an identity. -/
theorem postcomp_comp_ev {X Y Y' Y'' : M} (h : InternalHom C X Y) (h' : InternalHom C X Y')
    (h'' : InternalHom C X Y'') (f : Y ⟶ Y') (f' : Y' ⟶ Y'') (φ : h.obj ⟶ h'.obj)
    (φ' : h'.obj ⟶ h''.obj) (w : φ ⊵ₗ X ≫ h'.ev = h.ev ≫ f)
    (w' : φ' ⊵ₗ X ≫ h''.ev = h'.ev ≫ f') :
    (φ ≫ φ') ⊵ₗ X ≫ h''.ev = h.ev ≫ f ≫ f' ∧
      ∀ ψ : h.obj ⟶ h.obj, ψ ⊵ₗ X ≫ h.ev = h.ev ≫ 𝟙 Y → ψ = 𝟙 h.obj := by
  refine ⟨?_, fun ψ hψ => hom_ext_ev h ?_⟩
  · rw [comp_actionHomLeft, Category.assoc, w', reassoc_of% w]
  · rw [hψ, Category.comp_id, id_actionHomLeft, Category.id_comp]

/-- The induced morphisms in the first variable compose, in the opposite order. -/
theorem precomp_comp_ev {X X' X'' Y : M} (h : InternalHom C X Y) (h' : InternalHom C X' Y)
    (h'' : InternalHom C X'' Y) (g : X' ⟶ X) (g' : X'' ⟶ X') (φ : h.obj ⟶ h'.obj)
    (φ' : h'.obj ⟶ h''.obj) (w : φ ⊵ₗ X' ≫ h'.ev = h.obj ⊴ₗ g ≫ h.ev)
    (w' : φ' ⊵ₗ X'' ≫ h''.ev = h'.obj ⊴ₗ g' ≫ h'.ev) :
    (φ ≫ φ') ⊵ₗ X'' ≫ h''.ev = h.obj ⊴ₗ (g' ≫ g) ≫ h.ev := by
  rw [comp_actionHomLeft, Category.assoc, w', ← action_exchange_assoc, w, actionHomRight_comp,
    Category.assoc]

/-- The two functorialities commute: the internal Hom is a functor of both variables. -/
theorem precomp_postcomp_ev {X X' Y Y' : M} (h : InternalHom C X Y) (k : InternalHom C X Y')
    (h' : InternalHom C X' Y) (k' : InternalHom C X' Y') (g : X' ⟶ X) (f : Y ⟶ Y')
    (φ : h.obj ⟶ k.obj) (φ' : h'.obj ⟶ k'.obj) (γ : h.obj ⟶ h'.obj) (γ' : k.obj ⟶ k'.obj)
    (wφ : φ ⊵ₗ X ≫ k.ev = h.ev ≫ f) (wφ' : φ' ⊵ₗ X' ≫ k'.ev = h'.ev ≫ f)
    (wγ : γ ⊵ₗ X' ≫ h'.ev = h.obj ⊴ₗ g ≫ h.ev) (wγ' : γ' ⊵ₗ X' ≫ k'.ev = k.obj ⊴ₗ g ≫ k.ev) :
    φ ≫ γ' = γ ≫ φ' := by
  apply hom_ext_ev k'
  rw [comp_actionHomLeft, Category.assoc, wγ', comp_actionHomLeft, Category.assoc, wφ',
    reassoc_of% wγ, ← action_exchange_assoc, wφ]

/-! ### The algebra of internal endomorphisms -/

/-- The multiplication of an algebra of internal endomorphisms. -/
def mulOf {X : M} (A : InternalEnd C X) : A.obj ⊗ A.obj ⟶ A.obj := A.monObj.mul

/-- The unit of an algebra of internal endomorphisms. -/
def oneOf {X : M} (A : InternalEnd C X) : 𝟙_ C ⟶ A.obj := A.monObj.one

/-- **Existence and uniqueness of the algebra structure.**  Every internal Hom from `X` to `X`
is the underlying internal Hom of exactly one algebra of internal endomorphisms: its
multiplication and its unit morphism satisfy the laws of a monoid object. -/
theorem existsUnique_internalEnd {X : M} (h : InternalHom C X X) :
    ∃! A : InternalEnd C X, A.toInternalHom = h := by
  refine ⟨{ toInternalHom := h
            monObj :=
              { one := h.unit
                mul := InternalHom.comp h h h
                one_mul := unit_comp h h
                mul_one := comp_unit h h
                mul_assoc := comp_assoc h h h h h h }
            mul_one_eq := ⟨rfl, rfl⟩ }, rfl, ?_⟩
  rintro ⟨h', m, hm⟩ rfl
  congr 1
  exact MonObj.ext _ _ hm.1

/-- The internal Hom from `X` to `X` has an algebra structure as soon as it exists. -/
theorem nonempty_internalEnd_iff {X : M} :
    Nonempty (InternalEnd C X) ↔ Nonempty (InternalHom C X X) :=
  ⟨fun ⟨A⟩ => ⟨A.toInternalHom⟩, fun ⟨h⟩ => ⟨(existsUnique_internalEnd h).exists.choose⟩⟩

/-- The evaluation is multiplicative: acting on `X` by a product is acting twice. -/
theorem mulOf_ev {X : M} (A : InternalEnd C X) :
    mulOf A ⊵ₗ X ≫ A.ev = (αₗ A.obj A.obj X).hom ≫ A.obj ⊴ₗ A.ev ≫ A.ev := by
  rw [mulOf, A.mul_eq_comp, comp_ev]

/-- The evaluation is unital: the unit of the algebra acts on `X` as the unit constraint. -/
theorem oneOf_ev {X : M} (A : InternalEnd C X) : oneOf A ⊵ₗ X ≫ A.ev = (λₗ X).hom := by
  rw [oneOf, A.one_eq_unit, unit_ev]

/-- The multiplication of the algebra of internal endomorphisms is the only morphism for which
the evaluation is multiplicative. -/
theorem eq_mulOf_of_ev {X : M} (A : InternalEnd C X) (m : A.obj ⊗ A.obj ⟶ A.obj)
    (w : m ⊵ₗ X ≫ A.ev = (αₗ A.obj A.obj X).hom ≫ A.obj ⊴ₗ A.ev ≫ A.ev) : m = mulOf A := by
  apply hom_ext_ev A.toInternalHom
  rw [w, mulOf_ev]

/-- The unit of the algebra of internal endomorphisms is the only morphism that acts on `X`
through the evaluation as the unit constraint. -/
theorem eq_oneOf_of_ev {X : M} (A : InternalEnd C X) (e : 𝟙_ C ⟶ A.obj)
    (w : e ⊵ₗ X ≫ A.ev = (λₗ X).hom) : e = oneOf A := by
  apply hom_ext_ev A.toInternalHom
  rw [w, oneOf_ev]

/-- **The algebra is unique up to a unique isomorphism.**  A morphism between two algebras of
internal endomorphisms of `X` that respects the evaluations is a morphism of monoid objects. -/
theorem isMonHom_of_ev {X : M} (A B : InternalEnd C X) (i : A.obj ⟶ B.obj)
    (w : i ⊵ₗ X ≫ B.ev = A.ev) : IsMonHom i where
  one_hom := by
    have h := unit_comp_eq_of_ev A.toInternalHom B.toInternalHom i w
    rw [← A.one_eq_unit, ← B.one_eq_unit] at h
    exact h
  mul_hom := by
    have h := comp_comp_eq_of_ev A.toInternalHom B.toInternalHom A.toInternalHom
      B.toInternalHom A.toInternalHom B.toInternalHom i i i w w w
    rw [← A.mul_eq_comp, ← B.mul_eq_comp] at h
    exact h

/-- The internal Hom from `X` to `Y` is a right module over the algebra of internal
endomorphisms of `X`: the multiplication of internal Homs is an associative action. -/
theorem comp_mulOf {X Y : M} (A : InternalEnd C X) (h : InternalHom C X Y) :
    InternalHom.comp A.toInternalHom h h ▷ A.obj ≫ InternalHom.comp A.toInternalHom h h =
      (α_ h.obj A.obj A.obj).hom ≫ h.obj ◁ mulOf A ≫ InternalHom.comp A.toInternalHom h h := by
  rw [mulOf, A.mul_eq_comp]
  exact comp_assoc _ _ _ _ _ _

/-- The unit of the algebra of internal endomorphisms of `X` acts trivially on the internal Hom
from `X` to `Y`. -/
theorem comp_oneOf {X Y : M} (A : InternalEnd C X) (h : InternalHom C X Y) :
    h.obj ◁ oneOf A ≫ InternalHom.comp A.toInternalHom h h = (ρ_ h.obj).hom := by
  rw [oneOf, A.one_eq_unit]
  exact comp_unit _ _

/-- The morphism `Hom(X, Y) ⟶ Hom(X, Y')` induced by a morphism `f : Y ⟶ Y'` is a morphism of
right modules over the algebra of internal endomorphisms of `X`: the assignment
`Y ↦ Hom(X, Y)` is a functor to the right modules of this algebra. -/
theorem comp_postcomp {X Y Y' : M} (A : InternalEnd C X) (h : InternalHom C X Y)
    (h' : InternalHom C X Y') (f : Y ⟶ Y') (φ : h.obj ⟶ h'.obj)
    (w : φ ⊵ₗ X ≫ h'.ev = h.ev ≫ f) :
    InternalHom.comp A.toInternalHom h h ≫ φ =
      φ ▷ A.obj ≫ InternalHom.comp A.toInternalHom h' h' := by
  apply hom_ext_ev h'
  have e := comp_ev A.toInternalHom h h
  rw [comp_actionHomLeft, Category.assoc, w, reassoc_of% e, comp_actionHomLeft, Category.assoc,
    comp_ev, whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← action_exchange_assoc, w]

end General

/-! ### Linearity -/

section Linear

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] [Preadditive C] [Preadditive M]

/-- If the action is additive in the acting variable, the representing bijection is additive:
it is an isomorphism of abelian groups. -/
theorem homEquiv_add {X Y : M} (h : InternalHom C X Y)
    (hadd : ∀ {Z Z' : C} (f g : Z ⟶ Z'), (f + g) ⊵ₗ X = f ⊵ₗ X + g ⊵ₗ X) {Z : C}
    (a b : Z ⊙ₗ X ⟶ Y) : h.homEquiv Z (a + b) = h.homEquiv Z a + h.homEquiv Z b :=
  h.homEquiv_add hadd a b

/-- If the action is linear in the acting variable, the representing bijection is linear: it
is an isomorphism of modules over the ring of scalars. -/
theorem homEquiv_smul {k : Type w} [Semiring k] [Linear k C] [Linear k M] {X Y : M}
    (h : InternalHom C X Y)
    (hsmul : ∀ (r : k) {Z Z' : C} (f : Z ⟶ Z'), (r • f) ⊵ₗ X = r • f ⊵ₗ X) (r : k) {Z : C}
    (a : Z ⊙ₗ X ⟶ Y) : h.homEquiv Z (r • a) = r • h.homEquiv Z a :=
  h.homEquiv_smul hsmul r a

end Linear

/-! ### A monoidal category acting on itself: duals -/

section Dual

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Example.  Let a monoidal category act on itself by its tensor product, and let `X` have a
dual `X'`, with evaluation `X' ⊗ X ⟶ 𝟙_ C` and coevaluation `𝟙_ C ⟶ X ⊗ X'`.  Then `Y ⊗ X'` is
an internal Hom from `X` to `Y`: the representing bijection is the adjunction between
`- ⊗ X` and `- ⊗ X'`. -/
def ofExactPairing (X X' Y : C) [ExactPairing X X'] : InternalHom C X Y where
  obj := Y ⊗ X'
  homEquiv Z := tensorRightHomEquiv Z X X' Y
  homEquiv_naturality := fun {Z Z'} f g => by
    apply (tensorRightHomEquiv Z X X' Y).symm.injective
    rw [Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]
    rfl

/-- The evaluation of the internal Hom `Y ⊗ X'` contracts `X'` with `X`. -/
theorem ofExactPairing_ev (X X' Y : C) [ExactPairing X X'] :
    (ofExactPairing X X' Y).ev = (α_ Y X' X).hom ≫ Y ◁ ε_ X X' ≫ (ρ_ Y).hom := by
  show 𝟙 (Y ⊗ X') ▷ X ≫ (α_ Y X' X).hom ≫ Y ◁ ε_ X X' ≫ (ρ_ Y).hom = _
  rw [id_whiskerRight, Category.id_comp]

/-- The unit of the algebra `X ⊗ X'` of internal endomorphisms of `X` is the coevaluation. -/
theorem ofExactPairing_unit (X X' : C) [ExactPairing X X'] :
    (ofExactPairing X X' X).unit = η_ X X' := by
  show (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ X X' ≫ (α_ (𝟙_ C) X X').inv ≫ (λ_ X).hom ▷ X' = η_ X X'
  simp [unitors_equal]

/-- In a monoidal category acting on itself, every internal Hom from an object `X` with a dual
`X'` to an object `Y` is isomorphic to `Y ⊗ X'`. -/
theorem nonempty_iso_tensor_dual (X X' Y : C) [ExactPairing X X'] (h : InternalHom C X Y) :
    Nonempty (h.obj ≅ Y ⊗ X') :=
  ⟨(existsUnique_iso_ev h (ofExactPairing X X' Y)).exists.choose⟩

/-- In a monoidal category acting on itself, every internal Hom from the unit object to `Y` is
isomorphic to `Y`. -/
theorem nonempty_iso_of_unit (Y : C) (h : InternalHom C (𝟙_ C) Y) : Nonempty (h.obj ≅ Y) :=
  ⟨(existsUnique_iso_ev h (ofExactPairing (𝟙_ C) (𝟙_ C) Y)).exists.choose ≪≫ ρ_ Y⟩

end Dual

/-! ### Types acting on themselves: function types -/

section Types

/-- Example.  In the category of types acting on itself by products, the type of functions from
`X` to `Y` is an internal Hom from `X` to `Y`: the representing bijection is currying. -/
def typeHom (X Y : Type u) : InternalHom (Type u) X Y where
  obj := X → Y
  homEquiv Z :=
    { toFun := fun g => ↾fun z x => g (z, x)
      invFun := fun f => ↾fun p : Z × X => f p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  homEquiv_naturality := fun _ _ => rfl

/-- The evaluation of the function type is the application of a function to an argument. -/
theorem typeHom_ev (X Y : Type u) (f : X → Y) (x : X) : (typeHom X Y).ev (f, x) = f x := rfl

/-- The multiplication of function types is the composition of functions, the first factor
being applied last. -/
theorem typeHom_comp (X Y Z : Type u) (g : Y → Z) (f : X → Y) :
    InternalHom.comp (typeHom X Y) (typeHom Y Z) (typeHom X Z) (g, f) = g ∘ f := rfl

/-- The unit morphism of the functions from `X` to `X` picks the identity function. -/
theorem typeHom_unit (X : Type u) (x : PUnit) : (typeHom X X).unit x = id := rfl

/-- Value.  The object of every internal Hom from `X` to `Y` in the category of types is in
bijection with the functions from `X` to `Y`. -/
theorem nonempty_equiv_fun (X Y : Type u) (h : InternalHom (Type u) X Y) :
    Nonempty (h.obj ≃ (X → Y)) :=
  ⟨(existsUnique_iso_ev h (typeHom X Y)).exists.choose.toEquiv⟩

/-- Value.  Every internal Hom from the two-element type to itself has four elements. -/
theorem card_obj_bool (h : InternalHom Type Bool Bool) : Nat.card h.obj = 4 := by
  obtain ⟨e⟩ := nonempty_equiv_fun Bool Bool h
  rw [Nat.card_congr e]
  simp

/-- Non-example.  The two-element type is not the object of an internal Hom from the two-element
type to itself. -/
theorem not_exists_obj_eq_bool : ¬ ∃ h : InternalHom Type Bool Bool, h.obj = Bool := by
  rintro ⟨h, hh⟩
  have h4 := card_obj_bool h
  rw [hh] at h4
  simp at h4

/-- Example.  The functions from a type `X` to itself, with the composition of functions as
multiplication and the identity function as unit, are the algebra of internal endomorphisms of
`X` in the category of types. -/
def typeEnd (X : Type u) : InternalEnd (Type u) X where
  toInternalHom := typeHom X X
  monObj :=
    { one := ↾fun _ => id
      mul := ↾fun p : (X → X) × (X → X) => p.1 ∘ p.2
      one_mul := rfl
      mul_one := rfl
      mul_assoc := rfl }
  mul_one_eq := ⟨rfl, rfl⟩

/-- The multiplication of the algebra of functions is the composition, the first factor being
applied last. -/
theorem mulOf_typeEnd (X : Type u) (g f : X → X) : mulOf (typeEnd X) (g, f) = g ∘ f := rfl

/-- The unit of the algebra of functions is the identity function. -/
theorem oneOf_typeEnd (X : Type u) (x : PUnit) : oneOf (typeEnd X) x = id := rfl

/-- Value.  In every algebra of internal endomorphisms of a type `X`, whatever its object, a
product acts on `X` through the evaluation as its second factor followed by its first. -/
theorem ev_mulOf_apply (X : Type u) (A : InternalEnd (Type u) X) (a b : A.obj) (x : X) :
    A.ev (mulOf A (a, b), x) = A.ev (a, A.ev (b, x)) :=
  types_congr_hom (mulOf_ev A) (((a, b), x) : (A.obj × A.obj) × X)

/-- Value.  In every algebra of internal endomorphisms of a type `X`, the unit acts on `X`
through the evaluation as the identity. -/
theorem ev_oneOf_apply (X : Type u) (A : InternalEnd (Type u) X) (x : X) :
    A.ev (oneOf A PUnit.unit, x) = x :=
  types_congr_hom (oneOf_ev A) ((PUnit.unit, x) : PUnit × X)

/-- Value.  No algebra of internal endomorphisms of the two-element type is commutative. -/
theorem exists_mulOf_ne (A : InternalEnd Type Bool) :
    ∃ a b : A.obj, mulOf A (a, b) ≠ mulOf A (b, a) := by
  obtain ⟨i, hi, -⟩ := existsUnique_iso_ev A.toInternalHom (typeEnd Bool).toInternalHom
  have hmul := (isMonHom_of_ev A (typeEnd Bool) i.hom hi).mul_hom
  have key : ∀ a b : A.obj, i.hom (mulOf A (a, b)) = i.hom a ∘ i.hom b := fun a b =>
    types_congr_hom hmul ((a, b) : A.obj × A.obj)
  refine ⟨i.inv fun _ => true, i.inv fun _ => false, fun h => ?_⟩
  have h2 := congrArg (fun t => i.hom t true) h
  simp only [key] at h2
  have e1 : i.hom (i.inv fun _ => true) = fun _ => true :=
    types_congr_hom i.inv_hom_id _
  have e2 : i.hom (i.inv fun _ => false) = fun _ => false :=
    types_congr_hom i.inv_hom_id _
  rw [e1, e2] at h2
  exact absurd h2 (by decide)

end Types

/-! ### Duals in the acting category, and vector spaces -/

section TensorDual

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- If `X` has a dual `X'` and `Hom(M₁, M₂)` is an internal Hom from `M₁` to `M₂`, then
`Hom(M₁, M₂) ⊗ X'` is an internal Hom from `X ⊙ₗ M₁` to `M₂`. -/
def tensorDual {M₁ M₂ : M} (h : InternalHom C M₁ M₂) (X X' : C) [ExactPairing X X'] :
    InternalHom C (X ⊙ₗ M₁) M₂ where
  obj := h.obj ⊗ X'
  homEquiv Z := (((αₗ Z X M₁).symm.homCongr (Iso.refl M₂)).trans (h.homEquiv (Z ⊗ X))).trans
    (tensorRightHomEquiv Z X X' h.obj)
  homEquiv_naturality := fun {Z Z'} f g => by
    simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
      Category.comp_id]
    apply (tensorRightHomEquiv Z X X' h.obj).symm.injective
    rw [Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply,
      ← h.homEquiv_naturality, whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc]

/-- Every internal Hom from `X ⊙ₗ M₁` to `M₂` is isomorphic to `Hom(M₁, M₂) ⊗ X'`, when `X` has
a dual `X'`. -/
theorem nonempty_iso_tensorDual {M₁ M₂ : M} (h : InternalHom C M₁ M₂) (X X' : C)
    [ExactPairing X X'] (k : InternalHom C (X ⊙ₗ M₁) M₂) : Nonempty (k.obj ≅ h.obj ⊗ X') :=
  ⟨(existsUnique_iso_ev k (tensorDual h X X')).exists.choose⟩

/-- Every internal Hom from `M₁` to `X ⊙ₗ M₂` is isomorphic to `X ⊗ Hom(M₁, M₂)`, when `X` has
a dual `X'`. -/
theorem nonempty_iso_tensorLeft {M₁ M₂ : M} (h : InternalHom C M₁ M₂) (X X' : C)
    [ExactPairing X X'] (k : InternalHom C M₁ (X ⊙ₗ M₂)) : Nonempty (k.obj ≅ X ⊗ h.obj) :=
  ⟨(existsUnique_iso_ev k (h.tensorLeft X X')).exists.choose⟩

/-- The morphisms `M₁ ⟶ X ⊙ₗ M₂` correspond to the morphisms `𝟙_ C ⟶ X ⊗ Hom(M₁, M₂)`, when
`X` has a dual. -/
theorem nonempty_equiv_unit_tensor {M₁ M₂ : M} (h : InternalHom C M₁ M₂) (X X' : C)
    [ExactPairing X X'] : Nonempty ((M₁ ⟶ X ⊙ₗ M₂) ≃ (𝟙_ C ⟶ X ⊗ h.obj)) :=
  ⟨(((λₗ M₁).symm.homCongr (Iso.refl (X ⊙ₗ M₂))).trans ((h.tensorLeft X X').homEquiv (𝟙_ C)))⟩

/-- **The functor `Y ↦ Hom(X, Y)` to the right modules of the algebra of internal endomorphisms
of `X` commutes with the action.**  For an object `Z` with a dual, `Z ⊗ Hom(X, Y)` is isomorphic
to every internal Hom from `X` to `Z ⊙ₗ Y`, by an isomorphism that carries the evaluation of
`Hom(X, Y)` acted on by `Z` to the evaluation, and that is a morphism of right modules over the
algebra of internal endomorphisms of `X`. -/
theorem exists_iso_tensor_comp {X Y : M} (A : InternalEnd C X) (h : InternalHom C X Y)
    (Z Z' : C) [ExactPairing Z Z'] (k : InternalHom C X (Z ⊙ₗ Y)) :
    ∃ t : Z ⊗ h.obj ≅ k.obj, t.hom ⊵ₗ X ≫ k.ev = (αₗ Z h.obj X).hom ≫ Z ⊴ₗ h.ev ∧
      t.hom ▷ A.obj ≫ InternalHom.comp A.toInternalHom k k =
        (α_ Z h.obj A.obj).hom ≫ Z ◁ InternalHom.comp A.toInternalHom h h ≫ t.hom := by
  obtain ⟨t, ht⟩ : ∃ t : Z ⊗ h.obj ≅ k.obj,
      t.hom ⊵ₗ X ≫ k.ev = (αₗ Z h.obj X).hom ≫ Z ⊴ₗ h.ev := by
    obtain ⟨t, ht, -⟩ := existsUnique_iso_ev (h.tensorLeft Z Z') k
    exact ⟨t, ht.trans (h.tensorLeft_ev Z Z')⟩
  refine ⟨t, ht, hom_ext_ev k ?_⟩
  rw [comp_actionHomLeft, Category.assoc, comp_ev, whiskerRight_actionHomLeft, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, ← action_exchange_assoc, ht, comp_actionHomLeft,
    comp_actionHomLeft, Category.assoc, Category.assoc, ht, whiskerLeft_actionHomLeft,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp, comp_ev,
    actionHomRight_comp, actionHomRight_comp, associator_actionHom_assoc,
    tensor_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

end TensorDual

section Vec

/-- Example.  In the finite-dimensional rational vector spaces acting on themselves by the
tensor product, every pair of spaces has an internal Hom. -/
theorem nonempty_internalHom_fgModuleCat (X Y : FGModuleCat.{0} ℚ) :
    Nonempty (InternalHom (FGModuleCat.{0} ℚ) X Y) :=
  ⟨ofExactPairing X (FGModuleCat.FGModuleCatDual ℚ X) Y⟩

/-- Value.  The dimension of every internal Hom from `X` to `Y` in the finite-dimensional
vector spaces is the product of the dimensions of `X` and `Y`. -/
theorem finrank_obj_fgModuleCat (X Y : FGModuleCat.{0} ℚ)
    (h : InternalHom (FGModuleCat.{0} ℚ) X Y) :
    Module.finrank ℚ h.obj = Module.finrank ℚ X * Module.finrank ℚ Y := by
  obtain ⟨i⟩ := nonempty_iso_tensor_dual X (FGModuleCat.FGModuleCatDual ℚ X) Y h
  rw [(FGModuleCat.isoToLinearEquiv i).finrank_eq]
  have e : Module.finrank ℚ (Y ⊗ FGModuleCat.FGModuleCatDual ℚ X : FGModuleCat.{0} ℚ) =
      Module.finrank ℚ (TensorProduct ℚ Y (Module.Dual ℚ X)) := rfl
  rw [e, Module.finrank_tensorProduct, Subspace.dual_finrank_eq, Nat.mul_comm]

end Vec

/-! ### A monoidal functor with a right adjoint -/

section Adjoint

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

attribute [local instance] endofunctorMonoidalCategory

/-- The action of `C` on a monoidal category `D` through a monoidal functor `F : C ⥤ D`:
an object `Z` of `C` acts on an object `Y` of `D` by `F.obj Z ⊗ Y`. -/
abbrev actionThrough (F : C ⥤ D) [F.Monoidal] : MonoidalLeftAction C D :=
  actionOfMonoidalFunctorToEndofunctorMop (F ⋙ curriedActionMop D D)

/-- For a functor `F` with a right adjoint `I`, the morphisms `F.obj Z ⊗ 𝟙_ D ⟶ Y` correspond
to the morphisms `Z ⟶ I.obj Y`: the adjunction, after the unit constraint
`F.obj Z ⊗ 𝟙_ D ≅ F.obj Z`. -/
def adjunctionUnitEquiv (F : C ⥤ D) {I : D ⥤ C} (adj : F ⊣ I) (Z : C) (Y : D) :
    (F.obj Z ⊗ 𝟙_ D ⟶ Y) ≃ (Z ⟶ I.obj Y) :=
  ((ρ_ (F.obj Z)).homCongr (Iso.refl Y)).trans (adj.homEquiv Z Y)

omit [MonoidalCategory C] in
/-- The correspondence `adjunctionUnitEquiv` is natural in `Z`. -/
theorem adjunctionUnitEquiv_naturality (F : C ⥤ D) {I : D ⥤ C} (adj : F ⊣ I) {Z Z' : C}
    (Y : D) (f : Z ⟶ Z') (g : F.obj Z' ⊗ 𝟙_ D ⟶ Y) :
    adjunctionUnitEquiv F adj Z Y (F.map f ▷ 𝟙_ D ≫ g) =
      f ≫ adjunctionUnitEquiv F adj Z' Y g := by
  simp only [adjunctionUnitEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom,
    Category.comp_id]
  rw [← rightUnitor_inv_naturality_assoc, adj.homEquiv_naturality_left]

/-- Example.  Let `C` act on a monoidal category `D` through a monoidal functor `F : C ⥤ D`
that has a right adjoint `I`.  Then `I.obj Y` is an internal Hom from the unit object of `D` to
`Y`, with the adjunction as representing bijection. -/
def ofAdjunction (F : C ⥤ D) [F.Monoidal] {I : D ⥤ C} (adj : F ⊣ I) (Y : D) :
    @InternalHom C _ _ D _ (actionThrough F) (𝟙_ D) Y :=
  letI := actionThrough F
  { obj := I.obj Y
    homEquiv := fun Z => adjunctionUnitEquiv F adj Z Y
    homEquiv_naturality := fun f g => adjunctionUnitEquiv_naturality F adj Y f g }

/-- The evaluation of the internal Hom `I.obj Y` is the counit of the adjunction, after the unit
constraint. -/
theorem ofAdjunction_ev (F : C ⥤ D) [F.Monoidal] {I : D ⥤ C} (adj : F ⊣ I) (Y : D) :
    @InternalHom.ev C _ _ D _ (actionThrough F) (𝟙_ D) Y (ofAdjunction F adj Y) =
      (ρ_ (F.obj (I.obj Y))).hom ≫ adj.counit.app Y := by
  show (ρ_ (F.obj (I.obj Y))).hom ≫ (adj.homEquiv (I.obj Y) Y).symm (𝟙 (I.obj Y)) ≫ 𝟙 Y = _
  rw [Category.comp_id, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Value.  When `C` acts on `D` through a monoidal functor `F` with a right adjoint `I`, every
internal Hom from the unit object of `D` to `Y` is isomorphic to `I.obj Y`. -/
theorem nonempty_iso_rightAdjoint (F : C ⥤ D) [F.Monoidal] {I : D ⥤ C} (adj : F ⊣ I) (Y : D)
    (A : MonoidalLeftAction C D) (hA : A = actionThrough F)
    (h : @InternalHom C _ _ D _ A (𝟙_ D) Y) : Nonempty (h.obj ≅ I.obj Y) := by
  subst hA
  let _ := actionThrough F
  exact ⟨(existsUnique_iso_ev h (ofAdjunction F adj Y)).exists.choose⟩

/-- Example.  When `C` acts on `D` through a monoidal functor `F` with a right adjoint `I`, the
object `I.obj (𝟙_ D)` of `C` carries an algebra of internal endomorphisms of the unit object of
`D`. -/
theorem exists_internalEnd_obj_eq_rightAdjoint (F : C ⥤ D) [F.Monoidal] {I : D ⥤ C}
    (adj : F ⊣ I) (A : MonoidalLeftAction C D) (hA : A = actionThrough F) :
    ∃ E : @InternalEnd C _ _ D _ A (𝟙_ D), E.obj = I.obj (𝟙_ D) := by
  subst hA
  let _ := actionThrough F
  obtain ⟨E, hE, -⟩ := existsUnique_internalEnd (ofAdjunction F adj (𝟙_ D))
  exact ⟨E, by rw [hE]; rfl⟩

end Adjoint

/-! ### Mathlib's representable functors and closed monoidal categories -/

section Mathlib

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- An internal Hom from `X` to `Y` is a representation, in Mathlib's sense, of the functor
`Z ↦ (Z ⊙ₗ X ⟶ Y)` by its object. -/
def representableBy {X Y : M} (h : InternalHom C X Y) :
    ((actionRight C X).op ⋙ yoneda.obj Y).RepresentableBy h.obj where
  homEquiv {Z} := (h.homEquiv Z).symm
  homEquiv_comp {Z Z'} f g := by
    apply (h.homEquiv Z).injective
    have := h.homEquiv_naturality f ((h.homEquiv Z').symm g)
    rw [Equiv.apply_symm_apply] at this
    exact ((h.homEquiv Z).apply_symm_apply _).trans this.symm

/-- Conversely, a representation in Mathlib's sense of the functor `Z ↦ (Z ⊙ₗ X ⟶ Y)` by an
object `A` is an internal Hom from `X` to `Y` with object `A`. -/
def ofRepresentableBy {X Y : M} {A : C}
    (r : ((actionRight C X).op ⋙ yoneda.obj Y).RepresentableBy A) : InternalHom C X Y where
  obj := A
  homEquiv Z := r.homEquiv.symm
  homEquiv_naturality {Z Z'} f g := by
    apply r.homEquiv.injective
    have := r.homEquiv_comp f (r.homEquiv.symm g)
    exact (r.homEquiv.apply_symm_apply _).trans
      ((congrArg (ConcreteCategory.hom (((actionRight C X).op ⋙ yoneda.obj Y).map f.op))
        (r.homEquiv.apply_symm_apply g)).symm.trans this.symm)

/-- The two passages between internal Homs and Mathlib's representations are inverse to each
other: from an internal Hom and back. -/
theorem ofRepresentableBy_representableBy {X Y : M} (h : InternalHom C X Y) :
    ofRepresentableBy (representableBy h) = h :=
  rfl

/-- The two passages between internal Homs and Mathlib's representations are inverse to each
other: from a representation and back. -/
theorem representableBy_ofRepresentableBy {X Y : M} {A : C}
    (r : ((actionRight C X).op ⋙ yoneda.obj Y).RepresentableBy A) :
    representableBy (ofRepresentableBy r) = r :=
  rfl

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]

/-- In a braided monoidal category acting on itself, the internal hom `(ihom X).obj Y` of
Mathlib's closed monoidal categories is an internal Hom from `X` to `Y`: the representing
bijection is the braiding `Z ⊗ X ≅ X ⊗ Z` followed by the adjunction between `X ⊗ -` and
`ihom X`. -/
def ofClosed (X Y : D) [Closed X] : InternalHom D X Y where
  obj := (ihom X).obj Y
  homEquiv Z := ((β_ Z X).homCongr (Iso.refl Y)).trans ((ihom.adjunction X).homEquiv Z Y)
  homEquiv_naturality {Z Z'} f g := by
    simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
    rw [← Adjunction.homEquiv_naturality_left]
    congr 1
    simp

/-- The evaluation of the internal Hom given by a closed object is the braiding followed by
Mathlib's evaluation `X ⊗ (ihom X).obj Y ⟶ Y`. -/
theorem ofClosed_ev (X Y : D) [Closed X] :
    (ofClosed X Y).ev = (β_ ((ihom X).obj Y) X).hom ≫ (ihom.ev X).app Y := by
  change (β_ ((ihom X).obj Y) X).symm.inv ≫
      ((ihom.adjunction X).homEquiv ((ihom X).obj Y) Y).symm (𝟙 _) ≫ 𝟙 Y = _
  rw [Adjunction.homEquiv_symm_apply]
  simp

/-- In the category of types the internal Hom given by Mathlib's closed structure is the type of
morphisms from `X` to `Y`. -/
theorem ofClosed_obj_type (X Y : Type) : (ofClosed X Y).obj = (X ⟶ Y) :=
  rfl

end Mathlib

end TensorCat.InternalHomSanity
