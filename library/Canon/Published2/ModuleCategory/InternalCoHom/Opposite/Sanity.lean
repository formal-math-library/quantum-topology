/-
Tests for internal co-Homs in the opposite category.
-/
import Canon.Lemmas.Links2.InternalHom.OneObject
import Canon.Published2.ModuleCategory.InternalCoHom.Opposite

/-!
# Tests for internal co-Homs in the opposite module category

* The bijections of the adjunction, read through the coevaluations of the internal co-Homs: they
  determine it.
* A rigid monoidal category acting on itself has this adjunction.
* The one-object category of a commutative group: the bijections are the multiplications by the
  coevaluation of the internal co-Hom, divided by the coevaluation of the duality.
-/

namespace Published2.InternalCoHomOppositeSanity

open CategoryTheory MonoidalCategory MonoidalRightAction Opposite InternalCoHom

universe v₁ u₁ v₂ u₂

attribute [local instance] DualBimodule.leftAction

section General

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]

/-- The morphism `g : ⟨m, n⟩ ⟶ b` is matched with `f : n ⊙ᵣ ᘁb ⟶ m` when the coevaluation of the
internal co-Hom followed by `g` is the coevaluation of the duality followed by `f`. -/
theorem homEquiv_eq_iff [LeftRigidCategory B] {M : Type u₂} [Category.{v₂} M]
    [MonoidalRightAction B M] (h : ∀ X Y : M, InternalCoHom B X Y) {m n : M} {b : B}
    (g : (h m n).obj ⟶ b) (f : n ⊙ᵣ (ᘁb : B) ⟶ m) :
    (oppositeAdjunction h n).homEquiv (op m) b g = f.op ↔
      (h m n).coev ≫ m ⊴ᵣ g =
        ((ρᵣ n).inv ≫ n ⊴ᵣ η_ (ᘁb : B) b ≫ (αᵣ n (ᘁb : B) b).hom) ≫ f ⊵ᵣ b := by
  have e : (oppositeAdjunction h n).homEquiv (op m) b g =
      (((TensorCat.actionRightAdjunction M (ᘁb : B) b).homEquiv n m).symm
        ((h m n).homEquiv b g)).op :=
    DFunLike.congr_fun (congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) (op m)) b) g
  exact (Eq.congr_left e).trans (Quiver.Hom.op_inj.eq_iff.trans ((Equiv.symm_apply_eq _).trans
    (Eq.congr_left ((h m n).homEquiv_eq g))))

/-- A rigid monoidal category acting on itself has internal co-Homs, so it has this adjunction. -/
theorem isRightAdjoint_self [RigidCategory B] (n : B) :
    (MonoidalLeftAction.actionRight B (op n)).IsRightAdjoint :=
  (oppositeAdjunction (fun X Y => ofAdjunction (L := tensorLeft Xᘁ) (tensorLeftAdjunction X Xᘁ) Y)
    n).isRightAdjoint

end General

section OneObject

attribute [local instance] SingleObj.commMonoidalCategory

variable {G : Type} [CommGroup G]

/-- In the one-object category of a commutative group, the internal co-Hom with the coevaluation
`t`. -/
def coHom (t : G) (X Y : SingleObj G) : InternalCoHom (SingleObj G) X Y where
  obj := SingleObj.star G
  homEquiv _ := Equiv.mulRight t
  homEquiv_naturality {_ _} f g := mul_assoc (g : G) f t

/-- With the duality that has the coevaluation `g` and the internal co-Homs that have the
coevaluation `t`, the adjunction multiplies by `t` and divides by `g`. -/
theorem homEquiv_oneObject (g t f : G) :
    letI := OneObject.leftRigid g
    (oppositeAdjunction (coHom t) (SingleObj.star G)).homEquiv (op (SingleObj.star G))
      (SingleObj.star G) f = Quiver.Hom.op (V := SingleObj G) (g⁻¹ * (f * t) : G) := by
  let _ := OneObject.leftRigid g
  refine (homEquiv_eq_iff (coHom t) (m := SingleObj.star G) (n := SingleObj.star G)
    (b := SingleObj.star G) f _).2 ?_
  change f * (1 * t) = (g⁻¹ * (f * t)) * ((1 * g) * 1)
  simp

end OneObject

end Published2.InternalCoHomOppositeSanity
