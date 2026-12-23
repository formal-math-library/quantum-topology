import Canon.CategoryTheory.Bicategory.Monad.Separable
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Types.Basic

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory

namespace QT.Witnesses.CategoryTheory.Bicategory.Monad.Separable

/-- The delooping of the cartesian monoidal category `Type`. -/
abbrev TypeDeloop : Type := MonoidalSingleObj Type

/-- The object of the delooping. -/
abbrev star : TypeDeloop := MonoidalSingleObj.star Type

/-- Every idempotent map of types splits through its fixed points. -/
theorem isIdempotentComplete_hom (a b : TypeDeloop) :
    _root_.CategoryTheory.IsIdempotentComplete (a ⟶ b) := by
  refine ⟨fun (X : Type) p hp => ?_⟩
  let f : X → X := ConcreteCategory.hom (C := Type) p
  have hp' : ∀ x, f (f x) = f x := fun x => types_congr_hom hp x
  exact ⟨{ x : X // f x = x }, TypeCat.ofHom Subtype.val,
    TypeCat.ofHom fun x => (⟨f x, hp' x⟩ : { x : X // f x = x }),
    ConcreteCategory.hom_ext (C := Type) _ _ fun x => Subtype.ext x.2,
    ConcreteCategory.hom_ext (C := Type) _ _ fun _ => rfl⟩

/-- The underlying type of a 1-cell of `TypeDeloop`. -/
abbrev El (p : star ⟶ star) : Type := p

section Monoid

variable {p : star ⟶ star} [MonObj p]

/-- The unit element of a monad of `TypeDeloop`. -/
def one (p : star ⟶ star) [MonObj p] : El p :=
  (show (PUnit : Type) ⟶ El p from monadUnit p) PUnit.unit

/-- The multiplication of a monad of `TypeDeloop`. -/
def mul (p : star ⟶ star) [MonObj p] (x y : El p) : El p :=
  (show (El p × El p : Type) ⟶ El p from monadMul p) (x, y)

theorem mul_one (x : El p) : mul p x (one p) = x :=
  types_congr_hom (MonObj.mul_one p) (x, PUnit.unit)

theorem one_mul (x : El p) : mul p (one p) x = x :=
  types_congr_hom (MonObj.one_mul p) (PUnit.unit, x)

theorem mul_assoc (x y z : El p) : mul p (mul p x y) z = mul p x (mul p y z) :=
  types_congr_hom (MonObj.mul_assoc p) ((x, y), z)

/-- A separable monad of `TypeDeloop` is trivial: every element is the unit. With
`s 1 = (a, b)`, the bimodule laws give `s x = (x * a, b) = (a, b * x)`, so `x * a = a` and
`x = x * (a * b) = a * b = 1`. -/
theorem eq_one_of_separable (Δ : SeparabilitySection p) (x : El p) : x = one p := by
  let s : El p → El p × El p := (show El p ⟶ (El p × El p : Type) from Δ.sec)
  have hm : mul p (s (one p)).1 (s (one p)).2 = one p := types_congr_hom Δ.sec_mul (one p)
  have hd : s (mul p x (one p)) = (mul p x (s (one p)).1, (s (one p)).2) :=
    types_congr_hom Δ.mul_sec_dom (x, one p)
  have hc : s (mul p (one p) x) = ((s (one p)).1, mul p (s (one p)).2 x) :=
    types_congr_hom Δ.mul_sec_cod (one p, x)
  rw [mul_one] at hd
  rw [one_mul] at hc
  have hd1 : (s x).1 = mul p x (s (one p)).1 := (Prod.ext_iff.mp hd).1
  have hc1 : (s x).1 = (s (one p)).1 := (Prod.ext_iff.mp hc).1
  have ha : mul p x (s (one p)).1 = (s (one p)).1 := hd1.symm.trans hc1
  calc x = mul p x (one p) := (mul_one x).symm
    _ = mul p x (mul p (s (one p)).1 (s (one p)).2) := by rw [hm]
    _ = mul p (mul p x (s (one p)).1) (s (one p)).2 := (mul_assoc _ _ _).symm
    _ = one p := by rw [ha, hm]

end Monoid

/-- The delooping of the cartesian monoidal category `Type` is an idempotent complete
2-category: `Type` is idempotent complete, and every separable monad (a monoid with a bimodule
section of its multiplication) is trivial, hence split by the identity adjunction. -/
theorem typeDeloop_isIdempotentComplete : IsIdempotentComplete TypeDeloop where
  isIdempotentComplete_hom := isIdempotentComplete_hom
  isSeparablySplit a p _ hsep := by
    obtain ⟨Δ⟩ := hsep
    have hall : ∀ x y : El p, x = y := fun x y =>
      (eq_one_of_separable Δ x).trans (eq_one_of_separable Δ y).symm
    have hfun : ∀ {X : Type} (f g : X ⟶ El p), f = g := fun f g =>
      ConcreteCategory.hom_ext (C := Type) _ _ fun _ => hall _ _
    refine ⟨a, 𝟙 a, 𝟙 a,
      { adj := Adjunction.id a
        ψ := { hom := TypeCat.ofHom fun _ => one p
               inv := TypeCat.ofHom fun _ => (PUnit.unit, PUnit.unit)
               hom_inv_id := ConcreteCategory.hom_ext (C := Type) _ _ fun _ => rfl
               inv_hom_id := hfun _ _ }
        unit_ψ := hfun _ _
        mul_ψ := hfun _ _ }, ?_⟩
    exact ⟨⟨{ section_ := (Bicategory.rightUnitor (𝟙 a)).inv
              id := ConcreteCategory.hom_ext (C := Type) _ _ fun _ => rfl }⟩⟩

end QT.Witnesses.CategoryTheory.Bicategory.Monad.Separable

