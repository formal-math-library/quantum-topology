/-
Tests for the multiplication opposite of a tensor category in the presentable setting.
-/
import Canon.Lemmas.PrTensor.MonotoneDay
import Canon.Lemmas.PrTensor.ReverseMonoidal
import Canon.PrTensor.Basic.Sanity
import Canon.PrTensor.Cells.Sanity
import Canon.PrTensor.MultiplicationOpposite
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tests for the multiplication opposite

* The underlying category: the objects, the morphisms and the linear structure of the
  multiplication opposite are those of the tensor category.
* The monoidal structure: the tensor product is the one in the other order, on objects and
  on morphisms; the unit object is the same; the associativity constraint is the inverse
  one, at the objects in the other order; the two unit constraints are exchanged.
* Taking the multiplication opposite twice gives the tensor category back.
* Links: it is the multiplication opposite used in the tests of the cells, and it is
  monoidally equivalent, by the identity on objects, to Mathlib's monoidal opposite; a
  braided tensor category is monoidally equivalent to its multiplication opposite.
* Duals: a right dual in the multiplication opposite is a left dual in the tensor category,
  and conversely. For Day convolution on the unbounded monotone maps some object has a right
  dual, and has none in the multiplication opposite: the multiplication opposite is not the
  tensor category itself.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

universe u

namespace TensCat

variable {k : Type u} [Field k] (C : TensCat k)

/-! ### The underlying category -/

/-- The objects of the multiplication opposite are the objects of the tensor category. -/
theorem mulOpposite_carrier : C.mulOpposite.carrier = C.carrier :=
  rfl

/-- The identity functor to the multiplication opposite is a bijection on objects. -/
theorem toMulOpposite_obj_bijective : Function.Bijective C.toMulOpposite.obj :=
  Function.bijective_id

/-- The identity functor to the multiplication opposite is a bijection on morphisms: the
morphisms of the multiplication opposite are those of the tensor category. -/
theorem toMulOpposite_map_bijective (x y : C.carrier) :
    Function.Bijective (C.toMulOpposite.map : (x ⟶ y) → _) :=
  Function.bijective_id

/-- The sum of morphisms of the multiplication opposite is that of the tensor category. -/
theorem toMulOpposite_map_add {x y : C.carrier} (f g : x ⟶ y) :
    C.toMulOpposite.map (f + g) = C.toMulOpposite.map f + C.toMulOpposite.map g :=
  rfl

/-- The multiples of morphisms of the multiplication opposite are those of the tensor
category. -/
theorem toMulOpposite_map_smul {x y : C.carrier} (r : k) (f : x ⟶ y) :
    C.toMulOpposite.map (r • f) = r • C.toMulOpposite.map f :=
  rfl

/-! ### The monoidal structure -/

/-- The tensor product of the multiplication opposite is the tensor product in the other
order. -/
theorem toMulOpposite_tensorObj (x y : C.carrier) :
    C.toMulOpposite.obj x ⊗ C.toMulOpposite.obj y = C.toMulOpposite.obj (y ⊗ x) :=
  rfl

/-- The tensor product of morphisms of the multiplication opposite is the tensor product in
the other order. -/
theorem toMulOpposite_tensorHom {x x' y y' : C.carrier} (f : x ⟶ x') (g : y ⟶ y') :
    C.toMulOpposite.map f ⊗ₘ C.toMulOpposite.map g = C.toMulOpposite.map (g ⊗ₘ f) :=
  rfl

/-- Tensoring a morphism with an object on the left, in the multiplication opposite, is
tensoring with it on the right. -/
theorem toMulOpposite_whiskerLeft (x : C.carrier) {y y' : C.carrier} (g : y ⟶ y') :
    C.toMulOpposite.obj x ◁ C.toMulOpposite.map g = C.toMulOpposite.map (g ▷ x) :=
  rfl

/-- The unit object of the multiplication opposite is the unit object. -/
theorem toMulOpposite_tensorUnit :
    𝟙_ C.mulOpposite.carrier = C.toMulOpposite.obj (𝟙_ C.carrier) :=
  rfl

/-- The associativity constraint of the multiplication opposite is the inverse of the
associativity constraint, at the objects in the other order. -/
theorem toMulOpposite_associator (x y z : C.carrier) :
    (α_ (C.toMulOpposite.obj x) (C.toMulOpposite.obj y) (C.toMulOpposite.obj z)).hom =
      C.toMulOpposite.map (α_ z y x).inv :=
  rfl

/-- The left unit constraint of the multiplication opposite is the right unit constraint. -/
theorem toMulOpposite_leftUnitor (x : C.carrier) :
    (λ_ (C.toMulOpposite.obj x)).hom = C.toMulOpposite.map (ρ_ x).hom :=
  rfl

/-- The right unit constraint of the multiplication opposite is the left unit constraint. -/
theorem toMulOpposite_rightUnitor (x : C.carrier) :
    (ρ_ (C.toMulOpposite.obj x)).hom = C.toMulOpposite.map (λ_ x).hom :=
  rfl

/-! ### Involution and links -/

/-- The multiplication opposite of the multiplication opposite is the tensor category
itself. -/
theorem mulOpposite_mulOpposite : C.mulOpposite.mulOpposite = C :=
  rfl

/-- The multiplication opposite is the one that the tests of the cells use. -/
theorem mulOpposite_eq_mop : C.mulOpposite = C.mop :=
  rfl

/-- The multiplication opposite is the monoidal opposite: there is a monoidal equivalence
from the multiplication opposite of `C` to Mathlib's monoidal opposite of the category of
`C` that is the identity on objects. -/
theorem mulOpposite_exists_monoidal :
    ∃ (F : C.mulOpposite.carrier ⥤ C.carrierᴹᵒᵖ) (_ : F.Monoidal), F.IsEquivalence ∧
      ∀ x : C.carrier, F.obj (C.toMulOpposite.obj x) = MonoidalOpposite.mop x :=
  ⟨mopFunctor C.carrier, PrTensorLemmas.mopFunctorMonoidal C.carrier,
    (MonoidalOpposite.mopEquiv C.carrier).isEquivalence_functor, fun _ => rfl⟩

/-- A braided tensor category is monoidally equivalent to its multiplication opposite, by a
functor that is the identity on objects. -/
theorem _root_.PrTensor.BrTensCat.exists_monoidal_toTensCat_mulOpposite (A : BrTensCat k) :
    ∃ (F : A.carrier ⥤ A.toTensCat.mulOpposite.carrier) (_ : F.Monoidal), F.IsEquivalence ∧
      ∀ x : A.carrier, F.obj x = A.toTensCat.toMulOpposite.obj x :=
  BrTensCat.exists_monoidal_toTensCat_mop A

/-! ### Duals -/

/-- A right dual in the multiplication opposite is a left dual in the tensor category: an
object has a right dual in `C^mop` if and only if it has a left dual in `C`. -/
theorem nonempty_hasRightDual_toMulOpposite_iff (x : C.carrier) :
    Nonempty (HasRightDual (C.toMulOpposite.obj x)) ↔ Nonempty (HasLeftDual x) := by
  constructor
  · rintro ⟨d⟩
    exact ⟨@HasLeftDual.mk C.carrier _ C.monoidal x d.rightDual
      (@ExactPairing.mk C.carrier _ C.monoidal d.rightDual x d.exact.coevaluation'
        d.exact.evaluation' d.exact.evaluation_coevaluation' d.exact.coevaluation_evaluation')⟩
  · rintro ⟨d⟩
    exact ⟨@HasRightDual.mk C.mulOpposite.carrier _ C.mulOpposite.monoidal x d.leftDual
      (@ExactPairing.mk C.mulOpposite.carrier _ C.mulOpposite.monoidal x d.leftDual
        d.exact.coevaluation' d.exact.evaluation' d.exact.evaluation_coevaluation'
        d.exact.coevaluation_evaluation')⟩

/-- A left dual in the multiplication opposite is a right dual in the tensor category. -/
theorem nonempty_hasLeftDual_toMulOpposite_iff (x : C.carrier) :
    Nonempty (HasLeftDual (C.toMulOpposite.obj x)) ↔ Nonempty (HasRightDual x) :=
  (nonempty_hasRightDual_toMulOpposite_iff C.mulOpposite x).symm

variable (k) in
/-- The functors from the unbounded monotone maps `ℕ → ℕ` to vector spaces, with Day
convolution, as a tensor category in the presentable setting. -/
noncomputable def monotoneDayTensCat : TensCat k where
  carrier := PrTensorLemmas.MonotoneDay k
  isPrTensor := (monotoneDay_isPrTensor_and_hasRightDual k).1

variable (k) in
/-- The multiplication opposite is not the tensor category itself, even up to the identity
functor: for Day convolution on the unbounded monotone maps, the functor corepresented by
the successor map has a right dual and has none in the multiplication opposite. -/
theorem exists_hasRightDual_and_isEmpty_hasRightDual_toMulOpposite :
    ∃ (C : TensCat k) (x : C.carrier),
      Nonempty (HasRightDual x) ∧ IsEmpty (HasRightDual (C.toMulOpposite.obj x)) := by
  obtain ⟨x, hx, hl⟩ :=
    PrTensorLemmas.exists_isCompactProjective_isEmpty_hasLeftDual_monotoneDay k
  refine ⟨monotoneDayTensCat k, x,
    PrTensorLemmas.nonempty_hasRightDual_of_isCompactProjective_monotoneDay k x hx,
    ⟨fun d => ?_⟩⟩
  obtain ⟨d'⟩ :=
    (nonempty_hasRightDual_toMulOpposite_iff (monotoneDayTensCat k) x).1 ⟨d⟩
  exact hl.false d'

end TensCat

end PrTensor
