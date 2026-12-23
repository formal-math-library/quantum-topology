/-
Tests for the bimodule category of a module category over a braided category.
-/
import Canon.Lemmas.TensorCat.Picard.BraidedUnit
import Canon.Lemmas.TensorCat.PointedSkelBraided
import Canon.Models.RepRestrictionAction
import Canon.TensorCat.Picard.InducedBimodule
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Tests for induced bimodule categories

* The right action and its two constraints on a general module category.
* For `C` acting on itself the braiding carries the induced bimodule category to the regular one.
* The reversed braiding gives the same right action on a symmetric category, and another one on the
  toric code.
* Module functors are functors of the induced bimodule categories.
* For representations of a group acting on those of another by restriction, both constraints
  exchange the acting vectors.
* On the lines of the toric code, with double braiding `-1`, acting by `x` then `y` and by `y`
  then `x` differ by a sign in both constraints.
-/

noncomputable section

namespace TensorCat.InducedBimoduleSanity

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- For `C` acting on itself the right action is the tensor product in the other order. -/
theorem actionObj_self (m x : C) :
    letI := braidedRightAction C C
    MonoidalRightAction.actionObj m x = x ⊗ m :=
  rfl

/-- The inverse braiding carries the right associator of `C` acting on itself to the associator
of `C`. -/
theorem actionAssocIso_self (m x y : C) :
    letI := braidedRightAction C C
    (β_ m (x ⊗ y)).inv ≫ (α_ m x y).inv =
      (MonoidalRightAction.actionAssocIso m x y).hom ≫ (β_ (x ⊗ m) y).inv ≫
        (β_ m x).inv ▷ y :=
  braidingInv_associativity m x y

/-- The inverse braiding carries the middle associator of `C` acting on itself to the associator
of `C`. -/
theorem middleAssocIso_self (c m d : C) :
    letI := braidedRightAction C C
    letI := braidedBimoduleCategory C C
    (BimoduleCategory.middleAssocIso c m d).hom ≫ c ◁ (β_ m d).inv =
      (β_ (c ⊗ m) d).inv ≫ (α_ c m d).hom :=
  braidingInv_middle c m d

/-- **Comparison with the regular bimodule category.**  For `C` acting on itself the identity,
with a natural isomorphism between the two right actions, respects the right associativity, the
middle associators and the units. -/
theorem exists_comparison_regular :
    letI := braidedRightAction C C
    letI := braidedBimoduleCategory C C
    ∃ e : ∀ m x : C, x ⊗ m ≅ m ⊗ x,
      (∀ {m m' x x' : C} (f : m ⟶ m') (g : x ⟶ x'),
        (g ⊗ₘ f) ≫ (e m' x').hom = (e m x).hom ≫ (f ⊗ₘ g)) ∧
      (∀ m x y : C, (e m (x ⊗ y)).hom ≫ (α_ m x y).inv =
        (MonoidalRightAction.actionAssocIso m x y).hom ≫ (e (x ⊗ m) y).hom ≫
          (e m x).hom ▷ y) ∧
      (∀ c m d : C, (BimoduleCategory.middleAssocIso c m d).hom ≫ c ◁ (e m d).hom =
        (e (c ⊗ m) d).hom ≫ (α_ c m d).hom) ∧
      ∀ m : C, (e m (𝟙_ C)).hom ≫ (ρ_ m).hom =
        (MonoidalRightAction.actionUnitIso (C := C) m).hom :=
  ⟨fun m x => (β_ m x).symm, fun f g => BraidedCategory.braiding_inv_naturality g f,
    fun m x y => braidingInv_associativity m x y, fun c m d => braidingInv_middle c m d,
    fun m => by
      change (β_ m (𝟙_ C)).inv ≫ (ρ_ m).hom = (λ_ m).hom
      simp⟩

variable {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]

/-- Acting on the right by a morphism is acting on the left by it. -/
theorem actionHomRight_eq (m : M) {x y : C} (f : x ⟶ y) :
    letI := braidedRightAction C M
    m ⊴ᵣ f = f ⊵ₗ m :=
  rfl

/-- The right associator twice removed: acting by `x ⊗ y` is acting by `x`, then by `y`, that
is by `y ⊗ x` on the left. -/
theorem actionAssocIso_eq (m : M) (x y : C) :
    letI := braidedRightAction C M
    (αᵣ m x y).hom ≫ (αₗ y x m).inv = (β_ x y).hom ⊵ₗ m := by
  change ((β_ x y).hom ⊵ₗ m ≫ (αₗ y x m).hom) ≫ (αₗ y x m).inv = (β_ x y).hom ⊵ₗ m
  simp

/-- The middle associator exchanges the two acting objects by the inverse of their braiding. -/
theorem middleAssocIso_eq (c : C) (m : M) (d : C) :
    letI := braidedRightAction C M
    letI := braidedBimoduleCategory C M
    (αₗ d c m).hom ≫ (BimoduleCategory.middleAssocIso c m d).hom ≫ (αₗ c d m).inv =
      (β_ c d).inv ⊵ₗ m := by
  change (αₗ d c m).hom ≫ ((αₗ d c m).inv ≫ (β_ c d).inv ⊵ₗ m ≫ (αₗ c d m).hom) ≫
    (αₗ c d m).inv = (β_ c d).inv ⊵ₗ m
  simp

/-- If the braiding is symmetric, the reversed braiding gives the same right action: as over a
commutative ring, there is only one way to see a left module as a right one. -/
theorem braidedRightAction_reverse {D N : Type u} [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] [Category.{v} N] [MonoidalLeftAction D N] :
    @braidedRightAction D _ _ (reverseBraiding D) N _ _ = braidedRightAction D N := by
  rw [SymmetricCategory.reverseBraiding_eq]

section Functoriality

variable {N : Type u} [Category.{v} N] [MonoidalLeftAction C N] (F : M ⥤ N) [F.LaxLeftLinear C]

open Functor.LaxLeftLinear

/-- A module functor, with its constraint, respects the right associators. -/
theorem actionAssocIso_map (m : M) (x y : C) :
    letI := braidedRightAction C M
    letI := braidedRightAction C N
    μₗ F (x ⊗ y) m ≫ F.map (MonoidalRightAction.actionAssocIso m x y).hom =
      (MonoidalRightAction.actionAssocIso (F.obj m) x y).hom ≫ y ⊴ₗ μₗ F x m ≫
        μₗ F y (x ⊙ₗ m) := by
  change μₗ F (x ⊗ y) m ≫ F.map ((β_ x y).hom ⊵ₗ m ≫ (αₗ y x m).hom) =
    ((β_ x y).hom ⊵ₗ F.obj m ≫ (αₗ y x (F.obj m)).hom) ≫ y ⊴ₗ μₗ F x m ≫ μₗ F y (x ⊙ₗ m)
  rw [F.map_comp, ← μₗ_naturality_left_assoc, μₗ_associativity, Category.assoc]

/-- A module functor respects the middle associators: it is a functor of bimodule categories. -/
theorem middleAssocIso_map (c : C) (m : M) (d : C) :
    letI := braidedRightAction C M
    letI := braidedRightAction C N
    letI := braidedBimoduleCategory C M
    letI := braidedBimoduleCategory C N
    d ⊴ₗ μₗ F c m ≫ μₗ F d (c ⊙ₗ m) ≫ F.map (BimoduleCategory.middleAssocIso c m d).hom =
      (BimoduleCategory.middleAssocIso c (F.obj m) d).hom ≫ c ⊴ₗ μₗ F d m ≫
        μₗ F c (d ⊙ₗ m) := by
  change d ⊴ₗ μₗ F c m ≫ μₗ F d (c ⊙ₗ m) ≫
      F.map ((αₗ d c m).inv ≫ (β_ c d).inv ⊵ₗ m ≫ (αₗ c d m).hom) =
    ((αₗ d c (F.obj m)).inv ≫ (β_ c d).inv ⊵ₗ F.obj m ≫ (αₗ c d (F.obj m)).hom) ≫
      c ⊴ₗ μₗ F d m ≫ μₗ F c (d ⊙ₗ m)
  rw [F.map_comp, F.map_comp, μₗ_associativity_inv_assoc, ← μₗ_naturality_left_assoc,
    μₗ_associativity, Category.assoc, Category.assoc]

end Functoriality

section Restriction

open scoped TensorProduct

variable {k G H : Type} [CommRing k] [Group G] [Group H] (f : H →* G)

/-- Representations of `G` act on those of `H` by restriction along `H → G` and the tensor
product.  On vectors the right associator exchanges the two that act. -/
theorem actionAssocIso_restriction (V W : Rep.{0} k G) (N : Rep.{0} k H) (v : V) (w : W)
    (n : N) :
    letI := RepRestrictionAction.resLeftAction (k := k) f
    letI := braidedRightAction (Rep.{0} k G) (Rep.{0} k H)
    (MonoidalRightAction.actionAssocIso N V W).hom.hom ((v ⊗ₜ[k] w) ⊗ₜ[k] n) =
      w ⊗ₜ[k] (v ⊗ₜ[k] n) :=
  rfl

/-- So does the middle associator. -/
theorem middleAssocIso_restriction (V W : Rep.{0} k G) (N : Rep.{0} k H) (v : V) (w : W)
    (n : N) :
    letI := RepRestrictionAction.resLeftAction (k := k) f
    letI := braidedRightAction (Rep.{0} k G) (Rep.{0} k H)
    letI := braidedBimoduleCategory (Rep.{0} k G) (Rep.{0} k H)
    (BimoduleCategory.middleAssocIso V N W).hom.hom (w ⊗ₜ[k] (v ⊗ₜ[k] n)) =
      v ⊗ₜ[k] (w ⊗ₜ[k] n) :=
  rfl

end Restriction

section Toric

/-- The lines of the toric code over the rationals, with their braiding. -/
@[instance_reducible]
def toricLines : BraidedCategory (PointedSkel ℚ (ℤˣ × ℤˣ)) :=
  PointedSkel.braidedOfBichar (PointedSkel.toricBichar ℚ) (PointedSkel.toricBichar_mul_right ℚ)
    (PointedSkel.toricBichar_mul_left ℚ)

attribute [local instance] toricLines

/-- The charge. -/
abbrev eLine : PointedSkel ℚ (ℤˣ × ℤˣ) := ⟨(-1, 1)⟩

/-- The flux. -/
abbrev mLine : PointedSkel ℚ (ℤˣ × ℤˣ) := ⟨(1, -1)⟩

/-- The flux acts on the charge from the right and gives the fermion. -/
theorem braidedRightAction_obj_toric :
    (braidedRightAction (PointedSkel ℚ (ℤˣ × ℤˣ)) (PointedSkel ℚ (ℤˣ × ℤˣ))).actionObj
      eLine mLine = ⟨(-1, -1)⟩ := by
  show (⟨(1, -1) * (-1, 1)⟩ : PointedSkel ℚ (ℤˣ × ℤˣ)) = ⟨(-1, -1)⟩
  simp

/-- On the toric code the right associator is `-1` at `(e, m)` and `1` at `(m, e)`: removing it
twice does not give the identity. -/
theorem actionAssocIso_toric (U : PointedSkel ℚ (ℤˣ × ℤˣ)) :
    letI := braidedRightAction (PointedSkel ℚ (ℤˣ × ℤˣ)) (PointedSkel ℚ (ℤˣ × ℤˣ))
    (MonoidalRightAction.actionAssocIso U eLine mLine).hom.1 = -1 ∧
      (MonoidalRightAction.actionAssocIso U mLine eLine).hom.1 = 1 := by
  constructor
  · show ((PointedSkel.toricBichar ℚ (-1, 1) (1, -1) : ℚˣ) : ℚ) * 1 = -1
    rw [PointedSkel.toricBichar_e_m, mul_one]
  · show ((PointedSkel.toricBichar ℚ (1, -1) (-1, 1) : ℚˣ) : ℚ) * 1 = 1
    rw [PointedSkel.toricBichar_m_e, mul_one]

/-- On the toric code, which is not symmetric, the reversed braiding gives another right action. -/
theorem braidedRightAction_reverse_toric :
    @braidedRightAction _ _ _ (reverseBraiding (PointedSkel ℚ (ℤˣ × ℤˣ)))
      (PointedSkel ℚ (ℤˣ × ℤˣ)) _ _ ≠ braidedRightAction _ _ := by
  intro h
  have h1 := (actionAssocIso_toric eLine).1
  rw [← congrArg (fun A : MonoidalRightAction (PointedSkel ℚ (ℤˣ × ℤˣ))
    (PointedSkel ℚ (ℤˣ × ℤˣ)) => (A.actionAssocIso eLine eLine mLine).hom.1) h] at h1
  have h2 : (((PointedSkel.toricBichar ℚ (1, -1) (-1, 1))⁻¹ : ℚˣ) : ℚ) * 1 = -1 := h1
  rw [Units.val_inv_eq_inv_val, PointedSkel.toricBichar_m_e] at h2
  norm_num at h2

/-- The middle associator is `-1` at `(e, m)` and `1` at `(m, e)`: the inverse of `c_{e,m}`,
which is not `c_{m,e}`. -/
theorem middleAssocIso_toric (U : PointedSkel ℚ (ℤˣ × ℤˣ)) :
    letI := braidedRightAction (PointedSkel ℚ (ℤˣ × ℤˣ)) (PointedSkel ℚ (ℤˣ × ℤˣ))
    letI := braidedBimoduleCategory (PointedSkel ℚ (ℤˣ × ℤˣ)) (PointedSkel ℚ (ℤˣ × ℤˣ))
    (BimoduleCategory.middleAssocIso eLine U mLine).hom.1 = -1 ∧
      (BimoduleCategory.middleAssocIso mLine U eLine).hom.1 = 1 := by
  constructor
  · show ((1⁻¹ : ℚˣ) : ℚ) * ((((PointedSkel.toricBichar ℚ (-1, 1) (1, -1))⁻¹ : ℚˣ) : ℚ) * 1) = -1
    rw [inv_one, Units.val_one, Units.val_inv_eq_inv_val, PointedSkel.toricBichar_e_m]
    norm_num
  · show ((1⁻¹ : ℚˣ) : ℚ) * ((((PointedSkel.toricBichar ℚ (1, -1) (-1, 1))⁻¹ : ℚˣ) : ℚ) * 1) = 1
    rw [inv_one, Units.val_one, Units.val_inv_eq_inv_val, PointedSkel.toricBichar_m_e]
    norm_num

end Toric

end TensorCat.InducedBimoduleSanity

end
