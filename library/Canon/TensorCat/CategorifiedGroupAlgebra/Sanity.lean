/-
Tests for the categorified twisted group algebra of a finite group at a level.
-/
import Canon.Lemmas.TensorCat.VecG.Fibre
import Canon.Lemmas.TensorCat.VecG.FrameCocycle
import Canon.Lemmas.TensorCat.VecG.Lines
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.CategorifiedGroupAlgebra

/-!
# Tests for the categorified twisted group algebra

For a finite group `G` and a cocycle `τ` of hermitian lines on `G`:

* the category is the twisted group category `TensorCat.twistedGroupCategory τ`;
* the frame in which it is written is harmless: for every frame `k` it is tensor equivalent to
  `Vec_G^ω` for the inverse `ω` of the 3-cocycle of `k`; isomorphic cocycles have tensor
  equivalent categories;
* for trivial lines and a 3-cocycle `ω` with values in the circle it is the category `Vec_G`
  of the inverse of `ω`, and for the trivial cocycle it is the category of `G`-graded vector
  spaces with the trivial associativity constraint;
* it has as many classes of simple objects as `G` has elements; for the trivial group it is
  the category of finite-dimensional vector spaces, and for no other group;
* it depends on the level: on the group with two elements the categories of the sign cocycle
  and of the trivial cocycle are not tensor equivalent; and the direction of the twist
  matters: on the group with three elements the category of the carry cocycle with trivial
  lines is not the category `Vec_G` of that cocycle itself;
* it has objects `δ x`, one for each element of `G`, with scalar endomorphisms and without
  morphisms between distinct ones, of which every object is a finite direct sum; the unit
  object is `δ 1`, the product `δ x ⊗ δ y` is isomorphic to `δ (x * y)` and the dual of `δ x`
  is `δ x⁻¹`;
* the lines of `τ` are in it: the line `K x y` is the space of morphisms from `δ (x * y)` to
  `δ x ⊗ δ y`, which has no part in another degree, so `δ x ⊗ δ y` is `K x y ⊗ δ (x * y)`, the
  twisted convolution; and on vectors of norm one the associativity constraint is the one that
  the isomorphisms of the cocycle give.
-/

namespace TensorCat

namespace CategorifiedGroupAlgebraSanity

open CategoryTheory MonoidalCategory groupCohomology HermitianLineCocycle

variable {G : Type} [Group G] [Finite G]

/-- The category is the twisted group category of the cocycle. -/
theorem eq_twistedGroupCategory (τ : HermitianLineCocycle G) :
    categorifiedGroupAlgebra τ = twistedGroupCategory τ :=
  rfl

/-- The frame in which the category is written is harmless: for every frame `k` of `τ`, the
category is tensor equivalent to the category `Vec_G` of the inverse of the 3-cocycle
of `k`. -/
theorem isTensorEquivalent_vecG_frameCocycle_inv (τ : HermitianLineCocycle G) (k : τ.Frame) :
    IsTensorEquivalent ℂ (categorifiedGroupAlgebra τ).carrier (VecG ℂ (τ.frameCocycle k)⁻¹) :=
  VecG.isTensorEquivalent_frameValue_inv τ _ k

/-- Isomorphic 2-cocycles with values in hermitian lines have tensor equivalent twisted group
categories. -/
theorem isTensorEquivalent_of_iso {τ τ' : HermitianLineCocycle G} (e : τ.Iso τ') :
    IsTensorEquivalent ℂ (categorifiedGroupAlgebra τ).carrier (categorifiedGroupAlgebra τ').carrier :=
  VecG.isTensorEquivalent_frameValue_inv_of_iso e _ _

/-- For the 2-cocycle with trivial lines of a 3-cocycle `ω` with values in the circle, the
twisted group category is the category `Vec_G` of the inverse of `ω`. -/
theorem isTensorEquivalent_vecG_of_trivial_lines (ω : G → G → G → Circle)
    (hω : IsMulCocycle₃B ω) :
    IsTensorEquivalent ℂ (categorifiedGroupAlgebra (ofMulCocycle₃ ω hω)).carrier
      (VecG ℂ (mulCocycles₃.ofCircle ω hω)⁻¹) :=
  VecG.isTensorEquivalent_frameValue_inv_ofMulCocycle₃ ω hω _

/-- For the trivial 2-cocycle, with trivial lines and `θ = 1`, the twisted group category is
the category `Vec_G` of `G`-graded vector spaces with the trivial associativity constraint. -/
theorem isTensorEquivalent_vecG_one :
    IsTensorEquivalent ℂ
      (categorifiedGroupAlgebra (ofMulCocycle₃ (1 : G → G → G → Circle) isMulCocycle₃_one)).carrier
      (VecG ℂ (1 : mulCocycles₃ G ℂˣ)) :=
  VecG.isTensorEquivalent_frameValue_inv_ofMulCocycle₃_one _

/-- The twisted group category has as many classes of simple objects as `G` has
elements. -/
theorem rank_eq_card (τ : HermitianLineCocycle G) :
    rank (categorifiedGroupAlgebra τ).carrier = Nat.card G :=
  VecG.rank_eq ℂ _

/-- For the trivial group, the twisted group category is the category of finite-dimensional
complex vector spaces. -/
theorem isTensorEquivalent_fgModuleCat_of_subsingleton [Subsingleton G]
    (τ : HermitianLineCocycle G) :
    IsTensorEquivalent ℂ (categorifiedGroupAlgebra τ).carrier (FGModuleCat.{0} ℂ) :=
  VecG.isTensorEquivalent_fgModuleCat_of_subsingleton _

/-- For a group with more than one element, the twisted group category is not the category
of finite-dimensional complex vector spaces. -/
theorem not_isTensorEquivalent_fgModuleCat [Nontrivial G] (τ : HermitianLineCocycle G) :
    ¬ IsTensorEquivalent ℂ (categorifiedGroupAlgebra τ).carrier (FGModuleCat.{0} ℂ) := fun h =>
  not_subsingleton G (VecG.subsingleton_of_isTensorEquivalent_fgModuleCat _ h)

/-- The twisted group category depends on the 2-cocycle: on the group with two elements,
the categories of the sign cocycle and of the trivial cocycle, both with trivial lines, are
not tensor equivalent. -/
theorem not_isTensorEquivalent_signCocycle :
    ¬ IsTensorEquivalent ℂ
      (categorifiedGroupAlgebra (ofMulCocycle₃ signCocycle isMulCocycle₃_signCocycle)).carrier
      (categorifiedGroupAlgebra (ofMulCocycle₃
        (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
          Circle) isMulCocycle₃_one)).carrier := fun h =>
  VecG.not_isTensorEquivalent_signCocycle_inv
    (((isTensorEquivalent_vecG_of_trivial_lines _ _).symm.trans h).trans
      (isTensorEquivalent_vecG_of_trivial_lines _ _))

/-- The direction of the twist matters. On the group with three elements, the twisted group
category of the carry cocycle with trivial lines, which is the category `Vec_G` of the inverse
of that cocycle, is not tensor equivalent to the category `Vec_G` of the cocycle itself. -/
theorem not_isTensorEquivalent_vecG_carryCocycle :
    ¬ IsTensorEquivalent ℂ
      (categorifiedGroupAlgebra (ofMulCocycle₃ carryCocycleB isMulCocycle₃_carryCocycle)).carrier
      (VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)) := fun h =>
  VecG.not_isTensorEquivalent_carryCocycle_inv
    ((isTensorEquivalent_vecG_of_trivial_lines _ _).symm.trans h)

/-- The objects of the elements of `G` in the twisted group category. There are objects
`δ x`, one for each element of `G`, whose endomorphisms are the scalars, without nonzero
morphisms between those of distinct elements, and of which every object is a finite direct
sum; the unit object is `δ 1`, the product `δ x ⊗ δ y` is isomorphic to `δ (x * y)`, and the
object `δ x⁻¹` is dual to `δ x`. -/
theorem exists_simple_objects (τ : HermitianLineCocycle G) :
    ∃ δ : G → (categorifiedGroupAlgebra τ).carrier,
      (∀ (x : G) (f : δ x ⟶ δ x), ∃ a : ℂ, f = a • 𝟙 (δ x)) ∧
      (∀ x y : G, x ≠ y → ∀ f : δ x ⟶ δ y, f = 0) ∧
      (∀ W : (categorifiedGroupAlgebra τ).carrier, ∃ (n : ℕ) (idx : Fin n → G)
        (ι : ∀ j, δ (idx j) ⟶ W) (π : ∀ j, W ⟶ δ (idx j)),
        (∀ j, ι j ≫ π j = 𝟙 _) ∧ (∀ j j', j ≠ j' → ι j ≫ π j' = 0) ∧
          ∑ j, π j ≫ ι j = 𝟙 W) ∧
      Nonempty (𝟙_ (categorifiedGroupAlgebra τ).carrier ≅ δ 1) ∧
      (∀ x y : G, Nonempty (δ x ⊗ δ y ≅ δ (x * y))) ∧
      ∀ x : G, Nonempty (ExactPairing (δ x) (δ x⁻¹)) :=
  VecG.exists_simple_objects ℂ _

/-- The lines of `τ` in the twisted group category. There are objects `δ x`, one for each
element of `G`, whose endomorphisms are the scalars and without nonzero morphisms between
those of distinct elements, such that the vectors of the line `K x y` are the morphisms from
`δ (x * y)` to `δ x ⊗ δ y`, through a linear isomorphism `m x y`, and `δ x ⊗ δ y` has no part
in another degree; and for vectors `a`, `b`, `c`, `d` of norm one the two ways to split
`δ (x * y * z)` into three factors, through `b` and `d` and through `c` and `a`, differ by the
associativity constraint and the number `θ x y z a b c d`. -/
theorem exists_lines_assoc (τ : HermitianLineCocycle G) :
    ∃ (δ : G → (categorifiedGroupAlgebra τ).carrier)
      (m : ∀ x y : G, τ.K x y ≃ₗ[ℂ] (δ (x * y) ⟶ δ x ⊗ δ y)),
      (∀ (x : G) (f : δ x ⟶ δ x), ∃ a : ℂ, f = a • 𝟙 (δ x)) ∧
      (∀ x y : G, x ≠ y → ∀ f : δ x ⟶ δ y, f = 0) ∧
      (∀ x y w : G, w ≠ x * y → ∀ f : δ w ⟶ δ x ⊗ δ y, f = 0) ∧
      ∀ (x y z : G) (a : τ.K y z) (b : τ.K (x * y) z) (c : τ.K x (y * z)) (d : τ.K x y),
        ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → ‖d‖ = 1 →
        τ.θ x y z a b c d • (m (x * y) z b ≫ m x y d ▷ δ z ≫ (α_ (δ x) (δ y) (δ z)).hom) =
          eqToHom (congrArg δ (mul_assoc x y z)) ≫ m x (y * z) c ≫ δ x ◁ m y z a :=
  VecG.exists_lines_assoc τ _

end CategorifiedGroupAlgebraSanity

end TensorCat
