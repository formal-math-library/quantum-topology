/-
Tests for the duality pairing of the multiplicity spaces of a pivotal category.
-/
import Canon.Lemmas.FurtherTheory.DualityPairing.Properties
import Canon.Lemmas.FurtherTheory.TensorCat.Shadow.VectorContraction
import Canon.Lemmas.TambaraYamagami.Categorification
import Canon.Lemmas.TensorCat.CharacterLines
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Lemmas.TensorCat.VecSpherical
import Canon.TensorCat.CyclicIso
import Canon.TensorCat.DualityPairing
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Tests for the duality pairing of multiplicity spaces

* The pairing is that of the morphisms `𝟙 ⟶ V₁ ⊗ ⋯ ⊗ Vₙ` with morphisms between the duals, as in
  the source.
* For two factors it is a trace, and the coevaluation of an object pairs with itself to the
  dimension.
* In a fusion category it is bilinear and perfect, and the order of the two morphisms does not
  matter; in a spherical category it is compatible with the cyclic permutations of the factors.
* Composition along a simple object multiplies pairings, up to the dimension, and a simple object at
  both ends of a composite gives the coevaluation times the pairing, up to the dimension.
* In a ribbon category, for three factors, it is `TensorCat.multiplicityPairing`.
* For vector spaces two determinants of a space of dimension `3` pair to `-6`.
* In a Tambara-Yamagami category, a spherical fusion category that is not pointed, the simple object
  `m` has the value `δ`, the root of the order of the group.
* For graded lines with the pivotal structure `n ↦ 2 ^ n`, which is not spherical, the value is the
  dimension on one of the two sides.
* Where the closed diagram is no scalar the value is `0`.
-/

namespace TensorCat.DualityPairingSanity

open CategoryTheory MonoidalCategory PivotalCategoryB StringDiagram StringNet
open FurtherTheory.DualityPairing

universe w v u

/-! ### The construction of the source -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {ι : Type*} (V : ι → C)

/-- **The construction of the source.** The pairing is the pairing of the morphisms between `𝟙`
and `V₁ ⊗ ⋯ ⊗ Vₙ` with those between their duals, where the dual of `𝟙` is `𝟙` and that of
`V₁ ⊗ ⋯ ⊗ Vₙ` is the product of the duals in the opposite order. -/
theorem dualityPairing_eq (l : List (ι × Bool)) (f : 𝟙_ C ⟶ rowObj (legRow V l))
    (g : 𝟙_ C ⟶ rowObj (oppositeRow V l)) :
    dualityPairing k V l f g =
      homPairing k f ((unitDualIso C).hom ≫ g ≫ (rowDualIso V l).hom) :=
  dualityPairing_eq_homPairing V k l f g

/-- For two factors the dual of the product is identified by `Y* ⊗ X* ≅ (X ⊗ Y)*`. -/
theorem dualityPairing_pair (x y : ι) (f : 𝟙_ C ⟶ V x ⊗ V y)
    (g : 𝟙_ C ⟶ ((V y)ᘁ : C) ⊗ ((V x)ᘁ : C)) :
    dualityPairing k V [(x, true), (y, true)] f g =
      homPairing k f ((unitDualIso C).hom ≫ g ≫ (rightDualTensorIso (V x) (V y)).inv) :=
  dualityPairing_pair_eq_homPairing V k x y f g

/-- Without factors the pairing is the scalar of the composite of two endomorphisms of `𝟙`. -/
theorem dualityPairing_nil (f g : 𝟙_ C ⟶ 𝟙_ C) :
    dualityPairing k V [] f g = endScalar k (f ≫ g) := by
  refine congrArg (endScalar k) ?_
  change (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom = _
  rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    rightUnitor_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- **Two factors.** Morphisms `φ : B ⟶ A` and `ψ : A ⟶ B` are vectors of `A ⊗ B*` and `B ⊗ A*`,
and their pairing is the trace of `φ ≫ ψ`. -/
theorem dualityPairing_trace {a b : ι} (φ : V b ⟶ V a) (ψ : V a ⟶ V b) :
    dualityPairing k V [(a, true), (b, false)] (η_ (V b) ((V b)ᘁ : C) ≫ φ ▷ ((V b)ᘁ : C))
        (η_ (V a) ((V a)ᘁ : C) ≫ ψ ▷ ((V a)ᘁ : C)) =
      endScalar k (rightTrace (φ ≫ ψ)) :=
  dualityPairing_two V k φ ψ

/-- The coevaluation of an object pairs with itself to the dimension of the object. -/
theorem dualityPairing_coevaluation (a : ι) :
    dualityPairing k V [(a, true), (a, false)] (η_ (V a) ((V a)ᘁ : C))
      (η_ (V a) ((V a)ᘁ : C)) = endScalar k (rightTrace (𝟙 (V a))) := by
  have e : η_ (V a) ((V a)ᘁ : C) ≫ 𝟙 (V a) ▷ ((V a)ᘁ : C) = η_ (V a) ((V a)ᘁ : C) := by
    rw [id_whiskerRight, Category.comp_id]
  have h := dualityPairing_trace k V (𝟙 (V a)) (𝟙 (V a))
  rw [Category.comp_id] at h
  exact (congrArg₂ (dualityPairing k V [(a, true), (a, false)]) e.symm e.symm).trans h

end General

/-! ### The properties that the source states -/

section Properties

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {ι : Type*} (V : ι → C)

/-- **The pairing is non-degenerate** in a fusion category: it is bilinear and identifies each of
the two spaces with the dual of the other. -/
theorem dualityPairing_perfect [IsFusion k C] (l : List (ι × Bool)) :
    ∃ B : (𝟙_ C ⟶ rowObj (legRow V l)) →ₗ[k] (𝟙_ C ⟶ rowObj (oppositeRow V l)) →ₗ[k] k,
      B.IsPerfPair ∧ ∀ f g, B f g = dualityPairing k V l f g :=
  exists_isPerfPair V k l

/-- The cyclic isomorphism of three factors, without the unit at the end of the products. -/
noncomputable def turn [MonoidalPreadditive C] [MonoidalLinear k C] (X Y Z : C)
    (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) : 𝟙_ C ⟶ Z ⊗ (X ⊗ Y) :=
  cyclicIso k [X, Y] Z (f ≫ X ◁ Y ◁ (ρ_ Z).inv) ≫ Z ◁ X ◁ (ρ_ Y).hom

/-- **The pairing is compatible with cyclic permutations** in a spherical category: turning the one
morphism is adjoint to turning the other. -/
theorem dualityPairing_turn [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
    {x y z : ι × Bool} (f : 𝟙_ C ⟶ legObj V x ⊗ (legObj V y ⊗ legObj V z))
    (g : 𝟙_ C ⟶ legObj V (negLeg y) ⊗ (legObj V (negLeg x) ⊗ legObj V (negLeg z))) :
    dualityPairing k V [z, x, y] (turn k _ _ _ f) g =
      dualityPairing k V [x, y, z] f (turn k _ _ _ g) := by
  have h : ∀ {X Y Z : C} (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)),
      turn k X Y Z f = rotateLast (X ⊗ Y) Z (f ≫ (α_ X Y Z).inv) := by
    intro X Y Z f
    have h1 : cyclicIso k [X, Y] Z (f ≫ X ◁ Y ◁ (ρ_ Z).inv) =
        rotateLast (X ⊗ Y) Z ((f ≫ X ◁ Y ◁ (ρ_ Z).inv) ≫ X ◁ Y ◁ (ρ_ Z).hom ≫ (α_ X Y Z).inv) ≫
          Z ◁ (X ◁ (ρ_ Y).inv) := rotateLast_triple X Y Z _
    rw [turn, h1]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id, Category.id_comp]
  rw [h, h]
  exact dualityPairing_rotateLast V k f g

/-- The order of the two morphisms does not matter: the opposite row of the opposite row is the
row. -/
theorem dualityPairing_swap [IsFusion k C] {x y z : ι}
    (f : 𝟙_ C ⟶ V x ⊗ (V y ⊗ V z))
    (g : 𝟙_ C ⟶ ((V z)ᘁ : C) ⊗ (((V y)ᘁ : C) ⊗ ((V x)ᘁ : C))) :
    dualityPairing k V [(z, false), (y, false), (x, false)] g f =
      dualityPairing k V [(x, true), (y, true), (z, true)] f g :=
  dualityPairing_comm V k f g

/-- **Composition along a simple object** `X`.  For `φ ∈ ⟨A, X⟩` and `ψ ∈ ⟨X*, B⟩` the composite
`φ ∘ ψ ∈ ⟨A, B⟩` pairs with the composite of `ψ' ∈ ⟨B*, X⟩` and `φ' ∈ ⟨X*, A*⟩` to the product of
the two pairings divided by the dimension of `X`. -/
theorem dualityPairing_compose [IsFusion k C] {a b x : ι}
    (hx : ∀ u : V x ⟶ V x, ∃ s : k, s • 𝟙 (V x) = u) (φ : 𝟙_ C ⟶ V a ⊗ V x)
    (ψ : 𝟙_ C ⟶ ((V x)ᘁ : C) ⊗ V b) (ψ' : 𝟙_ C ⟶ ((V b)ᘁ : C) ⊗ V x)
    (φ' : 𝟙_ C ⟶ ((V x)ᘁ : C) ⊗ ((V a)ᘁ : C)) :
    endScalar k (dim (V x)) *
        dualityPairing k V [(a, true), (b, true)] (composeAlong φ ψ) (composeAlong ψ' φ') =
      dualityPairing k V [(a, true), (x, true)] φ φ' *
        dualityPairing k V [(x, false), (b, true)] ψ ψ' :=
  dualityPairing_composeAlong V k hx φ ψ ψ' φ'

/-- **Joining along an object** `A`, with a simple object `X`.  The composite of `φ ∈ ⟨X, A⟩` and
`φ' ∈ ⟨A*, X*⟩` is the coevaluation of `X` times their pairing divided by the dimension of `X`. -/
theorem dualityPairing_join [IsFusion k C] {a x : ι}
    (hx : ∀ u : V x ⟶ V x, ∃ s : k, s • 𝟙 (V x) = u) (φ : 𝟙_ C ⟶ V x ⊗ V a)
    (φ' : 𝟙_ C ⟶ ((V a)ᘁ : C) ⊗ ((V x)ᘁ : C)) :
    endScalar k (rightTrace (𝟙 (V x))) • composeAlong φ φ' =
      dualityPairing k V [(x, true), (a, true)] φ φ' • η_ (V x) ((V x)ᘁ : C) :=
  rightTrace_smul_composeAlong V k hx φ φ'

/-- In a fusion category the pairing is the closed diagram itself, read as a scalar: the default
value is not used there. -/
theorem dualityPairing_smul_id [IsFusion k C] (l : List (ι × Bool))
    (f : 𝟙_ C ⟶ rowObj (legRow V l)) (g : 𝟙_ C ⟶ rowObj (oppositeRow V l)) :
    dualityPairing k V l f g • 𝟙 (𝟙_ C) = (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ nestedCap V l :=
  endScalar_smul_id_eq IsFusion.unit_end _

end Properties

/-! ### Ribbon categories -/

section Ribbon

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {ι : Type*}
  (V : ι → C)

/-- **In a ribbon category**, with the pivotal structure of its twist, the pairing of three factors
is the pairing of multiplicity spaces whose evaluations come from the twist and the braiding. -/
theorem dualityPairing_ribbon (hθ : IsTwist θ) {x y z : ι × Bool}
    (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    (letI := twistPivotal θ hθ; dualityPairing k V [x, y, z] f g) =
      multiplicityPairing k θ V f g :=
  dualityPairing_twistPivotal V k hθ f g

end Ribbon

/-! ### Vector spaces -/

section Vec

open FurtherTheory.ShadowVectorSpaces

/-- Finite-dimensional vector spaces have one pivotal structure. -/
theorem eq_twistPivotal [P : PivotalCategoryB (FGModuleCat.{0} ℚ)] :
    P = twistPivotal (Iso.refl _) isRibbon_refl_of_symmetric.1 := by
  have h : ∀ P Q : PivotalCategoryB (FGModuleCat.{0} ℚ), P = Q := by
    intro P Q
    have h1 : P.pivotalIso = Q.pivotalIso := funext fun V =>
      (@fgModuleCat_pivotalIso_eq ℚ _ P V).trans (@fgModuleCat_pivotalIso_eq ℚ _ Q V).symm
    cases P
    cases Q
    cases h1
    rfl
  exact h _ _

/-- The two vectors of a linear map `φ : W → V` and of `ψ : V → W` pair to the trace of the linear
map `ψ ∘ φ`. -/
theorem dualityPairing_linearMap [PivotalCategoryB (FGModuleCat.{0} ℚ)]
    {V : Bool → FGModuleCat.{0} ℚ} (φ : V true ⟶ V false) (ψ : V false ⟶ V true) :
    dualityPairing ℚ V [(false, true), (true, false)]
        (η_ (V true) ((V true)ᘁ : FGModuleCat.{0} ℚ) ≫ φ ▷ ((V true)ᘁ : FGModuleCat.{0} ℚ))
        (η_ (V false) ((V false)ᘁ : FGModuleCat.{0} ℚ) ≫
          ψ ▷ ((V false)ᘁ : FGModuleCat.{0} ℚ)) =
      LinearMap.trace ℚ (V true) (φ ≫ ψ).hom.hom := by
  refine (dualityPairing_trace ℚ V φ ψ).trans ?_
  rw [fgModuleCat_pivotal_rightTrace]
  exact endScalar_smul_id ℚ (fgModuleCat_id_unit_ne_zero ℚ) _

/-- The sign of the indices `i, j, l`: the invariant tensor of three copies of the vector
representation of the rotation group. -/
def sign (i j l : Fin 3) : ℚ :=
  ((j : ℚ) - i) * ((l : ℚ) - j) * ((l : ℚ) - i) / 2

/-- **Three factors.** The determinants of a space of dimension `3` and of its dual, in the
opposite order, pair to `-6`. -/
theorem dualityPairing_det [PivotalCategoryB (FGModuleCat.{0} ℚ)] :
    dualityPairing ℚ (space 3) [((), true), ((), true), ((), true)]
      (tensorVector 3 sign : multiplicitySpace (space 3) ((), true) ((), true) ((), true))
      (tensorVector 3 sign : multiplicitySpace (space 3) ((), false) ((), false) ((), false)) =
        -6 := by
  obtain rfl := eq_twistPivotal
  refine (dualityPairing_ribbon ℚ (space 3) isRibbon_refl_of_symmetric.1 _ _).trans
    ((multiplicityPairing_tensorVector 3 sign sign).trans ?_)
  decide +kernel

end Vec

/-! ### A fusion category that is not pointed -/

section TambaraYamagami

open TambaraYamagami

/-- Let `TY(A, χ, τ)` be the Tambara-Yamagami category of a finite abelian group `A`, with the
simple objects `a` of `A` and the simple object `m`, `m ⊗ m = ⨁ a`.  For every square root `δ` of
the order of `A` it has a structure of spherical fusion category in which the coevaluation of `m`
pairs with itself to `δ`, and that of `a` to `1`. -/
theorem exists_dualityPairing_tambaraYamagami {k : Type v} [Field k] {A : Type u} [CommGroup A]
    [Fintype A] [DecidableEq A] (d : Datum k A) (δ : k) (hδ : δ ^ 2 = (Fintype.card A : k)) :
    ∃ (_ : RightRigidCategory (TY d).1) (_ : PivotalCategoryB (TY d).1)
      (_ : IsSphericalFusion k (TY d).1), ∀ x : Option A,
      dualityPairing k (realization d).X [(x, true), (x, false)]
          (η_ ((realization d).X x) (((realization d).X x)ᘁ : (TY d).1))
          (η_ ((realization d).X x) (((realization d).X x)ᘁ : (TY d).1)) =
        if x = none then δ else 1 := by
  obtain ⟨hR, hP, hS, ha, hm⟩ := exists_isSpherical_dim_TY d δ hδ
  have hne : 𝟙 (𝟙_ (TY d).1) ≠ 0 := id_ne_zero_of_bijective_algebraMap (isFusion d).unit_end
  refine ⟨hR, hP, { toIsFusion := isFusion d, toIsSpherical := hS }, fun x => ?_⟩
  rw [dualityPairing_coevaluation, ← IsSpherical.leftTrace_eq_rightTrace]
  cases x with
  | none => exact (congrArg (endScalar k) hm).trans (endScalar_smul_id k hne δ)
  | some a => exact (congrArg (endScalar k) (ha a)).trans (endScalar_id k hne)

end TambaraYamagami

/-! ### A pivotal category that is not spherical -/

section Lines

/-- For the graded lines with the pivotal structure `n ↦ 2 ^ n` the coevaluation of the line of
degree `n` pairs with itself to `2 ^ n`.  The line of degree `-1` is dual to that of degree `1`, so
the value `1 / 2` is that of the diagram closed from the other side. -/
theorem dualityPairing_twoPowLines (n : ℤ) :
    dualityPairing ℚ TwoPowLines.obj [(n, true), (n, false)]
        (η_ (TwoPowLines.obj n) ((TwoPowLines.obj n)ᘁ : TwoPowLines))
        (η_ (TwoPowLines.obj n) ((TwoPowLines.obj n)ᘁ : TwoPowLines)) = 2 ^ n := by
  rw [dualityPairing_coevaluation, TwoPowLines.rightTrace_eq,
    endScalar_smul_id ℚ (id_ne_zero_of_bijective_algebraMap
      (TwoPowLines.bijective_algebraMap_end _))]
  have h1 : TwoPowLines.deg (TwoPowLines.obj n) = n := rfl
  rw [h1, TwoPowLines.scalar_id, one_mul]

end Lines

/-! ### The default value -/

section Default

/-- Finite-dimensional complex vector spaces form a category that is also linear over `ℝ`, where
the endomorphisms `ℂ` of the unit object are more than the scalars.  Two endomorphisms `i` and `1`
pair to `i` over `ℂ` and to the value `0` over `ℝ`, where `i` is no scalar. -/
theorem dualityPairing_complex_real [PivotalCategoryB (FGModuleCat.{0} ℂ)]
    (V : Unit → FGModuleCat.{0} ℂ) :
    dualityPairing ℂ V [] (Complex.I • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) (𝟙 _) = Complex.I ∧
      dualityPairing ℝ V [] (Complex.I • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) (𝟙 _) = 0 := by
  rw [dualityPairing_nil, dualityPairing_nil, Category.comp_id]
  refine ⟨endScalar_smul_id ℂ (fgModuleCat_id_unit_ne_zero ℂ) _, ?_⟩
  unfold endScalar
  rw [dif_neg]
  rintro ⟨a, ha, -⟩
  have ha' : (a : ℂ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) = Complex.I • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) := ha
  have h := congrArg Complex.im (smul_id_injective ℂ (fgModuleCat_id_unit_ne_zero ℂ) ha')
  simp at h

end Default

end TensorCat.DualityPairingSanity
