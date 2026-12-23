import Canon.TensorCat.GrCategory
import Canon.GroupCohomology.Cocycle3.Sanity
import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Tests for the Gr-category of a 3-cocycle

The Gr-category `C_G^ω(A)` has the elements of `G` as objects, no morphisms between distinct
elements and `End g = A` with the product of `A` as composition: it is a skeletal groupoid.  The
tensor product of endomorphisms is `a ⊗ b = a * ρ g b`, so the action of `G` on `A` is recovered
as `g(a) = id_g ⊗ a` for `a` in `End 1 = A`, and an endomorphism `f` of `g` is `f ⊗ id` as an
element of `A`.  The associativity and unit constraints are given by `ω`, the pentagon axiom is
the cocycle equation, the two unit constraints of the unit object agree because `ω 1 1 1 = 1`,
and every object `g` has the dual `g⁻¹`.  For the group with two elements the cocycle of the sign
gives the associativity constraint `-1` on the non-trivial element, which the dualities of this
element detect, and for the action by inversion the tensor product with the identity of the
non-trivial element inverts the endomorphisms of the unit.  No Gr-category has the constant
associativity constraint `-1`.  The monoidal category
`CategoryTheory.MonoidalCategory.GrCategory` of the same data is this one.  The constraints of
a cocycle of the integers that is not normalized, and the tensor products for the action of the
automorphisms of the cyclic group of order three, are computed.
-/

namespace TensorCat

namespace GrCategorySanity

open CategoryTheory MonoidalCategory groupCohomology GrCategory

universe u w

section General

variable {G : Type u} {A : Type w} [Group G] [CommGroup A] {ρ : G →* MulAut A}
  {ω : mulCocyclesOf₃ ρ}

/-- The objects are the elements of the group. -/
theorem bijective_as : Function.Bijective (GrCategory.as : GrCategory ρ ω → G) :=
  Function.bijective_id

/-- There is no morphism between distinct elements of the group. -/
theorem isEmpty_hom_of_ne {X Y : GrCategory ρ ω} (h : X.as ≠ Y.as) : IsEmpty (X ⟶ Y) :=
  ⟨fun f => h (congrArg GrCategory.as f.2)⟩

/-- The endomorphisms of an object are the elements of `A`. -/
theorem bijective_scalar (X : GrCategory ρ ω) :
    Function.Bijective fun f : X ⟶ X => scalar f :=
  ⟨fun _ _ h => hom_ext h, fun a => ⟨⟨a, rfl⟩, rfl⟩⟩

/-- Composition is the product of `A`. -/
theorem scalar_comp {X Y Z : GrCategory ρ ω} (f : X ⟶ Y) (g : Y ⟶ Z) :
    scalar (f ≫ g) = scalar f * scalar g :=
  rfl

/-- The identity of an object is the unit of `A`. -/
theorem scalar_id (X : GrCategory ρ ω) : scalar (𝟙 X) = 1 :=
  rfl

/-- Every morphism is an isomorphism. -/
theorem isIso_hom {X Y : GrCategory ρ ω} (f : X ⟶ Y) : IsIso f :=
  ⟨⟨(scalar f)⁻¹, f.2.symm⟩, hom_ext (mul_inv_cancel _), hom_ext (inv_mul_cancel _)⟩

/-- The category is skeletal: isomorphic objects are equal. -/
theorem eq_of_iso {X Y : GrCategory ρ ω} (e : X ≅ Y) : X = Y :=
  e.hom.2

/-- The tensor product of objects is the product of the group. -/
theorem tensorObj_as (X Y : GrCategory ρ ω) : (X ⊗ Y).as = X.as * Y.as :=
  rfl

/-- The unit object is the unit of the group. -/
theorem tensorUnit_as : (𝟙_ (GrCategory ρ ω)).as = 1 :=
  rfl

/-- The tensor product of an endomorphism `a` of `g` and an endomorphism `b` of `h` is
`a * g(b)`. -/
theorem scalar_tensorHom {X₁ Y₁ X₂ Y₂ : GrCategory ρ ω} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    scalar (f ⊗ₘ g) = scalar f * ρ X₁.as (scalar g) :=
  rfl

/-- The action of the group on `A` is recovered from the tensor product: `g(a) = id_g ⊗ a` for
an endomorphism `a` of the unit object. -/
theorem scalar_id_tensorHom (X : GrCategory ρ ω)
    (a : 𝟙_ (GrCategory ρ ω) ⟶ 𝟙_ (GrCategory ρ ω)) :
    scalar (𝟙 X ⊗ₘ a) = ρ X.as (scalar a) :=
  one_mul _

/-- An endomorphism `f` of `g` is the element `f ⊗ id` of `A`, for the identity of any
object. -/
theorem scalar_tensorHom_id {X : GrCategory ρ ω} (f : X ⟶ X) (Y : GrCategory ρ ω) :
    scalar (f ⊗ₘ 𝟙 Y) = scalar f :=
  (congrArg (scalar f * ·) (map_one _)).trans (mul_one _)

/-- The associativity constraint is the cocycle. -/
theorem scalar_associator_hom (X Y Z : GrCategory ρ ω) :
    scalar (α_ X Y Z).hom = ω.1 X.as Y.as Z.as :=
  rfl

/-- The left unit constraint of `g` is `(ω 1 1 g)⁻¹`. -/
theorem scalar_leftUnitor_hom (X : GrCategory ρ ω) : scalar (λ_ X).hom = (ω.1 1 1 X.as)⁻¹ :=
  rfl

/-- The right unit constraint of `g` is `ω g 1 1`. -/
theorem scalar_rightUnitor_hom (X : GrCategory ρ ω) : scalar (ρ_ X).hom = ω.1 X.as 1 1 :=
  rfl

/-- The pentagon axiom of the Gr-category is the cocycle equation. -/
theorem scalar_pentagon (W X Y Z : GrCategory ρ ω) :
    scalar (α_ (W ⊗ X) Y Z).hom * scalar (α_ W X (Y ⊗ Z)).hom =
      scalar (α_ W X Y).hom * scalar (α_ W (X ⊗ Y) Z).hom * ρ W.as (scalar (α_ X Y Z).hom) :=
  (congrArg scalar (MonoidalCategory.pentagon W X Y Z)).symm.trans (mul_assoc _ _ _).symm

/-- The two unit constraints of the unit object agree, as in every monoidal category. -/
theorem scalar_leftUnitor_unit :
    scalar (λ_ (𝟙_ (GrCategory ρ ω))).hom = scalar (ρ_ (𝟙_ (GrCategory ρ ω))).hom :=
  congrArg scalar unitors_equal

/-- A 3-cocycle has the value `1` at `(1, 1, 1)`, although it need not be normalized. -/
theorem cocycle_one_one_one (ω : mulCocyclesOf₃ ρ) : ω.1 1 1 1 = 1 := by
  have h := ω.2 1 1 1 1
  simp only [mul_one, map_one, MulAut.one_apply] at h
  exact mul_left_cancel (a := ω.1 1 1 1 * ω.1 1 1 1) (h.symm.trans (mul_one _).symm)

/-- The value of a 3-cocycle with first argument `1`. -/
theorem cocycle_one_left (ω : mulCocyclesOf₃ ρ) (c d : G) :
    ω.1 1 c d = ω.1 1 1 (c * d) * (ω.1 1 1 c)⁻¹ := by
  have h := ω.2 1 1 c d
  simp only [one_mul, map_one, MulAut.one_apply] at h
  rw [eq_mul_inv_iff_mul_eq]
  exact (mul_comm _ _).trans (mul_left_cancel (h.trans (mul_comm _ _))).symm

/-- The value of a 3-cocycle with last argument `1`. -/
theorem cocycle_one_right (ω : mulCocyclesOf₃ ρ) (a b : G) :
    ω.1 a b 1 = ω.1 (a * b) 1 1 * (ρ a (ω.1 b 1 1))⁻¹ := by
  have h := ω.2 a b 1 1
  simp only [mul_one] at h
  rw [eq_mul_inv_iff_mul_eq]
  exact (mul_left_cancel (a := ω.1 a b 1) ((mul_comm _ _).trans (h.trans (mul_assoc _ _ _)))).symm

/-- The value of a 3-cocycle with middle argument `1`: the triangle axiom. -/
theorem cocycle_one_mid (ω : mulCocyclesOf₃ ρ) (a d : G) :
    ω.1 a 1 d = ω.1 a 1 1 * ρ a (ω.1 1 1 d) := by
  have h := ω.2 a 1 1 d
  simp only [mul_one, one_mul] at h
  exact mul_left_cancel (h.trans ((mul_assoc _ _ _).trans (mul_left_comm _ _ _)))

/-- The Gr-category is rigid: the object `g⁻¹` is dual to the object `g`. -/
theorem nonempty_exactPairing (g : G) :
    Nonempty (ExactPairing (of g : GrCategory ρ ω) (of g⁻¹)) := by
  refine ⟨{
    coevaluation' := ⟨1, congrArg of (mul_inv_cancel g).symm⟩
    evaluation' := ⟨ω.1 g⁻¹ g g⁻¹ * ω.1 g⁻¹ 1 1 * ω.1 1 1 g⁻¹, congrArg of (inv_mul_cancel g)⟩
    coevaluation_evaluation' := hom_ext ?_
    evaluation_coevaluation' := hom_ext ?_ }⟩
  · change ρ g⁻¹ 1 * ((ω.1 g⁻¹ g g⁻¹)⁻¹ * (ω.1 g⁻¹ g g⁻¹ * ω.1 g⁻¹ 1 1 * ω.1 1 1 g⁻¹)) =
      ω.1 g⁻¹ 1 1 * ω.1 1 1 g⁻¹
    rw [map_one, one_mul, mul_assoc, inv_mul_cancel_left]
  · change 1 * (ω.1 g g⁻¹ g * ρ g (ω.1 g⁻¹ g g⁻¹ * ω.1 g⁻¹ 1 1 * ω.1 1 1 g⁻¹)) =
      (ω.1 1 1 g)⁻¹ * (ω.1 g 1 1)⁻¹
    have h := ω.2 g g⁻¹ g g⁻¹
    rw [mul_inv_cancel, inv_mul_cancel, cocycle_one_left ω g g⁻¹, cocycle_one_right ω g g⁻¹,
      cocycle_one_mid ω g g⁻¹, mul_inv_cancel, cocycle_one_one_one, one_mul, one_mul] at h
    rw [one_mul, map_mul, map_mul]
    have e : (ω.1 1 1 g)⁻¹ * (ω.1 g 1 1)⁻¹ =
        (ω.1 1 1 g)⁻¹ * (ρ g (ω.1 g⁻¹ 1 1))⁻¹ * ρ g (ω.1 g⁻¹ 1 1) * (ω.1 g 1 1)⁻¹ := by
      rw [inv_mul_cancel_right]
    rw [e, h]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

end General

section Examples

open CocycleSanity

/-- The Gr-category of the group with two elements acting trivially on `ℤˣ`, for the cocycle
with the value `-1` at the triple of the non-trivial element and `1` elsewhere. -/
abbrev SignCategory : Type :=
  GrCategory (1 : Multiplicative (ZMod 2) →* MulAut ℤˣ)
    ⟨signCocycle, signCocycle_mem_mulCocycles₃⟩

/-- The Gr-category of the group with two elements acting trivially on `ℤˣ`, for the trivial
cocycle. -/
abbrev TrivialCategory : Type :=
  GrCategory (1 : Multiplicative (ZMod 2) →* MulAut ℤˣ) 1

/-- In the Gr-category of the sign cocycle the associativity constraint of the non-trivial
element with itself is `-1`. -/
theorem scalar_associator_signCategory :
    scalar (α_ (of (Multiplicative.ofAdd 1) : SignCategory) (of (Multiplicative.ofAdd 1))
      (of (Multiplicative.ofAdd 1))).hom = -1 := by
  decide

/-- The sign cocycle is seen by the category: for every duality of the non-trivial element `s`
with itself, the composite of the coevaluation and the evaluation, an endomorphism of the unit
object `1 = s ⊗ s`, is `-1`. -/
theorem scalar_coevaluation_comp_evaluation_signCategory
    (p : ExactPairing (of (Multiplicative.ofAdd 1) : SignCategory) (of (Multiplicative.ofAdd 1))) :
    scalar (p.coevaluation' ≫ p.evaluation') = -1 := by
  have h := congrArg scalar p.evaluation_coevaluation'
  change scalar p.coevaluation' * (signCocycle (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) * scalar p.evaluation') =
    (signCocycle 1 1 (Multiplicative.ofAdd 1))⁻¹ * (signCocycle (Multiplicative.ofAdd 1) 1 1)⁻¹
    at h
  change scalar p.coevaluation' * scalar p.evaluation' = -1
  revert h
  generalize scalar p.coevaluation' = c
  generalize scalar p.evaluation' = e
  revert c e
  decide

/-- For the trivial cocycle this composite is `1`: the two Gr-categories of the group with two
elements are told apart by it. -/
theorem scalar_coevaluation_comp_evaluation_trivialCategory
    (p : ExactPairing (of (Multiplicative.ofAdd 1) : TrivialCategory)
      (of (Multiplicative.ofAdd 1))) :
    scalar (p.coevaluation' ≫ p.evaluation') = 1 := by
  have h := congrArg scalar p.evaluation_coevaluation'
  change scalar p.coevaluation' * (1 * scalar p.evaluation') = 1⁻¹ * 1⁻¹ at h
  change scalar p.coevaluation' * scalar p.evaluation' = 1
  rw [one_mul] at h
  exact h.trans (by decide)

/-- The Gr-category of the group with two elements acting by inversion on the cyclic group of
order three, for the cocycle `(a, b, c) ↦ a(m) * m⁻¹` of a generator `m`. -/
abbrev InversionCategory : Type :=
  GrCategory (invAction (Multiplicative (ZMod 3)))
    ⟨fun a _ _ => invAction (Multiplicative (ZMod 3)) a (Multiplicative.ofAdd 1) *
        (Multiplicative.ofAdd (1 : ZMod 3))⁻¹,
      principal_mem_mulCocyclesOf₃ _ _ (invAction (Multiplicative (ZMod 3)))
        (Multiplicative.ofAdd 1)⟩

/-- For the action by inversion, the tensor product of the identity of the non-trivial element
with an endomorphism `a` of the unit object is `a⁻¹`, and the tensor product in the other order
is `a`. -/
theorem scalar_whisker_inversionCategory (a : 𝟙_ InversionCategory ⟶ 𝟙_ InversionCategory) :
    scalar ((of (Multiplicative.ofAdd 1) : InversionCategory) ◁ a) = (scalar a)⁻¹ ∧
      scalar (a ▷ (of (Multiplicative.ofAdd 1) : InversionCategory)) = scalar a :=
  ⟨rfl, rfl⟩

/-- This cocycle is not normalized: the right unit constraint of the non-trivial element is the
generator, not the identity, while its left unit constraint is the identity; its associativity
constraint with itself is the generator. -/
theorem scalar_unitors_inversionCategory :
    scalar (ρ_ (of (Multiplicative.ofAdd 1) : InversionCategory)).hom = Multiplicative.ofAdd 1 ∧
      scalar (λ_ (of (Multiplicative.ofAdd 1) : InversionCategory)).hom = 1 ∧
      scalar (α_ (of (Multiplicative.ofAdd 1) : InversionCategory) (of (Multiplicative.ofAdd 1))
        (of (Multiplicative.ofAdd 1))).hom = Multiplicative.ofAdd 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- No Gr-category has the constant associativity constraint `-1`: the constant function `-1`
is not a 3-cocycle. -/
theorem not_exists_scalar_associator_eq_neg_one : ∀ (G : Type*) [Group G],
    ¬ ∃ ω : mulCocyclesOf₃ (1 : G →* MulAut ℤˣ),
      ∀ X Y Z : GrCategory (1 : G →* MulAut ℤˣ) ω, scalar (α_ X Y Z).hom = -1 := by
  rintro G _ ⟨ω, h⟩
  have h1 : ω.1 1 1 1 = -1 := h (of 1) (of 1) (of 1)
  exact absurd ((cocycle_one_one_one ω).symm.trans h1) (by decide)

end Examples

section Computed

/-- For the integers, written multiplicatively and acting trivially on themselves, the function
`(a, b, c) ↦ a` is a 3-cocycle that is not normalized.  In its Gr-category the associativity
constraint of the generator `t` with itself is `t`, the right unit constraint of `t` is `t` and
its left unit constraint is the identity. -/
theorem scalar_constraints_int :
    scalar (α_
      (of (Multiplicative.ofAdd 1) : GrCategory (1 : Multiplicative ℤ →* MulAut (Multiplicative ℤ))
        ⟨fun a _ _ => a, fun g₁ g₂ _ _ => mul_right_comm g₁ g₂ g₁⟩)
      (of (Multiplicative.ofAdd 1)) (of (Multiplicative.ofAdd 1))).hom = Multiplicative.ofAdd 1 ∧
    scalar (ρ_
      (of (Multiplicative.ofAdd 1) : GrCategory (1 : Multiplicative ℤ →* MulAut (Multiplicative ℤ))
        ⟨fun a _ _ => a, fun g₁ g₂ _ _ => mul_right_comm g₁ g₂ g₁⟩)).hom = Multiplicative.ofAdd 1 ∧
    scalar (λ_
      (of (Multiplicative.ofAdd 1) : GrCategory (1 : Multiplicative ℤ →* MulAut (Multiplicative ℤ))
        ⟨fun a _ _ => a, fun g₁ g₂ _ _ => mul_right_comm g₁ g₂ g₁⟩)).hom = 1 :=
  ⟨rfl, rfl, inv_one⟩

/-- The group of automorphisms of the cyclic group of order three acts on it, and the inversion
`s` is an automorphism.  For every 3-cocycle of this action, the tensor product of the identity
of `s` with an endomorphism `a` of the unit object is `a⁻¹`, and the tensor product in the other
order is `a`: the action is on the second factor, by the object of the first. -/
theorem scalar_whisker_mulAut
    (ω : mulCocyclesOf₃ (MonoidHom.id (MulAut (Multiplicative (ZMod 3)))))
    (a : 𝟙_ (GrCategory (MonoidHom.id (MulAut (Multiplicative (ZMod 3)))) ω) ⟶ 𝟙_ _) :
    scalar (of (MulEquiv.inv (Multiplicative (ZMod 3))) ◁ a) = (scalar a)⁻¹ ∧
      scalar (a ▷ of (MulEquiv.inv (Multiplicative (ZMod 3)))) = scalar a :=
  ⟨rfl, rfl⟩

/-- The tensor product of two endomorphisms for this action: for endomorphisms `a` and `b` of
the inversion `s`, the endomorphism `a ⊗ b` of `s ⊗ s = 1` is `a * b⁻¹`. -/
theorem scalar_tensorHom_mulAut
    (ω : mulCocyclesOf₃ (MonoidHom.id (MulAut (Multiplicative (ZMod 3)))))
    (a b : (of (MulEquiv.inv (Multiplicative (ZMod 3))) :
      GrCategory (MonoidHom.id (MulAut (Multiplicative (ZMod 3)))) ω) ⟶
        of (MulEquiv.inv (Multiplicative (ZMod 3)))) :
    scalar (a ⊗ₘ b) = scalar a * (scalar b)⁻¹ :=
  rfl

/-- The tensor product of objects is the product of the group in the given order: for the
permutations of three letters, the product of the objects of the transpositions `(0 1)` and
`(1 2)` is the object of the cycle `(0 1) * (1 2)`, which is not `(1 2) * (0 1)`. -/
theorem tensorObj_perm {A : Type w} [CommGroup A] (ρ : Equiv.Perm (Fin 3) →* MulAut A)
    (ω : mulCocyclesOf₃ ρ) :
    ((of (Equiv.swap 0 1) : GrCategory ρ ω) ⊗ of (Equiv.swap 1 2)).as =
        Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      ((of (Equiv.swap 0 1) : GrCategory ρ ω) ⊗ of (Equiv.swap 1 2)).as ≠
        Equiv.swap 1 2 * Equiv.swap 0 1 := by
  refine ⟨rfl, ?_⟩
  change (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 * Equiv.swap 0 1
  decide

end Computed

section Older

variable {G : Type u} {A : Type w} [Group G] [CommGroup A]

/-- A 3-cocycle, as a function of a triple, satisfies the cocycle equation in the form asked by
the construction `CategoryTheory.MonoidalCategory.GrCategory`. -/
theorem fact_isMulCocycle₃ (ρ : G →* MulAut A) (ω : mulCocyclesOf₃ ρ) :
    Fact (letI := MulAction.compHom A ρ
      groupCohomology.IsMulActionCocycle₃ fun x : G × G × G => ω.1 x.1 x.2.1 x.2.2) :=
  ⟨letI := MulAction.compHom A ρ; ⟨fun g₁ g₂ g₃ g₄ => ω.2 g₁ g₂ g₃ g₄⟩⟩

/-- The Gr-category is the monoidal category `CategoryTheory.MonoidalCategory.GrCategory` of
the same data: the functor that is the identity on the elements of `G` and of `A` is bijective
on objects and on morphisms, and it carries the tensor product, the unit object and the
associativity and unit constraints of the one to those of the other. -/
theorem exists_functor_grCategory (ρ : G →* MulAut A) (ω : mulCocyclesOf₃ ρ) :
    haveI := fact_isMulCocycle₃ ρ ω
    ∃ F : MonoidalCategory.GrCategory ρ (fun x : G × G × G => ω.1 x.1 x.2.1 x.2.2) ⥤
        GrCategory ρ ω,
      Function.Bijective F.obj ∧ (∀ X Y, Function.Bijective (F.map : (X ⟶ Y) → _)) ∧
      (∀ X Y, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y) ∧ F.obj (𝟙_ _) = 𝟙_ _ ∧
      (∀ {X₁ Y₁ X₂ Y₂} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
        scalar (F.map (f ⊗ₘ g)) = scalar (F.map f ⊗ₘ F.map g)) ∧
      (∀ X Y Z, scalar (F.map (α_ X Y Z).hom) = scalar (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom) ∧
      (∀ X, scalar (F.map (λ_ X).hom) = scalar (λ_ (F.obj X)).hom) ∧
      ∀ X, scalar (F.map (ρ_ X).hom) = scalar (ρ_ (F.obj X)).hom := by
  have := fact_isMulCocycle₃ ρ ω
  refine ⟨{ obj := fun X => of (DeltaCategory.as X)
            map := fun f => ⟨DeltaCategory.scalar f,
              congrArg of (DeltaCategory.as_eq_of_hom f)⟩
            map_id := fun _ => rfl
            map_comp := fun _ _ => rfl }, ⟨?_, ?_⟩, fun X Y => ⟨?_, ?_⟩, fun _ _ => rfl, rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · intro X Y h
    exact h
  · intro X
    exact ⟨DeltaCategory.of X.as, rfl⟩
  · intro f g h
    exact DeltaCategory.hom_ext (congrArg (GrCategory.scalar (G := G)) h :)
  · intro f
    exact ⟨DeltaCategory.homMk (congrArg GrCategory.as f.2) (scalar f), rfl⟩

end Older

end GrCategorySanity

end TensorCat
