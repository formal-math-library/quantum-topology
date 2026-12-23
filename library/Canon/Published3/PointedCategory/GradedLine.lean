/-
The pointed braided category of graded lines.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.TensorCat.Simples
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Graded lines

Let `k` be a field, `G` an abelian group and `b : G × G → kˣ` a bicharacter, given as a homomorphism
`G →* G →* kˣ`.  The one-dimensional `G`-graded vector spaces form a skeletal `k`-linear braided
monoidal category: there is one object `δ_g` for each element `g` of `G`, the tensor product of
`δ_g` and `δ_h` is `δ_{gh}`, the associator is the identity, and the braiding of `δ_g` and `δ_h` is
the scalar `b(g, h)`.

## Main definitions

* `Published3.GradedLine b`: the objects of this category.
* `Published3.GradedLine.braidedCategory`: the category, with its tensor product and its braiding.
* `Published3.GradedLine.simpleClassEquiv b`: the isomorphism classes of simple objects are the
  elements of `G`.
* `Published3.GradedLine.exactPairing`: the dual of `δ_g` is the line of the inverse degree.
* `Published3.GradedLine.ribbonOfTwist θ`: the ribbon structure with the twists `θ(g)`.
-/

universe u v

namespace Published3

open CategoryTheory MonoidalCategory

/-- A **graded line** `δ_g`: the one-dimensional vector space over `k` in the degree `g`, an element
of the abelian group `G`.  The graded lines are the objects of a skeletal category, which depends on
a bicharacter `b` of `G` through its braiding.

See more: egno-tensor-categories p.44
Convention: a line is given by its degree only; the bicharacter is recorded in the type, so that the braiding is an instance; `G` is an abelian group. -/
structure GradedLine {k : Type u} [Field k] {G : Type v} [CommGroup G] (b : G →* G →* kˣ) where
  /-- The degree of the line. -/
  degree : G

namespace GradedLine

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {b : G →* G →* kˣ}

/-- The linear maps of degree zero between two lines, as scalars: every scalar if the degrees agree,
and only zero otherwise. -/
def scalars (x y : GradedLine b) : Submodule k k where
  carrier := {c | x.degree ≠ y.degree → c = 0}
  add_mem' hc hd h := by rw [hc h, hd h, add_zero]
  zero_mem' _ := rfl
  smul_mem' a c hc h := by rw [hc h, smul_zero]

instance category : Category (GradedLine b) where
  Hom x y := scalars x y
  id x := ⟨1, fun h => absurd rfl h⟩
  comp {x y z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hxy : x.degree = y.degree
    · rw [g.2 (hxy ▸ h), mul_zero]
    · rw [f.2 hxy, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _)

instance preadditive : Preadditive (GradedLine b) where
  homGroup x y := inferInstanceAs (AddCommGroup (scalars x y))
  add_comp _ _ _ _ _ _ := Subtype.ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (mul_add _ _ _)

instance linear : Linear k (GradedLine b) where
  homModule x y := inferInstanceAs (Module k (scalars x y))
  smul_comp _ _ _ _ _ _ := Subtype.ext (smul_mul_assoc _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (mul_smul_comm _ _ _)

/-- The isomorphism between two lines of the same degree that is the multiplication by the unit
`a`. -/
def scalarIso {x y : GradedLine b} (h : x.degree = y.degree) (a : kˣ) : x ≅ y where
  hom := ⟨a, fun h' => absurd h h'⟩
  inv := ⟨(a⁻¹ : kˣ), fun h' => absurd h.symm h'⟩
  hom_inv_id := Subtype.ext a.mul_inv
  inv_hom_id := Subtype.ext a.inv_mul

/-- Isomorphic lines have the same degree. -/
theorem degree_eq_of_iso {x y : GradedLine b} (e : x ≅ y) : x.degree = y.degree := by
  by_contra h
  have h1 : e.hom.1 * e.inv.1 = 1 := congrArg Subtype.val e.hom_inv_id
  rw [e.hom.2 h, zero_mul] at h1
  exact zero_ne_one h1

/-! ### The tensor product and the braiding -/

instance monoidalCategoryStruct : MonoidalCategoryStruct (GradedLine b) where
  tensorObj x y := ⟨x.degree * y.degree⟩
  tensorHom {x₁ y₁ x₂ y₂} f g := ⟨f.1 * g.1, fun h => by
    by_cases h₁ : x₁.degree = y₁.degree
    · rw [g.2 fun h₂ => h (congrArg₂ (· * ·) h₁ h₂), mul_zero]
    · rw [f.2 h₁, zero_mul]⟩
  whiskerLeft x _ _ f := ⟨f.1, fun h => f.2 fun h' => h (congrArg (x.degree * ·) h')⟩
  whiskerRight f x := ⟨f.1, fun h => f.2 fun h' => h (congrArg (· * x.degree) h')⟩
  tensorUnit := ⟨1⟩
  associator x y z := scalarIso (mul_assoc _ _ _) 1
  leftUnitor x := scalarIso (one_mul _) 1
  rightUnitor x := scalarIso (mul_one _) 1

instance monoidalCategory : MonoidalCategory (GradedLine b) where
  tensorHom_def f g := rfl
  id_tensorHom_id _ _ := Subtype.ext (one_mul 1)
  tensorHom_comp_tensorHom _ _ _ _ := Subtype.ext (mul_mul_mul_comm _ _ _ _)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f g h := Subtype.ext <| by
    change f.1 * g.1 * h.1 * 1 = 1 * (f.1 * (g.1 * h.1))
    rw [mul_one, one_mul, mul_assoc]
  leftUnitor_naturality f := Subtype.ext (mul_comm f.1 1)
  rightUnitor_naturality f := Subtype.ext (mul_comm f.1 1)
  pentagon _ _ _ _ := Subtype.ext <| by
    change (1 : k) * (1 * 1) = 1 * 1
    rw [one_mul]
  triangle _ _ := Subtype.ext (mul_one 1)

instance monoidalPreadditive : MonoidalPreadditive (GradedLine b) where

instance monoidalLinear : MonoidalLinear k (GradedLine b) where

/-- The pointed **braided category of graded lines**.  Its objects are the lines `δ_g`, its
morphisms are the linear maps of degree zero, which are scalars, the tensor product of `δ_g` and
`δ_h` is `δ_{gh}` with the identity as associator, and the braiding
`δ_g ⊗ δ_h ⟶ δ_h ⊗ δ_g` is the scalar `b(g, h)`.  It is the skeletal category that belongs to
the abelian cocycle `(1, b)` on `G`.

See more: egno-tensor-categories p.221
See more: dgno-braided-fusion-i p.91
Convention: direct sums are not added, so all objects are lines; `k` may be any field and `G` may be infinite. -/
instance braidedCategory : BraidedCategory (GradedLine b) where
  braiding x y := scalarIso (mul_comm _ _) (b x.degree y.degree)
  braiding_naturality_right x y z f := Subtype.ext <| by
    change f.1 * b x.degree z.degree = b x.degree y.degree * f.1
    by_cases h : y.degree = z.degree
    · rw [h, mul_comm]
    · rw [f.2 h, zero_mul, mul_zero]
  braiding_naturality_left {x y} f z := Subtype.ext <| by
    change f.1 * b y.degree z.degree = b x.degree z.degree * f.1
    by_cases h : x.degree = y.degree
    · rw [h, mul_comm]
    · rw [f.2 h, zero_mul, mul_zero]
  hexagon_forward x y z := Subtype.ext <| by
    change (1 : k) * (b x.degree (y.degree * z.degree) * 1) =
      b x.degree y.degree * (1 * b x.degree z.degree)
    rw [map_mul, Units.val_mul, one_mul, one_mul, mul_one]
  hexagon_reverse x y z := Subtype.ext <| by
    change (((1 : kˣ)⁻¹ : kˣ) : k) * (b (x.degree * y.degree) z.degree * ((1 : kˣ)⁻¹ : kˣ)) =
      b y.degree z.degree * (((1 : kˣ)⁻¹ : kˣ) * b x.degree z.degree)
    rw [map_mul, MonoidHom.mul_apply, Units.val_mul, inv_one, Units.val_one, one_mul, one_mul,
      mul_one, mul_comm]

/-! ### Simple objects -/

/-- Every line is a simple object. -/
instance simple (x : GradedLine b) : Simple x where
  mono_isIso_iff_nonzero {y} f _ := by
    constructor
    · rintro ⟨g, -, h⟩ hf
      have h1 : g.1 * f.1 = 1 := congrArg Subtype.val h
      rw [hf] at h1
      exact zero_ne_one ((mul_zero g.1).symm.trans h1)
    · intro hf
      have h0 : f.1 ≠ 0 := fun h => hf (Subtype.ext h)
      have hd : y.degree = x.degree := by_contra fun h => h0 (f.2 h)
      exact (scalarIso hd (Units.mk0 f.1 h0)).isIso_hom

/-- The isomorphism classes of simple objects of the category of graded lines are the elements of
the group `G`: the class of a line corresponds to its degree.

See more: egno-tensor-categories p.221 -/
def simpleClassEquiv (b : G →* G →* kˣ) : TensorCat.SimpleClass (GradedLine b) ≃ G where
  toFun := Quotient.lift (fun x => x.1.degree) fun _ _ ⟨e⟩ => degree_eq_of_iso e
  invFun g := TensorCat.SimpleClass.mk ⟨g⟩
  left_inv := Quotient.ind fun _ => Quotient.sound ⟨scalarIso rfl 1⟩
  right_inv _ := rfl

/-! ### Duals and ribbon structures -/

/-- The dual of the line `δ_g` is the line `δ_{g⁻¹}` of the inverse degree: the coevaluation
`𝟙 ⟶ δ_g ⊗ δ_{g⁻¹}` and the evaluation `δ_{g⁻¹} ⊗ δ_g ⟶ 𝟙` are the scalar `1`.

See more: egno-tensor-categories p.60 -/
instance exactPairing (x : GradedLine b) : ExactPairing x ⟨x.degree⁻¹⟩ where
  coevaluation' := (scalarIso (mul_inv_cancel _).symm 1).hom
  evaluation' := (scalarIso (inv_mul_cancel _) 1).hom
  coevaluation_evaluation' := Subtype.ext <| by
    change (1 : k) * (((1 : kˣ)⁻¹ : kˣ) * 1) = 1 * ((1 : kˣ)⁻¹ : kˣ)
    rw [mul_one]
  evaluation_coevaluation' := Subtype.ext <| by
    change (1 : k) * (1 * 1) = 1 * ((1 : kˣ)⁻¹ : kˣ)
    rw [inv_one, Units.val_one, one_mul]

instance rightRigidCategory : RightRigidCategory (GradedLine b) where
  rightDual x := ⟨⟨x.degree⁻¹⟩⟩

/-- The **ribbon structure** on the category of graded lines in which the twist of the line `δ_g` is
the scalar `θ(g)`.  The function `θ` satisfies `θ(gh) = b(g, h) b(h, g) θ(g) θ(h)`, which is the
condition on the twist of a tensor product, and `θ(g⁻¹) = θ(g)`, which is the condition on the twist
of a dual object.

See more: egno-tensor-categories p.233 -/
@[reducible] def ribbonOfTwist (θ : G → kˣ)
    (hmul : ∀ g h, θ (g * h) = b g h * b h g * θ g * θ h) (hinv : ∀ g, θ g⁻¹ = θ g) :
    RibbonCategory (GradedLine b) where
  twist x := scalarIso rfl (θ x.degree)
  twist_naturality {x y} f := Subtype.ext <| by
    change f.1 * θ y.degree = θ x.degree * f.1
    by_cases h : x.degree = y.degree
    · rw [h, mul_comm]
    · rw [f.2 h, zero_mul, mul_zero]
  twist_tensor x y := Subtype.ext <| by
    change (θ (x.degree * y.degree) : k) =
      b x.degree y.degree * (b y.degree x.degree * (θ x.degree * θ y.degree))
    rw [hmul]
    push_cast
    ring
  twist_rightDual x := Subtype.ext <| by
    change (θ x.degree⁻¹ : k) = ((1 : kˣ)⁻¹ : kˣ) *
      (1 * (θ x.degree * (((1 : kˣ)⁻¹ : kˣ) * (1 * 1))))
    rw [hinv]
    simp

end GradedLine

end Published3
