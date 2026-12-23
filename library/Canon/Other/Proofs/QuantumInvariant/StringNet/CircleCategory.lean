import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusAssoc
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusIdentity
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Linear
import Canon.Other.Proofs.Lemmas.Category.Mat.Linear
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The category of boundary values on the circle

Finite sets of coloured points on the standard circle are the objects of a linear category whose
morphisms are string nets of the annulus, composed by stacking. Its completion under finite sums
and images of idempotents is the category that colours the boundary circles of a surface.
-/

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe w v u

/-- An object of the category `Ĉ(S¹)` over `k`: a boundary value on the standard circle, that is
finitely many points, each with an object of `C`.

-/
structure CircleObject (k : Type w) (C : Type u) where
  /-- The coloured points. -/
  value : BoundaryValue Circle C

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategory C] [Preadditive C] [Linear k C]

/-- The category `Ĉ(S¹)`: morphisms from `V` to `W` are the string nets of the annulus
`S¹ × [0, 1]` with `V` dualised on `S¹ × 1` and `W` on `S¹ × 0`, composed by stacking, with the
straight strands as identities.

-/
instance CircleObject.category : Category (CircleObject k C) where
  Hom V W := AnnulusSpace k V.value W.value
  id V := toSpace k _ _ _ (identityGraph V.value)
  comp f g := stackSpace k f g
  id_comp f := stackSpace_identity_left k f
  comp_id f := stackSpace_identity_right k f
  assoc f g h := stackSpace_assoc k f g h

instance CircleObject.homGroup (V W : CircleObject k C) : AddCommGroup (V ⟶ W) :=
  Submodule.Quotient.addCommGroup _

/-- Composition is stacking of string nets. -/
theorem CircleObject.comp_eq {U V W : CircleObject k C} (f : U ⟶ V) (g : V ⟶ W) :
    f ≫ g = stackSpace k f g :=
  rfl

/-- Stacking is additive in the inner string net. -/
theorem CircleObject.stack_add_left {U V W : CircleObject k C} (f f' : U ⟶ V) (g : V ⟶ W) :
    (f + f') ≫ g = f ≫ g + f' ≫ g := by
  simp only [comp_eq]
  exact LinearMap.congr_fun (LinearMap.map_add (stackSpace k) f f') g

/-- Stacking is additive in the outer string net. -/
theorem CircleObject.stack_add_right {U V W : CircleObject k C} (f : U ⟶ V) (g g' : V ⟶ W) :
    f ≫ (g + g') = f ≫ g + f ≫ g' := by
  simp only [comp_eq]
  exact LinearMap.map_add (stackSpace k f) g g'

instance CircleObject.preadditive : Preadditive (CircleObject k C) where
  homGroup := homGroup
  add_comp P Q R f f' g := stack_add_left (U := P) (V := Q) (W := R) f f' g
  comp_add P Q R f g g' := stack_add_right (U := P) (V := Q) (W := R) f g g'

instance CircleObject.homModule (V W : CircleObject k C) : Module k (V ⟶ W) :=
  Submodule.Quotient.module _

/-- Stacking respects scalars in the inner string net. -/
theorem CircleObject.stack_smul_left {U V W : CircleObject k C} (r : k) (f : U ⟶ V) (g : V ⟶ W) :
    (r • f) ≫ g = r • (f ≫ g) := by
  simp only [comp_eq]
  exact LinearMap.congr_fun (LinearMap.map_smul (stackSpace k) r f) g

/-- Stacking respects scalars in the outer string net. -/
theorem CircleObject.stack_smul_right {U V W : CircleObject k C} (f : U ⟶ V) (r : k) (g : V ⟶ W) :
    f ≫ (r • g) = r • (f ≫ g) := by
  simp only [comp_eq]
  exact LinearMap.map_smul (stackSpace k f) r g

instance CircleObject.linear : Linear k (CircleObject k C) where
  homModule := homModule
  smul_comp _ _ _ r f g := stack_smul_left r f g
  comp_smul _ _ _ f r g := stack_smul_right f r g

attribute [local instance] Mat_.linear

variable (k C)

/-- The category `C(S¹)`: the pseudo-abelian completion of `Ĉ(S¹)`, got by adjoining finite
direct sums and images of idempotents.

-/
def BoundaryCategory : Type _ := Karoubi (Mat_ (CircleObject k C))

instance : Category (BoundaryCategory k C) := by
  unfold BoundaryCategory; infer_instance

instance : Preadditive (BoundaryCategory k C) := by
  unfold BoundaryCategory; infer_instance

instance : IsIdempotentComplete (BoundaryCategory k C) :=
  inferInstanceAs (IsIdempotentComplete (Karoubi _))

instance : Linear k (BoundaryCategory k C) :=
  karoubiLinear k _

variable {k C}

/-- The inclusion of the boundary values into the completion.

-/
def CircleObject.inclusion : CircleObject k C ⥤ BoundaryCategory k C :=
  Mat_.embedding (CircleObject k C) ⋙ toKaroubi _

end Canon.StringNet
