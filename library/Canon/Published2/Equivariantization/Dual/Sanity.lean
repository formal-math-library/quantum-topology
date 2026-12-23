/-
Tests for the duals of equivariant objects.
-/
import Canon.Lemmas.TensorCat.EquivariantTrivial
import Canon.Published2.Equivariantization.Dual
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Data.Complex.Basic

/-!
# Tests for the duals of equivariant objects

* The isomorphisms of the two duals are the only ones for which the evaluation is a morphism of
  equivariant objects, and the left dual of the right dual is the object itself.
* For the trivial action the duals are those of Mathlib's category of objects with an action, and
  on finite dimensional vector spaces they are the contragredient representation. On the dual of the
  complex line with the scalar action, a number acts by its inverse, so this line is not isomorphic
  to its dual.
-/

namespace Published2.Equivariantization.DualSanity

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : GroupAction G C} (X : Equivariant T)

private theorem map_evaluation {F : C ⥤ C} [F.Monoidal] {X Y : C} {a : F.obj X ⟶ X}
    {b : F.obj Y ⟶ Y} {e : X ⊗ Y ⟶ 𝟙_ C} :
    F.map e ≫ η F = (δ F X Y ≫ (a ⊗ₘ b)) ≫ e ↔
      (a ⊗ₘ b) ≫ e = μ F X Y ≫ F.map e ≫ η F := by
  rw [← cancel_epi (μ F X Y), Category.assoc, Functor.Monoidal.μ_δ_assoc, eq_comm]

/-- Property. The evaluation of `C` is a morphism of equivariant objects from the tensor product of
the right dual and the object to the unit. -/
theorem isHom_evaluation_right [HasRightDual X.obj] :
    Equivariant.IsHom (rightDual X ⊗ X) (𝟙_ (Equivariant T)) (ε_ X.obj X.objᘁ) := fun g =>
  let _ := Functor.Monoidal.mapExactPairing (T.F g) X.obj X.objᘁ
  map_evaluation.2 (ExactPairing.rightMateIso_comp_evaluation (B := (T.F g).obj X.objᘁ)
    (B' := X.objᘁ) (X.u g))

/-- Property. The evaluation of `C` is a morphism of equivariant objects from the tensor product of
the object and the left dual to the unit. -/
theorem isHom_evaluation_left [HasLeftDual X.obj] :
    Equivariant.IsHom (X ⊗ leftDual X) (𝟙_ (Equivariant T)) (ε_ (ᘁX.obj) X.obj) := fun g =>
  let _ := Functor.Monoidal.mapExactPairing (T.F g) (ᘁX.obj) X.obj
  map_evaluation.2 (ExactPairing.mateIso_comp_evaluation (A := (T.F g).obj (ᘁX.obj))
    (A' := ᘁX.obj) (X.u g))

/-- Property. If the right dual of the underlying object is made equivariant in such a way that the
evaluation of `C` is a morphism of equivariant objects, then it is the right dual of the
equivariant object. -/
theorem rightDual_unique [HasRightDual X.obj] (v : ∀ g, (T.F g).obj X.objᘁ ≅ X.objᘁ)
    (hv : ∀ g h, (T.F g).map (v h).hom ≫ (v g).hom =
      (T.γ g h).hom.app X.objᘁ ≫ (v (g * h)).hom)
    (hev : Equivariant.IsHom ((⟨X.objᘁ, v, hv⟩ : Equivariant T) ⊗ X) (𝟙_ (Equivariant T))
      (ε_ X.obj X.objᘁ)) :
    (⟨X.objᘁ, v, hv⟩ : Equivariant T) = rightDual X := by
  have hu : v = (rightDual X).u := funext fun g => Iso.ext <|
    let _ := Functor.Monoidal.mapExactPairing (T.F g) X.obj X.objᘁ
    ExactPairing.eq_rightMateIso_hom (B := (T.F g).obj X.objᘁ) (B' := X.objᘁ) (X.u g) (v g).hom
      (map_evaluation.1 (hev g))
  subst hu
  rfl

/-- Property. If the left dual of the underlying object is made equivariant in such a way that the
evaluation of `C` is a morphism of equivariant objects, then it is the left dual of the equivariant
object. -/
theorem leftDual_unique [HasLeftDual X.obj] (v : ∀ g, (T.F g).obj (ᘁX.obj) ≅ (ᘁX.obj))
    (hv : ∀ g h, (T.F g).map (v h).hom ≫ (v g).hom =
      (T.γ g h).hom.app (ᘁX.obj) ≫ (v (g * h)).hom)
    (hev : Equivariant.IsHom (X ⊗ (⟨ᘁX.obj, v, hv⟩ : Equivariant T)) (𝟙_ (Equivariant T))
      (ε_ (ᘁX.obj) X.obj)) :
    (⟨ᘁX.obj, v, hv⟩ : Equivariant T) = leftDual X := by
  have hu : v = (leftDual X).u := funext fun g => Iso.ext <|
    let _ := Functor.Monoidal.mapExactPairing (T.F g) (ᘁX.obj) X.obj
    ExactPairing.eq_mateIso_hom (A := (T.F g).obj (ᘁX.obj)) (A' := ᘁX.obj) (X.u g) (v g).hom
      (map_evaluation.1 (hev g))
  subst hu
  rfl

/-- Property. The left dual of the right dual of an equivariant object is the object itself. -/
theorem leftDual_rightDual [HasRightDual X.obj] :
    @leftDual _ _ _ _ _ _ (rightDual X) (inferInstanceAs (HasLeftDual X.objᘁ)) = X :=
  (@leftDual_unique _ _ _ _ _ _ (rightDual X) (inferInstanceAs (HasLeftDual X.objᘁ)) X.u X.comm
    (isHom_evaluation_right X)).symm

end General

section Trivial

variable {G : Type w} [Group G] {V : Type u} [Category.{v} V] [MonoidalCategory V]

private theorem trivial_inv (X : Equivariant (GroupAction.trivial G V)) (g : G) :
    ((X.u g⁻¹).hom : X.obj ⟶ X.obj) = (X.u g).inv := by
  have h := Equivariant.trivial_u_comp X g g⁻¹
  rw [mul_inv_cancel, Equivariant.trivial_u_one] at h
  exact (Iso.comp_hom_eq_id (X.u g)).1 h

private theorem trivial_isHom {X Y Z W : V} {a : X ⟶ Z} {b : Y ⟶ W} {e : X ⊗ Y ⟶ 𝟙_ V}
    {e' : Z ⊗ W ⟶ 𝟙_ V} (h : e ≫ 𝟙 _ = (𝟙 _ ≫ (a ⊗ₘ b)) ≫ e') : (a ⊗ₘ b) ≫ e' = e := by
  rw [Category.comp_id, Category.id_comp] at h
  exact h.symm

/-- Value. For the trivial action a group element acts on the right dual by the transpose of the
action of its inverse. -/
theorem trivial_rightDual_u (X : Equivariant (GroupAction.trivial G V)) [HasRightDual X.obj]
    (g : G) :
    ((rightDual X).u g).hom = rightAdjointMate (X := X.obj) (Y := X.obj) (X.u g⁻¹).hom := by
  rw [trivial_inv]
  exact ExactPairing.eq_rightMateIso_hom (A := X.obj) (A' := X.obj) (B := X.objᘁ) (B' := X.objᘁ)
    (X.u g) ((rightDual X).u g).hom (trivial_isHom (isHom_evaluation_right X g))

/-- Value. For the trivial action a group element acts on the left dual by the transpose of the
action of its inverse. -/
theorem trivial_leftDual_u (X : Equivariant (GroupAction.trivial G V)) [HasLeftDual X.obj]
    (g : G) :
    ((leftDual X).u g).hom = leftAdjointMate (X := X.obj) (Y := X.obj) (X.u g⁻¹).hom := by
  rw [trivial_inv]
  exact ExactPairing.eq_mateIso_hom (A := ᘁX.obj) (A' := ᘁX.obj) (B := X.obj) (B' := X.obj)
    (X.u g) ((leftDual X).u g).hom (trivial_isHom (isHom_evaluation_left X g))

/-- Link. For the trivial action, where equivariant objects are objects with an action of the group,
the right dual is that of Mathlib's category of objects with an action. -/
theorem trivial_rightDual [RightRigidCategory V] (X : Equivariant (GroupAction.trivial G V)) :
    (Equivariant.trivialToAction G V).obj (rightDual X) =
      ((Equivariant.trivialToAction G V).obj X)ᘁ := by
  have h : ((Equivariant.trivialToAction G V).obj (rightDual X)).ρ =
      ((Equivariant.trivialToAction G V).obj X)ᘁ.ρ :=
    MonoidHom.ext fun g => (trivial_rightDual_u X g).trans
      (Action.rightDual_ρ ((Equivariant.trivialToAction G V).obj X) g).symm
  exact congrArg (Action.mk X.objᘁ) h

/-- Link. For the trivial action the left dual is that of Mathlib's category of objects with an
action. -/
theorem trivial_leftDual [LeftRigidCategory V] (X : Equivariant (GroupAction.trivial G V)) :
    (Equivariant.trivialToAction G V).obj (leftDual X) =
      (ᘁ((Equivariant.trivialToAction G V).obj X) : Action V G) := by
  have h : ((Equivariant.trivialToAction G V).obj (leftDual X)).ρ =
      (ᘁ((Equivariant.trivialToAction G V).obj X) : Action V G).ρ :=
    MonoidHom.ext fun g => (trivial_leftDual_u X g).trans
      (Action.leftDual_ρ ((Equivariant.trivialToAction G V).obj X) g).symm
  exact congrArg (Action.mk (ᘁX.obj)) h

end Trivial

section Representations

open TensorProduct

variable {k : Type} [Field k] {G : Type} [Group G]

/-- Value. The right dual of a finite dimensional representation is the contragredient
representation, on which `g` acts by the transpose of the action of its inverse. -/
theorem rightDual_contragredient (X : Equivariant (GroupAction.trivial G (FGModuleCat.{0} k)))
    (g : G) :
    (((rightDual X).u g).hom.hom.hom : Module.Dual k X.obj →ₗ[k] Module.Dual k X.obj) =
      Module.Dual.transpose (R := k) (X.u g⁻¹).hom.hom.hom := by
  rw [trivial_rightDual_u]
  refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
  exact congrArg (fun f : (X.objᘁ ⊗ X.obj ⟶ 𝟙_ (FGModuleCat.{0} k)) => f.hom.hom (φ ⊗ₜ[k] x))
    (rightAdjointMate_comp_evaluation (X := X.obj) (Y := X.obj) (X.u g⁻¹).hom)

/-- Value. The left dual of a finite dimensional representation is the contragredient representation
as well, if the vector space of linear forms is taken as the left dual of a vector space. -/
theorem leftDual_contragredient (X : Equivariant (GroupAction.trivial G (FGModuleCat.{0} k)))
    (g : G) :
    (((@leftDual _ _ _ _ _ _ X BraidedCategory.hasLeftDualOfHasRightDual).u g).hom.hom.hom :
      Module.Dual k X.obj →ₗ[k] Module.Dual k X.obj) =
      Module.Dual.transpose (R := k) (X.u g⁻¹).hom.hom.hom := by
  let _ := BraidedCategory.hasLeftDualOfHasRightDual (X := X.obj)
  rw [trivial_leftDual_u]
  refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
  exact congrArg (fun f : (X.obj ⊗ (ᘁX.obj) ⟶ 𝟙_ (FGModuleCat.{0} k)) => f.hom.hom (x ⊗ₜ[k] φ))
    (leftAdjointMate_comp_evaluation (X := X.obj) (Y := X.obj) (X.u g⁻¹).hom)

/-- The complex line with every non-zero complex number acting by multiplication. -/
def line : Equivariant (GroupAction.trivial ℂˣ (FGModuleCat.{0} ℂ)) where
  obj := FGModuleCat.of ℂ ℂ
  u g := (LinearEquiv.smulOfUnit g).toFGModuleCatIso
  comm g h := by
    ext
    exact (mul_smul g h (1 : ℂ)).symm

/-- Example. On the right dual of the complex line on which the non-zero complex numbers act by
multiplication, a number acts by multiplication with its inverse. -/
theorem rightDual_line (g : ℂˣ) :
    (((rightDual line).u g).hom.hom.hom : Module.Dual ℂ ℂ →ₗ[ℂ] Module.Dual ℂ ℂ) =
      (g⁻¹ : ℂˣ) • LinearMap.id := by
  refine (rightDual_contragredient line g).trans ?_
  refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
  exact φ.map_smul ((g⁻¹ : ℂˣ) : ℂ) x

/-- Non-example. This line is not isomorphic to its right dual: every morphism from the line to its
dual is zero. -/
theorem line_hom_rightDual (f : line ⟶ rightDual line) : f.1 = 0 := by
  let F : ℂ →ₗ[ℂ] Module.Dual ℂ ℂ := f.1.hom.hom
  have h1 : (((rightDual line).u (Units.mk0 2 two_ne_zero)).hom.hom.hom :
      Module.Dual ℂ ℂ →ₗ[ℂ] Module.Dual ℂ ℂ) (F 1) = F ((2 : ℂ) • (1 : ℂ)) :=
    congrArg (fun q : (line.obj ⟶ line.objᘁ) => q.hom.hom (1 : ℂ)) (f.2 (Units.mk0 2 two_ne_zero))
  rw [rightDual_line, F.map_smul] at h1
  have h2 : F 1 = 0 := by
    refine LinearMap.ext fun x => ?_
    have h3 : (2 : ℂ)⁻¹ * F 1 x = 2 * F 1 x :=
      congrArg (fun q : Module.Dual ℂ ℂ => q x) h1
    have h4 : F 1 x = 0 := by linear_combination (-2 / 3 : ℂ) * h3
    exact h4
  have h5 : F = 0 := LinearMap.ext_ring h2
  exact InducedCategory.hom_ext (ModuleCat.hom_ext h5)

end Representations

end Published2.Equivariantization.DualSanity
