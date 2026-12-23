/-
Transport of a bimodule category structure along an equivalence of categories.
-/
import Canon.CategoryTheory.Monoidal.Module.Presentable

/-!
# Transport of bimodule categories

Let `M` be a bimodule category over monoidal categories `A` and `B`, and `e : M ≌ N` an equivalence
of categories.  Then `A` and `B` act on `N` as well, by `a ⊙ n = e (a ⊙ e⁻¹ n)` and
`n ⊙ b = e (e⁻¹ n ⊙ b)`, and `N` is a bimodule category equivalent to `M`.

## Main definitions

* `Published3.transportLeftAction e`, `Published3.transportRightAction e`: the actions on `N`.
* `Published3.transportBimodule e`: the bimodule category structure of `N`.
-/

open CategoryTheory MonoidalCategory

namespace Published3

variable {A B M N : Type*} [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]
  [Category M] [Category N]

section Left

open MonoidalLeftAction

variable [MonoidalLeftAction A M] (e : M ≌ N)

/-- The isomorphism `a ⊙ m ≅ a ⊙ e⁻¹ (e m)`. -/
@[simps]
def actUnitIso (a : A) (m : M) : a ⊙ₗ m ≅ a ⊙ₗ e.inverse.obj (e.functor.obj m) where
  hom := a ⊴ₗ e.unit.app m
  inv := a ⊴ₗ e.unitInv.app m
  hom_inv_id := by simp [← actionHomRight_comp]
  inv_hom_id := by simp [← actionHomRight_comp]

/-- `actUnitIso` is natural in the object of `A`. -/
@[reassoc]
theorem actUnitIso_naturality_left {a a' : A} (f : a ⟶ a') (m : M) :
    (actUnitIso e a m).hom ≫ f ⊵ₗ e.inverse.obj (e.functor.obj m) =
      f ⊵ₗ m ≫ (actUnitIso e a' m).hom :=
  action_exchange f (e.unit.app m)

/-- `actUnitIso` is natural in the object of `M`. -/
@[reassoc]
theorem actUnitIso_naturality_right (a : A) {m m' : M} (g : m ⟶ m') :
    (actUnitIso e a m).hom ≫ a ⊴ₗ e.inverse.map (e.functor.map g) =
      a ⊴ₗ g ≫ (actUnitIso e a m').hom := by
  rw [actUnitIso_hom, actUnitIso_hom, ← actionHomRight_comp, ← actionHomRight_comp]
  exact congrArg (a ⊴ₗ ·) (e.unit.naturality g).symm

/-- `actUnitIso` at a tensor product. -/
@[reassoc]
theorem actUnitIso_tensor (a a' : A) (m : M) :
    (actUnitIso e (a ⊗ a') m).hom ≫ (αₗ a a' _).hom =
      (αₗ a a' m).hom ≫ a ⊴ₗ (actUnitIso e a' m).hom := by
  simp

/-- The left action `a ⊙ n = e (a ⊙ e⁻¹ n)` of `A` on a category `N` that is equivalent to a
category `M` with a left action of `A`. -/
@[instance_reducible]
def transportLeftAction : MonoidalLeftAction A N where
  actionObj a n := e.functor.obj (a ⊙ₗ e.inverse.obj n)
  actionHomLeft f n := e.functor.map (f ⊵ₗ e.inverse.obj n)
  actionHomRight a _ _ g := e.functor.map (a ⊴ₗ e.inverse.map g)
  actionHom f g := e.functor.map (f ⊙ₗₘ e.inverse.map g)
  actionAssocIso a a' n := e.functor.mapIso
    (αₗ a a' (e.inverse.obj n) ≪≫ actUnitIso e a (a' ⊙ₗ e.inverse.obj n))
  actionUnitIso n := e.functor.mapIso (λₗ (e.inverse.obj n)) ≪≫ e.counitIso.app n
  actionHom_def f g := by rw [actionHom_def, Functor.map_comp]
  actionHomRight_id := by simp
  id_actionHomLeft := by simp
  actionHom_comp := by simp
  actionAssocIso_hom_naturality f g h := by
    change e.functor.map _ ≫ e.functor.map (_ ≫ _) = e.functor.map (_ ≫ _) ≫ e.functor.map _
    rw [← Functor.map_comp, ← Functor.map_comp, actionAssocIso_hom_naturality_assoc, Category.assoc,
      actionHom_def f, actionHom_def f, actUnitIso_naturality_left_assoc,
      actUnitIso_naturality_right, Category.assoc]
  actionUnitIso_hom_naturality := by simp
  whiskerLeft_actionHomLeft a _ _ f n := by
    change e.functor.map _ = e.functor.map (_ ≫ _) ≫ e.functor.map _ ≫ e.functor.map (_ ≫ _)
    rw [← Functor.map_comp, ← Functor.map_comp, whiskerLeft_actionHomLeft, Category.assoc,
      actUnitIso_naturality_right_assoc, Iso.hom_inv_id_assoc]
  whiskerRight_actionHomLeft a f n := by
    change e.functor.map _ = e.functor.map (_ ≫ _) ≫ e.functor.map _ ≫ e.functor.map (_ ≫ _)
    rw [← Functor.map_comp, ← Functor.map_comp, whiskerRight_actionHomLeft, Category.assoc,
      actUnitIso_naturality_left_assoc, Iso.hom_inv_id_assoc]
  associator_actionHom a₁ a₂ a₃ n := by
    change e.functor.map _ ≫ e.functor.map (_ ≫ _) ≫
        e.functor.map (_ ⊴ₗ e.inverse.map (e.functor.map (_ ≫ _))) =
      e.functor.map (_ ≫ _) ≫ e.functor.map (_ ≫ _)
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc,
      actUnitIso_naturality_right, actionHomRight_comp, Category.assoc, associator_actionHom_assoc,
      actUnitIso_tensor_assoc]
  leftUnitor_actionHom := by simp
  rightUnitor_actionHom a n := by
    change _ = e.functor.map (_ ≫ _) ≫
      e.functor.map (a ⊴ₗ e.inverse.map (e.functor.map _ ≫ e.counit.app n))
    rw [← Functor.map_comp, Functor.map_comp e.inverse, actionHomRight_comp, Category.assoc,
      actUnitIso_naturality_right_assoc, actUnitIso_hom, ← actionHomRight_comp, e.unit_inverse_comp,
      actionHomRight_id, Category.comp_id, rightUnitor_actionHom]

end Left

section Right

open MonoidalRightAction

variable [MonoidalRightAction B M] (e : M ≌ N)

/-- The isomorphism `m ⊙ b ≅ e⁻¹ (e m) ⊙ b`. -/
@[simps]
def unitActIso (m : M) (b : B) : m ⊙ᵣ b ≅ e.inverse.obj (e.functor.obj m) ⊙ᵣ b where
  hom := e.unit.app m ⊵ᵣ b
  inv := e.unitInv.app m ⊵ᵣ b
  hom_inv_id := by simp [← comp_actionHomLeft]
  inv_hom_id := by simp [← comp_actionHomLeft]

/-- `unitActIso` is natural in the object of `M`. -/
@[reassoc]
theorem unitActIso_naturality_left {m m' : M} (g : m ⟶ m') (b : B) :
    (unitActIso e m b).hom ≫ e.inverse.map (e.functor.map g) ⊵ᵣ b =
      g ⊵ᵣ b ≫ (unitActIso e m' b).hom := by
  rw [unitActIso_hom, unitActIso_hom, ← comp_actionHomLeft, ← comp_actionHomLeft]
  exact congrArg (· ⊵ᵣ b) (e.unit.naturality g).symm

/-- `unitActIso` is natural in the object of `B`. -/
@[reassoc]
theorem unitActIso_naturality_right (m : M) {b b' : B} (f : b ⟶ b') :
    (unitActIso e m b).hom ≫ e.inverse.obj (e.functor.obj m) ⊴ᵣ f =
      m ⊴ᵣ f ≫ (unitActIso e m b').hom :=
  (action_exchange (e.unit.app m) f).symm

/-- The inverse of `unitActIso` is natural in the object of `M`. -/
@[reassoc]
theorem unitActIso_inv_naturality_left {m m' : M} (g : m ⟶ m') (b : B) :
    e.inverse.map (e.functor.map g) ⊵ᵣ b ≫ (unitActIso e m' b).inv =
      (unitActIso e m b).inv ≫ g ⊵ᵣ b := by
  rw [Iso.comp_inv_eq, Category.assoc, ← unitActIso_naturality_left, Iso.inv_hom_id_assoc]

/-- The inverse of `unitActIso` is natural in the object of `B`. -/
@[reassoc]
theorem unitActIso_inv_naturality_right (m : M) {b b' : B} (f : b ⟶ b') :
    e.inverse.obj (e.functor.obj m) ⊴ᵣ f ≫ (unitActIso e m b').inv =
      (unitActIso e m b).inv ≫ m ⊴ᵣ f := by
  rw [Iso.comp_inv_eq, Category.assoc, ← unitActIso_naturality_right, Iso.inv_hom_id_assoc]

/-- The right action `n ⊙ b = e (e⁻¹ n ⊙ b)` of `B` on a category `N` that is equivalent to a
category `M` with a right action of `B`. -/
@[instance_reducible]
def transportRightAction : MonoidalRightAction B N where
  actionObj n b := e.functor.obj (e.inverse.obj n ⊙ᵣ b)
  actionHomLeft g b := e.functor.map (e.inverse.map g ⊵ᵣ b)
  actionHomRight n _ _ f := e.functor.map (e.inverse.obj n ⊴ᵣ f)
  actionHom g f := e.functor.map (e.inverse.map g ⊙ᵣₘ f)
  actionAssocIso n b b' := e.functor.mapIso
    (αᵣ (e.inverse.obj n) b b' ≪≫ unitActIso e (e.inverse.obj n ⊙ᵣ b) b')
  actionUnitIso n := e.functor.mapIso (ρᵣ (e.inverse.obj n)) ≪≫ e.counitIso.app n
  actionHom_def g f := by rw [actionHom_def, Functor.map_comp]
  actionHomRight_id := by simp
  id_actionHomLeft := by simp
  actionHom_comp := by simp
  actionAssocIso_hom_naturality f g h := by
    change e.functor.map _ ≫ e.functor.map (_ ≫ _) = e.functor.map (_ ≫ _) ≫ e.functor.map _
    rw [← Functor.map_comp, ← Functor.map_comp, actionAssocIso_hom_naturality_assoc, Category.assoc,
      actionHom_def _ h, actionHom_def _ h, unitActIso_naturality_left_assoc,
      unitActIso_naturality_right, Category.assoc]
  actionUnitIso_hom_naturality := by simp
  actionHomRight_whiskerRight f b n := by
    change e.functor.map _ = e.functor.map (_ ≫ _) ≫ e.functor.map _ ≫ e.functor.map (_ ≫ _)
    rw [← Functor.map_comp, ← Functor.map_comp, actionHomRight_whiskerRight, Category.assoc,
      unitActIso_naturality_left_assoc, Iso.hom_inv_id_assoc]
  whiskerRight_actionHomLeft b _ _ f n := by
    change e.functor.map _ = e.functor.map (_ ≫ _) ≫ e.functor.map _ ≫ e.functor.map (_ ≫ _)
    rw [← Functor.map_comp, ← Functor.map_comp, whiskerRight_actionHomLeft, Category.assoc,
      unitActIso_naturality_right_assoc, Iso.hom_inv_id_assoc]
  actionHom_associator b₁ b₂ b₃ n := by
    change e.functor.map _ ≫ e.functor.map (_ ≫ _) ≫ e.functor.map (_ ≫ _) =
      e.functor.map (_ ≫ _) ≫ e.functor.map (e.inverse.map (e.functor.map (_ ≫ _)) ⊵ᵣ _)
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc,
      unitActIso_naturality_left, comp_actionHomLeft, Category.assoc, ← actionHom_associator_assoc]
    simp
  actionHom_leftUnitor b n := by
    change _ = e.functor.map (_ ≫ _) ≫
      e.functor.map (e.inverse.map (e.functor.map _ ≫ e.counit.app n) ⊵ᵣ b)
    rw [← Functor.map_comp, Functor.map_comp e.inverse, comp_actionHomLeft, Category.assoc,
      unitActIso_naturality_left_assoc, unitActIso_hom, ← comp_actionHomLeft, e.unit_inverse_comp]
    simp
  actionHom_rightUnitor := by simp

end Right

section Bimodule

open MonoidalLeftAction MonoidalRightAction

variable [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleAction A B M] (e : M ≌ N)

/-- The isomorphism `e⁻¹ (e (a ⊙ m)) ⊙ b ≅ (a ⊙ m) ⊙ b ≅ a ⊙ (m ⊙ b) ≅ a ⊙ e⁻¹ (e (m ⊙ b))`. -/
def actActIso (a : A) (m : M) (b : B) :
    e.inverse.obj (e.functor.obj (a ⊙ₗ m)) ⊙ᵣ b ≅ a ⊙ₗ e.inverse.obj (e.functor.obj (m ⊙ᵣ b)) :=
  (unitActIso e (a ⊙ₗ m) b).symm ≪≫ BimoduleAction.middleAssoc a m b ≪≫ actUnitIso e a (m ⊙ᵣ b)

/-- `actActIso` is natural in the object of `A`. -/
theorem actActIso_naturality_left {a a' : A} (f : a ⟶ a') (m : M) (b : B) :
    e.inverse.map (e.functor.map (f ⊵ₗ m)) ⊵ᵣ b ≫ (actActIso e a' m b).hom =
      (actActIso e a m b).hom ≫ f ⊵ₗ e.inverse.obj (e.functor.obj (m ⊙ᵣ b)) := by
  simp only [actActIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    unitActIso_inv_naturality_left_assoc, actUnitIso_naturality_left,
    reassoc_of% BimoduleAction.middleAssoc_naturality_left f m b]

/-- `actActIso` is natural in the object of `M`. -/
theorem actActIso_naturality_mid (a : A) {m m' : M} (g : m ⟶ m') (b : B) :
    e.inverse.map (e.functor.map (a ⊴ₗ g)) ⊵ᵣ b ≫ (actActIso e a m' b).hom =
      (actActIso e a m b).hom ≫ a ⊴ₗ e.inverse.map (e.functor.map (g ⊵ᵣ b)) := by
  simp only [actActIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    unitActIso_inv_naturality_left_assoc, actUnitIso_naturality_right,
    reassoc_of% BimoduleAction.middleAssoc_naturality_mid a g b]

/-- `actActIso` is natural in the object of `B`. -/
theorem actActIso_naturality_right (a : A) (m : M) {b b' : B} (h : b ⟶ b') :
    e.inverse.obj (e.functor.obj (a ⊙ₗ m)) ⊴ᵣ h ≫ (actActIso e a m b').hom =
      (actActIso e a m b).hom ≫ a ⊴ₗ e.inverse.map (e.functor.map (m ⊴ᵣ h)) := by
  simp only [actActIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    unitActIso_inv_naturality_right_assoc, actUnitIso_naturality_right,
    reassoc_of% BimoduleAction.middleAssoc_naturality_right a m h]

/-- The middle associativity isomorphism of `M` between the two isomorphisms with `e⁻¹ (e m)`. -/
@[reassoc]
theorem actUnitIso_middleAssoc (a : A) (m : M) (b : B) :
    (actUnitIso e a m).hom ⊵ᵣ b ≫ (BimoduleAction.middleAssoc a _ b).hom =
      (BimoduleAction.middleAssoc a m b).hom ≫ a ⊴ₗ (unitActIso e m b).hom :=
  BimoduleAction.middleAssoc_naturality_mid a (e.unit.app m) b

/-- The pentagon of `actActIso` with two objects of `A`. -/
theorem actActIso_pentagon_left (a a' : A) (m : M) (b : B) :
    (actActIso e (a ⊗ a') m b).hom ≫ (αₗ a a' _).hom ≫ (actUnitIso e a _).hom =
      e.inverse.map (e.functor.map ((αₗ a a' m).hom ≫ (actUnitIso e a _).hom)) ⊵ᵣ b ≫
        (actActIso e a _ b).hom ≫ a ⊴ₗ e.inverse.map (e.functor.map (actActIso e a' m b).hom) := by
  simp only [actActIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    unitActIso_inv_naturality_left_assoc, actUnitIso_naturality_right,
    MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
    actUnitIso_middleAssoc_assoc, actUnitIso_tensor_assoc,
    MonoidalLeftAction.actionHomRight_hom_inv_assoc,
    reassoc_of% BimoduleAction.pentagon_left a a' m b]

/-- The pentagon of `actActIso` with two objects of `B`. -/
theorem actActIso_pentagon_right (a : A) (m : M) (b b' : B) :
    (actActIso e a m (b ⊗ b')).hom ≫
        a ⊴ₗ e.inverse.map (e.functor.map ((αᵣ m b b').hom ≫ (unitActIso e _ b').hom)) =
      ((αᵣ _ b b').hom ≫ (unitActIso e _ b').hom) ≫
        e.inverse.map (e.functor.map (actActIso e a m b).hom) ⊵ᵣ b' ≫
          (actActIso e a _ b').hom := by
  have h : (αᵣ _ b b').hom ≫ (unitActIso e (a ⊙ₗ m) b).inv ⊵ᵣ b' =
      (unitActIso e (a ⊙ₗ m) (b ⊗ b')).inv ≫ (αᵣ (a ⊙ₗ m) b b').hom := by
    simp
  simp only [actActIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    unitActIso_inv_naturality_left_assoc, actUnitIso_naturality_right,
    MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
    actUnitIso_middleAssoc_assoc, Iso.hom_inv_id_assoc, reassoc_of% h,
    reassoc_of% BimoduleAction.pentagon_right a m b b']

/-- The triangle of `actActIso` with the unit of `A`. -/
theorem actActIso_triangle_left (m : M) (b : B) :
    (actActIso e (𝟙_ A) m b).hom ≫ (λₗ _).hom =
      e.inverse.map (e.functor.map (λₗ m).hom) ⊵ᵣ b ≫ (unitActIso e m b).inv ≫ e.unit.app _ := by
  rw [unitActIso_inv_naturality_left_assoc, ← BimoduleAction.triangle_left]
  simp [actActIso]

/-- The triangle of `actActIso` with the unit of `B`. -/
theorem actActIso_triangle_right (a : A) (m : M) :
    (actActIso e a m (𝟙_ B)).hom ≫ a ⊴ₗ e.inverse.map (e.functor.map (ρᵣ m).hom) =
      (ρᵣ _).hom ≫ e.unitInv.app _ ≫ (actUnitIso e a m).hom := by
  simp only [actActIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, actUnitIso_naturality_right,
    reassoc_of% BimoduleAction.triangle_right (B := B) a m]
  simp

/-- The **transport of a bimodule category structure along an equivalence**.  Let `M` be a bimodule
category over the monoidal categories `A` and `B`, and `e : M ≌ N` an equivalence of categories.
Then `N` is a bimodule category with the actions `a ⊙ n = e (a ⊙ e⁻¹ n)` and
`n ⊙ b = e (e⁻¹ n ⊙ b)`.  Its middle associativity isomorphism `(a ⊙ n) ⊙ b ≅ a ⊙ (n ⊙ b)` is the
image under `e` of the one of `M` at `a`, `e⁻¹ n` and `b`, between the isomorphisms
`e⁻¹ (e m) ≅ m`.  The bimodule structure of the copy of `M` with small sets of morphisms is the
transport along the equivalence of `M` with this copy.

See more: standard notion (Etingof–Gelaki–Nikshych–Ostrik, Tensor Categories, Section 7.1) -/
@[instance_reducible]
def transportBimodule :
    letI := transportLeftAction (A := A) e
    letI := transportRightAction (B := B) e
    BimoduleAction A B N :=
  letI := transportLeftAction (A := A) e
  letI := transportRightAction (B := B) e
  { middleAssoc a n b := e.functor.mapIso (actActIso e a (e.inverse.obj n) b)
    middleAssoc_naturality_left f n b :=
      (e.functor.map_comp _ _).symm.trans ((congrArg e.functor.map
        (actActIso_naturality_left e f (e.inverse.obj n) b)).trans (e.functor.map_comp _ _))
    middleAssoc_naturality_mid a _ _ g b :=
      (e.functor.map_comp _ _).symm.trans ((congrArg e.functor.map
        (actActIso_naturality_mid e a (e.inverse.map g) b)).trans (e.functor.map_comp _ _))
    middleAssoc_naturality_right a n _ _ h :=
      (e.functor.map_comp _ _).symm.trans ((congrArg e.functor.map
        (actActIso_naturality_right e a (e.inverse.obj n) h)).trans (e.functor.map_comp _ _))
    pentagon_left a a' n b :=
      (e.functor.map_comp _ _).symm.trans ((congrArg e.functor.map
        (actActIso_pentagon_left e a a' (e.inverse.obj n) b)).trans ((e.functor.map_comp _ _).trans
          (congrArg (e.functor.map _ ≫ ·) (e.functor.map_comp _ _))))
    pentagon_right a n b b' :=
      (e.functor.map_comp _ _).symm.trans ((congrArg e.functor.map
        (actActIso_pentagon_right e a (e.inverse.obj n) b b')).trans ((e.functor.map_comp _ _).trans
          (congrArg (e.functor.map _ ≫ ·) (e.functor.map_comp _ _))))
    triangle_left n b := by
      change e.functor.map _ ≫
          e.functor.map (λₗ (e.inverse.obj (e.functor.obj (e.inverse.obj n ⊙ᵣ b)))).hom ≫
            e.counit.app (e.functor.obj (e.inverse.obj n ⊙ᵣ b)) =
        e.functor.map (e.inverse.map (e.functor.map _ ≫ e.counit.app n) ⊵ᵣ b)
      rw [← Functor.map_comp_assoc, actActIso_triangle_left, Functor.map_comp,
        Functor.map_comp e.functor (unitActIso e _ b).inv, Category.assoc, Category.assoc,
        e.functor_unit_comp, Category.comp_id, ← Functor.map_comp, Functor.map_comp e.inverse,
        ← e.unitInv_app_inverse, MonoidalRightAction.comp_actionHomLeft, unitActIso_inv]
    triangle_right a n := by
      change e.functor.map _ ≫ e.functor.map
          (a ⊴ₗ e.inverse.map (e.functor.map (ρᵣ _).hom ≫ e.counit.app n)) =
        e.functor.map (ρᵣ (e.inverse.obj (e.functor.obj _))).hom ≫ e.counit.app _
      rw [Functor.map_comp e.inverse, MonoidalLeftAction.actionHomRight_comp, ← Functor.map_comp,
        reassoc_of% actActIso_triangle_right e a (e.inverse.obj n), actUnitIso_hom,
        ← MonoidalLeftAction.actionHomRight_comp, e.unit_inverse_comp, e.counit_app_functor]
      simp }

end Bimodule

end Published3
