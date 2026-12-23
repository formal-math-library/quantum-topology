/-
Tests for the cocycles and coboundaries that describe first order deformations of the associator.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.LinearCombination
import Canon.Published.TensorCategory.LinearizedPentagon
import Canon.Published3.Category.AssociatorCocycle
import Canon.TensorCat.Deformation
import Canon.TensorCat.DavydovYetter
import Canon.Lemmas.TensorCat.GradedPointSeries

namespace Published3.AssociatorDeformation.Sanity

open CategoryTheory MonoidalCategory TensorCat

universe w v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A natural endomorphism of the tensor product commutes with tensor products of morphisms. -/
theorem tensorComponent_naturality (φ : tensor C ⟶ tensor C) {A B A' B' : C} (s : A ⟶ A')
    (t : B ⟶ B') :
    (s ⊗ₘ t) ≫ tensorComponent φ A' B' = tensorComponent φ A B ≫ (s ⊗ₘ t) :=
  φ.naturality (X := (A, B)) (Y := (A', B')) (s, t)

/-- The components of a coboundary. -/
theorem component_coboundary (φ : tensor C ⟶ tensor C) (X Y Z : C) :
    component (coboundary φ) X Y Z =
      (α_ X Y Z).hom ≫ X ◁ tensorComponent φ Y Z - tensorComponent φ (X ⊗ Y) Z ≫ (α_ X Y Z).hom +
        (α_ X Y Z).hom ≫ tensorComponent φ X (Y ⊗ Z) -
        tensorComponent φ X Y ▷ Z ≫ (α_ X Y Z).hom := rfl

/-- The coboundary of every natural endomorphism of the tensor product is a cocycle. -/
theorem isCocycle_coboundary (φ : tensor C ⟶ tensor C) : IsCocycle (coboundary φ) := by
  intro W X Y Z
  have h₁ : (α_ W X Y).hom ▷ Z ≫ tensorComponent φ (W ⊗ X ⊗ Y) Z =
      tensorComponent φ ((W ⊗ X) ⊗ Y) Z ≫ (α_ W X Y).hom ▷ Z := by
    simpa using tensorComponent_naturality φ (α_ W X Y).hom (𝟙 Z)
  have h₂ : W ◁ (α_ X Y Z).hom ≫ tensorComponent φ W (X ⊗ Y ⊗ Z) =
      tensorComponent φ W ((X ⊗ Y) ⊗ Z) ≫ W ◁ (α_ X Y Z).hom := by
    simpa using tensorComponent_naturality φ (𝟙 W) (α_ X Y Z).hom
  have hl (U : C) {A B : C} (f g : A ⟶ B) : U ◁ (f - g) = U ◁ f - U ◁ g := (tensorLeft U).map_sub
  have hr (U : C) {A B : C} (f g : A ⟶ B) : (f - g) ▷ U = f ▷ U - g ▷ U := (tensorRight U).map_sub
  simp only [component_coboundary, Preadditive.comp_add, Preadditive.comp_sub, Preadditive.add_comp,
    Preadditive.sub_comp, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
    MonoidalPreadditive.add_whiskerRight, hl, hr]
  simp only [reassoc_of% h₁, ← h₂, MonoidalCategory.pentagon, pentagon_assoc,
    associator_naturality_middle_assoc, ← associator_naturality_left_assoc,
    associator_naturality_right]
  abel

omit [MonoidalPreadditive C] in
/-- The cocycles are the natural transformations with vanishing linearised pentagon. -/
theorem isCocycle_iff_pentagonCoboundary (a : leftAssocTensor C ⟶ rightAssocTensor C) :
    IsCocycle a ↔ ∀ W X Y Z,
      Published.TensorCategory.pentagonCoboundary (component a) W X Y Z = 0 := by
  refine forall₄_congr fun W X Y Z => sub_eq_zero.symm.trans (Eq.congr_left ?_)
  rw [Published.TensorCategory.pentagonCoboundary]
  abel

omit [MonoidalPreadditive C] in
/-- The components of a sum are the sums of the components. -/
theorem component_add (a b : leftAssocTensor C ⟶ rightAssocTensor C) (X Y Z : C) :
    component (a + b) X Y Z = component a X Y Z + component b X Y Z := rfl

/-- The cocycles are closed under addition and subtraction. -/
theorem exists_addSubgroup : ∃ H : AddSubgroup (leftAssocTensor C ⟶ rightAssocTensor C),
    ∀ a, a ∈ H ↔ IsCocycle a := by
  let δ (W X Y Z : C) : (leftAssocTensor C ⟶ rightAssocTensor C) →+
      (((W ⊗ X) ⊗ Y) ⊗ Z ⟶ W ⊗ X ⊗ Y ⊗ Z) := AddMonoidHom.mk' (fun a =>
    component a W X Y ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom +
          (α_ W X Y).hom ▷ Z ≫ component a W (X ⊗ Y) Z ≫ W ◁ (α_ X Y Z).hom +
        (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ component a X Y Z -
      (component a (W ⊗ X) Y Z ≫ (α_ W X (Y ⊗ Z)).hom +
        (α_ (W ⊗ X) Y Z).hom ≫ component a W X (Y ⊗ Z))) fun a b => by
    simp only [component_add, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
    abel
  refine ⟨⨅ (W) (X) (Y) (Z), (δ W X Y Z).ker, fun a => ?_⟩
  simp only [AddSubgroup.mem_iInf]
  exact forall₄_congr fun W X Y Z => sub_eq_zero

/-- The morphism `f + g x` of formal power series. -/
def linearSeries {X Y : C} (f g : X ⟶ Y) : FormalExt.of X ⟶ FormalExt.of Y :=
  fun n => if n = 0 then f else if n = 1 then g else 0

/-- Two formal power series agree modulo `x²`. -/
def AgreeToFirstOrder {X Y : FormalExt C} (s t : X ⟶ Y) : Prop :=
  ∀ n < 2, s n = t n

omit [MonoidalCategory C] [MonoidalPreadditive C] in
theorem agreeToFirstOrder_iff {X Y : FormalExt C} (s t : X ⟶ Y) :
    AgreeToFirstOrder s t ↔ s 0 = t 0 ∧ s 1 = t 1 :=
  ⟨fun h => ⟨h 0 (by lia), h 1 (by lia)⟩, fun h n hn => by
    obtain rfl | rfl : n = 0 ∨ n = 1 := by lia
    exacts [h.1, h.2]⟩

omit [MonoidalPreadditive C] in
/-- A natural transformation `a` is a cocycle exactly when `α + a x` satisfies the pentagon identity
modulo `x²`. -/
theorem isCocycle_iff_pentagon (a : leftAssocTensor C ⟶ rightAssocTensor C) :
    IsCocycle a ↔ ∀ W X Y Z : C, AgreeToFirstOrder
      (FormalExt.whiskerRight (linearSeries (α_ W X Y).hom (component a W X Y)) Z ≫
        linearSeries (α_ W (X ⊗ Y) Z).hom (component a W (X ⊗ Y) Z) ≫
        FormalExt.whiskerLeft W (linearSeries (α_ X Y Z).hom (component a X Y Z)))
      (linearSeries (α_ (W ⊗ X) Y Z).hom (component a (W ⊗ X) Y Z) ≫
        linearSeries (α_ W X (Y ⊗ Z)).hom (component a W X (Y ⊗ Z))) := by
  refine forall₄_congr fun W X Y Z => ?_
  rw [agreeToFirstOrder_iff]
  simp only [FormalExt.comp_apply_one, FormalExt.comp_apply_zero]
  simp [linearSeries, FormalExt.whiskerRight, FormalExt.whiskerLeft]
  exact Eq.congr (by abel) (by abel)

/-- The difference of `b` and `a` is the coboundary of `φ` exactly when `1 + φ x` is the structure
map of a monoidal functor from `α + a x` to `α + b x`, modulo `x²`. -/
theorem eq_add_coboundary_iff (a b : leftAssocTensor C ⟶ rightAssocTensor C)
    (φ : tensor C ⟶ tensor C) :
    b = a + coboundary φ ↔ ∀ X Y Z : C, AgreeToFirstOrder
      (linearSeries (α_ X Y Z).hom (component a X Y Z) ≫
        FormalExt.whiskerLeft X (linearSeries (𝟙 (Y ⊗ Z)) (tensorComponent φ Y Z)) ≫
        linearSeries (𝟙 (X ⊗ Y ⊗ Z)) (tensorComponent φ X (Y ⊗ Z)))
      (FormalExt.whiskerRight (linearSeries (𝟙 (X ⊗ Y)) (tensorComponent φ X Y)) Z ≫
        linearSeries (𝟙 ((X ⊗ Y) ⊗ Z)) (tensorComponent φ (X ⊗ Y) Z) ≫
        linearSeries (α_ X Y Z).hom (component b X Y Z)) := by
  simp only [agreeToFirstOrder_iff, FormalExt.comp_apply_one, FormalExt.comp_apply_zero]
  simp [linearSeries, FormalExt.whiskerRight, FormalExt.whiskerLeft]
  have h₁ : b = a + coboundary φ ↔
      ∀ X Y Z, component b X Y Z = component a X Y Z + component (coboundary φ) X Y Z :=
    ⟨fun h X Y Z => by rw [h]; rfl, fun h => NatTrans.ext (funext fun P => h P.1 P.2.1 P.2.2)⟩
  rw [h₁]
  refine forall₃_congr fun X Y Z => ?_
  rw [component_coboundary, ← sub_eq_zero, eq_comm (b := _ + _ + _), ← sub_eq_zero (b := _ + _ + _)]
  exact Eq.congr (by abel) rfl

/-- The linear term of the associator of a formal deformation is a cocycle. -/
theorem exists_isCocycle_assoc_one (D : FormalDeformation C) :
    ∃ a : leftAssocTensor C ⟶ rightAssocTensor C, IsCocycle a ∧
      ∀ X Y Z : C, component a X Y Z = (D.assoc X Y Z).hom 1 := by
  refine ⟨{ app := fun P => (D.assoc P.1 P.2.1 P.2.2).hom 1, naturality := ?_ }, ?_,
    fun _ _ _ => rfl⟩
  · rintro ⟨X, Y, Z⟩ ⟨X', Y', Z'⟩ ⟨f, g, h⟩
    have := congrFun (D.assoc_naturality f g h) 1
    rwa [FormalExt.const_comp_apply, FormalExt.comp_const_apply] at this
  · rw [isCocycle_iff_pentagon]
    intro W X Y Z
    have h := D.pentagon W X Y Z
    rw [agreeToFirstOrder_iff]
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [FormalExt.comp_apply_one, FormalExt.comp_apply_zero] at h0 h1 ⊢
    simpa [linearSeries, FormalExt.whiskerRight, FormalExt.whiskerLeft, D.assoc_zero] using
      And.intro h0 h1

/-- The linear terms of the associators of two equivalent formal deformations differ by a
coboundary. -/
theorem exists_coboundary_of_isEquivalent {D D' : FormalDeformation C} (h : D.IsEquivalent D') :
    ∃ φ : tensor C ⟶ tensor C, ∀ X Y Z : C,
      (D.assoc X Y Z).hom 1 = (D'.assoc X Y Z).hom 1 + component (coboundary φ) X Y Z := by
  obtain ⟨μ, -, hμ, -, hnat, hassoc, -, -⟩ := h
  refine ⟨{ app := fun P => (μ P.1 P.2).hom 1, naturality := ?_ }, fun X Y Z => ?_⟩
  · rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩
    have := congrFun (hnat f g) 1
    rwa [FormalExt.const_comp_apply, FormalExt.comp_const_apply] at this
  · have h := congrFun (hassoc X Y Z) 1
    simp only [FormalExt.comp_apply_one, FormalExt.comp_apply_zero] at h
    simp only [FormalExt.whiskerRight, FormalExt.whiskerLeft, hμ, D.assoc_zero, D'.assoc_zero,
      MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id] at h
    rw [add_assoc, ← eq_sub_iff_add_eq, Preadditive.comp_add] at h
    rw [component_coboundary, h]
    abel

end General

section GradedPoints

open GradedPt

variable {k : Type w} [CommRing k] {G : Type u} [Monoid G]

/-- The natural transformation with the scalars `c x y z`, on the category of one-dimensional
spaces graded by a monoid `G`. -/
def ofFun (c : G → G → G → k) :
    leftAssocTensor (GradedPt k (MonoidHom.id G)) ⟶
      rightAssocTensor (GradedPt k (MonoidHom.id G)) where
  app P := scalarHom (congrArg degree (mulObj_assoc P.1 P.2.1 P.2.2)) (c P.1 P.2.1 P.2.2)
  naturality := by
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨f, g, h⟩
    apply hom_ext
    change val f * val g * val h * c x' y' z' = c x y z * (val f * (val g * val h))
    by_cases hx : x = x'
    · by_cases hy : y = y'
      · by_cases hz : z = z'
        · subst hx hy hz
          ring
        · simp [val_eq_zero h hz]
      · simp [val_eq_zero g hy]
    · simp [val_eq_zero f hx]

/-- The scalars of a natural transformation determine it. -/
theorem ofFun_val (a : leftAssocTensor (GradedPt k (MonoidHom.id G)) ⟶
    rightAssocTensor (GradedPt k (MonoidHom.id G))) :
    ofFun (G := G) (fun x y z => val (component a x y z)) = a := rfl

/-- On the category of one-dimensional spaces graded by `G` a cocycle is a 3-cocycle of the monoid
`G` with coefficients in `k`. -/
theorem isCocycle_ofFun_iff (c : G → G → G → k) :
    IsCocycle (ofFun c) ↔
      ∀ w x y z : G, c w x y + c w (x * y) z + c x y z = c (w * x) y z + c w x (y * z) := by
  have h₁ (w x y z : GradedPt k (MonoidHom.id G)) :
      component (ofFun c) w x y ▷ z ≫ (α_ w (x ⊗ y) z).hom ≫ w ◁ (α_ x y z).hom +
            (α_ w x y).hom ▷ z ≫ component (ofFun c) w (x ⊗ y) z ≫ w ◁ (α_ x y z).hom +
          (α_ w x y).hom ▷ z ≫ (α_ w (x ⊗ y) z).hom ≫ w ◁ component (ofFun c) x y z =
        component (ofFun c) (w ⊗ x) y z ≫ (α_ w x (y ⊗ z)).hom +
          (α_ (w ⊗ x) y z).hom ≫ component (ofFun c) w x (y ⊗ z) ↔
      c w x y + c w (mulObj x y) z + c x y z = c (mulObj w x) y z + c w x (mulObj y z) := by
    constructor
    · intro h
      have := congrArg val h
      simp only [val_add, val_comp, val_whiskerLeft, val_whiskerRight, val_associator_hom, one_mul,
        mul_one] at this
      exact this
    · intro h
      apply hom_ext
      simp only [val_add, val_comp, val_whiskerLeft, val_whiskerRight, val_associator_hom, one_mul,
        mul_one]
      exact h
  exact forall₄_congr h₁

/-- On the category of one-dimensional spaces graded by `G` the coboundary is the coboundary of the
functions of two elements of `G`. -/
theorem val_component_coboundary
    (φ : tensor (GradedPt k (MonoidHom.id G)) ⟶ tensor (GradedPt k (MonoidHom.id G)))
    (x y z : GradedPt k (MonoidHom.id G)) :
    val (component (coboundary φ) x y z) =
      val (tensorComponent φ y z) - val (tensorComponent φ (x ⊗ y) z) +
        val (tensorComponent φ x (y ⊗ z)) - val (tensorComponent φ x y) := by
  have hsub {x y : GradedPt k (MonoidHom.id G)} (f g : x ⟶ y) : val (f - g) = val f - val g := by
    rw [sub_eq_add_neg, val_add, val_neg, sub_eq_add_neg]
  rw [component_coboundary, hsub, val_add, hsub, val_comp, val_comp, val_comp, val_comp,
    val_associator_hom, val_whiskerLeft, val_whiskerRight]
  ring

/-- On the category with one simple object, the one-dimensional space, the only cocycle is zero. -/
theorem eq_zero_of_isCocycle_point
    (a : leftAssocTensor (GradedPt ℚ (MonoidHom.id Unit)) ⟶
      rightAssocTensor (GradedPt ℚ (MonoidHom.id Unit))) (ha : IsCocycle a) : a = 0 := by
  rw [← ofFun_val a] at ha
  rw [isCocycle_ofFun_iff] at ha
  have h : val (component a () () ()) = 0 := by linear_combination ha () () () ()
  exact NatTrans.ext (funext fun _ => hom_ext h)

/-- On one-dimensional spaces graded by `ℤ³` the function `x₁ y₂ z₃` is a cocycle that is not a
coboundary. -/
theorem exists_isCocycle_ne_coboundary :
    ∃ a : leftAssocTensor (GradedPt ℚ (MonoidHom.id (Multiplicative (Fin 3 → ℤ)))) ⟶
        rightAssocTensor (GradedPt ℚ (MonoidHom.id (Multiplicative (Fin 3 → ℤ)))),
      IsCocycle a ∧ ∀ φ, a ≠ coboundary φ := by
  refine ⟨ofFun fun x y z => (x.toAdd 0 * y.toAdd 1 * z.toAdd 2 : ℤ), ?_, fun φ h => ?_⟩
  · rw [isCocycle_ofFun_iff]
    intro w x y z
    simp only [toAdd_mul, Pi.add_apply]
    push_cast
    ring
  · let F (x y : Multiplicative (Fin 3 → ℤ)) : ℚ :=
      val (tensorComponent φ (show GradedPt ℚ (MonoidHom.id _) from x) y)
    have hF (x y z : Multiplicative (Fin 3 → ℤ)) :
        ((x.toAdd 0 * y.toAdd 1 * z.toAdd 2 : ℤ) : ℚ) =
          F y z - F (x * y) z + F x (y * z) - F x y := by
      have := val_component_coboundary φ x y z
      rwa [← h] at this
    let e (i : Fin 3) : Multiplicative (Fin 3 → ℤ) := .ofAdd (Pi.single i 1)
    have h₁ := hF (e 0) (e 1) (e 2)
    have h₂ := hF (e 1) (e 2) (e 0)
    have h₃ := hF (e 2) (e 0) (e 1)
    have h₄ := hF (e 1) (e 0) (e 2)
    have h₅ := hF (e 0) (e 2) (e 1)
    have h₆ := hF (e 2) (e 1) (e 0)
    rw [mul_comm (e 2) (e 0)] at h₂ h₃
    rw [mul_comm (e 1) (e 0)] at h₄ h₆
    rw [mul_comm (e 2) (e 1)] at h₅ h₆
    simp [e] at h₁ h₂ h₃ h₄ h₅ h₆
    linarith

end GradedPoints

section DavydovYetter

open DavydovYetterCohomology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)` as an endomorphism of `X ⊗ (Y ⊗ (Z ⊗ 𝟙))`. -/
def toEnd {X Y Z : C} (t : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) :
    X ⊗ (Y ⊗ (Z ⊗ 𝟙_ C)) ⟶ X ⊗ (Y ⊗ (Z ⊗ 𝟙_ C)) :=
  X ◁ Y ◁ (ρ_ Z).hom ≫ (α_ X Y Z).inv ≫ t ≫ X ◁ Y ◁ (ρ_ Z).inv

/-- A natural transformation between the two triple tensor products as a family of endomorphisms. -/
def toFamily (a : leftAssocTensor C ⟶ rightAssocTensor C) : Family (𝟭 C) 3 :=
  fun X => toEnd (component a (X 0) (X 1) (X 2))

/-- An endomorphism of `X ⊗ Y` as an endomorphism of `X ⊗ (Y ⊗ 𝟙)`. -/
def toEndTwo {X Y : C} (t : X ⊗ Y ⟶ X ⊗ Y) : X ⊗ (Y ⊗ 𝟙_ C) ⟶ X ⊗ (Y ⊗ 𝟙_ C) :=
  X ◁ (ρ_ Y).hom ≫ t ≫ X ◁ (ρ_ Y).inv

/-- A natural endomorphism of the tensor product as a family of endomorphisms. -/
def toFamilyTwo (φ : tensor C ⟶ tensor C) : Family (𝟭 C) 2 :=
  fun X => toEndTwo (tensorComponent φ (X 0) (X 1))

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The alternating sum of the faces of a natural transformation `a`, as an endomorphism. -/
def alternatingSum (a : leftAssocTensor C ⟶ rightAssocTensor C) (A B D E : C) :
    A ⊗ (B ⊗ (D ⊗ (E ⊗ 𝟙_ C))) ⟶ A ⊗ (B ⊗ (D ⊗ (E ⊗ 𝟙_ C))) :=
  A ◁ toEnd (component a B D E) -
    (α_ A B (D ⊗ E ⊗ 𝟙_ C)).inv ≫ toEnd (component a (A ⊗ B) D E) ≫ (α_ A B _).hom +
    A ◁ (α_ B D (E ⊗ 𝟙_ C)).inv ≫ toEnd (component a A (B ⊗ D) E) ≫ A ◁ (α_ B D _).hom -
    A ◁ B ◁ (α_ D E (𝟙_ C)).inv ≫ toEnd (component a A B (D ⊗ E)) ≫ A ◁ B ◁ (α_ D E _).hom +
    (A ◁ (B ◁ (D ◁ ((ρ_ E).hom ≫ (λ_ E).inv) ≫ (α_ D (𝟙_ C) E).inv) ≫
        (α_ B (D ⊗ 𝟙_ C) E).inv) ≫ (α_ A (B ⊗ D ⊗ 𝟙_ C) E).inv) ≫
      toEnd (component a A B D) ▷ E ≫
        ((α_ A (B ⊗ D ⊗ 𝟙_ C) E).hom ≫ A ◁ ((α_ B (D ⊗ 𝟙_ C) E).hom ≫
          B ◁ ((α_ D (𝟙_ C) E).hom ≫ D ◁ ((λ_ E).hom ≫ (ρ_ E).inv))))

/-- The Davydov-Yetter differential of the family of a natural transformation `a`. -/
theorem differential_toFamily (a : leftAssocTensor C ⟶ rightAssocTensor C) (X : Fin 4 → C) :
    differential k (𝟭 C) 3 (toFamily a) X = alternatingSum a (X 0) (X 1) (X 2) (X 3) := by
  have h1 : mergeFace k (𝟭 C) 2 0 (toFamily a) X =
      (α_ (X 0) (X 1) (X 2 ⊗ X 3 ⊗ 𝟙_ C)).inv ≫ toEnd (component a (X 0 ⊗ X 1) (X 2) (X 3)) ≫
        (α_ _ _ _).hom := by
    change ((α_ (X 0) (X 1) (X 2 ⊗ X 3 ⊗ 𝟙_ C)).inv ≫ 𝟙 (X 0 ⊗ X 1) ▷ _) ≫
      toEnd (component a (X 0 ⊗ X 1) (X 2) (X 3)) ≫ (𝟙 (X 0 ⊗ X 1) ▷ _ ≫ (α_ _ _ _).hom) = _
    simp
  have h2 : mergeFace k (𝟭 C) 2 1 (toFamily a) X =
      X 0 ◁ (α_ (X 1) (X 2) (X 3 ⊗ 𝟙_ C)).inv ≫ toEnd (component a (X 0) (X 1 ⊗ X 2) (X 3)) ≫
        X 0 ◁ (α_ _ _ _).hom := by
    change X 0 ◁ ((α_ (X 1) (X 2) (X 3 ⊗ 𝟙_ C)).inv ≫ 𝟙 (X 1 ⊗ X 2) ▷ _) ≫
      toEnd (component a (X 0) (X 1 ⊗ X 2) (X 3)) ≫
        X 0 ◁ (𝟙 (X 1 ⊗ X 2) ▷ _ ≫ (α_ _ _ _).hom) = _
    simp
  have h3 : mergeFace k (𝟭 C) 2 2 (toFamily a) X =
      X 0 ◁ X 1 ◁ (α_ (X 2) (X 3) (𝟙_ C)).inv ≫ toEnd (component a (X 0) (X 1) (X 2 ⊗ X 3)) ≫
        X 0 ◁ X 1 ◁ (α_ _ _ _).hom := by
    change X 0 ◁ X 1 ◁ ((α_ (X 2) (X 3) (𝟙_ C)).inv ≫ 𝟙 (X 2 ⊗ X 3) ▷ _) ≫
      toEnd (component a (X 0) (X 1) (X 2 ⊗ X 3)) ≫
        X 0 ◁ X 1 ◁ (𝟙 (X 2 ⊗ X 3) ▷ _ ≫ (α_ _ _ _).hom) = _
    simp
  have h : differential k (𝟭 C) 3 = consFace k (𝟭 C) 3 +
        ∑ i : Fin 3, (-1 : k) ^ (i.val + 1) • mergeFace k (𝟭 C) 2 i +
        (-1 : k) ^ 4 • snocFace k (𝟭 C) 3 := rfl
  rw [h, Fin.sum_univ_three]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply]
  rw [h1, h2, h3]
  have c0 : (-1 : k) ^ ((0 : Fin 3).val + 1) = -1 := by simp
  have c1 : (-1 : k) ^ ((1 : Fin 3).val + 1) = 1 := by simp
  have c2 : (-1 : k) ^ ((2 : Fin 3).val + 1) = -1 := by simp [pow_succ]
  have c3 : (-1 : k) ^ 4 = 1 := by simp [pow_succ]
  rw [c0, c1, c2, c3]
  have key {M : Type v} [AddCommGroup M] [Module k M] (p q r s t : M) :
      p + ((-1 : k) • q + (1 : k) • r + (-1 : k) • s) + (1 : k) • t = p - q + r - s + t := by
    simp only [neg_smul, one_smul]
    abel
  exact key _ _ _ _ _

omit [MonoidalPreadditive C] in
theorem conj_alternatingSum (a : leftAssocTensor C ⟶ rightAssocTensor C) (A B D E : C) :
    ((α_ (A ⊗ B) D E).hom ≫ (α_ A B (D ⊗ E)).hom ≫ A ◁ B ◁ D ◁ (ρ_ E).inv) ≫
      alternatingSum a A B D E ≫ A ◁ B ◁ D ◁ (ρ_ E).hom =
    component a A B D ▷ E ≫ (α_ A (B ⊗ D) E).hom ≫ A ◁ (α_ B D E).hom +
          (α_ A B D).hom ▷ E ≫ component a A (B ⊗ D) E ≫ A ◁ (α_ B D E).hom +
        (α_ A B D).hom ▷ E ≫ (α_ A (B ⊗ D) E).hom ≫ A ◁ component a B D E -
      (component a (A ⊗ B) D E ≫ (α_ A B (D ⊗ E)).hom +
        (α_ (A ⊗ B) D E).hom ≫ component a A B (D ⊗ E)) := by
  rw [alternatingSum]
  simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.add_comp,
    Preadditive.sub_comp]
  have e0 : ((α_ (A ⊗ B) D E).hom ≫ (α_ A B (D ⊗ E)).hom ≫ A ◁ B ◁ D ◁ (ρ_ E).inv) ≫
      A ◁ toEnd (component a B D E) ≫ A ◁ B ◁ D ◁ (ρ_ E).hom =
      (α_ A B D).hom ▷ E ≫ (α_ A (B ⊗ D) E).hom ≫ A ◁ component a B D E := by
    simp only [toEnd]
    monoidal
  have e1 : ((α_ (A ⊗ B) D E).hom ≫ (α_ A B (D ⊗ E)).hom ≫ A ◁ B ◁ D ◁ (ρ_ E).inv) ≫
      ((α_ A B (D ⊗ E ⊗ 𝟙_ C)).inv ≫ toEnd (component a (A ⊗ B) D E) ≫ (α_ A B _).hom) ≫
        A ◁ B ◁ D ◁ (ρ_ E).hom = component a (A ⊗ B) D E ≫ (α_ A B (D ⊗ E)).hom := by
    simp only [toEnd]
    monoidal
  have e2 : ((α_ (A ⊗ B) D E).hom ≫ (α_ A B (D ⊗ E)).hom ≫ A ◁ B ◁ D ◁ (ρ_ E).inv) ≫
      (A ◁ (α_ B D (E ⊗ 𝟙_ C)).inv ≫ toEnd (component a A (B ⊗ D) E) ≫ A ◁ (α_ B D _).hom) ≫
        A ◁ B ◁ D ◁ (ρ_ E).hom =
      (α_ A B D).hom ▷ E ≫ component a A (B ⊗ D) E ≫ A ◁ (α_ B D E).hom := by
    simp only [toEnd]
    monoidal
  have e3 : ((α_ (A ⊗ B) D E).hom ≫ (α_ A B (D ⊗ E)).hom ≫ A ◁ B ◁ D ◁ (ρ_ E).inv) ≫
      (A ◁ B ◁ (α_ D E (𝟙_ C)).inv ≫ toEnd (component a A B (D ⊗ E)) ≫ A ◁ B ◁ (α_ D E _).hom) ≫
        A ◁ B ◁ D ◁ (ρ_ E).hom = (α_ (A ⊗ B) D E).hom ≫ component a A B (D ⊗ E) := by
    simp only [toEnd]
    monoidal
  have e4 : ((α_ (A ⊗ B) D E).hom ≫ (α_ A B (D ⊗ E)).hom ≫ A ◁ B ◁ D ◁ (ρ_ E).inv) ≫
      ((A ◁ (B ◁ (D ◁ ((ρ_ E).hom ≫ (λ_ E).inv) ≫ (α_ D (𝟙_ C) E).inv) ≫
        (α_ B (D ⊗ 𝟙_ C) E).inv) ≫ (α_ A (B ⊗ D ⊗ 𝟙_ C) E).inv) ≫
      toEnd (component a A B D) ▷ E ≫
        ((α_ A (B ⊗ D ⊗ 𝟙_ C) E).hom ≫ A ◁ ((α_ B (D ⊗ 𝟙_ C) E).hom ≫
          B ◁ ((α_ D (𝟙_ C) E).hom ≫ D ◁ ((λ_ E).hom ≫ (ρ_ E).inv))))) ≫
        A ◁ B ◁ D ◁ (ρ_ E).hom =
      component a A B D ▷ E ≫ (α_ A (B ⊗ D) E).hom ≫ A ◁ (α_ B D E).hom := by
    simp only [toEnd]
    monoidal
  rw [e0, e1, e2, e3, e4]
  abel

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem toFamily_mem_cochains (a : leftAssocTensor C ⟶ rightAssocTensor C) :
    toFamily a ∈ cochains k (𝟭 C) 3 := by
  intro X Y f
  have h : ((f 0 ⊗ₘ f 1) ⊗ₘ f 2) ≫ component a (Y 0) (Y 1) (Y 2) =
      component a (X 0) (X 1) (X 2) ≫ (f 0 ⊗ₘ f 1 ⊗ₘ f 2) :=
    a.naturality (X := (X 0, X 1, X 2)) (Y := (Y 0, Y 1, Y 2)) (f 0, f 1, f 2)
  change toEnd (component a (X 0) (X 1) (X 2)) ≫ (f 0 ⊗ₘ f 1 ⊗ₘ f 2 ⊗ₘ 𝟙 (𝟙_ C)) =
    (f 0 ⊗ₘ f 1 ⊗ₘ f 2 ⊗ₘ 𝟙 (𝟙_ C)) ≫ toEnd (component a (Y 0) (Y 1) (Y 2))
  have hρ : (f 0 ⊗ₘ f 1 ⊗ₘ f 2 ⊗ₘ 𝟙 (𝟙_ C)) = X 0 ◁ X 1 ◁ (ρ_ (X 2)).hom ≫
      (f 0 ⊗ₘ f 1 ⊗ₘ f 2) ≫ Y 0 ◁ Y 1 ◁ (ρ_ (Y 2)).inv := by
    simp only [tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom, tensorHom_id,
      whiskerRight_id]
  rw [hρ]
  simp only [toEnd, Category.assoc]
  simp [← reassoc_of% h]

/-- The cocycles are the cocycles of degree three of the Davydov-Yetter complex. -/
theorem toFamily_mem_cocycles_iff (a : leftAssocTensor C ⟶ rightAssocTensor C) :
    toFamily a ∈ cocycles k (𝟭 C) 3 ↔ IsCocycle a := by
  have h : toFamily a ∈ cocycles k (𝟭 C) 3 ↔ ∀ A B D E : C, alternatingSum a A B D E = 0 :=
    ⟨fun h A B D E => (differential_toFamily k a ![A, B, D, E]).symm.trans (congrFun h.2 _),
      fun h => ⟨toFamily_mem_cochains k a, funext fun X => (differential_toFamily k a X).trans
        (h (X 0) (X 1) (X 2) (X 3))⟩⟩
  rw [h]
  refine forall₄_congr fun A B D E => ?_
  rw [← sub_eq_zero (b := component a (A ⊗ B) D E ≫ _ + _), ← conj_alternatingSum]
  simp

omit [MonoidalLinear k C] in
theorem toEnd_coboundary (φ : tensor C ⟶ tensor C) (A B D : C) :
    toEnd (component (coboundary φ) A B D) =
      A ◁ toEndTwo (tensorComponent φ B D) -
        (α_ A B (D ⊗ 𝟙_ C)).inv ≫ toEndTwo (tensorComponent φ (A ⊗ B) D) ≫ (α_ _ _ _).hom +
        A ◁ (α_ B D (𝟙_ C)).inv ≫ toEndTwo (tensorComponent φ A (B ⊗ D)) ≫ A ◁ (α_ _ _ _).hom -
        (A ◁ (B ◁ ((ρ_ D).hom ≫ (λ_ D).inv) ≫ (α_ B (𝟙_ C) D).inv) ≫
            (α_ A (B ⊗ 𝟙_ C) D).inv) ≫
          toEndTwo (tensorComponent φ A B) ▷ D ≫
            ((α_ A (B ⊗ 𝟙_ C) D).hom ≫ A ◁ ((α_ B (𝟙_ C) D).hom ≫
              B ◁ ((λ_ D).hom ≫ (ρ_ D).inv))) := by
  have e0 : A ◁ toEndTwo (tensorComponent φ B D) =
      toEnd ((α_ A B D).hom ≫ A ◁ tensorComponent φ B D) := by
    simp only [toEnd, toEndTwo]
    monoidal
  have e1 : (α_ A B (D ⊗ 𝟙_ C)).inv ≫ toEndTwo (tensorComponent φ (A ⊗ B) D) ≫ (α_ _ _ _).hom =
      toEnd (tensorComponent φ (A ⊗ B) D ≫ (α_ A B D).hom) := by
    simp only [toEnd, toEndTwo]
    monoidal
  have e2 : A ◁ (α_ B D (𝟙_ C)).inv ≫ toEndTwo (tensorComponent φ A (B ⊗ D)) ≫ A ◁ (α_ _ _ _).hom =
      toEnd ((α_ A B D).hom ≫ tensorComponent φ A (B ⊗ D)) := by
    simp only [toEnd, toEndTwo]
    monoidal
  have e3 : (A ◁ (B ◁ ((ρ_ D).hom ≫ (λ_ D).inv) ≫ (α_ B (𝟙_ C) D).inv) ≫
        (α_ A (B ⊗ 𝟙_ C) D).inv) ≫ toEndTwo (tensorComponent φ A B) ▷ D ≫
          ((α_ A (B ⊗ 𝟙_ C) D).hom ≫ A ◁ ((α_ B (𝟙_ C) D).hom ≫ B ◁ ((λ_ D).hom ≫ (ρ_ D).inv))) =
      toEnd (tensorComponent φ A B ▷ D ≫ (α_ A B D).hom) := by
    simp only [toEnd, toEndTwo]
    monoidal
  rw [e0, e1, e2, e3]
  simp only [toEnd, component, coboundary, Preadditive.comp_add, Preadditive.comp_sub,
    Preadditive.add_comp, Preadditive.sub_comp]

/-- The coboundary is the differential of degree two of the Davydov-Yetter complex. -/
theorem toFamily_coboundary (φ : tensor C ⟶ tensor C) :
    toFamily (coboundary φ) = differential k (𝟭 C) 2 (toFamilyTwo φ) := by
  funext X
  have h1 : mergeFace k (𝟭 C) 1 0 (toFamilyTwo φ) X =
      (α_ (X 0) (X 1) (X 2 ⊗ 𝟙_ C)).inv ≫ toEndTwo (tensorComponent φ (X 0 ⊗ X 1) (X 2)) ≫
        (α_ _ _ _).hom := by
    change ((α_ (X 0) (X 1) (X 2 ⊗ 𝟙_ C)).inv ≫ 𝟙 (X 0 ⊗ X 1) ▷ _) ≫
      toEndTwo (tensorComponent φ (X 0 ⊗ X 1) (X 2)) ≫
        (𝟙 (X 0 ⊗ X 1) ▷ _ ≫ (α_ _ _ _).hom) = _
    simp
  have h2 : mergeFace k (𝟭 C) 1 1 (toFamilyTwo φ) X =
      X 0 ◁ (α_ (X 1) (X 2) (𝟙_ C)).inv ≫ toEndTwo (tensorComponent φ (X 0) (X 1 ⊗ X 2)) ≫
        X 0 ◁ (α_ _ _ _).hom := by
    change X 0 ◁ ((α_ (X 1) (X 2) (𝟙_ C)).inv ≫ 𝟙 (X 1 ⊗ X 2) ▷ _) ≫
      toEndTwo (tensorComponent φ (X 0) (X 1 ⊗ X 2)) ≫
        X 0 ◁ (𝟙 (X 1 ⊗ X 2) ▷ _ ≫ (α_ _ _ _).hom) = _
    simp
  have h : differential k (𝟭 C) 2 = consFace k (𝟭 C) 2 +
        ∑ i : Fin 2, (-1 : k) ^ (i.val + 1) • mergeFace k (𝟭 C) 1 i +
        (-1 : k) ^ 3 • snocFace k (𝟭 C) 2 := rfl
  rw [h, Fin.sum_univ_two]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply]
  rw [h1, h2]
  have c0 : (-1 : k) ^ ((0 : Fin 2).val + 1) = -1 := by simp
  have c1 : (-1 : k) ^ ((1 : Fin 2).val + 1) = 1 := by simp
  have c2 : (-1 : k) ^ 3 = -1 := by simp [pow_succ]
  rw [c0, c1, c2]
  have key {M : Type v} [AddCommGroup M] [Module k M] (p q r s : M) :
      p + ((-1 : k) • q + (1 : k) • r) + (-1 : k) • s = p - q + r - s := by
    simp only [neg_smul, one_smul]
    abel
  exact (toEnd_coboundary φ (X 0) (X 1) (X 2)).trans (key _ _ _ _).symm

end DavydovYetter

end Published3.AssociatorDeformation.Sanity
