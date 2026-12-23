/-
Tests for `C`-balanced functors.
-/
import Canon.Lemmas.CategoryTheory.BraidedGradedLines
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.Vec
import Canon.TensorCat.BalancedCategory
import Canon.TensorCat.CBalancedFunctor
import Mathlib.CategoryTheory.Products.Associator

namespace TensorCat.CBalancedFunctorSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction Prod ZeroObject

universe w v u

section composites

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u} [Category.{v} M]
variable {N : Type u} [Category.{v} N] {L : Type u} [Category.{v} L]

/-- The first of the two functors on `M × C × N` is the composite `F ∘ (⊗_M × id_N)` of the
source: the right action `M × C ⥤ M` on the first two variables, then `F`. -/
theorem actFirst_eq_comp [MonoidalRightAction C M] (F : M × N ⥤ L) :
    CBalancedFunctor.actFirst C F =
      (Functor.uncurry.obj (MonoidalRightAction.curriedAction C M).flip).prod (𝟭 N) ⋙ F := by
  have key : ∀ {A B : L} (p : A = A) (q : B = B) (t : A ⟶ B), t = eqToHom p ≫ t ≫ eqToHom q := by
    intros
    simp
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  rintro ⟨⟨m, c⟩, n⟩ ⟨⟨m', c'⟩, n'⟩ ⟨⟨f, g⟩, h⟩
  refine Eq.trans ?_ (key rfl rfl _)
  change F.map ((f ⊙ᵣₘ g) ×ₘ h) = F.map ((f ⊵ᵣ c ≫ m' ⊴ᵣ g) ×ₘ h)
  rw [MonoidalRightAction.actionHom_def]

/-- The second of the two functors on `M × C × N` is the composite `F ∘ (id_M × ⊗_N)` of the
source: the left action `C × N ⥤ N` on the last two variables, then `F`. -/
theorem actSecond_eq_comp [MonoidalLeftAction C N] (F : M × N ⥤ L) :
    CBalancedFunctor.actSecond C F =
      (prod.associativity M C N).functor ⋙
        (𝟭 M).prod (Functor.uncurry.obj (MonoidalLeftAction.curriedAction C N)) ⋙ F := by
  have key : ∀ {A B : L} (p : A = A) (q : B = B) (t : A ⟶ B), t = eqToHom p ≫ t ≫ eqToHom q := by
    intros
    simp
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  rintro ⟨⟨m, c⟩, n⟩ ⟨⟨m', c'⟩, n'⟩ ⟨⟨f, g⟩, h⟩
  refine Eq.trans ?_ (key rfl rfl _)
  change F.map (f ×ₘ (g ⊙ₗₘ h)) = F.map (f ×ₘ (g ⊵ₗ n ≫ c' ⊴ₗ h))
  rw [MonoidalLeftAction.actionHom_def]

end composites

section curried

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The balancing is natural in the three variables at once. -/
theorem balancing_naturality (B : CBalancedFunctor k C M N L) {m m' : M} {c c' : C} {n n' : N}
    (f : m ⟶ m') (g : c ⟶ c') (h : n ⟶ n') :
    B.functor.map ((f ⊙ᵣₘ g) ×ₘ h) ≫ B.balancing.hom.app ((m', c'), n') =
      B.balancing.hom.app ((m, c), n) ≫ B.functor.map (f ×ₘ (g ⊙ₗₘ h)) :=
  B.balancing.hom.naturality (X := ((m, c), n)) (Y := ((m', c'), n')) ((f ×ₘ g) ×ₘ h)

/-- A `C`-balanced functor gives a balanced functor in the curried form
`TensorCat.BalancedFunctor`: the functor of two variables is `m ↦ n ↦ F (m, n)` and the balancing
isomorphisms are the components of `α`. -/
def toBalancedFunctor (B : CBalancedFunctor k C M N L) : BalancedFunctor k C M N L where
  functor := Functor.curry.obj B.functor
  isRightExactBilinear := B.isRightExactBilinear
  balancing m c n := B.balancing.app ((m, c), n)
  balancing_naturality {m m' c c' n n'} f g h := by
    have h1 := balancing_naturality B f g h
    have s1 : B.functor.map ((f ⊙ᵣₘ g) ×ₘ 𝟙 n) ≫ B.functor.map (𝟙 (m' ⊙ᵣ c') ×ₘ h) =
        B.functor.map ((f ⊙ᵣₘ g) ×ₘ h) := by
      rw [← B.functor.map_comp]
      simp
    have s2 : B.functor.map (f ×ₘ 𝟙 (c ⊙ₗ n)) ≫ B.functor.map (𝟙 m' ×ₘ (g ⊙ₗₘ h)) =
        B.functor.map (f ×ₘ (g ⊙ₗₘ h)) := by
      rw [← B.functor.map_comp]
      simp
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ B.balancing.hom.app ((m', c'), n')) s1).trans
        (h1.trans (congrArg (fun t => B.balancing.hom.app ((m, c), n) ≫ t) s2.symm)))
  pentagon m c c' n := B.pentagon m c c' n
  triangle m n := B.triangle m n

/-- The curried form of a `C`-balanced functor has the same values and the same balancing
isomorphisms. -/
theorem toBalancedFunctor_obj_balancing (B : CBalancedFunctor k C M N L) (m : M) (c : C)
    (n : N) :
    ((toBalancedFunctor B).functor.obj m).obj n = B.functor.obj (m, n) ∧
      ((toBalancedFunctor B).balancing m c n).hom = B.balancing.hom.app ((m, c), n) :=
  ⟨rfl, rfl⟩

/-- Conversely a balanced functor in the curried form `TensorCat.BalancedFunctor` gives a
`C`-balanced functor on the product category, `F (m, n) = F_m n`, whose natural isomorphism `α`
has the balancing isomorphisms as components. -/
def ofBalancedFunctor (B : BalancedFunctor k C M N L) : CBalancedFunctor k C M N L where
  functor := Functor.uncurry.obj B.functor
  isRightExactBilinear := by
    rw [Functor.curry_obj_uncurry_obj]
    exact B.isRightExactBilinear
  balancing := NatIso.ofComponents (fun x => B.balancing x.1.1 x.1.2 x.2) (by
    rintro ⟨⟨m, c⟩, n⟩ ⟨⟨m', c'⟩, n'⟩ ⟨⟨f, g⟩, h⟩
    change ((B.functor.map (f ⊙ᵣₘ g)).app n ≫ (B.functor.obj (m' ⊙ᵣ c')).map h) ≫
        (B.balancing m' c' n').hom =
      (B.balancing m c n).hom ≫ (B.functor.map f).app (c ⊙ₗ n) ≫
        (B.functor.obj m').map (g ⊙ₗₘ h)
    rw [Category.assoc]
    exact B.balancing_naturality f g h)
  pentagon m c c' n := by
    have h := B.pentagon m c c' n
    simpa using h
  triangle m n := by
    have h := B.triangle m n
    simpa using h

/-- The `C`-balanced functor of a balanced functor in curried form has the same values and the
same balancing isomorphisms. -/
theorem ofBalancedFunctor_obj_balancing (B : BalancedFunctor k C M N L) (m : M) (c : C)
    (n : N) :
    (ofBalancedFunctor B).functor.obj (m, n) = (B.functor.obj m).obj n ∧
      (ofBalancedFunctor B).balancing.hom.app ((m, c), n) = (B.balancing m c n).hom :=
  ⟨rfl, rfl⟩

/-- Going from the curried form to the product form and back returns the functor of two
variables and the balancing isomorphisms. -/
theorem toBalancedFunctor_ofBalancedFunctor (B : BalancedFunctor k C M N L) :
    (toBalancedFunctor (ofBalancedFunctor B)).functor = B.functor ∧
      ∀ (m : M) (c : C) (n : N),
        ((toBalancedFunctor (ofBalancedFunctor B)).balancing m c n).hom =
          (B.balancing m c n).hom :=
  ⟨Functor.curry_obj_uncurry_obj B.functor, fun _ _ _ => rfl⟩

/-- Going from the product form to the curried form and back returns the functor and the
components of the natural isomorphism `α`. -/
theorem ofBalancedFunctor_toBalancedFunctor (B : CBalancedFunctor k C M N L) :
    (ofBalancedFunctor (toBalancedFunctor B)).functor = B.functor ∧
      ∀ (m : M) (c : C) (n : N),
        (ofBalancedFunctor (toBalancedFunctor B)).balancing.hom.app ((m, c), n) =
          B.balancing.hom.app ((m, c), n) :=
  ⟨Functor.uncurry_obj_curry_obj B.functor, fun _ _ _ => rfl⟩

end curried

section properties

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The triangle fixes the balancing at the unit object: it is the unit constraint of the
right action followed by the inverse of the unit constraint of the left action. -/
theorem balancing_unit (B : CBalancedFunctor k C M N L) (m : M) (n : N) :
    B.balancing.hom.app ((m, 𝟙_ C), n) =
      B.functor.map ((ρᵣ m).hom ×ₘ 𝟙 n) ≫ B.functor.map (𝟙 m ×ₘ (λₗ n).inv) := by
  have e : (𝟙 m ×ₘ (λₗ n).hom) ≫ (𝟙 m ×ₘ (λₗ n).inv) = 𝟙 (m, 𝟙_ C ⊙ₗ n) := by simp
  rw [← B.triangle, Category.assoc, ← CategoryTheory.Functor.map_comp, e,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The pentagon gives the balancing at a tensor product from the balancings at the two
factors. -/
theorem balancing_tensor (B : CBalancedFunctor k C M N L) (m : M) (c c' : C) (n : N) :
    B.balancing.hom.app ((m, c ⊗ c'), n) =
      B.functor.map ((αᵣ m c c').hom ×ₘ 𝟙 n) ≫ B.balancing.hom.app ((m ⊙ᵣ c, c'), n) ≫
        B.balancing.hom.app ((m, c), c' ⊙ₗ n) ≫ B.functor.map (𝟙 m ×ₘ (αₗ c c' n).inv) := by
  have e : (𝟙 m ×ₘ (αₗ c c' n).hom) ≫ (𝟙 m ×ₘ (αₗ c c' n).inv) = 𝟙 (m, (c ⊗ c') ⊙ₗ n) := by simp
  have h := B.pentagon m c c' n
  calc B.balancing.hom.app ((m, c ⊗ c'), n)
      = (B.balancing.hom.app ((m, c ⊗ c'), n) ≫ B.functor.map (𝟙 m ×ₘ (αₗ c c' n).hom)) ≫
          B.functor.map (𝟙 m ×ₘ (αₗ c c' n).inv) := by
        rw [Category.assoc, ← CategoryTheory.Functor.map_comp, e, CategoryTheory.Functor.map_id,
          Category.comp_id]
    _ = _ := by rw [← h, Category.assoc, Category.assoc]

/-- A `C`-balanced functor is bilinear: it is additive and `k`-linear on morphisms in the
second variable. -/
theorem map_add_smul_right (B : CBalancedFunctor k C M N L) (m : M) {n n' : N} (a : k)
    (f g : n ⟶ n') :
    B.functor.map (𝟙 m ×ₘ (a • f + g)) =
      a • B.functor.map (𝟙 m ×ₘ f) + B.functor.map (𝟙 m ×ₘ g) := by
  have := (B.isRightExactBilinear.1 m).1
  have := (B.isRightExactBilinear.1 m).2.1
  have h := ((Functor.curry.obj B.functor).obj m).map_add (f := a • f) (g := g)
  rw [Functor.map_smul] at h
  exact h

/-- A `C`-balanced functor is bilinear: it is additive and `k`-linear on morphisms in the
first variable. -/
theorem map_add_smul_left (B : CBalancedFunctor k C M N L) {m m' : M} (a : k) (f g : m ⟶ m')
    (n : N) :
    B.functor.map ((a • f + g) ×ₘ 𝟙 n) =
      a • B.functor.map (f ×ₘ 𝟙 n) + B.functor.map (g ×ₘ 𝟙 n) := by
  have := (B.isRightExactBilinear.2 n).1
  have := (B.isRightExactBilinear.2 n).2.1
  have h := ((Functor.curry.obj B.functor).flip.obj n).map_add (f := a • f) (g := g)
  rw [Functor.map_smul] at h
  exact h

/-- A `C`-balanced functor is right exact in each variable: with either variable fixed it
preserves finite colimits. -/
theorem preservesFiniteColimits (B : CBalancedFunctor k C M N L) :
    (∀ m : M, PreservesFiniteColimits ((Functor.curry.obj B.functor).obj m)) ∧
      ∀ n : N, PreservesFiniteColimits ((Functor.curry.obj B.functor).flip.obj n) :=
  ⟨fun m => (B.isRightExactBilinear.1 m).2.2, fun n => (B.isRightExactBilinear.2 n).2.2⟩

/-- A `C`-balanced functor sends a pair whose second entry is a zero object to a zero
object. -/
theorem isZero_obj (B : CBalancedFunctor k C M N L) (m : M) {n : N} (hn : IsZero n) :
    IsZero (B.functor.obj (m, n)) :=
  have := (B.isRightExactBilinear.1 m).1
  ((Functor.curry.obj B.functor).obj m).map_isZero hn

end properties

section vect

/-- The example of the source: the tensor product of finite-dimensional vector spaces over
a field `k`, as a balanced functor for the action of the category of finite-dimensional
vector spaces on itself on both sides. -/
noncomputable def tensorVect (k : Type w) [Field k] :
    CBalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k)
      (FGModuleCat.{w} k) :=
  ofBalancedFunctor (BalancedFunctor.ofLeftAction k (FGModuleCat.{w} k) (FGModuleCat.{w} k)
    (isRightExactBilinear_curriedTensor_of_rigid k _ fgModuleCat_nonempty_rigidCategory))

/-- Over the rational numbers, the functor of `tensorVect` is the tensor product. -/
theorem tensorVect_obj (X Y : FGModuleCat.{0} ℚ) :
    (tensorVect ℚ).functor.obj (X, Y) = X ⊗ Y :=
  rfl

/-- Over the rational numbers, the balancing of `tensorVect` is the associator
`(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`. -/
theorem tensorVect_balancing (X Y Z : FGModuleCat.{0} ℚ) :
    (tensorVect ℚ).balancing.hom.app ((X, Y), Z) = (α_ X Y Z).hom :=
  rfl

/-- There is no balanced functor from pairs of finite-dimensional rational vector spaces to
the category of the nonzero ones: a balanced functor sends a pair with a zero entry to a zero
object. -/
theorem isEmpty_nonzero_target :
    IsEmpty (CBalancedFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
      (ObjectProperty.FullSubcategory fun V : FGModuleCat.{0} ℚ => ¬ IsZero V)) :=
  ⟨fun B => by
    have h := isZero_obj B 0 (isZero_zero (FGModuleCat.{0} ℚ))
    refine (B.functor.obj (0, 0)).property ?_
    rw [IsZero.iff_id_eq_zero] at h ⊢
    exact congrArg InducedCategory.Hom.hom h⟩

/-- A functor of two variables that is constant at the one-dimensional space is not the
functor of a balanced functor. -/
theorem not_exists_iso_unit :
    ¬ ∃ B : CBalancedFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
        (FGModuleCat.{0} ℚ),
      ∀ X Y : FGModuleCat.{0} ℚ, Nonempty (B.functor.obj (X, Y) ≅ 𝟙_ (FGModuleCat.{0} ℚ)) := by
  rintro ⟨B, h⟩
  obtain ⟨e⟩ := h 0 0
  have h0 := (isZero_obj B 0 (isZero_zero (FGModuleCat.{0} ℚ))).of_iso e.symm
  rw [fgModuleCat_isZero_iff_finrank] at h0
  have h1 : Module.finrank ℚ (𝟙_ (FGModuleCat.{0} ℚ)) = 1 := Module.finrank_self ℚ
  omega

end vect

section lines

open CategoryTheory.RibbonBalancedSanity

/-- On the `ℤ`-graded complex lines acting on themselves, every balancing of the tensor product
is multiplicative in the acting line: its scalar at `c ⊗ c'` is the product of its scalars at
`c'` and at `c`. So the associator rescaled by a weight of the middle degree is a balancing only
if the weight is multiplicative. -/
theorem balancing_lines_mul (B : CBalancedFunctor ℂ (Ln ℤ) (Ln ℤ) (Ln ℤ) (Ln ℤ))
    (hB : B.functor = Functor.uncurry.obj (curriedTensor (Ln ℤ))) (a c c' b : Ln ℤ) :
    v (B.balancing.hom.app ((a, c ⊗ c'), b)) =
      v (B.balancing.hom.app ((a ⊗ c, c'), b)) * v (B.balancing.hom.app ((a, c), c' ⊗ b)) := by
  have hmap : ∀ {x y : Ln ℤ × Ln ℤ} (f : x ⟶ y), v (B.functor.map f) = v f.1 * v f.2 := by
    rw [hB]
    intro x y f
    rfl
  have e1 : v (αᵣ a c c').hom = 1 := rfl
  have e2 : v (αₗ c c' b).inv = 1 := rfl
  have h := congrArg v (balancing_tensor B a c c' b)
  rw [v_comp, v_comp, v_comp, hmap, hmap] at h
  simpa [e1, e2] using h

end lines

end TensorCat.CBalancedFunctorSanity
