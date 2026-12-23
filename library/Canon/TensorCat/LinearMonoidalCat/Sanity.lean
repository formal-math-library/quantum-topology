import Canon.TensorCat.LinearMonoidalCat
import Canon.Lemmas.TensorCat.TwistedScalar
import Canon.TensorCat.VecG
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Tests for bundled linear monoidal categories

Vector spaces over a field, with the tensor product of vector spaces, are a linear monoidal
category, and so are the representations of a group, with the tensor product over the field,
and the category of a system of morphism spaces. So are the vector spaces graded by a group,
with the associator twisted by a 3-cocycle: this gives linear monoidal categories in which the
tensor product does not commute and the associator is not the identity. A category with only
the simple graded spaces as objects is one too, and it has no zero object. So are the linear
endofunctors of a linear category, with composition as the tensor product. In every linear
monoidal category composition and the tensor product of morphisms are bilinear, the associator
satisfies the pentagon identity, and a scalar acts on a morphism through the endomorphisms of the
unit object, from either side.

Vector spaces with their direct sum in place of the tensor product are none. The category `TensorCat.TwistedCat`, in which the scalars act on the endomorphisms of one of
the two objects through complex conjugation, has all the structure except the linearity of
the tensor product: no linear monoidal functor from a linear monoidal category reaches its
twisted object.
-/

namespace CategoryTheory

namespace LinearMonoidalCatSanity

open MonoidalCategory TensorCat

universe w v u

section General

variable {k : Type w} [Field k] (A : LinearMonoidalCat.{w, v, u} k)

/-- Composition in a linear monoidal category is bilinear. -/
theorem comp_bilinear {X Y Z : A} (r s : k) (f f' : X ⟶ Y) (g g' : Y ⟶ Z) :
    (r • f + f') ≫ g = r • (f ≫ g) + f' ≫ g ∧ f ≫ (s • g + g') = s • (f ≫ g) + f ≫ g' :=
  ⟨by rw [Preadditive.add_comp, Linear.smul_comp],
    by rw [Preadditive.comp_add, Linear.comp_smul]⟩

/-- Composition in a linear monoidal category is a bilinear map on the morphism spaces. -/
theorem exists_bilinear_comp (X Y Z : A) :
    ∃ B : (X ⟶ Y) →ₗ[k] (Y ⟶ Z) →ₗ[k] (X ⟶ Z), ∀ f g, B f g = f ≫ g :=
  ⟨Linear.comp X Y Z, fun _ _ => rfl⟩

/-- The tensor product of a linear monoidal category is bilinear on morphisms: for fixed
sources and targets it is a bilinear map on the morphism spaces. -/
theorem exists_bilinear_tensorHom (X₁ Y₁ X₂ Y₂ : A) :
    ∃ B : (X₁ ⟶ Y₁) →ₗ[k] (X₂ ⟶ Y₂) →ₗ[k] (X₁ ⊗ X₂ ⟶ Y₁ ⊗ Y₂), ∀ f g, B f g = f ⊗ₘ g :=
  ⟨LinearMap.mk₂ k (fun f g => f ⊗ₘ g)
      (fun f f' g => by
        rw [tensorHom_def, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
          ← tensorHom_def, ← tensorHom_def])
      (fun r f g => by
        rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← tensorHom_def])
      (fun f g g' => by
        rw [tensorHom_def, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add,
          ← tensorHom_def, ← tensorHom_def])
      (fun r f g => by
        rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← tensorHom_def]),
    fun _ _ => rfl⟩

/-- The associator of a linear monoidal category, from `(X ⊗ Y) ⊗ Z` to `X ⊗ (Y ⊗ Z)`,
satisfies the pentagon identity of Stasheff. -/
theorem associator_pentagon (W X Y Z : A) :
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom :=
  MonoidalCategory.pentagon W X Y Z

/-- Tensoring on the left with an object is linear. -/
theorem whiskerLeft_smul (r : k) (X : A) {Y Z : A} (f : Y ⟶ Z) : X ◁ (r • f) = r • (X ◁ f) :=
  MonoidalLinear.whiskerLeft_smul X r f

/-- Tensoring on the right with an object is linear. -/
theorem smul_whiskerRight (r : k) {Y Z : A} (f : Y ⟶ Z) (X : A) : (r • f) ▷ X = r • (f ▷ X) :=
  MonoidalLinear.smul_whiskerRight r f X

/-- The tensor product of morphisms in a linear monoidal category is bilinear. -/
theorem tensorHom_bilinear {X₁ Y₁ X₂ Y₂ : A} (r s : k) (f f' : X₁ ⟶ Y₁) (g g' : X₂ ⟶ Y₂) :
    (r • f + f') ⊗ₘ g = r • (f ⊗ₘ g) + f' ⊗ₘ g ∧
      f ⊗ₘ (s • g + g') = s • (f ⊗ₘ g) + f ⊗ₘ g' := by
  constructor
  · rw [tensorHom_def, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.add_comp, Linear.smul_comp, ← tensorHom_def, ← tensorHom_def]
  · rw [tensorHom_def, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
      Preadditive.comp_add, Linear.comp_smul, ← tensorHom_def, ← tensorHom_def]

/-- A scalar acts on a morphism through the endomorphisms of the unit object, tensored on the
left. -/
theorem smul_eq_leftUnitor (r : k) {X Y : A} (f : X ⟶ Y) :
    r • f = (λ_ X).inv ≫ ((r • 𝟙 (𝟙_ A)) ⊗ₘ f) ≫ (λ_ Y).hom := by
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Category.id_comp, Linear.smul_comp, Linear.comp_smul, leftUnitor_naturality,
    Iso.inv_hom_id_assoc]

/-- A scalar acts on a morphism through the endomorphisms of the unit object, tensored on the
right. -/
theorem smul_eq_rightUnitor (r : k) {X Y : A} (f : X ⟶ Y) :
    r • f = (ρ_ X).inv ≫ (f ⊗ₘ (r • 𝟙 (𝟙_ A))) ≫ (ρ_ Y).hom := by
  rw [tensorHom_def', MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
    Linear.smul_comp, Category.id_comp, Linear.smul_comp, Linear.comp_smul,
    rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The tensor product of two scalar multiples of identities is the multiple by the product
of the scalars. -/
theorem smul_id_tensorHom_smul_id (r s : k) (X Y : A) :
    (r • 𝟙 X) ⊗ₘ (s • 𝟙 Y) = (r * s) • 𝟙 (X ⊗ Y) := by
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
    Category.comp_id, smul_smul]

/-- In a linear monoidal category the tensor product with a zero object, from either side, is a
zero object. -/
theorem isZero_tensor (X : A) {Z : A} (hZ : Limits.IsZero Z) :
    Limits.IsZero (X ⊗ Z) ∧ Limits.IsZero (Z ⊗ X) :=
  ⟨(tensorLeft X).map_isZero hZ, (tensorRight X).map_isZero hZ⟩

end General

section Examples

/-- Vector spaces over a field, with the tensor product of vector spaces, as a linear monoidal
category. -/
abbrev vect (k : Type u) [Field k] : LinearMonoidalCat.{u, u, u + 1} k where
  carrier := ModuleCat.{u} k

/-- In the linear monoidal category of vector spaces the tensor product of two linear maps
sends a pure tensor to the pure tensor of the values, a scalar multiple of a linear map is
taken value by value, and the unit object is the field. -/
theorem vect_tensorHom_tmul_and_smul_apply (k : Type u) [Field k] {K L M N : vect k}
    (f : K ⟶ L) (g : M ⟶ N) (r : k) (x : K) (y : M) :
    (f ⊗ₘ g).hom (x ⊗ₜ[k] y) = f.hom x ⊗ₜ[k] g.hom y ∧ (r • f).hom x = r • f.hom x ∧
      (𝟙_ (vect k) : ModuleCat.{u} k) = ModuleCat.of k k :=
  ⟨rfl, rfl, rfl⟩

/-- In the linear monoidal category of vector spaces the associator sends `(x ⊗ y) ⊗ z` to
`x ⊗ (y ⊗ z)`. -/
theorem vect_associator_hom_tmul (k : Type u) [Field k] (K L M : vect k) (x : K) (y : L)
    (z : M) : (α_ K L M).hom.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = x ⊗ₜ[k] (y ⊗ₜ[k] z) :=
  rfl

/-- Vector spaces have finite direct sums, which the notion does not ask: this linear monoidal
category is also one in the sense of the authors who require an additive category. -/
theorem vect_hasFiniteBiproducts (k : Type u) [Field k] :
    Limits.HasFiniteBiproducts (vect k) :=
  inferInstance

/-- The complex vector spaces with the direct sum `V × W` in place of the tensor product are no
linear monoidal category: the direct sum of two linear maps is not bilinear in them. -/
theorem not_exists_tensor_iso_prod :
    ¬ ∃ (A : LinearMonoidalCat.{0, 0, 1} ℂ) (e : A ≌ ModuleCat.{0} ℂ), ∀ X Y : A,
      Nonempty (e.functor.obj (X ⊗ Y) ≅ ModuleCat.of ℂ (e.functor.obj X × e.functor.obj Y)) := by
  rintro ⟨A, e, h⟩
  have hZ := e.inverse.map_isZero (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℂ PUnit))
  obtain ⟨i⟩ := h (e.inverse.obj (ModuleCat.of ℂ ℂ)) (e.inverse.obj (ModuleCat.of ℂ PUnit))
  have h0 := ModuleCat.subsingleton_of_isZero
    ((e.functor.map_isZero (isZero_tensor A _ hZ).1).of_iso i.symm)
  have h1 : Subsingleton ((e.inverse ⋙ e.functor).obj (ModuleCat.of ℂ ℂ)) :=
    ⟨fun x y => congrArg _root_.Prod.fst (h0.elim (x, 0) (y, 0))⟩
  have h2 : Subsingleton ℂ :=
    (e.counitIso.app (ModuleCat.of ℂ ℂ)).symm.toLinearEquiv.injective.subsingleton
  exact one_ne_zero (h2.elim (1 : ℂ) 0)

/-- The representations of a group on vector spaces over a field, with the tensor product over
the field, as a linear monoidal category. -/
noncomputable abbrev rep (k : Type u) [Field k] (G : Type u) [Group G] :
    LinearMonoidalCat.{u, u, u + 1} k where
  carrier := Rep.{u} k G

/-- In the linear monoidal category of the representations of a group, a group element acts on
a pure tensor of two representations through both factors, and trivially on the unit object,
the field. -/
theorem rep_tensor_ρ_tmul_and_unit (k : Type u) [Field k] (G : Type u) [Group G] (X Y : rep k G)
    (g : G) (x : X.V) (y : Y.V) (r : k) :
    (X ⊗ Y : Rep.{u} k G).ρ g (x ⊗ₜ[k] y) = X.ρ g x ⊗ₜ[k] Y.ρ g y ∧
      (𝟙_ (rep k G) : Rep.{u} k G).ρ g r = r :=
  ⟨rfl, rfl⟩

/-- The category of a system of morphism spaces in a commutative algebra over a field, indexed
by an additive monoid, as a linear monoidal category. -/
abbrev ofHomSystem {k : Type u} [Field k] {S : Type v} [CommRing S] [Algebra k S] {M : Type w}
    [AddMonoid M] (H : HomSystem k S M) : LinearMonoidalCat.{u, v, w} k where
  carrier := H.Cat

/-- In the linear monoidal category of a system of morphism spaces the tensor product of
morphisms multiplies values, and a scalar multiplies the value of a morphism. -/
theorem ofHomSystem_tensorHom_val_and_smul_val {k : Type u} [Field k] {S : Type v} [CommRing S]
    [Algebra k S] {M : Type w} [AddMonoid M] (H : HomSystem k S M) {X₁ Y₁ X₂ Y₂ : ofHomSystem H}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (r : k) :
    (f ⊗ₘ g).1 = f.1 * g.1 ∧ (r • f).1 = r • f.1 :=
  ⟨rfl, rfl⟩

end Examples

section Graded

open VecG

variable (k : Type u) [Field k] {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The finite-dimensional vector spaces graded by a group, with the associator twisted by a
3-cocycle, as a linear monoidal category. -/
abbrev graded : LinearMonoidalCat.{u, u, max 1 v} k where
  carrier := VecG k ω

/-- In the graded vector spaces the product of the lines in degrees `g` and `h` is the line in
degree `g * h`, the unit is the line in degree `1`, and a morphism between lines in different
degrees is zero. -/
theorem graded_tensor_unit_hom (g h : G) :
    Nonempty ((single k ω g : graded k ω) ⊗ single k ω h ≅ single k ω (g * h)) ∧
      (𝟙_ (graded k ω) : VecG k ω) = single k ω 1 ∧
      (g ≠ h → ∀ f : (single k ω g : graded k ω) ⟶ single k ω h, f = 0) :=
  ⟨⟨monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) (fun _ => 1)⟩, rfl,
    fun hgh f => hom_ext fun _ _ => mat_eq_zero f hgh⟩

/-- The endomorphisms of a graded line are the scalars. -/
theorem graded_end_bijective (g : G) :
    Function.Bijective fun c : k => c • 𝟙 (single k ω g : graded k ω) := by
  constructor
  · intro c c' h
    have h' := congrFun (congrFun (congrArg mat h) PUnit.unit) PUnit.unit
    change (c • mat (𝟙 (single k ω g))) PUnit.unit PUnit.unit =
      (c' • mat (𝟙 (single k ω g))) PUnit.unit PUnit.unit at h'
    rw [mat_id] at h'
    simpa using h'
  · intro f
    refine ⟨mat f PUnit.unit PUnit.unit, hom_ext fun i j => ?_⟩
    change (mat f PUnit.unit PUnit.unit • mat (𝟙 (single k ω g))) i j = mat f i j
    rw [mat_id]
    simp [show i = PUnit.unit from rfl, show j = PUnit.unit from rfl]

/-- The tensor product of a linear monoidal category need not commute: for the complex vector
spaces graded by the permutations of three letters, the products of the lines of two
transpositions in the two orders are not isomorphic. -/
theorem exists_tensor_not_comm :
    ∃ (A : LinearMonoidalCat.{0, 0, 1} ℂ) (X Y : A), IsEmpty (X ⊗ Y ≅ Y ⊗ X) := by
  refine ⟨graded ℂ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ),
    single ℂ 1 (Equiv.swap 0 1), single ℂ 1 (Equiv.swap 1 2), ⟨fun e => ?_⟩⟩
  have h0 : e.hom = 0 := hom_ext fun p q => mat_eq_zero e.hom <| by
    change (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)
    decide
  have h1 := congrFun (congrFun (congrArg mat e.hom_inv_id) (PUnit.unit, PUnit.unit))
    (PUnit.unit, PUnit.unit)
  rw [h0, Limits.zero_comp, mat_zero, mat_id, Matrix.one_apply_eq] at h1
  exact zero_ne_one h1

/-- The sign cocycle on the group with two elements, with values in the signs: it is `-1` only
when all three arguments are the generator. -/
def sign (g h m : Multiplicative (ZMod 2)) : ℤˣ :=
  if g ≠ 1 ∧ h ≠ 1 ∧ m ≠ 1 then -1 else 1

/-- The sign cocycle with complex values. -/
noncomputable def complexSign : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ :=
  ⟨fun g h m => Units.map (Int.castRingHom ℂ).toMonoidHom (sign g h m), by
    have h : groupCohomology.IsMulCocycle₃B sign := by
      unfold groupCohomology.IsMulCocycle₃B
      decide
    intro g₁ g₂ g₃ g₄
    simpa only [map_mul, MonoidHom.one_apply, MulAut.one_apply] using
      congrArg (Units.map (Int.castRingHom ℂ).toMonoidHom) (h g₁ g₂ g₃ g₄)⟩

/-- The associator of a linear monoidal category is data and need not be trivial: for the
complex vector spaces graded by the group with two elements and twisted by the sign cocycle,
its matrix on three lines in the degree of the generator has the entry `-1`. -/
theorem graded_associator_eq_neg_one :
    let δ : graded ℂ complexSign := single ℂ complexSign (Multiplicative.ofAdd 1)
    mat (α_ δ δ δ).hom ((PUnit.unit, PUnit.unit), PUnit.unit)
      (PUnit.unit, PUnit.unit, PUnit.unit) = -1 := by
  intro δ
  rw [mat_associator_hom, if_pos rfl]
  change ((sign (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℤ) :
    ℂ) = -1
  rw [show sign (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = -1
    by decide]
  norm_num

/-- A linear monoidal category need not have direct sums, not even the empty one: the category
whose objects are the simple complex vector spaces graded by the group with two elements has no
zero object. -/
theorem exists_not_hasZeroObject :
    ∃ A : LinearMonoidalCat.{0, 0, 0} ℂ, ¬ Limits.HasZeroObject A := by
  refine ⟨ofHomSystem (HomSystem.discrete ℂ ℂ (ZMod 2)), fun h => ?_⟩
  obtain ⟨Z, hZ⟩ := h.zero
  have h1 := congrArg Subtype.val (hZ.eq_of_src (𝟙 Z) 0)
  simp at h1

/-- A linear monoidal category need not have only scalars as endomorphisms of its unit object:
this fails for the category whose morphisms from an object to itself are pairs of complex
numbers, a scalar multiple of the identity having equal entries. -/
theorem exists_end_unit_not_scalar :
    ∃ (A : LinearMonoidalCat.{0, 0, 0} ℂ) (f : 𝟙_ A ⟶ 𝟙_ A), ∀ c : ℂ, f ≠ c • 𝟙 (𝟙_ A) := by
  refine ⟨ofHomSystem (HomSystem.discrete ℂ (ℂ × ℂ) (ZMod 2)),
    HomSystem.homMk ((1, 0) : ℂ × ℂ) (by simp [HomSystem.discrete]), fun c h => ?_⟩
  have h1 := congrArg Subtype.val h
  have h2 := congrArg _root_.Prod.fst h1
  have h3 := congrArg _root_.Prod.snd h1
  simp at h2 h3
  exact one_ne_zero (h2.trans h3.symm)

end Graded


section Endofunctors

attribute [local instance] endofunctorMonoidalCategory

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- The endofunctors of a linear category that are additive and linear. -/
def linearEndo : ObjectProperty (C ⥤ C) :=
  fun F => ∃ _ : F.Additive, F.Linear k

local instance : (linearEndo k C).IsMonoidal where
  prop_unit := ⟨(inferInstance : (𝟭 C).Additive), (inferInstance : (𝟭 C).Linear k)⟩
  prop_tensor F G hF hG := by
    obtain ⟨_, _⟩ := hF
    obtain ⟨_, _⟩ := hG
    exact ⟨(inferInstance : (F ⋙ G).Additive), (inferInstance : (F ⋙ G).Linear k)⟩

local instance : MonoidalPreadditive (linearEndo k C).FullSubcategory where
  whiskerLeft_zero := rfl
  zero_whiskerRight := by
    intro F G H
    obtain ⟨_, _⟩ := F.property
    ext X : 3
    exact F.obj.map_zero _ _
  whiskerLeft_add := fun _ _ => rfl
  add_whiskerRight := by
    intro F G H α β
    obtain ⟨_, _⟩ := F.property
    ext X : 3
    exact F.obj.map_add

local instance : MonoidalLinear k (linearEndo k C).FullSubcategory where
  whiskerLeft_smul := fun _ _ _ _ _ => rfl
  smul_whiskerRight := by
    intro r F G α H
    obtain ⟨_, _⟩ := H.property
    ext X : 3
    exact H.obj.map_smul r _

/-- The linear endofunctors of a linear category, with composition as the tensor product, as a
linear monoidal category. -/
abbrev endofunctors : LinearMonoidalCat.{w, max u v, max u v} k where
  carrier := (linearEndo k C).FullSubcategory

/-- The tensor product of two linear endofunctors is the first one followed by the second, and
the unit is the identity functor. -/
theorem endofunctors_tensor_and_unit (F G : endofunctors k C) :
    (F ⊗ G : (linearEndo k C).FullSubcategory).obj = F.obj ⋙ G.obj ∧
      (𝟙_ (endofunctors k C) : (linearEndo k C).FullSubcategory).obj = 𝟭 C :=
  ⟨rfl, rfl⟩

end Endofunctors

section Twisted

/-- The category in which the scalars act on the endomorphisms of one object through complex
conjugation is not a linear monoidal category, and is not reached by one: a linear monoidal
functor from a linear monoidal category over the complex numbers sends no object to an object
isomorphic to the twisted one. -/
theorem isEmpty_obj_iso_twistedCat_odd (A : LinearMonoidalCat.{0, v, u} ℂ) (F : A ⥤ TwistedCat)
    [F.Monoidal] [F.Additive] [F.Linear ℂ] (X : A) : IsEmpty (F.obj X ≅ TwistedCat.odd) := by
  refine ⟨fun e => TwistedCat.whiskerLeft_smul_id_ne (TwistedCat.as_eq_of_iso e) ?_⟩
  have h1 : X ◁ (Complex.I • 𝟙 X) = Complex.I • 𝟙 (X ⊗ X) := by
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
  have h2 := congrArg F.map h1
  rw [Functor.Monoidal.map_whiskerLeft, F.map_smul, F.map_smul, F.map_id, F.map_id] at h2
  calc F.obj X ◁ (Complex.I • 𝟙 (F.obj X))
      = Functor.LaxMonoidal.μ F X X ≫ (Functor.OplaxMonoidal.δ F X X ≫
          F.obj X ◁ (Complex.I • 𝟙 (F.obj X)) ≫ Functor.LaxMonoidal.μ F X X) ≫
            Functor.OplaxMonoidal.δ F X X := by simp
    _ = Complex.I • 𝟙 (F.obj X ⊗ F.obj X) := by
      rw [h2, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
        Functor.Monoidal.μ_δ]

/-- The category `TwistedCat`, with its linear and monoidal structure, is no linear monoidal
category: it admits no proof that its tensor product is linear over the complex numbers. -/
theorem twistedCat_not_monoidalLinear : ¬ MonoidalLinear ℂ TwistedCat :=
  fun h => TwistedCat.not_whiskerLeft_smul fun r X {_ _} f => h.whiskerLeft_smul X r f

/-- The category `TwistedCat` has every part of the structure except the linearity of its
tensor product: its tensor product is additive and is not linear over the complex numbers. So
no linear monoidal category maps onto it up to isomorphism by a linear monoidal functor. -/
theorem twistedCat_not_linearMonoidalCat :
    MonoidalPreadditive TwistedCat ∧
      ¬ (∀ (r : ℂ) (X : TwistedCat) {Y Z : TwistedCat} (f : Y ⟶ Z),
        X ◁ (r • f) = r • (X ◁ f)) ∧
      ∀ (A : LinearMonoidalCat.{0, v, u} ℂ) (F : A ⥤ TwistedCat) [F.Monoidal] [F.Additive]
        [F.Linear ℂ], ¬ F.EssSurj :=
  ⟨inferInstance, TwistedCat.not_whiskerLeft_smul, fun A F _ _ _ _ =>
    (isEmpty_obj_iso_twistedCat_odd A F (F.objPreimage TwistedCat.odd)).false
      (F.objObjPreimageIso TwistedCat.odd)⟩

end Twisted

end LinearMonoidalCatSanity

end CategoryTheory
