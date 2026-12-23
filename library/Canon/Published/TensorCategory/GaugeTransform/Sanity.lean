/-
Tests for gauge transformations of monoidal categories.
-/
import Canon.Published.TensorCategory.GaugeTransform
import Canon.Lemmas.TensorCat.TwistCohomologous
import Canon.TensorCat.GrCategory
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.ZMod.Basic

/-!
# Tests for gauge transformations of monoidal categories

* The identity gives back the monoidal category, and gauge transformations compose.
* The gauge transforms of `C` are the monoidal structures with the tensor product and the unit
  object of `C` for which the identity functor is a monoidal functor.
* In a graded linear monoidal category, the twists by two cohomologous 3-cocycles are gauge
  transforms of each other.
* Example: the category whose objects are the elements of a group `G`, with automorphism group `A`
  for each of them. Its gauge transformations are the 2-cochains of `G` and an element of `A`, and
  the constraints of two 3-cocycles are gauge transforms of each other exactly when the cocycles
  are cohomologous. So the sign cocycle of the group with two elements is no gauge transform of the
  trivial one.
-/

namespace Published.TensorCategory

open CategoryTheory MonoidalCategory GaugeTransform TensorCat groupCohomology

universe w' w v u

section Fixtures

variable {C : Type u} [Category.{v} C]

/-- The data of a monoidal structure with the tensor product and the unit object of `S` and with
the constraints `a`, `l` and `r`. -/
@[reducible]
def withConstraints (S : MonoidalCategoryStruct C)
    (a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)) (l : ∀ X : C, 𝟙_ C ⊗ X ≅ X)
    (r : ∀ X : C, X ⊗ 𝟙_ C ≅ X) : MonoidalCategoryStruct C :=
  { S with associator := a, leftUnitor := l, rightUnitor := r }

/-- Two monoidal structures with the same data are equal. -/
theorem monoidalCategory_ext {M N : MonoidalCategory C}
    (h : M.toMonoidalCategoryStruct = N.toMonoidalCategoryStruct) : M = N := by
  cases M
  cases N
  cases h
  rfl

theorem withConstraints_congr (S : MonoidalCategoryStruct C)
    {a a' : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)} {l l' : ∀ X : C, 𝟙_ C ⊗ X ≅ X}
    {r r' : ∀ X : C, X ⊗ 𝟙_ C ≅ X} (ha : ∀ X Y Z, (a X Y Z).hom = (a' X Y Z).hom)
    (hl : ∀ X, (l X).hom = (l' X).hom) (hr : ∀ X, (r X).hom = (r' X).hom) :
    withConstraints S a l r = withConstraints S a' l' r' := by
  obtain rfl : a = a' := by funext X Y Z; exact Iso.ext (ha X Y Z)
  obtain rfl : l = l' := by funext X; exact Iso.ext (hl X)
  obtain rfl : r = r' := by funext X; exact Iso.ext (hr X)
  rfl

/-- The gauge transforms of a monoidal category `C`, as a set of monoidal structures on `C`. -/
def gaugeOrbit (C : Type u) [Category.{v} C] [MonoidalCategory C] : Set (MonoidalCategory C) :=
  Set.range fun p : (tensor C ≅ tensor C) × (𝟙_ C ≅ 𝟙_ C) => gaugeTransform p.1 p.2

/-- A family of automorphisms of `X ⊗ Y`, natural in `X` and `Y`, as an automorphism of the tensor
product functor. -/
def tensorAutomorphism [MonoidalCategory C] (μ : ∀ X Y : C, X ⊗ Y ≅ X ⊗ Y)
    (h₁ : ∀ (X Y : C) (f : X ⟶ Y) (Z : C), f ▷ Z ≫ (μ Y Z).hom = (μ X Z).hom ≫ f ▷ Z)
    (h₂ : ∀ (X Y : C) (f : X ⟶ Y) (Z : C), Z ◁ f ≫ (μ Z Y).hom = (μ Z X).hom ≫ Z ◁ f) :
    tensor C ≅ tensor C :=
  NatIso.ofComponents (fun X => μ X.1 X.2) (by
    rintro ⟨X, X'⟩ ⟨Y, Y'⟩ ⟨f, f'⟩
    change (f ⊗ₘ f') ≫ (μ Y Y').hom = (μ X X').hom ≫ (f ⊗ₘ f')
    rw [tensorHom_def, Category.assoc, h₂, reassoc_of% h₁])

/-- The tensor structure of the identity functor, as a monoidal functor from `S` to `M`. -/
def tensorator {S M : MonoidalCategory C} (F : @Functor.CoreMonoidal C _ S C _ M (𝟭 C))
    (X Y : C) : M.tensorObj X Y ≅ S.tensorObj X Y :=
  @Functor.CoreMonoidal.μIso C _ S C _ M (𝟭 C) F X Y

/-- The unit isomorphism of the identity functor, as a monoidal functor from `S` to `M`. -/
def unitIso {S M : MonoidalCategory C} (F : @Functor.CoreMonoidal C _ S C _ M (𝟭 C)) :
    M.tensorUnit ≅ S.tensorUnit :=
  @Functor.CoreMonoidal.εIso C _ S C _ M (𝟭 C) F

/-- The tensor structure of the identity functor, as a monoidal functor from `S` to `M`, in terms
of the data `T` of `M`. -/
theorem exists_tensorStructure (S M : MonoidalCategory C) (T : MonoidalCategoryStruct C)
    (h : M.toMonoidalCategoryStruct = T) (F : @Functor.CoreMonoidal C _ S C _ M (𝟭 C)) :
    ∃ (μ : ∀ X Y : C, T.tensorObj X Y ≅ S.tensorObj X Y) (e : T.tensorUnit ≅ S.tensorUnit),
      (∀ (X Y : C) (f : X ⟶ Y) (Z : C),
        T.whiskerRight f Z ≫ (μ Y Z).hom = (μ X Z).hom ≫ S.whiskerRight f Z) ∧
      (∀ (X Y : C) (f : X ⟶ Y) (Z : C),
        T.whiskerLeft Z f ≫ (μ Z Y).hom = (μ Z X).hom ≫ S.whiskerLeft Z f) ∧
      (∀ X Y Z : C, T.whiskerRight (μ X Y).hom Z ≫ (μ (S.tensorObj X Y) Z).hom ≫
        (S.associator X Y Z).hom = (T.associator X Y Z).hom ≫ T.whiskerLeft X (μ Y Z).hom ≫
          (μ X (S.tensorObj Y Z)).hom) ∧
      (∀ X : C, (T.leftUnitor X).hom =
        T.whiskerRight e.hom X ≫ (μ S.tensorUnit X).hom ≫ (S.leftUnitor X).hom) ∧
      ∀ X : C, (T.rightUnitor X).hom =
        T.whiskerLeft X e.hom ≫ (μ X S.tensorUnit).hom ≫ (S.rightUnitor X).hom := by
  subst h
  exact ⟨tensorator F, unitIso F,
    fun X Y f Z => @Functor.CoreMonoidal.μIso_hom_natural_left C _ S C _ M (𝟭 C) F X Y f Z,
    fun X Y f Z => @Functor.CoreMonoidal.μIso_hom_natural_right C _ S C _ M (𝟭 C) F X Y Z f,
    @Functor.CoreMonoidal.associativity C _ S C _ M (𝟭 C) F,
    @Functor.CoreMonoidal.left_unitality C _ S C _ M (𝟭 C) F,
    @Functor.CoreMonoidal.right_unitality C _ S C _ M (𝟭 C) F⟩

end Fixtures

section GrCategory

variable {G : Type u} {A : Type w} [Group G] [CommGroup A] {ρ : G →* MulAut A}

/-- The automorphism of the tensor product functor of the Gr-category that a 2-cochain `ψ` gives:
the element `ψ g h` of `A` as an automorphism of `g ⊗ h`. -/
def cochainAutomorphism (ω : mulCocyclesOf₃ ρ) (ψ : G → G → A) :
    tensor (GrCategory ρ ω) ≅ tensor (GrCategory ρ ω) :=
  NatIso.ofComponents
    (fun X =>
      { hom := ⟨ψ X.1.as X.2.as, rfl⟩
        inv := ⟨(ψ X.1.as X.2.as)⁻¹, rfl⟩
        hom_inv_id := GrCategory.hom_ext (mul_inv_cancel _)
        inv_hom_id := GrCategory.hom_ext (inv_mul_cancel _) })
    (by
      rintro ⟨X, X'⟩ ⟨Y, Y'⟩ ⟨f, g⟩
      obtain ⟨a, h⟩ : X ⟶ Y := f
      obtain ⟨b, h'⟩ : X' ⟶ Y' := g
      subst h h'
      exact GrCategory.hom_ext (mul_comm _ _))

/-- An element of `A`, as an automorphism of the unit object of the Gr-category. -/
def unitAutomorphism (ω : mulCocyclesOf₃ ρ) (a : A) :
    𝟙_ (GrCategory ρ ω) ≅ 𝟙_ (GrCategory ρ ω) where
  hom := ⟨a, rfl⟩
  inv := ⟨a⁻¹, rfl⟩
  hom_inv_id := GrCategory.hom_ext (mul_inv_cancel _)
  inv_hom_id := GrCategory.hom_ext (inv_mul_cancel _)

/-- The monoidal structure of the Gr-category of `ω'`, on the category of `ω`. -/
@[instance_reducible]
def cocycleStructure (ω ω' : mulCocyclesOf₃ ρ) : MonoidalCategory (GrCategory ρ ω) :=
  (GrCategory.monoidalCategory : MonoidalCategory (GrCategory ρ ω'))

/-- The sign cocycle of the group with two elements: `-1` at three copies of the element other
than `1`, and `1` elsewhere. -/
def signCocycle : mulCocyclesOf₃ (1 : Multiplicative (ZMod 2) →* MulAut ℤˣ) :=
  ⟨fun a b c => if a = 1 ∨ b = 1 ∨ c = 1 then 1 else -1, by
    rw [mem_mulCocyclesOf₃]
    decide⟩

end GrCategory

/-- The identity automorphisms change nothing. -/
theorem gaugeTransform_refl : ∀ {C : Type u} [Category.{v} C] [M : MonoidalCategory C],
    gaugeTransform (Iso.refl (tensor C)) (Iso.refl (𝟙_ C)) = M := by
  intro C _ M
  apply monoidalCategory_ext
  have h₁ : ∀ X Y : C, GaugeTransform.component (Iso.refl (tensor C)) X Y = Iso.refl (X ⊗ Y) :=
    fun X Y => rfl
  refine withConstraints_congr M.toMonoidalCategoryStruct (fun X Y Z => ?_) (fun X => ?_)
    fun X => ?_
  · simp [GaugeTransform.assoc, h₁]
  · simp [h₁]
  · simp [h₁]

/-- The gauge transform by `(v, δ)` of the gauge transform by `(u, ε)` is the gauge transform by the
composites. -/
theorem gaugeTransform_gaugeTransform : ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (u v : tensor C ≅ tensor C) (ε δ : 𝟙_ C ≅ 𝟙_ C),
    @gaugeTransform C _ (gaugeTransform u ε) v δ = gaugeTransform (v ≪≫ u) (δ ≪≫ ε) := by
  intro C _ M u v ε δ
  apply monoidalCategory_ext
  refine withConstraints_congr M.toMonoidalCategoryStruct (fun X Y Z => ?_) (fun X => ?_)
    fun X => ?_
  · change (component v X Y).hom ▷ Z ≫ (component v (X ⊗ Y) Z).hom ≫ (assoc u X Y Z).hom ≫
      (component v X (Y ⊗ Z)).inv ≫ X ◁ (component v Y Z).inv = (assoc (v ≪≫ u) X Y Z).hom
    have h : ∀ X Y : C, (component (v ≪≫ u) X Y).hom =
        (component v X Y).hom ≫ (component u X Y).hom := fun _ _ => rfl
    rw [← cancel_mono (X ◁ (component (v ≪≫ u) Y Z).hom ≫ (component (v ≪≫ u) X (Y ⊗ Z)).hom),
      assoc_comp, h, h, h, h]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      whiskerLeft_inv_hom_assoc, component_naturality_right_assoc, Iso.inv_hom_id_assoc]
    rw [assoc_comp, component_naturality_left_assoc v (component u X Y).hom]
  · change δ.hom ▷ X ≫ (component v (𝟙_ C) X).hom ≫ ε.hom ▷ X ≫ (component u (𝟙_ C) X).hom ≫
      (λ_ X).hom = (δ.hom ≫ ε.hom) ▷ X ≫ ((component v (𝟙_ C) X).hom ≫
      (component u (𝟙_ C) X).hom) ≫ (λ_ X).hom
    rw [comp_whiskerRight_assoc, Category.assoc, component_naturality_left_assoc v ε.hom]
  · change X ◁ δ.hom ≫ (component v X (𝟙_ C)).hom ≫ X ◁ ε.hom ≫ (component u X (𝟙_ C)).hom ≫
      (ρ_ X).hom = X ◁ (δ.hom ≫ ε.hom) ≫ ((component v X (𝟙_ C)).hom ≫
      (component u X (𝟙_ C)).hom) ≫ (ρ_ X).hom
    rw [MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
      component_naturality_right_assoc v X ε.hom]

/-- The gauge transforms of a monoidal category `C` are the monoidal structures with the tensor
product and the unit object of `C` for which the identity functor is a monoidal functor. -/
theorem mem_gaugeOrbit_iff : ∀ {C : Type u} [Category.{v} C] (S M : MonoidalCategory C),
    M ∈ @gaugeOrbit C _ S ↔
      (∃ a l r, M.toMonoidalCategoryStruct = withConstraints S.toMonoidalCategoryStruct a l r) ∧
        Nonempty (@Functor.CoreMonoidal C _ S C _ M (𝟭 C)) := by
  intro C _ S M
  constructor
  · rintro ⟨⟨u, ε⟩, rfl⟩
    exact ⟨⟨_, _, _, rfl⟩, ⟨gaugeTransformCoreMonoidal u ε⟩⟩
  · rintro ⟨⟨a, l, r, h⟩, ⟨F⟩⟩
    obtain ⟨μ, e, nl, nr, as, lu, ru⟩ := exists_tensorStructure S M _ h F
    clear F
    refine ⟨(@tensorAutomorphism C _ S μ nl nr, e), monoidalCategory_ext (Eq.trans
      (withConstraints_congr S.toMonoidalCategoryStruct (fun X Y Z => ?_)
        (fun X => (lu X).symm) fun X => (ru X).symm) h.symm)⟩
    clear h lu ru
    clear M
    exact (cancel_mono (X ◁ (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom)).1
      ((assoc_comp (@tensorAutomorphism C _ S μ nl nr) X Y Z).trans (as X Y Z))


/-- Twists of a graded monoidal category by cohomologous cocycles are gauge transforms of each
other. -/
theorem twistMonoidal_mem_gaugeOrbit : ∀ {k : Type w'} [CommRing k] {G : Type w} [Group G]
    [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C) (ω ω' : G → G → G → kˣ)
    (hω : groupCohomology.IsMulCocycle₃B ω) (hω' : groupCohomology.IsMulCocycle₃B ω')
    (ψ : G → G → kˣ),
    (∀ a b c : G, ω' a b c * ψ b c * ψ a (b * c) = ω a b c * ψ a b * ψ (a * b) c) →
      γ.twistMonoidal ω' hω' ∈ @gaugeOrbit C _ (γ.twistMonoidal ω hω) := by
  intro k _ G _ _ C _ _ _ _ _ _ γ ω ω' hω hω' ψ h
  have F : @Functor.CoreMonoidal C _ (γ.twistMonoidal ω hω) C _ (γ.twistMonoidal ω' hω') (𝟭 C) :=
    Grading.Twist.comparisonCoreMonoidal γ ω ω' hω hω' ψ h
  exact (mem_gaugeOrbit_iff (γ.twistMonoidal ω hω) (γ.twistMonoidal ω' hω')).2
    ⟨⟨_, _, _, rfl⟩, ⟨F⟩⟩

/-- In the Gr-category of `ω`, the gauge transform by a 2-cochain `ψ` multiplies the associativity
constraint of `g`, `h`, `m` by `ψ g h * ψ (g * h) m * (ψ g (h * m))⁻¹ * (g • ψ h m)⁻¹`, a value of
the coboundary of `ψ`. -/
theorem scalar_associator_gaugeTransform : ∀ {G : Type u} {A : Type w} [Group G] [CommGroup A]
    (ρ : G →* MulAut A) (ω : mulCocyclesOf₃ ρ) (ψ : G → G → A) (a : A) (X Y Z : GrCategory ρ ω),
    GrCategory.scalar ((gaugeTransform (cochainAutomorphism ω ψ)
        (unitAutomorphism ω a)).associator X Y Z).hom =
      ψ X.as Y.as * ψ (X.as * Y.as) Z.as * ω.1 X.as Y.as Z.as *
        (ψ X.as (Y.as * Z.as))⁻¹ * (ρ X.as (ψ Y.as Z.as))⁻¹ := by
  intro G A _ _ ρ ω ψ a X Y Z
  change ψ X.as Y.as * (ψ (X.as * Y.as) Z.as * (ω.1 X.as Y.as Z.as * ((ψ X.as (Y.as * Z.as))⁻¹ *
    ρ X.as (ψ Y.as Z.as)⁻¹))) = _
  rw [map_inv]
  simp only [mul_assoc]

/-- In the Gr-category of `ω`, the gauge transform by a 2-cochain `ψ` and an element `a` of `A`
multiplies the left unit constraint of `g` by `a * ψ 1 g` and the right one by
`(g • a) * ψ g 1`. -/
theorem scalar_unitors_gaugeTransform : ∀ {G : Type u} {A : Type w} [Group G] [CommGroup A]
    (ρ : G →* MulAut A) (ω : mulCocyclesOf₃ ρ) (ψ : G → G → A) (a : A) (X : GrCategory ρ ω),
    GrCategory.scalar ((gaugeTransform (cochainAutomorphism ω ψ)
        (unitAutomorphism ω a)).leftUnitor X).hom = a * ψ 1 X.as * (ω.1 1 1 X.as)⁻¹ ∧
      GrCategory.scalar ((gaugeTransform (cochainAutomorphism ω ψ)
        (unitAutomorphism ω a)).rightUnitor X).hom = ρ X.as a * ψ X.as 1 * ω.1 X.as 1 1 := by
  intro G A _ _ ρ ω ψ a X
  exact ⟨(mul_assoc _ _ _).symm, (mul_assoc _ _ _).symm⟩

/-- In the Gr-category, the tensor structure of the identity functor to the gauge transform by `ψ`
and `a` is `ψ`, and its unit isomorphism is `a`. -/
theorem scalar_gaugeTransformCoreMonoidal : ∀ {G : Type u} {A : Type w} [Group G] [CommGroup A]
    (ρ : G →* MulAut A) (ω : mulCocyclesOf₃ ρ) (ψ : G → G → A) (a : A) (X Y : GrCategory ρ ω),
    GrCategory.scalar (tensorator (gaugeTransformCoreMonoidal (cochainAutomorphism ω ψ)
        (unitAutomorphism ω a)) X Y).hom = ψ X.as Y.as ∧
      GrCategory.scalar (unitIso (gaugeTransformCoreMonoidal (cochainAutomorphism ω ψ)
        (unitAutomorphism ω a))).hom = a := by
  intro G A _ _ ρ ω ψ a X Y
  exact ⟨rfl, rfl⟩

/-- In the Gr-category, the constraints of a 3-cocycle `ω'` are a gauge transform of those of `ω`
exactly when the two cocycles differ by the coboundary of a 2-cochain. -/
theorem cocycleStructure_mem_gaugeOrbit_iff : ∀ {G : Type u} {A : Type w} [Group G] [CommGroup A]
    (ρ : G →* MulAut A) (ω ω' : mulCocyclesOf₃ ρ),
    cocycleStructure ω ω' ∈ gaugeOrbit (GrCategory ρ ω) ↔
      ∃ ψ : G → G → A, ∀ g h m : G, ω'.1 g h m * ρ g (ψ h m) * ψ g (h * m) =
        ω.1 g h m * ψ g h * ψ (g * h) m := by
  intro G A _ _ ρ ω ω'
  constructor
  · rintro ⟨⟨u, ε⟩, h⟩
    let ψ : G → G → A := fun g h =>
      GrCategory.scalar (component u (GrCategory.of g) (GrCategory.of h)).hom
    refine ⟨ψ, fun g₁ g₂ g₃ => ?_⟩
    have h₁ : GrCategory.scalar ((gaugeTransform u ε).associator (GrCategory.of g₁)
        (GrCategory.of g₂) (GrCategory.of g₃)).hom = ω'.1 g₁ g₂ g₃ := by
      rw [show gaugeTransform u ε = cocycleStructure ω ω' from h]
      rfl
    have h₂ : GrCategory.scalar (assoc u (GrCategory.of g₁) (GrCategory.of g₂)
        (GrCategory.of g₃)).hom * (ρ g₁ (ψ g₂ g₃) * ψ g₁ (g₂ * g₃)) =
        ψ g₁ g₂ * (ψ (g₁ * g₂) g₃ * ω.1 g₁ g₂ g₃) :=
      congrArg GrCategory.scalar
        (assoc_comp u (GrCategory.of g₁) (GrCategory.of g₂) (GrCategory.of g₃))
    change GrCategory.scalar (assoc u (GrCategory.of g₁) (GrCategory.of g₂)
        (GrCategory.of g₃)).hom = _ at h₁
    rw [h₁] at h₂
    rw [mul_assoc, h₂, ← mul_assoc, mul_comm, mul_assoc]
  · rintro ⟨ψ, h⟩
    refine ⟨(cochainAutomorphism ω ψ, unitAutomorphism ω (ψ 1 1)⁻¹), monoidalCategory_ext
      (withConstraints_congr (GrCategory.monoidalCategory (ω := ω)).toMonoidalCategoryStruct
        (fun X Y Z => ?_) (fun X => ?_) fun X => ?_)⟩
    · refine GrCategory.hom_ext ?_
      change ψ X.as Y.as * (ψ (X.as * Y.as) Z.as * (ω.1 X.as Y.as Z.as *
        ((ψ X.as (Y.as * Z.as))⁻¹ * ρ X.as (ψ Y.as Z.as)⁻¹))) = ω'.1 X.as Y.as Z.as
      rw [map_inv, ← mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_eq_iff_eq_mul, ← mul_assoc, h,
        mul_comm, mul_assoc]
    · refine GrCategory.hom_ext ?_
      change (ψ 1 1)⁻¹ * (ψ 1 X.as * (ω.1 1 1 X.as)⁻¹) = (ω'.1 1 1 X.as)⁻¹
      have h₁ := h 1 1 X.as
      rw [map_one, MulAut.one_apply, one_mul, one_mul] at h₁
      have h₂ : ω'.1 1 1 X.as = ω.1 1 1 X.as * ψ 1 1 * (ψ 1 X.as)⁻¹ := by
        rw [← mul_right_cancel h₁, mul_inv_cancel_right]
      rw [h₂, mul_inv_rev, mul_inv_rev, inv_inv, mul_left_comm]
    · refine GrCategory.hom_ext ?_
      change ρ X.as (ψ 1 1)⁻¹ * (ψ X.as 1 * ω.1 X.as 1 1) = ω'.1 X.as 1 1
      have h₁ := h X.as 1 1
      rw [mul_one, mul_one] at h₁
      rw [map_inv, inv_mul_eq_iff_eq_mul, mul_comm, ← mul_right_cancel h₁, mul_comm]

/-- The monoidal structure of the sign cocycle of the group with two elements is no gauge transform
of that of the trivial cocycle. -/
theorem signStructure_notMem_gaugeOrbit :
    cocycleStructure 1 signCocycle ∉
      gaugeOrbit (GrCategory (1 : Multiplicative (ZMod 2) →* MulAut ℤˣ) 1) := by
  intro h
  obtain ⟨ψ, h⟩ := (cocycleStructure_mem_gaugeOrbit_iff _ _ _).1 h
  let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have e₁ : signCocycle.1 x x x = -1 := by decide
  have e₂ : signCocycle.1 x 1 x = 1 := by decide
  have e₃ : x * x = 1 := by decide
  have h₁ := h x x x
  have h₂ := h x 1 x
  rw [e₁, e₃] at h₁
  rw [e₂, one_mul, one_mul x, mul_one x] at h₂
  change -1 * ψ x x * ψ x 1 = 1 * ψ x x * ψ 1 x at h₁
  change ψ 1 x * ψ x x = 1 * ψ x 1 * ψ x x at h₂
  revert h₁ h₂
  generalize ψ x x = a
  generalize ψ x 1 = b
  generalize ψ 1 x = c
  revert a b c
  decide

end Published.TensorCategory
