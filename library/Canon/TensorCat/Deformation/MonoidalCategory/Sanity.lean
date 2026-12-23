/-
Tests for formal deformations of a tensor category.
-/
import Canon.TensorCat.Deformation.MonoidalCategory
import Canon.TensorCat.Deformation.Sanity

/-!
# Tests for `TensorCat.FormalSeriesDeformation`

* The morphisms of `C~` and the action of `K[[x]]` on them: multiplying by the variable `x`
  shifts the coefficients (`X_smul`, `X_pow_smul_apply`), constants of `K` act coefficientwise
  (`C_smul_apply`), a power series times a morphism of `C` is the series of its multiples
  (`smul_const_apply`); every series is the limit of the partial sums `∑ xⁱ fᵢ`
  (`exists_eq_sum_X_pow_smul_const_add`) and only the zero series is divisible by all powers of
  `x` (`eq_zero_of_forall_exists_X_pow_smul`).
* The tensor product of series: its constant term is the tensor product of the constant terms
  (`tensorSeries_apply_zero`); for the tensor product of a monoidal category it is the Cauchy
  product of the tensor products of the coefficients (`tensorSeries_apply`), it extends the
  tensor product of `C` (`tensorSeries_const`), `x ⊗ x` is `x²` (`tensorSeries_xId_xId_two`),
  and it is linear over `K[[x]]` in each argument (`tensorSeries_linear_left`,
  `tensorSeries_linear_right`). A tensor product with a formal deformation is additive in each
  argument (`map_add_app`, `obj_map_add`), and the tensor product of series is then a functor
  of two arguments on `C~` (`tensorSeries_functorial`, from `tensorSeries_id_of_additive` and
  `tensorSeries_comp_of_additive`). The projection `(X, Y) ↦ X` has no formal deformation,
  since its extension to series is not additive (`isEmpty_const`).
* Reduction modulo `x`: the associativity isomorphism and its inverse reduce to those of `C`
  (`assoc_zero_eq`); a deformation exists only if `C` satisfies the pentagon and the triangle
  identities (`pentagon_zero`, `triangle_zero`).
* With and without unit: the unit isomorphisms can be forgotten (`forgetUnit`); without unit a
  deformation is its associativity isomorphism (`eq_of_assoc_eq`), with a unit it is the
  associativity isomorphism and the two unit isomorphisms (`eq_of_assoc_eq_of_unitor_eq`).
* For a monoidal category the formal deformations are those of its constraints,
  `TensorCat.FormalDeformation` (`exists_equiv_formalDeformation`, through `toSeries` and
  `toFormalDeformation`).
* The monoidal category of a formal deformation of the constraints of a monoidal category,
  with its linearity over `K[[x]]` (`linearTensorCategory`): on objects its tensor product is
  that of `C`, with the same unit object (`linearTensorCategory_tensorObj`,
  `linearTensorCategory_tensorUnit`); on morphisms it extends that of `C`
  (`linearTensorCategory_tensorHom_const`) by the Cauchy product
  (`linearTensorCategory_tensorHom_apply`); it is additive and linear over `K[[x]]` in each
  argument (`linearTensorCategory_tensorHom_add_left`, `linearTensorCategory_tensorHom_smul`,
  `linearTensorCategory_tensorHom_xId_comp_left`, and on the right), where `x` shifts the
  coefficients and constants act as in `C` (`linearTensorCategory_tensorHom_X_smul`,
  `linearTensorCategory_tensorHom_C_smul_apply`,
  `linearTensorCategory_tensorHom_smul_const_apply`).
* Reduction modulo `x` takes multiplication by a power series to multiplication by its
  constant term (`smul_apply_zero`); the constant terms of the constraints of `C~` are the
  constraints of `C` (`linearTensorCategory_associator_hom_zero`,
  `linearTensorCategory_unitors_hom_zero`), and taking constant terms is a strict monoidal
  functor from `C~` to `C` (`exists_reduction_monoidal_strict`).
* The deformation is recovered from `C~` (`linearTensorCategory_injective`); `C` is a strict
  monoidal subcategory of `C~` by constant series exactly for the trivial deformation
  (`exists_constFunctor_monoidal_strict_iff`); two deformations are equivalent exactly when the
  identity functor is monoidal from one deformed category to the other by isomorphisms that are
  identities modulo `x` (`isEquivalent_iff_isMonoidalIdentity`).
* Examples: vector spaces over `ℚ` with deformed unit isomorphisms
  (`moduleCat_exists_leftUnitor_ne`, `moduleCat_exists_linearTensorCategory_ne`); graded points
  over `ℕ³` with the deformed associativity isomorphism `(1 + x) ^ (a₁ b₂ c₃)`, with and
  without unit (`cube_exists_linearTensorCategory`, `cube_exists_none`); the power series of
  the associativity isomorphism has constant coefficient `1` (`constantCoeff_series_assoc`),
  and with a single object it cannot be deformed (`unit_none_series_assoc`).
-/

namespace TensorCat.FormalDeformation.MonoidalCategorySanity

open CategoryTheory FormalExt GradedPt UnitSeries
open scoped MonoidalCategory
open MonoidalCategory (curriedTensor curriedAssociatorNatIso leftUnitorNatIso rightUnitorNatIso)

universe w v u

section Scalars

variable {C : Type u} [Category.{v} C] [Preadditive C] (K : Type w) [Field K] [Linear K C]

/-! ### Power series of scalars acting on power series of morphisms -/

/-- The series `x · id` on the object `X`: composition with it multiplies a series by the
variable `x`. -/
def xId (X : C) : of X ⟶ of X := fun n => if n = 1 then 𝟙 X else 0

/-- Composition with `x · id` shifts the coefficients of a series. -/
theorem xId_comp_apply_succ {X Y : C} (f : of X ⟶ of Y) (n : ℕ) : (xId X ≫ f) (n + 1) = f n := by
  rw [FormalExt.comp_apply, Finset.sum_eq_single (1, n)]
  · simp [xId]
  · rintro ⟨i, j⟩ hp hne
    have hi : i ≠ 1 := by
      rintro rfl
      rw [Finset.mem_antidiagonal] at hp
      exact hne (Prod.ext rfl (by simp only at hp ⊢; omega))
    simp [xId, hi]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (by omega)) h

/-- The constant term of the product of `x · id` with a series vanishes. -/
theorem xId_comp_apply_zero {X Y : C} (f : of X ⟶ of Y) : (xId X ≫ f) 0 = 0 := by
  rw [FormalExt.comp_apply_zero]
  simp [xId]

/-- Multiplying a series of morphisms by the power series `x` is composing it with `x · id`:
the coefficients are shifted by one place. -/
theorem X_smul {X Y : C} (f : of X ⟶ of Y) :
    (PowerSeries.X : PowerSeries K) • f = xId X ≫ f := by
  apply FormalExt.hom_ext
  intro n
  change ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 (PowerSeries.X : PowerSeries K) •
    f p.2 = ∑ p ∈ Finset.antidiagonal n, xId X p.1 ≫ f p.2
  apply Finset.sum_congr rfl
  intro p _
  rw [PowerSeries.coeff_X]
  by_cases h : p.1 = 1 <;> simp [xId, h]

/-- Multiplying a series of morphisms by `xᵏ` shifts its coefficients by `k` places. -/
theorem X_pow_smul_apply (k : ℕ) {X Y : C} (f : of X ⟶ of Y) (n : ℕ) :
    (((PowerSeries.X : PowerSeries K) ^ k) • f) n = if k ≤ n then f (n - k) else 0 := by
  change ∑ p ∈ Finset.antidiagonal n,
    PowerSeries.coeff p.1 ((PowerSeries.X : PowerSeries K) ^ k) • f p.2 = _
  split_ifs with h
  · rw [Finset.sum_eq_single (k, n - k)]
    · simp [PowerSeries.coeff_X_pow]
    · rintro ⟨i, j⟩ hp hne
      have hi : i ≠ k := by
        rintro rfl
        rw [Finset.mem_antidiagonal] at hp
        exact hne (Prod.ext rfl (by simp only at hp ⊢; omega))
      simp [PowerSeries.coeff_X_pow, hi]
    · intro h'
      exact absurd (Finset.mem_antidiagonal.2 (by omega)) h'
  · apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hp
    rw [Finset.mem_antidiagonal] at hp
    have hi : i ≠ k := by
      simp only at hp
      omega
    simp [PowerSeries.coeff_X_pow, hi]

/-- A constant `c` of `K`, as a power series, multiplies a series of morphisms
coefficientwise. -/
theorem C_smul_apply (c : K) {X Y : C} (f : of X ⟶ of Y) (n : ℕ) :
    ((PowerSeries.C c : PowerSeries K) • f) n = c • f n := by
  change ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 (PowerSeries.C c : PowerSeries K) •
    f p.2 = _
  rw [Cauchy.sum_antidiagonal_eq_zero_fst n _
    (fun p hp => by rw [PowerSeries.coeff_C, if_neg hp, zero_smul])]
  simp

/-- A power series `a = ∑ aₙ xⁿ` times a morphism `f` of `C` is the series `∑ (aₙ • f) xⁿ`:
the image of `f ⊗ a` in the completed morphism module. -/
theorem smul_const_apply (a : PowerSeries K) {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    (a • const f) n = PowerSeries.coeff n a • f := by
  change ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 a • const f p.2 = _
  rw [Cauchy.sum_antidiagonal_eq_zero_snd n _
    (fun p hp => by rw [const_apply, if_neg hp, smul_zero])]
  rfl

/-- Reduction modulo `x` takes multiplication by a power series to multiplication by its
constant term: it is linear along the residue map `K[[x]] → K`. -/
theorem smul_apply_zero (a : PowerSeries K) {X Y : C} (f : of X ⟶ of Y) :
    (a • f) 0 = PowerSeries.constantCoeff a • f 0 := by
  change ∑ p ∈ Finset.antidiagonal 0, PowerSeries.coeff p.1 a • f p.2 = _
  simp

omit [Field K] [Linear K C] in
/-- A finite sum of series of morphisms is taken coefficientwise. -/
theorem sum_apply {X Y : C} {ι : Type*} (s : Finset ι) (F : ι → (of X ⟶ of Y)) (n : ℕ) :
    (∑ i ∈ s, F i) n = ∑ i ∈ s, F i n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

/-- Every series of morphisms is the limit of its partial sums `∑_{i < n} xⁱ fᵢ`, which are
combinations of morphisms of `C` with coefficients in `K[[x]]`: the difference is a multiple
of `xⁿ`. So the morphisms of `C` with coefficients in `K[[x]]` are dense in the morphisms of
the formal extension, for the topology given by the powers of `x`. -/
theorem exists_eq_sum_X_pow_smul_const_add {X Y : C} (f : of X ⟶ of Y) (n : ℕ) :
    ∃ g : of X ⟶ of Y,
      f = ∑ i ∈ Finset.range n, ((PowerSeries.X : PowerSeries K) ^ i) • const (f i) +
        ((PowerSeries.X : PowerSeries K) ^ n) • g := by
  let g : of X ⟶ of Y := fun m => f (m + n)
  refine ⟨g, ?_⟩
  apply FormalExt.hom_ext
  intro m
  change f m = (∑ i ∈ Finset.range n, ((PowerSeries.X : PowerSeries K) ^ i) • const (f i)) m +
    (((PowerSeries.X : PowerSeries K) ^ n) • g) m
  rw [sum_apply, X_pow_smul_apply]
  have h1 : ∀ i ∈ Finset.range n, (((PowerSeries.X : PowerSeries K) ^ i) • const (f i)) m =
      if i = m then f m else 0 := by
    intro i _
    rw [X_pow_smul_apply, const_apply]
    by_cases h : i = m
    · subst h
      simp
    · by_cases h' : i ≤ m
      · have : m - i ≠ 0 := by omega
        simp [h, h', this]
      · simp [h, h']
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.range n) m (fun _ => f m)]
  by_cases h : m < n
  · have h' : ¬ n ≤ m := by omega
    simp [h, h']
  · have h' : n ≤ m := by omega
    have e : g (m - n) = f m := congrArg f (Nat.sub_add_cancel h')
    simp [h, h', e]

/-- Only the zero series is a multiple of every power of `x`: the morphism modules of the
formal extension are separated for the topology given by the powers of `x`. -/
theorem eq_zero_of_forall_exists_X_pow_smul {X Y : C} (f : of X ⟶ of Y)
    (h : ∀ n : ℕ, ∃ g : of X ⟶ of Y, f = ((PowerSeries.X : PowerSeries K) ^ n) • g) :
    f = 0 := by
  apply FormalExt.hom_ext
  intro m
  obtain ⟨g, hg⟩ := h (m + 1)
  rw [hg, X_pow_smul_apply, if_neg (by omega)]
  rfl

end Scalars

/-! ### The monoidal category of a deformation of a monoidal category -/

section Linear

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The tensor product of the monoidal category that a formal deformation of the constraints of
`C` defines on the formal extension (`TensorCat.FormalDeformation.Sanity.monoidalCategory`) is
additive in each argument. -/
theorem monoidalPreadditive (D : FormalDeformation C) :
    @MonoidalPreadditive (FormalExt C) _ _ (Sanity.monoidalCategory D) :=
  letI := Sanity.monoidalCategory D
  { whiskerLeft_zero := FormalExt.hom_ext fun _ => MonoidalPreadditive.whiskerLeft_zero
    zero_whiskerRight := FormalExt.hom_ext fun _ => MonoidalPreadditive.zero_whiskerRight
    whiskerLeft_add := fun f g =>
      FormalExt.hom_ext fun n => MonoidalPreadditive.whiskerLeft_add (f n) (g n)
    add_whiskerRight := fun f g =>
      FormalExt.hom_ext fun n => MonoidalPreadditive.add_whiskerRight (f n) (g n) }

variable (K : Type w) [Field K] [Linear K C] [MonoidalLinear K C]

/-- Whiskering a series on the right commutes with the action of `K[[x]]`. -/
theorem whiskerRight_smul (a : PowerSeries K) {X Y : C} (f : of X ⟶ of Y) (Z : C) :
    FormalExt.whiskerRight (a • f) Z = a • FormalExt.whiskerRight f Z := by
  rw [smul_eq_scalar_comp, smul_eq_scalar_comp, FormalExt.whiskerRight_comp,
    FormalExt.whiskerRight_scalar]

/-- Whiskering a series on the left commutes with the action of `K[[x]]`. -/
theorem whiskerLeft_smul (a : PowerSeries K) (Z : C) {X Y : C} (f : of X ⟶ of Y) :
    FormalExt.whiskerLeft Z (a • f) = a • FormalExt.whiskerLeft Z f := by
  rw [smul_eq_scalar_comp, smul_eq_scalar_comp, FormalExt.whiskerLeft_comp,
    FormalExt.whiskerLeft_scalar]

/-- The tensor product of the monoidal category of a formal deformation of the constraints of
`C` is linear over `K[[x]]` in each argument. -/
theorem monoidalLinear (D : FormalDeformation C) :
    @MonoidalLinear (PowerSeries K) _ (FormalExt C) _ _ _ (Sanity.monoidalCategory D)
      (monoidalPreadditive D) :=
  letI := Sanity.monoidalCategory D
  letI := monoidalPreadditive D
  { whiskerLeft_smul := fun X {Y Z} a f =>
      whiskerLeft_smul K a X.as (X := Y.as) (Y := Z.as) f
    smul_whiskerRight := fun a {Y Z} f X =>
      whiskerRight_smul K a (X := Y.as) (Y := Z.as) f X.as }

/-- The tensor category `C~` of a formal deformation `D` of the constraints of a monoidal
category `C` that is linear over a field `K`: the monoidal structure on the formal extension of
`C` in which the tensor product and the unit object are those of `C`, series are tensored
coefficientwise with objects and the associator and the unitors are those of `D`, with the
linearity of its tensor product over `K[[x]]`. -/
def linearTensorCategory (D : FormalDeformation C) :
    { m : MonoidalCategory (FormalExt C) //
      ∃ h : @MonoidalPreadditive (FormalExt C) _ _ m,
        @MonoidalLinear (PowerSeries K) _ (FormalExt C) _ _ _ m h } :=
  ⟨Sanity.monoidalCategory D, monoidalPreadditive D, monoidalLinear K D⟩

end Linear

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] (K : Type w) [Field K] [Linear K C] [MonoidalLinear K C]

/-! ### The tensor product of the deformed category -/

/-- The tensor product of two objects of `C~` is their tensor product in `C`. -/
theorem linearTensorCategory_tensorObj (D : FormalDeformation C) (X Y : C) :
    (linearTensorCategory K D).1.tensorObj (of X) (of Y) = of (X ⊗ Y) :=
  rfl

/-- The unit object of `C~` is the unit object of `C`. -/
theorem linearTensorCategory_tensorUnit (D : FormalDeformation C) :
    (linearTensorCategory K D).1.tensorUnit = of (𝟙_ C) :=
  rfl

/-- In `C~` a series is tensored with an object on the left coefficientwise. -/
theorem linearTensorCategory_whiskerLeft_apply (D : FormalDeformation C) (X : C) {Y Z : C}
    (f : of Y ⟶ of Z) (n : ℕ) :
    (linearTensorCategory K D).1.whiskerLeft (of X) f n = X ◁ f n :=
  rfl

/-- In `C~` a series is tensored with an object on the right coefficientwise. -/
theorem linearTensorCategory_whiskerRight_apply (D : FormalDeformation C) {X Y : C}
    (f : of X ⟶ of Y) (Z : C) (n : ℕ) :
    (linearTensorCategory K D).1.whiskerRight f (of Z) n = f n ▷ Z :=
  rfl

/-- The tensor product of `C~` extends that of `C`: the tensor product of two constant series
is the constant series of the tensor product in `C`. -/
theorem linearTensorCategory_tensorHom_const (D : FormalDeformation C) {X₁ Y₁ X₂ Y₂ : C}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (linearTensorCategory K D).1.tensorHom (const f) (const g) =
      const (MonoidalCategoryStruct.tensorHom f g) := by
  change FormalExt.whiskerRight (const f) X₂ ≫ FormalExt.whiskerLeft Y₁ (const g) = _
  rw [whiskerRight_const, whiskerLeft_const, ← const_comp, ← MonoidalCategory.tensorHom_def]

/-- The tensor product of two series in `C~` is the Cauchy product of the tensor products of
their coefficients: `(f ⊗ g)ₙ = ∑_{i + j = n} fᵢ ⊗ gⱼ`. -/
theorem linearTensorCategory_tensorHom_apply (D : FormalDeformation C) {X₁ Y₁ X₂ Y₂ : C}
    (f : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂) (n : ℕ) :
    (linearTensorCategory K D).1.tensorHom f g n =
      ∑ p ∈ Finset.antidiagonal n, MonoidalCategoryStruct.tensorHom (f p.1) (g p.2) := by
  change (FormalExt.whiskerRight f X₂ ≫ FormalExt.whiskerLeft Y₁ g) n = _
  rw [FormalExt.comp_apply]
  apply Finset.sum_congr rfl
  intro p _
  exact (MonoidalCategory.tensorHom_def (f p.1) (g p.2)).symm

/-- The tensor product of `C~` is additive in its first argument. -/
theorem linearTensorCategory_tensorHom_add_left (D : FormalDeformation C)
    {X₁ Y₁ X₂ Y₂ : C} (f f' : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂) (n : ℕ) :
    (linearTensorCategory K D).1.tensorHom (f + f') g n =
      (linearTensorCategory K D).1.tensorHom f g n +
        (linearTensorCategory K D).1.tensorHom f' g n := by
  rw [linearTensorCategory_tensorHom_apply, linearTensorCategory_tensorHom_apply,
    linearTensorCategory_tensorHom_apply]
  exact (Finset.sum_congr rfl fun p _ =>
    MonoidalPreadditive.add_tensor (f p.1) (f' p.1) (g p.2)).trans Finset.sum_add_distrib

/-- The tensor product of `C~` is additive in its second argument. -/
theorem linearTensorCategory_tensorHom_add_right (D : FormalDeformation C)
    {X₁ Y₁ X₂ Y₂ : C} (f : of X₁ ⟶ of Y₁) (g g' : of X₂ ⟶ of Y₂) (n : ℕ) :
    (linearTensorCategory K D).1.tensorHom f (g + g') n =
      (linearTensorCategory K D).1.tensorHom f g n +
        (linearTensorCategory K D).1.tensorHom f g' n := by
  rw [linearTensorCategory_tensorHom_apply, linearTensorCategory_tensorHom_apply,
    linearTensorCategory_tensorHom_apply]
  exact (Finset.sum_congr rfl fun p _ =>
    MonoidalPreadditive.tensor_add (f p.1) (g p.2) (g' p.2)).trans Finset.sum_add_distrib

/-- The tensor product of `C~` is linear over `K[[x]]` in each argument. -/
theorem linearTensorCategory_tensorHom_smul (D : FormalDeformation C) (a : PowerSeries K)
    {X₁ Y₁ X₂ Y₂ : C} (f : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂) :
    (linearTensorCategory K D).1.tensorHom (a • f) g =
        a • (linearTensorCategory K D).1.tensorHom f g ∧
      (linearTensorCategory K D).1.tensorHom f (a • g) =
        a • (linearTensorCategory K D).1.tensorHom f g := by
  let _ := (linearTensorCategory K D).1
  obtain ⟨h, hl⟩ := (linearTensorCategory K D).2
  constructor
  · change (a • f) ▷ (of X₂) ≫ (of Y₁) ◁ g = a • (f ▷ (of X₂) ≫ (of Y₁) ◁ g)
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
  · change f ▷ (of X₂) ≫ (of Y₁) ◁ (a • g) = a • (f ▷ (of X₂) ≫ (of Y₁) ◁ g)
    rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- The tensor product of `C~` commutes with the multiplication of both arguments by power
series: `(a • f) ⊗ (b • g) = (a b) • (f ⊗ g)`. -/
theorem linearTensorCategory_tensorHom_smul_smul (D : FormalDeformation C)
    (a b : PowerSeries K) {X₁ Y₁ X₂ Y₂ : C} (f : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂) :
    (linearTensorCategory K D).1.tensorHom (a • f) (b • g) =
      (a * b) • (linearTensorCategory K D).1.tensorHom f g := by
  rw [(linearTensorCategory_tensorHom_smul K D a f (b • g)).1,
    (linearTensorCategory_tensorHom_smul K D b f g).2, smul_smul]

/-- Tensoring `x · id` with an identity of `C~` gives `x · id`. -/
theorem linearTensorCategory_tensorHom_xId_id (D : FormalDeformation C) (X Y : C) :
    (linearTensorCategory K D).1.tensorHom (xId X) (𝟙 (of Y)) = xId (X ⊗ Y) := by
  change FormalExt.whiskerRight (xId X) Y ≫ FormalExt.whiskerLeft X (𝟙 (of Y)) = _
  rw [FormalExt.whiskerLeft_id, Category.comp_id]
  apply FormalExt.hom_ext
  intro n
  by_cases h : n = 1 <;> simp [FormalExt.whiskerRight, xId, h]

/-- Tensoring an identity of `C~` with `x · id` gives `x · id`. -/
theorem linearTensorCategory_tensorHom_id_xId (D : FormalDeformation C) (X Y : C) :
    (linearTensorCategory K D).1.tensorHom (𝟙 (of X)) (xId Y) = xId (X ⊗ Y) := by
  change FormalExt.whiskerRight (𝟙 (of X)) Y ≫ FormalExt.whiskerLeft X (xId Y) = _
  rw [FormalExt.whiskerRight_id, Category.id_comp]
  apply FormalExt.hom_ext
  intro n
  by_cases h : n = 1 <;> simp [FormalExt.whiskerLeft, xId, h]

/-- The tensor product of `C~` commutes with multiplication by `x` in its first argument. -/
theorem linearTensorCategory_tensorHom_xId_comp_left (D : FormalDeformation C) {X₁ Y₁ X₂ Y₂ : C}
    (f : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂) :
    (linearTensorCategory K D).1.tensorHom (xId X₁ ≫ f) g =
      xId (X₁ ⊗ X₂) ≫ (linearTensorCategory K D).1.tensorHom f g := by
  rw [← linearTensorCategory_tensorHom_xId_id K D X₁ X₂]
  have h := FormalExt.tensor_comp (xId X₁) (𝟙 (of X₂)) f g
  rw [Category.id_comp] at h
  exact h.symm

/-- The tensor product of `C~` commutes with multiplication by `x` in its second argument. -/
theorem linearTensorCategory_tensorHom_xId_comp_right (D : FormalDeformation C) {X₁ Y₁ X₂ Y₂ : C}
    (f : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂) :
    (linearTensorCategory K D).1.tensorHom f (xId X₂ ≫ g) =
      xId (X₁ ⊗ X₂) ≫ (linearTensorCategory K D).1.tensorHom f g := by
  rw [← linearTensorCategory_tensorHom_id_xId K D X₁ X₂]
  have h := FormalExt.tensor_comp (𝟙 (of X₁)) (xId X₂) f g
  rw [Category.id_comp] at h
  exact h.symm

/-- In `C~` the tensor product of `x f` with `g` is `x (f ⊗ g)`: multiplying an argument by the
power series `x` shifts the coefficients of the tensor product by one place. -/
theorem linearTensorCategory_tensorHom_X_smul (D : FormalDeformation C) {X₁ Y₁ X₂ Y₂ : C}
    (f : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂) :
    (linearTensorCategory K D).1.tensorHom ((PowerSeries.X : PowerSeries K) • f) g =
      xId (X₁ ⊗ X₂) ≫ (linearTensorCategory K D).1.tensorHom f g := by
  rw [X_smul, linearTensorCategory_tensorHom_xId_comp_left]

/-- In `C~` the tensor product of `c f` with `g`, for a constant `c` of `K`, is taken
coefficientwise: constants act on the tensor product as they do in `C`. -/
theorem linearTensorCategory_tensorHom_C_smul_apply (D : FormalDeformation C) (c : K)
    {X₁ Y₁ X₂ Y₂ : C} (f : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂) (n : ℕ) :
    (linearTensorCategory K D).1.tensorHom ((PowerSeries.C c : PowerSeries K) • f) g n =
      c • (linearTensorCategory K D).1.tensorHom f g n := by
  rw [(linearTensorCategory_tensorHom_smul K D (PowerSeries.C c) f g).1]
  exact C_smul_apply K c _ n

/-- In `C~` the tensor product of `a f` with `g`, for a power series `a = ∑ aₙ xⁿ` and morphisms
`f`, `g` of `C`, is the series `∑ aₙ (f ⊗ g) xⁿ`. -/
theorem linearTensorCategory_tensorHom_smul_const_apply (D : FormalDeformation C)
    (a : PowerSeries K) {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (n : ℕ) :
    (linearTensorCategory K D).1.tensorHom (a • const f) (const g) n =
      PowerSeries.coeff n a • MonoidalCategoryStruct.tensorHom f g := by
  rw [(linearTensorCategory_tensorHom_smul K D a (const f) (const g)).1,
    linearTensorCategory_tensorHom_const]
  exact smul_const_apply K a _ n

/-! ### Reduction modulo `x` -/

/-- The constant term of the associator of `C~` is the associator of `C`. -/
theorem linearTensorCategory_associator_hom_zero (D : FormalDeformation C) (X Y Z : C) :
    ((linearTensorCategory K D).1.associator (of X) (of Y) (of Z)).hom 0 = (α_ X Y Z).hom :=
  D.assoc_zero X Y Z

/-- The constant terms of the unitors of `C~` are the unitors of `C`. -/
theorem linearTensorCategory_unitors_hom_zero (D : FormalDeformation C) (X : C) :
    ((linearTensorCategory K D).1.leftUnitor (of X)).hom 0 = (λ_ X).hom ∧
      ((linearTensorCategory K D).1.rightUnitor (of X)).hom 0 = (ρ_ X).hom :=
  ⟨D.leftUnitor_zero X, D.rightUnitor_zero X⟩

/-- Reduction modulo `x`: the functor from the formal extension to `C` which takes the constant
term of a series. -/
@[reducible] def reduction (C : Type u) [Category.{v} C] [Preadditive C] : FormalExt C ⥤ C where
  obj X := X.as
  map f := f 0
  map_id _ := rfl
  map_comp f g := FormalExt.comp_apply_zero f g

/-- Reduction modulo `x` is a strict monoidal functor from `C~` to `C`: it has a monoidal
structure whose unit and tensor comparison morphisms are identities. In particular it sends the
tensor product and the constraints of `C~` to those of `C`. -/
theorem exists_reduction_monoidal_strict (D : FormalDeformation C) :
    ∃ m : @Functor.Monoidal (FormalExt C) _ (linearTensorCategory K D).1 C _ _ (reduction C),
      @Functor.LaxMonoidal.ε (FormalExt C) _ (linearTensorCategory K D).1 C _ _ (reduction C)
          m.toLaxMonoidal = 𝟙 (𝟙_ C) ∧
        ∀ X Y : C, @Functor.LaxMonoidal.μ (FormalExt C) _ (linearTensorCategory K D).1 C _ _
          (reduction C) m.toLaxMonoidal (of X) (of Y) = 𝟙 (X ⊗ Y) := by
  let _ := (linearTensorCategory K D).1
  let h : (reduction C).CoreMonoidal :=
    { εIso := Iso.refl _
      μIso := fun X Y => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f X' => by
        change f 0 ▷ X'.as ≫ 𝟙 _ = 𝟙 _ ≫ f 0 ▷ X'.as
        rw [Category.comp_id, Category.id_comp]
      μIso_hom_natural_right := fun {X Y} X' f => by
        change X'.as ◁ f 0 ≫ 𝟙 _ = 𝟙 _ ≫ X'.as ◁ f 0
        rw [Category.comp_id, Category.id_comp]
      associativity := fun X Y Z => by
        change 𝟙 (X.as ⊗ Y.as) ▷ Z.as ≫ 𝟙 _ ≫ (D.assoc X.as Y.as Z.as).hom 0 =
          (α_ X.as Y.as Z.as).hom ≫ X.as ◁ 𝟙 (Y.as ⊗ Z.as) ≫ 𝟙 _
        rw [D.assoc_zero]
        simp
      left_unitality := fun X => by
        change (λ_ X.as).hom = 𝟙 (𝟙_ C) ▷ X.as ≫ 𝟙 _ ≫ (D.leftUnitor X.as).hom 0
        rw [D.leftUnitor_zero]
        simp
      right_unitality := fun X => by
        change (ρ_ X.as).hom = X.as ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (D.rightUnitor X.as).hom 0
        rw [D.rightUnitor_zero]
        simp }
  exact ⟨h.toMonoidal, rfl, fun X Y => rfl⟩

/-! ### The deformation and its tensor category -/

/-- Two formal deformations with the same associators and unitors are equal. -/
theorem eq_of_hom_eq {D D' : FormalDeformation C}
    (ha : ∀ X Y Z : C, (D.assoc X Y Z).hom = (D'.assoc X Y Z).hom)
    (hl : ∀ X : C, (D.leftUnitor X).hom = (D'.leftUnitor X).hom)
    (hr : ∀ X : C, (D.rightUnitor X).hom = (D'.rightUnitor X).hom) : D = D' := by
  obtain ⟨a, _, _, l, _, _, r, _, _, _, _⟩ := D
  obtain ⟨a', _, _, l', _, _, r', _, _, _, _⟩ := D'
  have e1 : a = a' := by
    funext X Y Z
    exact Iso.ext (ha X Y Z)
  have e2 : l = l' := by
    funext X
    exact Iso.ext (hl X)
  have e3 : r = r' := by
    funext X
    exact Iso.ext (hr X)
  subst e1 e2 e3
  rfl

/-- The tensor category of a formal deformation determines the deformation. -/
theorem linearTensorCategory_injective :
    Function.Injective (linearTensorCategory K : FormalDeformation C → _) := by
  intro D D' h
  have h0 : (linearTensorCategory K D).1 = (linearTensorCategory K D').1 :=
    congrArg Subtype.val h
  have h1 : D.assoc = D'.assoc :=
    eq_of_heq (congr_arg_heq
      (fun M : MonoidalCategory (FormalExt C) => @MonoidalCategoryStruct.associator _ _ M.1) h0)
  have h2 : D.leftUnitor = D'.leftUnitor :=
    eq_of_heq (congr_arg_heq
      (fun M : MonoidalCategory (FormalExt C) => @MonoidalCategoryStruct.leftUnitor _ _ M.1) h0)
  have h3 : D.rightUnitor = D'.rightUnitor :=
    eq_of_heq (congr_arg_heq
      (fun M : MonoidalCategory (FormalExt C) => @MonoidalCategoryStruct.rightUnitor _ _ M.1) h0)
  exact eq_of_hom_eq (fun X Y Z => by rw [h1]) (fun X => by rw [h2]) (fun X => by rw [h3])

/-- The tensor category of the trivial deformation has the constraints of `C`, as constant
series. -/
theorem linearTensorCategory_trivial_associator (X Y Z : C) :
    (linearTensorCategory K (trivial C)).1.associator (of X) (of Y) (of Z) = constIso (α_ X Y Z) ∧
      (linearTensorCategory K (trivial C)).1.leftUnitor (of X) = constIso (λ_ X) ∧
      (linearTensorCategory K (trivial C)).1.rightUnitor (of X) = constIso (ρ_ X) :=
  ⟨rfl, rfl, rfl⟩

/-- The constant series are a strict monoidal inclusion of `C` in `C~` exactly for the trivial
deformation: the inclusion functor has a monoidal structure whose unit and tensor comparison
morphisms are identities if and only if `D` is the trivial deformation. -/
theorem exists_constFunctor_monoidal_strict_iff (D : FormalDeformation C) :
    (∃ m : @Functor.Monoidal C _ _ (FormalExt C) _ (linearTensorCategory K D).1
        (Sanity.constFunctor C),
      @Functor.LaxMonoidal.ε C _ _ (FormalExt C) _ (linearTensorCategory K D).1
          (Sanity.constFunctor C) m.toLaxMonoidal = 𝟙 (of (𝟙_ C)) ∧
        ∀ X Y : C, @Functor.LaxMonoidal.μ C _ _ (FormalExt C) _ (linearTensorCategory K D).1
          (Sanity.constFunctor C) m.toLaxMonoidal X Y = 𝟙 (of (X ⊗ Y))) ↔
      D = trivial C := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := Sanity.eq_trivial_of_isStrictInclusion D h
    exact eq_of_hom_eq h1 h2 h3
  · rintro rfl
    exact Sanity.trivial_isStrictInclusion C

/-- The identity functor of the formal extension is monoidal from the tensor category of `D` to
that of `D'` by comparison isomorphisms whose constant terms are identities. -/
def IsMonoidalIdentity (D D' : FormalDeformation C) : Prop :=
  ∃ m : @Functor.CoreMonoidal (FormalExt C) _ (linearTensorCategory K D).1 (FormalExt C) _
      (linearTensorCategory K D').1 (𝟭 (FormalExt C)),
    (@Functor.CoreMonoidal.εIso (FormalExt C) _ (linearTensorCategory K D).1 (FormalExt C) _
        (linearTensorCategory K D').1 (𝟭 (FormalExt C)) m).hom 0 = 𝟙 (𝟙_ C) ∧
      ∀ X Y : C, (@Functor.CoreMonoidal.μIso (FormalExt C) _ (linearTensorCategory K D).1
        (FormalExt C) _ (linearTensorCategory K D').1 (𝟭 (FormalExt C)) m (of X) (of Y)).hom 0 =
          𝟙 (X ⊗ Y)

/-- Two formal deformations are equivalent exactly when the identity functor of the formal
extension is monoidal from the tensor category of the first to that of the second, by
comparison isomorphisms whose constant terms are identities. -/
theorem isEquivalent_iff_isMonoidalIdentity (D D' : FormalDeformation C) :
    D.IsEquivalent D' ↔ IsMonoidalIdentity K D D' := by
  constructor
  · rintro ⟨μ, ε, hμ, hε, hnat, hassoc, hl, hr⟩
    refine ⟨@Functor.CoreMonoidal.mk (FormalExt C) _ (Sanity.monoidalCategory D)
      (FormalExt C) _ (Sanity.monoidalCategory D') (𝟭 (FormalExt C)) ε
      (fun X Y => μ X.as Y.as) ?_ ?_ ?_ ?_ ?_, hε, fun X Y => hμ X Y⟩
    · intro X Y f X'
      exact FormalExt.natural_whiskerRight (fun X Y => (μ X Y).hom) hnat (X := X.as) (Y := Y.as)
        f X'.as
    · intro X Y X' f
      exact FormalExt.natural_whiskerLeft (fun X Y => (μ X Y).hom) hnat X'.as (Y := X.as)
        (Z := Y.as) f
    · intro X Y Z
      exact hassoc X.as Y.as Z.as
    · intro X
      exact hl X.as
    · intro X
      exact hr X.as
  · rintro ⟨m, hε, hμ⟩
    refine ⟨fun X Y => @Functor.CoreMonoidal.μIso (FormalExt C) _
        (Sanity.monoidalCategory D) (FormalExt C) _ (Sanity.monoidalCategory D')
        (𝟭 (FormalExt C)) m (of X) (of Y),
      @Functor.CoreMonoidal.εIso (FormalExt C) _ (Sanity.monoidalCategory D)
        (FormalExt C) _ (Sanity.monoidalCategory D') (𝟭 (FormalExt C)) m, hμ, hε,
      ?_, ?_, ?_, ?_⟩
    · intro X₁ X₂ Y₁ Y₂ f g
      have e : const (MonoidalCategoryStruct.tensorHom f g) =
          FormalExt.whiskerRight (const f) X₂ ≫ FormalExt.whiskerLeft Y₁ (const g) := by
        rw [whiskerRight_const, whiskerLeft_const, ← const_comp,
          ← MonoidalCategory.tensorHom_def]
      have h1 := @Functor.CoreMonoidal.μIso_hom_natural_left (FormalExt C) _
        (Sanity.monoidalCategory D) (FormalExt C) _ (Sanity.monoidalCategory D')
        (𝟭 (FormalExt C)) m (of X₁) (of Y₁) (const f) (of X₂)
      have h2 := @Functor.CoreMonoidal.μIso_hom_natural_right (FormalExt C) _
        (Sanity.monoidalCategory D) (FormalExt C) _ (Sanity.monoidalCategory D')
        (𝟭 (FormalExt C)) m (of X₂) (of Y₂) (of Y₁) (const g)
      rw [e, Category.assoc]
      exact (congrArg (fun t => FormalExt.whiskerRight (const f) X₂ ≫ t) h2).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun t => t ≫ FormalExt.whiskerLeft Y₁ (const g)) h1).trans
            (Category.assoc _ _ _)))
    · intro X Y Z
      exact @Functor.CoreMonoidal.associativity (FormalExt C) _
        (Sanity.monoidalCategory D) (FormalExt C) _ (Sanity.monoidalCategory D')
        (𝟭 (FormalExt C)) m (of X) (of Y) (of Z)
    · intro X
      exact @Functor.CoreMonoidal.left_unitality (FormalExt C) _
        (Sanity.monoidalCategory D) (FormalExt C) _ (Sanity.monoidalCategory D')
        (𝟭 (FormalExt C)) m (of X)
    · intro X
      exact @Functor.CoreMonoidal.right_unitality (FormalExt C) _
        (Sanity.monoidalCategory D) (FormalExt C) _ (Sanity.monoidalCategory D')
        (𝟭 (FormalExt C)) m (of X)

end General

/-! ### Formal deformations of a tensor product functor -/

section Series

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The constant term of the tensor product of two series is the tensor product of their
constant terms. -/
theorem tensorSeries_apply_zero (T : C ⥤ C ⥤ C) {X₁ Y₁ X₂ Y₂ : C} (f : of X₁ ⟶ of Y₁)
    (g : of X₂ ⟶ of Y₂) :
    tensorSeries T f g 0 = (T.map (f 0)).app X₂ ≫ (T.obj Y₁).map (g 0) := by
  simp [tensorSeries]

/-- For a tensor product that is additive in each argument, the tensor product of series is the
composite of the coefficientwise tensor products with the two objects. -/
theorem tensorSeries_comp_of_additive (T : C ⥤ C ⥤ C) [∀ X : C, (T.obj X).Additive]
    [∀ Z : C, (T.flip.obj Z).Additive] {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (f₁ : of X₁ ⟶ of Y₁)
    (g₁ : of Y₁ ⟶ of Z₁) (f₂ : of X₂ ⟶ of Y₂) (g₂ : of Y₂ ⟶ of Z₂) :
    tensorSeries T (f₁ ≫ g₁) (f₂ ≫ g₂) = tensorSeries T f₁ f₂ ≫ tensorSeries T g₁ g₂ := by
  -- the two coefficientwise tensor products with an object, as series
  let R : ∀ {X Y : C} (_ : of X ⟶ of Y) (Z : C), of ((T.obj X).obj Z) ⟶ of ((T.obj Y).obj Z) :=
    fun f Z n => (T.flip.obj Z).map (f n)
  let L : ∀ (X : C) {Y Z : C} (_ : of Y ⟶ of Z), of ((T.obj X).obj Y) ⟶ of ((T.obj X).obj Z) :=
    fun X _ _ g n => (T.obj X).map (g n)
  have hRL : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂),
      tensorSeries T f g = R f X₂ ≫ L Y₁ g := fun f g => rfl
  have hR : ∀ {X Y Z : C} (f : of X ⟶ of Y) (g : of Y ⟶ of Z) (W : C),
      R (f ≫ g) W = R f W ≫ R g W := by
    intro X Y Z f g W
    apply FormalExt.hom_ext
    intro n
    change (T.flip.obj W).map (∑ p ∈ Finset.antidiagonal n, f p.1 ≫ g p.2) =
      ∑ p ∈ Finset.antidiagonal n, (T.flip.obj W).map (f p.1) ≫ (T.flip.obj W).map (g p.2)
    rw [Functor.map_sum]
    exact Finset.sum_congr rfl fun p _ => Functor.map_comp _ _ _
  have hL : ∀ (W : C) {X Y Z : C} (f : of X ⟶ of Y) (g : of Y ⟶ of Z),
      L W (f ≫ g) = L W f ≫ L W g := by
    intro W X Y Z f g
    apply FormalExt.hom_ext
    intro n
    change (T.obj W).map (∑ p ∈ Finset.antidiagonal n, f p.1 ≫ g p.2) =
      ∑ p ∈ Finset.antidiagonal n, (T.obj W).map (f p.1) ≫ (T.obj W).map (g p.2)
    rw [Functor.map_sum]
    exact Finset.sum_congr rfl fun p _ => Functor.map_comp _ _ _
  have hex : ∀ {W X Y Z : C} (f : of W ⟶ of X) (g : of Y ⟶ of Z),
      L W g ≫ R f Z = R f Y ≫ L X g := by
    intro W X Y Z f g
    apply FormalExt.hom_ext
    intro n
    rw [FormalExt.comp_apply, FormalExt.comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
    apply Finset.sum_congr rfl
    intro p _
    exact (T.map (f p.1)).naturality (g p.2)
  rw [hRL, hRL, hRL, hR, hL, Category.assoc, Category.assoc, ← Category.assoc (L Y₁ f₂),
    hex g₁ f₂, Category.assoc]

/-- For a tensor product that is additive in each argument, the tensor product of two identity
series is the identity series. -/
theorem tensorSeries_id_of_additive (T : C ⥤ C ⥤ C) [∀ X : C, (T.obj X).Additive]
    [∀ Z : C, (T.flip.obj Z).Additive] (X Y : C) :
    tensorSeries T (𝟙 (of X)) (𝟙 (of Y)) = 𝟙 (of ((T.obj X).obj Y)) := by
  apply FormalExt.hom_ext
  intro n
  change ∑ p ∈ Finset.antidiagonal n,
    (T.flip.obj Y).map ((𝟙 (of X) : of X ⟶ of X) p.1) ≫
      (T.obj X).map ((𝟙 (of Y) : of Y ⟶ of Y) p.2) = _
  rw [FormalExt.id_apply]
  by_cases h : n = 0
  · subst h
    simp [FormalExt.id_apply]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := by omega
      rw [FormalExt.id_apply, FormalExt.id_apply, if_neg h2, Functor.map_zero,
        Limits.comp_zero]
    · rw [FormalExt.id_apply, if_neg h1, Functor.map_zero, Limits.zero_comp]

/-- The associativity isomorphism `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` of `C` at three objects. -/
def assocApp {T : C ⥤ C ⥤ C} (α : bifunctorComp₁₂ T T ≅ bifunctorComp₂₃ T T) (X Y Z : C) :
    (T.obj ((T.obj X).obj Y)).obj Z ≅ (T.obj X).obj ((T.obj Y).obj Z) :=
  ((α.app X).app Y).app Z

/-- The left unit isomorphism `I ⊗ X ≅ X` of `C` at an object. -/
def leftUnitorApp {T : C ⥤ C ⥤ C} (u : TensorUnit T) (X : C) : (T.obj u.1).obj X ≅ X :=
  u.2.1.app X

/-- The right unit isomorphism `X ⊗ I ≅ X` of `C` at an object. -/
def rightUnitorApp {T : C ⥤ C ⥤ C} (u : TensorUnit T) (X : C) : (T.obj X).obj u.1 ≅ X :=
  u.2.2.app X

variable (K : Type w) [Field K] [Linear K C] {T : C ⥤ C ⥤ C}
  {α : bifunctorComp₁₂ T T ≅ bifunctorComp₂₃ T T} {U : Option (TensorUnit T)}

/-- Modulo `x`, the associativity isomorphism of a formal deformation and its inverse are the
associativity isomorphism of `C` and its inverse. -/
theorem assoc_zero_eq (D : FormalSeriesDeformation K T α U) (X Y Z : C) :
    (D.assoc X Y Z).hom 0 = (assocApp α X Y Z).hom ∧
      (D.assoc X Y Z).inv 0 = (assocApp α X Y Z).inv := by
  have h : isoZero (D.assoc X Y Z) = assocApp α X Y Z := Iso.ext (D.assoc_zero X Y Z)
  exact ⟨D.assoc_zero X Y Z, congrArg Iso.inv h⟩

/-- A tensor product has a formal deformation only if its associativity isomorphism satisfies
the pentagon identity: this is the pentagon identity of the deformation modulo `x`. -/
theorem pentagon_zero (D : FormalSeriesDeformation K T α U) (W X Y Z : C) :
    (T.map (assocApp α W X Y).hom).app Z ≫ (assocApp α W ((T.obj X).obj Y) Z).hom ≫
        (T.obj W).map (assocApp α X Y Z).hom =
      (assocApp α ((T.obj W).obj X) Y Z).hom ≫ (assocApp α W X ((T.obj Y).obj Z)).hom := by
  have hz : ∀ X Y Z : C, (D.assoc X Y Z).hom 0 = (assocApp α X Y Z).hom := D.assoc_zero
  have h := congrFun (D.pentagon W X Y Z) 0
  rw [comp_apply_zero, comp_apply_zero, comp_apply_zero, tensorSeries_apply_zero,
    tensorSeries_apply_zero, id_apply_zero, id_apply_zero, hz, hz, hz, hz, hz] at h
  simpa using h

/-- A tensor product with a unit has a formal deformation only if the unit isomorphisms satisfy
the triangle identity: this is the triangle identity of the deformation modulo `x`. -/
theorem triangle_zero (D : FormalSeriesDeformation K T α U) (u : TensorUnit T) (hu : u ∈ U)
    (X Y : C) :
    (assocApp α X u.1 Y).hom ≫ (T.obj X).map (leftUnitorApp u Y).hom =
      (T.map (rightUnitorApp u X).hom).app Y := by
  have hz : (D.assoc X u.1 Y).hom 0 = (assocApp α X u.1 Y).hom := D.assoc_zero X u.1 Y
  have hl : (D.leftUnitor u hu Y).hom 0 = (leftUnitorApp u Y).hom := D.leftUnitor_zero u hu Y
  have hr : (D.rightUnitor u hu X).hom 0 = (rightUnitorApp u X).hom :=
    D.rightUnitor_zero u hu X
  have h := congrFun (D.triangle u hu X Y) 0
  rw [comp_apply_zero, tensorSeries_apply_zero, tensorSeries_apply_zero, id_apply_zero,
    id_apply_zero, hz, hl, hr] at h
  simpa using h

/-- A tensor product with a formal deformation is additive in its first argument: this is the
linearity of the tensor product of series, on constant series and modulo `x`. -/
theorem map_add_app (D : FormalSeriesDeformation K T α U) {X Y : C} (f f' : X ⟶ Y) (Z : C) :
    (T.map (f + f')).app Z = (T.map f).app Z + (T.map f').app Z := by
  have h := congrFun (D.tensor_linear_left 1 (const f) (const f') (𝟙 (of Z))) 0
  simp only [one_smul] at h
  have h' : tensorSeries T (const f + const f') (𝟙 (of Z)) 0 =
      tensorSeries T (const f) (𝟙 (of Z)) 0 + tensorSeries T (const f') (𝟙 (of Z)) 0 := h
  have e : (const f + const f' : of X ⟶ of Y) 0 = f + f' := rfl
  rw [tensorSeries_apply_zero, tensorSeries_apply_zero, tensorSeries_apply_zero, e,
    const_apply_zero, const_apply_zero, id_apply_zero] at h'
  simpa using h'

/-- A tensor product with a formal deformation is additive in its second argument. -/
theorem obj_map_add (D : FormalSeriesDeformation K T α U) (X : C) {Y Z : C} (g g' : Y ⟶ Z) :
    (T.obj X).map (g + g') = (T.obj X).map g + (T.obj X).map g' := by
  have h := congrFun (D.tensor_linear_right 1 (𝟙 (of X)) (const g) (const g')) 0
  simp only [one_smul] at h
  have h' : tensorSeries T (𝟙 (of X)) (const g + const g') 0 =
      tensorSeries T (𝟙 (of X)) (const g) 0 + tensorSeries T (𝟙 (of X)) (const g') 0 := h
  have e : (const g + const g' : of Y ⟶ of Z) 0 = g + g' := rfl
  rw [tensorSeries_apply_zero, tensorSeries_apply_zero, tensorSeries_apply_zero, e,
    const_apply_zero, const_apply_zero, id_apply_zero] at h'
  simpa using h'

/-- The tensor product of series of a formal deformation is a functor of two arguments on the
formal extension: it preserves identities and composition. -/
theorem tensorSeries_functorial (D : FormalSeriesDeformation K T α U) :
    (∀ X Y : C, tensorSeries T (𝟙 (of X)) (𝟙 (of Y)) = 𝟙 (of ((T.obj X).obj Y))) ∧
      ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (f₁ : of X₁ ⟶ of Y₁) (g₁ : of Y₁ ⟶ of Z₁) (f₂ : of X₂ ⟶ of Y₂)
        (g₂ : of Y₂ ⟶ of Z₂),
        tensorSeries T (f₁ ≫ g₁) (f₂ ≫ g₂) = tensorSeries T f₁ f₂ ≫ tensorSeries T g₁ g₂ := by
  have : ∀ X : C, (T.obj X).Additive := fun X => ⟨fun {_ _ g g'} => obj_map_add K D X g g'⟩
  have : ∀ Z : C, (T.flip.obj Z).Additive := fun Z => ⟨fun {_ _ f f'} => map_add_app K D f f' Z⟩
  exact ⟨tensorSeries_id_of_additive T,
    fun f₁ g₁ f₂ g₂ => tensorSeries_comp_of_additive T f₁ g₁ f₂ g₂⟩

/-- A formal deformation of a tensor product with a unit is one of the tensor product without
its unit: the unit isomorphisms are forgotten. -/
def forgetUnit (D : FormalSeriesDeformation K T α U) : FormalSeriesDeformation K T α none where
  tensor_linear_left := D.tensor_linear_left
  tensor_linear_right := D.tensor_linear_right
  assoc := D.assoc
  assoc_zero := D.assoc_zero
  assoc_naturality := D.assoc_naturality
  pentagon := D.pentagon
  leftUnitor u hu := absurd hu (Option.not_mem_none u)
  leftUnitor_zero u hu := absurd hu (Option.not_mem_none u)
  leftUnitor_naturality u hu := absurd hu (Option.not_mem_none u)
  rightUnitor u hu := absurd hu (Option.not_mem_none u)
  rightUnitor_zero u hu := absurd hu (Option.not_mem_none u)
  rightUnitor_naturality u hu := absurd hu (Option.not_mem_none u)
  triangle u hu := absurd hu (Option.not_mem_none u)

/-- Without a unit, a formal deformation is its associativity isomorphism: two formal
deformations of a tensor product without unit that have the same associativity isomorphisms
are equal. -/
theorem eq_of_assoc_eq {D D' : FormalSeriesDeformation K T α none}
    (h : ∀ X Y Z : C, D.assoc X Y Z = D'.assoc X Y Z) : D = D' := by
  obtain ⟨a, _, _, _, _, _, l, _, _, r, _, _, _⟩ := D
  obtain ⟨a', _, _, _, _, _, l', _, _, r', _, _, _⟩ := D'
  have e1 : a = a' := by
    funext X Y Z
    exact h X Y Z
  have e2 : l = l' := by
    funext u hu
    exact absurd hu (Option.not_mem_none u)
  have e3 : r = r' := by
    funext u hu
    exact absurd hu (Option.not_mem_none u)
  subst e1 e2 e3
  rfl

/-- With a unit `u`, a formal deformation is its associativity isomorphism and its two unit
isomorphisms. -/
theorem eq_of_assoc_eq_of_unitor_eq {u : TensorUnit T}
    {D D' : FormalSeriesDeformation K T α (some u)}
    (h : ∀ X Y Z : C, D.assoc X Y Z = D'.assoc X Y Z)
    (hl : ∀ X : C, D.leftUnitor u rfl X = D'.leftUnitor u rfl X)
    (hr : ∀ X : C, D.rightUnitor u rfl X = D'.rightUnitor u rfl X) : D = D' := by
  obtain ⟨a, _, _, _, _, _, l, _, _, r, _, _, _⟩ := D
  obtain ⟨a', _, _, _, _, _, l', _, _, r', _, _, _⟩ := D'
  have e1 : a = a' := by
    funext X Y Z
    exact h X Y Z
  have e2 : l = l' := by
    funext v hv X
    obtain rfl : u = v := Option.mem_some_iff.mp hv
    exact hl X
  have e3 : r = r' := by
    funext v hv X
    obtain rfl : u = v := Option.mem_some_iff.mp hv
    exact hr X
  subst e1 e2 e3
  rfl

/-- The projection `(X, Y) ↦ X` is not a tensor product with a formal deformation, whatever
isomorphism and unit are proposed for it, as soon as some object of `C` is not zero: the
extension of this projection to power series is not additive in its second argument. -/
theorem isEmpty_const (X : C) (hX : 𝟙 X ≠ 0)
    (α : bifunctorComp₁₂ (Functor.const C) (Functor.const C) ≅
      bifunctorComp₂₃ (Functor.const C) (Functor.const C))
    (U : Option (TensorUnit (Functor.const C))) :
    IsEmpty (FormalSeriesDeformation K (Functor.const C) α U) := by
  refine ⟨fun D => hX ?_⟩
  have h := congrFun (D.tensor_linear_right 1 (𝟙 (of X)) (𝟙 (of X)) (𝟙 (of X))) 0
  simp only [one_smul] at h
  have h' : tensorSeries (Functor.const C) (𝟙 (of X)) (𝟙 (of X) + 𝟙 (of X)) 0 =
      tensorSeries (Functor.const C) (𝟙 (of X)) (𝟙 (of X)) 0 +
        tensorSeries (Functor.const C) (𝟙 (of X)) (𝟙 (of X)) 0 := h
  rw [tensorSeries_apply_zero, tensorSeries_apply_zero, id_apply_zero] at h'
  simpa using h'

end Series

section Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The unit object of a monoidal category with its two unitors, as a unit for its tensor
product functor. -/
def monoidalUnit (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    TensorUnit (curriedTensor C) :=
  ⟨𝟙_ C, leftUnitorNatIso C, rightUnitorNatIso C⟩

omit [MonoidalPreadditive C] in
/-- For the tensor product functor of a monoidal category, the tensor product of two series is
the composite of the two coefficientwise whiskerings. -/
theorem tensorSeries_curriedTensor {X₁ Y₁ X₂ Y₂ : C} (f : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂) :
    tensorSeries (curriedTensor C) f g =
      FormalExt.whiskerRight f X₂ ≫ FormalExt.whiskerLeft Y₁ g :=
  rfl

/-- For the tensor product functor of a monoidal category, the tensor product of two series is
their tensor product in the monoidal category of any formal deformation of the constraints. -/
theorem tensorSeries_eq_tensorHom (D : FormalDeformation C) {X₁ Y₁ X₂ Y₂ : C}
    (f : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂) :
    tensorSeries (curriedTensor C) f g = (Sanity.monoidalCategory D).tensorHom f g :=
  rfl

omit [MonoidalPreadditive C] in
/-- The coefficients of the tensor product of two series:
`(f ⊗ g)ₙ = ∑_{i + j = n} fᵢ ⊗ gⱼ`. -/
theorem tensorSeries_apply {X₁ Y₁ X₂ Y₂ : C} (f : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂) (n : ℕ) :
    tensorSeries (curriedTensor C) f g n =
      ∑ p ∈ Finset.antidiagonal n, MonoidalCategoryStruct.tensorHom (f p.1) (g p.2) :=
  Finset.sum_congr rfl fun p _ => (MonoidalCategory.tensorHom_def (f p.1) (g p.2)).symm

/-- Tensoring a series with an identity on the right is whiskering it coefficientwise. -/
theorem tensorSeries_id_right {X Y : C} (f : of X ⟶ of Y) (Z : C) :
    tensorSeries (curriedTensor C) f (𝟙 (of Z)) = FormalExt.whiskerRight f Z := by
  rw [tensorSeries_curriedTensor, FormalExt.whiskerLeft_id, Category.comp_id]

/-- Tensoring a series with an identity on the left is whiskering it coefficientwise. -/
theorem tensorSeries_id_left (W : C) {X Y : C} (g : of X ⟶ of Y) :
    tensorSeries (curriedTensor C) (𝟙 (of W)) g = FormalExt.whiskerLeft W g := by
  rw [tensorSeries_curriedTensor, FormalExt.whiskerRight_id, Category.id_comp]

/-- The tensor product of two constant series is the constant series of the tensor product in
`C`: the tensor product of series extends that of `C`. -/
theorem tensorSeries_const {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorSeries (curriedTensor C) (const f) (const g) =
      const (MonoidalCategoryStruct.tensorHom f g) := by
  rw [tensorSeries_curriedTensor, whiskerRight_const, whiskerLeft_const, ← const_comp,
    MonoidalCategory.tensorHom_def]

/-- The tensor product of `x · id` with `x · id` is `x² · id`: its coefficient of `x²` is the
identity. -/
theorem tensorSeries_xId_xId_two (X Y : C) :
    tensorSeries (curriedTensor C) (xId X) (xId Y) 2 = 𝟙 (X ⊗ Y) := by
  rw [tensorSeries_apply]
  have h : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  rw [h]
  simp [xId]

variable (K : Type w) [Field K] [Linear K C] [MonoidalLinear K C]

/-- For the tensor product functor of a `K`-linear monoidal category, the tensor product of
series is `K[[x]]`-linear in the first argument. -/
theorem tensorSeries_linear_left (a : PowerSeries K) {X₁ Y₁ X₂ Y₂ : C}
    (f f' : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂) :
    tensorSeries (curriedTensor C) (a • f + f') g =
      a • tensorSeries (curriedTensor C) f g + tensorSeries (curriedTensor C) f' g := by
  have hadd : FormalExt.whiskerRight (a • f + f') X₂ =
      FormalExt.whiskerRight (a • f) X₂ + FormalExt.whiskerRight f' X₂ :=
    hom_ext fun n => MonoidalPreadditive.add_whiskerRight _ _
  rw [tensorSeries_curriedTensor, tensorSeries_curriedTensor, tensorSeries_curriedTensor, hadd,
    whiskerRight_smul, Preadditive.add_comp, Linear.smul_comp]

/-- For the tensor product functor of a `K`-linear monoidal category, the tensor product of
series is `K[[x]]`-linear in the second argument. -/
theorem tensorSeries_linear_right (a : PowerSeries K) {X₁ Y₁ X₂ Y₂ : C}
    (f : of X₁ ⟶ of Y₁) (g g' : of X₂ ⟶ of Y₂) :
    tensorSeries (curriedTensor C) f (a • g + g') =
      a • tensorSeries (curriedTensor C) f g + tensorSeries (curriedTensor C) f g' := by
  have hadd : FormalExt.whiskerLeft Y₁ (a • g + g') =
      FormalExt.whiskerLeft Y₁ (a • g) + FormalExt.whiskerLeft Y₁ g' :=
    hom_ext fun n => MonoidalPreadditive.whiskerLeft_add _ _
  rw [tensorSeries_curriedTensor, tensorSeries_curriedTensor, tensorSeries_curriedTensor, hadd,
    whiskerLeft_smul, Preadditive.comp_add, Linear.comp_smul]

/-- A formal deformation of the constraints of a `K`-linear monoidal category, as a formal
deformation of its tensor product functor with its associator and its unit. -/
def toSeries (D : FormalDeformation C) :
    FormalSeriesDeformation K (curriedTensor C) (curriedAssociatorNatIso C)
      (some (monoidalUnit C)) where
  tensor_linear_left := tensorSeries_linear_left K
  tensor_linear_right := tensorSeries_linear_right K
  assoc := D.assoc
  assoc_zero := D.assoc_zero
  assoc_naturality f₁ f₂ f₃ :=
    assoc_naturality_series (fun X Y Z => (D.assoc X Y Z).hom) D.assoc_naturality f₁ f₂ f₃
  pentagon W X Y Z := by
    rw [tensorSeries_id_right, tensorSeries_id_left]
    exact D.pentagon W X Y Z
  leftUnitor u hu := by
    obtain rfl : monoidalUnit C = u := Option.mem_some_iff.mp hu
    exact D.leftUnitor
  leftUnitor_zero u hu X := by
    obtain rfl : monoidalUnit C = u := Option.mem_some_iff.mp hu
    exact D.leftUnitor_zero X
  leftUnitor_naturality u hu {X Y} f := by
    obtain rfl : monoidalUnit C = u := Option.mem_some_iff.mp hu
    rw [tensorSeries_id_left]
    exact series_naturality (D.leftUnitor X).hom (D.leftUnitor Y).hom
      (FormalExt.whiskerLeft (𝟙_ C) f) f (fun i => D.leftUnitor_naturality (f i))
  rightUnitor u hu := by
    obtain rfl : monoidalUnit C = u := Option.mem_some_iff.mp hu
    exact D.rightUnitor
  rightUnitor_zero u hu X := by
    obtain rfl : monoidalUnit C = u := Option.mem_some_iff.mp hu
    exact D.rightUnitor_zero X
  rightUnitor_naturality u hu {X Y} f := by
    obtain rfl : monoidalUnit C = u := Option.mem_some_iff.mp hu
    rw [tensorSeries_id_right]
    exact series_naturality (D.rightUnitor X).hom (D.rightUnitor Y).hom
      (FormalExt.whiskerRight f (𝟙_ C)) f (fun i => D.rightUnitor_naturality (f i))
  triangle u hu X Y := by
    obtain rfl : monoidalUnit C = u := Option.mem_some_iff.mp hu
    rw [tensorSeries_id_right, tensorSeries_id_left]
    exact D.triangle X Y

variable {K} in
/-- A formal deformation of the tensor product functor of a monoidal category with its
associator and its unit, as a formal deformation of its constraints: naturality is kept for
constant series only. -/
def toFormalDeformation
    (D : FormalSeriesDeformation K (curriedTensor C) (curriedAssociatorNatIso C)
      (some (monoidalUnit C))) : FormalDeformation C where
  assoc := D.assoc
  assoc_zero := D.assoc_zero
  assoc_naturality f₁ f₂ f₃ := by
    have h := D.assoc_naturality (const f₁) (const f₂) (const f₃)
    rwa [tensorSeries_const, tensorSeries_const, tensorSeries_const, tensorSeries_const] at h
  leftUnitor := D.leftUnitor (monoidalUnit C) rfl
  leftUnitor_zero := D.leftUnitor_zero (monoidalUnit C) rfl
  leftUnitor_naturality f := by
    have h := D.leftUnitor_naturality (monoidalUnit C) rfl (const f)
    rwa [tensorSeries_id_left, whiskerLeft_const] at h
  rightUnitor := D.rightUnitor (monoidalUnit C) rfl
  rightUnitor_zero := D.rightUnitor_zero (monoidalUnit C) rfl
  rightUnitor_naturality f := by
    have h := D.rightUnitor_naturality (monoidalUnit C) rfl (const f)
    rwa [tensorSeries_id_right, whiskerRight_const] at h
  pentagon W X Y Z := by
    have h := D.pentagon W X Y Z
    rwa [tensorSeries_id_right, tensorSeries_id_left] at h
  triangle X Y := by
    have h := D.triangle (monoidalUnit C) rfl X Y
    rwa [tensorSeries_id_right, tensorSeries_id_left] at h

/-- For a monoidal category `C` that is linear over `K`, with its tensor product functor, its
associator and its unit, the formal deformations are the formal deformations of the
constraints of `C` (`TensorCat.FormalDeformation`): there is a bijection between the two which
keeps the associativity isomorphisms and the two unit isomorphisms. -/
theorem exists_equiv_formalDeformation :
    ∃ e : FormalSeriesDeformation K (curriedTensor C) (curriedAssociatorNatIso C)
        (some (monoidalUnit C)) ≃ FormalDeformation C,
      ∀ D, (∀ X Y Z : C, (e D).assoc X Y Z = D.assoc X Y Z) ∧
        (∀ X : C, (e D).leftUnitor X = D.leftUnitor (monoidalUnit C) rfl X) ∧
        ∀ X : C, (e D).rightUnitor X = D.rightUnitor (monoidalUnit C) rfl X := by
  refine ⟨⟨toFormalDeformation, toSeries K, fun D => ?_, fun D => ?_⟩,
    fun D => ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
  · exact eq_of_assoc_eq_of_unitor_eq K (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · exact eq_of_hom_eq (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

end Monoidal

/-! ### Examples -/

/-- Vector spaces over `ℚ` have a formal deformation whose tensor category has a left unitor
with a linear term at the unit object; this tensor category differs from that of the trivial
deformation, although the two deformations are equivalent. -/
theorem moduleCat_exists_linearTensorCategory_ne :
    ∃ D : FormalDeformation (ModuleCat.{0} ℚ),
      ((linearTensorCategory ℚ D).1.leftUnitor (of (𝟙_ (ModuleCat.{0} ℚ)))).hom 1 ≠ 0 ∧
      linearTensorCategory ℚ D ≠ linearTensorCategory ℚ (trivial (ModuleCat.{0} ℚ)) ∧
      D.IsEquivalent (trivial (ModuleCat.{0} ℚ)) := by
  obtain ⟨D, h1, h0, he⟩ := Sanity.moduleCat_exists_ne_trivial
  refine ⟨D, h1, fun h => h1 ?_, he⟩
  rw [linearTensorCategory_injective ℚ h]
  exact h0

/-- The graded points over `ℕ³` have a formal deformation whose tensor category has the
associator with power series `(1 + X) ^ (a₁ b₂ c₃)` at the objects `a`, `b`, `c`; the identity
functor is not monoidal from this tensor category to that of the trivial deformation by
comparison isomorphisms that are identities modulo `x`. -/
theorem cube_exists_linearTensorCategory :
    ∃ D : FormalDeformation (GradedPt ℚ (MonoidHom.id (Multiplicative (ℕ × ℕ × ℕ)))),
      (∀ x y z, series ((linearTensorCategory ℚ D).1.associator (of x) (of y) (of z)).hom =
        (1 + PowerSeries.X) ^ cubeExp x y z) ∧
      ¬ IsMonoidalIdentity ℚ D (trivial _) := by
  obtain ⟨D, hD, -, -⟩ := Sanity.cube_exists
  refine ⟨D, hD, fun h => ?_⟩
  exact Sanity.cube_not_isEquivalent_trivial D hD
    ((isEquivalent_iff_isMonoidalIdentity ℚ D (trivial _)).2 h)

/-- Vector spaces over `ℚ`, with their tensor product, associator and unit, have a formal
deformation whose left unit isomorphism has a linear term at the unit object. -/
theorem moduleCat_exists_leftUnitor_ne :
    ∃ D : FormalSeriesDeformation ℚ (curriedTensor (ModuleCat.{0} ℚ))
        (curriedAssociatorNatIso (ModuleCat.{0} ℚ)) (some (monoidalUnit (ModuleCat.{0} ℚ))),
      (D.leftUnitor (monoidalUnit (ModuleCat.{0} ℚ)) rfl (𝟙_ (ModuleCat.{0} ℚ))).hom 1 ≠ 0 := by
  obtain ⟨D, h1, -, -⟩ := Sanity.moduleCat_exists_ne_trivial
  exact ⟨toSeries ℚ D, h1⟩

/-- The graded points over `ℕ³`, with their tensor product and associator and without their
unit, have a formal deformation whose associativity isomorphism has the power series
`(1 + X) ^ (a₁ b₂ c₃)` at the objects `a`, `b`, `c`. -/
theorem cube_exists_none :
    ∃ D : FormalSeriesDeformation ℚ
        (curriedTensor (GradedPt ℚ (MonoidHom.id (Multiplicative (ℕ × ℕ × ℕ)))))
        (curriedAssociatorNatIso (GradedPt ℚ (MonoidHom.id (Multiplicative (ℕ × ℕ × ℕ))))) none,
      ∀ x y z, series (D.assoc x y z).hom = (1 + PowerSeries.X) ^ cubeExp x y z := by
  obtain ⟨D, hD, -, -⟩ := Sanity.cube_exists
  exact ⟨forgetUnit ℚ (toSeries ℚ D), hD⟩

/-- The power series of the associativity isomorphism of a formal deformation of graded points,
without their unit, has constant coefficient `1`. -/
theorem constantCoeff_series_assoc {k : Type} [Field k] {O M : Type} [Monoid O] [Monoid M]
    {deg : O →* M}
    (D : FormalSeriesDeformation k (curriedTensor (GradedPt k deg))
      (curriedAssociatorNatIso (GradedPt k deg)) none) (x y z : GradedPt k deg) :
    PowerSeries.constantCoeff (series (D.assoc x y z).hom) = 1 := by
  rw [constantCoeff_series, D.assoc_zero]
  exact val_associator_hom x y z

/-- With a single object (graded points over the trivial monoid, without their unit) the
associativity isomorphism of every formal deformation is undeformed: by the pentagon identity
its power series `a` satisfies `a³ = a²`. -/
theorem unit_none_series_assoc
    (D : FormalSeriesDeformation ℚ (curriedTensor (GradedPt ℚ (MonoidHom.id Unit)))
      (curriedAssociatorNatIso (GradedPt ℚ (MonoidHom.id Unit))) none)
    (x y z : GradedPt ℚ (MonoidHom.id Unit)) : series (D.assoc x y z).hom = 1 := by
  have h := congrArg series (D.pentagon x x x x)
  rw [tensorSeries_id_right, tensorSeries_id_left, series_comp, series_comp, series_comp,
    series_whiskerLeft, series_whiskerRight] at h
  have e : ∀ p q r : GradedPt ℚ (MonoidHom.id Unit),
      series (D.assoc p q r).hom = series (D.assoc x x x).hom := by
    intro p q r
    rw [obj_eq p x, obj_eq q x, obj_eq r x]
  rw [e x (((curriedTensor (GradedPt ℚ (MonoidHom.id Unit))).obj x).obj x) x,
    e (((curriedTensor (GradedPt ℚ (MonoidHom.id Unit))).obj x).obj x) x x,
    e x x (((curriedTensor (GradedPt ℚ (MonoidHom.id Unit))).obj x).obj x)] at h
  rw [e x y z]
  have hu := series_hom_mul_inv (D.assoc x x x)
  calc series (D.assoc x x x).hom
      = series (D.assoc x x x).hom * (series (D.assoc x x x).hom * series (D.assoc x x x).hom) *
          (series (D.assoc x x x).inv * series (D.assoc x x x).inv) := by
        linear_combination (-(series (D.assoc x x x).hom * series (D.assoc x x x).hom *
          series (D.assoc x x x).inv) - series (D.assoc x x x).hom) * hu
    _ = series (D.assoc x x x).hom * series (D.assoc x x x).hom *
          (series (D.assoc x x x).inv * series (D.assoc x x x).inv) := by rw [h]
    _ = 1 := by
        linear_combination (series (D.assoc x x x).hom * series (D.assoc x x x).inv + 1) * hu

end TensorCat.FormalDeformation.MonoidalCategorySanity
