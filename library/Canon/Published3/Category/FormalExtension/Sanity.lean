/-
Tests of the tensor categories of formal deformations.
-/
import Canon.Published3.Category.FormalExtension
import Canon.TensorCat.Deformation.MonoidalCategory.Sanity

/-!
# The tensor category of a formal deformation, tested

Composition multiplies power series: the endomorphism ring of an object is the ring of power series
over its endomorphism ring in `C`.  The morphisms are obtained from those of `C` by extension of
scalars.  The constant series are a faithful functor that misses every series with another
coefficient.  The structure maps are those of the deformation.
-/

namespace Published3.FormalExtensionSanity

open CategoryTheory TensorCat FormalExtension
open scoped MonoidalCategory PowerSeries

universe w v u

section Inclusion

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The inclusion sends a morphism to a series with this constant coefficient and no others. -/
theorem inclusion_coeff {X Y : C} (f : X ⟶ Y) :
    (inclusion C).map f 0 = f ∧ ∀ n, (inclusion C).map f (n + 1) = 0 :=
  ⟨rfl, fun _ => rfl⟩

/-- The inclusion of `C` in the category of power series is faithful. -/
theorem faithful_inclusion : (inclusion C).Faithful :=
  ⟨fun h => congrFun h 0⟩

/-- The inclusion of `C` in the category of power series is full only when all morphisms of `C` are
zero. -/
theorem eq_zero_of_full_inclusion [(inclusion C).Full] {X Y : C} (f : X ⟶ Y) : f = 0 := by
  obtain ⟨g, hg⟩ := (inclusion C).map_surjective (X := X) (Y := Y) fun n => if n = 1 then f else 0
  exact (congrFun hg 1).symm

end Inclusion

variable (K : Type w) [Field K] {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] (D : FormalDeformation C)

/-- An object of `C` as an object of the tensor category of a formal deformation. -/
def obj (X : C) : tensorCategory K D := FormalExt.of X

/-- The objects of the tensor category of a formal deformation are those of `C`, with the same
tensor product and unit object. -/
theorem obj_bijective : Function.Bijective (obj K D) ∧
    (∀ X Y : C, obj K D X ⊗ obj K D Y = obj K D (X ⊗ Y)) ∧
      𝟙_ (tensorCategory K D) = obj K D (𝟙_ C) :=
  ⟨Function.bijective_id, fun _ _ => rfl, rfl⟩

/-- The composite of the power series with coefficients `f n` and `g n` is given by the Cauchy
product. -/
theorem comp_coeff {X Y Z : C} (f : ℕ → (X ⟶ Y)) (g : ℕ → (Y ⟶ Z)) (n : ℕ) :
    CategoryStruct.comp (X := obj K D X) (Y := obj K D Y) (Z := obj K D Z) f g n =
      ∑ p ∈ Finset.antidiagonal n, f p.1 ≫ g p.2 :=
  rfl

/-- The variable `x` multiplies a power series of morphisms by shifting its coefficients. -/
theorem X_smul_coeff {X Y : C} (f : ℕ → (X ⟶ Y)) (n : ℕ) :
    HSMul.hSMul (β := obj K D X ⟶ obj K D Y) (PowerSeries.X : K⟦X⟧) f (n + 1) = f n := by
  have h := FormalDeformation.MonoidalCategorySanity.X_pow_smul_apply K 1 (X := X) f (n + 1)
  rwa [pow_one, if_pos (by omega), Nat.add_sub_cancel] at h

/-- The endomorphism ring of an object `X` is the ring of power series over the endomorphism ring of
`X` in `C`. -/
theorem exists_end_equiv (X : C) : ∃ e : End (obj K D X) ≃+* PowerSeries (End X),
    ∀ (f : ℕ → (X ⟶ X)) n, PowerSeries.coeff n (e f) = f n := by
  let F : End (obj K D X) → ℕ → End X := fun f => f
  refine ⟨{ toFun f := PowerSeries.mk (F f), invFun a := fun n => (PowerSeries.coeff n a : End X),
            left_inv f := ?_, right_inv a := ?_, map_mul' f g := ?_, map_add' f g := ?_ }, ?_⟩
  · funext n
    exact PowerSeries.coeff_mk n (F f)
  · ext n
    exact PowerSeries.coeff_mk n _
  · ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rfl
  · ext n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rfl
  · intro f n
    exact PowerSeries.coeff_mk n (F f)

/-- Extension of scalars: if the morphisms from `X` to `Y` in `C` have a finite basis over `K`, then
its constant series are a basis over `K⟦x⟧` of the morphisms from `X` to `Y` in the tensor category
of a formal deformation. -/
theorem exists_basis {ι : Type*} [Finite ι] (X Y : C) (b : Module.Basis ι K (X ⟶ Y)) :
    ∃ B : Module.Basis ι K⟦X⟧ (obj K D X ⟶ obj K D Y),
      ∀ i, B i = (inclusion C).map (b i) := by
  classical
  have := Fintype.ofFinite ι
  let F : (obj K D X ⟶ obj K D Y) → ℕ → (X ⟶ Y) := fun f => f
  let e : (obj K D X ⟶ obj K D Y) ≃ₗ[K⟦X⟧] (ι → K⟦X⟧) :=
    { toFun f i := PowerSeries.mk fun n => b.repr (F f n) i
      invFun a n := ∑ i, PowerSeries.coeff n (a i) • b i
      map_add' f g := by
        ext i n
        rw [Pi.add_apply, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        exact DFunLike.congr_fun (map_add b.repr (F f n) (F g n)) i
      map_smul' a f := by
        ext i n
        rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_mul,
          PowerSeries.coeff_mk]
        have h : F (a • f) n = ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 a • F f p.2 := rfl
        rw [h, map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [PowerSeries.coeff_mk, map_smul, Finsupp.smul_apply, smul_eq_mul]
      left_inv f := by
        funext n
        simp only [PowerSeries.coeff_mk]
        exact b.sum_repr (F f n)
      right_inv a := by
        ext i n
        have h := congrFun (b.equivFun.apply_symm_apply fun j => PowerSeries.coeff n (a j)) i
        rw [Module.Basis.equivFun_symm_apply] at h
        exact (PowerSeries.coeff_mk n _).trans h }
  refine ⟨Module.Basis.ofEquivFun e, fun i => ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  funext n
  change ∑ j, PowerSeries.coeff n ((Pi.single i 1 : ι → K⟦X⟧) j) • b j = if n = 0 then b i else 0
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, PowerSeries.coeff_one]
    split_ifs
    · exact one_smul K (b i)
    · exact zero_smul K (b i)
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The tensor product of two power series of morphisms is given by the Cauchy product. -/
theorem tensorHom_coeff {X₁ Y₁ X₂ Y₂ : C} (f : ℕ → (X₁ ⟶ Y₁)) (g : ℕ → (X₂ ⟶ Y₂)) (n : ℕ) :
    (tensorCategory K D).monoidalCategory.tensorHom (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂)
      f g n = ∑ p ∈ Finset.antidiagonal n, f p.1 ⊗ₘ g p.2 :=
  FormalDeformation.Sanity.monoidalCategory_tensorHom_apply D f g n

/-- Modulo `x`, the structure maps of the tensor category of a formal deformation are those of
`C`. -/
theorem structure_maps_zero (X Y Z : C) :
    ((tensorCategory K D).monoidalCategory.associator X Y Z).hom 0 = (α_ X Y Z).hom ∧
      ((tensorCategory K D).monoidalCategory.leftUnitor X).hom 0 = (λ_ X).hom ∧
      ((tensorCategory K D).monoidalCategory.rightUnitor X).hom 0 = (ρ_ X).hom :=
  ⟨D.assoc_zero X Y Z, D.leftUnitor_zero X, D.rightUnitor_zero X⟩

variable (C)

/-- For the undeformed structure maps, the inclusion of `C` is a strict monoidal functor. -/
theorem exists_monoidal_inclusion :
    let M := (tensorCategory K (.trivial C)).monoidalCategory
    ∃ m : @Functor.Monoidal C _ _ (FormalExt C) _ M (inclusion C),
      @Functor.LaxMonoidal.ε C _ _ (FormalExt C) _ M (inclusion C) m.toLaxMonoidal =
          𝟙 (FormalExt.of (𝟙_ C)) ∧
        ∀ X Y, @Functor.LaxMonoidal.μ C _ _ (FormalExt C) _ M (inclusion C) m.toLaxMonoidal X Y =
          𝟙 (FormalExt.of (X ⊗ Y)) :=
  FormalDeformation.Sanity.trivial_isStrictInclusion C

/-- There is a formal deformation whose unit isomorphisms are the geometric series
`λ + λ x + λ x² + …` and `ρ + ρ x + ρ x² + …`. -/
theorem exists_geometric_unitors : ∃ D : FormalDeformation C, ∀ (X : C) (n : ℕ),
    ((tensorCategory K D).monoidalCategory.leftUnitor X).hom n = (λ_ X).hom ∧
      ((tensorCategory K D).monoidalCategory.rightUnitor X).hom n = (ρ_ X).hom := by
  obtain ⟨D, -, hl, hr⟩ := FormalDeformation.Sanity.exists_geometric_unitors C
  exact ⟨D, fun X n => ⟨hl X n, hr X n⟩⟩

end Published3.FormalExtensionSanity
