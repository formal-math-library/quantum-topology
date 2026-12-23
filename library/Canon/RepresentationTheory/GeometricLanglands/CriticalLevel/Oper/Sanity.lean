import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Oper
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace CategoryTheory.Functor

variable {C₁ C₂ A₁ A₂ : Type*} [Category C₁] [Category C₂] [Category A₁] [Category A₂]
  [HasShift C₁ ℤ] [HasShift C₂ ℤ]

/-- The shift `[a]` of `Ho(C)` is exact for `(H, H)`: acyclicity asks `H(X[n]) = 0` for every
`n`, so it is stable under shifts (it would not be if only `H(X) = 0` were asked).
Catalogue: rt-def-exact-dg-functor. -/
theorem isExactDG_shiftFunctor (H : C₁ ⥤ A₁) (a : ℤ) : IsExactDG H H (shiftFunctor C₁ a) :=
  fun X hX n => (hX (a + n)).of_iso (H.mapIso ((shiftFunctorAdd C₁ a n).app X).symm)

/-- Every functor into a category on which `H₂` vanishes identically (e.g. the zero category) is
exact: exactness is preservation, not reflection, of acyclic objects.
Catalogue: rt-def-exact-dg-functor. -/
theorem isExactDG_of_forall_isZero (H₁ : C₁ ⥤ A₁) (H₂ : C₂ ⥤ A₂) (G : C₁ ⥤ C₂)
    (h : ∀ Y, IsZero (H₂.obj Y)) : IsExactDG H₁ H₂ G :=
  fun _ _ _ => h _

/-- Non-instance: if every object is `H₁`-acyclic but some `X` has `H(X) ≠ 0`, the identity is not
exact from `(C, H₁)` to `(C, H)`: exactness depends on the cohomological functors, not only on
`G` preserving zero objects.
Catalogue: rt-def-exact-dg-functor. -/
theorem not_isExactDG_id (H₁ H : C₁ ⥤ A₁) (h₁ : ∀ Y, IsZero (H₁.obj Y)) (X : C₁)
    (hX : ¬ IsZero (H.obj X)) : ¬ IsExactDG H₁ H (𝟭 C₁) := fun hG =>
  hX ((hG (X := X) (fun _ => h₁ _) 0).of_iso (H.mapIso ((shiftFunctorZero C₁ ℤ).app X).symm))

end CategoryTheory.Functor

namespace CategoryTheory.EquivariantIso

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The trivial torsor, `Λ` acting on itself by right multiplication `x g = x * g`. -/
abbrev regularAct (Λ : C) [MonObj Λ] : RightActObj Λ Λ where
  act := μ
  act_one x := mul_one x
  act_mul x g h := (mul_assoc x g h).symm

attribute [local instance] regularAct

/-- Left multiplication `x ↦ g x` by a global point `g` of a group object. -/
def leftMul {Λ : C} [GrpObj Λ] (g : 𝟙_ C ⟶ Λ) : Λ ≅ Λ where
  hom := (toUnit Λ ≫ g) * 𝟙 Λ
  inv := (toUnit Λ ≫ g⁻¹) * 𝟙 Λ
  hom_inv_id := by
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, comp_toUnit, ← mul_assoc,
      ← MonObj.comp_mul, inv_mul_cancel, MonObj.comp_one, one_mul]
  inv_hom_id := by
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, comp_toUnit, ← mul_assoc,
      ← MonObj.comp_mul, mul_inv_cancel, MonObj.comp_one, one_mul]

/-- An automorphism of the trivial torsor is left multiplication by its value at `1`:
`e(x) = e(1) x`; an automorphism asked to commute with the action only on global points
need not be.
Catalogue: rt-def-set-isomorphisms-between-local-systems-underlying-two-opers. -/
theorem hom_eq_mul {Λ : C} [MonObj Λ] (f : EquivariantIso Λ Λ Λ) :
    f.iso.hom = (toUnit Λ ≫ η[Λ] ≫ f.iso.hom) * 𝟙 Λ := by
  have h := f.act_comp (toUnit Λ ≫ η[Λ]) (𝟙 Λ)
  change ((1 : Λ ⟶ Λ) * 𝟙 Λ) ≫ f.iso.hom = ((toUnit Λ ≫ η[Λ]) ≫ f.iso.hom) * 𝟙 Λ at h
  rwa [one_mul, Category.id_comp, Category.assoc] at h

/-- Test (`Isom_{χ,χ} = ^LG` for the trivial torsor): the equivariant automorphisms of the
trivial `Λ`-torsor are in bijection with the global points of `Λ`, by `e ↦ e(1)`; the inverse is
left multiplication.
Catalogue: rt-def-set-isomorphisms-between-local-systems-underlying-two-opers. -/
theorem bijective_apply_one {Λ : C} [GrpObj Λ] :
    Function.Bijective fun f : EquivariantIso Λ Λ Λ => η[Λ] ≫ f.iso.hom := by
  refine ⟨fun f f' h => EquivariantIso.ext (Iso.ext ?_), fun g => ⟨⟨leftMul g, fun x b => ?_⟩, ?_⟩⟩
  · have h' : η[Λ] ≫ f.iso.hom = η[Λ] ≫ f'.iso.hom := h
    rw [hom_eq_mul f, hom_eq_mul f', h']
  · change (x * b) ≫ ((toUnit Λ ≫ g) * 𝟙 Λ) = (x ≫ ((toUnit Λ ≫ g) * 𝟙 Λ)) * b
    rw [MonObj.comp_mul, MonObj.comp_mul, Category.comp_id, Category.comp_id, ← Category.assoc,
      ← Category.assoc, comp_toUnit, comp_toUnit, mul_assoc]
  · change η[Λ] ≫ ((toUnit Λ ≫ g) * 𝟙 Λ) = g
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (η[Λ] ≫ toUnit Λ) (𝟙 _),
      Category.id_comp, MonObj.one_eq_one, mul_one]

section Gm

open AlgebraicGeometry Opposite

/-- The multiplicative group `𝔾_m = Spec ℚ[T, T⁻¹]` over `Spec ℚ`, a group object of
`Over (Spec ℚ)` (Mathlib's `hopfSpec` of the Laurent polynomial Hopf algebra). -/
noncomputable abbrev multiplicativeGroup : Grp (Over (Spec (CommRingCat.of ℚ))) :=
  (hopfSpec (CommRingCat.of ℚ)).obj (op (CommHopfAlgCat.of ℚ (LaurentPolynomial ℚ)))

/-- The global point `-1 ∈ 𝔾_m(ℚ)`, `Spec` of `ℚ[T, T⁻¹] → ℚ`, `T ↦ -1`. -/
noncomputable def gmMinusOne : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ multiplicativeGroup.X :=
  Over.homMk (Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id ℚ) (-1)) :
      CommRingCat.of (LaurentPolynomial ℚ) ⟶ CommRingCat.of ℚ)) <| by
    refine (Spec.map_comp (CommRingCat.ofHom (algebraMap ℚ (LaurentPolynomial ℚ))) _).symm.trans ?_
    refine Eq.trans ?_ (Spec.map_id (CommRingCat.of ℚ))
    congr 1
    ext r
    simp

/-- An element of `Isom_{χ,χ}` in the source's setting: `C = Over (Spec ℚ)`, `^LG = 𝔾_m`, and
`F₀ = F'₀ = 𝔾_m` the trivial torsor, for which `Isom_{χ,χ} = 𝔾_m(ℚ)` acts by left multiplication
(Frenkel §10.3.7). This is left multiplication `x ↦ (-1) x` by the point `-1 ∈ 𝔾_m(ℚ)`, which
commutes with the right action `x ↦ x g`.
Catalogue: rt-def-set-isomorphisms-between-local-systems-underlying-two-opers. -/
noncomputable def gmLeftMulMinusOne :
    EquivariantIso multiplicativeGroup.X multiplicativeGroup.X multiplicativeGroup.X where
  iso := leftMul gmMinusOne
  act_comp x b := by
    change (x * b) ≫ ((toUnit _ ≫ gmMinusOne) * 𝟙 _) = (x ≫ ((toUnit _ ≫ gmMinusOne) * 𝟙 _)) * b
    rw [MonObj.comp_mul, MonObj.comp_mul, Category.comp_id, Category.comp_id, ← Category.assoc,
      ← Category.assoc, comp_toUnit, comp_toUnit, mul_assoc]

end Gm

end CategoryTheory.EquivariantIso

namespace CategoryTheory.EquivariantIso

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {Λ : C} [MonObj Λ]
  {X Y Z : C} [RightActObj Λ X] [RightActObj Λ Y] [RightActObj Λ Z]

/-- Degenerate case: for the trivial group `Λ = 𝟙`, every isomorphism is equivariant.
Catalogue: rt-def-set-isomorphisms-between-local-systems-underlying-two-opers. -/
theorem exists_iso_eq_of_unit [RightActObj (𝟙_ C) X] [RightActObj (𝟙_ C) Y] (e : X ≅ Y) :
    ∃ f : EquivariantIso (𝟙_ C) X Y, f.iso = e :=
  ⟨⟨e, fun x g => by rw [toUnit_unique g 1, RightActObj.act_one, RightActObj.act_one]⟩, rfl⟩

/-- `Isom` is closed under composition: `Isom_{χ,χ'} × Isom_{χ',χ''} → Isom_{χ,χ''}` (the group
law of `Isom_{χ,χ}`).
Catalogue: rt-def-set-isomorphisms-between-local-systems-underlying-two-opers. -/
theorem exists_iso_eq_trans (f : EquivariantIso Λ X Y) (f' : EquivariantIso Λ Y Z) :
    ∃ h : EquivariantIso Λ X Z, h.iso = f.iso ≪≫ f'.iso :=
  ⟨⟨f.iso ≪≫ f'.iso, fun x g => by
    rw [Iso.trans_hom, ← Category.assoc, f.act_comp, f'.act_comp, Category.assoc]⟩, rfl⟩

/-- `Isom` is closed under inversion: `Isom_{χ,χ'} → Isom_{χ',χ}`.
Catalogue: rt-def-set-isomorphisms-between-local-systems-underlying-two-opers. -/
theorem exists_iso_eq_symm (f : EquivariantIso Λ X Y) :
    ∃ h : EquivariantIso Λ Y X, h.iso = f.iso.symm :=
  ⟨⟨f.iso.symm, fun y g => by
    rw [Iso.symm_hom, ← cancel_mono f.iso.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      f.act_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩, rfl⟩

end CategoryTheory.EquivariantIso
