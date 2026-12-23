import Canon.TensorCat.CStarModule.UnitaryModule
import Canon.TensorCat.CStarModule.Sanity
import Canon.TensorCat.Unitary.CStarTensor.Sanity
import Canon.Lemmas.ComparisonTheorems.CStarModule.FiniteSimples
import Canon.Lemmas.ComparisonTheorems.CStarModule.Models
import Canon.Lemmas.Checks.FusionCategory.UnitaryEquivalence
import Canon.Lemmas.FurtherNotions.GappedBoundary.GroupLabels
import Canon.Lemmas.TensorCat.CStarModuleLaws
import Canon.Lemmas.TensorCat.TrivialAction
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Tests for `*`-equivalences and unitary module categories

## `*`-equivalences

Examples: identity functors; between semisimple C*-categories every `*`-functor that is an
equivalence of categories.
Values: between categories with one object they are the linear isomorphisms of algebras that commute
with the involutions; the conjugation of the 2 × 2 matrices with a diagonal matrix with entries `1`
and `t` is one exactly when `t` has absolute value one.
Non-examples: complex conjugation, which is not linear; the diagonal of `ℂ × ℂ`, which has an
inverse on one side only; the inclusion of the positive one of two lines with a signed conjugation,
which is a `*`-functor and an equivalence of categories.
Properties: `*`-equivalences are the full and faithful `*`-functors for which every object is
unitarily isomorphic to a value; composites and inverses.

## Unitary module categories

Examples: every unitary fusion category acting on itself, in particular finite-dimensional Hilbert
spaces; vector spaces graded by a finite group, on which those graded by another finite group act
through a homomorphism.
Non-examples: two copies of every Hilbert space with a signed adjoint, for which `f† ∘ f` can be
negative; vector spaces of even dimension, none of which is simple; vector spaces graded by an
infinite group, with infinitely many simple objects; the trivial action of a unitary fusion category
on itself, which is not bilinear; graded vector spaces with weighted inner products, for which the
action does not commute with the daggers; signed vector spaces with constraints moved along the
scalars `1`, `2`, for which the associativity constraint is not unitary.
Properties: the notion is that of `TensorCat.IsUnitaryModuleCategory`, and every C*-module category
is one; the unit constraint is unitary; an action is determined by its product and its associativity
constraint, and the notion is expressed in these terms.
-/

noncomputable section

namespace ComparisonTheorems.CStarModule.UnitaryModuleSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat DaggerCategory

universe v₁ u₁ v₂ u₂ v₃ u₃

section Equivalence

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear ℂ E] [DaggerCategory E]

/-- Property. A `*`-functor is a `*`-equivalence exactly when it is full and faithful and every
object is unitarily isomorphic to a value. -/
theorem isStarEquivalence_iff (F : C ⥤ D) :
    IsStarEquivalence F ↔ (F.Additive ∧ F.Linear ℂ ∧ IsDaggerFunctor F) ∧
      (F.Full ∧ F.Faithful) ∧ ∀ Y : D, ∃ (X : C) (u : F.obj X ≅ Y), dagger u.hom = u.inv := by
  have h := Checks.UnitaryEquivalence.isStarEquivalence_iff F
  unfold Checks.UnitaryEquivalence.IsStarEquivalence Checks.UnitaryEquivalence.IsStarFunctor at h
  unfold IsStarEquivalence
  simpa only [and_assoc] using h

/-- Example. The identity functor is a `*`-equivalence. -/
theorem isStarEquivalence_id : IsStarEquivalence (𝟭 C) :=
  (isStarEquivalence_iff _).2 ⟨⟨inferInstance, inferInstance, fun _ _ _ => rfl⟩,
    ⟨inferInstance, inferInstance⟩, fun Y => ⟨Y, Iso.refl Y, dagger_id Y⟩⟩

/-- Property. A composite of `*`-equivalences is a `*`-equivalence. -/
theorem isStarEquivalence_comp {F : C ⥤ D} {G : D ⥤ E} (hF : IsStarEquivalence F)
    (hG : IsStarEquivalence G) : IsStarEquivalence (F ⋙ G) := by
  obtain ⟨⟨_, _, hF⟩, ⟨_, _⟩, hF'⟩ := (isStarEquivalence_iff F).1 hF
  obtain ⟨⟨_, _, hG⟩, ⟨_, _⟩, hG'⟩ := (isStarEquivalence_iff G).1 hG
  refine (isStarEquivalence_iff _).2 ⟨⟨inferInstance, inferInstance, fun X Y f => ?_⟩,
    ⟨inferInstance, inferInstance⟩, fun Z => ?_⟩
  · rw [Functor.comp_map, hF, hG, Functor.comp_map]
  · obtain ⟨Y, v, hv⟩ := hG' Z
    obtain ⟨X, u, hu⟩ := hF' Y
    refine ⟨X, G.mapIso u ≪≫ v, ?_⟩
    change dagger (G.map u.hom ≫ v.hom) = v.inv ≫ G.map u.inv
    rw [dagger_comp, hv, ← hG, hu]

/-- Property. A `*`-equivalence has a `*`-equivalence as inverse. -/
theorem exists_isStarEquivalence_inverse {F : C ⥤ D} (hF : IsStarEquivalence F) :
    ∃ G : D ⥤ C, IsStarEquivalence G ∧ Nonempty (F ⋙ G ≅ 𝟭 C) ∧ Nonempty (G ⋙ F ≅ 𝟭 D) := by
  obtain ⟨hF, G, hG, ⟨e, he⟩, e', he'⟩ := hF
  exact ⟨G, ⟨hG, F, hF, ⟨e', he'⟩, e, he⟩, ⟨e⟩, ⟨e'⟩⟩

/-- Example. A `*`-functor to a semisimple C*-category is a `*`-equivalence exactly when it is an
equivalence of categories. -/
theorem isStarEquivalence_iff_isEquivalence [IsSemisimpleCStarCategory D] {F : C ⥤ D}
    (h₁ : F.Additive) (h₂ : F.Linear ℂ) (h₃ : IsDaggerFunctor F) :
    IsStarEquivalence F ↔ F.IsEquivalence := by
  have : IsLocallyFinite ℂ D := IsSemisimpleCStarCategory.isLocallyFinite D
  rw [isStarEquivalence_iff]
  refine ⟨fun ⟨_, ⟨_, _⟩, h⟩ => { essSurj := ⟨fun Y => ?_⟩ }, fun _ =>
    ⟨⟨h₁, h₂, h₃⟩, ⟨inferInstance, inferInstance⟩, fun Y => ⟨F.objPreimage Y,
      exists_unitary_iso_of_isCStarPositive IsCStarCategory.cstarPositive
        (F.objObjPreimageIso Y)⟩⟩⟩
  obtain ⟨X, u, -⟩ := h Y
  exact ⟨X, ⟨u⟩⟩

end Equivalence

section OneObject

variable {A : Type u₁} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  {B : Type u₂} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]

/-- Value. Between categories with one object the `*`-equivalences are the linear isomorphisms of
algebras that commute with the involutions. -/
theorem isStarEquivalence_ofRingHom_iff (φ : A →+* B) :
    IsStarEquivalence (ofRingHom φ) ↔
      (∀ (z : ℂ) (a : A), φ (z • a) = z • φ a) ∧ (∀ a, φ (star a) = star (φ a)) ∧
        Function.Bijective φ := by
  rw [isStarEquivalence_iff]
  constructor
  · rintro ⟨⟨-, h₁, h₂⟩, ⟨h₃, h₄⟩, -⟩
    exact ⟨fun z a => h₁.map_smul (X := ⟨⟩) (Y := ⟨⟩) (OneObject.ofElem _ _ a) z,
      fun a => h₂ (X := ⟨⟩) (Y := ⟨⟩) (OneObject.ofElem _ _ a),
      fun a b h => h₄.map_injective (X := ⟨⟩) (Y := ⟨⟩) (a₁ := OneObject.ofElem _ _ a)
        (a₂ := OneObject.ofElem _ _ b) h,
      fun b => h₃.map_surjective (X := ⟨⟩) (Y := ⟨⟩) b⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨inferInstance, ⟨fun f z => h₁ z f⟩, fun _ _ f => h₂ f⟩,
      ⟨⟨fun f => h₄ f⟩, ⟨fun h => h₃ h⟩⟩, fun _ => ⟨⟨⟩, Iso.refl _, dagger_id _⟩⟩

/-- Value. The conjugation of the 2 × 2 matrices with a diagonal matrix with entries `1` and `t` is
a `*`-equivalence exactly when `t` has absolute value one. -/
theorem isStarEquivalence_conjDiag_iff (t : ℂˣ) :
    IsStarEquivalence (ofRingHom (conjDiag t)) ↔ ‖(t : ℂ)‖ = 1 := by
  have key : ‖(t : ℂ)‖ = 1 ↔ (starRingEnd ℂ (t : ℂ))⁻¹ = t := by
    rw [inv_eq_iff_eq_inv, ← mul_eq_one_iff_eq_inv₀ t.ne_zero, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  rw [isStarEquivalence_ofRingHom_iff, key]
  constructor
  · rintro ⟨-, h, -⟩
    simpa [conjDiag] using congrFun₂ (h !![0, 1; 0, 0]).symm 1 0
  · intro h
    have h' : starRingEnd ℂ (t : ℂ) = (t : ℂ)⁻¹ := by rw [← inv_inv (starRingEnd ℂ (t : ℂ)), h]
    refine ⟨fun z a => ?_, fun a => ?_, Function.bijective_iff_has_inverse.2
      ⟨conjDiag t⁻¹, conjDiag_inv_conjDiag t, fun a => ?_⟩⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [conjDiag] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [conjDiag, h', mul_comm]
    · simpa only [inv_inv] using conjDiag_inv_conjDiag t⁻¹ a

/-- Non-example. Complex conjugation is additive, bijective and commutes with the involution, but it
is not linear. -/
theorem not_isStarEquivalence_conj : ¬ IsStarEquivalence (ofRingHom (starRingEnd ℂ)) := fun h => by
  have h1 := ((isStarEquivalence_ofRingHom_iff _).1 h).1 Complex.I 1
  norm_num [Complex.ext_iff] at h1

/-- Non-example. The diagonal of `ℂ × ℂ` has an inverse `*`-functor on one side only. -/
theorem not_isStarEquivalence_diagonal :
    ¬ IsStarEquivalence (ofRingHom ((RingHom.id ℂ).prod (RingHom.id ℂ))) := fun h => by
  obtain ⟨z, hz⟩ := ((isStarEquivalence_ofRingHom_iff _).1 h).2.2.2 (0, 1)
  exact zero_ne_one ((congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz))

/-- Non-example. The inclusion of the positive one of two lines is a `*`-functor and an equivalence
of categories, but not a `*`-equivalence, because `f† ∘ f` is negative for the isomorphisms `f`
between the two lines. -/
theorem not_isStarEquivalence_positiveLine :
    positiveLine.IsEquivalence ∧ ¬ IsStarEquivalence positiveLine := by
  refine ⟨inferInstance, fun h => ?_⟩
  obtain ⟨X, u, hu⟩ := ((isStarEquivalence_iff _).1 h).2.2 ⟨true⟩
  have h1 := SignedLine.comp_dagger_self u.hom
  rw [hu, u.hom_inv_id] at h1
  have h2 : (1 : ℂ) = -(Complex.normSq (SignedLine.toComplex u.hom) : ℂ) := by
    refine h1.trans ?_
    change (1 * -1 : ℂ) * _ = _
    rw [one_mul, neg_one_mul]
  have h3 := congrArg Complex.re h2
  have h4 := Complex.normSq_nonneg (SignedLine.toComplex u.hom)
  rw [Complex.one_re, Complex.neg_re, Complex.ofReal_re] at h3
  linarith

end OneObject

section Module

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear ℂ M] [DaggerCategory M] [MonoidalLeftAction C M]

/-- Property. Every C*-module category is a unitary module category. -/
theorem isUnitaryModuleCategory_of_isCStarModuleCategory [h : IsCStarModuleCategory C M] :
    IsUnitaryModuleCategory C M where
  isSemisimpleCStarCategory := Checks.CStarUnitAction.isSemisimpleCStarCategory C M
  finite_simples :=
    let ⟨n, S, _, hS⟩ := exists_scalar_simples C M
    ⟨n, S, hS⟩
  actionLinear := h.toActionLinear
  dagger_actionHom := h.dagger_actionHom
  isStarEquivalence_unit := by
    obtain ⟨h₁, h₂, h₃⟩ := Checks.CStarUnitAction.isDaggerFunctor_actionLeft (M := M) (𝟙_ C)
    have := Checks.CStarUnitAction.isSemisimpleCStarCategory C M
    exact (isStarEquivalence_iff_isEquivalence h₁ h₂ h₃).2
      (Functor.isEquivalence_of_iso (actionUnitNatIso C M).symm)
  dagger_actionAssocIso := h.dagger_actionAssocIso

/-- Example. A unitary fusion category acting on itself by the tensor product. -/
theorem isUnitaryModuleCategory_self : IsUnitaryModuleCategory C C :=
  have := CStarModuleSanity.isCStarModuleCategory_self (C := C)
  isUnitaryModuleCategory_of_isCStarModuleCategory

/-- Property. The unit constraint of a unitary module category is unitary, although this is not
asked. -/
theorem dagger_actionUnitIso (h : IsUnitaryModuleCategory C M) (m : M) :
    dagger (λₗ[C] m).hom = (λₗ[C] m).inv :=
  dagger_actionUnitIso_of_dagger_actionAssocIso IsUnitaryFusion.dagger_leftUnitor
    h.dagger_actionHom h.dagger_actionAssocIso m

/-- Property. The notion is that of `TensorCat.IsUnitaryModuleCategory`, which starts from finite
abelian categories and has two positivity laws in place of the norms. -/
theorem isUnitaryModuleCategory_iff_tensorCat :
    IsUnitaryModuleCategory C M ↔ TensorCat.IsUnitaryModuleCategory C M := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.isSemisimpleCStarCategory
    have := h.actionLinear
    obtain ⟨n, S, hS⟩ := h.finite_simples
    have := isCStarModuleCategory_of_isSemisimpleCStarCategory S hS h.dagger_actionHom
      h.dagger_actionAssocIso
    exact IsCStarModuleCategory.toIsUnitaryModuleCategory
  · have := CStarModuleSanity.isCStarModuleCategory_iff.2 h
    exact isUnitaryModuleCategory_of_isCStarModuleCategory

/-- Non-example. A unitary fusion category acting trivially on itself, `c ⊙ m = m`: this is not
bilinear. -/
theorem not_isUnitaryModuleCategory_trivial :
    ¬ @IsUnitaryModuleCategory C _ _ _ _ _ _ _ C _ _ _ _ (trivialLeftAction C C) := by
  let _ := trivialLeftAction C C
  intro h
  have h0 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := ℂ))
  have := h.actionLinear
  exact h0 (ActionLinear.zero_actionHomLeft (M := C) ℂ (𝟙_ C) (𝟙_ C) (𝟙_ C))

end Module

section SourceForm

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear ℂ M] [DaggerCategory M]

/-- Property. Only the product and the associativity constraint matter. Let `T : C ⥤ M ⥤ M` be a
functor of two variables and `μ : T (X ⊗ Y) N ≅ T X (T Y N)` a natural isomorphism with the pentagon
law, and let the unit object act by an equivalence. The action with this product and this constraint
is a unitary module category exactly when `M` is a semisimple C*-category with finitely many simple
objects, `T` is a `*`-functor, the unit object acts by a `*`-equivalence, and `μ` is unitary. -/
theorem isUnitaryModuleCategory_action_iff {T : C ⥤ M ⥤ M}
    (μ : ∀ (X Y : C) (N : M), (T.obj (X ⊗ Y)).obj N ≅ (T.obj X).obj ((T.obj Y).obj N))
    (natural : ∀ {X X' Y Y' : C} {N N' : M} (f : X ⟶ X') (g : Y ⟶ Y') (h : N ⟶ N'),
      (T.map (f ⊗ₘ g)).app N ≫ (T.obj (X' ⊗ Y')).map h ≫ (μ X' Y' N').hom =
        (μ X Y N).hom ≫ (T.map f).app _ ≫ (T.obj X').map ((T.map g).app N ≫ (T.obj Y').map h))
    (pentagon : ∀ (X Y Z : C) (N : M),
      (T.map (α_ X Y Z).hom).app N ≫ (μ X (Y ⊗ Z) N).hom ≫ (T.obj X).map (μ Y Z N).hom =
        (μ (X ⊗ Y) Z N).hom ≫ (μ X Y _).hom)
    [(T.obj (𝟙_ C)).IsEquivalence] :
    @IsUnitaryModuleCategory C _ _ _ _ _ _ _ M _ _ _ _
        (Checks.ModuleCategory.action μ natural pentagon) ↔
      IsSemisimpleCStarCategory M ∧
      (∃ (n : ℕ) (S : Fin n → M), ∀ X : M,
        Function.Bijective (algebraMap ℂ (End X)) → ∃ i, Nonempty (X ≅ S i)) ∧
      ((T.Additive ∧ T.Linear ℂ) ∧ ∀ X, (T.obj X).Additive ∧ (T.obj X).Linear ℂ) ∧
      (∀ {X X' : C} {N N' : M} (f : X ⟶ X') (h : N ⟶ N'),
        dagger ((T.map f).app N ≫ (T.obj X').map h) =
          (T.map (dagger f)).app N' ≫ (T.obj X).map (dagger h)) ∧
      IsStarEquivalence (T.obj (𝟙_ C)) ∧
      ∀ (X Y : C) (N : M), dagger (μ X Y N).hom = (μ X Y N).inv := by
  let _ := Checks.ModuleCategory.action μ natural pentagon
  constructor
  · intro h
    refine ⟨h.isSemisimpleCStarCategory, h.finite_simples,
      ⟨⟨⟨?_⟩, ⟨?_⟩⟩, fun X => ⟨⟨?_⟩, ⟨?_⟩⟩⟩, h.dagger_actionHom, h.isStarEquivalence_unit,
      h.dagger_actionAssocIso⟩
    · intro X Y f g
      ext N
      exact h.actionLinear.add_actionHomLeft f g N
    · intro X Y f r
      ext N
      exact h.actionLinear.smul_actionHomLeft r f N
    · intro N N' f g
      exact h.actionLinear.actionHomRight_add X f g
    · intro N N' f r
      exact h.actionLinear.actionHomRight_smul r X f
  · rintro ⟨h₁, h₂, ⟨⟨h₃, h₄⟩, h₅⟩, h₆, h₇, h₈⟩
    exact
      { isSemisimpleCStarCategory := h₁
        finite_simples := h₂
        actionLinear :=
          { add_actionHomLeft := fun f g N => congr_app (h₃.map_add (f := f) (g := g)) N
            actionHomRight_add := fun X _ _ f g => (h₅ X).1.map_add
            smul_actionHomLeft := fun r _ _ f N => congr_app (h₄.map_smul f r) N
            actionHomRight_smul := fun r X _ _ f => (h₅ X).2.map_smul f r }
        dagger_actionHom := h₆
        isStarEquivalence_unit := h₇
        dagger_actionAssocIso := h₈ }

end SourceForm

section Hilbert

attribute [local instance] FdHilb.adjointDagger CStarModuleSanity.isCStarFusion_fdHilb

/-- Example. The finite-dimensional Hilbert spaces, acting on themselves by the tensor product. -/
theorem isUnitaryModuleCategory_fdHilb : IsUnitaryModuleCategory FdHilb FdHilb :=
  isUnitaryModuleCategory_self

/-- Non-example. Hilbert spaces act on two copies of every Hilbert space, with the adjoint
multiplied by `-1` on the maps from one copy to the other. All laws hold but the positivity of a
C*-category. -/
theorem exists_isProperModuleCategory_and_not :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : IsFusion ℂ C) (_ : DaggerCategory C) (_ : IsCStarFusion C)
      (M : Type 1) (_ : Category.{0} M) (_ : Preadditive M) (_ : Linear ℂ M)
      (_ : DaggerCategory M) (_ : MonoidalLeftAction C M),
      FurtherNotions.IsProperModuleCategory C M ∧ ¬ IsUnitaryModuleCategory C M :=
  ⟨FdHilb, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, FurtherNotions.SignedCopies FdHilb, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    FurtherNotions.SignedCopies.isProperModuleCategory FdHilb, fun h =>
      FurtherNotions.SignedCopies.not_isCStarPositive FdHilb h.isSemisimpleCStarCategory.cstarPositive⟩

end Hilbert

section Models

open VecG groupCohomology

attribute [local instance] FurtherNotions.GappedBoundary.isCStarFusion_vecG

variable {G H : Type} [Group G] [Group H] {ω : mulCocycles₃ G ℂˣ} {ωH : mulCocycles₃ H ℂˣ}

/-- Example. The vector spaces graded by a finite group `G`, on which those graded by a finite group
`H` act through a homomorphism from `H` to `G`. -/
theorem isUnitaryModuleCategory_pushforward [Finite G] [Finite H] [IsUnitaryCocycle ω]
    [IsUnitaryCocycle ωH] (φ : CocycleHom ωH ω) :
    IsUnitaryModuleCategory (VecG ℂ ωH) (RestrictAlong (pushforward φ) (VecG ℂ ω)) :=
  have := FurtherNotions.GappedBoundary.isCStarModuleCategory_pushforward φ
  isUnitaryModuleCategory_of_isCStarModuleCategory

/-- Non-example. For an infinite group `G` there are infinitely many simple objects. -/
theorem not_isUnitaryModuleCategory_pushforward_of_infinite [Infinite G] [Finite H]
    [IsUnitaryCocycle ωH] (φ : CocycleHom ωH ω) :
    ¬ IsUnitaryModuleCategory (VecG ℂ ωH) (RestrictAlong (pushforward φ) (VecG ℂ ω)) :=
  fun h => TensorCat.UnitaryModuleSanity.not_isUnitaryModuleCategory_pushforward_of_infinite φ
    (isUnitaryModuleCategory_iff_tensorCat.1 h)

/-- Non-example. With the inner product of every object `X` multiplied by `dim X + 1` the action of
graded vector spaces on themselves does not commute with the daggers. -/
theorem not_isUnitaryModuleCategory_weighted [Finite G] [IsUnitaryCocycle ω] :
    ¬ @IsUnitaryModuleCategory (VecG ℂ ω) _ _ _ _ _ _ _ (VecG ℂ ω) _ _ _ (weightedDagger ω) _ :=
  fun h => TensorCat.UnitaryModuleSanity.not_isUnitaryModuleCategory_weighted (ω := ω)
    ((@isUnitaryModuleCategory_iff_tensorCat (VecG ℂ ω) _ _ _ _ _ _ _ (VecG ℂ ω) _ _ _
      (weightedDagger ω) _).1 h)

attribute [local instance] SignedShift.monoidal

/-- Non-example. Signed vector spaces acting on themselves with the structure maps moved along the
scalars `1`, `2`: the associativity constraint is not unitary. -/
theorem not_isUnitaryModuleCategory_signedShift :
    ¬ IsUnitaryModuleCategory SignedShift.Signs
      (RestrictAlong SignedShift.functor SignedShift.Signs) :=
  fun h => TensorCat.UnitaryModuleSanity.not_isUnitaryModuleCategory_cobId
    ((@isUnitaryModuleCategory_iff_tensorCat SignedShift.Signs _ _ _ _ _ _ _
      (RestrictAlong SignedShift.functor SignedShift.Signs) _ _ _ _ _).1 h)

attribute [local instance] evenAction

/-- Non-example. The vector spaces of even dimension, on which all vector spaces act, are a
C*-category with finite direct sums, but no object is simple. -/
theorem not_isUnitaryModuleCategory_even : ¬ IsUnitaryModuleCategory PlainVec EvenDim :=
  fun h => CStarTensorSanity.not_isSemisimpleCStarCategory_evenDim.2.2 h.isSemisimpleCStarCategory

end Models

end ComparisonTheorems.CStarModule.UnitaryModuleSanity

end
