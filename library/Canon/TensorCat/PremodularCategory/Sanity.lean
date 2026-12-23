import Canon.TensorCat.PremodularCategory
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.Modular.Sanity
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.SignRep
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.Lemmas.TensorCat.VecG.CharacterDuality
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.ToricModular

/-!
# Tests for pre-modular categories over a field

`TensorCat.IsPremodularCategory` is `TensorCat.IsPremodular`; the first tests say so and spell
the conditions out.

* Conditions: the twist is a ribbon structure, a twist for which evaluating after the twist of
  a dual object is evaluating after the twist of the object; the tensor product is bilinear;
  every object has a dual on each side; the category is semisimple, with finitely many classes
  of simple objects; the endomorphisms of the unit object are the scalars.
* Examples: vector spaces with the trivial twist; the rational representations of the group
  with two elements and the representations of the symmetric group on three letters over a
  field in which `6 ≠ 0`, such as `ℂ`, pre-modular categories that are not modular; graded vector spaces of a finite abelian group with the braiding of an
  abelian 3-cocycle and the twist `c g g`, in particular those of the group with two elements
  with trivial braiding and trivial twist, and the semion, whose generator has twist `i`; the
  Drinfeld centre of the graded vector spaces of a finite group.
* The duality law of the twist: on graded vector spaces the twist `c g g` multiplied by a
  character `χ` is always a twist, and the category is pre-modular for it exactly when
  `χ(g)² = 1` for all `g`; on the vector spaces graded by the cube roots of unity the twist
  that multiplies the line of degree `ζ` by `ζ` fails this law only, and is rejected.
* Non-examples: vector spaces with the automorphism `2` of the identity functor, which is not
  a twist; graded vector spaces of an infinite abelian group, which have infinitely many
  classes of simple objects; complex vector spaces as a linear category over the real numbers,
  where the endomorphisms of the unit object are the complex numbers; the representations of
  the group with two elements over a field of characteristic two, which are not semisimple.
  Each of the last three is a ribbon category that meets all but one of the conditions on the
  category.
* Properties: the dimension of the dual of a simple object is the dimension of the object; a
  pre-modular category is modular exactly when the determinant of its S-matrix is not zero.
-/

namespace TensorCat

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace PremodularCategorySanity

open CategoryTheory MonoidalCategory

universe w v u

/-! ### The definition and its conditions -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- A pre-modular category over `k` is a pre-modular category in the sense of
`TensorCat.IsPremodular`, and conversely. -/
theorem isPremodularCategory_iff_isPremodular :
    IsPremodularCategory k θ ↔ IsPremodular k θ :=
  Iff.rfl

/-- A pre-modular category over `k` is a fusion category over `k` with a ribbon structure. -/
theorem isPremodularCategory_iff : IsPremodularCategory k θ ↔ IsFusion k C ∧ IsRibbon θ :=
  Iff.rfl

/-- The twist of a pre-modular category is a ribbon structure: it is a twist, and it commutes
with duals, in that the evaluation `X* ⊗ X ⟶ 𝟙` composed with the twist of the dual `X*` is
the evaluation composed with the twist of `X`. -/
theorem isRibbon_of_isPremodularCategory (h : IsPremodularCategory k θ) :
    IsTwist θ ∧ ∀ X : C,
      θ.hom.app (Xᘁ : C) ▷ X ≫ ε_ X (Xᘁ : C) = (Xᘁ : C) ◁ θ.hom.app X ≫ ε_ X (Xᘁ : C) := by
  refine ⟨h.2.1, fun X => ?_⟩
  have h1 := rightAdjointMate_comp_evaluation (θ.hom.app X)
  rw [show (θ.hom.app X)ᘁ = θ.hom.app (Xᘁ : C) from h.2.2 X] at h1
  exact h1

/-- The tensor product of a pre-modular category over `k` is additive and `k`-linear in each
variable. -/
theorem monoidalLinear_of_isPremodularCategory (h : IsPremodularCategory k θ) :
    ∃ _ : MonoidalPreadditive C, MonoidalLinear k C :=
  have := h.1
  ⟨IsMultitensor.monoidalPreadditiveB (k := k), IsMultitensor.monoidalLinear⟩

/-- A pre-modular category is rigid: its objects have duals on both sides. -/
theorem nonempty_rigidCategory_of_isPremodularCategory (h : IsPremodularCategory k θ) :
    Nonempty (RigidCategory C) :=
  have := h.1
  IsMultitensor.rigid (k := k)

/-- A pre-modular category is semisimple: every object is a direct sum of simple objects. -/
theorem isSemisimple_of_isPremodularCategory (h : IsPremodularCategory k θ) : IsSemisimple C :=
  have := h.1
  inferInstance

/-- A pre-modular category has finitely many isomorphism classes of simple objects. -/
theorem finite_simpleClass_of_isPremodularCategory (h : IsPremodularCategory k θ) :
    Finite (SimpleClass C) :=
  have := h.1
  SimpleClass.finite_of_isFiniteAbelian k C

/-- The endomorphisms of the unit object of a pre-modular category over `k` are the
scalars. -/
theorem bijective_algebraMap_of_isPremodularCategory (h : IsPremodularCategory k θ) :
    Function.Bijective (algebraMap k (End (𝟙_ C))) :=
  have := h.1
  IsFusion.unit_end

/-- In a pre-modular category the dimension of the dual of a simple object is the dimension of
the object. -/
theorem ribbonScalarDim_dual [IsFusion k C] (h : IsPremodularCategory k θ) (a : SimpleClass C) :
    ribbonScalarDim k θ (SimpleClass.dual k a).out = ribbonScalarDim k θ a.out :=
  ModularSanity.ribbonScalarDim_dual k θ h a

/-- A category with finitely many classes of simple objects is modular exactly when it is
pre-modular and the determinant of its S-matrix is not zero. -/
theorem isModular_iff_det_ne_zero [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] :
    IsModular k θ ↔ IsPremodularCategory k θ ∧ (sMatrix k θ).det ≠ 0 :=
  ModularSanity.isModular_iff_det_ne_zero k θ

end General

/-! ### Vector spaces -/

section Vec

variable (k : Type u) [Field k]

/-- Finite-dimensional vector spaces over `k`, with the trivial twist, form a pre-modular
category over `k`. -/
theorem isPremodularCategory_vec : IsPremodularCategory k (Iso.refl (𝟭 (FGModuleCat.{u} k))) :=
  ModularSanity.isPremodular_vec k

/-- Multiplication by `2` on rational vector spaces is not a ribbon structure, so it does not
make vector spaces a pre-modular category. -/
theorem not_isPremodularCategory_vec_smulAut :
    ¬ IsPremodularCategory ℚ (smulAut ℚ (FGModuleCat.{0} ℚ) (Units.mk0 2 two_ne_zero)) :=
  ModularSanity.not_isPremodular_vec_smulAut

/-- The endomorphisms of the unit object must be the scalars of the ground field.
Finite-dimensional complex vector spaces, with the trivial twist, are a pre-modular category
over `ℂ`, but not over `ℝ`: as a linear category over the real numbers they are a ribbon
category that is rigid and semisimple with one class of simple objects, and the endomorphisms
of the unit object are the complex numbers, of dimension two over `ℝ`. -/
theorem not_isPremodularCategory_real_complex :
    IsPremodularCategory ℂ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) ∧
      ¬ IsPremodularCategory ℝ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) :=
  ⟨ModularSanity.isPremodular_vec ℂ, fun h => BasicSanity.not_isFusion_real_complex h.1⟩

end Vec

/-! ### Representations of the group with two elements -/

section Rep

/-- The rational representations of the group with two elements, with the trivial twist, form
a pre-modular category that is not modular. -/
theorem isPremodularCategory_rep :
    IsPremodularCategory ℚ (Iso.refl (𝟭 (FDRep ℚ ℤˣ))) ∧
      ¬ IsModular ℚ (Iso.refl (𝟭 (FDRep ℚ ℤˣ))) :=
  ⟨ModularSanity.isPremodular_rep, ModularSanity.not_isModular_rep⟩

/-- The representations of the symmetric group on three letters over a field `k` in which
`6 ≠ 0`, for instance `ℚ` or `ℂ`, with the trivial twist, form a pre-modular category that is
not modular: the sign representation is a simple object that is not isomorphic to the unit
object, and the category is symmetric. -/
theorem isPremodularCategory_rep_perm_three (k : Type) [Field k] (h6 : (6 : k) ≠ 0) :
    IsPremodularCategory k (Iso.refl (𝟭 (FDRep k (Equiv.Perm (Fin 3))))) ∧
      ¬ IsModular k (Iso.refl (𝟭 (FDRep k (Equiv.Perm (Fin 3))))) := by
  have : NeZero (Nat.card (Equiv.Perm (Fin 3)) : k) := ⟨by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    simpa [Nat.factorial] using h6⟩
  refine ⟨isPremodular_refl_of_symmetric k (fdRep_isFusion k (Equiv.Perm (Fin 3))), ?_⟩
  let χ : Equiv.Perm (Fin 3) →* k :=
    ((Int.castRingHom k : ℤ →* k).comp (Units.coeHom ℤ)).comp Equiv.Perm.sign
  refine not_isModular_refl_of_symmetric k (characterLine_simple χ) ⟨fun e => ?_⟩
  obtain ⟨e1⟩ := characterLine_one_iso (K := k) (G := Equiv.Perm (Fin 3))
  have h := DFunLike.congr_fun (eq_of_characterLine_iso (e ≪≫ e1.symm)) (Equiv.swap 0 1)
  have hs : χ (Equiv.swap 0 1) = -1 := by
    change (((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤˣ) : ℤ) : k) = (-1 : k)
    rw [Equiv.Perm.sign_swap (by decide)]
    norm_num
  rw [hs] at h
  have h2 : (2 : k) = 0 := by
    have h1 : (-1 : k) = 1 := h
    linear_combination -h1
  exact h6 (by linear_combination 3 * h2)

/-- The complex representations of the symmetric group on three letters, with the trivial
twist, form a pre-modular category that is not modular. -/
theorem isPremodularCategory_rep_perm_three_complex :
    IsPremodularCategory ℂ (Iso.refl (𝟭 (FDRep ℂ (Equiv.Perm (Fin 3))))) ∧
      ¬ IsModular ℂ (Iso.refl (𝟭 (FDRep ℂ (Equiv.Perm (Fin 3))))) :=
  isPremodularCategory_rep_perm_three ℂ (by norm_num)

/-- The category must be semisimple. Over a field of characteristic two the representations
of the group with two elements, with the trivial twist, are not a pre-modular category: they
are a symmetric, hence ribbon, rigid linear category with one class of simple objects, in
which the endomorphisms of the unit object are the scalars, but the regular representation is
not a direct sum of simple objects. -/
theorem not_isPremodularCategory_rep_cyclicTwo (k : Type) [Field k] [CharP k 2] :
    ¬ IsPremodularCategory k (Iso.refl (𝟭 (FDRep k (Multiplicative (ZMod 2))))) :=
  fun h => BasicSanity.not_isFusion_fdRep_cyclicTwo k h.1

end Rep

/-! ### Graded vector spaces with the braiding of an abelian 3-cocycle -/

section VecG

open groupCohomology

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- Graded vector spaces of a finite abelian group, with the associator and the braiding of an
abelian 3-cocycle `(ω, c)` and the twist `θ_g = c g g`, form a pre-modular category. -/
theorem isPremodularCategory_vecG [Finite G] : IsPremodularCategory k (VecG.twist ζ) :=
  ModularSanity.isPremodular_vecG ζ

/-- Graded vector spaces of an infinite abelian group are not pre-modular: there are
infinitely many classes of simple objects. -/
theorem not_isPremodularCategory_vecG_of_infinite [Infinite G] :
    ¬ IsPremodularCategory k (VecG.twist ζ) :=
  ModularSanity.not_isPremodular_vecG_of_infinite ζ

/-- The twist `c g g` multiplied by any character `χ` of `G` is a twist again: the law
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` does not see the character. -/
theorem isTwist_vecG_charAut (χ : G →* kˣ) : IsTwist (VecG.twist ζ ≪≫ VecG.charAut _ χ) :=
  VecG.isTwist_twist_trans_charAut ζ χ

/-- The duality law of the twist. With the twist `c g g` multiplied by a character `χ`, the
graded vector spaces of a finite abelian group form a pre-modular category exactly when
`χ(g)² = 1` for all `g`: the line of degree `g⁻¹` is the dual of the line of degree `g`, the
twist of the first is `c g g * χ(g)⁻¹`, and the dual of the twist of the second is
`c g g * χ(g)`. -/
theorem isPremodularCategory_vecG_charAut_iff [Finite G] (χ : G →* kˣ) :
    IsPremodularCategory k (VecG.twist ζ ≪≫ VecG.charAut _ χ) ↔ ∀ g, χ g ^ 2 = 1 :=
  ⟨fun h => (VecG.isRibbon_twist_trans_charAut_iff ζ χ).1 h.2,
    fun hχ => ModularSanity.isPremodular_vecG_charAut ζ χ hχ⟩

/-- Graded vector spaces of the group with two elements over `ℂ`, with trivial associator,
trivial braiding and trivial twist, form a pre-modular category: the twists of the two simple
objects are `1`. -/
theorem isPremodularCategory_vecG_two :
    IsPremodularCategory ℂ
        (VecG.twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) ∧
      ∀ g : Multiplicative (ZMod 2),
        twistScalar ℂ (VecG.twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
          (VecG.single ℂ _ g) = 1 :=
  ⟨ModularSanity.isPremodular_vecG _, fun g => by
    rw [ModularSanity.twistScalar_vecG]
    rfl⟩

/-- A twist that fails only the duality law is rejected. On the complex vector spaces graded
by the group `μ₃` of cube roots of unity, with trivial associator and trivial braiding, let
`θ` multiply the line of degree `ζ` by `ζ`. This `θ` is a twist; but the dual of the line of
degree `ζ` is the line of degree `ζ⁻¹`, on which `θ` is `ζ⁻¹`, and `ζ⁻¹ ≠ ζ` for a primitive
cube root of unity. So `θ` is not a ribbon structure, and the category is not pre-modular
for it. -/
theorem not_isPremodularCategory_vecG_rootsOfUnity_three :
    IsTwist (VecG.twist (1 : mulAbelianCocycles₃ (rootsOfUnity 3 ℂ) ℂˣ) ≪≫
        VecG.charAut _ (rootsOfUnity 3 ℂ).subtype) ∧
      ¬ IsPremodularCategory ℂ (VecG.twist (1 : mulAbelianCocycles₃ (rootsOfUnity 3 ℂ) ℂˣ) ≪≫
        VecG.charAut _ (rootsOfUnity 3 ℂ).subtype) := by
  refine ⟨isTwist_vecG_charAut _ _, fun h => ?_⟩
  have h1 := (isPremodularCategory_vecG_charAut_iff _ _).1 h
    ⟨VecG.cubeRootUnit, (mem_rootsOfUnity 3 _).2 VecG.cubeRootUnit_pow_three⟩
  have h2 : VecG.cubeRootUnit ^ 2 = VecG.cubeRootUnit ^ 0 := by
    rw [pow_zero]
    exact h1
  exact absurd (VecG.cubeRootUnit_pow_eq_pow_iff.1 h2) (by decide)

/-- The semion, the graded vector spaces of the group with two elements over `ℂ` whose
generator has the braiding `i` with itself, is a pre-modular category, and the twist of its
generator is `i`. -/
theorem isPremodularCategory_semion :
    IsPremodularCategory ℂ (VecG.twist VecG.semion) ∧
      twistScalar ℂ (VecG.twist VecG.semion) (VecG.single ℂ _ VecG.genTwo) = Complex.I := by
  refine ⟨ModularSanity.isPremodular_vecG _, ?_⟩
  rw [ModularSanity.twistScalar_vecG, VecG.semion_braid, if_pos ⟨rfl, rfl⟩]
  rfl

end VecG

/-! ### The Drinfeld centre of graded vector spaces -/

section Center

open groupCohomology

/-- The Drinfeld centre of the graded vector spaces of a finite group `G` with a 3-cocycle,
over an algebraically closed field in which the order of `G` is not zero, with its braiding
and the twist of its pivotal structure, is a pre-modular category, and it is modular. -/
theorem isPremodularCategory_drinfeldCenter_vecG {k : Type u} [Field k] [IsAlgClosed k]
    {G : Type v} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ) (hG : (Nat.card G : k) ≠ 0) :
    IsPremodularCategory k (pivotalTwist (DrinfeldCenter (VecG k ω))
      pivotalIso pivotalIso_naturality) ∧
      IsModular k (pivotalTwist (DrinfeldCenter (VecG k ω)) pivotalIso pivotalIso_naturality) :=
  ⟨(VecG.isModular_pivotalTwist_drinfeldCenter k ω hG).1,
    VecG.isModular_pivotalTwist_drinfeldCenter k ω hG⟩

end Center

end PremodularCategorySanity

end TensorCat
