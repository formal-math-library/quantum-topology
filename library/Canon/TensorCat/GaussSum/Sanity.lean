import Canon.TensorCat.GaussSum
import Canon.TensorCat.MultiplicativeCentralCharge
import Canon.FieldTheory.MaxCyclotomic.Sanity
import Canon.Lemmas.Checks.TensorCat.GaussSum
import Canon.Lemmas.QuantumSl2.GaussSum
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.CyclotomicEmbedding
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.GaussSumPositive
import Canon.Lemmas.TensorCat.ModularGaussSum
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PositiveTwistFPdim
import Canon.Lemmas.TensorCat.PivotalTwistModular
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Canon.Lemmas.TensorCat.TwistPivotalTrace

/-!
# Tests for Gauss sums and central charges

The notions of `Canon.TensorCat.GaussSum` are computed on

* the category of finite-dimensional complex vector spaces with the trivial twist, a
  pre-modular category with one simple object;
* the braided fusion categories `TensorCat.VecG k ω` of graded vector spaces of an abelian
  3-cocycle, where the Gauss sums are the classical Gauss sums of the quadratic function
  `c(g, g)`: the toric code, the three fermion category, the model of super vector spaces,
  the semion and the cyclic group of order three; super vector spaces with the trivial
  twist, a ribbon structure that is not positive;
* the Drinfeld centres of the categories of graded vector spaces of a finite group with a
  3-cocycle, modular categories of central charge `1`;
* the quotient categories of quantum `sl₂` at the sixteenth roots of unity `s = exp(2πi a/16)`,
  `a` odd: modular categories with three simple objects, of central charge `ξ = s ^ 3`, whose
  additive central charges `c = 3a/2` are the eight odd multiples of `1/2`; the twist is
  positive for `a = 1`, where `c = 3/2`, and is not positive for `a = 11`, where `c = 1/2`;
* the pointed braided categories `TensorCat.Pointed b` of bicharacters, which have no direct
  sums and so are not pre-modular: there the Gauss sums and the central charges take their
  default value `0` and no automorphism of the identity functor is positive.

Over `ℂ` the embedding is the identity, except for the semion, computed also with the complex
conjugation; the graded vector spaces are computed over any field with an embedding into `ℂ`.

The general tests say that the choice of representatives of the simple objects and the choice
of the duals do not matter, that only the restriction of the embedding to a subfield
containing the Gauss sum and the dimensions matters, that in a pre-modular category over an
algebraically closed field the Gauss sum is the finite sum of the sources, that it is the
classical Gauss sum of the pre-metric group when the simple objects are invertible and of
dimension `1`, and that the additive central charge `c` is characterised by `exp(2πi c/8) = ξ`.

The dimension of a pre-modular category over an algebraically closed field is totally positive:
every embedding maps the dimensions of the simple objects to real numbers and `dim C` to a
positive real number, so the root in the central charge is the positive root of a positive
number; when `dim C` is the square of a natural number `n` the central charge is the image of
`τ⁺ / n`.  For a positive twist the images of the dimensions are the Frobenius–Perron
dimensions.  A braided fusion category over `ℂ` has at most one ribbon structure for which
the simple objects have positive dimensions.

For pre-modular categories: `∑ θ_X dim(X) s_{XY} = dim(Y) θ_Y⁻¹ τ⁺`.  For modular categories:
`τ⁺ τ⁻ = dim C`, `∑ θ_X⁻¹ dim(X) s_{XY} = dim(Y) θ_Y τ⁻`, `(S T)^3 = τ⁻ S^2`, `ξ^2 = τ⁺ / τ⁻`,
`(s t)^3 = ξ⁻¹ s^2` for `s = S / √(dim C)` and `t = T`, and `ξ` is a root of unity, so that
`exp(2πi c/8) = ξ` holds.

The central charge for a homomorphism `φ` of the field into `ℂ` is
`TensorCat.multiplicativeCentralCharge` for the restriction of `φ` to the maximal cyclotomic
subfield, and over a field that is algebraic over `ℚ` every embedding of that subfield is such a
restriction.

The Gauss sums, the dimension and the multiplicative central charge are multiplicative under
the Deligne product, and the additive central charge of modular categories is additive.  Over
an algebraically closed field of characteristic zero the twists of the simple objects are
roots of unity, so the Gauss sums are cyclotomic numbers; complex conjugation exchanges `τ⁺`
and `τ⁻`; and `τ⁺ / τ⁻` is a root of unity for a modular category.
-/

namespace TensorCat

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace GaussSumSanity

open CategoryTheory MonoidalCategory Pointed

universe w v u

/-! ### Notation for the choice of the structures

Lean does not print an instance argument.  The following abbreviations keep the structure of
right duals, and the pivotal structure of a dimension, visible in the statements below. -/

section Notation

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]

/-- The Gauss sum formed with the duals of the right rigid structure `r`. -/
noncomputable def gaussSumWith (k : Type w) [Field k] [Linear k C] (r : RightRigidCategory C)
    (θ : 𝟭 C ≅ 𝟭 C) (ε : ℤˣ) : k :=
  @gaussSum k _ C _ _ _ _ _ r θ ε

/-- Being a pre-modular category over `ℂ` with the duals of the right rigid structure `r`. -/
def IsPremodularWith [Linear ℂ C] (r : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  @IsPremodular ℂ _ C _ _ _ _ _ r θ

/-- Positivity of a twist with the duals of the right rigid structure `r`. -/
def IsPositiveTwistWith [Linear ℂ C] (r : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  @IsPositiveTwist ℂ _ C _ _ _ _ _ r (RingHom.id ℂ) θ

/-- The multiplicative central charge formed with the duals of the right rigid structure
`r`. -/
noncomputable def centralChargeWith [Linear ℂ C] (r : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    ℂ :=
  @centralCharge ℂ _ C _ _ _ _ _ r (RingHom.id ℂ) θ

/-- The additive central charge formed with the duals of the right rigid structure `r`. -/
noncomputable def additiveCentralChargeWith [Linear ℂ C] (r : RightRigidCategory C)
    (θ : 𝟭 C ≅ 𝟭 C) : AddCircle (8 : ℚ) :=
  @additiveCentralCharge C _ _ _ _ _ r θ

/-- The pivotal structure `P` is spherical. -/
def IsSphericalOf [RightRigidCategory C] (P : PivotalCategoryB C) : Prop :=
  @IsSpherical C _ _ _ P

/-- The dimension of an object for the pivotal structure `P`, as a complex number. -/
noncomputable def scalarDimOf [Linear ℂ C] [RightRigidCategory C] (P : PivotalCategoryB C)
    (X : C) : ℂ :=
  @PivotalCategoryB.scalarDim C _ _ _ ℂ _ _ _ P X

end Notation

/-! ### Finite-dimensional vector spaces -/

/-- The identity is a ribbon structure on the category of finite-dimensional complex vector
spaces, which is a pre-modular category. -/
theorem isPremodular_vec : IsPremodular ℂ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) := by
  refine ⟨fgModuleCat_isFusion, fun X Y => ?_, fun X => ?_⟩
  · simp
  · simp

/-- The unit object of the category of finite-dimensional vector spaces is not zero. -/
theorem id_unit_ne_zero_vec : 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) ≠ 0 :=
  id_ne_zero_of_bijective_algebraMap (fgModuleCat_unit_end (k := ℂ))

/-- A sum over the classes of simple objects of finite-dimensional vector spaces with the
trivial twist has one term, with twist `1` and dimension `1`. -/
theorem finsum_simpleClass_vec {M : Type*} [AddCommMonoid M] (F : ℂ → ℂ → M) :
    ∑ᶠ a : SimpleClass (FGModuleCat.{0} ℂ),
        F (twistScalar ℂ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) a.out)
          (ribbonScalarDim ℂ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) a.out) = F 1 1 := by
  have : Simple (𝟙_ (FGModuleCat.{0} ℂ)) := fgModuleCat_simple_field
  rw [finsum_twistScalar_ribbonScalarDim_eq_sum_of_complete ℂ
    (fun _ : Unit => 𝟙_ (FGModuleCat.{0} ℂ)) (fun _ _ _ => rfl)
    (fun X _ => ⟨(), fgModuleCat_simple_iso X⟩)]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [isPremodular_vec.2.1.twistScalar_unit ℂ id_unit_ne_zero_vec,
    isPremodular_vec.2.1.ribbonScalarDim_unit ℂ id_unit_ne_zero_vec]

/-- Both Gauss sums of the pre-modular category of finite-dimensional vector spaces are `1`. -/
theorem gaussSum_vec (ε : ℤˣ) : gaussSum ℂ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) ε = 1 := by
  rw [isPremodular_vec.gaussSum_eq, gaussSumAux,
    finsum_simpleClass_vec fun t d => t ^ (ε : ℤ) * d ^ 2]
  simp

/-- The multiplicative central charge of finite-dimensional vector spaces is `1`. -/
theorem centralCharge_vec :
    centralCharge (RingHom.id ℂ) (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) = 1 := by
  rw [centralCharge_id, gaussSum_vec, isPremodular_vec.premodularDim_eq, premodularDimAux,
    finsum_simpleClass_vec fun _ d => d ^ 2]
  simp

/-- The additive central charge of finite-dimensional vector spaces is `0`. -/
theorem additiveCentralCharge_vec :
    additiveCentralCharge (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) = 0 := by
  rw [additiveCentralCharge_eq, centralCharge_vec, chargeOfPhase_one]

/-- The trivial twist on finite-dimensional vector spaces is positive. -/
theorem isPositiveTwist_vec :
    IsPositiveTwist (RingHom.id ℂ) (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) := by
  have : Simple (𝟙_ (FGModuleCat.{0} ℂ)) := fgModuleCat_simple_field
  rw [isPositiveTwist_iff_of_complete (fun _ : Unit => 𝟙_ (FGModuleCat.{0} ℂ))
    (fun X _ => ⟨(), fgModuleCat_simple_iso X⟩)]
  exact ⟨isPremodular_vec, fun _ => ⟨1, one_pos, by
    rw [isPremodular_vec.2.1.ribbonScalarDim_unit ℂ id_unit_ne_zero_vec]; simp⟩⟩

/-! ### Outside pre-modular categories: the default values -/

section Pointed

/-- The pointed category of a bicharacter `b`, whose only objects are the elements of the
group, is braided with duals but has no zero object and no direct sums: it is not a fusion
category.  So no automorphism `θ` of its identity functor makes it pre-modular, and both Gauss
sums take the default value `0`; this holds also for the ribbon structure of the quadratic form
`b(g, g)`, for which the sum `∑ θ_X^ε dim(X)^2` itself is `∑ b(g, g)^ε` and need not vanish. -/
theorem gaussSum_pointed {G : Type u} {k : Type v} [AddCommGroup G] [Field k]
    (b : Bicharacter G k) (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) (ε : ℤˣ) :
    ¬ IsPremodular k θ ∧ gaussSum k θ ε = 0 :=
  ⟨not_isPremodular b θ, gaussSum_of_not_isPremodular (not_isPremodular b θ) ε⟩

/-- In the pointed category of a bicharacter with values in `ℂ`, which is not pre-modular, no
automorphism of the identity functor is positive, and both central charges take the default
value `0`. -/
theorem centralCharge_pointed {G : Type u} [AddCommGroup G] (b : Bicharacter G ℂ)
    (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) :
    ¬ IsPositiveTwist (RingHom.id ℂ) θ ∧ centralCharge (RingHom.id ℂ) θ = 0 ∧
      additiveCentralCharge θ = 0 :=
  ⟨fun h => not_isPremodular b θ h.1, centralCharge_of_not_isPremodular _ (not_isPremodular b θ),
    additiveCentralCharge_of_not_isPremodular (not_isPremodular b θ)⟩

end Pointed

/-! ### Graded vector spaces: pre-modular fusion categories -/

section GradedVectorSpaces

open groupCohomology

/-- For an abelian 3-cocycle `(ω, c)` on a finite abelian group `G`, the fusion category
`Vec_G^(ω,c)` of graded vector spaces with the twist `c(g, g)` is pre-modular, and its Gauss
sums are the Gauss sums `∑ q(g)^(±1)` of the quadratic function `q(g) = c(g, g)`. -/
theorem gaussSum_vecG {k : Type u} [Field k] {G : Type v} [CommGroup G] [Fintype G]
    (ζ : mulAbelianCocycles₃ G kˣ) (ε : ℤˣ) :
    IsPremodular k (VecG.twist ζ) ∧
      gaussSum k (VecG.twist ζ) ε = ∑ g : G, ((ζ.1.2 g g : kˣ) : k) ^ (ε : ℤ) := by
  refine ⟨VecG.isPremodular_twist ζ, ?_⟩
  rw [(VecG.isPremodular_twist ζ).gaussSum_eq, gaussSumAux,
    ← finsum_comp_equiv (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ)),
    finsum_eq_sum_of_fintype]
  simp only [VecG.twistScalar_twist_out, VecG.ribbonScalarDim_twist_out, one_pow, mul_one]

/-- The twist `c(g, g)` of the category `Vec_G^(ω,c)` of graded vector spaces of a finite
abelian group over `ℂ` is positive: the category is pre-modular and every simple object has
dimension `1`. -/
theorem isPositiveTwist_vecG {G : Type v} [CommGroup G] [Finite G]
    (ζ : mulAbelianCocycles₃ G ℂˣ) : IsPositiveTwist (RingHom.id ℂ) (VecG.twist ζ) := by
  refine ⟨VecG.isPremodular_twist ζ, fun a => ?_⟩
  obtain ⟨g, rfl⟩ := (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle ζ)).surjective a
  exact ⟨1, one_pos, by rw [VecG.ribbonScalarDim_twist_out]; simp⟩

/-- Graded vector spaces over any field `k` with an embedding `φ` into `ℂ`: for an abelian
3-cocycle `(ω, c)` on a finite abelian group `G`, the twist `c(g, g)` is positive for `φ`, and
the multiplicative central charge is the normalised Gauss sum `(∑ φ(c(g, g))) / √|G|` of the
quadratic function `φ(c(g, g))`. -/
theorem centralCharge_vecG_embedding {k : Type u} [Field k] {G : Type v} [CommGroup G]
    [Fintype G] (ζ : mulAbelianCocycles₃ G kˣ) (φ : k →+* ℂ) :
    IsPositiveTwist φ (VecG.twist ζ) ∧
      centralCharge φ (VecG.twist ζ) =
        (∑ g : G, φ ((ζ.1.2 g g : kˣ) : k)) / (Real.sqrt (Fintype.card G) : ℝ) := by
  refine ⟨⟨VecG.isPremodular_twist ζ, fun a => ?_⟩, ?_⟩
  · obtain ⟨g, rfl⟩ := (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ)).surjective a
    exact ⟨1, one_pos, by rw [VecG.ribbonScalarDim_twist_out, map_one, Complex.ofReal_one]⟩
  · rw [centralCharge_eq, (gaussSum_vecG ζ 1).2, VecG.premodularDim_twist,
      Nat.card_eq_fintype_card, map_sum, map_natCast, Complex.natCast_re]
    simp only [Units.val_one, zpow_one]

/-- The semion with the complex conjugation as embedding of `ℂ` into itself: the
multiplicative central charge is `(1 - i) / √2`, the complex conjugate of the multiplicative
central charge `(1 + i) / √2` for the identity embedding. -/
theorem centralCharge_vecG_semion_conj
    (h₁ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
    (h₂ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1) :
    centralCharge (starRingEnd ℂ)
        (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2)
          (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) =
      (1 - Complex.I) / (Real.sqrt 2 : ℝ) := by
  rw [(centralCharge_vecG_embedding _ _).2, Fintype.sum_equiv Multiplicative.toAdd
    (fun g => (starRingEnd ℂ) (((mulAbelianCocycles₃.cyclic (n := 2)
      (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂).1.2 g g : ℂˣ) : ℂ))
    (fun x : ZMod 2 => (starRingEnd ℂ)
      (((Units.mk0 Complex.I Complex.I_ne_zero) ^ (x.val * x.val) : ℂˣ) : ℂ)) (fun _ => rfl),
    sum_zmod_two]
  simp [ZMod.val_one, sub_eq_add_neg]

/-- A sum over the group `ℤ/2 × ℤ/2`, written multiplicatively. -/
theorem sum_multiplicative_zmod_two_prod {M : Type*} [AddCommMonoid M]
    (f : Multiplicative (ZMod 2 × ZMod 2) → M) :
    ∑ p, f p = f (Multiplicative.ofAdd (0, 0)) + f (Multiplicative.ofAdd (0, 1)) +
      f (Multiplicative.ofAdd (1, 0)) + f (Multiplicative.ofAdd (1, 1)) := by
  rw [Fintype.sum_equiv Multiplicative.toAdd f (fun x => f (Multiplicative.ofAdd x))
    (fun _ => rfl), sum_zmod_two_prod]

/-- The toric code as a category of graded vector spaces (`ℤ/2 × ℤ/2`, braiding
`(-1)^(a b')`) is a modular fusion category with Gauss sum `1 + 1 + 1 - 1 = 2`, dimension
`4`, multiplicative central charge `2 / √4 = 1` and additive central charge `0`. -/
theorem centralCharge_vecG_toric :
    IsModular ℂ (VecG.twist (VecG.toricCocycle ℂ)) ∧
      gaussSum ℂ (VecG.twist (VecG.toricCocycle ℂ)) 1 = 2 ∧
      premodularDim ℂ (VecG.twist (VecG.toricCocycle ℂ)) = 4 ∧
      centralCharge (RingHom.id ℂ) (VecG.twist (VecG.toricCocycle ℂ)) = 1 ∧
      additiveCentralCharge (VecG.twist (VecG.toricCocycle ℂ)) = 0 := by
  have hmod : IsModular ℂ (VecG.twist (VecG.toricCocycle ℂ)) :=
    (VecG.isModular_twist_iff _).2 (VecG.toricCocycle_nondegenerate two_ne_zero)
  have hτ : gaussSum ℂ (VecG.twist (VecG.toricCocycle ℂ)) 1 = 2 := by
    rw [(gaussSum_vecG _ 1).2, sum_multiplicative_zmod_two_prod]
    simp only [VecG.toricCocycle_braid_self, toAdd_ofAdd]
    norm_num
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd : premodularDim ℂ (VecG.twist (VecG.toricCocycle ℂ)) = 4 := by
    rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card]
    simp only [Fintype.card_multiplicative, Fintype.card_prod, ZMod.card, Nat.cast_ofNat,
      Nat.reduceMul]
  have hξ : centralCharge (RingHom.id ℂ) (VecG.twist (VecG.toricCocycle ℂ)) = 1 := by
    rw [centralCharge_id, hτ, hd, Complex.re_ofNat, h4]
    norm_num
  exact ⟨hmod, hτ, hd, hξ, by rw [additiveCentralCharge_eq, hξ, chargeOfPhase_one]⟩

/-- The three fermion category as a category of graded vector spaces (`ℤ/2 × ℤ/2`, braiding
`(-1)^(a a' + b b' + a b')`) is a modular fusion category with Gauss sum
`1 - 1 - 1 - 1 = -2`, multiplicative central charge `-2 / √4 = -1` and additive central charge
`4` modulo `8`. -/
theorem centralCharge_vecG_threeFermion :
    IsModular ℂ (VecG.twist (VecG.threeFermionCocycle ℂ)) ∧
      gaussSum ℂ (VecG.twist (VecG.threeFermionCocycle ℂ)) 1 = -2 ∧
      centralCharge (RingHom.id ℂ) (VecG.twist (VecG.threeFermionCocycle ℂ)) = -1 ∧
      additiveCentralCharge (VecG.twist (VecG.threeFermionCocycle ℂ)) =
        ((4 : ℚ) : AddCircle (8 : ℚ)) := by
  have hmod : IsModular ℂ (VecG.twist (VecG.threeFermionCocycle ℂ)) :=
    (VecG.isModular_twist_iff _).2 (VecG.threeFermionCocycle_nondegenerate two_ne_zero)
  have hne : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 → Multiplicative.ofAdd x ≠ 1 := fun x hx h =>
    hx (Multiplicative.ofAdd.injective h)
  have hτ : gaussSum ℂ (VecG.twist (VecG.threeFermionCocycle ℂ)) 1 = -2 := by
    rw [(gaussSum_vecG _ 1).2, sum_multiplicative_zmod_two_prod]
    simp only [VecG.threeFermionCocycle_braid_self]
    rw [if_pos (show Multiplicative.ofAdd ((0, 0) : ZMod 2 × ZMod 2) = 1 from rfl),
      if_neg (hne (0, 1) (by decide)), if_neg (hne (1, 0) (by decide)),
      if_neg (hne (1, 1) (by decide))]
    norm_num
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hξ : centralCharge (RingHom.id ℂ) (VecG.twist (VecG.threeFermionCocycle ℂ)) = -1 := by
    rw [centralCharge_id, hτ, VecG.premodularDim_twist, Nat.card_eq_fintype_card]
    simp only [Fintype.card_multiplicative, Fintype.card_prod, ZMod.card, Nat.cast_ofNat,
      Nat.reduceMul, Complex.re_ofNat, h4]
    norm_num
  exact ⟨hmod, hτ, hξ, by rw [additiveCentralCharge_eq, hξ, chargeOfPhase_neg_one]⟩

/-- The model of super vector spaces as a category of graded vector spaces (`ℤ/2`, braiding
`(-1)^(a b)`) is a pre-modular fusion category that is not modular: both Gauss sums are
`1 - 1 = 0`, and the multiplicative central charge is `0`. -/
theorem gaussSum_vecG_sVec (ε : ℤˣ) :
    IsPremodular ℂ (VecG.twist (VecG.sVecCocycle ℂ)) ∧
      ¬ IsModular ℂ (VecG.twist (VecG.sVecCocycle ℂ)) ∧
      gaussSum ℂ (VecG.twist (VecG.sVecCocycle ℂ)) ε = 0 ∧
      centralCharge (RingHom.id ℂ) (VecG.twist (VecG.sVecCocycle ℂ)) = 0 := by
  have hτ : ∀ ε : ℤˣ, gaussSum ℂ (VecG.twist (VecG.sVecCocycle ℂ)) ε = 0 := by
    intro ε
    rw [(gaussSum_vecG _ ε).2, Fintype.sum_equiv Multiplicative.toAdd
      (fun g => (((VecG.sVecCocycle ℂ).1.2 g g : ℂˣ) : ℂ) ^ (ε : ℤ))
      (fun x : ZMod 2 => (((VecG.sVecCocycle ℂ).1.2 (Multiplicative.ofAdd x)
        (Multiplicative.ofAdd x) : ℂˣ) : ℂ) ^ (ε : ℤ)) (fun _ => rfl), sum_zmod_two]
    simp only [VecG.sVecCocycle_braid, toAdd_ofAdd, mul_zero, mul_one, VecG.zsign_zero,
      VecG.zsign_one]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  refine ⟨VecG.isPremodular_twist _, fun hmod => ?_, hτ ε, by rw [centralCharge_id, hτ, zero_div]⟩
  have h1 := (VecG.isModular_twist_iff _).1 hmod (Multiplicative.ofAdd 1)
    (fun _ => VecG.sVecCocycle_pairing _ _)
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- When the braiding of the category `Vec_G^(ω,c)` of graded vector spaces of a finite
abelian group is symmetric, that is `c(g, h) c(h, g) = 1`, the identity is a ribbon structure,
the category with it is pre-modular, and the dimension of the simple object of degree `g` with
respect to it is the sign `c(g, g)⁻¹`. -/
theorem ribbonScalarDim_vecG_refl {k : Type u} [Field k] {G : Type v} [CommGroup G] [Finite G]
    (ζ : mulAbelianCocycles₃ G kˣ) (hsym : ∀ g h, ζ.1.2 g h * ζ.1.2 h g = 1) (g : G) :
    IsPremodular k (Iso.refl (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))) ∧
      ribbonScalarDim k (Iso.refl (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))))
        (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ) g).out =
          (((ζ.1.2 g g)⁻¹ : kˣ) : k) := by
  refine ⟨⟨(VecG.isPremodular_twist ζ).1, fun X Y => ?_, fun X => ?_⟩, ?_⟩
  · simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj]
    rw [tensorHom_id, id_whiskerRight, Category.comp_id, VecG.double_braiding_eq]
    exact ((VecG.mono_refl_eq_id_iff _ _).2 fun p => by rw [hsym]; rfl).symm
  · simp
  · obtain ⟨e⟩ := VecG.nonempty_out_simpleClassEquiv_iso k (mulAbelianCocycles₃.toCocycle ζ) g
    have h1 : ribbonDim (Iso.refl (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))))
        (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) =
        ribbonTrace (VecG.twist ζ)
          ((VecG.twist ζ).inv.app (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g)) := by
      simp [ribbonDim, ribbonTrace]
    have h2 : (VecG.twist ζ).inv.app (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) =
        (((ζ.1.2 g g)⁻¹ : kˣ) : k) • 𝟙 (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) := by
      have h := (VecG.twist ζ).inv_hom_id_app (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g)
      rw [VecG.twist_hom_app_single, Linear.comp_smul] at h
      simp only [Functor.id_obj, Category.comp_id] at h
      rw [← h, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    have h3 : VecG.mat (𝟙 (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g)) = 1 :=
      VecG.mat_id _
    have h4 : Fintype.card (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g).ι = 1 :=
      Fintype.card_unique
    rw [ribbonScalarDim, ribbonDim_eq_of_iso _ e, h1, h2, VecG.ribbonTrace_twist, VecG.mat_smul,
      h3, Matrix.trace_smul, Matrix.trace_one]
    simp only [Functor.id_obj]
    rw [h4, Nat.cast_one, smul_eq_mul, mul_one]
    exact endScalar_smul_id k (VecG.id_unit_ne_zero _) _

/-- A ribbon structure of a pre-modular category that is not positive.  Super vector spaces,
as graded vector spaces of `ℤ/2` with the braiding `(-1)^(a b)`, are pre-modular also with the
trivial twist; for it the odd simple object has dimension `-1`, so the trivial twist is not
positive.  The positive ribbon structure is the twist `c(g, g)`, which is `-1` on the odd
simple object. -/
theorem not_isPositiveTwist_sVec_refl :
    IsPremodular ℂ
        (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))))) ∧
      ribbonScalarDim ℂ
        (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)))))
        (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))
          (Multiplicative.ofAdd 1)).out = -1 ∧
      ¬ IsPositiveTwist (RingHom.id ℂ)
        (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))))) ∧
      IsPositiveTwist (RingHom.id ℂ) (VecG.twist (VecG.sVecCocycle ℂ)) := by
  have h := ribbonScalarDim_vecG_refl (VecG.sVecCocycle ℂ) VecG.sVecCocycle_pairing
    (Multiplicative.ofAdd 1)
  have hd : ribbonScalarDim ℂ
      (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)))))
      (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))
        (Multiplicative.ofAdd 1)).out = -1 := by
    rw [h.2, VecG.sVecCocycle_braid]
    simp [VecG.zsign_one]
  refine ⟨h.1, hd, fun hp => ?_, isPositiveTwist_vecG _⟩
  obtain ⟨r, hr, hr'⟩ := ((isPositiveTwist_id_iff _).1 hp).2 (VecG.simpleClassEquiv ℂ
    (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)) (Multiplicative.ofAdd 1))
  rw [hd] at hr'
  have := congrArg Complex.re hr'
  simp at this
  linarith

/-- When the braiding of the category `Vec_G^(ω,c)` of graded vector spaces of a finite
abelian group is symmetric, the category with the trivial twist is pre-modular and both Gauss
sums are the order of the group, the dimension of the category: every simple object has twist
`1` and dimension `c(g, g)⁻¹ = ±1`, and the dimensions enter the sum through their squares.
For super vector spaces this is `1 · 1^2 + 1 · (-1)^2 = 2`, while for their positive twist,
which is `-1` on the odd simple object, both Gauss sums are `0`. -/
theorem gaussSum_vecG_refl {k : Type u} [Field k] {G : Type v} [CommGroup G] [Fintype G]
    (ζ : mulAbelianCocycles₃ G kˣ) (hsym : ∀ g h, ζ.1.2 g h * ζ.1.2 h g = 1) (ε : ℤˣ) :
    IsPremodular k (Iso.refl (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))) ∧
      gaussSum k (Iso.refl (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))) ε =
        (Fintype.card G : k) := by
  have hp := (ribbonScalarDim_vecG_refl ζ hsym 1).1
  refine ⟨hp, ?_⟩
  rw [hp.gaussSum_eq, gaussSumAux,
    ← finsum_comp_equiv (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ)),
    finsum_eq_sum_of_fintype]
  have h1 : ∀ g : G, twistScalar k (Iso.refl (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))))
      (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ) g).out = 1 := by
    intro g
    obtain ⟨e⟩ := VecG.nonempty_out_simpleClassEquiv_iso k (mulAbelianCocycles₃.toCocycle ζ) g
    rw [twistScalar, endScalar_app_eq_of_iso k (Iso.refl _).hom e]
    simpa using endScalar_smul_id k
      (VecG.id_single_ne_zero (ω := mulAbelianCocycles₃.toCocycle ζ) g) 1
  have h2 : ∀ g : G, (((ζ.1.2 g g)⁻¹ : kˣ) : k) ^ 2 = 1 := by
    intro g
    rw [← Units.val_pow_eq_pow_val, inv_pow, sq, hsym g g, inv_one, Units.val_one]
  simp only [h1, (ribbonScalarDim_vecG_refl ζ hsym _).2, h2, one_zpow, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The semion: graded vector spaces of `ℤ/2` with the cyclic abelian 3-cocycle of `i`, whose
twist on the non-trivial simple object is `i`, form a modular fusion category with Gauss sum
`1 + i`, multiplicative central charge `(1 + i) / √2 = exp(2πi/8)` and additive central charge
`1` modulo `8`. -/
theorem centralCharge_vecG_semion
    (h₁ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
    (h₂ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
    (ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
    (hζ : ζ = mulAbelianCocycles₃.cyclic (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂) :
    IsModular ℂ (VecG.twist ζ) ∧ gaussSum ℂ (VecG.twist ζ) 1 = 1 + Complex.I ∧
      centralCharge (RingHom.id ℂ) (VecG.twist ζ) = (1 + Complex.I) / (Real.sqrt 2 : ℝ) ∧
      additiveCentralCharge (VecG.twist ζ) = ((1 : ℚ) : AddCircle (8 : ℚ)) := by
  subst hζ
  set ξ : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero with hξdef
  have hsq : ξ ^ 2 ≠ 1 := by
    intro h
    have h1 := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, hξdef, Units.val_mk0, Complex.I_sq, Units.val_one] at h1
    norm_num at h1
  have hmod : IsModular ℂ (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) :=
    (VecG.isModular_twist_cyclic_iff ξ h₁ h₂).2
      (orderOf_eq_prime (by rw [← pow_mul]; exact h₁) hsq)
  have hτ : gaussSum ℂ (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) 1 =
      1 + Complex.I := by
    rw [(gaussSum_vecG _ 1).2, Fintype.sum_equiv Multiplicative.toAdd
      (fun g => (((mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂).1.2 g g : ℂˣ) : ℂ) ^
        ((1 : ℤˣ) : ℤ))
      (fun x : ZMod 2 => ((ξ ^ (x.val * x.val) : ℂˣ) : ℂ) ^ ((1 : ℤˣ) : ℤ)) (fun _ => rfl),
      sum_zmod_two]
    simp [hξdef, ZMod.val_one]
  have hξ : centralCharge (RingHom.id ℂ)
      (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) =
      (1 + Complex.I) / (Real.sqrt 2 : ℝ) := by
    rw [centralCharge_id, hτ, VecG.premodularDim_twist, Nat.card_eq_fintype_card]
    simp only [Fintype.card_multiplicative, ZMod.card, Nat.cast_ofNat, Complex.re_ofNat]
  exact ⟨hmod, hτ, hξ,
    additiveCentralCharge_eq_of_chargePhase_eq _ (by rw [chargePhase_one, hξ])⟩

/-- Graded vector spaces of `ℤ/3` with the cyclic abelian 3-cocycle of the cube root of unity
`ω = (-1 + √3 i)/2`, whose twists are `1`, `ω`, `ω`, form a modular fusion category with Gauss
sum `1 + 2ω = √3 i`, multiplicative central charge `i` and additive central charge `2` modulo
`8`. -/
theorem centralCharge_vecG_zmod_three (h₁ : omega ^ (2 * 3) = 1) (h₂ : omega ^ (3 * 3) = 1)
    (ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℂˣ)
    (hζ : ζ = mulAbelianCocycles₃.cyclic omega h₁ h₂) :
    IsModular ℂ (VecG.twist ζ) ∧
      gaussSum ℂ (VecG.twist ζ) 1 = (Real.sqrt 3 : ℝ) * Complex.I ∧
      centralCharge (RingHom.id ℂ) (VecG.twist ζ) = Complex.I ∧
      additiveCentralCharge (VecG.twist ζ) = ((2 : ℚ) : AddCircle (8 : ℚ)) := by
  subst hζ
  have hsq : omega ^ 2 ≠ 1 := by
    intro h
    have h1 : omega = 1 := by
      have h3 := omega_pow_three
      rw [pow_succ, h, one_mul] at h3
      exact h3
    have h2 := congrArg (fun z : ℂˣ => (z : ℂ).re) h1
    simp [omega_coe] at h2
    norm_num at h2
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmod : IsModular ℂ (VecG.twist (mulAbelianCocycles₃.cyclic (n := 3) omega h₁ h₂)) :=
    (VecG.isModular_twist_cyclic_iff omega h₁ h₂).2
      (orderOf_eq_prime (by rw [← pow_mul]; exact h₁) hsq)
  have hτ : gaussSum ℂ (VecG.twist (mulAbelianCocycles₃.cyclic (n := 3) omega h₁ h₂)) 1 =
      (Real.sqrt 3 : ℝ) * Complex.I := by
    rw [(gaussSum_vecG _ 1).2, Fintype.sum_equiv Multiplicative.toAdd
      (fun g => (((mulAbelianCocycles₃.cyclic (n := 3) omega h₁ h₂).1.2 g g : ℂˣ) : ℂ) ^
        ((1 : ℤˣ) : ℤ))
      (fun x : ZMod 3 => ((omega ^ (x.val * x.val) : ℂˣ) : ℂ) ^ ((1 : ℤˣ) : ℤ))
      (fun _ => rfl), sum_zmod_three, ← one_add_two_mul_omega]
    have h4 : omega ^ 4 = omega := by
      rw [pow_succ, omega_pow_three, one_mul]
    have hv : (2 : ZMod 3).val = 2 := rfl
    simp only [ZMod.val_zero, ZMod.val_one, hv, mul_zero, pow_zero, mul_one, pow_one,
      Nat.reduceMul, h4, Units.val_one, zpow_one]
    ring
  have hξ : centralCharge (RingHom.id ℂ)
      (VecG.twist (mulAbelianCocycles₃.cyclic (n := 3) omega h₁ h₂)) = Complex.I := by
    rw [centralCharge_id, hτ, VecG.premodularDim_twist, Nat.card_eq_fintype_card]
    have h : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero']; norm_num
    simp only [Fintype.card_multiplicative, ZMod.card, Nat.cast_ofNat, Complex.re_ofNat]
    field_simp
  exact ⟨hmod, hτ, hξ, by rw [additiveCentralCharge_eq, hξ, chargeOfPhase_I]⟩

end GradedVectorSpaces

/-! ### Drinfeld centres -/

section Centre

open groupCohomology

/-- The Drinfeld centre of the spherical fusion category `Vec_G^ω` of graded vector spaces of
a finite group `G` with a 3-cocycle `ω`, with the twist of the pivotal structure that it
inherits, is a modular category whose two Gauss sums are the dimension `|G|` of `Vec_G^ω` and
whose dimension is `|G|^2`: its multiplicative central charge is `|G| / √(|G|^2) = 1` and its
additive central charge is `0`. -/
theorem centralCharge_drinfeldCenter_vecG {G : Type v} [Group G] [Finite G]
    (ω : mulCocycles₃ G ℂˣ) :
    IsModular ℂ (pivotalTwist (DrinfeldCenter (VecG ℂ ω)) pivotalIso pivotalIso_naturality) ∧
      (∀ ε : ℤˣ, gaussSum ℂ (pivotalTwist (DrinfeldCenter (VecG ℂ ω))
        pivotalIso pivotalIso_naturality) ε = (Nat.card G : ℂ)) ∧
      premodularDim ℂ (pivotalTwist (DrinfeldCenter (VecG ℂ ω))
        pivotalIso pivotalIso_naturality) = (Nat.card G : ℂ) ^ 2 ∧
      centralCharge (RingHom.id ℂ) (pivotalTwist (DrinfeldCenter (VecG ℂ ω))
        pivotalIso pivotalIso_naturality) = 1 ∧
      additiveCentralCharge (pivotalTwist (DrinfeldCenter (VecG ℂ ω))
        pivotalIso pivotalIso_naturality) = 0 := by
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hξ := VecG.centralCharge_pivotalTwist_drinfeldCenter ω
  exact ⟨VecG.isModular_pivotalTwist_drinfeldCenter ℂ ω hG,
    VecG.gaussSum_pivotalTwist_drinfeldCenter ℂ ω hG,
    VecG.premodularDim_pivotalTwist_drinfeldCenter ℂ ω hG, hξ,
    by rw [additiveCentralCharge_eq, hξ, chargeOfPhase_one]⟩

end Centre

/-! ### Quantum `sl₂` at a sixteenth root of unity: half-integer central charges -/

section QuantumSl2

open Complex QuantumSl2

/-- The unit `exp(2πi a/16)` of the complex numbers. -/
noncomputable def expSixteenth (a : ℕ) : ℂˣ :=
  Units.mk0 (exp (2 * Real.pi * I * a / 16)) (exp_ne_zero _)

/-- The quotient category of quantum `sl₂` at a parameter `s` with `s ^ 4` a primitive fourth
root of unity, with its twist, is a modular category with three simple objects, of twists `1`,
`s ^ 3`, `s ^ 8 = -1` and of dimensions `1`, `s ^ 2 + s ^ (-2)` of square `2`, and `1`: its
Gauss sums are `τ^± = 2 s ^ (± 3)`, its dimension is `4`, and its multiplicative central charge
for an embedding `φ` is `φ(s) ^ 3`, a primitive sixteenth root of unity. -/
theorem centralCharge_quantumSl2 {k : Type u} [Field k] {s : kˣ}
    (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) (φ : k →+* ℂ) :
    IsModular k (FundamentalQuotient.twist s) ∧
      (∀ ε : ℤˣ, gaussSum k (FundamentalQuotient.twist s) ε = 2 * ((s : k) ^ 3) ^ (ε : ℤ)) ∧
      premodularDim k (FundamentalQuotient.twist s) = 4 ∧
      centralCharge φ (FundamentalQuotient.twist s) = φ (s : k) ^ 3 ∧
      IsPrimitiveRoot (centralCharge φ (FundamentalQuotient.twist s)) 16 :=
  ⟨FundamentalQuotient.isModular_twist_four hs, FundamentalQuotient.gaussSum_twist_four hs,
    FundamentalQuotient.premodularDim_twist_four hs,
    FundamentalQuotient.centralCharge_twist_four hs φ,
    FundamentalQuotient.isPrimitiveRoot_centralCharge_twist_four hs φ⟩

/-- Quantum `sl₂` at `s = exp(2πi/16)`: a modular category whose twist is positive, the
dimensions of the simple objects being `1`, `√2`, `1`, of central charge `ξ = exp(2πi 3/16)`,
that is `c = 3/2`. -/
theorem additiveCentralCharge_quantumSl2_one :
    IsModular ℂ (FundamentalQuotient.twist (expSixteenth 1)) ∧
      IsPositiveTwist (RingHom.id ℂ) (FundamentalQuotient.twist (expSixteenth 1)) ∧
      centralCharge (RingHom.id ℂ) (FundamentalQuotient.twist (expSixteenth 1)) =
        exp (2 * Real.pi * I * 3 / 16) ∧
      additiveCentralCharge (FundamentalQuotient.twist (expSixteenth 1)) =
        (((3 / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ)) := by
  have hs : ((expSixteenth 1 : ℂˣ) : ℂ) = exp (2 * Real.pi * I * (1 : ℕ) / 16) := rfl
  refine ⟨FundamentalQuotient.isModular_twist_of_eq_exp odd_one hs,
    (FundamentalQuotient.isPositiveTwist_twist_of_eq_exp_iff odd_one hs).mpr ?_, ?_, ?_⟩
  · rw [Nat.cast_one, mul_one]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · rw [FundamentalQuotient.centralCharge_twist_of_eq_exp odd_one hs, Nat.cast_one, mul_one]
  · rw [FundamentalQuotient.additiveCentralCharge_twist_of_eq_exp odd_one hs, Nat.cast_one,
      mul_one]

/-- Quantum `sl₂` at `s = exp(2πi 11/16)`: the twists of the simple objects are `1`,
`exp(2πi/16)`, `-1` and their dimensions are `1`, `-√2`, `1`.  It is a modular category whose
twist is not positive, of central charge `ξ = exp(2πi/16)`, that is `c = 1/2`. -/
theorem additiveCentralCharge_quantumSl2_eleven :
    IsModular ℂ (FundamentalQuotient.twist (expSixteenth 11)) ∧
      ¬ IsPositiveTwist (RingHom.id ℂ) (FundamentalQuotient.twist (expSixteenth 11)) ∧
      centralCharge (RingHom.id ℂ) (FundamentalQuotient.twist (expSixteenth 11)) =
        exp (2 * Real.pi * I / 16) ∧
      additiveCentralCharge (FundamentalQuotient.twist (expSixteenth 11)) =
        (((1 / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ)) := by
  have ho : Odd 11 := by decide
  have hs : ((expSixteenth 11 : ℂˣ) : ℂ) = exp (2 * Real.pi * I * (11 : ℕ) / 16) := rfl
  have hξ : centralCharge (RingHom.id ℂ) (FundamentalQuotient.twist (expSixteenth 11)) =
      exp (2 * Real.pi * I / 16) := by
    rw [FundamentalQuotient.centralCharge_twist_of_eq_exp ho hs,
      show 2 * (Real.pi : ℂ) * I * (3 * ((11 : ℕ) : ℂ)) / 16 =
        2 * Real.pi * I / 16 + ((2 : ℕ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      exp_add, exp_nat_mul_two_pi_mul_I, mul_one]
  refine ⟨FundamentalQuotient.isModular_twist_of_eq_exp ho hs, fun hp => ?_, hξ, ?_⟩
  · have h1 := (FundamentalQuotient.isPositiveTwist_twist_of_eq_exp_iff ho hs).mp hp
    have h2 : Real.cos (Real.pi * ((11 : ℕ) : ℝ) / 4 - 2 * Real.pi) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by push_cast; linarith [Real.pi_pos])
        (by push_cast; linarith [Real.pi_pos])
    rw [Real.cos_sub_two_pi] at h2
    exact lt_asymm h1 h2
  · rw [additiveCentralCharge_eq, hξ, chargeOfPhase_exp_sixteenth]

/-- Every odd multiple of `1/2` is the additive central charge of a modular category: `c = n/2`
for quantum `sl₂` at `s = exp(2πi 11n/16)`. -/
theorem additiveCentralCharge_quantumSl2_odd (n : ℕ) (hn : Odd n) :
    IsModular ℂ (FundamentalQuotient.twist (expSixteenth (11 * n))) ∧
      additiveCentralCharge (FundamentalQuotient.twist (expSixteenth (11 * n))) =
        (((n / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ)) := by
  have ho : Odd (11 * n) := (by decide : Odd 11).mul hn
  have hs : ((expSixteenth (11 * n) : ℂˣ) : ℂ) =
      exp (2 * Real.pi * I * ((11 * n : ℕ) : ℂ) / 16) := rfl
  refine ⟨FundamentalQuotient.isModular_twist_of_eq_exp ho hs, ?_⟩
  rw [FundamentalQuotient.additiveCentralCharge_twist_of_eq_exp ho hs, eq_comm, ← sub_eq_zero,
    ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨-(2 * n), by rw [zsmul_eq_mul]; push_cast; ring⟩

end QuantumSl2

/-! ### General properties -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- In a pre-modular category over an algebraically closed field the Gauss sum is the sum of
the sources: there are finitely many classes of simple objects, the twist of the
representative of a class `a` is a non-zero scalar `t a`, its dimension is a scalar `d a`, and
`τ^ε = ∑ t(a)^ε d(a)^2`. -/
theorem gaussSum_of_isPremodular [IsAlgClosed k] (h : IsPremodular k θ) (ε : ℤˣ) :
    ∃ (_ : Fintype (SimpleClass C)) (t d : SimpleClass C → k),
      (∀ a, θ.hom.app a.out = t a • 𝟙 a.out ∧ t a ≠ 0) ∧
        (∀ a, ribbonDim θ a.out = d a • 𝟙 (𝟙_ C)) ∧
        gaussSum k θ ε = ∑ a, t a ^ (ε : ℤ) * d a ^ 2 := by
  have := h.1
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine ⟨inferInstance, fun a => twistScalar k θ a.out,
    fun a => ribbonScalarDim k θ a.out, fun a => ⟨?_, ?_⟩, fun a => ?_, ?_⟩
  · exact (twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k a.out)).symm
  · exact twistScalar_ne_zero k θ (IsLocallyFinite.bijective_algebraMap_end k a.out)
  · exact (endScalar_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) _).symm
  · rw [h.gaussSum_eq, gaussSumAux, finsum_eq_sum_of_fintype]

/-- Outside the pre-modular categories the Gauss sums are `0`: so they are for every
automorphism `θ` of the identity functor that is not a ribbon structure, and for every
category that is not a fusion category. -/
theorem gaussSum_eq_zero_of_not_isPremodular (ε : ℤˣ) :
    (¬ IsPremodular k θ → gaussSum k θ ε = 0) ∧ (¬ IsRibbon θ → gaussSum k θ ε = 0) ∧
      (¬ IsFusion k C → gaussSum k θ ε = 0) :=
  ⟨fun h => TensorCat.gaussSum_of_not_isPremodular h ε,
    fun h => TensorCat.gaussSum_of_not_isPremodular (fun h' => h h'.2) ε,
    fun h => TensorCat.gaussSum_of_not_isPremodular (fun h' => h h'.1) ε⟩

/-- The Gauss sums of a pre-modular category do not depend on the chosen representatives of
the classes of simple objects: any simple objects `r a` in the classes `a` give the same
sums. -/
theorem gaussSum_representatives (h : IsPremodular k θ) (ε : ℤˣ) (r : SimpleClass C → C)
    (hr : ∀ a, Nonempty (r a ≅ a.out)) :
    gaussSum k θ ε =
      ∑ᶠ a : SimpleClass C, twistScalar k θ (r a) ^ (ε : ℤ) * ribbonScalarDim k θ (r a) ^ 2 :=
  h.gaussSum_eq_finsum_of_iso k ε r hr

/-- The classical Gauss sums: in a pre-modular category whose simple objects are invertible and of
dimension `1` the Gauss sums are those of its pre-metric group, the group of the simple objects with
the quadratic function `a ↦ c(a, a)` of the braiding. -/
theorem gaussSum_eq_gaussSum_preMetricGroup [IsAlgClosed k] (h : IsPremodular k θ)
    (hd : ∀ a : SimpleClass C, ribbonScalarDim k θ a.out = 1) {P : PreMetricGroup.{u} kˣ}
    (hP : IsPreMetricGroupOf k C P) (ε : ℤˣ) : gaussSum k θ ε = P.gaussSum ε :=
  Checks.gaussSum_eq_gaussSum_of_isPreMetricGroupOf k h hd hP ε

end General

section GeneralComplex

open Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Positivity does not depend on the chosen representatives: a twist is positive exactly when
the category is pre-modular and every simple object has a positive real dimension. -/
theorem isPositiveTwist_representatives :
    IsPositiveTwist (RingHom.id ℂ) θ ↔ IsPremodular ℂ θ ∧
      ∀ X : C, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = (r : ℂ) :=
  isPositiveTwist_iff_forall_simple _ θ

/-- The notion of the source back: for the twist of a spherical structure on a braided
category, positivity of the twist is positivity of the spherical structure, every simple object
having a positive real dimension in the spherical structure, as soon as the category with this
twist is pre-modular. -/
theorem isPositiveTwist_pivotalTwist_iff [PivotalCategoryB C] [IsSpherical C] :
    IsPositiveTwist (RingHom.id ℂ) (pivotalTwist C
      pivotalIso pivotalIso_naturality) ↔ IsPremodular ℂ (pivotalTwist C
      pivotalIso pivotalIso_naturality) ∧
      ∀ X : C, Simple X → ∃ r : ℝ, 0 < r ∧ PivotalCategoryB.scalarDim ℂ X = (r : ℂ) := by
  rw [isPositiveTwist_iff_forall_simple]
  simp only [ribbonScalarDim_pivotalTwist, RingHom.id_apply]

/-- Conversely, every ribbon structure of a pre-modular category is the twist of a spherical
structure.  In a pre-modular category over `ℂ` with ribbon structure `θ`, the pivotal
structure `u ∘ θ` of the twist `θ` is spherical, its dimensions are the dimensions with
respect to `θ`, and `θ` is positive exactly when every simple object has a positive real
dimension for that spherical structure. -/
theorem isPositiveTwist_iff_twistPivotal (h : IsPremodular ℂ θ) :
    IsSphericalOf (twistPivotal θ h.2.1) ∧
      (∀ X : C, scalarDimOf (twistPivotal θ h.2.1) X = ribbonScalarDim ℂ θ X) ∧
      (IsPositiveTwist (RingHom.id ℂ) θ ↔ ∀ a : SimpleClass C, ∃ r : ℝ, 0 < r ∧
        scalarDimOf (twistPivotal θ h.2.1) a.out = (r : ℂ)) := by
  have hd : ∀ X : C, scalarDimOf (twistPivotal θ h.2.1) X = ribbonScalarDim ℂ θ X := fun X =>
    congrArg (endScalar ℂ) (h.2.ribbonTrace_eq_leftTrace_twistPivotal (𝟙 X)).symm
  refine ⟨isSpherical_twistPivotal h.2, hd, ?_⟩
  simp only [hd]
  exact ⟨fun hp => hp.2, fun hp => ⟨h, hp⟩⟩

/-- For a positive twist on a category with finitely many classes of simple objects, and at
least one, the sum of the squares of the dimensions is a positive real number. -/
theorem premodularDim_pos_of_isPositiveTwist (h : IsPositiveTwist (RingHom.id ℂ) θ)
    [Finite (SimpleClass C)] [Nonempty (SimpleClass C)] :
    ∃ r : ℝ, 0 < r ∧ premodularDim ℂ θ = (r : ℂ) :=
  h.exists_premodularDim_eq

/-- For every automorphism `θ` of the identity functor the multiplicative central charge is the
quotient `τ^+ / √(dim C)` of the Gauss sum by the square root of the real part of the
dimension, and outside the pre-modular categories both central charges take the default value
`0`. -/
theorem centralCharge_eq_div :
    centralCharge (RingHom.id ℂ) θ = gaussSum ℂ θ 1 / (Real.sqrt (premodularDim ℂ θ).re : ℝ) ∧
      (¬ IsPremodular ℂ θ → centralCharge (RingHom.id ℂ) θ = 0 ∧ additiveCentralCharge θ = 0) :=
  ⟨centralCharge_id θ, fun h =>
    ⟨centralCharge_of_not_isPremodular _ h, additiveCentralCharge_of_not_isPremodular h⟩⟩

/-- The square root in the multiplicative central charge: when the sum `dim C` of the squares
of the dimensions is a positive real number `r`, the central charge is `τ^+ / √r` with
`√r > 0` and `(√r)^2 = dim C`. -/
theorem centralCharge_mul_sqrt (r : ℝ) (hr : 0 < r) (h : premodularDim ℂ θ = (r : ℂ)) :
    centralCharge (RingHom.id ℂ) θ * (Real.sqrt r : ℝ) = gaussSum ℂ θ 1 ∧ 0 < Real.sqrt r ∧
      ((Real.sqrt r : ℝ) : ℂ) ^ 2 = premodularDim ℂ θ := by
  have h0 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have h1 : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, ofReal_eq_zero]; exact h0.ne'
  refine ⟨?_, h0, ?_⟩
  · rw [centralCharge_id, h, ofReal_re, div_mul_cancel₀ _ h1]
  · rw [h, ← ofReal_pow, Real.sq_sqrt hr.le]

/-- The additive central charge is the class of the rational number `q` as soon as the
multiplicative central charge is `exp(2πi q/8)`. -/
theorem additiveCentralCharge_of_exp (q : ℚ)
    (h : centralCharge (RingHom.id ℂ) θ = exp (2 * Real.pi * I * q / 8)) :
    additiveCentralCharge θ = (q : AddCircle (8 : ℚ)) :=
  additiveCentralCharge_eq_of_chargePhase_eq θ (by rw [chargePhase_coe, h])

/-- When the multiplicative central charge `ξ` is a root of unity, the additive central charge
is the class of a rational number `q` with `ξ = exp(2πi q/8)`. -/
theorem exp_additiveCentralCharge {n : ℕ} (hn : n ≠ 0)
    (h : centralCharge (RingHom.id ℂ) θ ^ n = 1) :
    ∃ q : ℚ, additiveCentralCharge θ = (q : AddCircle (8 : ℚ)) ∧
      centralCharge (RingHom.id ℂ) θ = exp (2 * Real.pi * I * q / 8) := by
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (additiveCentralCharge θ)
  refine ⟨q, hq.symm, ?_⟩
  rw [← chargePhase_coe, ← chargePhase_additiveCentralCharge θ hn h]
  exact congrArg chargePhase hq.symm

/-- The class is well defined: two rational numbers `q`, `q'` with
`exp(2πi q/8) = exp(2πi q'/8)` differ by a multiple of `8`. -/
theorem additiveCentralCharge_unique (q q' : ℚ)
    (h : centralCharge (RingHom.id ℂ) θ = exp (2 * Real.pi * I * q / 8))
    (h' : centralCharge (RingHom.id ℂ) θ = exp (2 * Real.pi * I * q' / 8)) :
    ∃ m : ℤ, q - q' = 8 * m := by
  have h1 := additiveCentralCharge_of_exp θ q h
  rw [additiveCentralCharge_of_exp θ q' h', eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨m, hm⟩ := h1
  exact ⟨m, by rw [← hm]; simp [mul_comm]⟩

/-- A multiplicative central charge `exp(2πi/16)`, the value for the Ising categories, gives
the additive central charge `1/2`. -/
theorem additiveCentralCharge_of_exp_sixteenth
    (h : centralCharge (RingHom.id ℂ) θ = exp (2 * Real.pi * I / 16)) :
    additiveCentralCharge θ = (((1 / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ)) := by
  rw [additiveCentralCharge_eq, h, chargeOfPhase_exp_sixteenth]

/-- The additive central charge is `0` when the multiplicative central charge is not a root of
unity. -/
theorem additiveCentralCharge_default
    (h : ∀ n : ℕ, n ≠ 0 → centralCharge (RingHom.id ℂ) θ ^ n ≠ 1) :
    additiveCentralCharge θ = 0 :=
  additiveCentralCharge_of_not_root θ h

/-- When the multiplicative central charge `ξ` is a root of unity, the additive central charge
is one of the sixteen multiples of `1/2` modulo `8` exactly when `ξ^16 = 1`. -/
theorem additiveCentralCharge_mem_half {n : ℕ} (hn : n ≠ 0)
    (h : centralCharge (RingHom.id ℂ) θ ^ n = 1) :
    (additiveCentralCharge θ ∈
        AddSubgroup.zmultiples (((1 / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ)) ↔
      centralCharge (RingHom.id ℂ) θ ^ 16 = 1) ∧
      Nat.card (AddSubgroup.zmultiples (((1 / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ))) = 16 :=
  ⟨additiveCentralCharge_mem_zmultiples_half_iff θ hn h, card_zmultiples_half⟩

end GeneralComplex

/-! ### The embedding into the complex numbers -/

section Embedding

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (φ ψ : k →+* ℂ)
  (θ : 𝟭 C ≅ 𝟭 C)

/-- For every embedding `φ` and every automorphism `θ` of the identity functor, the
multiplicative central charge is the image of the Gauss sum `τ^+` divided by the square root
of the real part of the image of the dimension, and it is `0` outside the pre-modular
categories. -/
theorem centralCharge_embedding :
    centralCharge φ θ =
        φ (gaussSum k θ 1) / (Real.sqrt (φ (premodularDim k θ)).re : ℝ) ∧
      (¬ IsPremodular k θ → centralCharge φ θ = 0) :=
  ⟨centralCharge_eq φ θ, centralCharge_of_not_isPremodular φ⟩

/-- Positivity for an embedding does not depend on the chosen representatives: a twist is
positive for `φ` exactly when the category is pre-modular and `φ` maps the dimension of every
simple object to a positive real number. -/
theorem isPositiveTwist_embedding_representatives :
    IsPositiveTwist φ θ ↔ IsPremodular k θ ∧
      ∀ X : C, Simple X → ∃ r : ℝ, 0 < r ∧ φ (ribbonScalarDim k θ X) = (r : ℂ) :=
  isPositiveTwist_iff_forall_simple φ θ

/-- The multiplicative central charge depends on the embedding: for the complex conjugate of
an embedding it is the complex conjugate.  Positivity of a twist is the same for an embedding
and for its complex conjugate. -/
theorem centralCharge_conj_embedding :
    centralCharge ((starRingEnd ℂ).comp φ) θ = (starRingEnd ℂ) (centralCharge φ θ) ∧
      (IsPositiveTwist ((starRingEnd ℂ).comp φ) θ ↔ IsPositiveTwist φ θ) :=
  ⟨centralCharge_conj φ θ, isPositiveTwist_conj_iff φ θ⟩

/-- Only the restriction of the embedding to a subfield that contains the dimensions of the
simple objects matters for positivity, and only its restriction to a subfield that contains
the Gauss sum `τ^+` and the dimension of the category matters for the multiplicative central
charge: the sources fix the embedding on the subfield of cyclotomic, or of algebraic,
numbers. -/
theorem centralCharge_embedding_subfield (K : Subfield k) (h : ∀ x ∈ K, φ x = ψ x) :
    ((∀ a : SimpleClass C, ribbonScalarDim k θ a.out ∈ K) →
        (IsPositiveTwist φ θ ↔ IsPositiveTwist ψ θ)) ∧
      (gaussSum k θ 1 ∈ K → premodularDim k θ ∈ K → centralCharge φ θ = centralCharge ψ θ) := by
  refine ⟨fun hK => and_congr_right fun _ => forall_congr' fun a => ?_, fun h₁ h₂ => ?_⟩
  · rw [h _ (hK a)]
  · rw [centralCharge_eq, centralCharge_eq, h _ h₁, h _ h₂]

/-- When the dimension of the category is the square of a natural number `n`, the
multiplicative central charge is the image of `τ⁺ / n` under the embedding: it is then the
image of an element of the field that does not depend on the embedding. -/
theorem centralCharge_of_dim_eq_sq (n : ℕ) (h : premodularDim k θ = (n : k) ^ 2) :
    centralCharge φ θ = φ (gaussSum k θ 1 / n) :=
  centralCharge_of_premodularDim_eq_sq φ θ n h

variable {θ}

/-- The dimension of a pre-modular category over an algebraically closed field is totally
positive: every embedding maps the dimension of each simple object to a real number and the
sum `dim C` of their squares to a positive real number `r`.  So the root in the
multiplicative central charge is the positive square root of a positive number,
`ξ(C) √r = φ(τ⁺)`, and its default for a real part `≤ 0` is not used in a pre-modular
category. -/
theorem premodularDim_pos_of_isPremodular [IsAlgClosed k] (h : IsPremodular k θ) :
    (∀ a : SimpleClass C, ∃ r : ℝ, φ (ribbonScalarDim k θ a.out) = (r : ℂ)) ∧
      ∃ r : ℝ, 0 < r ∧ φ (premodularDim k θ) = (r : ℂ) ∧
        centralCharge φ θ * (Real.sqrt r : ℝ) = φ (gaussSum k θ 1) :=
  ⟨h.exists_real_map_ribbonScalarDim φ, h.centralCharge_mul_sqrt φ⟩

/-- In the source's domain, an algebraically closed field, the central charge is the source's
`∑ θ_X dim(X)² / √(∑ dim(X)²)`: the twists of the simple objects are non-zero scalars `t`, the
dimensions are scalars `d`, the image of `∑ d²` is a positive real `r`, and `ξ` is the image of
`∑ t d²` divided by `√r`. -/
theorem centralCharge_eq_source [IsAlgClosed k] (h : IsPremodular k θ) :
    ∃ (_ : Fintype (SimpleClass C)) (t d : SimpleClass C → k),
      (∀ a, θ.hom.app a.out = t a • 𝟙 a.out ∧ t a ≠ 0) ∧
        (∀ a, ribbonDim θ a.out = d a • 𝟙 (𝟙_ C)) ∧
        ∃ r : ℝ, 0 < r ∧ φ (∑ a, d a ^ 2) = (r : ℂ) ∧
          centralCharge φ θ = φ (∑ a, t a * d a ^ 2) / (Real.sqrt r : ℝ) := by
  have := h.1
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨r, hr, hD, hξ⟩ := h.centralCharge_mul_sqrt φ
  refine ⟨inferInstance, fun a => twistScalar k θ a.out, fun a => ribbonScalarDim k θ a.out,
    fun a => ⟨?_, ?_⟩, fun a => ?_, r, hr, ?_, ?_⟩
  · exact (twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k a.out)).symm
  · exact twistScalar_ne_zero k θ (IsLocallyFinite.bijective_algebraMap_end k a.out)
  · exact (endScalar_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) _).symm
  · rw [← hD, h.premodularDim_eq, premodularDimAux, finsum_eq_sum_of_fintype]
  · have h0 : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
    rw [eq_div_iff h0, hξ, h.gaussSum_eq, gaussSumAux, finsum_eq_sum_of_fintype]
    simp

/-- For a twist that is positive for the embedding `φ`, over an algebraically closed field,
the image under `φ` of the dimension of a simple object is its Frobenius–Perron dimension. -/
theorem map_ribbonScalarDim_eq_FPdim [IsAlgClosed k] (h : IsPositiveTwist φ θ)
    (a : SimpleClass C) : φ (ribbonScalarDim k θ a.out) = ((FPdim a.out : ℝ) : ℂ) :=
  h.map_ribbonScalarDim_eq_FPdim a

end Embedding

/-! ### Twists and Gauss sums: multiplicativity, roots of unity, complex conjugation -/

section Properties

universe u₁ u₂ u₃

/-- The Gauss sums are multiplicative under the Deligne product: if `T : C × D ⥤ E` exhibits a
pre-modular category `E` as the Deligne product of the pre-modular categories `C` and `D` over
an algebraically closed field, compatibly with the braidings and the twists, then
`τ^ε(E) = τ^ε(C) τ^ε(D)`. -/
theorem gaussSum_deligneProduct {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C]
    {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D]
    {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E] [RightRigidCategory E]
    {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}
    (hC : IsPremodular k θ) (hD : IsPremodular k θ') (hE : IsPremodular k θE)
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y)))
    (ε : ℤˣ) : gaussSum k θE ε = gaussSum k θ ε * gaussSum k θ' ε :=
  gaussSum_eq_mul_of_isDeligneProduct hC hD hE hT hb hθ ε

/-- The dimension and the multiplicative central charge are multiplicative under the Deligne
product: if `T : C × D ⥤ E` exhibits a braided category `E` with duals as the Deligne product
of the pre-modular categories `C` and `D` over an algebraically closed field, compatibly with
the braidings and with an automorphism `θE` of the identity functor of `E`, then `E` with `θE`
is pre-modular, `dim E = dim C · dim D`, and `ξ(E) = ξ(C) ξ(D)` for every embedding of the
field into `ℂ`. -/
theorem centralCharge_deligneProduct {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C]
    {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D]
    {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E] [RightRigidCategory E]
    {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}
    (hC : IsPremodular k θ) (hD : IsPremodular k θ')
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y)))
    (φ : k →+* ℂ) :
    IsPremodular k θE ∧ premodularDim k θE = premodularDim k θ * premodularDim k θ' ∧
      centralCharge φ θE = centralCharge φ θ * centralCharge φ θ' :=
  have hE := isPremodular_of_isDeligneProduct hC hD hT hb hθ
  ⟨hE, premodularDim_eq_mul_of_isDeligneProduct hC hD hE hT hb hθ,
    centralCharge_eq_mul_of_isDeligneProduct hC hD hE hT hb hθ φ⟩

/-- The additive central charge is additive under the Deligne product of modular categories
over `ℂ`: in the situation of `centralCharge_deligneProduct`, with `C` and `D` modular,
`c(E) = c(C) + c(D)` in `ℚ/8ℤ`. -/
theorem additiveCentralCharge_deligneProduct
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C]
    {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D]
    {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
    [BraidedCategory E] [RightRigidCategory E]
    {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}
    (hC : IsModular ℂ θ) (hD : IsModular ℂ θ')
    (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y))) :
    additiveCentralCharge θE = additiveCentralCharge θ + additiveCentralCharge θ' :=
  additiveCentralCharge_eq_add_of_isDeligneProduct hC hD
    (isPremodular_of_isDeligneProduct hC.1 hD.1 hT hb hθ) hT hb hθ

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- In a pre-modular category over an algebraically closed field of characteristic zero the
twist of every simple object is a root of unity, and so both Gauss sums lie in the subfield
generated by the roots of unity. -/
theorem twistScalar_pow_eq_one_of_isPremodular (h : IsPremodular k θ) (ε : ℤˣ) :
    (∀ a : SimpleClass C, ∃ n : ℕ, n ≠ 0 ∧ twistScalar k θ a.out ^ n = 1) ∧
      gaussSum k θ ε ∈ maxCyclotomic k := by
  refine ⟨fun a => ?_, h.gaussSum_mem_maxCyclotomic k ε⟩
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (h.isOfFinOrder_twistScalar k a)
  exact ⟨n, hn.ne', hx⟩

/-- The complex conjugation of the maximal cyclotomic subfield, the automorphism inverting the
roots of unity, exchanges the two Gauss sums of a pre-modular category over an algebraically
closed field of characteristic zero: `τ^-` is the conjugate of `τ^+`. -/
theorem cyclotomicConj_gaussSum (h : IsPremodular k θ) (ε : ℤˣ) :
    ∃ z : maxCyclotomic k, (z : k) = gaussSum k θ ε ∧
      (cyclotomicConj k z : k) = gaussSum k θ (-ε) :=
  ⟨⟨_, h.gaussSum_mem_maxCyclotomic k ε⟩, rfl, h.cyclotomicConj_gaussSum k ε rfl⟩

/-- Over `ℂ` the Gauss sum `τ^-` of a pre-modular category is the complex conjugate of
`τ^+`, and conversely. -/
theorem conj_gaussSum {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] {η : 𝟭 D ≅ 𝟭 D}
    (h : IsPremodular ℂ η) (ε : ℤˣ) :
    (starRingEnd ℂ) (gaussSum ℂ η ε) = gaussSum ℂ η (-ε) := by
  obtain ⟨z, hz, hz'⟩ := cyclotomicConj_gaussSum h ε
  rw [← hz, ← hz', cyclotomicConj.complex_coe_apply]

/-- In a modular category over an algebraically closed field of characteristic zero the
quotient `τ^+ / τ^-` of the two Gauss sums is a root of unity. -/
theorem gaussSum_div_gaussSum_pow_eq_one_of_isModular (h : IsModular k θ) :
    ∃ n : ℕ, n ≠ 0 ∧ (gaussSum k θ 1 / gaussSum k θ (-1)) ^ n = 1 := by
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (h.isOfFinOrder_gaussSum_div_gaussSum k)
  exact ⟨n, hn.ne', hx⟩

/-- The central charge for a homomorphism `φ` of the field into `ℂ` is the multiplicative
central charge for the restriction of `φ` to the maximal cyclotomic subfield. -/
theorem centralCharge_eq_multiplicativeCentralCharge (φ : k →+* ℂ) (θ : 𝟭 C ≅ 𝟭 C) :
    centralCharge φ θ = multiplicativeCentralCharge (φ.comp (maxCyclotomic k).subtype) θ := by
  by_cases h : IsPremodular k θ
  · have := h.1
    rw [multiplicativeCentralCharge, dif_pos ⟨h, h.gaussSum_mem_maxCyclotomic k 1,
      globalDim_mem_maxCyclotomic k C⟩, centralCharge_eq, ← h.2.globalDim_eq_premodularDim k]
    rfl
  · rw [centralCharge_of_not_isPremodular φ h, multiplicativeCentralCharge,
      dif_neg fun h' => h h'.1]

/-- When the field is algebraic over `ℚ`, every embedding of its maximal cyclotomic subfield
into `ℂ` extends to a homomorphism `φ` of the field, so that the central charge for each such
embedding is a value of `centralCharge`. -/
theorem exists_centralCharge_eq_multiplicativeCentralCharge [Algebra.IsAlgebraic ℚ k]
    (ι : maxCyclotomic k →+* ℂ) (θ : 𝟭 C ≅ 𝟭 C) :
    ∃ φ : k →+* ℂ, (∀ x : maxCyclotomic k, φ x = ι x) ∧
      centralCharge φ θ = multiplicativeCentralCharge ι θ := by
  let : Algebra (maxCyclotomic k) ℂ := ι.toAlgebra
  have : IsScalarTower ℚ (maxCyclotomic k) k :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic (maxCyclotomic k) k := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  let ψ : k →ₐ[maxCyclotomic k] ℂ := IsAlgClosed.lift
  have h : (ψ.toRingHom).comp (maxCyclotomic k).subtype = ι := RingHom.ext fun x => ψ.commutes x
  exact ⟨ψ.toRingHom, fun x => RingHom.congr_fun h x,
    by rw [centralCharge_eq_multiplicativeCentralCharge, h]⟩

end Properties

/-! ### The choice of the duals -/

section Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]

/-- The Gauss sums do not depend on the choice of the duals: two structures of category with
right duals on the same braided category give the same sums. -/
theorem gaussSum_rightRigid (k : Type w) [Field k] [Linear k C] (r₁ r₂ : RightRigidCategory C)
    (θ : 𝟭 C ≅ 𝟭 C) (ε : ℤˣ) :
    gaussSumWith k r₁ θ ε = gaussSumWith k r₂ θ ε :=
  gaussSum_eq_of_rightRigid k r₁ r₂ θ ε

/-- Positivity of a twist and the two central charges do not depend on the choice of the
duals. -/
theorem centralCharge_rightRigid [Linear ℂ C] (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    (IsPositiveTwistWith r₁ θ ↔ IsPositiveTwistWith r₂ θ) ∧
      centralChargeWith r₁ θ = centralChargeWith r₂ θ ∧
      additiveCentralChargeWith r₁ θ = additiveCentralChargeWith r₂ θ :=
  ⟨isPositiveTwist_iff_of_rightRigid r₁ r₂ θ, centralCharge_eq_of_rightRigid r₁ r₂ θ,
    additiveCentralCharge_eq_of_rightRigid r₁ r₂ θ⟩

/-- The additive central charge of a braided fusion category over `ℂ` with its positive ribbon
structure is well defined: for two choices of duals `r₁`, `r₂` and two ribbon structures `θ₁`,
`θ₂` that give every simple object a positive dimension, `θ₁ = θ₂` and the two additive central
charges agree. -/
theorem additiveCentralCharge_wellDefined [Linear ℂ C] (r₁ r₂ : RightRigidCategory C)
    {θ₁ θ₂ : 𝟭 C ≅ 𝟭 C} (h₁ : IsPremodularWith r₁ θ₁) (p₁ : IsPositiveTwistWith r₁ θ₁)
    (h₂ : IsPremodularWith r₂ θ₂) (p₂ : IsPositiveTwistWith r₂ θ₂) :
    θ₁ = θ₂ ∧ additiveCentralChargeWith r₁ θ₁ = additiveCentralChargeWith r₂ θ₂ :=
  additiveCentralCharge_eq_of_isPositiveTwist r₁ r₂ h₁ p₁ h₂ p₂

end Duals

/-! ### Modular categories and positive ribbon structures -/

section Modular

open Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ θ' : 𝟭 C ≅ 𝟭 C}

/-- In a modular category over an algebraically closed field the product of the two Gauss sums
is the dimension of the category: `τ⁺ τ⁻ = dim C`. -/
theorem gaussSum_mul_gaussSum_of_isModular (k : Type w) [Field k] [IsAlgClosed k]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] {η : 𝟭 D ≅ 𝟭 D} (h : IsModular k η) :
    gaussSum k η 1 * gaussSum k η (-1) = premodularDim k η :=
  h.gaussSum_mul_gaussSum k

/-- In a modular category over an algebraically closed field the square of the multiplicative
central charge is the quotient of the two Gauss sums, for every embedding of the field into
`ℂ`: `ξ(C)^2 = τ⁺(C) / τ⁻(C)`. -/
theorem centralCharge_sq_of_isModular {k : Type w} [Field k] [IsAlgClosed k]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] {η : 𝟭 D ≅ 𝟭 D} (h : IsModular k η)
    (φ : k →+* ℂ) :
    centralCharge φ η ^ 2 = φ (gaussSum k η 1 / gaussSum k η (-1)) :=
  h.centralCharge_sq_eq φ

/-- The multiplicative central charge of a modular category over an algebraically closed field
of characteristic zero is a root of unity, for every embedding of the field into `ℂ`. -/
theorem centralCharge_pow_eq_one_of_isModular {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] {η : 𝟭 D ≅ 𝟭 D}
    (h : IsModular k η) (φ : k →+* ℂ) :
    ∃ n : ℕ, n ≠ 0 ∧ centralCharge φ η ^ n = 1 := by
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (h.isOfFinOrder_centralCharge_map φ)
  exact ⟨n, hn.ne', hx⟩

/-- In a modular category over `ℂ` the additive central charge is the class of a rational
number `q` with `ξ(C) = exp(2πi q/8)`: the default value of the additive central charge is not
used there. -/
theorem exp_additiveCentralCharge_of_isModular (h : IsModular ℂ θ) :
    ∃ q : ℚ, additiveCentralCharge θ = (q : AddCircle (8 : ℚ)) ∧
      centralCharge (RingHom.id ℂ) θ = exp (2 * Real.pi * I * q / 8) := by
  obtain ⟨n, hn, hx⟩ := centralCharge_pow_eq_one_of_isModular h (RingHom.id ℂ)
  exact exp_additiveCentralCharge θ hn hx

/-- Lemma 8.15.3 of Etingof–Gelaki–Nikshych–Ostrik: in a pre-modular category over an
algebraically closed field, `∑_X θ_X dim(X) s_{XY} = dim(Y) θ_Y⁻¹ τ⁺(C)` for every simple
object `Y`, the sum being over the classes of simple objects. -/
theorem sum_twistScalar_mul_ribbonScalarDim_mul_sMatrix {k : Type w} [Field k] [IsAlgClosed k]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] [Fintype (SimpleClass D)] {η : 𝟭 D ≅ 𝟭 D}
    (h : IsPremodular k η) (y : SimpleClass D) :
    ∑ x : SimpleClass D, twistScalar k η x.out * ribbonScalarDim k η x.out * sMatrix k η x y =
      ribbonScalarDim k η y.out * (twistScalar k η y.out)⁻¹ * gaussSum k η 1 :=
  h.sum_twistScalar_mul_ribbonScalarDim_mul_sMatrix y

/-- Corollary 8.15.5 and Theorem 8.16.1 of Etingof–Gelaki–Nikshych–Ostrik: in a modular
category over an algebraically closed field, `∑_X θ_X⁻¹ dim(X) s_{XY} = dim(Y) θ_Y τ⁻(C)` for
every simple object `Y`, and `(S T)^3 = τ⁻(C) S^2`, where `T` is the diagonal matrix of the
inverse twists. -/
theorem sMatrix_mul_tMatrix_pow_three_of_isModular {k : Type w} [Field k] [IsAlgClosed k]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] [Fintype (SimpleClass D)]
    [DecidableEq (SimpleClass D)] {η : 𝟭 D ≅ 𝟭 D} (h : IsModular k η) :
    (∀ y : SimpleClass D,
      ∑ x : SimpleClass D, (twistScalar k η x.out)⁻¹ * ribbonScalarDim k η x.out *
          sMatrix k η x y =
        ribbonScalarDim k η y.out * twistScalar k η y.out * gaussSum k η (-1)) ∧
      (sMatrix k η * tMatrix k η) ^ 3 = gaussSum k η (-1) • sMatrix k η ^ 2 :=
  ⟨h.sum_inv_twistScalar_mul_ribbonScalarDim_mul_sMatrix, h.sMatrix_mul_tMatrix_pow_three k⟩

/-- Formula (8.66) of Etingof–Gelaki–Nikshych–Ostrik, the relation that fixes the normalisation
of the multiplicative central charge: in a modular category over an algebraically closed field
with an embedding `φ` into `ℂ`, the matrices `s = S / √(dim C)` and `t = T` satisfy
`(s t)^3 = ξ(C)⁻¹ s^2`, where `√(dim C)` is the positive square root of the positive real
number `φ(dim C)`. -/
theorem normalized_sMatrix_mul_tMatrix_pow_three {k : Type w} [Field k] [IsAlgClosed k]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] [Fintype (SimpleClass D)]
    [DecidableEq (SimpleClass D)] {η : 𝟭 D ≅ 𝟭 D} (h : IsModular k η) (φ : k →+* ℂ) :
    ∃ r : ℝ, 0 < r ∧ φ (premodularDim k η) = (r : ℂ) ∧
      ((((Real.sqrt r : ℝ) : ℂ)⁻¹ • φ.mapMatrix (sMatrix k η)) * φ.mapMatrix (tMatrix k η)) ^ 3 =
        (centralCharge φ η)⁻¹ • (((Real.sqrt r : ℝ) : ℂ)⁻¹ • φ.mapMatrix (sMatrix k η)) ^ 2 :=
  h.normalized_sMatrix_mul_tMatrix_pow_three φ

/-- A positive ribbon structure is unique: two ribbon structures of a braided fusion category
over `ℂ` that both give every simple object a positive dimension are equal. -/
theorem isPositiveTwist_unique (h : IsPremodular ℂ θ) (h' : IsPremodular ℂ θ')
    (hp : IsPositiveTwist (RingHom.id ℂ) θ) (hp' : IsPositiveTwist (RingHom.id ℂ) θ') : θ = θ' :=
  hp.eq_of_isPremodular h h' hp'

end Modular

/-! ### The reversed braiding -/

section Reverse

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- For the reverse of a modular category, the category with the braiding `(c_{Y,X})⁻¹` and
the twist `θ⁻¹`, the Gauss sums `τ⁺` and `τ⁻` change places and the multiplicative central
charge is the inverse, for every homomorphism of the field into `ℂ`. -/
theorem centralCharge_reverse (h : IsModular k θ) (φ : k →+* ℂ) :
    (∀ ε : ℤˣ, gaussSum k (RevBraided.twist θ) ε = gaussSum k θ (-ε)) ∧
      centralCharge φ (RevBraided.twist θ) = (centralCharge φ θ)⁻¹ := by
  refine ⟨fun ε => RevBraided.gaussSum_twist (M := C) k θ ε, ?_⟩
  obtain ⟨r, hr, hD, -⟩ := h.1.centralCharge_mul_sqrt φ
  have hs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 hr).ne'
  have hs2 : ((Real.sqrt r : ℝ) : ℂ) * (Real.sqrt r : ℝ) = φ (premodularDim k θ) := by
    rw [hD, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
  refine eq_inv_of_mul_eq_one_right ?_
  rw [centralCharge_eq, centralCharge_eq, RevBraided.gaussSum_twist,
    RevBraided.premodularDim_twist, hD, Complex.ofReal_re, div_mul_div_comm, ← map_mul,
    h.gaussSum_mul_gaussSum k, hs2, div_self (hs2 ▸ mul_ne_zero hs hs)]

/-- The additive central charge of the reverse of a modular category over `ℂ` is the
negative of that of the category. -/
theorem additiveCentralCharge_reverse {D : Type u} [Category.{v} D] [Preadditive D]
    [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
    {η : 𝟭 D ≅ 𝟭 D} (h : IsModular ℂ η) :
    additiveCentralCharge (RevBraided.twist η) = -additiveCentralCharge η := by
  obtain ⟨q, hq, hξ⟩ := exp_additiveCentralCharge_of_isModular h
  refine additiveCentralCharge_eq_of_chargePhase_eq _ ?_
  rw [(centralCharge_reverse h (RingHom.id ℂ)).2, hq, hξ, ← AddCircle.coe_neg, chargePhase_coe,
    ← Complex.exp_neg]
  congr 1
  push_cast
  ring

end Reverse

end GaussSumSanity

end TensorCat
