/-
Tests for the quantum dimension of an object of a ribbon category.
-/
import Canon.TensorCat.QuantumDimension
import Canon.TensorCat.Modular.Sanity
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.FusionMat.FibonacciComplex
import Canon.Lemmas.FusionMat.FibonacciModular
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# Tests for the quantum dimension

* The value of the loop: for a ribbon structure, when the endomorphisms of the unit object are
  the scalars, the quantum dimension of `X` times the identity of the unit object is the closed
  loop labelled `X`, written with the braiding, and also with the double dual.  It is also the
  dimension of `X` in the pivotal category that the ribbon structure gives
  (`CategoryTheory.PivotalCategoryB.dim`).  When `θ` is not a ribbon structure the value is the
  default `0`.
* Rules: isomorphic objects have the same quantum dimension; for a ribbon structure the unit
  object has quantum dimension `1` and quantum dimensions are multiplicative and additive; in a
  pre-modular category a simple object has a non-zero quantum dimension, the quantum dimension of
  its dual.
* Values: the dimension of a vector space; the number of basis vectors of a graded vector
  space; `1`, `1`, `1` and `1`, `-1` in pointed categories over the field with seven elements,
  where the quantum dimension is not the scalar of the twist; `2 cos (π/5)`, the golden ratio, for
  the simple object `τ` of the Fibonacci category, which is not invertible.
* Twists that are not ribbon structures: the twist of a pointed category multiplied by a
  character of order three, whose loops have the values `1`, `2`, `4`, and the trivial
  automorphism on a category whose braiding is not symmetric; there the value is `0`.
-/

namespace TensorCat

namespace QuantumDimensionSanity

universe w v u

open CategoryTheory MonoidalCategory Module

/-! ### The loop -/

section Loop

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- For a ribbon structure `θ` the quantum dimension is the dimension
`TensorCat.ribbonScalarDim` with respect to `θ`, the scalar of the trace of the identity. -/
theorem quantumDimension_eq_ribbonScalarDim (hθ : IsRibbon θ) (X : C) :
    quantumDimension k θ X = ribbonScalarDim k θ X :=
  if_pos hθ

/-- When `θ` is not a ribbon structure the quantum dimension is the default `0`. -/
theorem quantumDimension_eq_zero_of_not_isRibbon (hθ : ¬ IsRibbon θ) (X : C) :
    quantumDimension k θ X = 0 :=
  if_neg hθ

/-- For a ribbon structure, when the endomorphisms of the unit object are the scalars, the
quantum dimension of `X` times the identity of the unit object is the closed loop labelled `X`:
the coevaluation of `X`, the twist of `X`, the braiding of `X` with its dual, and the evaluation
of `X`. -/
theorem quantumDimension_smul_id_unit (hθ : IsRibbon θ)
    (hU : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    quantumDimension k θ X • 𝟙 (𝟙_ C) =
      η_ X (Xᘁ : C) ≫ θ.hom.app X ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := by
  have h := ModularSanity.ribbonScalarDim_smul_id_unit k θ hU X
  rw [ribbonDim, ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp] at h
  rw [quantumDimension_eq_ribbonScalarDim k θ hθ]
  exact h

/-- The same loop drawn without the braiding: the coevaluation of `X`, the isomorphism of `X`
with its double dual made of the twist and the Drinfeld morphism, and the evaluation of the
dual of `X`. -/
theorem quantumDimension_smul_id_unit_doubleDual (hθ : IsRibbon θ)
    (hU : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    quantumDimension k θ X • 𝟙 (𝟙_ C) =
      η_ X (Xᘁ : C) ≫ (θ.hom.app X ≫ drinfeldMorphism X) ▷ (Xᘁ : C) ≫
        ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  have h := ModularSanity.ribbonScalarDim_smul_id_unit k θ hU X
  rw [ribbonDim, ribbonTrace, Category.id_comp] at h
  rw [quantumDimension_eq_ribbonScalarDim k θ hθ]
  exact h

/-- The quantum dimension is the dimension of pivotal categories: for a ribbon structure `θ`, when
the endomorphisms of the unit object are the scalars, the quantum dimension of `X` times the
identity of the unit object is the dimension of `X` for the pivotal structure made of `θ` and the
Drinfeld morphism. -/
theorem quantumDimension_smul_id_unit_eq_dim (hθ : IsRibbon θ)
    (hU : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    letI := twistPivotal θ hθ.1
    quantumDimension k θ X • 𝟙 (𝟙_ C) = PivotalCategoryB.dim X := by
  rw [quantumDimension_eq_ribbonScalarDim k θ hθ, ModularSanity.ribbonScalarDim_smul_id_unit k θ hU]
  exact (hθ.dim_twistPivotal X).symm

/-! ### Rules -/

/-- Isomorphic objects have the same quantum dimension. -/
theorem quantumDimension_eq_of_iso {X Y : C} (e : X ≅ Y) :
    quantumDimension k θ X = quantumDimension k θ Y := by
  by_cases hθ : IsRibbon θ
  · rw [quantumDimension_eq_ribbonScalarDim k θ hθ, quantumDimension_eq_ribbonScalarDim k θ hθ]
    exact ribbonScalarDim_eq_of_iso k θ e
  · rw [quantumDimension_eq_zero_of_not_isRibbon k θ hθ,
      quantumDimension_eq_zero_of_not_isRibbon k θ hθ]

/-- The unit object has quantum dimension `1` for a ribbon structure, when it is not zero. -/
theorem quantumDimension_unit (hθ : IsRibbon θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    quantumDimension k θ (𝟙_ C) = 1 := by
  rw [quantumDimension_eq_ribbonScalarDim k θ hθ]
  exact hθ.1.ribbonScalarDim_unit k h1

/-- For a ribbon structure the quantum dimension is multiplicative, when the endomorphisms of
the unit object are the scalars. -/
theorem quantumDimension_tensor (hU : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hθ : IsRibbon θ) (X Y : C) :
    quantumDimension k θ (X ⊗ Y) = quantumDimension k θ X * quantumDimension k θ Y := by
  simp only [quantumDimension_eq_ribbonScalarDim k θ hθ]
  exact ModularSanity.ribbonScalarDim_tensor k θ hU hθ.1 X Y

/-- For a ribbon structure the quantum dimension is additive, when the endomorphisms of the unit
object are the scalars: if `X` is the direct sum of the objects `Z j`, with the projections `p j`
and the inclusions `q j`, it is the sum of their quantum dimensions. -/
theorem quantumDimension_eq_sum [MonoidalPreadditive C]
    (hU : Function.Bijective (algebraMap k (End (𝟙_ C)))) (hθ : IsRibbon θ) {X : C} {J : Type*}
    (s : Finset J) (Z : J → C) (p : ∀ j, X ⟶ Z j) (q : ∀ j, Z j ⟶ X)
    (hpq : ∑ j ∈ s, p j ≫ q j = 𝟙 X) (hqp : ∀ j ∈ s, q j ≫ p j = 𝟙 (Z j)) :
    quantumDimension k θ X = ∑ j ∈ s, quantumDimension k θ (Z j) := by
  simp only [quantumDimension_eq_ribbonScalarDim k θ hθ, ribbonScalarDim]
  rw [ribbonDim_eq_sum_of_decomposition θ s Z p q hpq hqp, endScalar_sum hU]

/-- In a pre-modular category a simple object and its dual have the same quantum dimension. -/
theorem quantumDimension_dual [IsFusion k C] (h : IsPremodular k θ) (a : SimpleClass C) :
    quantumDimension k θ (SimpleClass.dual k a).out = quantumDimension k θ a.out := by
  simp only [quantumDimension_eq_ribbonScalarDim k θ h.2]
  exact ModularSanity.ribbonScalarDim_dual k θ h a

/-- For a ribbon structure on a braided fusion category over an algebraically closed field, the
quantum dimension of a simple object is not zero. -/
theorem quantumDimension_ne_zero [IsAlgClosed k] [IsFusion k C] (hθ : IsRibbon θ) (X : C)
    [Simple X] : quantumDimension k θ X ≠ 0 := by
  rw [quantumDimension_eq_ribbonScalarDim k θ hθ]
  exact ribbonScalarDim_ne_zero k θ X

end Loop

/-! ### Values -/

section Values

open groupCohomology

/-- Vector spaces with the trivial twist: the quantum dimension is the dimension. -/
theorem quantumDimension_vec (k : Type u) [Field k] (V : FGModuleCat.{u} k) :
    quantumDimension k (Iso.refl (𝟭 (FGModuleCat.{u} k))) V = (finrank k V : k) := by
  rw [quantumDimension_eq_ribbonScalarDim k _ isRibbon_refl_of_symmetric]
  exact fgModuleCat_endScalar_ribbonDim_refl k V

/-- Graded vector spaces of an abelian group with the braiding of an abelian 3-cocycle and its
twist: the quantum dimension is the number of basis vectors. -/
theorem quantumDimension_vecG {k : Type u} [Field k] {G : Type v} [CommGroup G]
    (ζ : mulAbelianCocycles₃ G kˣ) (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    quantumDimension k (VecG.twist ζ) X = (Fintype.card X.ι : k) := by
  rw [quantumDimension_eq_ribbonScalarDim k _ (VecG.isRibbon_twist ζ)]
  exact ModularSanity.ribbonScalarDim_vecG ζ X

/-- With the ribbon structure multiplied by a character `χ` with values `1` and `-1` the simple
object of degree `g` has the quantum dimension `χ g`, which can be `-1`. -/
theorem quantumDimension_vecG_charAut {k : Type u} [Field k] {G : Type v} [CommGroup G]
    (ζ : mulAbelianCocycles₃ G kˣ) (χ : G →* kˣ) (hχ : ∀ g, χ g ^ 2 = 1) (g : G) :
    quantumDimension k (VecG.twist ζ ≪≫ VecG.charAut _ χ)
      (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) = χ g := by
  rw [quantumDimension_eq_ribbonScalarDim k _ (VecG.isRibbon_twist_trans_charAut ζ χ hχ)]
  exact ModularSanity.ribbonScalarDim_vecG_charAut ζ χ g

attribute [local instance] Pointed.fact_prime_seven

/-- The pointed category of the bicharacter `2 ^ (x y)` on `ℤ/3` over the field with seven
elements, with the ribbon structure `2 ^ (x x)` of its quadratic form: every simple object has
the quantum dimension `1`. -/
theorem quantumDimension_twistThree (x : ZMod 3) :
    quantumDimension (ZMod 7) Pointed.twistThree (⟨x⟩ : Pointed Pointed.bicharThree) = 1 := by
  have hθ : IsRibbon Pointed.twistThree := Pointed.isRibbon_quadraticTwist Pointed.bicharThree
  rw [quantumDimension_eq_ribbonScalarDim _ _ hθ]
  exact Pointed.endScalar_ribbonDim_twistThree x

/-- The quantum dimension is not the scalar of the twist: there the twists are `1`, `2`,
`2`. -/
theorem twistScalar_twistThree (x : ZMod 3) :
    twistScalar (ZMod 7) Pointed.twistThree (⟨x⟩ : Pointed Pointed.bicharThree) =
      2 ^ (x.val ^ 2) :=
  Pointed.endScalar_twistThree_hom_app x

/-- The pointed category of `ℤ/2` with the trivial braiding and the ribbon structure given by
the sign: the quantum dimensions are `1` and `-1`. -/
theorem quantumDimension_signTwistTwo (x : ZMod 2) :
    quantumDimension (ZMod 7) Pointed.signTwistTwo (⟨x⟩ : Pointed Pointed.bicharTwo) =
      (-1) ^ x.val := by
  have hθ : IsRibbon Pointed.signTwistTwo :=
    (Pointed.isRibbon_autOfUnits_iff _).2
      ⟨(Pointed.isTwist_autOfUnits_iff _).2 (by decide), by decide⟩
  rw [quantumDimension_eq_ribbonScalarDim _ _ hθ]
  exact Pointed.endScalar_ribbonDim_signTwistTwo x

open FSymbol.Fibonacci in
/-- The Fibonacci category, with its simple objects `1` and `τ` and the fusion rule
`τ ⊗ τ = 1 ⊕ τ`, has duals, and whichever duals are chosen, the quantum dimension of `τ` for its
twist is `2 cos (π/5)`, the golden ratio. -/
theorem quantumDimension_fibonacci :
    Nonempty (RightRigidCategory (Fib complexDatum)) ∧
      ∀ _ : RightRigidCategory (Fib complexDatum),
        letI := Fib.braidedCategory complexDatum zeta zeta_cyclotomic rfl
        quantumDimension ℂ (Fib.twist complexDatum zeta zeta_cyclotomic)
          ((Fib.realization complexDatum).X 1) = 2 * Real.cos (Real.pi / 5) := by
  obtain ⟨r⟩ := Fib.nonempty_rigidCategory complexDatum
  refine ⟨⟨r.toRightRigidCategory⟩, fun _ => ?_⟩
  let _ := Fib.braidedCategory complexDatum zeta zeta_cyclotomic rfl
  rw [quantumDimension_eq_ribbonScalarDim _ _
    (Fib.isRibbon_twist complexDatum zeta_cyclotomic rfl)]
  refine (Fib.ribbonScalarDim_obj complexDatum zeta_cyclotomic rfl 1).trans ?_
  rw [if_pos rfl, Datum.inv_a]
  change zeta - zeta ^ 4 - 1 + 1 = _
  rw [zeta_invPhi]
  push_cast
  ring

/-! ### Twists that are not ribbon structures -/

/-- The twist of the quadratic form multiplied by the character `2 ^ x` of order three is a
twist of the pointed category of `ℤ/3`, and its loops have the values `1`, `2`, `4`; it is not a
ribbon structure, since its values at `1` and `-1` differ, so the quantum dimension is the
default `0`. -/
theorem quantumDimension_charTwistThree (x : ZMod 3) :
    quantumDimension (ZMod 7) Pointed.charTwistThree (⟨x⟩ : Pointed Pointed.bicharThree) = 0 ∧
      IsTwist Pointed.charTwistThree ∧
      ribbonScalarDim (ZMod 7) Pointed.charTwistThree (⟨x⟩ : Pointed Pointed.bicharThree) =
        2 ^ x.val := by
  refine ⟨quantumDimension_eq_zero_of_not_isRibbon _ _ (fun h => ?_) _,
    (Pointed.isTwist_autOfUnits_iff _).2 (by decide),
    Pointed.endScalar_ribbonDim_charTwistThree x⟩
  have h1 := ((Pointed.isRibbon_autOfUnits_iff _).1 h).2 1
  revert h1
  decide

/-- Without twist: the braiding of the pointed category of `2 ^ (x y)` on `ℤ/3` is not
symmetric, so the trivial automorphism of the identity functor is not a twist, and the quantum
dimension is the default `0`. -/
theorem quantumDimension_refl_bicharThree (x : ZMod 3) :
    quantumDimension (ZMod 7) (Iso.refl (𝟭 (Pointed Pointed.bicharThree)))
      (⟨x⟩ : Pointed Pointed.bicharThree) = 0 := by
  refine quantumDimension_eq_zero_of_not_isRibbon _ _ (fun h => ?_) _
  have h1 := congrArg Pointed.scalar
    (h.1 (⟨1⟩ : Pointed Pointed.bicharThree) (⟨1⟩ : Pointed Pointed.bicharThree))
  revert h1
  decide

end Values

end QuantumDimensionSanity

end TensorCat
