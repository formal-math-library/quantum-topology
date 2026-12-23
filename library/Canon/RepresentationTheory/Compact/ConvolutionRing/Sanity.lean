import Canon.RepresentationTheory.Compact.ConvolutionRing
import Canon.RepresentationTheory.Compact.GroupAlgebra.Sanity
import Canon.Lemmas.RepresentationTheory.Compact.Convolution
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Separation.Connected

/-!
# Tests for the complex group algebra of a compact group

The product of `ContinuousMap.groupAlgebra μ` is checked against the formula of the source
(pushforward under the multiplication of the group), on finite groups, where it is Mathlib's
`MonoidAlgebra ℂ G` for the counting measure, and on the circle, where the characters
`z ↦ z ^ n` are orthogonal idempotents up to the total mass and there is no unit.
-/

noncomputable section

namespace ContinuousMap.GroupAlgebraSanity

open MeasureTheory Measure

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [μ.IsHaarMeasure]

/-- The sum of the group algebra is the pointwise sum. -/
theorem add_apply (f₁ f₂ : C(G, ℂ)) (x : G) : (groupAlgebra μ).add f₁ f₂ x = f₁ x + f₂ x :=
  rfl

/-- The product of the group algebra is convolution: `(f₁ * f₂)(x) = ∫ f₁(x g⁻¹) f₂(g) dμ`. -/
theorem mul_apply (f₁ f₂ : C(G, ℂ)) (x : G) :
    (groupAlgebra μ).mul f₁ f₂ x = ∫ g, f₁ (x * g⁻¹) * f₂ g ∂μ :=
  rfl

/-- The other form of convolution: `(f₁ * f₂)(x) = ∫ f₁(g) f₂(g⁻¹ x) dμ`. -/
theorem mul_apply' (f₁ f₂ : C(G, ℂ)) (x : G) :
    (groupAlgebra μ).mul f₁ f₂ x = ∫ g, f₁ g * f₂ (g⁻¹ * x) ∂μ :=
  (integral_mul_inv_mul_eq_groupConvolution μ f₁ f₂ x).symm

/-- The product is the pushforward under the multiplication `G × G → G`, as the source says:
integrating a test function `φ` against `f₁ * f₂` is integrating `φ (g * h)` against
`f₁ g * f₂ h` over `G × G`. -/
theorem integral_mul (φ f₁ f₂ : C(G, ℂ)) :
    ∫ x, φ x * (groupAlgebra μ).mul f₁ f₂ x ∂μ =
      ∫ g, ∫ h, φ (g * h) * (f₁ g * f₂ h) ∂μ ∂μ :=
  integral_mul_groupConvolution μ φ f₁ f₂

/-- The product is complex bilinear: scalars pass through the first factor. -/
theorem smul_mul (c : ℂ) (f₁ f₂ : C(G, ℂ)) :
    (groupAlgebra μ).mul (c • f₁) f₂ = c • (groupAlgebra μ).mul f₁ f₂ :=
  groupConvolution_smul_left μ c f₁ f₂

/-- The product is complex bilinear: scalars pass through the second factor. -/
theorem mul_smul (c : ℂ) (f₁ f₂ : C(G, ℂ)) :
    (groupAlgebra μ).mul f₁ (c • f₂) = c • (groupAlgebra μ).mul f₁ f₂ :=
  groupConvolution_smul_right μ c f₁ f₂

/-- With the topology of uniform convergence the group algebra is a topological ring: the
convolution product is jointly continuous. -/
theorem isTopologicalRing :
    @IsTopologicalRing C(G, ℂ) _ (groupAlgebra μ).toNonUnitalNonAssocRing :=
  @IsTopologicalRing.mk C(G, ℂ) _ (groupAlgebra μ).toNonUnitalNonAssocRing
    (@IsTopologicalSemiring.mk C(G, ℂ) _
      (groupAlgebra μ).toNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring
      (@ContinuousAdd.mk C(G, ℂ) _ (groupAlgebra μ).toAdd continuous_add)
      (@ContinuousMul.mk C(G, ℂ) _ (groupAlgebra μ).toMul (continuous_groupConvolution μ)))
    (@ContinuousNeg.mk C(G, ℂ) _ (groupAlgebra μ).toNeg continuous_neg)

/-- The sup norm of a product is at most the total mass times the product of the sup norms. -/
theorem norm_mul_le (f₁ f₂ : C(G, ℂ)) :
    ‖(groupAlgebra μ).mul f₁ f₂‖ ≤ μ.real Set.univ * ‖f₁‖ * ‖f₂‖ :=
  norm_groupConvolution_le μ f₁ f₂

/-- Rescaling the Haar measure by `c` rescales the product by `c`. -/
theorem mul_smul_measure (c : NNReal) [(c • μ).IsHaarMeasure] (f₁ f₂ : C(G, ℂ)) :
    (groupAlgebra (c • μ)).mul f₁ f₂ = (c : ℂ) • (groupAlgebra μ).mul f₁ f₂ :=
  CompactGroupAlgebraSanity.groupConvolution_smul_measure μ c f₁ f₂

/-- On an infinite compact Hausdorff group the group algebra has no left unit, and so no
unit: a unit would be a continuous density of the point mass at `1`. -/
theorem not_exists_left_unit [T2Space G] [Infinite G] :
    ¬ ∃ e : C(G, ℂ), ∀ f : C(G, ℂ), (groupAlgebra μ).mul e f = f :=
  not_exists_groupConvolution_left_unit μ

/-- Left translation passes through the first factor: with `(a · f)(x) = f (a⁻¹ * x)`,
`(a · f₁) * f₂ = a · (f₁ * f₂)`. -/
theorem translate_mul (a : G) (f₁ f₂ : C(G, ℂ)) (x : G) :
    (groupAlgebra μ).mul (f₁.comp ⟨fun y => a⁻¹ * y, by fun_prop⟩) f₂ x =
      (groupAlgebra μ).mul f₁ f₂ (a⁻¹ * x) := by
  simp [mul_apply, mul_assoc]

/-- Convolving on the right with a constant function integrates the other factor:
`(f * c)(x) = (∫ f dμ) c` at every `x`, by the invariance of the Haar measure. -/
theorem mul_const (f : C(G, ℂ)) (c : ℂ) (x : G) :
    (groupAlgebra μ).mul f (ContinuousMap.const G c) x = (∫ g, f g ∂μ) * c := by
  rw [mul_apply']
  simp [integral_mul_const]

/-- Convolving on the left with a constant function integrates the other factor:
`(c * f)(x) = c ∫ f dμ` at every `x`. -/
theorem const_mul (c : ℂ) (f : C(G, ℂ)) (x : G) :
    (groupAlgebra μ).mul (ContinuousMap.const G c) f x = c * ∫ g, f g ∂μ := by
  rw [mul_apply]
  simp [integral_const_mul]

end General

/-- On a commutative compact group the group algebra is commutative. -/
theorem mul_comm {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (f₁ f₂ : C(G, ℂ)) :
    (groupAlgebra μ).mul f₁ f₂ = (groupAlgebra μ).mul f₂ f₁ :=
  groupConvolution_comm μ f₁ f₂

/-- On a finite discrete group with any Haar measure the product of the point masses at `a`
and at `b` is the point mass at `a * b`, times the measure of a point: the group algebra
multiplies as the group does. -/
theorem mul_single : ∀ (G : Type) [Group G] [Finite G] [DecidableEq G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (a b : G),
    (groupAlgebra μ).mul (equivFnOfDiscrete.symm (Pi.single a 1))
        (equivFnOfDiscrete.symm (Pi.single b 1)) =
      (μ.real {1} : ℂ) • equivFnOfDiscrete.symm (Pi.single (a * b) 1) :=
  fun _ _ _ _ _ _ _ _ μ _ a b => groupConvolution_single_single μ a b

section Finite

variable {G : Type*} [Group G] [Finite G] [DecidableEq G] [TopologicalSpace G]
  [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]

/-- On a finite discrete group the point mass at `1` is a left unit up to the measure of a
point. -/
theorem single_one_mul (μ : Measure G) [μ.IsHaarMeasure] (f : C(G, ℂ)) :
    (groupAlgebra μ).mul (equivFnOfDiscrete.symm (Pi.single 1 1)) f = (μ.real {1} : ℂ) • f := by
  ext x
  have h := groupConvolution_single_left μ 1 f x
  rw [inv_one, one_mul] at h
  exact h

/-- On a finite discrete group the point mass at `1` is a right unit up to the measure of a
point. -/
theorem mul_single_one (μ : Measure G) [μ.IsHaarMeasure] (f : C(G, ℂ)) :
    (groupAlgebra μ).mul f (equivFnOfDiscrete.symm (Pi.single 1 1)) = (μ.real {1} : ℂ) • f := by
  ext x
  have h := groupConvolution_single_right μ 1 f x
  rw [inv_one, mul_one] at h
  exact h

attribute [local instance] isHaarMeasure_count

/-- For the counting measure of a finite group the point mass at `1` is a unit of the group
algebra. -/
theorem single_one_mul_count (f : C(G, ℂ)) :
    (groupAlgebra (Measure.count : Measure G)).mul (equivFnOfDiscrete.symm (Pi.single 1 1)) f =
        f ∧
      (groupAlgebra (Measure.count : Measure G)).mul f (equivFnOfDiscrete.symm (Pi.single 1 1)) =
        f := by
  have h : ((Measure.count : Measure G).real {1} : ℂ) = 1 := by
    simp [measureReal_def]
  rw [single_one_mul, mul_single_one, h, one_smul]
  exact ⟨rfl, rfl⟩

end Finite

section Fintype

variable {G : Type*} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G]

attribute [local instance] isHaarMeasure_count

/-- For the counting measure of a finite group the group algebra is Mathlib's group algebra
`MonoidAlgebra ℂ G` of formal sums: the comparison `f ↦ ∑ f(g) g` carries sums to sums and the
convolution product to the product of formal sums. -/
theorem toMonoidAlgebra_mul (f₁ f₂ : C(G, ℂ)) :
    CompactGroupAlgebraSanity.toMonoidAlgebra (f₁ + f₂) =
        CompactGroupAlgebraSanity.toMonoidAlgebra f₁ +
          CompactGroupAlgebraSanity.toMonoidAlgebra f₂ ∧
      CompactGroupAlgebraSanity.toMonoidAlgebra
          ((groupAlgebra (Measure.count : Measure G)).mul f₁ f₂) =
        CompactGroupAlgebraSanity.toMonoidAlgebra f₁ *
          CompactGroupAlgebraSanity.toMonoidAlgebra f₂ := by
  refine ⟨?_, ?_⟩
  · apply MonoidAlgebra.coeffEquiv.injective
    ext x
    simp [CompactGroupAlgebraSanity.toMonoidAlgebra]
  · exact CompactGroupAlgebraSanity.toMonoidAlgebra_groupConvolution f₁ f₂

end Fintype

section SymmetricGroup

open CompactGroupAlgebraSanity

attribute [local instance] isHaarMeasure_count

/-- The group algebra of the symmetric group on three letters, for the counting measure, is not
commutative: the point masses at the transpositions `(0 1)` and `(1 2)` do not commute. -/
theorem mul_single_ne_mul_single :
    (groupAlgebra (Measure.count : Measure S3)).mul (equivFnOfDiscrete.symm (Pi.single s01 1))
        (equivFnOfDiscrete.symm (Pi.single s12 1)) ≠
      (groupAlgebra (Measure.count : Measure S3)).mul (equivFnOfDiscrete.symm (Pi.single s12 1))
        (equivFnOfDiscrete.symm (Pi.single s01 1)) := by
  rw [mul_single S3, mul_single S3]
  intro h
  have h1 := congrArg (fun f : C(S3, ℂ) => f (s01 * s12)) h
  simp [equivFnOfDiscrete, measureReal_def, s01_mul_s12_ne] at h1

/-- The product of the group algebra is not the pointwise product of functions: the point
masses at two distinct elements have pointwise product `0`, but their convolution is a point
mass. -/
theorem mul_single_ne_pointwise :
    (groupAlgebra (Measure.count : Measure S3)).mul (equivFnOfDiscrete.symm (Pi.single s01 1))
        (equivFnOfDiscrete.symm (Pi.single s12 1)) ≠
      (equivFnOfDiscrete.symm (Pi.single s01 1) : C(S3, ℂ)) *
        equivFnOfDiscrete.symm (Pi.single s12 1) := by
  rw [mul_single S3]
  intro h
  have h1 := congrArg (fun f : C(S3, ℂ) => f (s01 * s12)) h
  have hne : s01 * s12 ≠ s12 := by decide
  simp [equivFnOfDiscrete, measureReal_def, hne] at h1

end SymmetricGroup

section Circle

/-- The character `z ↦ z ^ n` of the circle group, for an integer `n`. -/
def character (n : ℤ) : Circle →* ℂ :=
  Circle.coeHom.comp (zpowGroupHom n)

theorem character_apply (n : ℤ) (z : Circle) : character n z = ((z ^ n : Circle) : ℂ) :=
  rfl

theorem continuous_character (n : ℤ) : Continuous (character n) :=
  continuous_subtype_val.comp (continuous_zpow n)

/-- The character `z ↦ z ^ n` as a continuous function on the circle. -/
def characterMap (n : ℤ) : C(Circle, ℂ) :=
  ⟨character n, continuous_character n⟩

/-- Two distinct characters of the circle differ at some point. -/
theorem exists_character_ne {m n : ℤ} (h : m ≠ n) :
    ∃ a : Circle, character m a ≠ character n a := by
  have hk : ((m - n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 h
  refine ⟨Circle.exp (Real.pi / ((m - n : ℤ) : ℝ)), fun hEq => Circle.exp_pi_ne_one ?_⟩
  have h1 : Circle.exp (Real.pi / ((m - n : ℤ) : ℝ)) ^ m =
      Circle.exp (Real.pi / ((m - n : ℤ) : ℝ)) ^ n := Subtype.ext hEq
  have h2 : Circle.exp (Real.pi / ((m - n : ℤ) : ℝ)) ^ (m - n) = 1 := by
    rw [zpow_sub, h1, mul_inv_cancel]
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hk] at h2
  exact h2

variable [MeasurableSpace Circle] [BorelSpace Circle] (μ : Measure Circle) [μ.IsHaarMeasure]

/-- In the group algebra of the circle, a compact Lie group of positive dimension, two distinct
characters have product `0`. -/
theorem mul_characterMap_of_ne {m n : ℤ} (h : m ≠ n) :
    (groupAlgebra μ).mul (characterMap m) (characterMap n) = 0 := by
  obtain ⟨a, ha⟩ := exists_character_ne h
  exact groupConvolution_monoidHom_of_ne μ _ _ _ _ ha

/-- In the group algebra of the circle the square of a character is the character times the
total mass of the Haar measure: for the Haar probability measure the characters are orthogonal
idempotents. -/
theorem mul_characterMap_self (n : ℤ) :
    (groupAlgebra μ).mul (characterMap n) (characterMap n) =
      (μ.real Set.univ : ℂ) • characterMap n :=
  groupConvolution_monoidHom_self μ _ _

/-- The characters of the circle are not zero, and its Haar measures have positive total mass,
so the squares above do not vanish. -/
theorem mul_characterMap_self_ne_zero (n : ℤ) :
    (groupAlgebra μ).mul (characterMap n) (characterMap n) ≠ 0 := by
  rw [mul_characterMap_self]
  intro h
  have h1 := congrArg (fun f : C(Circle, ℂ) => f 1) h
  have hpos : μ.real Set.univ ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]
    exact ⟨IsOpen.measure_ne_zero μ isOpen_univ Set.univ_nonempty, measure_ne_top μ _⟩
  simp [characterMap, character_apply, hpos] at h1

/-- The group algebra of the circle has no unit. -/
theorem not_exists_left_unit_circle :
    ¬ ∃ e : C(Circle, ℂ), ∀ f : C(Circle, ℂ), (groupAlgebra μ).mul e f = f := by
  have : Nontrivial Circle := ⟨⟨Circle.exp Real.pi, 1, Circle.exp_pi_ne_one⟩⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  exact not_exists_left_unit μ

end Circle

/-- The circle carries a Haar measure, so its group algebra exists, and the product of this
group algebra is not zero: the square of the character `z ↦ z` does not vanish. -/
theorem exists_groupAlgebra_circle :
    ∃ (_ : MeasurableSpace Circle) (_ : BorelSpace Circle) (μ : Measure Circle)
      (_ : μ.IsHaarMeasure), (groupAlgebra μ).mul (characterMap 1) (characterMap 1) ≠ 0 := by
  let _ : MeasurableSpace Circle := borel Circle
  have : BorelSpace Circle := ⟨rfl⟩
  exact ⟨inferInstance, inferInstance, Measure.haar, inferInstance,
    mul_characterMap_self_ne_zero _ 1⟩

end ContinuousMap.GroupAlgebraSanity

end
