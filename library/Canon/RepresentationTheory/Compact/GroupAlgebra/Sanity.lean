import Canon.RepresentationTheory.Compact.GroupAlgebra
import Canon.Analysis.MConvolution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Algebra.MonoidAlgebra.Defs

noncomputable section

namespace CompactGroupAlgebraSanity

open MeasureTheory Measure ContinuousMap

/-- The point mass `δ_a` as a continuous function on a discrete group.

See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
def delta {G : Type*} [TopologicalSpace G] [DiscreteTopology G] [DecidableEq G] (a : G) :
    C(G, ℂ) :=
  ⟨fun x => if x = a then 1 else 0, continuous_of_discreteTopology⟩

/-- The symmetric group on three letters, a finite non-abelian group, with the discrete
topology and the discrete measurable structure.

See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
def S3 : Type := Equiv.Perm (Fin 3)

/-- The group structure of `S3`.

See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
instance : Group S3 := inferInstanceAs (Group (Equiv.Perm (Fin 3)))

/-- `S3` is finite.

See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
instance : Fintype S3 := inferInstanceAs (Fintype (Equiv.Perm (Fin 3)))

/-- Equality in `S3` is decidable.

See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
instance : DecidableEq S3 := inferInstanceAs (DecidableEq (Equiv.Perm (Fin 3)))

/-- The discrete topology on `S3`.

See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
instance : TopologicalSpace S3 := ⊥

/-- The topology of `S3` is discrete.

See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
instance : DiscreteTopology S3 := ⟨rfl⟩

/-- Every subset of `S3` is measurable.

See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
instance : MeasurableSpace S3 := ⊤

/-- The measurable sets of `S3` are its Borel sets.

See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
instance : BorelSpace S3 := ⟨borel_eq_top_of_discrete.symm⟩

/-- The transposition `(0 1)` of `S3`.

See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
def s01 : S3 := Equiv.swap (0 : Fin 3) 1

/-- The transposition `(1 2)` of `S3`.

See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
def s12 : S3 := Equiv.swap (1 : Fin 3) 2

/-- `(0 1)(1 2) ≠ (1 2)(0 1)` in `S3`.

See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem s01_mul_s12_ne : s01 * s12 ≠ s12 * s01 := by
  decide

section Rescaling

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Rescaling: for a finite measure `μ` and `c ≥ 0`, convolution for `c • μ` is `c` times
convolution for `μ`; so for `c > 0` the map `f ↦ c • f` carries the product for `c • μ` to the
product for `μ`, and the print's silence on the normalisation changes `C[G]` only up to
isomorphism.
See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem groupConvolution_smul_measure (μ : Measure G) [IsFiniteMeasure μ] (c : NNReal)
    (f₁ f₂ : C(G, ℂ)) :
    groupConvolution (c • μ) f₁ f₂ = (c : ℂ) • groupConvolution μ f₁ f₂ := by
  ext x
  rw [groupConvolution_apply, integral_smul_nnreal_measure, ContinuousMap.smul_apply,
    groupConvolution_apply, NNReal.smul_def, Complex.real_smul]
  rfl

/-- Rescaling, as a map of rings: `f ↦ c • f` carries the product for `c • μ` to the product
for `μ`, that is `(c • f₁) *_μ (c • f₂) = c • (f₁ *_{c • μ} f₂)`.
See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem groupConvolution_smul_smul (μ : Measure G) [IsFiniteMeasure μ] (c : NNReal)
    (f₁ f₂ : C(G, ℂ)) :
    groupConvolution μ ((c : ℂ) • f₁) ((c : ℂ) • f₂) =
      (c : ℂ) • groupConvolution (c • μ) f₁ f₂ := by
  rw [groupConvolution_smul_measure, groupConvolution_smul_left, groupConvolution_smul_right]

/-- The print's formula is also the library's `MeasureTheory.mconvolution` (multiplication as
the pairing): under a Haar measure of a compact group it agrees with the product of `C[G]`.
See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem mconvolution_eq_groupConvolution (μ : Measure G) [μ.IsHaarMeasure] (f₁ f₂ : C(G, ℂ))
    (x : G) :
    MeasureTheory.mconvolution f₁ f₂ (ContinuousLinearMap.mul ℂ ℂ) μ x =
      groupConvolution μ f₁ f₂ x := by
  rw [MeasureTheory.mconvolution_apply, ← integral_mul_inv_mul_eq_groupConvolution]
  rfl

end Rescaling

section Finite

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [TopologicalSpace G]
  [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]

omit [DecidableEq G] in
/-- The counting measure of a finite discrete group is a Haar measure.

See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem isHaarMeasure_count : (Measure.count : Measure G).IsHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  open_pos _ _ hU := Measure.count_ne_zero_iff.2 hU

attribute [local instance] isHaarMeasure_count

omit [DecidableEq G] in
/-- The printed formula, pushforward under multiplication read with densities, at the counting
measure of a finite group: `∑_g f₁(g) f₂(g⁻¹ x) = (f₁ * f₂)(x)`.
See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem sum_mul_inv_mul_eq_groupConvolution (f₁ f₂ : C(G, ℂ)) (x : G) :
    ∑ g, f₁ g * f₂ (g⁻¹ * x) = groupConvolution (Measure.count : Measure G) f₁ f₂ x := by
  have h := integral_mul_inv_mul_eq_groupConvolution (Measure.count : Measure G) f₁ f₂ x
  rw [integral_count] at h
  exact h

/-- Test: with the counting measure,
`δ_a * δ_b = δ_{ab}`.
See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem groupConvolution_delta_count (a b : G) :
    groupConvolution (Measure.count : Measure G) (delta a) (delta b) = delta (a * b) := by
  ext x
  rw [groupConvolution_apply, integral_count,
    Finset.sum_eq_single b (fun g _ hg => by simp [delta, hg]) (by simp)]
  simp [delta, mul_inv_eq_iff_eq_mul]

/-- Scalars pass through the product of `C[G]` (counting measure):
`(c • δ_a) * δ_b = c • δ_{ab}`.
See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem groupConvolution_smul_delta_count (c : ℂ) (a b : G) :
    groupConvolution (Measure.count : Measure G) (c • delta a) (delta b) =
      c • delta (a * b) := by
  rw [groupConvolution_smul_left, groupConvolution_delta_count]

/-- With the Haar probability measure `|G|⁻¹ · count`, `δ_a * δ_b = |G|⁻¹ δ_{ab}`: the product
depends on the normalisation, which the print does not fix.
See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem groupConvolution_delta_unif (a b : G) :
    groupConvolution ((Fintype.card G : NNReal)⁻¹ • (Measure.count : Measure G))
        (delta a) (delta b) = (Fintype.card G : ℂ)⁻¹ • delta (a * b) := by
  ext x
  rw [groupConvolution_apply, integral_smul_nnreal_measure, integral_count,
    Finset.sum_eq_single b (fun g _ hg => by simp [delta, hg]) (by simp)]
  simp [delta, mul_inv_eq_iff_eq_mul, NNReal.smul_def, Complex.real_smul]

/-- The comparison of `C(G, ℂ)` for a finite discrete group with the formal sums
`MonoidAlgebra ℂ G`, `f ↦ ∑_g f(g) g`.

See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
def toMonoidAlgebra : C(G, ℂ) ≃ MonoidAlgebra ℂ G :=
  ContinuousMap.equivFnOfDiscrete.trans
    (Finsupp.equivFunOnFinite.symm.trans MonoidAlgebra.coeffEquiv.symm)

omit [Group G] [MeasurableSpace G] [BorelSpace G] in
/-- The comparison sends `δ_a` to the basis element `single a 1`.
See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem toMonoidAlgebra_delta (a : G) :
    toMonoidAlgebra (delta a) = MonoidAlgebra.single a (1 : ℂ) := by
  apply MonoidAlgebra.coeffEquiv.injective
  ext x
  simp [toMonoidAlgebra, delta, MonoidAlgebra.coeffEquiv, Finsupp.single_apply, eq_comm]

omit [DecidableEq G] in
/-- With the counting measure, the comparison `C(G, ℂ) ≃ MonoidAlgebra ℂ G` carries convolution
to the product of formal sums.
See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem toMonoidAlgebra_groupConvolution (f₁ f₂ : C(G, ℂ)) :
    toMonoidAlgebra (groupConvolution (Measure.count : Measure G) f₁ f₂) =
      toMonoidAlgebra f₁ * toMonoidAlgebra f₂ := by
  apply MonoidAlgebra.coeffEquiv.injective
  ext x
  simp only [MonoidAlgebra.coeffEquiv_apply]
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ (by simp)]
  show ∫ g, f₁ (x * g⁻¹) * f₂ g ∂Measure.count = ∑ i, f₁ (x * i⁻¹) * f₂ i
  exact integral_count _

end Finite

attribute [local instance] isHaarMeasure_count

/-- `C[S3]` with the counting measure is not commutative (its unit `δ_1` is not declared):
`δ_{(0 1)} * δ_{(1 2)} ≠ δ_{(1 2)} * δ_{(0 1)}`. The pointwise product of `C(S3, ℂ)` would give
`0` on both sides.
See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem groupConvolution_delta_ne_count :
    groupConvolution (Measure.count : Measure S3) (delta s01) (delta s12) ≠
      groupConvolution (Measure.count : Measure S3) (delta s12) (delta s01) := by
  rw [groupConvolution_delta_count, groupConvolution_delta_count]
  intro h
  have := congrArg (fun f : C(S3, ℂ) => f (s01 * s12)) h
  simp [delta, s01_mul_s12_ne] at this

/-- At the zero measure every convolution is `0`.
See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem groupConvolution_zero_measure (f₁ f₂ : C(S3, ℂ)) :
    groupConvolution (0 : Measure S3) f₁ f₂ = 0 := by
  ext x
  simp [groupConvolution_apply]

/-- Non-example: the zero measure is not a Haar measure.
See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem not_isHaarMeasure_zero : ¬ (0 : Measure S3).IsHaarMeasure := fun _ =>
  IsOpen.measure_ne_zero (0 : Measure S3) isOpen_univ Set.univ_nonempty rfl

/-- Non-example for the printed sentence on the centre (the centre of `C[G]` is the subalgebra
of central functions): at the zero measure `δ_{(0 1)}` commutes with every function of `S3`,
yet it is not a central function, since `(1 2)(0 1)(1 2)⁻¹ = (0 2)`.
See more: Freed, Hopkins, Lurie, Teleman, TQFTs from compact Lie groups, §2.1, pdf p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem centre_fails_at_zero_measure :
    (∀ f : C(S3, ℂ), groupConvolution (0 : Measure S3) (delta s01) f =
      groupConvolution (0 : Measure S3) f (delta s01)) ∧
    ¬ ∀ g x : S3, delta s01 (g * x * g⁻¹) = delta s01 x := by
  refine ⟨fun f => by rw [groupConvolution_zero_measure, groupConvolution_zero_measure], ?_⟩
  intro h
  have := h s12 s01
  have hne : s12 * s01 * s12⁻¹ ≠ s01 := by decide
  simp [delta, hne] at this

end CompactGroupAlgebraSanity
