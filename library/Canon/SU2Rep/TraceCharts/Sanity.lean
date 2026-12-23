/-
Tests for trace functions and trace charts on the irreducible locus.
-/
import Canon.SU2Rep.TraceCharts
import Canon.CharacterVariety.TraceAlgebra
import Canon.Lemmas.SharedLemmasB.UnitaryCharacters
import Canon.Lemmas.SU2Rep.Character
import Canon.Lemmas.SU2Rep.FiniteGroup
import Canon.Lemmas.SU2Rep.HomSpace
import Canon.Lemmas.SU2Rep.HomTopology
import Canon.Lemmas.SU2Rep.Invariant
import Canon.Lemmas.SU2Rep.LocusTangent
import Canon.Lemmas.SU2Rep.StandardGenerators
import Canon.Lemmas.SU2Rep.SurfaceTraceCharts
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Tests for `SU2Rep.HasTraceCharts`

* The trace functions are the restrictions of those of the `SL(2, ℂ)`-characters.
* Values and laws of the trace functions: the value on a class, on the trivial class, at the unit
  element; invariance under inversion and conjugation of the group element; the identity
  `tr (γ δ) + tr (γ δ⁻¹) = tr γ * tr δ`; the relation `x² + y² + z² - x y z - 4 = 0` between the
  trace functions `x`, `y`, `z` of two commuting elements and of their product, the relation of
  the torus; the bounds `-2 ≤ tr ≤ 2`; continuity; the values `2` and `-2` of a central element
  on the irreducible classes, both taken by the generator of the second factor of `Γ × ℤ` over
  every irreducible class of `Γ`.
* Any two trace charts are smoothly compatible, so the manifold structure does not depend on the
  charts that are chosen.  The coordinates of a trace chart lie between `-2` and `2`, so a chart
  onto all of `ℝⁿ⁺¹` is not a trace chart.
* The preferred chart at each class is a harmless choice: whether a map is smooth at a class can
  be read in any trace chart around it, and every family of trace charts that covers the locus
  gives the same maximal atlas.
* The dimension is determined: a locus that is not empty has trace charts with values in `ℝⁿ`
  for at most one `n`; for the free group on two generators this `n` is `3`.
* A group without irreducible representations, for instance a commutative group, has trace
  charts in every dimension (the empty manifold).
* There are trace charts in dimension `0` exactly when the irreducible locus is discrete.  If it
  is a single point, it has trace charts in dimension `0` and in no other dimension.
* In the manifold structure every trace function is smooth, the preferred charts are trace
  charts, and their coordinates are trace functions.
* The free group on two generators `a`, `b`: the trace functions of `a`, `b` and `a b` form one
  chart on the whole irreducible locus, with image the open set `|x| < 2`,
  `x² + y² + z² - x y z - 4 < 0` of `ℝ³`; so the locus is a manifold of dimension `3`, and not of
  dimension `0`.  Replacing each of the three coordinates `t` by `t + |t| / 2` gives a chart of
  the underlying topological manifold which is not a chart of the smooth structure.
* Surface groups: for a group with standard generators of genus `g ≥ 2` the locus contains a
  class of quaternion representations and is a manifold of dimension `6 g - 6`, of no other
  dimension.
* Finite groups: the irreducible locus of a finite group is a finite set of isolated points, a
  manifold of dimension `0`.  For the product `H × H` of two copies of a finite subgroup `H` of
  `SU(2)` that is not commutative, such as the quaternion group of order eight, it has more than
  one point, so that no chart is defined on the whole of it: charts are asked around every
  class, and one chart for all classes is not.
-/

namespace SU2Rep
namespace TraceChartsSanity

open Matrix HasTraceCharts
open scoped Manifold ContDiff

variable {Γ : Type*} [Group Γ]

/-- Value: on the class of `ρ` the trace function of `γ` is the real part of the trace of the
matrix `ρ γ`. -/
theorem trace_mk (γ : Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    RepSpace.trace γ (RepSpace.mk ρ) = (Matrix.trace (ρ γ).1).re :=
  rfl

/-- Value: the trace of `ρ γ` is real, so nothing is lost by taking the real part. -/
theorem trace_mk_coe (γ : Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    ((RepSpace.trace γ (RepSpace.mk ρ) : ℝ) : ℂ) = Matrix.trace (ρ γ).1 := by
  rw [trace_mk, trace_su2]
  simp

/-- The trace functions of `SL(2, ℂ)`-characters: the class of a representation `ρ` in `SU(2)` goes
to the character of `ρ` as a representation in `SL(2, ℂ)`.  This embeds the representation space as
a closed subset of the character set, and the trace function of `γ` on the character set restricts
to that on the representation space. -/
theorem exists_isClosedEmbedding_characterSet :
    ∃ e : RepSpace Γ → CharacterVariety.characterSet Γ, Topology.IsClosedEmbedding e ∧
      (∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, e (RepSpace.mk ρ) =
        CharacterVariety.characterMapB (specialUnitaryGroup.toSpecialLinearGroup.comp ρ)) ∧
      ∀ (γ : Γ) (x : RepSpace Γ), CharacterVariety.traceFunction γ (e x) = RepSpace.trace γ x :=
  ⟨SharedLemmasB.unitaryCharacter, SharedLemmasB.isClosedEmbedding_unitaryCharacter, fun _ => rfl,
    SharedLemmasB.traceFunction_unitaryCharacter⟩

/-- Value: every trace function takes the value `2` on the class of the trivial
representation. -/
theorem trace_mk_one (γ : Γ) :
    RepSpace.trace γ (RepSpace.mk (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ)) = 2 := by
  rw [trace_mk]
  simp

/-- Value: the trace function of the unit element is the constant `2`. -/
theorem trace_one (x : RepSpace Γ) : RepSpace.trace (1 : Γ) x = 2 := by
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  show (Matrix.trace (ρ 1).1).re = 2
  rw [map_one]
  simp

/-- Property: the trace function of `γ⁻¹` equals that of `γ`. -/
theorem trace_inv (γ : Γ) (x : RepSpace Γ) : RepSpace.trace γ⁻¹ x = RepSpace.trace γ x := by
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  show (Matrix.trace (ρ γ⁻¹).1).re = (Matrix.trace (ρ γ).1).re
  rw [map_inv, trace_su2, trace_su2]
  have h : ((ρ γ)⁻¹).1 = star (ρ γ).1 := rfl
  rw [h]
  simp

/-- Property: trace functions are class functions, the trace function of a conjugate `δ γ δ⁻¹`
equals that of `γ`. -/
theorem trace_conj_elem (γ δ : Γ) (x : RepSpace Γ) :
    RepSpace.trace (δ * γ * δ⁻¹) x = RepSpace.trace γ x := by
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  show (Matrix.trace (ρ (δ * γ * δ⁻¹)).1).re = (Matrix.trace (ρ γ).1).re
  rw [map_mul, map_mul, map_inv, trace_conj]

/-- Property: the trace identity of `2 × 2` matrices of determinant one,
`tr (γ δ) + tr (γ δ⁻¹) = tr γ * tr δ`. -/
theorem trace_mul_add_trace_mul_inv (γ δ : Γ) (x : RepSpace Γ) :
    RepSpace.trace (γ * δ) x + RepSpace.trace (γ * δ⁻¹) x =
      RepSpace.trace γ x * RepSpace.trace δ x := by
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  show (Matrix.trace (ρ (γ * δ)).1).re + (Matrix.trace (ρ (γ * δ⁻¹)).1).re =
    (Matrix.trace (ρ γ).1).re * (Matrix.trace (ρ δ).1).re
  rw [map_mul, map_mul, map_inv]
  obtain ⟨a11, a10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff (ρ γ).1).1 (ρ γ).2
  obtain ⟨b11, b10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff (ρ δ).1).1 (ρ δ).2
  have h : ((ρ δ)⁻¹).1 = star (ρ δ).1 := rfl
  have hm : ∀ A B : specialUnitaryGroup (Fin 2) ℂ, (A * B).1 = A.1 * B.1 := fun _ _ => rfl
  rw [hm, hm, h]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    a11, a10, b11, b10]
  simp [Complex.add_re, Complex.mul_re]
  ring

/-- Value, the relation of the torus: when `γ` and `δ` commute, the trace functions `x`, `y`,
`z` of `γ`, `δ` and `γ δ` satisfy `x² + y² + z² - x y z - 4 = 0` on the whole representation
space.  For the two generators of the fundamental group of a torus this is the relation between
the traces of the longitude, of the meridian and of their product. -/
theorem trace_sq_add_sq_add_sq_of_commute {γ δ : Γ} (h : Commute γ δ) (x : RepSpace Γ) :
    RepSpace.trace γ x ^ 2 + RepSpace.trace δ x ^ 2 + RepSpace.trace (γ * δ) x ^ 2 -
      RepSpace.trace γ x * RepSpace.trace δ x * RepSpace.trace (γ * δ) x - 4 = 0 := by
  have h1 := trace_mul_add_trace_mul_inv γ δ x
  have h2 := trace_mul_add_trace_mul_inv γ γ x
  have h3 := trace_mul_add_trace_mul_inv δ δ x
  have h4 := trace_mul_add_trace_mul_inv (γ * δ) (γ * δ⁻¹) x
  have e1 : γ * δ * (γ * δ⁻¹) = γ * γ := by
    calc γ * δ * (γ * δ⁻¹) = γ * (δ * γ) * δ⁻¹ := by group
      _ = γ * (γ * δ) * δ⁻¹ := by rw [h.eq]
      _ = γ * γ := by group
  have e2 : γ * δ * (γ * δ⁻¹)⁻¹ = γ * (δ * δ) * γ⁻¹ := by group
  rw [mul_inv_cancel, trace_one] at h2 h3
  rw [e1, e2, trace_conj_elem] at h4
  linear_combination (-1 : ℝ) * h2 + (-1 : ℝ) * h3 + h4 + RepSpace.trace (γ * δ) x * h1

/-- Property: the values of a trace function lie between `-2` and `2`. -/
theorem abs_trace_le_two (γ : Γ) (x : RepSpace Γ) : |RepSpace.trace γ x| ≤ 2 := by
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  show |(Matrix.trace (ρ γ).1).re| ≤ 2
  rw [trace_su2]
  have h := re_sq_le_one (ρ γ)
  have h1 : |((ρ γ).1 0 0).re| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  simp only [Complex.ofReal_re]
  rw [abs_mul]
  norm_num
  linarith

/-- Value: at a class of irreducible representations the trace function of a central element
of the group takes the value `2` or `-2`: a central element acts by the matrix `1` or `-1`. -/
theorem trace_eq_two_or_neg_two_of_mem_center {t : Γ} (ht : t ∈ Subgroup.center Γ)
    (x : irreducibleLocus Γ) : RepSpace.trace t x.1 = 2 ∨ RepSpace.trace t x.1 = -2 := by
  obtain ⟨ρ, hρ, hirr⟩ := x.2
  rw [← hρ, trace_mk]
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute ρ).1 hirr
  have hc : ∀ γ : Γ, ρ t * ρ γ = ρ γ * ρ t := fun γ => by
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 ht γ]
  by_cases h1 : (ρ t).1 = 1
  · left
    rw [h1]
    simp
  · by_cases h2 : (ρ t).1 = -1
    · right
      rw [h2]
      simp
    · exact absurd (su2_commute_of_commute_noncentral h1 h2 (hc γ) (hc δ)) hne

/-- Value: the product of a group `Γ` with an infinite cyclic group, as for the product of a
surface with a circle.  Over every class of irreducible representations of `Γ` there are two
classes of irreducible representations of `Γ × ℤ`, told apart by the trace function of the
generator `t` of the second factor, which takes the value `2` on one and `-2` on the other;
both have the traces of the given class on the elements of `Γ`. -/
theorem exists_trace_prod_int (x : irreducibleLocus Γ) :
    ∃ y₁ y₂ : irreducibleLocus (Γ × Multiplicative ℤ),
      RepSpace.trace ((1, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ) y₁.1 = 2 ∧
      RepSpace.trace ((1, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ) y₂.1 = -2 ∧
      ∀ γ : Γ, RepSpace.trace ((γ, 1) : Γ × Multiplicative ℤ) y₁.1 = RepSpace.trace γ x.1 ∧
        RepSpace.trace ((γ, 1) : Γ × Multiplicative ℤ) y₂.1 = RepSpace.trace γ x.1 := by
  obtain ⟨ρ, hρ, hirr⟩ := x.2
  have hne := (forall_invariant_iff_exists_not_commute ρ).1 hirr
  obtain ⟨ρ₁, ρ₂, h1, h2, ht1, ht2, -⟩ := exists_extensions_prod_int ρ hne
  have hirr' : ∀ σ : Γ × Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ,
      σ.comp (MonoidHom.inl Γ (Multiplicative ℤ)) = ρ → IsIrreducible σ := fun σ hσ => by
    obtain ⟨γ, δ, hγδ⟩ := hne
    refine (forall_invariant_iff_exists_not_commute σ).2 ⟨(γ, 1), (δ, 1), ?_⟩
    have e : ∀ γ : Γ, σ (γ, 1) = ρ γ := fun γ => by rw [← hσ]; rfl
    rw [e, e]
    exact hγδ
  refine ⟨⟨RepSpace.mk ρ₁, ρ₁, rfl, hirr' ρ₁ h1⟩, ⟨RepSpace.mk ρ₂, ρ₂, rfl, hirr' ρ₂ h2⟩,
    ?_, ?_, fun γ => ⟨?_, ?_⟩⟩
  · show RepSpace.trace _ (RepSpace.mk ρ₁) = 2
    rw [trace_mk, ht1]
    simp
  · show RepSpace.trace _ (RepSpace.mk ρ₂) = -2
    rw [trace_mk, ht2]
    simp
  · show RepSpace.trace _ (RepSpace.mk ρ₁) = _
    rw [← hρ, trace_mk, trace_mk, ← h1]
    rfl
  · show RepSpace.trace _ (RepSpace.mk ρ₂) = _
    rw [← hρ, trace_mk, trace_mk, ← h2]
    rfl

/-- Property: every trace function is continuous on the representation space. -/
theorem continuous_trace (γ : Γ) : Continuous (RepSpace.trace γ : RepSpace Γ → ℝ) := by
  let _ := homTopology Γ
  refine continuous_coinduced_dom.2 ?_
  have h1 : Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => (ρ γ).1 :=
    continuous_subtype_val.comp (continuous_eval isInducing_homTopology γ)
  have h2 : Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ =>
      (Matrix.trace (ρ γ).1).re := by
    simp only [Matrix.trace_fin_two]
    exact Complex.continuous_re.comp ((h1.matrix_elem 0 0).add (h1.matrix_elem 1 1))
  exact h2

/-- Property: in a trace chart the coordinates are trace functions. -/
theorem IsTraceChart.exists_eq_traceCoord {n : ℕ}
    {e : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin n))}
    (he : IsTraceChart e) :
    ∃ γ : Fin n → Γ, ∀ x ∈ e.source, ∀ i, e x i = RepSpace.trace (γ i) x.1 := by
  obtain ⟨γ, hγ⟩ := he.1
  exact ⟨γ, fun x hx i => by rw [hγ x hx]; rfl⟩

/-- Property: on the domain of a trace chart, finitely many trace functions separate the
classes. -/
theorem IsTraceChart.exists_injOn {n : ℕ}
    {e : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin n))}
    (he : IsTraceChart e) : ∃ γ : Fin n → Γ, Set.InjOn (traceCoord γ) e.source := by
  obtain ⟨γ, hγ⟩ := he.1
  refine ⟨γ, fun x hx y hy hxy => e.injOn hx hy ?_⟩
  rw [hγ x hx, hγ y hy, hxy]

/-- Property: any two trace charts are smoothly compatible.  So the manifold structure on the
irreducible locus does not depend on which trace charts are used. -/
theorem contDiffOn_transition {n : ℕ}
    {e e' : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin n))}
    (he : IsTraceChart e) (he' : IsTraceChart e') :
    ContDiffOn ℝ ∞ (e' ∘ e.symm) (e.symm.trans e').source := by
  obtain ⟨γ, hγ⟩ := he'.1
  have h1 : ContDiffOn ℝ ∞ (fun y => traceCoord γ (e.symm y)) e.target :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun i => he.2 (γ i))
  refine (h1.mono ?_).congr ?_
  · intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    exact hy.1
  · intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    exact hγ _ hy.2

/-- Property: the coordinates of a trace chart lie between `-2` and `2`, as the traces of
matrices of `SU(2)` do. -/
theorem IsTraceChart.abs_apply_le_two {n : ℕ}
    {e : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin n))}
    (he : IsTraceChart e) {x : irreducibleLocus Γ} (hx : x ∈ e.source) (i : Fin n) :
    |e x i| ≤ 2 := by
  obtain ⟨γ, hγ⟩ := he.1
  rw [hγ x hx]
  exact abs_trace_le_two (γ i) x.1

/-- Non-example: a chart whose image is all of `ℝⁿ⁺¹` is not a trace chart, because trace
coordinates are bounded. -/
theorem IsTraceChart.target_ne_univ {n : ℕ}
    {e : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin (n + 1)))}
    (he : IsTraceChart e) : e.target ≠ Set.univ := by
  intro h
  have hp : (WithLp.toLp 2 fun _ => 3 : EuclideanSpace ℝ (Fin (n + 1))) ∈ e.target :=
    h ▸ Set.mem_univ _
  have h1 := IsTraceChart.abs_apply_le_two he (e.map_target hp) 0
  rw [e.right_inv hp] at h1
  norm_num at h1

/-- Example: a group without irreducible representations has trace charts in every dimension;
its irreducible locus is the empty manifold. -/
theorem hasTraceCharts_of_isEmpty [IsEmpty (irreducibleLocus Γ)] (n : ℕ) : HasTraceCharts Γ n :=
  ⟨fun x => isEmptyElim x⟩

/-- Example: a commutative group has no irreducible representation in `SU(2)`, hence trace
charts in every dimension. -/
theorem hasTraceCharts_of_commGroup (A : Type*) [CommGroup A] (n : ℕ) : HasTraceCharts A n := by
  have : IsEmpty (irreducibleLocus A) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨ρ, -, hirr⟩ := x.2
    obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute ρ).1 hirr
    exact hne (by rw [← map_mul, ← map_mul, mul_comm])
  exact hasTraceCharts_of_isEmpty n

/-- Value: there are trace charts with values in `ℝ⁰` exactly when every irreducible class is an
isolated point of the irreducible locus; each class then needs a chart of its own. -/
theorem hasTraceCharts_zero_iff :
    HasTraceCharts Γ 0 ↔ DiscreteTopology (irreducibleLocus Γ) := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    ⟨fun a b => by ext i; exact i.elim0⟩
  constructor
  · rintro ⟨h⟩
    refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
    obtain ⟨e, -, hx⟩ := h x
    have hsrc : e.source = {x} := by
      ext y
      constructor
      · intro hy
        exact e.injOn hy hx (Subsingleton.elim _ _)
      · rintro rfl
        exact hx
    exact hsrc ▸ e.open_source
  · intro hd
    refine ⟨fun x => ?_⟩
    let e : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin 0)) :=
      { toFun := fun _ => 0
        invFun := fun _ => x
        source := {x}
        target := Set.univ
        map_source' := fun _ _ => Set.mem_univ _
        map_target' := fun _ _ => rfl
        left_inv' := fun y hy => (Set.mem_singleton_iff.1 hy).symm
        right_inv' := fun y _ => Subsingleton.elim _ _
        open_source := isOpen_discrete _
        open_target := isOpen_univ
        continuousOn_toFun := continuousOn_const
        continuousOn_invFun := continuousOn_const }
    refine ⟨e, ⟨⟨Fin.elim0, fun y _ => Subsingleton.elim _ _⟩, fun δ => ?_⟩, rfl⟩
    show ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin 0) => RepSpace.trace δ x.1) Set.univ
    exact contDiffOn_const

/-- Example: if the irreducible locus is a single point, it is a manifold of dimension `0` in
trace coordinates. -/
theorem hasTraceCharts_zero_of_subsingleton [Subsingleton (irreducibleLocus Γ)] :
    HasTraceCharts Γ 0 := by
  refine ⟨fun x => ?_⟩
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    ⟨fun a b => by ext i; exact i.elim0⟩
  let e : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin 0)) :=
    { toFun := fun _ => 0
      invFun := fun _ => x
      source := Set.univ
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun _ _ => Set.mem_univ _
      left_inv' := fun y _ => Subsingleton.elim _ _
      right_inv' := fun y _ => Subsingleton.elim _ _
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := continuousOn_const
      continuousOn_invFun := continuousOn_const }
  refine ⟨e, ⟨⟨Fin.elim0, fun y _ => Subsingleton.elim _ _⟩, fun δ => ?_⟩, Set.mem_univ x⟩
  show ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin 0) => RepSpace.trace δ x.1) Set.univ
  exact contDiffOn_const

/-- Non-example: if the irreducible locus is a single point, it is not a manifold of positive
dimension: no neighbourhood of the point is homeomorphic to an open subset of `ℝⁿ⁺¹`. -/
theorem not_hasTraceCharts_succ_of_subsingleton [Subsingleton (irreducibleLocus Γ)]
    [Nonempty (irreducibleLocus Γ)] (n : ℕ) : ¬ HasTraceCharts Γ (n + 1) := by
  rintro ⟨h⟩
  obtain ⟨x⟩ := ‹Nonempty (irreducibleLocus Γ)›
  obtain ⟨e, -, hx⟩ := h x
  have htarget : e.target = {e x} := by
    ext y
    constructor
    · intro hy
      have : e.symm y = x := Subsingleton.elim _ _
      rw [Set.mem_singleton_iff, ← this, e.right_inv hy]
    · rintro rfl
      exact e.map_source hx
  have hopen : IsOpen ({e x} : Set (EuclideanSpace ℝ (Fin (n + 1)))) := htarget ▸ e.open_target
  have hne : (nhdsWithin (e x) {e x}ᶜ).NeBot := by
    have : Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) :=
      ⟨⟨0, EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), fun h => by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) h
        simp at this⟩⟩
    infer_instance
  have h2 : ({e x} : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∈ nhds (e x) :=
    hopen.mem_nhds rfl
  have h3 : (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∈ nhdsWithin (e x) {e x}ᶜ := by
    have h4 := inter_mem_nhdsWithin ({e x}ᶜ) h2
    rwa [Set.compl_inter_self] at h4
  exact hne.ne (Filter.empty_mem_iff_bot.1 h3)

/-- Property: the charts of the manifold structure are exactly the trace charts. -/
theorem mem_atlas_iff {n : ℕ} [HasTraceCharts Γ n]
    (e : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin n))) :
    e ∈ atlas (EuclideanSpace ℝ (Fin n)) (irreducibleLocus Γ) ↔ IsTraceChart e :=
  Iff.rfl

/-- Property: the preferred chart at each point is a trace chart. -/
theorem isTraceChart_chartAt {n : ℕ} [HasTraceCharts Γ n] (x : irreducibleLocus Γ) :
    IsTraceChart (chartAt (EuclideanSpace ℝ (Fin n)) x) :=
  chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x

/-- Property: in the manifold structure given by trace charts, every trace function is a smooth
function on the irreducible locus. -/
theorem contMDiff_trace {n : ℕ} [HasTraceCharts Γ n] (δ : Γ) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x : irreducibleLocus Γ => RepSpace.trace δ x.1) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨((continuous_trace δ).comp continuous_subtype_val).continuousAt, ?_⟩
  have he := isTraceChart_chartAt (n := n) x
  have h1 := he.2 δ
  have hmem : (chartAt (EuclideanSpace ℝ (Fin n)) x) x ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) x).target :=
    (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have h2 := (h1.contDiffAt ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.mem_nhds hmem))
  exact h2.contDiffWithinAt

/-- Harmless choice: smoothness does not depend on the preferred charts.  A map `f` from the
irreducible locus to a normed space is smooth at `x` exactly when, read in any trace chart `e`
around `x` whatever, it is a smooth function near `e x`. -/
theorem contMDiffAt_iff_contDiffAt_of_isTraceChart {n : ℕ} [HasTraceCharts Γ n]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin n))}
    (he : IsTraceChart e) {x : irreducibleLocus Γ} (hx : x ∈ e.source)
    (f : irreducibleLocus Γ → F) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, F) ∞ f x ↔ ContDiffAt ℝ ∞ (f ∘ e.symm) (e x) := by
  have he' : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (irreducibleLocus Γ) :=
    IsManifold.subset_maximalAtlas he
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff_source_of_mem_maximalAtlas he' hx]
  simp only [mfld_simps]
  rw [contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]

/-- Uniqueness: the smooth structure does not depend on the trace charts that are used.  Let `A`
be any family of trace charts that covers the irreducible locus.  A homeomorphism `e` from an
open subset of the locus onto an open subset of `ℝⁿ` is a chart of the smooth structure, a member
of its maximal atlas, exactly when it is smoothly compatible with every chart of `A`. -/
theorem mem_maximalAtlas_iff_of_forall_isTraceChart {n : ℕ} [HasTraceCharts Γ n]
    {A : Set (OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin n)))}
    (hA : ∀ a ∈ A, IsTraceChart a) (hcov : ∀ x, ∃ a ∈ A, x ∈ a.source)
    (e : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin n))) :
    e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (irreducibleLocus Γ) ↔
      ∀ a ∈ A, e.symm ≫ₕ a ∈ contDiffGroupoid ∞ (𝓡 n) ∧
        a.symm ≫ₕ e ∈ contDiffGroupoid ∞ (𝓡 n) := by
  have hcompat : ∀ e₁ e₂ : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin n)),
      IsTraceChart e₁ → IsTraceChart e₂ → e₁.symm ≫ₕ e₂ ∈ contDiffGroupoid ∞ (𝓡 n) :=
    fun e₁ e₂ h₁ h₂ => (contDiffGroupoid ∞ (𝓡 n)).compatible h₁ h₂
  constructor
  · intro he a ha
    exact he a (hA a ha)
  · intro h e' he'
    have he'' : IsTraceChart e' := he'
    -- the charted space structure given by the family `A`
    let c : ChartedSpace (EuclideanSpace ℝ (Fin n)) (irreducibleLocus Γ) :=
      { atlas := A
        chartAt := fun x => Classical.choose (hcov x)
        mem_chart_source := fun x => (Classical.choose_spec (hcov x)).2
        chart_mem_atlas := fun x => (Classical.choose_spec (hcov x)).1 }
    have h1 : e ∈ @StructureGroupoid.maximalAtlas _ (irreducibleLocus Γ) _ _ c
        (contDiffGroupoid ∞ (𝓡 n)) := h
    have h2 : e' ∈ @StructureGroupoid.maximalAtlas _ (irreducibleLocus Γ) _ _ c
        (contDiffGroupoid ∞ (𝓡 n)) :=
      fun a ha => ⟨hcompat _ _ he'' (hA a ha), hcompat _ _ (hA a ha) he''⟩
    exact ⟨@StructureGroupoid.compatible_of_mem_maximalAtlas _ _ _ _ c _ _ _ h1 h2,
      @StructureGroupoid.compatible_of_mem_maximalAtlas _ _ _ _ c _ _ _ h2 h1⟩

/-- If the irreducible locus is not empty and has trace charts with values in `ℝⁿ` and trace
charts with values in `ℝᵐ`, then `n ≤ m`: a change of coordinates between two such charts is
smooth in both directions, so its derivative is injective. -/
theorem le_of_hasTraceCharts [Nonempty (irreducibleLocus Γ)] {n m : ℕ}
    (hn : HasTraceCharts Γ n) (hm : HasTraceCharts Γ m) : n ≤ m := by
  obtain ⟨x⟩ := ‹Nonempty (irreducibleLocus Γ)›
  obtain ⟨e, he, hx⟩ := hn.exists_chart x
  obtain ⟨e', he', hx'⟩ := hm.exists_chart x
  obtain ⟨γ, hγ⟩ := he.1
  obtain ⟨γ', hγ'⟩ := he'.1
  -- the two changes of coordinates, written with trace functions
  have hφ : ContDiffOn ℝ ∞ (fun p => traceCoord γ' (e.symm p)) e.target :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun i => he.2 (γ' i))
  have hψ : ContDiffOn ℝ ∞ (fun q => traceCoord γ (e'.symm q)) e'.target :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun i => he'.2 (γ i))
  have hy : e x ∈ e.target := e.map_source hx
  have hz : e' x ∈ e'.target := e'.map_source hx'
  have hφy : traceCoord γ' (e.symm (e x)) = e' x := by
    rw [e.left_inv hx, hγ' x hx']
  have hdφ : DifferentiableAt ℝ (fun p => traceCoord γ' (e.symm p)) (e x) :=
    (hφ.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hdψ : DifferentiableAt ℝ (fun q => traceCoord γ (e'.symm q))
      (traceCoord γ' (e.symm (e x))) := by
    rw [hφy]
    exact (hψ.contDiffAt (e'.open_target.mem_nhds hz)).differentiableAt (by simp)
  -- near `e x` the second change of coordinates undoes the first
  have hid : (fun q => traceCoord γ (e'.symm q)) ∘ (fun p => traceCoord γ' (e.symm p))
      =ᶠ[nhds (e x)] id := by
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
      e.isOpen_inter_preimage_symm e'.open_source
    have hmem : e x ∈ e.target ∩ e.symm ⁻¹' e'.source :=
      ⟨hy, by rw [Set.mem_preimage, e.left_inv hx]; exact hx'⟩
    filter_upwards [hopen.mem_nhds hmem] with p hp
    show traceCoord γ (e'.symm (traceCoord γ' (e.symm p))) = p
    rw [← hγ' _ hp.2, e'.left_inv hp.2, ← hγ _ (e.map_target hp.1), e.right_inv hp.1]
  have hcomp := fderiv_comp (e x) hdψ hdφ
  rw [hid.fderiv_eq, fderiv_id] at hcomp
  have hinj : Function.Injective (fderiv ℝ (fun p => traceCoord γ' (e.symm p)) (e x)) := by
    intro a b hab
    have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L a)
      hcomp
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L b)
      hcomp
    simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.coe_comp,
      Function.comp_apply] at h1 h2
    rw [h1, h2, hab]
  have hrank := LinearMap.finrank_le_finrank_of_injective
    (f := (fderiv ℝ (fun p => traceCoord γ' (e.symm p)) (e x)).toLinearMap) hinj
  simpa using hrank

/-- Uniqueness of the dimension: when the irreducible locus is not empty, the number `n` of
trace functions in a chart is fixed by the group.  The locus cannot be a manifold in trace
coordinates in two different dimensions. -/
theorem eq_of_hasTraceCharts [Nonempty (irreducibleLocus Γ)] {n m : ℕ}
    (hn : HasTraceCharts Γ n) (hm : HasTraceCharts Γ m) : n = m :=
  le_antisymm (le_of_hasTraceCharts hn hm) (le_of_hasTraceCharts hm hn)

/-! ### The free group on two generators -/

/-- Real example, the coordinates: the trace functions of `a`, `b` and `a b` map the irreducible
locus of the free group on `a`, `b` homeomorphically onto the open set of the points
`(x, y, z)` of `ℝ³` with `|x| < 2` and `x² + y² + z² - x y z - 4 < 0`. -/
theorem exists_homeomorph_freeGroup_two :
    ∃ e : ↥(irreducibleLocus (FreeGroup (Fin 2))) ≃ₜ
        ↥{p : EuclideanSpace ℝ (Fin 3) |
          |p 0| < 2 ∧ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 - 4 < 0},
      ∀ x, (e x : EuclideanSpace ℝ (Fin 3)) =
        traceCoord ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] x := by
  let _ := homTopology (FreeGroup (Fin 2))
  have hirr : ∀ ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ,
      RepSpace.mk ρ ∈ irreducibleLocus (FreeGroup (Fin 2)) ↔
        ∃ γ δ : FreeGroup (Fin 2), ρ γ * ρ δ ≠ ρ δ * ρ γ := by
    intro ρ
    refine Iff.trans ?_ (forall_invariant_iff_exists_not_commute ρ)
    constructor
    · rintro ⟨σ, hσ, hirr⟩
      obtain ⟨g, rfl⟩ := Quotient.exact hσ
      obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute σ).1 hirr
      refine (forall_invariant_iff_exists_not_commute (conj g σ)).2 ⟨γ, δ, fun h => hne ?_⟩
      have h2 : g * σ γ * g⁻¹ * (g * σ δ * g⁻¹) = g * σ δ * g⁻¹ * (g * σ γ * g⁻¹) := h
      have h3 : g * (σ γ * σ δ) * g⁻¹ = g * (σ δ * σ γ) * g⁻¹ := by
        simpa [mul_assoc] using h2
      exact mul_left_cancel (mul_right_cancel h3)
    · intro h
      exact ⟨ρ, rfl, h⟩
  obtain ⟨c, hc, -, hemb, hrange⟩ := exists_isOpenEmbedding_traceTriple isInducing_homTopology
    (conjSetoid (FreeGroup (Fin 2))) (fun _ _ => Iff.rfl) (irreducibleLocus (FreeGroup (Fin 2)))
    hirr
  refine ⟨hemb.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange), ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  show c (Quotient.mk _ ρ) = _
  rw [hc]
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- Value: the trace function of every element of the free group on `a`, `b` is a polynomial
with integer coefficients in the trace functions of `a`, `b` and `a b`. -/
theorem exists_mvPolynomial_trace (δ : FreeGroup (Fin 2)) :
    ∃ P : MvPolynomial (Fin 3) ℤ, ∀ x : irreducibleLocus (FreeGroup (Fin 2)),
      RepSpace.trace δ x.1 = MvPolynomial.aeval (fun i =>
        traceCoord ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] x i) P := by
  obtain ⟨P, hP⟩ := exists_mvPolynomial_trace_eq_freeGroup_two δ
  refine ⟨P, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  refine (hP ρ).trans (congrArg (fun v : Fin 3 → ℝ => MvPolynomial.aeval v P) (funext fun i => ?_))
  fin_cases i <;> rfl

/-- Real example, the chart: the trace functions of `a`, `b` and `a b` form one trace chart
defined on the whole irreducible locus of the free group on `a`, `b`. -/
theorem exists_isTraceChart_freeGroup_two :
    ∃ e : OpenPartialHomeomorph (irreducibleLocus (FreeGroup (Fin 2))) (EuclideanSpace ℝ (Fin 3)),
      IsTraceChart e ∧ e.source = Set.univ ∧
        e.target = {p | |p 0| < 2 ∧ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 - 4 < 0} ∧
        ∀ x, e x =
          traceCoord ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] x := by
  obtain ⟨e, he⟩ := exists_homeomorph_freeGroup_two
  have hU : IsOpen {p : EuclideanSpace ℝ (Fin 3) |
      |p 0| < 2 ∧ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 - 4 < 0} :=
    isOpen_traceTripleRegion
  have hemb : Topology.IsOpenEmbedding
      (fun x : irreducibleLocus (FreeGroup (Fin 2)) => (e x : EuclideanSpace ℝ (Fin 3))) :=
    hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hne : Nonempty (irreducibleLocus (FreeGroup (Fin 2))) :=
    ⟨e.symm ⟨0, by simp⟩⟩
  have hrange : Set.range (fun x : irreducibleLocus (FreeGroup (Fin 2)) =>
      (e x : EuclideanSpace ℝ (Fin 3))) =
        {p | |p 0| < 2 ∧ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 - 4 < 0} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).2
    · intro hp
      exact ⟨e.symm ⟨p, hp⟩, by simp⟩
  refine ⟨hemb.toOpenPartialHomeomorph _, ⟨⟨_, fun x _ => he x⟩, fun δ => ?_⟩, rfl, ?_,
    fun x => he x⟩
  · obtain ⟨P, hP⟩ := exists_mvPolynomial_trace δ
    have hsm : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) =>
        MvPolynomial.aeval (fun i => p i) P) (hemb.toOpenPartialHomeomorph _).target :=
      ((contDiff_aeval_euclideanSpace P).of_le le_top).contDiffOn
    refine hsm.congr fun p hp => ?_
    have hp' := (hemb.toOpenPartialHomeomorph _).right_inv hp
    rw [hP, ← he]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => MvPolynomial.aeval (fun i => v i) P) hp'
  · rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, hrange]

/-- Real example: the irreducible locus of the representation space of the free group on two
generators is a smooth manifold of dimension `3` in trace coordinates. -/
theorem hasTraceCharts_freeGroup_two : HasTraceCharts (FreeGroup (Fin 2)) 3 := by
  obtain ⟨e, he, hsource, -, -⟩ := exists_isTraceChart_freeGroup_two
  exact ⟨fun x => ⟨e, he, hsource ▸ Set.mem_univ x⟩⟩

/-- Real example, continued: in this manifold structure the three trace functions of `a`, `b`
and `a b` form a chart of the atlas defined on the whole manifold, with image the open set
`|x| < 2`, `x² + y² + z² - x y z - 4 < 0` of `ℝ³`. -/
theorem exists_mem_atlas_freeGroup_two [HasTraceCharts (FreeGroup (Fin 2)) 3] :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (irreducibleLocus (FreeGroup (Fin 2))),
      e.source = Set.univ ∧
        e.target = {p | |p 0| < 2 ∧ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 - 4 < 0} ∧
        ∀ x, e x =
          traceCoord ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] x := by
  obtain ⟨e, he, h⟩ := exists_isTraceChart_freeGroup_two
  exact ⟨e, he, h⟩

/-- Non-example: the irreducible locus of the free group on two generators is not empty and is a
manifold of dimension `3`, so it has no trace charts with values in `ℝ⁰`: its points are not
isolated. -/
theorem not_hasTraceCharts_zero_freeGroup_two : ¬ HasTraceCharts (FreeGroup (Fin 2)) 0 := by
  rintro ⟨h⟩
  obtain ⟨e, he⟩ := exists_homeomorph_freeGroup_two
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ {p : EuclideanSpace ℝ (Fin 3) |
      |p 0| < 2 ∧ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 - 4 < 0} := by simp
  obtain ⟨c, -, hx⟩ := h (e.symm ⟨0, h0⟩)
  -- the chart `c` has a one-point target, so its source is an open set with one point
  have hsrc : c.source = {e.symm ⟨0, h0⟩} := by
    ext y
    constructor
    · intro hy
      have h1 : c y = c (e.symm ⟨0, h0⟩) := Subsingleton.elim _ _
      exact c.injOn hy hx h1
    · rintro rfl
      exact hx
  have hopen : IsOpen ({e.symm ⟨0, h0⟩} : Set (irreducibleLocus (FreeGroup (Fin 2)))) :=
    hsrc ▸ c.open_source
  have hopen' : IsOpen ({⟨0, h0⟩} : Set ↥{p : EuclideanSpace ℝ (Fin 3) |
      |p 0| < 2 ∧ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 - 4 < 0}) := by
    have h2 := e.isOpenMap _ hopen
    rw [Set.image_singleton, e.apply_symm_apply] at h2
    exact h2
  have hopen'' : IsOpen ({0} : Set (EuclideanSpace ℝ (Fin 3))) := by
    have hU : IsOpen {p : EuclideanSpace ℝ (Fin 3) |
        |p 0| < 2 ∧ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 - 4 < 0} :=
      isOpen_traceTripleRegion
    have h5 := hU.isOpenMap_subtype_val _ hopen'
    rwa [Set.image_singleton] at h5
  have hne : (nhdsWithin (0 : EuclideanSpace ℝ (Fin 3)) {0}ᶜ).NeBot := by
    have : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
      ⟨⟨0, EuclideanSpace.single (0 : Fin 3) (1 : ℝ), fun h => by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
        simp at this⟩⟩
    infer_instance
  have h3 : (∅ : Set (EuclideanSpace ℝ (Fin 3))) ∈
      nhdsWithin (0 : EuclideanSpace ℝ (Fin 3)) {0}ᶜ := by
    have h4 := inter_mem_nhdsWithin ({0}ᶜ) (hopen''.mem_nhds rfl)
    rwa [Set.compl_inter_self] at h4
  exact hne.ne (Filter.empty_mem_iff_bot.1 h3)

/-- Real example, continued: the dimension of the irreducible locus of the free group on two
generators is `3` and no other number. -/
theorem hasTraceCharts_freeGroup_two_iff (n : ℕ) :
    HasTraceCharts (FreeGroup (Fin 2)) n ↔ n = 3 := by
  constructor
  · intro h
    have : Nonempty (irreducibleLocus (FreeGroup (Fin 2))) := by
      obtain ⟨e₀, -⟩ := exists_homeomorph_freeGroup_two
      exact ⟨e₀.symm ⟨0, by simp⟩⟩
    exact eq_of_hasTraceCharts h hasTraceCharts_freeGroup_two
  · rintro rfl
    exact hasTraceCharts_freeGroup_two

/-- Property: trace coordinates are smooth maps from the irreducible locus to Euclidean space. -/
theorem contMDiff_traceCoord {n k : ℕ} [HasTraceCharts Γ n] (γ : Fin k → Γ) :
    ContMDiff (𝓡 n) (𝓡 k) ∞ (traceCoord γ) := by
  have h1 : ContMDiff (𝓡 n) 𝓘(ℝ, Fin k → ℝ) ∞
      (fun x : irreducibleLocus Γ => fun i => RepSpace.trace (γ i) x.1) :=
    contMDiff_pi_space.2 fun i => contMDiff_trace (γ i)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.contDiff.contMDiff.comp h1

/-- Real example, continued: on the irreducible locus of the free group on `a`, `b` the
differential of the trace coordinates of `a`, `b`, `a b` is bijective at every point. -/
theorem bijective_mfderiv_traceCoord_freeGroup_two [HasTraceCharts (FreeGroup (Fin 2)) 3]
    (x : irreducibleLocus (FreeGroup (Fin 2))) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3)
      (traceCoord ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]) x) := by
  obtain ⟨e, he, hsrc, -, hex⟩ := exists_mem_atlas_freeGroup_two
  have h : traceCoord ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] = ⇑e :=
    funext fun y => (hex y).symm
  rw [h]
  exact (mdifferentiable_of_mem_atlas (I := 𝓡 3) he).mfderiv_bijective (hsrc ▸ Set.mem_univ x)

/-- The map which replaces every coordinate `t` of a point of `ℝⁿ` by `t + |t| / 2` is a
homeomorphism of `ℝⁿ` onto itself. -/
theorem exists_homeomorph_apply_eq_add_abs (n : ℕ) :
    ∃ Φ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      ∀ p i, Φ p i = p i + |p i| / 2 := by
  let h : ℝ ≃ₜ ℝ :=
    { toFun := fun t => t + |t| / 2
      invFun := fun s => (4 * s - 2 * |s|) / 3
      left_inv := fun t => by
        rcases le_total 0 t with ht | ht
        · have h1 : 0 ≤ t + t / 2 := by linarith
          simp only [abs_of_nonneg ht, abs_of_nonneg h1]
          ring
        · have h1 : t + -t / 2 ≤ 0 := by linarith
          simp only [abs_of_nonpos ht, abs_of_nonpos h1]
          ring
      right_inv := fun s => by
        rcases le_total 0 s with hs | hs
        · have h1 : 0 ≤ (4 * s - 2 * s) / 3 := by linarith
          simp only [abs_of_nonneg hs, abs_of_nonneg h1]
          ring
        · have h1 : (4 * s - 2 * -s) / 3 ≤ 0 := by linarith
          simp only [abs_of_nonpos hs, abs_of_nonpos h1]
          ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let W : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toHomeomorph
  exact ⟨(W.trans (Homeomorph.piCongrRight fun _ => h)).trans W.symm, fun p i => rfl⟩

/-- Non-example: a chart that is not smooth.  On the irreducible locus of the free group on `a`,
`b`, replace each of the three trace coordinates `t` of `a`, `b`, `a b` by `t + |t| / 2`.  The
result is again a homeomorphism from the whole locus onto an open subset of `ℝ³`, but it is not a
trace chart, and it is not a chart of the smooth structure at all: it does not belong to the
maximal atlas.  So the smooth structure given by the trace charts is a real constraint. -/
theorem exists_not_mem_maximalAtlas_freeGroup_two [HasTraceCharts (FreeGroup (Fin 2)) 3] :
    ∃ e : OpenPartialHomeomorph (irreducibleLocus (FreeGroup (Fin 2))) (EuclideanSpace ℝ (Fin 3)),
      e.source = Set.univ ∧
        (∀ x i, e x i =
          traceCoord ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] x i +
            |traceCoord ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] x i|
              / 2) ∧
        ¬ IsTraceChart e ∧
        e ∉ IsManifold.maximalAtlas (𝓡 3) ∞ (irreducibleLocus (FreeGroup (Fin 2))) := by
  obtain ⟨e₀, he₀, hsrc, htgt, hval⟩ := exists_isTraceChart_freeGroup_two
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_apply_eq_add_abs 3
  have hnot : e₀.transHomeomorph Φ ∉
      IsManifold.maximalAtlas (𝓡 3) ∞ (irreducibleLocus (FreeGroup (Fin 2))) := by
    intro hmem
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ e₀.target := by
      rw [htgt]
      simp
    have hx : e₀.symm 0 ∈ e₀.source := hsrc ▸ Set.mem_univ _
    -- the chart is a smooth map, so read in the trace chart `e₀` it is smooth near `0`
    have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (e₀.transHomeomorph Φ)
        (e₀.symm 0) :=
      (contMDiffOn_of_mem_maximalAtlas hmem).contMDiffAt
        ((e₀.transHomeomorph Φ).open_source.mem_nhds hx)
    have h2 := (contMDiffAt_iff_contDiffAt_of_isTraceChart he₀ hx _).1 h1
    rw [e₀.right_inv h0] at h2
    -- read in the chart `e₀` it is the map `Φ`
    have h3 : ContDiffAt ℝ ∞ Φ 0 := by
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [e₀.open_target.mem_nhds h0] with p hp
      show Φ p = Φ (e₀ (e₀.symm p))
      rw [e₀.right_inv hp]
    -- so `t ↦ t + |t| / 2` would be differentiable at `0`
    have h4 : DifferentiableAt ℝ Φ ((0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
      rw [zero_smul]
      exact h3.differentiableAt (by simp)
    have h5 : DifferentiableAt ℝ
        (fun t : ℝ => Φ (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) 0 :=
      (EuclideanSpace.proj (0 : Fin 3)).differentiableAt.comp (0 : ℝ)
        (h4.comp (0 : ℝ) (differentiableAt_id.smul_const _))
    have h6 : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
      have h7 : (fun t : ℝ => |t|) =
          fun t : ℝ => 2 * (Φ (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 - t) := by
        funext t
        rw [hΦ]
        simp
        ring
      rw [h7]
      exact (h5.sub differentiableAt_id).const_mul 2
    exact not_differentiableAt_abs_zero h6
  refine ⟨e₀.transHomeomorph Φ, hsrc, fun x i => ?_, fun h => hnot ?_, hnot⟩
  · show Φ (e₀ x) i = _
    rw [hΦ, hval]
  · exact IsManifold.subset_maximalAtlas h

/-! ### Finite groups: a manifold of dimension zero that needs several charts -/

/-- Example: the representation space of a finite group is finite and Hausdorff, so the
irreducible locus of a finite group is a finite set of isolated points: a manifold of dimension
`0` in trace coordinates, with a chart of its own around each class. -/
theorem hasTraceCharts_zero_of_finite [Finite Γ] : HasTraceCharts Γ 0 := by
  have h1 : T2Space (RepSpace Γ) := by
    let _ := homTopology Γ
    exact t2Space_quotient isInducing_homTopology (conjSetoid Γ) fun _ _ => Iff.rfl
  have h2 : Finite (RepSpace Γ) := finite_repSpace
  exact hasTraceCharts_zero_iff.2 inferInstance

/-- Value: for a subgroup `H` of `SU(2)` and an element `a` of `H`, the trace function of the
element `(a, 1)` of `H × H` takes the value `tr a` on the class of the first projection
`H × H → H` and the value `2` on the class of the second projection. -/
theorem trace_mk_subtype_comp_fst_snd (H : Subgroup (specialUnitaryGroup (Fin 2) ℂ)) (a : H) :
    RepSpace.trace ((a, 1) : H × H) (RepSpace.mk (H.subtype.comp (MonoidHom.fst H H))) =
        (Matrix.trace a.1.1).re ∧
      RepSpace.trace ((a, 1) : H × H) (RepSpace.mk (H.subtype.comp (MonoidHom.snd H H))) = 2 := by
  constructor
  · rw [trace_mk]
    rfl
  · rw [trace_mk]
    show (Matrix.trace (1 : specialUnitaryGroup (Fin 2) ℂ).1).re = 2
    simp

/-- Example: for a subgroup `H` of `SU(2)` that is not commutative, the irreducible locus of
`H × H` has at least two points: the classes of the two projections `H × H → H` are irreducible
and different. -/
theorem exists_ne_irreducibleLocus_prod (H : Subgroup (specialUnitaryGroup (Fin 2) ℂ))
    (h : ∃ a b : H, a * b ≠ b * a) : ∃ x y : irreducibleLocus (H × H), x ≠ y :=
  ⟨⟨_, _, rfl, isIrreducible_subtype_comp_fst h⟩, ⟨_, _, rfl, isIrreducible_subtype_comp_snd h⟩,
    fun hxy => mk_subtype_comp_fst_ne_mk_subtype_comp_snd h (congrArg Subtype.val hxy)⟩

/-- Property: the charts are local.  For a subgroup `H` of `SU(2)` that is not commutative, when
the irreducible locus of `H × H` is a manifold of dimension `0` in trace coordinates, no chart of
its atlas is defined on the whole manifold, unlike on the irreducible locus of the free group on
two generators: a chart with values in `ℝ⁰` holds one point. -/
theorem not_exists_mem_atlas_prod (H : Subgroup (specialUnitaryGroup (Fin 2) ℂ))
    (h : ∃ a b : H, a * b ≠ b * a) [HasTraceCharts (H × H) 0] :
    ¬ ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 0)) (irreducibleLocus (H × H)),
      e.source = Set.univ := by
  rintro ⟨e, -, hsrc⟩
  obtain ⟨x, y, hxy⟩ := exists_ne_irreducibleLocus_prod H h
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    ⟨fun a b => by ext i; exact i.elim0⟩
  exact hxy (e.injOn (hsrc ▸ Set.mem_univ x) (hsrc ▸ Set.mem_univ y) (Subsingleton.elim _ _))

/-- Real example: there is a finite subgroup `H` of `SU(2)`, the quaternion group of order eight,
such that the irreducible locus of `H × H` is a manifold of dimension `0` in trace coordinates
with two different points.  So the manifold structure in trace coordinates can need more than
one chart. -/
theorem exists_subgroup_hasTraceCharts_zero_prod :
    ∃ H : Subgroup (specialUnitaryGroup (Fin 2) ℂ), Finite H ∧ HasTraceCharts (H × H) 0 ∧
      ∃ x y : irreducibleLocus (H × H), x ≠ y :=
  ⟨quaternionSubgroup, inferInstance, hasTraceCharts_zero_of_finite,
    exists_ne_irreducibleLocus_prod _ exists_not_commute_quaternionSubgroup⟩

/-- Link: the trace function of the representation space is the trace function of the character
variety, `CharacterVariety.traceFun`, for the matrix group `SU(2)` in the complex `2 × 2`
matrices, passed to the classes of representations: on the class of `ρ` it is the real part of
`CharacterVariety.traceFun ι γ ρ`, where `ι` is the inclusion of `SU(2)`. -/
theorem trace_mk_eq_re_traceFun (γ : Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    RepSpace.trace γ (RepSpace.mk ρ) =
      (CharacterVariety.traceFun (specialUnitaryGroup (Fin 2) ℂ).subtype γ ρ).re :=
  rfl

/-- Link: no information is lost in the real part.  The trace function of the character variety
for `SU(2)` takes real values, those of the trace function of the representation space. -/
theorem traceFun_eq_ofReal_trace_mk (γ : Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    CharacterVariety.traceFun (specialUnitaryGroup (Fin 2) ℂ).subtype γ ρ =
      ((RepSpace.trace γ (RepSpace.mk ρ) : ℝ) : ℂ) := by
  have h : CharacterVariety.traceFun (specialUnitaryGroup (Fin 2) ℂ).subtype γ ρ =
      Matrix.trace (ρ γ).1 := rfl
  rw [trace_mk_eq_re_traceFun, h, trace_su2, Complex.ofReal_re]


/-! ### Surface groups -/

/-- In genus at least two the product of commutators of the families that are `i, j` on the
first handle, `j, i` on the second and `1` on the others is trivial. -/
theorem commutatorProd_quaternion (m : ℕ) :
    commutatorProd (Matrix.vecCons diagI (Matrix.vecCons rotJ fun _ : Fin m => 1))
      (Matrix.vecCons rotJ (Matrix.vecCons diagI fun _ : Fin m => 1)) (m + 2) = 1 := by
  unfold commutatorProd
  rw [List.take_of_length_le (by simp), List.ofFn_succ, List.ofFn_succ]
  simp [mul_assoc]

/-- Real example, the irreducible locus of a surface group of genus at least two is not empty:
it contains the class of a representation by quaternion units. -/
theorem nonempty_irreducibleLocus_of_isStandardGenerators {g : ℕ} {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) (hg : 2 ≤ g) : Nonempty (irreducibleLocus Γ) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 2 := ⟨g - 2, by omega⟩
  obtain ⟨φ, hA, hB⟩ := exists_surfaceGroup_hom _ _ (commutatorProd_quaternion m)
  obtain ⟨e, heA, heB⟩ := hab.exists_mulEquiv_surfaceGroup
  refine ⟨⟨RepSpace.mk (φ.comp e.symm.toMonoidHom), mk_mem_irreducibleLocus_iff.2 ?_⟩⟩
  refine (forall_invariant_iff_exists_not_commute _).2 ⟨a 0, b 0, ?_⟩
  rw [← heA 0, ← heB 0]
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulEquiv.symm_apply_apply, hA, hB, Matrix.cons_val_zero]
  exact diagI_mul_rotJ_ne_rotJ_mul_diagI

/-- Real example, the setting of the source: for a group with standard generators of genus
`g ≥ 2`, the fundamental group of a closed oriented surface of that genus, the irreducible locus
is a manifold in trace coordinates of dimension `6 g - 6`, and of no other dimension. -/
theorem hasTraceCharts_iff_of_isStandardGenerators {g : ℕ} {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) (hg : 2 ≤ g) (n : ℕ) :
    HasTraceCharts Γ n ↔ n = 6 * g - 6 := by
  have := nonempty_irreducibleLocus_of_isStandardGenerators hab hg
  constructor
  · exact fun h => eq_of_hasTraceCharts h hab.hasTraceCharts
  · rintro rfl
    exact hab.hasTraceCharts

/-- Value: the locus of the group of the closed surface of genus two has dimension six, and a
statement of any smaller dimension, such as the three of the free group, is false for it. -/
theorem not_hasTraceCharts_three_surfaceGroup_two :
    HasTraceCharts (SurfaceGroup 2) 6 ∧ ¬ HasTraceCharts (SurfaceGroup 2) 3 := by
  constructor
  · exact (hasTraceCharts_iff_of_isStandardGenerators isStandardGenerators_surface le_rfl 6).2 rfl
  · intro h
    exact absurd ((hasTraceCharts_iff_of_isStandardGenerators isStandardGenerators_surface
      le_rfl 3).1 h) (by norm_num)

end TraceChartsSanity
end SU2Rep
