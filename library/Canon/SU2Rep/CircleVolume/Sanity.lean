import Canon.SU2Rep.CircleVolume
import Canon.Lemmas.SU2Rep.CircleVolume
import Canon.Lemmas.SU2Rep.Liouville

/-!
# Tests for the volume measure on the representation space of `Σ × S¹`

The central lifts: the lift with sign `ε` of the class of `ρ` is the class of a representation
of `Γ × ℤ` that is `ρ` on `Γ` and sends the generator `t` of `ℤ` to `ε · 1`; it restricts to the
class of `ρ`, the trace of `t` on it is `2 ε`, and the traces of the elements of `Γ` are those
of `ρ`.  The two lifts are closed embeddings with disjoint images, they are measurable, and
over an irreducible class of `Γ` they give all the classes of `Γ × ℤ`.

The measure: each sheet carries the Liouville measure, the two sheets `tr t = 2` and
`tr t = -2` have the mass `ν_g` each, the total mass is `2 ν_g`, the complement of the two
sheets and the classes that are reducible have measure zero, and the integral of a function is
its sheet integral along the inclusion of `Γ`, the integral that the conjecture of Witten for
`Σ × S¹` uses.

Genus two: on each sheet the lifts of the classes of the explicit chart over a set `W` of
parameters have the measure `16 / (4π²)³` times the volume of `W`; both sheets have positive
mass.

Defaults: the measure is zero when `Γ` has no standard generators of genus `g`, as for the
surface group of genus two in genus one, and for every group in genus at most one.
-/

namespace SU2Rep.CircleVolumeSanity

open Matrix MeasureTheory

variable {Γ : Type*} [Group Γ]

/-! ### The central lifts -/

/-- The two signs: `1 · 1` is the identity matrix and `(-1) · 1` its negative. -/
theorem coe_centralSign_values :
    (centralSign 1).1 = 1 ∧ (centralSign (-1)).1 = -1 := by
  constructor
  · rw [coe_centralSign]
    simp
  · rw [coe_centralSign]
    simp

/-- The central extension of `ρ` is `ρ` on `Γ` and sends the generator of `ℤ` to `ε · 1`, and
it is the only representation of `Γ × ℤ` that does so. -/
theorem centralExtension_unique (ε : ℤˣ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (σ : Γ × Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ) :
    σ = centralExtension ε ρ ↔
      σ.comp (MonoidHom.inl Γ (Multiplicative ℤ)) = ρ ∧
        (σ (1, Multiplicative.ofAdd 1)).1 = ((ε : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor
  · rintro rfl
    exact ⟨centralExtension_comp_inl ε ρ, by rw [centralExtension_generator, coe_centralSign]⟩
  · rintro ⟨h1, h2⟩
    exact eq_centralExtension ε h1 (Subtype.ext (by rw [h2, coe_centralSign]))

/-- The value of the central extension on `(γ, tⁿ)` is `εⁿ ρ(γ)`. -/
theorem coe_centralExtension_apply (ε : ℤˣ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ)
    (n : ℤ) :
    (centralExtension ε ρ (γ, Multiplicative.ofAdd n)).1 =
      (((ε ^ n : ℤˣ) : ℤ) : ℂ) • (ρ γ).1 := by
  have h : ∀ n : ℤ, (centralSign ε ^ n).1 =
      (((ε ^ n : ℤˣ) : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro n
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [centralSign_one, _root_.one_zpow, _root_.one_zpow]
      simp
    · rcases Int.even_or_odd n with hn | hn
      · have h1 : centralSign (-1) ^ n = 1 := by
          obtain ⟨k, rfl⟩ := hn
          rw [← two_mul, _root_.zpow_mul, _root_.zpow_two]
          have : centralSign (-1) * centralSign (-1) = 1 :=
            Subtype.ext (by
              show (centralSign (-1)).1 * (centralSign (-1)).1 = 1
              rw [coe_centralSign]
              simp)
          rw [this, _root_.one_zpow]
        rw [h1, hn.neg_one_zpow]
        simp
      · have h1 : centralSign (-1) ^ n = centralSign (-1) := by
          obtain ⟨k, rfl⟩ := hn
          rw [_root_.zpow_add, _root_.zpow_one, _root_.zpow_mul, _root_.zpow_two]
          have : centralSign (-1) * centralSign (-1) = 1 :=
            Subtype.ext (by
              show (centralSign (-1)).1 * (centralSign (-1)).1 = 1
              rw [coe_centralSign]
              simp)
          rw [this, _root_.one_zpow, one_mul]
        rw [h1, hn.neg_one_zpow, coe_centralSign]
  rw [centralExtension_apply]
  show (ρ γ).1 * (centralSign ε ^ n).1 = _
  rw [h n, mul_smul_comm, mul_one]

/-- The central lift of the class of `ρ` is the class of its central extension. -/
theorem centralLift_mk (ε : ℤˣ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    RepSpace.centralLift ε (RepSpace.mk ρ) = RepSpace.mk (centralExtension ε ρ) :=
  RepSpace.centralLift_mk ε ρ

/-- A central lift of a class restricts to the class along the inclusion of `Γ` in `Γ × ℤ`. -/
theorem isRestriction_centralLift (ε : ℤˣ) (x : RepSpace Γ) :
    RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) (RepSpace.centralLift ε x) x :=
  RepSpace.isRestriction_centralLift ε x

/-- On the central lift with sign `ε` the trace of the generator `t` of `ℤ` is `2 ε`, and the
trace of `(γ, t)` is `ε` times the trace of `γ`; the traces of the elements of `Γ` do not
change. -/
theorem trace_centralLift (ε : ℤˣ) (γ : Γ) (x : RepSpace Γ) :
    RepSpace.trace ((1, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ)
        (RepSpace.centralLift ε x) = 2 * ((ε : ℤ) : ℝ) ∧
      RepSpace.trace ((γ, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ)
        (RepSpace.centralLift ε x) = ((ε : ℤ) : ℝ) * RepSpace.trace γ x ∧
      RepSpace.trace ((γ, 1) : Γ × Multiplicative ℤ) (RepSpace.centralLift ε x) =
        RepSpace.trace γ x :=
  ⟨RepSpace.trace_generator_centralLift ε x, RepSpace.trace_centralLift ε γ x,
    RepSpace.trace_inl_centralLift ε γ x⟩

/-- The two sheets are disjoint: no class is a lift with sign `1` and a lift with sign `-1`. -/
theorem centralLift_one_ne_centralLift_neg_one (x x' : RepSpace Γ) :
    RepSpace.centralLift 1 x ≠
      (RepSpace.centralLift (-1) x' : RepSpace (Γ × Multiplicative ℤ)) :=
  RepSpace.centralLift_one_ne_centralLift_neg_one x x'

/-- A central lift is a closed embedding of the representation space of `Γ` in that of
`Γ × ℤ`. -/
theorem isClosedEmbedding_centralLift (ε : ℤˣ) :
    Topology.IsClosedEmbedding
      (RepSpace.centralLift ε : RepSpace Γ → RepSpace (Γ × Multiplicative ℤ)) :=
  RepSpace.isClosedEmbedding_centralLift ε

/-- A central lift is measurable for the Borel structures of the two representation spaces, so
that the two summands of the volume measure are images under measurable maps. -/
theorem measurable_centralLift [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]
    [MeasurableSpace (RepSpace (Γ × Multiplicative ℤ))]
    [BorelSpace (RepSpace (Γ × Multiplicative ℤ))] (ε : ℤˣ) :
    Measurable (RepSpace.centralLift ε : RepSpace Γ → RepSpace (Γ × Multiplicative ℤ)) :=
  (RepSpace.isClosedEmbedding_centralLift ε).continuous.measurable

/-- The image of the central lift with sign `ε` is the sheet on which the trace of the
generator `t` of `ℤ` is `2 ε` and the restriction to `Γ` is irreducible, together with lifts of
reducible classes: every class of `Γ × ℤ` with irreducible restriction `x` to `Γ` and trace
`2 ε` at `t` is the lift of `x` with sign `ε`. -/
theorem eq_centralLift_of_isRestriction {x : RepSpace Γ} (hx : x ∈ irreducibleLocus Γ)
    {y : RepSpace (Γ × Multiplicative ℤ)}
    (hy : RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y x) (ε : ℤˣ)
    (ht : RepSpace.trace ((1, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ) y =
      2 * ((ε : ℤ) : ℝ)) :
    y = RepSpace.centralLift ε x := by
  classical
  have h := RepSpace.finsum_isRestriction_inl_eq_centralLift hx
    (fun z => if z = y then (1 : ℝ) else 0)
  have h1 : ∑ᶠ (z : RepSpace (Γ × Multiplicative ℤ))
      (_ : RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) z x),
      (if z = y then (1 : ℝ) else 0) = 1 := by
    rw [finsum_eq_single _ y]
    · rw [finsum_eq_if, if_pos hy, if_pos rfl]
    · intro z hz
      rw [finsum_eq_if]
      split_ifs
      · rfl
      · rfl
  rw [h1] at h
  have hor : RepSpace.centralLift 1 x = y ∨ RepSpace.centralLift (-1) x = y := by
    by_contra hne
    rw [not_or] at hne
    rw [if_neg hne.1, if_neg hne.2] at h
    norm_num at h
  rcases hor with h2 | h2
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · exact h2.symm
    · rw [← h2, RepSpace.trace_generator_centralLift] at ht
      norm_num at ht
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [← h2, RepSpace.trace_generator_centralLift] at ht
      norm_num at ht
    · exact h2.symm

/-- Over an irreducible class `x` of `Γ` the classes of `Γ × ℤ` are the two central lifts of
`x`: a sum over the classes above `x` has the two terms at `ι₁ x` and `ι₋₁ x`. -/
theorem finsum_isRestriction_inl_eq_centralLift {x : RepSpace Γ}
    (hx : x ∈ irreducibleLocus Γ) (F : RepSpace (Γ × Multiplicative ℤ) → ℝ) :
    ∑ᶠ (y : RepSpace (Γ × Multiplicative ℤ))
        (_ : RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y x), F y =
      F (RepSpace.centralLift 1 x) + F (RepSpace.centralLift (-1) x) :=
  RepSpace.finsum_isRestriction_inl_eq_centralLift hx F

/-- A central lift of a class is irreducible exactly when the class is. -/
theorem centralLift_mem_irreducibleLocus_iff (ε : ℤˣ) (x : RepSpace Γ) :
    RepSpace.centralLift ε x ∈ irreducibleLocus (Γ × Multiplicative ℤ) ↔
      x ∈ irreducibleLocus Γ :=
  RepSpace.centralLift_mem_irreducibleLocus_iff ε x

/-! ### The measure -/

section Measure

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]
  [MeasurableSpace (RepSpace (Γ × Multiplicative ℤ))]
  [BorelSpace (RepSpace (Γ × Multiplicative ℤ))] (g : ℕ)

/-- The volume measure of any set of classes of `Γ × ℤ` is the sum of the Liouville measures of
the sets of classes of `Γ` whose lifts with sign `1`, and with sign `-1`, lie in it. -/
theorem circleVolumeMeasure_apply (s : Set (RepSpace (Γ × Multiplicative ℤ))) :
    circleVolumeMeasure g Γ s = liouvilleMeasure g Γ {x | RepSpace.centralLift 1 x ∈ s} +
      liouvilleMeasure g Γ {x | RepSpace.centralLift (-1) x ∈ s} :=
  SU2Rep.circleVolumeMeasure_apply g s

/-- Each sheet carries the Liouville measure: the volume measure of the set of the lifts with
sign `ε` of the classes in a set `A` is the Liouville measure of `A`. -/
theorem circleVolumeMeasure_image_centralLift (ε : ℤˣ) (A : Set (RepSpace Γ)) :
    circleVolumeMeasure g Γ (RepSpace.centralLift ε '' A) = liouvilleMeasure g Γ A :=
  SU2Rep.circleVolumeMeasure_image_centralLift g ε A

/-- The total mass of the volume measure is `2 ν_g`, twice the total mass of the Liouville
measure. -/
theorem circleVolumeMeasure_univ :
    circleVolumeMeasure g Γ Set.univ = 2 * liouvilleMeasure g Γ Set.univ :=
  SU2Rep.circleVolumeMeasure_univ g

/-- Each of the two sheets `tr t = 2` and `tr t = -2` has the mass `ν_g` of the Liouville
measure. -/
theorem circleVolumeMeasure_sheet (ε : ℤˣ) :
    circleVolumeMeasure g Γ
        {y | RepSpace.trace ((1, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ) y =
          2 * ((ε : ℤ) : ℝ)} =
      liouvilleMeasure g Γ Set.univ := by
  rw [SU2Rep.circleVolumeMeasure_apply]
  have key : ∀ ε' : ℤˣ, (RepSpace.centralLift ε' : RepSpace Γ → _) ⁻¹'
      {y | RepSpace.trace ((1, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ) y =
        2 * ((ε : ℤ) : ℝ)} = {_x : RepSpace Γ | ε' = ε} := by
    intro ε'
    ext x
    show RepSpace.trace _ (RepSpace.centralLift ε' x) = _ ↔ ε' = ε
    rw [RepSpace.trace_generator_centralLift]
    constructor
    · intro h
      have h' : ((ε' : ℤ) : ℝ) = ((ε : ℤ) : ℝ) := by linarith
      exact Units.ext (by exact_mod_cast h')
    · rintro rfl
      rfl
  rw [key 1, key (-1)]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h1 : {_x : RepSpace Γ | (1 : ℤˣ) = 1} = Set.univ := Set.eq_univ_of_forall fun _ => rfl
    have h2 : {_x : RepSpace Γ | (-1 : ℤˣ) = 1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ (h : (-1 : ℤˣ) = 1) => absurd h (by decide)
    rw [h1, h2, measure_empty, add_zero]
  · have h1 : {_x : RepSpace Γ | (1 : ℤˣ) = -1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ (h : (1 : ℤˣ) = -1) => absurd h (by decide)
    have h2 : {_x : RepSpace Γ | (-1 : ℤˣ) = -1} = Set.univ :=
      Set.eq_univ_of_forall fun _ => rfl
    rw [h1, h2, measure_empty, zero_add]

/-- The complement of the two sheets has measure zero. -/
theorem circleVolumeMeasure_compl_range :
    circleVolumeMeasure g Γ
      (Set.range (RepSpace.centralLift 1 : RepSpace Γ → RepSpace (Γ × Multiplicative ℤ)) ∪
        Set.range (RepSpace.centralLift (-1)))ᶜ = 0 := by
  rw [SU2Rep.circleVolumeMeasure_apply]
  have h1 : (RepSpace.centralLift 1 : RepSpace Γ → RepSpace (Γ × Multiplicative ℤ)) ⁻¹'
      (Set.range (RepSpace.centralLift 1) ∪ Set.range (RepSpace.centralLift (-1)))ᶜ = ∅ := by
    ext x
    simp
  have h2 : (RepSpace.centralLift (-1) : RepSpace Γ → RepSpace (Γ × Multiplicative ℤ)) ⁻¹'
      (Set.range (RepSpace.centralLift 1) ∪ Set.range (RepSpace.centralLift (-1)))ᶜ = ∅ := by
    ext x
    simp
  rw [h1, h2, measure_empty, add_zero]

/-- The classes of `Γ × ℤ` that are reducible have measure zero. -/
theorem circleVolumeMeasure_compl_irreducibleLocus :
    circleVolumeMeasure g Γ (irreducibleLocus (Γ × Multiplicative ℤ))ᶜ = 0 :=
  SU2Rep.circleVolumeMeasure_compl_irreducibleLocus g

/-- The integral of a function for the volume measure is the sheet integral along the inclusion
of `Γ` in `Γ × ℤ`, the integral `∫_{X(Σ × S¹)} F dν` of the conjecture of Witten for
`Σ × S¹`. -/
theorem integral_circleVolumeMeasure {F : RepSpace (Γ × Multiplicative ℤ) → ℝ}
    (hF : Integrable F (circleVolumeMeasure g Γ)) :
    ∫ y, F y ∂(circleVolumeMeasure g Γ) =
      RepSpace.sheetIntegral g (MonoidHom.inl Γ (Multiplicative ℤ)) F :=
  SU2Rep.integral_circleVolumeMeasure g hF

/-- The integral of a function for the volume measure is the sum of the integrals, for the
Liouville measure, of its values on the two lifts. -/
theorem integral_circleVolumeMeasure_eq_add {F : RepSpace (Γ × Multiplicative ℤ) → ℝ}
    (hF : Integrable F (circleVolumeMeasure g Γ)) :
    ∫ y, F y ∂(circleVolumeMeasure g Γ) =
      ∫ x, F (RepSpace.centralLift 1 x) ∂(liouvilleMeasure g Γ) +
        ∫ x, F (RepSpace.centralLift (-1) x) ∂(liouvilleMeasure g Γ) := by
  unfold circleVolumeMeasure at hF ⊢
  obtain ⟨h1, h2⟩ := integrable_add_measure.1 hF
  rw [integral_add_measure h1 h2,
    (RepSpace.measurableEmbedding_centralLift (Γ := Γ) 1).integral_map,
    (RepSpace.measurableEmbedding_centralLift (Γ := Γ) (-1)).integral_map]

/-- The measure is the zero measure when `Γ` has no standard generators of genus `g`. -/
theorem circleVolumeMeasure_eq_zero {g : ℕ}
    (h : ∀ a b : Fin g → Γ, ¬ IsStandardGenerators a b) : circleVolumeMeasure g Γ = 0 :=
  SU2Rep.circleVolumeMeasure_eq_zero h

/-- In genus at most one the measure is the zero measure, for every group: a group with
standard generators of genus at most one is commutative and has no irreducible class. -/
theorem circleVolumeMeasure_of_le_one {g : ℕ} (hg : g ≤ 1) : circleVolumeMeasure g Γ = 0 := by
  by_cases h : ∃ a b : Fin g → Γ, IsStandardGenerators a b
  · obtain ⟨a, b, hab⟩ := h
    have hempty : irreducibleLocus Γ = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro x ⟨ρ, -, hρ⟩
      obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute ρ).mp hρ
      exact hne (by rw [← map_mul, ← map_mul, hab.mul_comm_of_le_one hg])
    have h0 := liouvilleMeasure_compl_irreducibleLocus g Γ
    rw [hempty, Set.compl_empty] at h0
    unfold circleVolumeMeasure
    rw [Measure.measure_univ_eq_zero.1 h0, Measure.map_zero, Measure.map_zero, add_zero]
  · exact SU2Rep.circleVolumeMeasure_eq_zero fun a b hab => h ⟨a, b, hab⟩

end Measure

/-! ### Genus two -/

section GenusTwo

variable [MeasurableSpace (RepSpace GenusTwoGroup)] [BorelSpace (RepSpace GenusTwoGroup)]
  [MeasurableSpace (RepSpace (GenusTwoGroup × Multiplicative ℤ))]
  [BorelSpace (RepSpace (GenusTwoGroup × Multiplicative ℤ))]

/-- A value in genus two: on the sheet with sign `ε` the lifts of the classes of the explicit
chart of the surface group of genus two with parameter in a measurable subset `W` of its domain
have the measure `16 / (4π²)³` times the volume of `W`. -/
theorem circleVolumeMeasure_genusTwoChart (ε : ℤˣ) {W : Set (EuclideanSpace ℝ (Fin 6))}
    (hW : W ⊆ genusTwoChartDomain) (hm : MeasurableSet W) :
    circleVolumeMeasure 2 GenusTwoGroup
        {c | ∃ x ∈ W, c = RepSpace.centralLift ε (RepSpace.mk (genusTwoChart x))} =
      ENNReal.ofReal (16 / (4 * Real.pi ^ 2) ^ 3) * volume W :=
  SU2Rep.circleVolumeMeasure_genusTwoChart ε hW hm

/-- In genus two each of the two sheets has positive mass. -/
theorem circleVolumeMeasure_sheet_genusTwo_pos (ε : ℤˣ) :
    0 < circleVolumeMeasure 2 GenusTwoGroup
      {y | RepSpace.trace ((1, Multiplicative.ofAdd 1) : GenusTwoGroup × Multiplicative ℤ) y =
        2 * ((ε : ℤ) : ℝ)} := by
  rw [circleVolumeMeasure_sheet]
  exact liouvilleMeasure_genusTwo_univ_pos

/-- In genus two the sheet `tr t = -2` has exactly half of the total mass: the mass of the
sheet, taken twice, is the total mass. -/
theorem two_mul_circleVolumeMeasure_sheet_genusTwo :
    2 * circleVolumeMeasure 2 GenusTwoGroup
      {y | RepSpace.trace ((1, Multiplicative.ofAdd 1) : GenusTwoGroup × Multiplicative ℤ) y =
        2 * (((-1 : ℤˣ) : ℤ) : ℝ)} = circleVolumeMeasure 2 GenusTwoGroup Set.univ := by
  rw [circleVolumeMeasure_sheet, SU2Rep.circleVolumeMeasure_univ]

/-- The genus matters: the surface group of genus two has no standard generators of genus one,
and the volume measure of genus one on its representation space is zero. -/
theorem circleVolumeMeasure_one_genusTwo : circleVolumeMeasure 1 GenusTwoGroup = 0 := by
  refine SU2Rep.circleVolumeMeasure_eq_zero fun a b hab => ?_
  obtain ⟨x, hx⟩ := genusTwoChartDomain_nonempty
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute (genusTwoChart x)).mp
    (isIrreducible_genusTwoChart hx)
  exact hne (by rw [← map_mul, ← map_mul, hab.mul_comm_of_le_one le_rfl])

end GenusTwo

end SU2Rep.CircleVolumeSanity
