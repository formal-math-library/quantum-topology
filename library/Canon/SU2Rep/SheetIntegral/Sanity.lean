import Canon.SU2Rep.SheetIntegral
import Canon.SU2Rep.TraceCharts
import Canon.Lemmas.SU2Rep.Sheets
import Canon.Lemmas.SU2Rep.LiouvilleMeasure
import Canon.Lemmas.SU2Rep.CircleVolume

/-!
# Tests for the integral over the sheets of the restriction of representations

The integral over the sheets is tested first for an arbitrary measure `ν` on the representation
space for which the classes of reducible representations have measure zero, through
`SU2Rep.RepSpace.sheetIntegral.ofMeasure`, which makes no use of the symplectic form.  Along the
identity homomorphism there is one sheet and the integral is the integral over the
representation space.  For the product of a group `Γ` with an infinite cyclic group, as for the
fundamental group of the product of a surface and a circle, there are two sheets over the
irreducible locus of `Γ`: a constant `c` integrates to `2 c ν(X(Γ))`, so that the factor
`1 / (2 ν_g)` of the formula of the source is the inverse of the total volume of the two copies;
the trace of an element of `Γ` integrates to twice its integral over `X(Γ)`; and the trace of an
element that winds once around the cyclic factor integrates to zero, because its values on the
two copies differ by the sign.  The two sheets make up the irreducible locus of the product, and
on each of them, the classes where the circle has trace `2` and those where it has trace `-2`,
the measure is `ν`.  Along the trivial homomorphism no class restricts to an irreducible one and
the integral is zero.  The integral is homogeneous in the function.

The last sections state the values of the source for `SU2Rep.RepSpace.sheetIntegral` itself,
where `ν` is the Liouville measure.  The measure is determined and no choice enters: for every
measure `ν` given with the proof that it is a Liouville measure of genus `g`, the integral is
the integral for `ν` on each sheet, and a group with standard generators of genus `g` has
exactly one such measure.  Then: along the identity the constant `1` integrates to `ν_g`;
above every irreducible class of `Γ` there are exactly two classes of the product, one for each
of the values `1` and `-1` of the circle, and the integral of a function is the integral over
`X(Γ)` of the sum of its two values; the total volume `2 ν_g` of the two copies, the mean `1` of
the constant `1`, the integral zero of the trace of the circle, and the Liouville measure on
each copy; the integral is zero when the group has no standard generators of the given genus;
and for the surface group of genus two the integral of the indicator function of the classes,
on one copy, over a set `W` of parameters of the explicit chart is `16 / (4π²)³` times the
volume of `W`, a positive number for a ball.
-/

namespace SU2Rep

open MeasureTheory Matrix

section General

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- Value. Along the identity homomorphism each class lies above itself and above no other
class: there is one sheet, and the integral over the sheets is the integral over the
representation space. -/
theorem RepSpace.sheetIntegral.ofMeasure_id [MeasurableSpace (RepSpace Γ)]
    (ν : Measure (RepSpace Γ)) (F : RepSpace Γ → ℝ) :
    RepSpace.sheetIntegral.ofMeasure (MonoidHom.id Γ) ν F = ∫ x, F x ∂ν := by
  have h : ∀ (x y : RepSpace Γ), RepSpace.IsRestriction (MonoidHom.id Γ) y x ↔ y = x := by
    intro x y
    constructor
    · rintro ⟨ρ, rfl, h⟩
      exact h
    · rintro rfl
      obtain ⟨ρ, rfl⟩ := Quotient.exists_rep y
      exact ⟨ρ, rfl, rfl⟩
  unfold RepSpace.sheetIntegral.ofMeasure
  simp only [h, finsum_cond_eq_left]

/-- Non-example. Along the trivial homomorphism every class restricts to the trivial class,
which is not irreducible: there is no sheet over the irreducible locus, and the integral of
every function is zero, for a measure on the irreducible classes. -/
theorem RepSpace.sheetIntegral.ofMeasure_one [MeasurableSpace (RepSpace Γ')]
    (ν : Measure (RepSpace Γ')) (hν : ν (irreducibleLocus Γ')ᶜ = 0) (F : RepSpace Γ → ℝ) :
    RepSpace.sheetIntegral.ofMeasure (1 : Γ' →* Γ) ν F = 0 := by
  unfold RepSpace.sheetIntegral.ofMeasure
  rw [integral_congr_of_irreducibleLocus hν (G := fun _ => 0) fun x hx => by
    simp only [RepSpace.not_isRestriction_one_of_mem_irreducibleLocus _ x hx, finsum_false,
      finsum_zero]]
  exact integral_zero _ _

/-- Property. The integral over the sheets is homogeneous in the function. -/
theorem RepSpace.sheetIntegral.ofMeasure_const_mul (f : Γ' →* Γ)
    [MeasurableSpace (RepSpace Γ')] (ν : Measure (RepSpace Γ')) (c : ℝ)
    (F : RepSpace Γ → ℝ) :
    RepSpace.sheetIntegral.ofMeasure f ν (fun y => c * F y) =
      c * RepSpace.sheetIntegral.ofMeasure f ν F := by
  unfold RepSpace.sheetIntegral.ofMeasure
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [← smul_eq_mul, smul_finsum]

/-- Property. The integral over the sheets is the integral against the measure: for the zero
measure it is zero. -/
theorem RepSpace.sheetIntegral.ofMeasure_zero (f : Γ' →* Γ) [MeasurableSpace (RepSpace Γ')]
    (F : RepSpace Γ → ℝ) :
    RepSpace.sheetIntegral.ofMeasure f (0 : Measure (RepSpace Γ')) F = 0 := by
  unfold RepSpace.sheetIntegral.ofMeasure
  exact integral_zero_measure _

end General

section Locus

variable {Γ : Type*} [Group Γ]

/-- Property. The classes above the irreducible classes of `Γ` are exactly the irreducible
classes of the product of `Γ` with an infinite cyclic group: the two sheets make up the whole
irreducible locus of the product, and nothing else. -/
theorem RepSpace.mem_irreducibleLocus_prod_int_iff (y : RepSpace (Γ × Multiplicative ℤ)) :
    y ∈ irreducibleLocus (Γ × Multiplicative ℤ) ↔
      ∃ x ∈ irreducibleLocus Γ,
        RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y x := by
  constructor
  · rintro ⟨ρ, rfl, hρ⟩
    exact ⟨RepSpace.mk (ρ.comp (MonoidHom.inl Γ _)), ⟨_, rfl, isIrreducible_comp_inl ρ hρ⟩,
      ρ, rfl, rfl⟩
  · rintro ⟨x, ⟨σ, rfl, hσ⟩, h⟩
    obtain ⟨ρ, rfl, hρσ⟩ := (RepSpace.isRestriction_mk_right_iff _ _ _).1 h
    exact ⟨ρ, rfl, isIrreducible_of_comp _ ρ (hρσ ▸ hσ)⟩

end Locus

section Circle

variable {Γ : Type*} [Group Γ] [MeasurableSpace (RepSpace Γ)]

/-- Value. Over the product of `Γ` with an infinite cyclic group there are two sheets, so a
constant `c` integrates to `2 c ν(X(Γ))`: the total volume of the two copies is twice the volume
of the irreducible locus of `Γ`.  This is the volume `2 ν_g` by which the formula of the source
divides. -/
theorem RepSpace.sheetIntegral.ofMeasure_inl_const (ν : Measure (RepSpace Γ))
    (hν : ν (irreducibleLocus Γ)ᶜ = 0) (c : ℝ) :
    RepSpace.sheetIntegral.ofMeasure (MonoidHom.inl Γ (Multiplicative ℤ)) ν (fun _ => c) =
      2 * c * (ν Set.univ).toReal := by
  unfold RepSpace.sheetIntegral.ofMeasure
  rw [integral_congr_of_irreducibleLocus hν (G := fun _ => 2 * c) fun x hx =>
    RepSpace.finsum_isRestriction_inl_const c hx]
  simp only [integral_const, Measure.real, smul_eq_mul]
  ring

/-- Value. The trace of an element `γ` of `Γ` takes the same value on the two classes above a
class, so it integrates over the two sheets to twice its integral over the irreducible locus. -/
theorem RepSpace.sheetIntegral.ofMeasure_inl_trace_inl (ν : Measure (RepSpace Γ))
    (hν : ν (irreducibleLocus Γ)ᶜ = 0) (γ : Γ) :
    RepSpace.sheetIntegral.ofMeasure (MonoidHom.inl Γ (Multiplicative ℤ)) ν
        (RepSpace.trace ((γ, 1) : Γ × Multiplicative ℤ)) =
      2 * ∫ x, RepSpace.trace γ x ∂ν := by
  unfold RepSpace.sheetIntegral.ofMeasure
  rw [integral_congr_of_irreducibleLocus hν (G := fun x => 2 * RepSpace.trace γ x) fun x hx =>
    RepSpace.finsum_isRestriction_inl_trace_inl γ hx, integral_const_mul]

/-- Value. An element `(γ, t)` that winds once around the cyclic factor has opposite traces on
the two classes above a class, since the generator `t` goes to `1` on one copy and to `-1` on
the other; so its trace integrates to zero over the two sheets.  For `γ = 1` this is the trace
of the class of the circle, which is `2` on one copy and `-2` on the other. -/
theorem RepSpace.sheetIntegral.ofMeasure_inl_trace_generator (ν : Measure (RepSpace Γ))
    (hν : ν (irreducibleLocus Γ)ᶜ = 0) (γ : Γ) :
    RepSpace.sheetIntegral.ofMeasure (MonoidHom.inl Γ (Multiplicative ℤ)) ν
        (RepSpace.trace ((γ, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ)) = 0 := by
  unfold RepSpace.sheetIntegral.ofMeasure
  rw [integral_congr_of_irreducibleLocus hν (G := fun _ => 0) fun x hx =>
    RepSpace.finsum_isRestriction_inl_trace_generator γ hx]
  exact integral_zero _ _

/-- Property. The integral over the two sheets is an integral over the irreducible locus of the
product of `Γ` with an infinite cyclic group: two functions that agree on the irreducible
classes of the product have the same integral. -/
theorem RepSpace.sheetIntegral.ofMeasure_inl_congr (ν : Measure (RepSpace Γ))
    (hν : ν (irreducibleLocus Γ)ᶜ = 0) (F G : RepSpace (Γ × Multiplicative ℤ) → ℝ)
    (h : ∀ y ∈ irreducibleLocus (Γ × Multiplicative ℤ), F y = G y) :
    RepSpace.sheetIntegral.ofMeasure (MonoidHom.inl Γ (Multiplicative ℤ)) ν F =
      RepSpace.sheetIntegral.ofMeasure (MonoidHom.inl Γ (Multiplicative ℤ)) ν G := by
  unfold RepSpace.sheetIntegral.ofMeasure
  refine integral_congr_of_irreducibleLocus hν fun x hx => ?_
  obtain ⟨ρ, rfl, hρ⟩ := hx
  obtain ⟨ρ₁, ρ₂, h1, h2, -, -, -, hF⟩ := RepSpace.exists_finsum_isRestriction_inl ρ hρ
  have m1 : RepSpace.mk ρ₁ ∈ irreducibleLocus (Γ × Multiplicative ℤ) :=
    ⟨ρ₁, rfl, isIrreducible_of_comp (MonoidHom.inl Γ _) ρ₁ (h1.symm ▸ hρ)⟩
  have m2 : RepSpace.mk ρ₂ ∈ irreducibleLocus (Γ × Multiplicative ℤ) :=
    ⟨ρ₂, rfl, isIrreducible_of_comp (MonoidHom.inl Γ _) ρ₂ (h2.symm ▸ hρ)⟩
  rw [hF F, hF G, h _ m1, h _ m2]

/-- Value. On each copy the measure is `ν`.  The two copies are the classes on which the class
of the circle has trace `2` and those on which it has trace `-2`.  A function that on one copy
takes at each class the value of `G` at its restriction, and that vanishes on the other copy,
integrates over the two sheets to the integral of `G` with respect to `ν`. -/
theorem RepSpace.sheetIntegral.ofMeasure_inl_copy (ν : Measure (RepSpace Γ))
    (hν : ν (irreducibleLocus Γ)ᶜ = 0) (s : ℝ) (hs : s = 2 ∨ s = -2) (G : RepSpace Γ → ℝ)
    (F : RepSpace (Γ × Multiplicative ℤ) → ℝ)
    (hF : ∀ (y : RepSpace (Γ × Multiplicative ℤ)) (x : RepSpace Γ),
      RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y x →
        F y = if RepSpace.trace ((1, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ) y = s
          then G x else 0) :
    RepSpace.sheetIntegral.ofMeasure (MonoidHom.inl Γ (Multiplicative ℤ)) ν F =
      ∫ x, G x ∂ν := by
  unfold RepSpace.sheetIntegral.ofMeasure
  exact integral_congr_of_irreducibleLocus hν fun x hx =>
    RepSpace.finsum_isRestriction_inl_copy s hs G F hF hx

end Circle

section Liouville

variable {Γ Γ' : Type*} [Group Γ] [Group Γ'] [MeasurableSpace (RepSpace Γ)]
  [BorelSpace (RepSpace Γ)]

/-- Property. The measure of the integral is a datum that is determined: for every measure
`ν` that is a Liouville measure of genus `g` on the representation space of `Γ'`, the integral
over the sheets is the integral for `ν` on each sheet.  So the integral does not depend on a
choice of the measure, and it is the integral for a measure given with the proof that it is the
volume of the symplectic form. -/
theorem RepSpace.sheetIntegral_eq_ofMeasure_of_isLiouvilleMeasure {Γ₀ Γ₁ : Type*} [Group Γ₀]
    [Group Γ₁] [MeasurableSpace (RepSpace Γ₁)] [BorelSpace (RepSpace Γ₁)] (g : ℕ)
    (f : Γ₁ →* Γ₀) {ν : Measure (RepSpace Γ₁)} (hν : IsLiouvilleMeasure g ν)
    (F : RepSpace Γ₀ → ℝ) :
    RepSpace.sheetIntegral g f F = RepSpace.sheetIntegral.ofMeasure f ν F := by
  unfold RepSpace.sheetIntegral
  rw [← hν.eq_liouvilleMeasure]

/-- Property. Two Liouville measures of genus `g` give the same integral over the sheets: the
Liouville measure is unique, so no choice enters the integral. -/
theorem RepSpace.sheetIntegral.ofMeasure_eq_of_isLiouvilleMeasure {Γ₀ Γ₁ : Type*} [Group Γ₀]
    [Group Γ₁] [MeasurableSpace (RepSpace Γ₁)] [BorelSpace (RepSpace Γ₁)] {g : ℕ}
    (f : Γ₁ →* Γ₀) {ν ν' : Measure (RepSpace Γ₁)} (hν : IsLiouvilleMeasure g ν)
    (hν' : IsLiouvilleMeasure g ν') (F : RepSpace Γ₀ → ℝ) :
    RepSpace.sheetIntegral.ofMeasure f ν F = RepSpace.sheetIntegral.ofMeasure f ν' F := by
  rw [hν.eq hν']

/-- Property. For the fundamental group of a surface nothing is left to a default: a group with
standard generators of genus `g` has exactly one Liouville measure of genus `g`, and the
integral over the sheets is the integral for this measure on each sheet. -/
theorem RepSpace.existsUnique_isLiouvilleMeasure_sheetIntegral {Γ₀ Γ₁ : Type*} [Group Γ₀]
    [Group Γ₁] [MeasurableSpace (RepSpace Γ₁)] [BorelSpace (RepSpace Γ₁)] {g : ℕ}
    {a b : Fin g → Γ₁} (hab : IsStandardGenerators a b) (f : Γ₁ →* Γ₀) :
    ∃! ν : Measure (RepSpace Γ₁), IsLiouvilleMeasure g ν ∧
      ∀ F : RepSpace Γ₀ → ℝ,
        RepSpace.sheetIntegral g f F = RepSpace.sheetIntegral.ofMeasure f ν F :=
  ⟨liouvilleMeasure g Γ₁, ⟨hab.isLiouvilleMeasure_liouvilleMeasure, fun _ => rfl⟩,
    fun _ hν => hν.1.eq_liouvilleMeasure⟩

/-- Value. Along the identity homomorphism the integral over the sheets is the integral with
respect to the Liouville measure. -/
theorem RepSpace.sheetIntegral_id (g : ℕ) (F : RepSpace Γ → ℝ) :
    RepSpace.sheetIntegral g (MonoidHom.id Γ) F = ∫ x, F x ∂liouvilleMeasure g Γ :=
  RepSpace.sheetIntegral.ofMeasure_id _ F

/-- Value. Along the identity homomorphism the constant `1` integrates to `ν_g`, the total mass
of the Liouville measure of genus `g`: the symplectic volume of the space of classes. -/
theorem RepSpace.sheetIntegral_id_one (g : ℕ) :
    RepSpace.sheetIntegral g (MonoidHom.id Γ) (fun _ => 1) =
      (liouvilleMeasure g Γ Set.univ).toReal := by
  rw [RepSpace.sheetIntegral_id, integral_const, Measure.real, smul_eq_mul, mul_one]

/-- Value. The two copies.  For the inclusion of `Γ` in the product of `Γ` with an infinite
cyclic group generated by `t`, as for the inclusion of the fibre `Σ` in `Σ × S¹`, there are two
maps `s₁`, `s₂` from the classes of `Γ` to the classes of the product such that, for every
irreducible class `x` of `Γ`, the classes above `x` are exactly `s₁ x` and `s₂ x`, and `t` has
trace `2` on `s₁ x` and trace `-2` on `s₂ x`: it goes to `1` on one copy and to `-1` on the
other.  The integral of every function `F` over the two sheets is the integral over the classes
`x` of `Γ`, for the Liouville measure, of `F (s₁ x) + F (s₂ x)`. -/
theorem RepSpace.sheetIntegral_inl_eq_integral_add (g : ℕ) :
    ∃ s₁ s₂ : RepSpace Γ → RepSpace (Γ × Multiplicative ℤ),
      (∀ x ∈ irreducibleLocus Γ,
        RepSpace.trace ((1, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ) (s₁ x) = 2 ∧
        RepSpace.trace ((1, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ) (s₂ x) = -2 ∧
        ∀ y : RepSpace (Γ × Multiplicative ℤ),
          RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y x ↔
            y = s₁ x ∨ y = s₂ x) ∧
      ∀ F : RepSpace (Γ × Multiplicative ℤ) → ℝ,
        RepSpace.sheetIntegral g (MonoidHom.inl Γ (Multiplicative ℤ)) F =
          ∫ x, (F (s₁ x) + F (s₂ x)) ∂liouvilleMeasure g Γ := by
  classical
  refine ⟨RepSpace.centralLift 1, RepSpace.centralLift (-1), fun x hx => ⟨?_, ?_, fun y => ?_⟩,
    fun F => ?_⟩
  · rw [RepSpace.trace_generator_centralLift]
    norm_num
  · rw [RepSpace.trace_generator_centralLift]
    norm_num
  · constructor
    · intro hy
      have h := RepSpace.finsum_isRestriction_inl_eq_centralLift hx
        (fun z => if z = y then (1 : ℝ) else 0)
      have h1 : ∑ᶠ (z : RepSpace (Γ × Multiplicative ℤ))
          (_ : RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) z x),
          (if z = y then (1 : ℝ) else 0) = 1 := by
        rw [finsum_eq_single _ y]
        · rw [finsum_eq_if, if_pos hy, if_pos rfl]
        · intro z hz
          rw [finsum_eq_if]
          split_ifs <;> rfl
      rw [h1] at h
      by_contra hne
      rw [not_or] at hne
      rw [if_neg fun e => hne.1 e.symm, if_neg fun e => hne.2 e.symm] at h
      norm_num at h
    · rintro (rfl | rfl)
      · exact RepSpace.isRestriction_centralLift 1 x
      · exact RepSpace.isRestriction_centralLift (-1) x
  · unfold RepSpace.sheetIntegral RepSpace.sheetIntegral.ofMeasure
    exact integral_congr_of_irreducibleLocus (liouvilleMeasure_compl_irreducibleLocus g Γ)
      fun x hx => RepSpace.finsum_isRestriction_inl_eq_centralLift hx F

/-- Non-example. Along the trivial homomorphism no class restricts to an irreducible class, and
the integral over the sheets of every function is zero. -/
theorem RepSpace.sheetIntegral_one (g : ℕ) (F : RepSpace Γ' → ℝ) :
    RepSpace.sheetIntegral g (1 : Γ →* Γ') F = 0 :=
  RepSpace.sheetIntegral.ofMeasure_one _ (liouvilleMeasure_compl_irreducibleLocus g Γ) F

/-- Non-example. When the group `Γ` has no standard generators of genus `g`, it is not the
fundamental group of a closed oriented surface of genus `g`; its Liouville measure of genus `g`
is zero, and so is the integral over the sheets of every function. -/
theorem RepSpace.sheetIntegral_eq_zero_of_forall_not (g : ℕ) (f : Γ →* Γ')
    (h : ∀ a b : Fin g → Γ, ¬ IsStandardGenerators a b) (F : RepSpace Γ' → ℝ) :
    RepSpace.sheetIntegral g f F = 0 := by
  unfold RepSpace.sheetIntegral
  rw [liouvilleMeasure_eq_zero h]
  exact RepSpace.sheetIntegral.ofMeasure_zero f F

/-- Value. The two copies have the total volume `2 ν_g`, where `ν_g` is the total mass of the
Liouville measure of genus `g`: a constant `c` integrates over the two sheets of the product of
`Γ` with an infinite cyclic group to `2 c ν_g`. -/
theorem RepSpace.sheetIntegral_inl_const (g : ℕ) (c : ℝ) :
    RepSpace.sheetIntegral g (MonoidHom.inl Γ (Multiplicative ℤ)) (fun _ => c) =
      2 * c * (liouvilleMeasure g Γ Set.univ).toReal :=
  RepSpace.sheetIntegral.ofMeasure_inl_const _ (liouvilleMeasure_compl_irreducibleLocus g Γ) c

/-- Value. The factor `1 / (2 ν_g)` of the formula of the source is the inverse of the total
volume of the two copies: when `0 < ν_g < ∞` the mean of the constant `1` over the two sheets is
`1`. -/
theorem RepSpace.one_div_mul_sheetIntegral_inl_one (g : ℕ)
    (h0 : liouvilleMeasure g Γ Set.univ ≠ 0) (htop : liouvilleMeasure g Γ Set.univ ≠ ⊤) :
    1 / (2 * (liouvilleMeasure g Γ Set.univ).toReal) *
      RepSpace.sheetIntegral g (MonoidHom.inl Γ (Multiplicative ℤ)) (fun _ => 1) = 1 := by
  rw [RepSpace.sheetIntegral_inl_const]
  have h : (liouvilleMeasure g Γ Set.univ).toReal ≠ 0 := (ENNReal.toReal_pos h0 htop).ne'
  field_simp

/-- Value. The trace of an element `(γ, t)` that winds once around the cyclic factor integrates
to zero over the two sheets: its values on the two copies are opposite. -/
theorem RepSpace.sheetIntegral_inl_trace_generator (g : ℕ) (γ : Γ) :
    RepSpace.sheetIntegral g (MonoidHom.inl Γ (Multiplicative ℤ))
        (RepSpace.trace ((γ, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ)) = 0 :=
  RepSpace.sheetIntegral.ofMeasure_inl_trace_generator _
    (liouvilleMeasure_compl_irreducibleLocus g Γ) γ

/-- Value. The trace of an element `γ` of `Γ` integrates over the two sheets to twice its
integral with respect to the Liouville measure. -/
theorem RepSpace.sheetIntegral_inl_trace_inl (g : ℕ) (γ : Γ) :
    RepSpace.sheetIntegral g (MonoidHom.inl Γ (Multiplicative ℤ))
        (RepSpace.trace ((γ, 1) : Γ × Multiplicative ℤ)) =
      2 * ∫ x, RepSpace.trace γ x ∂liouvilleMeasure g Γ :=
  RepSpace.sheetIntegral.ofMeasure_inl_trace_inl _
    (liouvilleMeasure_compl_irreducibleLocus g Γ) γ

/-- Value. On each of the two copies the measure is the Liouville measure: a function that on
the copy where the circle has trace `s`, for `s = 2` or `s = -2`, takes at each class the value
of `G` at its restriction, and that vanishes on the other copy, integrates over the two sheets
to the integral of `G` with respect to the Liouville measure. -/
theorem RepSpace.sheetIntegral_inl_copy (g : ℕ) (s : ℝ) (hs : s = 2 ∨ s = -2)
    (G : RepSpace Γ → ℝ) (F : RepSpace (Γ × Multiplicative ℤ) → ℝ)
    (hF : ∀ (y : RepSpace (Γ × Multiplicative ℤ)) (x : RepSpace Γ),
      RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y x →
        F y = if RepSpace.trace ((1, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ) y = s
          then G x else 0) :
    RepSpace.sheetIntegral g (MonoidHom.inl Γ (Multiplicative ℤ)) F =
      ∫ x, G x ∂liouvilleMeasure g Γ :=
  RepSpace.sheetIntegral.ofMeasure_inl_copy _ (liouvilleMeasure_compl_irreducibleLocus g Γ) s hs
    G F hF

end Liouville

section GenusTwo

variable [MeasurableSpace (RepSpace GenusTwoGroup)] [BorelSpace (RepSpace GenusTwoGroup)]

/-- The function on the classes of the product of the genus two surface group with an infinite
cyclic group that is `1` on the classes of the copy where the circle has trace `2` whose
restriction is the class of a representation of the explicit family with parameter in `W`, and
`0` elsewhere. -/
noncomputable def genusTwoSheetIndicator (W : Set (EuclideanSpace ℝ (Fin 6)))
    (y : RepSpace (GenusTwoGroup × Multiplicative ℤ)) : ℝ :=
  open Classical in
  if RepSpace.trace ((1, Multiplicative.ofAdd 1) : GenusTwoGroup × Multiplicative ℤ) y = 2 ∧
      ∃ x ∈ W, RepSpace.IsRestriction (MonoidHom.inl GenusTwoGroup (Multiplicative ℤ)) y
        (RepSpace.mk (genusTwoChart x)) then 1 else 0

/-- Example of the source's kind, with its value.  For the surface group of genus two and a
measurable set `W` of parameters of the explicit chart, the function that is `1` on the classes
of `Σ × S¹` over the chart on the copy where the circle has trace `2` integrates over the two
sheets to the Liouville measure of the classes of the chart over `W`: `16 / (4π²)³` times the
volume of `W`. -/
theorem RepSpace.sheetIntegral_genusTwoSheetIndicator {W : Set (EuclideanSpace ℝ (Fin 6))}
    (hW : W ⊆ genusTwoChartDomain) (hm : MeasurableSet W) :
    RepSpace.sheetIntegral 2 (MonoidHom.inl GenusTwoGroup (Multiplicative ℤ))
        (genusTwoSheetIndicator W) =
      16 / (4 * Real.pi ^ 2) ^ 3 * (volume W).toReal := by
  classical
  set S : Set (RepSpace GenusTwoGroup) := {c | ∃ x ∈ W, c = RepSpace.mk (genusTwoChart x)}
    with hS
  have hSm : MeasurableSet S := measurableSet_genusTwoChart_image hW hm
  have hF : ∀ (y : RepSpace (GenusTwoGroup × Multiplicative ℤ)) (x : RepSpace GenusTwoGroup),
      RepSpace.IsRestriction (MonoidHom.inl GenusTwoGroup (Multiplicative ℤ)) y x →
        genusTwoSheetIndicator W y =
          if RepSpace.trace ((1, Multiplicative.ofAdd 1) : GenusTwoGroup × Multiplicative ℤ) y
            = 2 then S.indicator (fun _ => (1 : ℝ)) x else 0 := by
    intro y x hyx
    have hiff : (∃ w ∈ W, RepSpace.IsRestriction (MonoidHom.inl GenusTwoGroup (Multiplicative ℤ))
        y (RepSpace.mk (genusTwoChart w))) ↔ x ∈ S := by
      obtain ⟨ρ, rfl, rfl⟩ := hyx
      constructor
      · rintro ⟨w, hw, σ, hσ, hσw⟩
        refine ⟨w, hw, ?_⟩
        rw [← hσw]
        obtain ⟨k, rfl⟩ := Quotient.exact hσ
        exact (Quotient.sound ⟨k, rfl⟩ : RepSpace.mk (σ.comp (MonoidHom.inl GenusTwoGroup
          (Multiplicative ℤ))) = RepSpace.mk ((conj k σ).comp (MonoidHom.inl GenusTwoGroup
          (Multiplicative ℤ)))).symm
      · rintro ⟨w, hw, hxw⟩
        exact ⟨w, hw, ρ, rfl, hxw⟩
    unfold genusTwoSheetIndicator
    by_cases ht : RepSpace.trace ((1, Multiplicative.ofAdd 1) : GenusTwoGroup × Multiplicative ℤ)
        y = 2
    · by_cases hx : x ∈ S
      · rw [if_pos ⟨ht, hiff.2 hx⟩, if_pos ht, Set.indicator_of_mem hx]
      · rw [if_neg fun h => hx (hiff.1 h.2), if_pos ht, Set.indicator_of_notMem hx]
    · rw [if_neg fun h => ht h.1, if_neg ht]
  rw [RepSpace.sheetIntegral_inl_copy 2 2 (Or.inl rfl) (S.indicator fun _ => (1 : ℝ))
    (genusTwoSheetIndicator W) hF, integral_indicator_const _ hSm, Measure.real,
    liouvilleMeasure_genusTwoChart hW hm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]

/-- Example with a positive value: for a ball of parameters in the domain of the explicit chart
of genus two the integral over the two sheets of the function above is positive. -/
theorem RepSpace.exists_sheetIntegral_genusTwoSheetIndicator_pos :
    ∃ W : Set (EuclideanSpace ℝ (Fin 6)), 0 <
      RepSpace.sheetIntegral 2 (MonoidHom.inl GenusTwoGroup (Multiplicative ℤ))
        (genusTwoSheetIndicator W) := by
  obtain ⟨x, r, -, hsub, hpos, hfin⟩ := exists_ball_subset_genusTwoChartDomain
  refine ⟨Metric.ball x r, ?_⟩
  rw [RepSpace.sheetIntegral_genusTwoSheetIndicator hsub Metric.isOpen_ball.measurableSet]
  have h1 : 0 < (volume (Metric.ball x r)).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  positivity

/-- Non-example. The genus matters: the surface group of genus two is not commutative, so it
has no standard generators of genus one, and the integral of genus one over its sheets is zero
for every function. -/
theorem RepSpace.sheetIntegral_one_genusTwo (F : RepSpace (GenusTwoGroup × Multiplicative ℤ) → ℝ) :
    RepSpace.sheetIntegral 1 (MonoidHom.inl GenusTwoGroup (Multiplicative ℤ)) F = 0 := by
  refine RepSpace.sheetIntegral_eq_zero_of_forall_not 1 _ (fun a b hab => ?_) F
  obtain ⟨x, hx⟩ := genusTwoChartDomain_nonempty
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute (genusTwoChart x)).mp
    (isIrreducible_genusTwoChart hx)
  exact hne (by rw [← map_mul, ← map_mul, hab.mul_comm_of_le_one le_rfl])

end GenusTwo

end SU2Rep
