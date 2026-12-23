import Canon.RepresentationTheory.Smooth.Distribution
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Defs

open MeasureTheory Representation Multiplicative CategoryTheory
open scoped ENNReal

namespace DistributionSanity

/-- Every subset of `S₃` is measurable. -/
instance : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤

instance : DiscreteMeasurableSpace (Equiv.Perm (Fin 3)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Every subset of `ℤ/2` (written multiplicatively) is measurable. -/
instance : MeasurableSpace (Multiplicative (ZMod 2)) := ⊤

/-- A representation on a simple module is irreducible. -/
theorem isIrreducible_of_isSimpleModule {k G W : Type*} [Field k] [Monoid G] [AddCommGroup W]
    [Module k W] [IsSimpleModule k W] (σ : Representation k G W) :
    Representation.IsIrreducible σ where
  exists_pair_ne := by
    have := IsSimpleModule.nontrivial k W
    obtain ⟨x, hx⟩ := exists_ne (0 : W)
    refine ⟨⊥, ⊤, fun h => hx ?_⟩
    have hx' : x ∈ (⊤ : Subrepresentation σ).toSubmodule := Submodule.mem_top
    rw [← h] at hx'
    exact (Submodule.mem_bot k).1 hx'
  eq_bot_or_eq_top W' := (IsSimpleOrder.eq_bot_or_eq_top W'.toSubmodule).imp
    (fun h => Subrepresentation.ext h) (fun h => Subrepresentation.ext h)

/-- Every function on the trivial group lies in `L¹(η)` for `Z = 1`, `η = 1` and a finite `μ`. -/
theorem mem_centralCharL1_punit
    (μ : Measure (Quotient (QuotientGroup.rightRel (⊥ : Subgroup PUnit)))) [IsFiniteMeasure μ] (f : PUnit → ℂ) : f ∈ centralCharL1 (⊥ : Subgroup PUnit) 1 μ := by
  show _ ∧ _ ∧ _ ∧ _
  refine ⟨measurable_of_countable _, fun _ _ _ => congrArg f (Subsingleton.elim _ _),
    fun a g => ?_, fun _ => ‖f PUnit.unit‖, memLp_const _, fun _ => le_rfl⟩
  simp [Subsingleton.elim (_ * g) g]

/-- The delta function `δ_a ∈ C_c^∞(ℤ)`. -/
noncomputable def deltaAt (a : Multiplicative ℤ) : smoothCompactSupport (Multiplicative ℤ) :=
  ⟨Pi.single a 1, IsLocallyConstant.of_discrete _,
    HasCompactSupport.intro (isCompact_singleton (x := a)) fun x hx => by simp_all⟩

/-- The distribution `δ_0 : f ↦ f(0)` on `ℤ`. -/
def evalOne : Module.Dual ℂ (smoothCompactSupport (Multiplicative ℤ)) :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : Multiplicative ℤ => ℂ) 1).comp
    (smoothCompactSupport (Multiplicative ℤ)).subtype

/-- The character `n ↦ 2ⁿ` of `ℤ` on `ℂ`. -/
noncomputable def rhoTwo : Representation ℂ (Multiplicative ℤ) ℂ :=
  (Algebra.lmul ℂ ℂ).toMonoidHom.comp
    ((Units.coeHom ℂ).comp (zpowersHom ℂˣ (Units.mk0 2 two_ne_zero)))

/-- `ℤ` written multiplicatively, with the indiscrete topology. -/
def IndiscreteInt : Type := Multiplicative ℤ

instance : Group IndiscreteInt := inferInstanceAs (Group (Multiplicative ℤ))

instance : TopologicalSpace IndiscreteInt := ⊤

/-- The character `n ↦ 2ⁿ` of the indiscrete `ℤ`. -/
noncomputable def rhoTwoInd : Representation ℂ IndiscreteInt ℂ := rhoTwo

/-- The generator `1` of the indiscrete `ℤ`. -/
def oneInd : IndiscreteInt := ofAdd (1 : ℤ)

/-- `ℂˣ` acting on `ℂ` by multiplication. -/
noncomputable def unitsRep : Representation ℂ ℂˣ ℂ :=
  (Algebra.lmul ℂ ℂ).toMonoidHom.comp (Units.coeHom ℂ)

/-- The point mass at the unique point of `1 \ 1`. -/
noncomputable def muPt : Measure (Quotient (QuotientGroup.rightRel (⊥ : Subgroup PUnit))) :=
  Measure.dirac (Quotient.mk _ PUnit.unit)

instance : IsProbabilityMeasure muPt := by unfold muPt; infer_instance

/-- The function `f(0) = 1`, `f(1) = i` on `ℤ/2`. -/
noncomputable def fI : Multiplicative (ZMod 2) → ℂ := fun g => if g = 1 then 1 else Complex.I

/-- Left translation: `((n, 0) · δ_0)(n) = δ_0(-n + n) = 1` for `n = 1`. -/
theorem biRegular_left_delta :
    (biRegular (Multiplicative ℤ) (ofAdd 1, 1) (deltaAt 1) : Multiplicative ℤ → ℂ) (ofAdd 1) =
      1 := by
  show (deltaAt 1 : Multiplicative ℤ → ℂ) ((ofAdd (1 : ℤ))⁻¹ * ofAdd 1 * 1) = 1
  simp [deltaAt]

/-- Right translation: `((0, n) · δ_0)(-n) = δ_0(-n + n) = 1` for `n = 1`. -/
theorem biRegular_right_delta :
    (biRegular (Multiplicative ℤ) (1, ofAdd 1) (deltaAt 1) : Multiplicative ℤ → ℂ)
      (ofAdd 1)⁻¹ = 1 := by
  show (deltaAt 1 : Multiplicative ℤ → ℂ)
    ((1 : Multiplicative ℤ)⁻¹ * (ofAdd (1 : ℤ))⁻¹ * ofAdd 1) = 1
  simp [deltaAt]

/-- `(g, 1) · δ_e = δ_g`: evaluated at `1_{g}` it gives `1` (`g = 1 ∈ ℤ`). -/
theorem distributions_left_delta :
    distributions (Multiplicative ℤ) (ofAdd 1, 1) evalOne (deltaAt (ofAdd 1)) = 1 := by
  show (deltaAt (ofAdd 1) : Multiplicative ℤ → ℂ)
    (((ofAdd (1 : ℤ), (1 : Multiplicative ℤ))⁻¹).1⁻¹ * 1 *
      ((ofAdd (1 : ℤ), (1 : Multiplicative ℤ))⁻¹).2) = 1
  simp [deltaAt]

/-- `(1, g) · δ_e = δ_{g⁻¹}`: evaluated at `1_{g⁻¹}` it gives `1` (`g = 1 ∈ ℤ`). -/
theorem distributions_right_delta :
    distributions (Multiplicative ℤ) (1, ofAdd 1) evalOne (deltaAt (ofAdd 1)⁻¹) = 1 := by
  show (deltaAt (ofAdd 1)⁻¹ : Multiplicative ℤ → ℂ)
    ((((1 : Multiplicative ℤ), ofAdd (1 : ℤ))⁻¹).1⁻¹ * 1 *
      (((1 : Multiplicative ℤ), ofAdd (1 : ℤ))⁻¹).2) = 1
  simp [deltaAt]

/-- Convolution of complex point masses on `S₃`: `(c δ_a) * (d δ_b) = (c d) δ_{ab}`. -/
theorem mconv_dirac_dirac (a b : Equiv.Perm (Fin 3)) (c d : ℂ) :
    ComplexMeasure.mconv (VectorMeasure.dirac a c) (VectorMeasure.dirac b d) =
      VectorMeasure.dirac (a * b) (c * d) := by
  have hprod : (VectorMeasure.dirac a c).prod (VectorMeasure.dirac b d)
      (ContinuousLinearMap.mul ℝ ℂ) = VectorMeasure.dirac (a, b) (c * d) := by
    refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t hs ht => ?_
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;>
      simp [VectorMeasure.dirac_apply_of_mem, VectorMeasure.dirac_apply_of_notMem, hs.prod ht, ha,
        hb]
  unfold ComplexMeasure.mconv
  rw [hprod]
  ext s hs
  rw [VectorMeasure.map_apply _ (measurable_of_countable _) hs]
  by_cases h : a * b ∈ s <;>
    simp [VectorMeasure.dirac_apply_of_mem, VectorMeasure.dirac_apply_of_notMem, h,
      MeasurableSet.of_discrete]

/-- `(δ_{(0 1)} * δ_{(1 2)})({(0 1)(1 2)}) = 1` in `S₃`, where `(0 1)(1 2) ≠ (1 2)(0 1)`. -/
theorem mconv_dirac_swap_apply :
    ComplexMeasure.mconv (VectorMeasure.dirac (Equiv.swap (0 : Fin 3) 1) (1 : ℂ))
      (VectorMeasure.dirac (Equiv.swap 1 2) 1) {Equiv.swap 0 1 * Equiv.swap 1 2} = 1 := by
  rw [mconv_dirac_dirac,
    VectorMeasure.dirac_apply_of_mem MeasurableSet.of_discrete (Set.mem_singleton _), mul_one]

/-- On the trivial group (`μ` a point mass), all of `L¹(η)` is an ample subalgebra. -/
theorem isAmpleSubalgebra_top_punit : IsAmpleSubalgebra (⊥ : Subgroup PUnit) 1 muPt ⊤ :=
  ⟨fun f _ => mem_centralCharL1_punit muPt f, fun _ _ _ _ => trivial, fun _ _ => trivial,
    fun f _ _ hε => ⟨f, trivial, fun _ => 0, fun _ => by simp, by simpa using hε⟩⟩

/-- On the trivial group (`μ` a point mass), the zero subspace is not dense, so not ample. -/
theorem not_isAmpleSubalgebra_bot_punit : ¬ IsAmpleSubalgebra (⊥ : Subgroup PUnit) 1 muPt ⊥ := by
  rintro ⟨-, -, -, hd⟩
  obtain ⟨b, hb, Φ, hΦ, hlt⟩ :=
    hd 1 (mem_centralCharL1_punit muPt 1) (1 / 2) (ENNReal.half_pos one_ne_zero)
  rw [Submodule.mem_bot] at hb
  subst hb
  have hle : ∫⁻ _, (1 : ℝ≥0∞) ∂muPt ≤ ∫⁻ q, Φ q ∂muPt :=
    lintegral_mono fun q => Quotient.inductionOn q fun g => by simpa using hΦ g
  simp only [lintegral_const, measure_univ, mul_one] at hle
  exact absurd ((hle.trans_lt hlt).trans (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top))
    (lt_irrefl 1)

/-- On `ℤ/2` (`μ = 0`), the span of `f = (1, i)` is dense and closed under convolution but not
under `f ↦ f*`, since `f* = (1, -i)`; so it is not ample. -/
theorem not_isAmpleSubalgebra_span_fI :
    ¬ IsAmpleSubalgebra (⊥ : Subgroup (Multiplicative (ZMod 2))) 1 0 (Submodule.span ℂ {fI}) := by
  rintro ⟨-, -, hinv, -⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hinv fI (Submodule.mem_span_singleton_self fI))
  have h1 := congrFun hc 1
  have h2 := congrFun hc (ofAdd 1)
  have hne : (ofAdd (1 : ZMod 2))⁻¹ ≠ 1 := by decide
  have hne' : (ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  simp only [fI, centralCharInvolution, Pi.smul_apply, smul_eq_mul, inv_one, if_true, hne,
    hne', if_false, star_one, mul_one] at h1 h2
  rw [h1, one_mul, Complex.star_def, Complex.conj_I] at h2
  exact Complex.I_ne_zero (by linear_combination h2 / 2)

/-- The character `n ↦ 2ⁿ` of the discrete `ℤ` is smooth and irreducible. -/
theorem isSmoothIrreducible_rhoTwo : Rep.IsSmoothIrreducible (Multiplicative ℤ) (Rep.of rhoTwo) :=
  ⟨fun _ => ⟨⊥, isOpen_discrete _, fun k hk => by
    rw [Subgroup.mem_bot.1 hk, map_one, Module.End.one_apply]⟩,
    isIrreducible_of_isSimpleModule (W := ℂ) rhoTwo⟩

/-- The trivial character of the discrete `ℤ` on `ℂ` is smooth and irreducible. -/
theorem isSmoothIrreducible_trivial :
    Rep.IsSmoothIrreducible (Multiplicative ℤ) (Rep.of (trivial ℂ (Multiplicative ℤ) ℂ)) :=
  ⟨fun _ => ⟨⊤, isOpen_univ, fun _ _ => rfl⟩, isIrreducible_of_isSimpleModule (W := ℂ) _⟩

/-- The trivial representation of the discrete `ℤ` on `ℂ¹ = Fin 1 → ℂ` is smooth and irreducible. -/
theorem isSmoothIrreducible_trivial_fin :
    Rep.IsSmoothIrreducible (Multiplicative ℤ)
      (Rep.of (trivial ℂ (Multiplicative ℤ) (Fin 1 → ℂ))) :=
  have : IsSimpleModule ℂ (Fin 1 → ℂ) := IsSimpleModule.congr (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
  ⟨fun _ => ⟨⊤, isOpen_univ, fun _ _ => rfl⟩, isIrreducible_of_isSimpleModule (W := Fin 1 → ℂ) _⟩

/-- The character `n ↦ 2ⁿ` of `ℤ` with the indiscrete topology is not smooth: the only open
subgroup is `ℤ`, and `1` does not fix `1 ∈ ℂ`. -/
theorem not_isSmoothIrreducible_indiscrete :
    ¬ Rep.IsSmoothIrreducible IndiscreteInt (Rep.of rhoTwoInd) := by
  rintro ⟨hs, -⟩
  obtain ⟨K, hK, hfix⟩ := hs (1 : ℂ)
  have hmem : oneInd ∈ K := by
    rcases (TopologicalSpace.isOpen_top_iff _).1 hK with h | h
    · have h1 := K.one_mem
      rw [← SetLike.mem_coe, h] at h1
      exact h1.elim
    · rw [← SetLike.mem_coe, h]
      trivial
  have h2 := hfix _ hmem
  change rhoTwo (ofAdd 1) (1 : ℂ) = 1 at h2
  simp [rhoTwo] at h2

/-- The trivial representation of `ℤ` on `ℂ²` is smooth but not irreducible (`ℂ × 0` is
invariant). -/
theorem not_isSmoothIrreducible_trivial_prod :
    ¬ Rep.IsSmoothIrreducible (Multiplicative ℤ)
      (Rep.of (trivial ℂ (Multiplicative ℤ) (ℂ × ℂ))) := by
  rintro ⟨-, hirr⟩
  let S : Subrepresentation (trivial ℂ (Multiplicative ℤ) (ℂ × ℂ)) :=
    ⟨LinearMap.ker (LinearMap.snd ℂ ℂ ℂ), fun _ _ hv => hv⟩
  have : IsSimpleOrder (Subrepresentation (trivial ℂ (Multiplicative ℤ) (ℂ × ℂ))) := hirr
  rcases IsSimpleOrder.eq_bot_or_eq_top S with h | h
  · have h10 : ((1 : ℂ), (0 : ℂ)) ∈ S.toSubmodule := by simp [S]
    rw [h] at h10
    have := (Submodule.mem_bot ℂ).1 h10
    simp at this
  · have h01 : ((0 : ℂ), (1 : ℂ)) ∈ S.toSubmodule := by
      rw [h]
      exact Submodule.mem_top
    simp [S] at h01

/-- `Hom_ℤ(χ₂, 1) = 0`: an intertwining map from the character `n ↦ 2ⁿ` to the trivial character
vanishes. -/
theorem intertwiningMap_rhoTwo_trivial_eq_zero
    (φ : IntertwiningMap rhoTwo (trivial ℂ (Multiplicative ℤ) ℂ)) : φ = 0 := by
  have h := IntertwiningMap.isIntertwining _ _ φ (ofAdd 1) 1
  have h2 : rhoTwo (ofAdd 1) 1 = (2 : ℂ) • (1 : ℂ) := by simp [rhoTwo]
  rw [h2, map_smul, trivial_apply, smul_eq_mul] at h
  have h1 : φ 1 = 0 := by linear_combination h
  apply IntertwiningMap.ext
  apply LinearMap.ext_ring
  exact h1

/-- The class of the trivial character of the discrete `ℤ`. -/
noncomputable def classTriv : Rep.SmoothIrreducibleClasses.{0, 0} (Multiplicative ℤ) :=
  Quotient.mk _ ⟨Rep.of (trivial ℂ (Multiplicative ℤ) ℂ), isSmoothIrreducible_trivial⟩

/-- The class of the character `n ↦ 2ⁿ` of the discrete `ℤ`. -/
noncomputable def classTwo : Rep.SmoothIrreducibleClasses.{0, 0} (Multiplicative ℤ) :=
  Quotient.mk _ ⟨Rep.of rhoTwo, isSmoothIrreducible_rhoTwo⟩

/-- The class of the trivial representation on `Fin 1 → ℂ`. -/
noncomputable def classTrivFin : Rep.SmoothIrreducibleClasses.{0, 0} (Multiplicative ℤ) :=
  Quotient.mk _ ⟨Rep.of (trivial ℂ (Multiplicative ℤ) (Fin 1 → ℂ)), isSmoothIrreducible_trivial_fin⟩

/-- The characters `n ↦ 2ⁿ` and `1` of `ℤ` give different classes. -/
theorem classTwo_ne_classTriv : classTwo ≠ classTriv := by
  intro h
  obtain ⟨e⟩ := Quotient.exact h
  let e' : Rep.of rhoTwo ≅ Rep.of (trivial ℂ (Multiplicative ℤ) ℂ) :=
    (Rep.IsSmoothIrreducible (Multiplicative ℤ)).ι.mapIso e
  have h0 : e'.hom.hom 1 = 0 := by
    rw [intertwiningMap_rhoTwo_trivial_eq_zero e'.hom.hom]
    rfl
  have h1 := congrArg (fun f => Rep.Hom.hom f (1 : ℂ)) e'.hom_inv_id
  simp only [Rep.hom_comp, Rep.hom_id, IntertwiningMap.comp_apply, IntertwiningMap.id_apply,
    h0, map_zero] at h1
  exact zero_ne_one h1

/-- Isomorphic representations give the same class: `ℂ` and `Fin 1 → ℂ` with trivial action. -/
theorem classTriv_eq_classTrivFin : classTriv = classTrivFin := by
  let e : (trivial ℂ (Multiplicative ℤ) ℂ).Equiv (trivial ℂ (Multiplicative ℤ) (Fin 1 → ℂ)) :=
    Representation.Equiv.mk (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
      fun _ => LinearMap.ext fun _ => rfl
  exact Quotient.sound (Nonempty.intro
    ((Rep.IsSmoothIrreducible (Multiplicative ℤ)).fullyFaithfulι.preimageIso (Rep.mkIso e)) :
      Nonempty (_ ≅ _))

/-- `m(i) = (π(i) 1, 1) = i` for `ℂˣ` acting on `ℂ` by multiplication. -/
theorem innerMatrixCoeff_units_I :
    unitsRep.innerMatrixCoeff 1 1 (Units.mk0 Complex.I Complex.I_ne_zero) = Complex.I := by
  simp [Representation.innerMatrixCoeff, unitsRep]

/-- Matrix coefficients are linear in the first vector: `(π(g)(c φ₁), φ₂) = c (π(g) φ₁, φ₂)`. -/
theorem innerMatrixCoeff_smul_left {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : Representation ℂ G V) (c : ℂ) (φ₁ φ₂ : V) (g : G) :
    ρ.innerMatrixCoeff (c • φ₁) φ₂ g = c * ρ.innerMatrixCoeff φ₁ φ₂ g := by
  simp [Representation.innerMatrixCoeff, inner_smul_right]

end DistributionSanity
