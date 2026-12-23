import Canon.RepresentationTheory.Smooth.Character
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.PID
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

open MeasureTheory Pointwise TensorProduct

namespace CharacterSanity

section RegularSemisimple

variable {R Γ 𝔤 : Type*} [CommRing R] [Nontrivial R] [Group Γ] [AddCommGroup 𝔤] [Module R 𝔤]
  [Module.Free R 𝔤] [Module.Finite R 𝔤]

/-- If `G` is not a torus (`r ≠ dim 𝔤`), the identity is not regular semisimple. Catches a
discriminant taken from `charpoly(Ad γ)` instead of `charpoly(Ad γ − 1)` (then `γ = 1` passes).
Catalogue: nt-def-regular-semisimple-elements. -/
theorem one_notMem_regularSemisimpleLocus (Ad : Representation R Γ 𝔤) {r : ℕ}
    (hr : r ≠ Module.finrank R 𝔤) : (1 : Γ) ∉ Ad.regularSemisimpleLocus r := by
  intro h
  have h2 : IsUnit ((LinearMap.charpoly (Ad 1 - 1)).coeff r) := h
  rw [map_one, sub_self, LinearMap.charpoly_zero, Polynomial.coeff_X_pow, if_neg hr] at h2
  exact not_isUnit_zero h2

/-- For a torus (trivial adjoint action, `r = dim 𝔤`) every element is regular semisimple: the
decided degenerate case. Catches a wrong coefficient index or a non-unit normalisation.
Catalogue: nt-def-regular-semisimple-elements. -/
theorem regularSemisimpleLocus_eq_univ_of_torus (Ad : Representation R Γ 𝔤)
    (hAd : ∀ γ, Ad γ = 1) : Ad.regularSemisimpleLocus (Module.finrank R 𝔤) = Set.univ := by
  refine Set.eq_univ_of_forall fun γ => ?_
  show IsUnit ((LinearMap.charpoly (Ad γ - 1)).coeff (Module.finrank R 𝔤))
  rw [hAd, sub_self, LinearMap.charpoly_zero, Polynomial.coeff_X_pow, if_pos rfl]
  exact isUnit_one

end RegularSemisimple

/-- An element whose adjoint action is unipotent (`Ad γ − 1` nilpotent) is not regular semisimple
unless `G` is a torus: e.g. a nontrivial unipotent element of `GL₂`, although it is regular.
Catches a locus recording regularity only (`dim ker(Ad γ − 1) = r`), without semisimplicity.
Catalogue: nt-def-regular-semisimple-elements. -/
theorem notMem_regularSemisimpleLocus_of_isNilpotent {K Γ 𝔤 : Type*} [Field K] [Group Γ]
    [AddCommGroup 𝔤] [Module K 𝔤] [FiniteDimensional K 𝔤] (Ad : Representation K Γ 𝔤) {r : ℕ}
    (hr : r < Module.finrank K 𝔤) {γ : Γ} (hγ : IsNilpotent (Ad γ - 1)) :
    γ ∉ Ad.regularSemisimpleLocus r := by
  intro h
  have h2 : IsUnit ((LinearMap.charpoly (Ad γ - 1)).coeff r) := h
  rw [hγ.charpoly_eq_X_pow_finrank, Polynomial.coeff_X_pow, if_neg hr.ne] at h2
  exact not_isUnit_zero h2

section Trace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- On a finite-dimensional space the finite-rank trace is Mathlib's trace. Catches a trace on the
range that is not the trace of the operator (e.g. a wrong restriction).
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem rangeTrace_eq_trace [FiniteDimensional K V] (A : V →ₗ[K] V) :
    A.rangeTrace = LinearMap.trace K V A := by
  rw [LinearMap.rangeTrace, ← LinearMap.trace_restrict_eq_of_forall_mem (LinearMap.range A) A
    (LinearMap.mem_range_self A)]
  rfl

/-- The finite-rank trace of the rank-one operator `w ↦ λ(w) u`, on any space, is `λ(u)`. Catches
Mathlib's `trace K V`, which is `0` on an infinite-dimensional `V`.
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem rangeTrace_smulRight (l : Module.Dual K V) (u : V) : (l.smulRight u).rangeTrace = l u := by
  have hres : (l.smulRight u).rangeRestrict ∘ₗ (LinearMap.range (l.smulRight u)).subtype =
      l u • LinearMap.id := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp w.2
    show l.smulRight u (w : V) = l u • (w : V)
    rw [← hx]
    simp only [LinearMap.smulRight_apply, map_smul, smul_smul, mul_comm]
  rw [LinearMap.rangeTrace, hres]
  by_cases h0 : l u = 0
  · rw [h0, zero_smul, map_zero]
  have hu : u ≠ 0 := fun hu => h0 (by rw [hu, map_zero])
  have hrange : LinearMap.range (l.smulRight u) = K ∙ u := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    · refine (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨(l u)⁻¹ • u, ?_⟩
      rw [LinearMap.smulRight_apply, map_smul, smul_eq_mul, inv_mul_cancel₀ h0, one_smul]
  have hrk : Module.finrank K (LinearMap.range (l.smulRight u)) = 1 := by
    rw [hrange]; exact finrank_span_singleton hu
  have : Module.Finite K (LinearMap.range (l.smulRight u)) :=
    Module.finite_of_finrank_pos (by rw [hrk]; exact Nat.one_pos)
  rw [map_smul, LinearMap.trace_id, hrk, Nat.cast_one, smul_eq_mul, mul_one]

/-- The finite-rank trace of `0` is `0`. Catches a normalisation by a nonzero constant.
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem rangeTrace_zero : (0 : V →ₗ[K] V).rangeTrace = 0 := by
  have h : (0 : V →ₗ[K] V) = (0 : Module.Dual K V).smulRight (0 : V) :=
    LinearMap.ext fun x => by simp
  rw [h, rangeTrace_smulRight, LinearMap.zero_apply]

end Trace

section Convolution

variable {G V : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [AddCommGroup V]
  [Module ℂ V]

omit [TopologicalSpace G] in
/-- `π(0) = 0`. Catches a default value other than `0` or an affine offset.
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem convolutionOperator_zero (μ : Measure G) (ρ : Representation ℂ G V) :
    ρ.convolutionOperator μ (0 : G → ℂ) = 0 := by
  unfold Representation.convolutionOperator
  split_ifs with h
  · refine LinearMap.ext fun v => ?_
    rw [LinearMap.zero_apply, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    rw [h.choose_spec v l]
    simp only [Pi.zero_apply, zero_mul, integral_zero]
  · rfl

omit [TopologicalSpace G] in
/-- `π(f)` is the operator satisfying the weak identity `λ(A v) = ∫ f(g) λ(π(g)v) dμ`, if any.
Catches an integrand against `π(g⁻¹)` or a wrong chosen operator.
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem convolutionOperator_eq {μ : Measure G} {ρ : Representation ℂ G V} {f : G → ℂ}
    {A : V →ₗ[ℂ] V} (hA : ∀ (v : V) (l : Module.Dual ℂ V), l (A v) = ∫ g, f g * l (ρ g v) ∂μ) :
    ρ.convolutionOperator μ f = A := by
  have hex : ∃ B : V →ₗ[ℂ] V, ∀ (v : V) (l : Module.Dual ℂ V),
      l (B v) = ∫ g, f g * l (ρ g v) ∂μ := ⟨A, hA⟩
  unfold Representation.convolutionOperator
  rw [dif_pos hex]
  refine LinearMap.ext fun v => ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub, hex.choose_spec v l, hA v l, sub_self]

omit [TopologicalSpace G] in
/-- For the trivial representation, `π(f) = (∫ f dμ) · id`. Catches a missing or extra factor in
the integrand. Catalogue: nt-def-coefficient-of-a-representation. -/
theorem convolutionOperator_trivial (μ : Measure G) (f : G → ℂ) :
    (Representation.trivial ℂ G V).convolutionOperator μ f = (∫ g, f g ∂μ) • 1 :=
  convolutionOperator_eq fun v l => by simp [integral_mul_const]

omit [TopologicalSpace G] in
/-- For a character `χ` (the twist of the trivial line by `χ`), `π(f) = (∫ f(g) χ(g) dμ) · id`.
Catches `π(g⁻¹)` in place of `π(g)` in `π(f)`, and a twist `π ⊗ χ` that ignores or inverts `χ`.
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem convolutionOperator_character (μ : Measure G) (χ : G →* ℂˣ) (f : G → ℂ) :
    ((Representation.trivial ℂ G ℂ).twist χ).convolutionOperator μ f =
      (∫ g, f g * (χ g : ℂ) ∂μ) • 1 :=
  convolutionOperator_eq fun v l => by
    have hl : ∀ a : ℂ, l (a * v) = a * l v := fun a => by
      rw [← smul_eq_mul, map_smul, smul_eq_mul]
    simp [Representation.twist, hl, ← mul_assoc, integral_mul_const]

/-- The zero function is a coefficient of no irreducible admissible representation. Catches a
definition without the condition `tr π(f) ≠ 0`.
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem not_isCoefficient_zero (μ : Measure G) (π : IrreducibleAdmissibleRep G ℂ) :
    ¬π.IsCoefficient μ 0 := fun h =>
  h.2.1 (by rw [convolutionOperator_zero, rangeTrace_zero])

/-- If `Z_G` is compact, a function that is a coefficient of both `π` and `π₁` forces `π₁ ≅ π`:
coefficients isolate `π`. Catches the compact and noncompact centre cases swapped.
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem IsCoefficient.nonempty_equiv {μ : Measure G} {π π₁ : IrreducibleAdmissibleRep G ℂ}
    {f : G → ℂ} (hc : IsCompact (Subgroup.center G : Set G)) (h : π.IsCoefficient μ f)
    (h₁ : π₁.IsCoefficient μ f) : Nonempty (π₁.ρ.Equiv π.ρ) :=
  (h.2.2 π₁ h₁.2.1).1 hc

omit [MeasurableSpace G] in
/-- Every smooth representation of a compact group is quasicuspidal. Catches a support condition
that is not implied by compactness of `G`.
Catalogue: nt-def-quasicuspidal-representation. -/
theorem isQuasicuspidal_of_compactSpace [CompactSpace G] {ρ : Representation ℂ G V}
    (hρ : ρ.IsSmooth) : ρ.IsQuasicuspidal :=
  ⟨hρ, fun _ _ => ⟨Set.univ, isCompact_univ, fun g _ =>
    ⟨g, Set.mem_univ g, 1, (Subgroup.center G).one_mem, mul_one g⟩⟩⟩

end Convolution

section PositiveCoefficient

/-- Every representation on the line `ℂ` is irreducible.
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem isIrreducible_line {G : Type*} [Group G] (ρ : Representation ℂ G ℂ) :
    ρ.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => by
    have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation ρ) :=
      show (1 : ℂ) ∈ (⊤ : Submodule ℂ ℂ) from Submodule.mem_top
    rw [← h] at h1
    exact one_ne_zero ((Submodule.mem_bot ℂ).1 (show (1 : ℂ) ∈ (⊥ : Submodule ℂ ℂ) from h1))⟩
  eq_bot_or_eq_top W := by
    rcases eq_bot_or_eq_top W.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

variable {G : Type*} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [MeasurableSingletonClass G]

/-- A character `χ` of a discrete group, as the irreducible admissible representation
`(trivial line) ⊗ χ` on `ℂ`.
Catalogue: nt-def-coefficient-of-a-representation. -/
abbrev charLine (χ : G →* ℂˣ) : IrreducibleAdmissibleRep G ℂ where
  V := ℂ
  ρ := Representation.twist (Representation.trivial ℂ G ℂ) χ
  smooth _ := ⟨⊥, isOpen_discrete _, fun k hk => by
    rw [Subgroup.mem_bot.mp hk, map_one, Module.End.one_apply]⟩
  admissible _ _ _ := inferInstance
  irreducible := isIrreducible_line _

omit [Fintype G] [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G]
  [MeasurableSingletonClass G] in
/-- The twist of the trivial line by `χ` acts on `ℂ` by multiplication by `χ(g)`.
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem twist_trivial_apply (χ : G →* ℂˣ) (g : G) (c : ℂ) :
    (Representation.trivial ℂ G ℂ).twist χ g c = (χ g : ℂ) * c :=
  rfl

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- For the counting measure on a finite group, `π(f) = Σ_g f(g) π(g)`.
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem convolutionOperator_count {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (f : G → ℂ) :
    ρ.convolutionOperator Measure.count f = ∑ g, f g • ρ g :=
  convolutionOperator_eq fun v l => by
    rw [integral_fintype Integrable.of_finite, LinearMap.sum_apply, map_sum]
    simp

omit [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G]
  [MeasurableSingletonClass G] in
/-- `π(h) ∘ Σ_g χ(g⁻¹) π(g) = χ(h) · Σ_g χ(g⁻¹) π(g)`: the operator `π(χ̄)` lands in the
`χ`-eigenvectors.
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem apply_sum_char {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (χ : G →* ℂˣ) (h : G) (w : V) :
    ρ h ((∑ g, ((χ g⁻¹ : ℂˣ) : ℂ) • ρ g) w) =
      ((χ h : ℂˣ) : ℂ) • (∑ g, ((χ g⁻¹ : ℂˣ) : ℂ) • ρ g) w := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum,
    smul_smul]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  simp only [Equiv.coe_mulLeft, map_mul, Module.End.mul_apply]
  congr 1
  rw [mul_inv_rev, map_mul, Units.val_mul, ← mul_assoc, mul_comm _ ((χ g⁻¹ : ℂˣ) : ℂ),
    mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, mul_one]

/-- On a finite discrete group with counting measure, `χ̄ = χ(·⁻¹)` is a coefficient of the
character `χ`: `tr χ(χ̄) = |G| ≠ 0`, and every irreducible `π₁` with `tr π₁(χ̄) ≠ 0` is `≅ χ`
(`π₁(χ̄)` projects onto the `χ`-eigenvectors). A proved positive instance; it exercises the
exclusion clause on every `π₁ ≇ χ`. Catches a definition admitting no function at all.
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem isCoefficient_charLine (χ : G →* ℂˣ) :
    (charLine χ).IsCoefficient Measure.count (fun g => ((χ g⁻¹ : ℂˣ) : ℂ)) := by
  have hc : IsCompact (Subgroup.center G : Set G) := (Set.toFinite _).isCompact
  refine ⟨⟨IsLocallyConstant.of_discrete _, HasCompactSupport.of_compactSpace _⟩, ?_,
    fun π₁ h₁ => ⟨fun _ => ?_, fun hnc => (hnc hc).elim⟩⟩
  · have hsum : (∑ g, ((χ g⁻¹ : ℂˣ) : ℂ) • (charLine χ).ρ g) =
        (Fintype.card G : ℂ) • (1 : ℂ →ₗ[ℂ] ℂ) := by
      refine LinearMap.ext fun c => ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.one_apply,
        twist_trivial_apply, smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel,
        map_one, Units.val_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [convolutionOperator_count, hsum, rangeTrace_eq_trace, map_smul, LinearMap.trace_one,
      Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero
  · rw [convolutionOperator_count] at h₁
    set P := ∑ g, ((χ g⁻¹ : ℂˣ) : ℂ) • π₁.ρ g
    obtain ⟨w, hw⟩ : ∃ w, P w ≠ 0 := by
      by_contra! h
      exact h₁ (by rw [show P = 0 from LinearMap.ext h, rangeTrace_zero])
    let T : Representation.IntertwiningMap (charLine χ).ρ π₁.ρ :=
      ⟨LinearMap.toSpanSingleton ℂ π₁.V (P w), fun g => LinearMap.ext fun c => by
        simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul]
        rw [apply_sum_char, smul_smul, twist_trivial_apply, mul_comm]⟩
    have := π₁.irreducible
    have := (charLine χ).irreducible
    have hT : T ≠ 0 := fun h => hw (by
      simpa [T] using congrArg (fun S : Representation.IntertwiningMap _ _ => S 1) h)
    exact ⟨(T.ofBijective
      ((Representation.IsIrreducible.bijective_or_eq_zero T).resolve_right hT)).symm⟩

end PositiveCoefficient

section NoncompactCentre

/-- The discrete σ-algebra on `ℤ`. -/
local instance : MeasurableSpace (Multiplicative ℤ) := ⊤

/-- Points of `ℤ` are measurable. -/
local instance : MeasurableSingletonClass (Multiplicative ℤ) := ⟨fun _ => trivial⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The trivial representation of a discrete group on the line `ℂ`.
Catalogue: nt-def-coefficient-of-a-representation. -/
abbrev trivialLine : IrreducibleAdmissibleRep G ℂ where
  V := ℂ
  ρ := Representation.trivial ℂ G ℂ
  smooth _ := ⟨⊥, isOpen_discrete _, fun _ _ => rfl⟩
  admissible _ _ _ := inferInstance
  irreducible := isIrreducible_line _

/-- An irreducible admissible representation of a discrete group is finite-dimensional, since
`{1}` is compact open.
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem finiteDimensional_of_discrete (π : IrreducibleAdmissibleRep G ℂ) :
    FiniteDimensional ℂ π.V := by
  have h := π.admissible ⊥ (by rw [Subgroup.coe_bot]; exact isCompact_singleton)
    (isOpen_discrete _)
  have htop : Representation.invariants (π.ρ.comp (⊥ : Subgroup G).subtype) = ⊤ := by
    refine eq_top_iff.2 fun w _ => (Representation.mem_invariants _ w).2 fun ⟨g, hg⟩ => ?_
    rw [Subgroup.mem_bot] at hg
    subst hg
    simp
  rw [htop] at h
  exact Module.Finite.equiv Submodule.topEquiv

/-- On the discrete group `ℤ` (non-compact centre `ℤ`), with `μ = δ₁`, the indicator of `{1}` is a
coefficient of the trivial character: `π₁(1_{1}) = id` for every `π₁`, and every irreducible
admissible `π₁` is `1 ⊗ χ` for the character `χ` through which `1 ∈ ℤ` acts on an eigenline.
A proved positive instance of the non-compact-centre clause. Catches a twist that ignores `χ`,
and the compact / noncompact centre cases swapped.
Catalogue: nt-def-coefficient-of-a-representation. -/
theorem isCoefficient_trivialLine_int :
    (trivialLine : IrreducibleAdmissibleRep (Multiplicative ℤ) ℂ).IsCoefficient
      (Measure.dirac 1) (Pi.single 1 1) := by
  have hop : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (Multiplicative ℤ) V),
      ρ.convolutionOperator (Measure.dirac 1) (Pi.single 1 1) = 1 := fun V _ _ ρ =>
    convolutionOperator_eq fun v l => by simp [integral_dirac]
  have hnc : ¬IsCompact (Subgroup.center (Multiplicative ℤ) : Set (Multiplicative ℤ)) := by
    rw [Subgroup.center_eq_top, Subgroup.coe_top, isCompact_iff_finite]
    exact Set.infinite_univ
  refine ⟨⟨IsLocallyConstant.of_discrete _, HasCompactSupport.intro isCompact_singleton
    fun x hx => Pi.single_eq_of_ne hx _⟩, ?_, fun π₁ _ => ⟨fun hc => (hnc hc).elim, fun _ => ?_⟩⟩
  · rw [hop, rangeTrace_eq_trace, LinearMap.trace_one, Module.finrank_self, Nat.cast_one]
    exact one_ne_zero
  have := finiteDimensional_of_discrete π₁
  have := π₁.irreducible
  have : Nontrivial π₁.V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    obtain ⟨a, b, hab⟩ := (inferInstance : π₁.ρ.IsIrreducible).exists_pair_ne
    exact hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (π₁.ρ (Multiplicative.ofAdd 1))
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hAv := hv.apply_eq_smul
  have ha0 : a ≠ 0 := fun h0 => hv.2 (by
    have := congrArg (π₁.ρ (Multiplicative.ofAdd (-1))) hAv
    rwa [← Module.End.mul_apply, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one,
      Module.End.one_apply, h0, zero_smul, map_zero] at this)
  let χ : Multiplicative ℤ →* ℂˣ := zpowersHom ℂˣ (Units.mk0 a ha0)
  let S : Subgroup (Multiplicative ℤ) :=
    { carrier := {g | π₁.ρ g v = ((χ g : ℂˣ) : ℂ) • v}
      mul_mem' := fun {g h} hg hh => by
        simp only [Set.mem_ofPred_eq] at hg hh ⊢
        rw [map_mul, Module.End.mul_apply, hh, map_smul, hg, smul_smul, map_mul, Units.val_mul,
          mul_comm]
      one_mem' := by simp
      inv_mem' := fun {g} hg => by
        simp only [Set.mem_ofPred_eq] at hg ⊢
        have h1 := congrArg (π₁.ρ g⁻¹) hg
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
          map_smul] at h1
        rw [map_inv χ, Units.val_inv_eq_inv_val]
        conv_rhs => rw [h1]
        rw [smul_smul, inv_mul_cancel₀ (χ g).ne_zero, one_smul] }
  have hS : ∀ g, g ∈ S := fun g => by
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ S := by
      show π₁.ρ _ v = _
      rw [hAv]
      simp [χ]
    have := S.zpow_mem h1 (Multiplicative.toAdd g)
    rwa [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd] at this
  let T : Representation.IntertwiningMap ((Representation.trivial ℂ _ ℂ).twist χ) π₁.ρ :=
    ⟨LinearMap.toSpanSingleton ℂ π₁.V v, fun g => LinearMap.ext fun c => by
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul]
      rw [hS g, twist_trivial_apply, smul_smul, mul_comm]⟩
  have := isIrreducible_line ((Representation.trivial ℂ (Multiplicative ℤ) ℂ).twist χ)
  have hT : T ≠ 0 := fun h => hv.2 (by
    simpa [T] using congrArg (fun S : Representation.IntertwiningMap _ _ => S 1) h)
  exact ⟨χ, ⟨(T.ofBijective
    ((Representation.IsIrreducible.bijective_or_eq_zero T).resolve_right hT)).symm⟩⟩

end NoncompactCentre

/-- Every smooth representation of a commutative (possibly noncompact, e.g. discrete `ℤ`) group is
quasicuspidal: since `Z_G = G` there, the support condition modulo the centre holds trivially.
This rules out a definition that drops "modulo `Z_G`" (compact support on the nose).
Catalogue: nt-def-quasicuspidal-representation. -/
theorem isQuasicuspidal_of_commGroup {G V : Type*} [CommGroup G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} (hρ : ρ.IsSmooth) :
    ρ.IsQuasicuspidal :=
  ⟨hρ, fun _ _ => ⟨{1}, isCompact_singleton, fun g _ =>
    ⟨1, Set.mem_singleton 1, g, Subgroup.mem_center_iff.mpr fun h => mul_comm h g, one_mul g⟩⟩⟩

section Dihedral

/-- The discrete topology on the infinite dihedral group. -/
local instance : TopologicalSpace (DihedralGroup 0) := ⊥

/-- The topology on the infinite dihedral group is discrete. -/
local instance : DiscreteTopology (DihedralGroup 0) := ⟨rfl⟩

/-- The infinite dihedral group has trivial centre.
Catalogue: nt-def-quasicuspidal-representation. -/
theorem center_dihedralGroup_zero : Subgroup.center (DihedralGroup 0) = ⊥ := by
  refine eq_bot_iff.mpr fun z hz => ?_
  rw [Subgroup.mem_center_iff] at hz
  rw [Subgroup.mem_bot]
  rcases z with i | i
  · have h := hz (DihedralGroup.sr 0)
    rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq] at h
    have key : ∀ j : ℤ, (0 : ℤ) + j = 0 - j → j = 0 := fun j hj => by omega
    rw [DihedralGroup.one_def, DihedralGroup.r.injEq]
    exact key i h
  · have h := hz (DihedralGroup.r 1)
    rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq] at h
    have key : ∀ j : ℤ, j - 1 = j + 1 → False := fun j hj => by omega
    exact (key i h).elim

/-- The trivial one-dimensional representation of the infinite (discrete) dihedral group is not
quasicuspidal: its matrix coefficient `1` is not compactly supported modulo the trivial centre.
Catches a condition imposed on some matrix coefficient only (`∃` for `∀`), or none.
Catalogue: nt-def-quasicuspidal-representation. -/
theorem not_isQuasicuspidal_trivial_dihedralGroup :
    ¬(Representation.trivial ℂ (DihedralGroup 0) ℂ).IsQuasicuspidal := by
  rintro ⟨-, h⟩
  have hl : (LinearMap.id : Module.Dual ℂ ℂ) ∈
      (Representation.trivial ℂ (DihedralGroup 0) ℂ).dual.smoothVectors :=
    ⟨⊤, isOpen_univ, fun g _ => by
      refine LinearMap.ext_ring ?_
      simp [Representation.dual_apply, Module.Dual.transpose_apply]⟩
  obtain ⟨C, hC, hsupp⟩ := h 1 ⟨_, hl⟩
  apply Set.infinite_univ (α := DihedralGroup 0)
  refine hC.finite_of_discrete.subset fun g _ => ?_
  have hg : g ∈ Function.support fun g => (LinearMap.id : Module.Dual ℂ ℂ)
      (Representation.trivial ℂ (DihedralGroup 0) ℂ g 1) := by
    simp
  obtain ⟨c, hc, z, hz, rfl⟩ := hsupp hg
  rw [SetLike.mem_coe, center_dihedralGroup_zero, Subgroup.mem_bot] at hz
  subst hz
  simpa using hc

end Dihedral

section EndSmooth

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- `α` is `G × G`-equivariant: `α(π^∨(g₁)λ ⊗ π(g₂)v) = σ(g₁, g₂) α(λ ⊗ v)`. Catches a
right action and the two factors of `G × G` swapped in `σ`.
Catalogue: nt-con-the-g-f-g-f-representation-on-smooth-endomorphisms-and-its-i. -/
theorem dualTensorEnd_equivariant [ContinuousMul G] (g : G × G) (l : ρ.dual.smoothVectors)
    (v : V) : ρ.dualTensorEnd (ρ.contragredient g.1 l ⊗ₜ ρ g.2 v) =
      ρ.endRep g (ρ.dualTensorEnd (l ⊗ₜ v)) := by
  have hc : ((ρ.contragredient g.1 l : ρ.dual.smoothVectors) : Module.Dual k V) =
      ρ.dual g.1 l := rfl
  refine LinearMap.ext fun w => ?_
  simp only [Representation.dualTensorEnd, Representation.endRep, Representation.linHom_apply,
    LinearMap.comp_apply, TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
    dualTensorHom_apply, hc, Representation.dual_apply, Module.Dual.transpose_apply,
    MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_inv,
    map_smul]

/-- `α(λ ⊗ v)` is a smooth endomorphism (fixed by `K × K` for an open `K`) when `v` is smooth.
Catches a `σ` that does not fix `α(λ ⊗ v)` on a small open subgroup.
Catalogue: nt-con-the-g-f-g-f-representation-on-smooth-endomorphisms-and-its-i. -/
theorem dualTensorEnd_mem_smoothVectors (l : ρ.dual.smoothVectors) {v : V}
    (hv : v ∈ ρ.smoothVectors) : ρ.dualTensorEnd (l ⊗ₜ v) ∈ ρ.endRep.smoothVectors := by
  obtain ⟨K₁, hK₁, h₁⟩ := l.2
  obtain ⟨K₂, hK₂, h₂⟩ := hv
  refine ⟨(K₁ ⊓ K₂).prod (K₁ ⊓ K₂), ?_, fun g hg => ?_⟩
  · rw [Subgroup.coe_prod, Subgroup.coe_inf]
    exact (hK₁.inter hK₂).prod (hK₁.inter hK₂)
  obtain ⟨hg₁, hg₂⟩ := Subgroup.mem_prod.mp hg
  have e₁ : ∀ w, (l : Module.Dual k V) (ρ g.1⁻¹ w) = (l : Module.Dual k V) w := fun w => by
    have := LinearMap.congr_fun (h₁ g.1 (Subgroup.mem_inf.mp hg₁).1) w
    simpa only [Representation.dual_apply, Module.Dual.transpose_apply,
      LinearMap.comp_apply] using this
  refine LinearMap.ext fun w => ?_
  simp only [Representation.dualTensorEnd, Representation.endRep, Representation.linHom_apply,
    LinearMap.comp_apply, TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
    dualTensorHom_apply, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst,
    MonoidHom.coe_snd, Prod.fst_inv, map_smul, e₁, h₂ g.2 (Subgroup.mem_inf.mp hg₂).2]

/-- `β(α(λ ⊗ v))(g) = ⟨π(g)v, λ⟩`: `β` sends the rank-one endomorphism `α(λ ⊗ v)` to the usual
matrix coefficient (on any, possibly infinite-dimensional, `V`). Catches `π(g⁻¹)` in `β`, a
sign in `α`, and Mathlib's `trace K V` (zero on infinite-dimensional `V`).
Catalogue: nt-con-matrix-coefficient-map-from-smooth-endomorphisms-to-smooth-f. -/
theorem matrixCoeffMap_dualTensorEnd (l : ρ.dual.smoothVectors) (v : V) (g : G) :
    ρ.matrixCoeffMap (ρ.dualTensorEnd (l ⊗ₜ v)) g = (l : Module.Dual k V) (ρ g v) := by
  have h : ρ g ∘ₗ ρ.dualTensorEnd (l ⊗ₜ v) = (l : Module.Dual k V).smulRight (ρ g v) := by
    refine LinearMap.ext fun w => ?_
    simp only [Representation.dualTensorEnd, LinearMap.comp_apply, TensorProduct.map_tmul,
      Submodule.coe_subtype, LinearMap.id_apply, dualTensorHom_apply, map_smul,
      LinearMap.smulRight_apply]
  rw [Representation.matrixCoeffMap, h, rangeTrace_smulRight]

omit [TopologicalSpace G] in
/-- `β` is equivariant on a finite-dimensional `V`: `β(σ(g₁, g₂)φ)(h) = β(φ)(g₁⁻¹ h g₂)`. Catches
`π(g⁻¹)` in `β` and the two factors of `G × G` swapped in `σ`.
Catalogue: nt-con-matrix-coefficient-map-from-smooth-endomorphisms-to-smooth-f. -/
theorem matrixCoeffMap_endRep [FiniteDimensional k V] (g : G × G) (φ : V →ₗ[k] V) (h : G) :
    ρ.matrixCoeffMap (ρ.endRep g φ) h = ρ.matrixCoeffMap φ (g.1⁻¹ * h * g.2) := by
  rw [Representation.matrixCoeffMap, Representation.matrixCoeffMap, rangeTrace_eq_trace,
    rangeTrace_eq_trace, Representation.endRep, Representation.linHom_apply]
  simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
    Prod.fst_inv, map_mul, ← Module.End.mul_eq_comp, mul_assoc]
  rw [← mul_assoc (ρ h), ← mul_assoc (ρ h), ← mul_assoc (ρ h * ρ g.2), LinearMap.trace_mul_comm]

end EndSmooth

section Supercuspidal

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- For anisotropic `G` (no proper `F`-parabolics, `𝒩 = ∅`) every `f ∈ C_c^∞` is supercuspidal:
the decided degenerate case. Catches a condition that does not reduce to `C_c^∞` when `𝒩 = ∅`.
Catalogue: nt-def-supercuspidal-function. -/
theorem isSupercuspidalFunction_empty (μ : ∀ N : Subgroup G, Measure N) (f : G → ℂ) :
    IsSupercuspidalFunction ∅ μ f ↔ f ∈ smoothCompactSupport G :=
  ⟨fun h => h.1, fun h => ⟨h, fun N hN => absurd hN (Set.notMem_empty N)⟩⟩

/-- The condition is imposed at every point `g, h`: for the trivial subgroup (Haar measure `δ₁`) it
forces `f = 0`. Catches an integral over `N` alone (translates `g, h` dropped).
Catalogue: nt-def-supercuspidal-function. -/
theorem IsSupercuspidalFunction.eq_zero_of_bot_mem [MeasurableSingletonClass G]
    {𝒩 : Set (Subgroup G)} {μ : ∀ N : Subgroup G, Measure N} {f : G → ℂ}
    (h : IsSupercuspidalFunction 𝒩 μ f) (hbot : ⊥ ∈ 𝒩)
    (hμ : μ ⊥ = Measure.dirac (1 : (⊥ : Subgroup G))) : f = 0 := by
  funext x
  have hx := h.2 ⊥ hbot x 1
  rw [hμ, integral_dirac] at hx
  simpa only [OneMemClass.coe_one, mul_one, Pi.zero_apply] using hx

end Supercuspidal

end CharacterSanity
