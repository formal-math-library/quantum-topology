import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.OpenSubgroup

open Pointwise

universe u v

variable {G : Type u} [Group G] {Ω : Type v}

section Smooth

variable [TopologicalSpace G] [CommRing Ω]

/-- On an infinite discrete group the constant function `1` is not in `C_c^∞(G)`: catches a
definition that drops compact support.
Catalogue: nt-def-hecke-algebra-space-of-smooth-compactly-supported-functions. -/
theorem one_not_mem_compactlySupportedSmooth [Nontrivial Ω] [DiscreteTopology G] [Infinite G] :
    (1 : G → Ω) ∉ compactlySupportedSmooth G Ω := by
  rintro ⟨hc, -⟩
  have hs : tsupport (1 : G → Ω) = Set.univ := by simp [tsupport, Function.support_one]
  rw [HasCompactSupport, hs] at hc
  exact Set.infinite_univ hc.finite_of_discrete

/-- On a nontrivial group with the indiscrete topology (every function is compactly supported,
the only open subgroup is `G`) the indicator of `{1}` is not smooth: catches a definition that
drops the smoothness condition.
Catalogue: nt-def-hecke-algebra-space-of-smooth-compactly-supported-functions. -/
theorem indicator_one_not_mem_compactlySupportedSmooth_of_indiscrete [Nontrivial Ω]
    [Nontrivial G] (ht : ‹TopologicalSpace G› = ⊤) :
    ({1} : Set G).indicator (1 : G → Ω) ∉ compactlySupportedSmooth G Ω := by
  rintro ⟨-, K, hK, hf⟩
  subst ht
  rcases (TopologicalSpace.isOpen_top_iff _).1 hK with h | h
  · exact (Set.eq_empty_iff_forall_notMem.1 h) 1 K.one_mem
  · obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have := hf 1 g (by rw [← SetLike.mem_coe, h]; trivial)
    rw [one_mul, Set.indicator_of_notMem (by simpa using hg),
      Set.indicator_of_mem (Set.mem_singleton 1)] at this
    exact zero_ne_one (this.trans (Pi.one_apply 1))

/-- The indicator `1_K` of a compact open subgroup lies in `C_c^∞(G)`.
Catalogue: nt-def-hecke-algebra-space-of-smooth-compactly-supported-functions. -/
theorem indicator_mem_compactlySupportedSmooth [IsTopologicalGroup G] (K : Subgroup G)
    (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) :
    (K : Set G).indicator (1 : G → Ω) ∈ compactlySupportedSmooth G Ω :=
  ⟨HasCompactSupport.intro' hc (K.isClosed_of_isOpen ho) fun _ hx => Set.indicator_of_notMem hx _,
    K, ho, fun g k hk => by
      by_cases hg : g ∈ K
      · rw [Set.indicator_of_mem (show g * k ∈ (K : Set G) from K.mul_mem hg hk),
          Set.indicator_of_mem (show g ∈ (K : Set G) from hg)]
        rfl
      · rw [Set.indicator_of_notMem (show g * k ∉ (K : Set G) from fun h =>
          hg (by simpa using K.mul_mem h (K.inv_mem hk))),
          Set.indicator_of_notMem (show g ∉ (K : Set G) from hg)]⟩

end Smooth

section Spherical

variable [CommRing Ω]

/-- `1_K` is a left unit for convolution on left-`K`-invariant functions: checks the
normalisation `vol(K) = 1` (a counting-measure sum over `G` would give `|K| f`).
Catalogue: nt-def-spherical-hecke-algebra. -/
theorem sphericalConvolution_indicator_left (K : Subgroup G) (f : G → Ω)
    (hf : ∀ k ∈ K, ∀ g, f (k * g) = f g) :
    K.sphericalConvolution ((K : Set G).indicator 1) f = f := by
  funext x
  unfold Subgroup.sphericalConvolution
  rw [finsum_eq_single _ (QuotientGroup.mk 1 : G ⧸ K)]
  · obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K (1 : G)
    have hmem : (QuotientGroup.mk 1 : G ⧸ K).out ∈ K := by rw [hh, one_mul]; exact h.2
    rw [Set.indicator_of_mem (show _ ∈ (K : Set G) from hmem), Pi.one_apply, one_mul,
      hf _ (K.inv_mem hmem)]
  · intro y hy
    have hy' : y.out ∉ (K : Set G) := fun hmem => hy (by
      rw [← QuotientGroup.out_eq' y, QuotientGroup.eq, mul_one]; exact K.inv_mem hmem)
    rw [Set.indicator_of_notMem hy', zero_mul]

/-- For `K = 1` convolution is that of the group algebra, `δ_a * δ_b = δ_{ab}`: catches the
opposite order `Σ g(y) f(y⁻¹ x)` (which gives `δ_{ba}`) and a wrong translation `f(y) g(x y⁻¹)`.
Catalogue: nt-def-spherical-hecke-algebra. -/
theorem sphericalConvolution_bot_indicator_singleton (a b : G) :
    (⊥ : Subgroup G).sphericalConvolution (({a} : Set G).indicator (1 : G → Ω))
      (({b} : Set G).indicator 1) = ({a * b} : Set G).indicator 1 := by
  funext x
  have hout : ∀ y : G ⧸ (⊥ : Subgroup G), y.out = a ↔ y = QuotientGroup.mk a := fun y =>
    ⟨fun h => by rw [← QuotientGroup.out_eq' y, h], fun h => by
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (⊥ : Subgroup G) a
      rw [h, hk, Subgroup.mem_bot.mp k.2, mul_one]⟩
  unfold Subgroup.sphericalConvolution
  rw [finsum_eq_single _ (QuotientGroup.mk a : G ⧸ (⊥ : Subgroup G))]
  · rw [(hout _).2 rfl]
    by_cases hx : x = a * b
    · subst hx
      simp
    · have hb : a⁻¹ * x ≠ b := fun h => hx (by rw [← h, mul_inv_cancel_left])
      simp [hx, hb]
  · intro y hy
    have : y.out ∉ ({a} : Set G) := fun h => hy ((hout y).1 h)
    rw [Set.indicator_of_notMem this, zero_mul]

/-- If `k ∈ K` and `g⁻¹ k g ∉ K`, the indicator of the left coset `gK` (right- but not
left-`K`-invariant) is not spherical: catches a definition requiring only right invariance.
Catalogue: nt-def-spherical-hecke-algebra. -/
theorem leftCoset_indicator_not_mem_sphericalHeckeAlgebra [TopologicalSpace G] [Nontrivial Ω]
    (K : Subgroup G)
    {g k : G} (hk : k ∈ K) (hkg : g⁻¹ * (k * g) ∉ K) :
    (g • (K : Set G)).indicator (1 : G → Ω) ∉ K.sphericalHeckeAlgebra Ω := by
  rintro ⟨-, hl, -⟩
  have h := hl k hk g
  rw [Set.indicator_of_notMem (by rw [mem_leftCoset_iff]; exact hkg),
    Set.indicator_of_mem (by rw [mem_leftCoset_iff, inv_mul_cancel]; exact K.one_mem)] at h
  exact zero_ne_one (h.trans (Pi.one_apply g))

end Spherical

section Groth

variable [Field Ω]

/-- A representation on the line `Ω` is irreducible. -/
theorem isIrreducible_of_self (ρ : Representation Ω G Ω) : ρ.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => by
    have h1 : (1 : Ω) ∈ (⊤ : Subrepresentation ρ) :=
      show (1 : Ω) ∈ (⊤ : Submodule Ω Ω) from Submodule.mem_top
    rw [← h] at h1
    exact one_ne_zero ((Submodule.mem_bot Ω).1 (show (1 : Ω) ∈ (⊥ : Submodule Ω Ω) from h1))⟩
  eq_bot_or_eq_top W := by
    rcases eq_bot_or_eq_top W.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-- The line `Ω` with `G` acting through a character `χ`. -/
def lineCharRep (χ : G →* Ωˣ) : Representation Ω G Ω where
  toFun g := (χ g : Ω) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_comm]

theorem lineCharRep_apply (χ : G →* Ωˣ) (g : G) (w : Ω) : lineCharRep χ g w = χ g * w := rfl

variable [TopologicalSpace G]

/-- Every vector is fixed by the trivial subgroup. -/
theorem IrreducibleAdmissibleRep.invariants_bot_eq_top (π : IrreducibleAdmissibleRep G Ω) :
    Representation.invariants (π.ρ.comp (⊥ : Subgroup G).subtype) = ⊤ := by
  refine eq_top_iff.2 fun w _ => (Representation.mem_invariants _ w).2 fun ⟨g, hg⟩ => ?_
  rw [Subgroup.mem_bot] at hg
  subst hg
  simp

/-- A character of a discrete group as an irreducible admissible representation. -/
def charIrrep [DiscreteTopology G] (χ : G →* Ωˣ) : IrreducibleAdmissibleRep G Ω where
  V := Ω
  ρ := lineCharRep χ
  smooth _ := ⟨⊥, isOpen_discrete _, fun k hk => by simp [Subgroup.mem_bot.mp hk, lineCharRep]⟩
  admissible _ _ _ := inferInstance
  irreducible := isIrreducible_of_self _

/-- The trivial character of the discrete group `ℤ` over `ℚ` is an irreducible admissible
representation (degenerate: every `ρ g` is the identity, and `ℚ` is not algebraically closed).
Catalogue: nt-def-grothendieck-group-of-admissible-representations. -/
def trivialIrrepIntRat : IrreducibleAdmissibleRep (Multiplicative ℤ) ℚ := charIrrep 1

/-- The character `n ↦ 2ⁿ` of the discrete group `ℤ` over `ℂ` (algebraically closed of
characteristic `0`) is an irreducible admissible representation with non-identity action.
Catalogue: nt-def-grothendieck-group-of-admissible-representations. -/
noncomputable def charTwoPowIrrep : IrreducibleAdmissibleRep (Multiplicative ℤ) ℂ :=
  charIrrep (zpowersHom ℂˣ (Units.mk0 2 two_ne_zero))

/-- For a discrete group (where `{1}` is compact open) every irreducible admissible
representation is finite-dimensional: catches a definition that drops admissibility.
Catalogue: nt-def-grothendieck-group-of-admissible-representations. -/
theorem IrreducibleAdmissibleRep.finiteDimensional_of_discrete [DiscreteTopology G]
    (π : IrreducibleAdmissibleRep G Ω) : FiniteDimensional Ω π.V := by
  have h := π.admissible ⊥ (by rw [Subgroup.coe_bot]; exact isCompact_singleton)
    (isOpen_discrete _)
  rw [π.invariants_bot_eq_top] at h
  exact Module.Finite.equiv (Submodule.topEquiv)

/-- Distinct characters of a discrete group give non-isomorphic irreducible admissible
representations, so `Irr(G)` separates them: catches an isomorphism relation that forgets
`G`-equivariance (any two lines are linearly isomorphic).
Catalogue: nt-def-grothendieck-group-of-admissible-representations. -/
theorem charIrrep_injective [DiscreteTopology G] :
    Function.Injective fun χ : G →* Ωˣ => (Quotient.mk _ (charIrrep χ) : AdmissibleIrr G Ω) := by
  intro χ χ' h
  obtain ⟨e⟩ := Quotient.exact (s := IrreducibleAdmissibleRep.isoSetoid G Ω) h
  have e' : (lineCharRep χ).Equiv (lineCharRep χ') := e
  ext g
  have h1 := Representation.IntertwiningMap.isIntertwining _ _ e'.toIntertwiningMap g 1
  have he : e'.toIntertwiningMap 1 ≠ 0 := fun h0 => one_ne_zero
    (e'.toLinearEquiv.injective ((show e'.toLinearEquiv 1 = 0 from h0).trans (map_zero _).symm))
  rw [lineCharRep_apply, lineCharRep_apply, mul_one] at h1
  have h2 : e'.toIntertwiningMap (χ g : Ω) = (χ g : Ω) * e'.toIntertwiningMap 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  exact mul_right_cancel₀ he (h2.symm.trans h1)

/-- On a discrete group with infinitely many `Ω`-valued characters, the sum of all irreducible
admissible representations with multiplicity one is not locally finite (each has nonzero
`{1}`-fixed vectors), so it is not in `Groth(G)`: catches dropping local finiteness.
Catalogue: nt-def-grothendieck-group-of-admissible-representations. -/
theorem one_not_mem_admissibleGroth [DiscreteTopology G] [Infinite (G →* Ωˣ)] :
    (fun _ => 1) ∉ AdmissibleGroth G Ω := by
  intro h
  have hfin := h ⊥ (by rw [Subgroup.coe_bot]; exact isCompact_singleton) (isOpen_discrete _)
  refine (Set.infinite_range_of_injective (charIrrep_injective (G := G) (Ω := Ω))).mono ?_ hfin
  rintro _ ⟨χ, rfl⟩
  refine ⟨one_ne_zero, charIrrep χ, rfl, ?_⟩
  have : Nontrivial (charIrrep χ).V := inferInstanceAs (Nontrivial Ω)
  rw [IrreducibleAdmissibleRep.invariants_bot_eq_top]
  exact top_ne_bot

end Groth

section Acceptable

variable {L E : Type*} [Field L] [Field E] [IsAlgClosed E] [Algebra L E]
  (v : AddValuation E (WithTop ℚ))

omit [IsAlgClosed E] in
/-- The only eigenvalue of `-μ` on the line is `-μ`. -/
theorem eq_of_mem_aroots_charpoly_neg (μ : L) {e : E}
    (he : e ∈ (LinearMap.charpoly ((0 : Module.End L L) - μ • 1)).aroots E) :
    e = -algebraMap L E μ := by
  rw [LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, Module.finrank_self, pow_one] at he
  obtain ⟨-, h⟩ := Polynomial.mem_aroots'.1 he
  simp at h
  linear_combination h

omit [IsAlgClosed E] in
/-- `-μ` is an eigenvalue of `-μ` on the line. -/
theorem neg_mem_aroots_charpoly (μ : L) :
    -algebraMap L E μ ∈ (LinearMap.charpoly ((0 : Module.End L L) - μ • 1)).aroots E := by
  rw [Polynomial.mem_aroots']
  refine ⟨((LinearMap.charpoly_monic _).map _).ne_zero, ?_⟩
  rw [LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, Module.finrank_self, pow_one]
  simp

/-- Two isoclinic lines of slopes `1 > 0` on which `δ` acts by `-a` and `-b`: `δ` is
`ν_b`-acceptable iff `v(a) < v(b)`. Catches the reversed inequality and the reversed slope order.
Catalogue: nt-def-acceptable-function-and-b-acceptable-element. -/
theorem isNuAcceptable_two_lines_iff (a b : L) :
    IsNuAcceptable v ![(1 : ℚ), 0] (N := fun _ => L)
      (fun i => (0 : Module.End L L) - (![a, b] i) • 1) ↔
      v (algebraMap L E a) < v (algebraMap L E b) := by
  constructor
  · intro h
    have := h 0 1 (by simp) _ (neg_mem_aroots_charpoly a) _ (neg_mem_aroots_charpoly b)
    simpa [AddValuation.map_neg] using this
  · intro hab i j hij e he e' he'
    fin_cases i <;> fin_cases j <;> norm_num at hij
    rw [eq_of_mem_aroots_charpoly_neg a he, eq_of_mem_aroots_charpoly_neg b he',
      AddValuation.map_neg, AddValuation.map_neg]
    exact hab

/-- With a single slope every element is acceptable (the condition is vacuous): catches a
non-strict slope comparison, which would demand `v(e) < v(e)`.
Catalogue: nt-def-acceptable-function-and-b-acceptable-element. -/
theorem isNuAcceptable_one_slope (μ : L) :
    IsNuAcceptable v (fun _ : Fin 1 => (0 : ℚ)) (N := fun _ => L)
      (fun _ => (0 : Module.End L L) - μ • 1) :=
  fun _ _ h => absurd h (lt_irrefl _)

/-- If `J` acts trivially on two isoclinic lines of different slopes, no element is acceptable
(the eigenvalue `1` would need `v(1) < v(1)`), so the only acceptable function is `0`: catches
a definition that drops the support condition on `φ_p`.
Catalogue: nt-def-acceptable-function-and-b-acceptable-element. -/
theorem acceptableFunctions_trivial_eq_bot (H J : Type*) [Group H] [TopologicalSpace H]
    [Group J] [TopologicalSpace J] (Ω : Type*) [CommRing Ω] :
    acceptableFunctions H J Ω v ![(1 : ℚ), 0] (N := fun _ => L)
      (fun _ => Representation.trivial L J L) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨φp, -, φb, -, hacc, rfl⟩
  have hz : ∀ δ, φb δ = 0 := fun δ => by
    by_contra hne
    have h1 : (1 : E) ∈ (LinearMap.charpoly (Representation.trivial L J L δ)).aroots E := by
      have : Representation.trivial L J L δ = 1 := by ext; simp
      rw [this, LinearMap.charpoly_one, Module.finrank_self, pow_one, Polynomial.mem_aroots']
      exact ⟨(Polynomial.monic_X_sub_C 1).map _ |>.ne_zero, by simp⟩
    exact lt_irrefl _ (hacc δ hne 0 1 (by simp) 1 h1 1 h1)
  show _ ∈ (⊥ : Submodule Ω (H × J → Ω))
  rw [Submodule.mem_bot]
  funext x
  simp [hz]

end Acceptable

