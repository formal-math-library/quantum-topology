/-
Tests for the enhanced Yang–Baxter operator of a module over a quantum group and its link
invariants.
-/
import Canon.Lemmas.Braid.FramedMarkov
import Canon.Lemmas.Links3.Braid.FramedClosure
import Canon.Lemmas.Links3.QuantumInvariant.EnhancedAgreement
import Canon.Lemmas.Links3.QuantumInvariant.ModuleOperator
import Canon.Lemmas.Links3.QuantumInvariant.SmallBraids
import Canon.Published3.QuantumInvariant.ModuleInvariant
import Canon.QuantumGroup.RestrictedBraiding.Sanity
import Canon.RepresentationTheory.QuantumGroup.YangBaxter.Sanity

/-!
# Tests for the link invariants of a module over a quantum group
-/

noncomputable section

namespace Published3

open scoped Manifold

open TensorProduct

namespace QuantumInvariantSanity

open QuantumGroup Published3.QuantumInvariant EnhancedYangBaxterSanity

section Framed

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (S : EnhancedYangBaxterOperator K V)

/-- The unlink with `n` components, framed without twists, has the number `(b⁻¹ Tr μ) ^ n`. -/
theorem framedInvariant_one (n : ℕ) :
    framedInvariant S (1 : Braid.BraidGroup n) =
      (((S.b⁻¹ : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap) ^ n := by
  rw [framedInvariant, S.trace_braidRepresentation_one, mul_pow, zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val]

/-- The unknot with one positive kink, the closure of the generator on two strands, has the number
`a b⁻¹ Tr μ`, and with one negative kink `a⁻¹ b⁻¹ Tr μ`. -/
theorem framedInvariant_kinks :
    framedInvariant S (Braid.BraidGroup.σ (n := 2) 0) =
        (S.a : K) * (((S.b⁻¹ : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap) ∧
      framedInvariant S (Braid.BraidGroup.σ (n := 2) 0)⁻¹ =
        ((S.a⁻¹ : Kˣ) : K) * (((S.b⁻¹ : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap) := by
  have hb : (S.b : K) ≠ 0 := S.b.ne_zero
  rw [framedInvariant, framedInvariant, S.trace_braidRepresentation_σ.1,
    S.trace_braidRepresentation_σ.2]
  simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, Units.val_mul]
  constructor <;> push_cast <;> field_simp

/-- The operator of every braid commutes with the tensor power of `μ`. -/
theorem commute_braidRepresentation_map_μ {n : ℕ} (β : Braid.BraidGroup n) :
    Commute (S.braidRepresentation n β).toLinearMap
      (PiTensorProduct.map fun _ : Fin n => S.μ.toLinearMap) := by
  have hβ : β ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    trivial
  have hmul : ∀ f g : ⨂[K]^n V ≃ₗ[K] ⨂[K]^n V,
      (f * g).toLinearMap = f.toLinearMap * g.toLinearMap := fun _ _ => rfl
  induction hβ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [braidRepresentation_σ]
    exact YangBaxter.twoSite_commute_map _ _ _ S.commute_map_μ
  | one =>
    rw [map_one]
    exact Commute.one_left _
  | mul x y _ _ hx hy =>
    rw [map_mul, hmul]
    exact hx.mul_left hy
  | inv x _ hx =>
    rw [map_inv]
    exact Commute.units_inv_left
      (u := (LinearMap.GeneralLinearGroup.generalLinearEquiv K _).symm (S.braidRepresentation n x))
      hx

/-- Conjugate braids, which have the same framed closure, have the same number. -/
theorem framedInvariant_conj {n : ℕ} (α β : Braid.BraidGroup n) :
    framedInvariant S (α * β * α⁻¹) = framedInvariant S β := by
  have h := (commute_braidRepresentation_map_μ S α⁻¹).eq
  have h1 : (S.braidRepresentation n (α * β * α⁻¹)).toLinearMap ∘ₗ
      (PiTensorProduct.map fun _ : Fin n => S.μ.toLinearMap) =
        (S.braidRepresentation n α).conj ((S.braidRepresentation n β).toLinearMap ∘ₗ
          PiTensorProduct.map fun _ : Fin n => S.μ.toLinearMap) := by
    rw [map_inv] at h
    rw [map_mul, map_mul, map_inv]
    refine LinearMap.ext fun x => ?_
    exact congrArg (fun y => S.braidRepresentation n α (S.braidRepresentation n β y))
      (LinearMap.congr_fun h x)
  rw [framedInvariant, framedInvariant, h1, LinearMap.trace_conj']

end Framed

section Complex

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (S : EnhancedYangBaxterOperator ℂ V)

/-- Over the complex numbers the number of a framed closure, divided by `a ^ w(β)`, is Turaev's
invariant `T (β)` of the closure. -/
theorem invariant_eq_mul_framedInvariant {n : ℕ} (β : Braid.BraidGroup n) :
    (complexEquiv S).invariant β =
      (S.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)) *
        framedInvariant S β := by
  rw [YangBaxter.EnhancedYangBaxterOperator.invariant, framedInvariant, mul_assoc,
    Units.val_zpow_eq_zpow_val]
  rfl

/-- **The number of a braid is an invariant of its closure as a framed link.** -/
theorem framedInvariant_eq_of_isBlackboardClosure {n n' m : ℕ} {β : Braid.BraidGroup n}
    {β' : Braid.BraidGroup n'} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    (h : Braid.IsBlackboardClosure β L) (h' : Braid.IsBlackboardClosure β' L) :
    framedInvariant S β = framedInvariant S β' := by
  obtain ⟨hM, hw⟩ := h.markovEquiv_and_exponentSum_eq h'
  have h1 := (complexEquiv S).invariant_eq_of_markovEquiv hM
  have ha : (S.a : ℂ) ≠ 0 := S.a.ne_zero
  rw [invariant_eq_mul_framedInvariant, invariant_eq_mul_framedInvariant, hw] at h1
  exact mul_left_cancel₀ (zpow_ne_zero _ ha) h1

end Complex

section Operator

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) K (s ^ C.index) →ₐ[K] Module.End K V} {w : List I}
  {S S' : EnhancedYangBaxterOperator K V}

/-- The scalar `a` of the operator of a module is the twist of the module. -/
theorem twist_eq_smul_of_isModuleOperator (h : IsModuleOperator C s ρ w S) :
    RestrictedUq.twist C s ρ w = (S.a : K) • 1 := by
  obtain ⟨hR, hμ, hb⟩ := h
  have h1 := S.partialTrace_R
  rw [hR, hμ, hb, mul_one, partialTrace_eq_partialTraceRight] at h1
  exact (Export.partialTraceRight_comm_endTensorEnd _ _).symm.trans h1

/-- A module has at most one operator, for a given word. -/
theorem eq_of_isModuleOperator (h : IsModuleOperator C s ρ w S) (h' : IsModuleOperator C s ρ w S') :
    S = S' := by
  have ha : S.a = S'.a := by
    have h1 := (twist_eq_smul_of_isModuleOperator h).symm.trans
      (twist_eq_smul_of_isModuleOperator h')
    have := S.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact Units.ext (smul_left_injective K hv (LinearMap.congr_fun h1 v))
  obtain ⟨hR, hμ, hb⟩ := h
  obtain ⟨hR', hμ', hb'⟩ := h'
  have h1 : S.R = S'.R := LinearEquiv.toLinearMap_injective (hR.trans hR'.symm)
  have h2 : S.μ = S'.μ := LinearEquiv.toLinearMap_injective (hμ.trans hμ'.symm)
  have h3 : S.b = S'.b := hb.trans hb'.symm
  cases S
  cases S'
  simp only at ha h1 h2 h3
  subst ha h1 h2 h3
  rfl

/-- **The quantum trace.**  For the operator of a module, the number of a braid is the trace of the
operator of the braid composed with the action of the group-like element `K_{2ρ}` on the tensor
power of the module. -/
theorem framedInvariant_eq_trace_of_isModuleOperator (h : IsModuleOperator C s ρ w S) {n : ℕ}
    (β : Braid.BraidGroup n) :
    framedInvariant S β =
      LinearMap.trace K (⨂[K]^n V) ((S.braidRepresentation n β).toLinearMap ∘ₗ
        PiTensorProduct.map fun _ =>
          ρ (RestrictedUq.K (RootDatum.rootLattice C) K (s ^ C.index) C.twoRho)) := by
  rw [framedInvariant, h.2.1, h.2.2, one_zpow, Units.val_one, one_mul]

/-- The word of an operator is a reduced word of the longest element of the Weyl group. -/
theorem isLongestWord_of_isModuleOperator (h : IsModuleOperator C s ρ w S) : C.IsLongestWord w := by
  by_contra hw
  have h0 := h.1
  rw [RestrictedUq.braiding, RestrictedUq.rMatrix_of_not_isLongestWord s ρ ρ hw, map_zero,
    LinearMap.comp_zero] at h0
  have := S.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : V ⊗[K] V)
  exact hx (S.R.injective ((LinearMap.congr_fun h0 x).trans (map_zero S.R).symm))

end Operator

section Existence

universe u

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [Algebra ℚ k] {s : kˣ} {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}

/-- **A module of type 1 has an operator exactly when its twist is a scalar**, at every parameter,
roots of unity included. -/
theorem exists_isModuleOperator_iff [Nontrivial V] (hρ : RestrictedUq.IsTypeOne ρ) {w : List I}
    (hw : C.IsLongestWord w) :
    (∃ S, IsModuleOperator C s ρ w S) ↔ ∃ a : k, RestrictedUq.twist C s ρ w = a • 1 := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S.a, twist_eq_smul_of_isModuleOperator hS⟩
  · rintro ⟨a, ha⟩
    obtain ⟨S, hR, hμ, -, hb⟩ := RestrictedUq.exists_enhancedYangBaxterOperator C s hρ hw ha
    exact ⟨S, hR, hμ, hb⟩

/-- The operator does not depend on the reduced word of the longest element. -/
theorem isModuleOperator_word_iff (hρ : RestrictedUq.IsTypeOne ρ) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') (S : EnhancedYangBaxterOperator k V) :
    IsModuleOperator C s ρ w S ↔ IsModuleOperator C s ρ w' S := by
  rw [IsModuleOperator, IsModuleOperator,
    RestrictedUq.braiding_eq_of_isLongestWord C s hρ hρ hw hw']

end Existence

section Weyl

open Tilting

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type*} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- **Weyl modules.**  The Weyl module of dominant highest weight `x` is finite-dimensional and has
an operator at every parameter, and its scalar `a` is `q ^ (x, x + 2ρ)`. -/
theorem exists_isModuleOperator_weylModule {x : I → ℤ} (hx : C.IsDominant x) {w : List I}
    (hw : C.IsLongestWord w) :
    ∃ (_ : FiniteDimensional k (WeylModule C k (s ^ C.index) x))
      (S : EnhancedYangBaxterOperator k (WeylModule C k (s ^ C.index) x)),
      IsModuleOperator C s (WeylModule.action C k (s ^ C.index) x) w S ∧
        S.a = s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) := by
  have := finite_weylModule C hw.isFiniteType (s ^ C.index) hx
  obtain ⟨S, hR, hμ, ha, hb⟩ := RestrictedUq.exists_enhancedYangBaxterOperator_weylModule C s hx hw
  exact ⟨this, S, ⟨hR, hμ, hb⟩, ha⟩

end Weyl

section Natural

open RestrictedBraiding

variable {k : Type*} [Field k] [Algebra ℚ k] (s : kˣ)

/-- The natural module of quantum `sl₂` is finite-dimensional. -/
instance finiteDimensional_natural : FiniteDimensional k (Tilting.WeylModule (CartanDatum.typeA 1) k
    (s ^ CartanDatum.index (CartanDatum.typeA 1)) ![1]) :=
  Tilting.finite_weylModule _ CartanDatum.isLongestWord_typeA_one.isFiniteType _
    fun i => by fin_cases i; simp

/-- **The natural module of quantum `sl₂`.**  In the basis `v₀`, `v₁ = F v₀` and for
`q = s ^ 2`, the operator `(R, μ, a, b)` has
`R (v₀ ⊗ v₀) = s v₀ ⊗ v₀`, `R (v₀ ⊗ v₁) = s⁻¹ v₁ ⊗ v₀`,
`R (v₁ ⊗ v₀) = s⁻¹ v₀ ⊗ v₁ + (s - s⁻³) v₁ ⊗ v₀`, `R (v₁ ⊗ v₁) = s v₁ ⊗ v₁`, `μ v₀ = q v₀`,
`μ v₁ = q⁻¹ v₁`, `a = s ^ 3` and `b = 1`. -/
theorem isModuleOperator_natural :
    ∃ S, IsModuleOperator (CartanDatum.typeA 1) s (natural k s) [0] S ∧
      S.R (v₀ k s ⊗ₜ[k] v₀ k s) = (s : k) • (v₀ k s ⊗ₜ[k] v₀ k s) ∧
      S.R (v₀ k s ⊗ₜ[k] v₁ k s) = ((s⁻¹ : kˣ) : k) • (v₁ k s ⊗ₜ[k] v₀ k s) ∧
      S.R (v₁ k s ⊗ₜ[k] v₀ k s) = ((s⁻¹ : kˣ) : k) • (v₀ k s ⊗ₜ[k] v₁ k s) +
        ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) • (v₁ k s ⊗ₜ[k] v₀ k s) ∧
      S.R (v₁ k s ⊗ₜ[k] v₁ k s) = (s : k) • (v₁ k s ⊗ₜ[k] v₁ k s) ∧
      S.μ (v₀ k s) = (s : k) ^ 2 • v₀ k s ∧ S.μ (v₁ k s) = ((s⁻¹ : kˣ) : k) ^ 2 • v₁ k s ∧
      S.a = s ^ 3 ∧ S.b = 1 := by
  obtain ⟨_, S, hS, ha⟩ := exists_isModuleOperator_weylModule (CartanDatum.typeA 1) s
    (x := ![1]) (fun i => by fin_cases i; simp) (w := [0]) CartanDatum.isLongestWord_typeA_one
  have hR := fun x => LinearMap.congr_fun hS.1 x
  have hμ := fun x => LinearMap.congr_fun hS.2.1 x
  refine ⟨S, hS, (hR _).trans (braiding_natural_hw_hw k s),
    (hR _).trans (braiding_natural_hw_low k s),
    (hR _).trans (braiding_natural_low_hw k s), (hR _).trans (braiding_natural_low_low k s),
    (hμ _).trans (twoRho_natural_highestWeightVector k s),
    (hμ _).trans (twoRho_natural_lowVector k s), ?_, hS.2.2⟩
  rw [ha, CartanDatum.scaledWeightForm_typeA_one, CartanDatum.scaledWeightForm_typeA_one]
  norm_num [CartanDatum.rho]

end Natural

section Links

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {s : ℂˣ} {V : Type}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index) →ₐ[ℂ] Module.End ℂ V} {w : List I}
  {S : EnhancedYangBaxterOperator ℂ V} {n m : ℕ} {β : Braid.BraidGroup n}

/-- **The value of a link may be computed from any braid.**  If the link `L` is a closure of the
braid `β`, its only value is `a ^ (-w(β))` times the number of the framed closure of `β`, which is
Turaev's invariant of `β` for the operator of the module. -/
theorem isModuleLinkValue_iff_of_isClosure (hρ : RestrictedUq.IsTypeOne ρ)
    (hS : IsModuleOperator C s ρ w S) {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hβ : Braid.IsClosure β L) (x : ℂ) :
    IsModuleLinkValue C s ρ L x ↔
      x = (S.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)) *
        framedInvariant S β := by
  have := S.nontrivial
  constructor
  · rintro ⟨w', S', n', β', hS', hβ', rfl⟩
    obtain rfl := eq_of_isModuleOperator hS ((isModuleOperator_word_iff hρ
      (isLongestWord_of_isModuleOperator hS') (isLongestWord_of_isModuleOperator hS) S').1 hS')
    rw [Units.val_zpow_eq_zpow_val, ← invariant_eq_mul_framedInvariant,
      ← invariant_eq_mul_framedInvariant]
    exact (complexEquiv S).invariant_eq_of_equivalent_closures hβ' hβ (Knot.Link.Equivalent.refl L)
  · rintro rfl
    exact ⟨w, S, n, β, hS, hβ, by rw [Units.val_zpow_eq_zpow_val]⟩

/-- **The value of a framed link may be computed from any braid** whose closure, with the
blackboard framing, is the framed link. -/
theorem isModuleFramedLinkValue_iff_of_isBlackboardClosure (hρ : RestrictedUq.IsTypeOne ρ)
    (hS : IsModuleOperator C s ρ w S) {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    (hβ : Braid.IsBlackboardClosure β L) (x : ℂ) :
    IsModuleFramedLinkValue C s ρ L x ↔ x = framedInvariant S β := by
  have := S.nontrivial
  constructor
  · rintro ⟨w', S', n', β', hS', hβ', rfl⟩
    obtain rfl := eq_of_isModuleOperator hS ((isModuleOperator_word_iff hρ
      (isLongestWord_of_isModuleOperator hS') (isLongestWord_of_isModuleOperator hS) S').1 hS')
    exact framedInvariant_eq_of_isBlackboardClosure S hβ' hβ
  · rintro rfl
    exact ⟨w, S, n, β, hS, hβ, rfl⟩

/-- **Every link has exactly one value** when the module has an operator, that is, when its twist
is a scalar. -/
theorem existsUnique_isModuleLinkValue (hρ : RestrictedUq.IsTypeOne ρ)
    (hS : IsModuleOperator C s ρ w S) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃! x, IsModuleLinkValue C s ρ L x := by
  obtain ⟨n, u, hu⟩ := Braid.exists_isClosure_mk L
  exact ⟨_, (isModuleLinkValue_iff_of_isClosure hρ hS hu _).2 rfl,
    fun y hy => (isModuleLinkValue_iff_of_isClosure hρ hS hu y).1 hy⟩

/-- **Every framed link has exactly one value** when the module has an operator. -/
theorem existsUnique_isModuleFramedLinkValue (hρ : RestrictedUq.IsTypeOne ρ)
    (hS : IsModuleOperator C s ρ w S) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) :
    ∃! x, IsModuleFramedLinkValue C s ρ L x := by
  obtain ⟨n, β, hβ⟩ := Braid.exists_isBlackboardClosure_of_framedLink L
  exact ⟨_, (isModuleFramedLinkValue_iff_of_isBlackboardClosure hρ hS hβ _).2 rfl,
    fun y hy => (isModuleFramedLinkValue_iff_of_isBlackboardClosure hρ hS hβ y).1 hy⟩

/-- **Framed and unframed values.**  If the framed link `L` is the closure, with the blackboard
framing, of a braid with exponent sum `e`, its value is `a ^ e` times the value of the link without
the framing. -/
theorem isModuleFramedLinkValue_mul_iff (hρ : RestrictedUq.IsTypeOne ρ)
    (hS : IsModuleOperator C s ρ w S) {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    (hβ : Braid.IsBlackboardClosure β L) (x : ℂ) :
    IsModuleFramedLinkValue C s ρ L
        ((S.a : ℂ) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) * x) ↔
      IsModuleLinkValue C s ρ L.toLink x := by
  have ha : (S.a : ℂ) ≠ 0 := S.a.ne_zero
  rw [isModuleFramedLinkValue_iff_of_isBlackboardClosure hρ hS hβ,
    isModuleLinkValue_iff_of_isClosure hρ hS hβ.isClosure, zpow_neg,
    eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ ha)]

/-- A Cartan datum that is not of finite type gives no values. -/
theorem not_isModuleLinkValue (hC : ¬ C.IsFiniteType)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (x : ℂ) :
    ¬ IsModuleLinkValue C s ρ L x := by
  rintro ⟨w', S', n', β', hS', -, -⟩
  exact hC (isLongestWord_of_isModuleOperator hS').isFiniteType

/-- **Agreement with the quantum `(g, V)` invariant.**  When `s` is not a root of unity and the
module is irreducible with a highest weight vector of weight `wt`, the values of a link are those of
the quantum invariant of the semisimple Lie algebra and its irreducible representation of highest
weight `wt`. -/
theorem isModuleLinkValue_iff_isEnhancedValue (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s)
    (hρ : RestrictedUq.IsTypeOne ρ) {wt : I → ℤ} {v : V} (hv0 : v ≠ 0)
    (hv : v ∈ RestrictedUq.weightSpace ρ wt)
    (hE : ∀ i, ρ (RestrictedUq.E (RootDatum.rootLattice C) ℂ (s ^ C.index) i 1) v = 0)
    (hirr : ∀ p : Submodule ℂ V, (∀ a, ∀ y ∈ p, ρ a y ∈ p) → p = ⊥ ∨ p = ⊤)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (x : ℂ) :
    IsModuleLinkValue C s ρ L x ↔ _root_.QuantumInvariant.IsEnhancedValue C s wt L x := by
  have hq := _root_.QuantumInvariant.pow_index_pow_ne_one C s hC hs
  have : Nontrivial V := ⟨⟨v, 0, hv0⟩⟩
  let b := Module.finBasis ℂ V
  have hN : 0 < Module.finrank ℂ V := Module.finrank_pos
  have hwt := RestrictedUq.isHighestWeightSum_uqMatrix b hq hv0 hv hE hirr
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  obtain ⟨S, hS⟩ := (exists_isModuleOperator_iff hρ hw₀).2
    (RestrictedUq.exists_twist_eq_smul b hq hρ hN hwt hw₀)
  obtain ⟨n, u, hu⟩ := Braid.exists_isClosure_mk L
  have h := _root_.QuantumInvariant.IsEnhancedValue.of_isClosure_mk hC hs hN _ hwt w₀ hw₀ u hu
  rw [isModuleLinkValue_iff_of_isClosure hρ hS hu, ← invariant_eq_mul_framedInvariant,
    RestrictedUq.invariant_mk_eq_deframe b hq hρ hN hwt hw₀ (complexEquiv S) hS.1 hS.2.1 hS.2.2 u]
  exact ⟨fun hx => hx ▸ h, fun hx => hx.unique h⟩

end Links

section NaturalLinks

open RestrictedBraiding

variable (s : ℂˣ) {m : ℕ}

/-- **The natural module of quantum `sl₂` on unknots**, at every parameter.  The closure of the
trivial braid on `n` strands, an unlink, has the value `(q + q⁻¹) ^ n`, where `q = s ^ 2`, and the
closure of the generator on two strands, an unknot with a positive kink, has the value
`s ^ 3 (q + q⁻¹)` as a framed knot and `q + q⁻¹` as a knot. -/
theorem natural_unlinks (x : ℂ) :
    (∀ (n : ℕ) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m),
      Braid.IsBlackboardClosure (1 : Braid.BraidGroup n) L →
        (IsModuleFramedLinkValue (CartanDatum.typeA 1) s (natural ℂ s) L x ↔
          x = ((s : ℂ) ^ 2 + ((s⁻¹ : ℂˣ) : ℂ) ^ 2) ^ n)) ∧
    (∀ L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m,
      Braid.IsBlackboardClosure (Braid.BraidGroup.σ (n := 2) 0) L →
        (IsModuleFramedLinkValue (CartanDatum.typeA 1) s (natural ℂ s) L x ↔
          x = (s : ℂ) ^ 3 * ((s : ℂ) ^ 2 + ((s⁻¹ : ℂˣ) : ℂ) ^ 2)) ∧
        (IsModuleLinkValue (CartanDatum.typeA 1) s (natural ℂ s) L.toLink x ↔
          x = (s : ℂ) ^ 2 + ((s⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
  have hρ : RestrictedUq.IsTypeOne (natural ℂ s) := Tilting.WeylModule.isTypeOne _ _ _ _
  obtain ⟨S, hS, -, -, -, -, -, -, ha, hb⟩ := isModuleOperator_natural s
  have htr : LinearMap.trace ℂ _ S.μ.toLinearMap = (s : ℂ) ^ 2 + ((s⁻¹ : ℂˣ) : ℂ) ^ 2 := by
    rw [hS.2.1]
    exact RestrictedUq.trace_K_twoRho_natural s
  refine ⟨fun n L hL => ?_, fun L hL => ⟨?_, ?_⟩⟩
  · rw [isModuleFramedLinkValue_iff_of_isBlackboardClosure hρ hS hL, framedInvariant_one, htr, hb,
      inv_one, Units.val_one, one_mul]
  · rw [isModuleFramedLinkValue_iff_of_isBlackboardClosure hρ hS hL, (framedInvariant_kinks S).1,
      htr, hb, ha, inv_one, Units.val_one, one_mul, Units.val_pow_eq_pow_val]
  · have hs : (s : ℂ) ≠ 0 := s.ne_zero
    rw [isModuleLinkValue_iff_of_isClosure hρ hS hL.isClosure, (framedInvariant_kinks S).1,
      htr, hb, ha, inv_one, Units.val_one, one_mul, Units.val_pow_eq_pow_val,
      Braid.BraidGroup.toAdd_exponentSum_σ, zpow_neg_one, inv_mul_cancel_left₀ (pow_ne_zero 3 hs)]

/-- The exchange of factors is not the R-matrix of the natural module, unless `s = 1`. -/
theorem eq_one_of_isModuleOperator_natural_of_R_eq_comm {w : List (Fin 1)}
    {S : EnhancedYangBaxterOperator ℂ (Tilting.WeylModule (CartanDatum.typeA 1) ℂ
      (s ^ CartanDatum.index (CartanDatum.typeA 1)) ![1])}
    (hS : IsModuleOperator (CartanDatum.typeA 1) s (natural ℂ s) w S)
    (hR : S.R = TensorProduct.comm ℂ _ _) : s = 1 := by
  have hρ : RestrictedUq.IsTypeOne (natural ℂ s) := Tilting.WeylModule.isTypeOne _ _ _ _
  have h := LinearMap.congr_fun ((isModuleOperator_word_iff hρ
    (isLongestWord_of_isModuleOperator hS) CartanDatum.isLongestWord_typeA_one S).1 hS).1
      (v₀ ℂ s ⊗ₜ[ℂ] v₀ ℂ s)
  rw [hR, braiding_natural_hw_hw] at h
  have h0 : v₀ ℂ s ⊗ₜ[ℂ] v₀ ℂ s ≠ 0 := by
    intro h0
    have := congrArg (Tilting.WeylModule.naturalTensorCoord (CartanDatum.typeA 1) ℂ
      (s ^ CartanDatum.index (CartanDatum.typeA 1)) ![1] CartanDatum.vecOne_default 0 0) h0
    simp [Tilting.WeylModule.naturalTensorCoord_tmul,
      Tilting.WeylModule.naturalCoord_highestWeightVector] at this
  refine Units.ext (smul_left_injective ℂ h0 ?_)
  simpa using h.symm

end NaturalLinks

end QuantumInvariantSanity

end Published3

end
