import Canon.Lemmas.ComplementaryLemmas.DepthZero.PadicResidueField
import Canon.Lemmas.ComplementaryLemmas.DepthZero.Supercuspidal
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible.Sanity
import Canon.RepresentationTheory.Smooth.DiscreteSeries

noncomputable section

namespace DiscreteSeriesSanity

open MeasureTheory Filter Topology ValuativeRel Matrix NNReal ENNReal
open Representation IsNonarchimedeanLocalField.GLTwo ComplementaryLemmas

/-- A discrete group is in Casselman's regime: `{1}` is a compact open subgroup. -/
theorem compactOpenBasis_of_discrete {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : Subgroup.CompactOpenBasis G := by
  rw [Subgroup.CompactOpenBasis, nhds_discrete]
  refine ⟨fun t => ⟨fun ht => ⟨⊥, ⟨isOpen_discrete _, ?_⟩, ?_⟩, fun ⟨K, _, hK⟩ => hK K.one_mem⟩⟩
  · simp
  · simpa using ht

/-- A representation on `ℂ` is irreducible (`ℂ` has no proper nonzero subspace). -/
local instance {G : Type*} [Group G] (ρ : Representation ℂ G ℂ) : ρ.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ ℂ)
    (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top σ := by
    rcases eq_bot_or_eq_top (σ.toSubmodule : Ideal ℂ) with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-- The formal degree is determined: the choice in its definition is harmless. -/
theorem formalDegree_eq {G V : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [MeasurableSpace G] [AddCommGroup V] [Module ℂ V] {μ : Measure (G ⧸ Subgroup.center G)}
    {ρ : Representation ℂ G V} {d : ℝ} (hd : ρ.HasFormalDegree μ d) (f : ρ.dual.smoothVectors)
    (v : V) (hf : (f : Module.Dual ℂ V) v ≠ 0) : ρ.formalDegree μ = d := by
  have hex : ∃ d, ρ.HasFormalDegree μ d := ⟨d, hd⟩
  rw [formalDegree, dif_pos hex]
  have e := (hex.choose_spec.2.2 v v f f).symm.trans (hd.2.2 v v f f)
  exact_mod_cast inv_injective (mul_right_cancel₀ (mul_ne_zero hf hf) e)

/-- The invariant inner products are those of the unitary representations of `GL(2, F)`. -/
theorem isUnitary_iff (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin 2) F) V) :
    IsNonarchimedeanLocalField.GLTwo.IsUnitary F π ↔
      IsNonarchimedeanLocalField.GLTwo.IsAdmissible F π ∧ ∃ B, IsInvariantInnerProduct π B :=
  Iff.rfl

/-- The character limit is determined: the choice in its definition is harmless. -/
theorem characterLimit_eq {G V : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [MeasurableSpace G] [AddCommGroup V] [Module ℂ V] {μ : Measure (G ⧸ Subgroup.center G)}
    {ρ : Representation ℂ G V} {T : ℕ → Set (G ⧸ Subgroup.center G)} {h : G} {c : ℂ}
    (hc : IsCharacterLimit μ ρ T h c) : ρ.characterLimit μ T h = c := by
  have hex : ∃ c, IsCharacterLimit μ ρ T h c := ⟨c, hc⟩
  obtain ⟨⟨B, u, hB, hu⟩, hlim⟩ := hc
  rw [characterLimit, dif_pos hex]
  exact tendsto_nhds_unique (hex.choose_spec.2 B u hB hu) (hlim B u hB hu)

/-- Where `ρ` is not square-integrable the character limit is `0`. -/
theorem characterLimit_eq_zero {G V : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [MeasurableSpace G] [AddCommGroup V] [Module ℂ V] {μ : Measure (G ⧸ Subgroup.center G)}
    {ρ : Representation ℂ G V} (hρ : ¬ ρ.IsSquareIntegrable μ)
    (T : ℕ → Set (G ⧸ Subgroup.center G)) (h : G) : ρ.characterLimit μ T h = 0 := by
  by_cases hex : ∃ c, IsCharacterLimit μ ρ T h c
  · obtain ⟨c, ⟨B, u, hB, hu⟩, hlim⟩ := id hex
    refine characterLimit_eq ⟨⟨B, u, hB, hu⟩, fun B u _ _ => ?_⟩
    rw [formalDegree, dif_neg fun ⟨_, hd⟩ => hρ hd.1]
    simp
  · exact dif_neg hex

/-- Where `ρ` leaves no inner product invariant the character limit is `0`. -/
theorem characterLimit_eq_zero_of_forall_not {G V : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [MeasurableSpace G] [AddCommGroup V] [Module ℂ V]
    (μ : Measure (G ⧸ Subgroup.center G)) {ρ : Representation ℂ G V}
    (hρ : ∀ B, ¬ IsInvariantInnerProduct ρ B) (T : ℕ → Set (G ⧸ Subgroup.center G)) (h : G) :
    ρ.characterLimit μ T h = 0 :=
  dif_neg fun ⟨_, ⟨B, _, hB, _⟩, _⟩ => hρ B hB

/-- A nonzero space with an invariant inner product has a vector of length one. -/
lemma exists_unit {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    {ρ : Representation ℂ G V} {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsInvariantInnerProduct ρ B) :
    ∃ u, B u u = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hr := hB.2.1 v hv
  have hre : B v v = ((B v v).re : ℂ) := (Complex.conj_eq_iff_re.1 (hB.1.eq v v)).symm
  refine ⟨(((√(B v v).re)⁻¹ : ℝ) : ℂ) • v, ?_⟩
  rw [map_smul, LinearMap.map_smulₛₗ₂, hre, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
  norm_cast
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hr.le, inv_mul_cancel₀ hr.ne']

/-- A finite group acting on a finite-dimensional space leaves an inner product invariant. -/
lemma exists_isInvariantInnerProduct {G V : Type*} [Group G] [Finite G] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ B, IsInvariantInnerProduct ρ B := by
  cases nonempty_fintype G
  let b := Module.finBasis ℂ V
  let B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun v w => ∑ g, ∑ i, starRingEnd ℂ (b.repr (ρ g v) i) * b.repr (ρ g w) i)
    (fun _ _ _ => by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by simp [Finset.mul_sum, mul_assoc])
    (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ => by simp [Finset.mul_sum, mul_left_comm])
  refine ⟨B, ⟨fun v w => ?_⟩, fun v hv => ?_, fun g v w => ?_⟩
  · simp [B, mul_comm]
  · have h0 (g : G) (i : _) : 0 ≤ (starRingEnd ℂ (b.repr (ρ g v) i) * b.repr (ρ g v) i).re := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]; exact Complex.normSq_nonneg _
    obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
      by_contra! h
      exact hv (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
    change 0 < (∑ g, ∑ i, starRingEnd ℂ (b.repr (ρ g v) i) * b.repr (ρ g v) i).re
    simp only [Complex.re_sum]
    refine Finset.sum_pos' (fun g _ => Finset.sum_nonneg fun i _ => h0 g i) ⟨1, Finset.mem_univ _,
      Finset.sum_pos' (fun i _ => h0 1 i) ⟨i, Finset.mem_univ _, ?_⟩⟩
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, map_one, Module.End.one_apply]
    exact Complex.normSq_pos.2 hi
  · refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => ?_
    simp [map_mul]

section FiniteModuloCentre

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V) [ρ.IsIrreducible]

/-- Schur's lemma for an irreducible finite-dimensional complex representation. -/
lemma exists_eq_smul_one (X : Module.End ℂ V) (hX : ∀ g v, X (ρ g v) = ρ g (X v)) :
    ∃ c : ℂ, X = c • 1 := by
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 (X.intertwiningMap_of_isIntertwiningMap ρ ρ hX)
  exact ⟨c, LinearMap.ext fun v => (congrArg (fun f : IntertwiningMap ρ ρ => f v) hc).symm⟩

include ρ in
/-- An irreducible representation is nonzero. -/
lemma finrank_ne_zero : (Module.finrank ℂ V : ℂ) ≠ 0 := by
  have : Nontrivial V := by
    obtain ⟨x, y, hxy⟩ := ‹ρ.IsIrreducible›.exists_pair_ne
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hxy (SetLike.ext fun v => by
      rw [Subsingleton.elim v 0]
      exact ⟨fun _ => y.toSubmodule.zero_mem, fun _ => x.toSubmodule.zero_mem⟩)
  exact_mod_cast Module.finrank_pos.ne'

variable [Fintype (G ⧸ Subgroup.center G)]

/-- Averaging `X` over `Z\G` gives the scalar `|Z\G| tr(X) / dim V`. -/
lemma sum_conj (X : Module.End ℂ V) :
    ∑ q : G ⧸ Subgroup.center G, ρ (Quotient.out q)⁻¹ * X * ρ (Quotient.out q) =
      ((Fintype.card (G ⧸ Subgroup.center G) : ℂ) * LinearMap.trace ℂ V X /
        (Module.finrank ℂ V : ℂ)) • 1 := by
  have hinv (g : G) : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hinv' (g : G) : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hcen (z : Subgroup.center G) (Y : Module.End ℂ V) : Y * ρ z = ρ z * Y := by
    obtain ⟨c, hc⟩ := exists_eq_smul_one ρ (ρ z) fun g v => by
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
        Subgroup.mem_center_iff.1 z.2 g]
    rw [hc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hwd (q : G ⧸ Subgroup.center G) (g : G) (hg : (g : G ⧸ Subgroup.center G) = q) :
      ρ (Quotient.out q)⁻¹ * X * ρ (Quotient.out q) = ρ g⁻¹ * X * ρ g := by
    subst hg
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center G) g
    calc ρ (Quotient.out (g : G ⧸ Subgroup.center G))⁻¹ * X *
          ρ (Quotient.out (g : G ⧸ Subgroup.center G))
        = ρ (z : G)⁻¹ * (ρ g⁻¹ * X * ρ g * ρ z) := by
          rw [hz, _root_.mul_inv_rev, map_mul, map_mul]; simp only [mul_assoc]
      _ = ρ g⁻¹ * X * ρ g := by rw [hcen, ← mul_assoc, hinv, one_mul]
  set S := ∑ q : G ⧸ Subgroup.center G, ρ (Quotient.out q)⁻¹ * X * ρ (Quotient.out q) with hS
  have hconj (h : G) : ρ h⁻¹ * S * ρ h = S := by
    rw [hS, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight (h : G ⧸ Subgroup.center G)) _ _ fun q => ?_
    rw [Equiv.coe_mulRight, hwd (q * h) (Quotient.out q * h) (by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']), _root_.mul_inv_rev, map_mul, map_mul]
    simp only [mul_assoc]
  obtain ⟨c, hc⟩ := exists_eq_smul_one ρ S fun g v => by
    conv_lhs => rw [← hconj g⁻¹]
    simp only [inv_inv, Module.End.mul_apply]
    rw [← Module.End.mul_apply (ρ g⁻¹), hinv, Module.End.one_apply]
  have htr : LinearMap.trace ℂ V S =
      (Fintype.card (G ⧸ Subgroup.center G) : ℂ) * LinearMap.trace ℂ V X := by
    rw [hS, map_sum, Finset.sum_congr rfl fun q _ => by
      rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc, hinv', mul_one]]
    simp
  rw [← htr, hc, map_smul, LinearMap.trace_one, smul_eq_mul,
    mul_div_cancel_right₀ _ (finrank_ne_zero ρ)]

variable [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {c : ℝ≥0}

/-- On a finite `Z\G` with points of mass `c > 0` an irreducible representation has the formal
degree `dim V / vol(Z\G)` (Schur's orthogonality relations). -/
theorem hasFormalDegree_of_finite (hc : 0 < c) : ρ.HasFormalDegree (c • Measure.count)
    (Module.finrank ℂ V / (c * Fintype.card (G ⧸ Subgroup.center G))) := by
  have hd := finrank_ne_zero ρ
  have hint (f : G ⧸ Subgroup.center G → ℂ) : Integrable f (c • Measure.count) :=
    Integrable.of_finite
  refine ⟨⟨⟨⟨compactOpenBasis_of_discrete, fun _ => ⟨⊥, isOpen_discrete _, fun g hg => by
    rw [Subgroup.mem_bot.1 hg, map_one, Module.End.one_apply]⟩⟩, fun _ _ _ => inferInstance⟩,
    inferInstance, fun _ _ _ _ => hint _⟩, ?_, fun u₁ u₂ ũ₁ ũ₂ => ?_⟩
  · have : 0 < Module.finrank ℂ V := Nat.pos_of_ne_zero (by exact_mod_cast hd)
    have := Fintype.card_pos (α := G ⧸ Subgroup.center G)
    positivity
  · have h := congrArg (fun X : Module.End ℂ V => (ũ₂ : Module.Dual ℂ V) (X u₁))
      (sum_conj ρ ((ũ₁ : Module.Dual ℂ V).smulRight u₂))
    simp only [LinearMap.sum_apply, map_sum, Module.End.mul_apply, LinearMap.smulRight_apply,
      map_smul, LinearMap.smul_apply, Module.End.one_apply, LinearMap.trace_smulRight,
      smul_eq_mul] at h
    rw [integral_smul_nnreal_measure, integral_count]
    change c • ∑ q : G ⧸ Subgroup.center G, (ũ₁ : Module.Dual ℂ V) (ρ (Quotient.out q) u₁) *
      (ũ₂ : Module.Dual ℂ V) (ρ (Quotient.out q)⁻¹ u₂) = _
    rw [h]
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast
    rw [NNReal.smul_def, Complex.real_smul]
    field_simp
    

/-- The formal degree of an irreducible representation for a finite `Z\G`. -/
theorem formalDegree_of_finite (hc : 0 < c) : ρ.formalDegree (c • Measure.count) =
    Module.finrank ℂ V / (c * Fintype.card (G ⧸ Subgroup.center G)) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ)
    (Nat.pos_of_ne_zero (by exact_mod_cast finrank_ne_zero ρ))
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ V, f v ≠ 0 := by
    by_contra! hf
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 hf)
  exact formalDegree_eq (hasFormalDegree_of_finite ρ hc) ⟨f, ⊥, isOpen_discrete _, fun g hg => by
    rw [Subgroup.mem_bot.1 hg, map_one]; rfl⟩ v hf

omit [Fintype (G ⧸ Subgroup.center G)] in
/-- For an irreducible representation of a discrete group that is finite modulo its centre, the
character limit is the character `h ↦ tr ρ(h)`, whatever the mass `c` of the points of `Z\G`. -/
theorem characterLimit_of_finite [Finite (G ⧸ Subgroup.center G)] (hc : 0 < c)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : IsInvariantInnerProduct ρ B)
    (T : ℕ → Set (G ⧸ Subgroup.center G)) (hT : ∀ᶠ r in atTop, T r = Set.univ) (h : G) :
    ρ.characterLimit (c • Measure.count) T h = LinearMap.trace ℂ V (ρ h) := by
  cases nonempty_fintype (G ⧸ Subgroup.center G)
  have hd := finrank_ne_zero ρ
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ)
    (Nat.pos_of_ne_zero (by exact_mod_cast hd))
  obtain ⟨u₀, hu₀⟩ := exists_unit hB
  refine characterLimit_eq ⟨⟨B, u₀, hB, hu₀⟩, fun B u _ hu => ?_⟩
  refine tendsto_const_nhds.congr' (hT.mono fun r hr => ?_)
  have e := congrArg (fun X : Module.End ℂ V => B u (X u)) (sum_conj ρ (ρ h))
  simp only [← map_mul, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, Module.End.one_apply,
    map_smul, hu, smul_eq_mul, mul_one] at e
  beta_reduce
  rw [hr, truncatedCoefficientIntegral, Measure.restrict_univ, formalDegree_of_finite ρ hc,
    integral_smul_nnreal_measure, integral_count, e]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  rw [NNReal.smul_def, Complex.real_smul]
  field_simp

omit [Fintype (G ⧸ Subgroup.center G)] in
/-- For an irreducible representation of a finite group the character limit is the character. -/
theorem characterLimit_of_finite_group [Finite G] (hc : 0 < c) (h : G) :
    ρ.characterLimit (c • Measure.count) (fun _ => Set.univ) h = LinearMap.trace ℂ V (ρ h) :=
  have ⟨B, hB⟩ := exists_isInvariantInnerProduct ρ
  characterLimit_of_finite ρ hc B hB _ (Eventually.of_forall fun _ => rfl) h

end FiniteModuloCentre

/-- The point of `Z\G` for the trivial group. -/
abbrev pt : Unit ⧸ Subgroup.center Unit := QuotientGroup.mk ()

/-- The trivial representation of the trivial group on `ℂ`. -/
abbrev triv : Representation ℂ Unit ℂ := Representation.trivial ℂ Unit ℂ

/-- The standard hermitian form `⟨x, y⟩ = x̄ y` on `ℂ`. -/
def stdForm : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => starRingEnd ℂ x * y)
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp; ring)

/-- The standard form is invariant under every unitary one-dimensional representation. -/
lemma isInvariantInnerProduct_stdForm {G : Type*} [Group G] (ρ : Representation ℂ G ℂ)
    (hρ : ∀ g, ‖ρ g 1‖ = 1) : IsInvariantInnerProduct ρ stdForm := by
  refine ⟨⟨fun x y => by simp [stdForm, mul_comm]⟩, fun x hx => ?_, fun g x y => ?_⟩
  · change 0 < (starRingEnd ℂ x * x).re
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.2 hx
  · have h (z : ℂ) : ρ g z = z * ρ g 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have e : starRingEnd ℂ (ρ g 1) * ρ g 1 = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hρ, one_pow,
        Complex.ofReal_one]
    change starRingEnd ℂ (ρ g x) * ρ g y = starRingEnd ℂ x * y
    rw [h x, h y, map_mul]
    linear_combination (starRingEnd ℂ x * y) * e

/-- The identity functional, a smooth vector of the dual of `triv`. -/
def idDual : triv.dual.smoothVectors :=
  ⟨LinearMap.id, ⊤, isOpen_discrete _, fun g _ => by rw [Subsingleton.elim g 1, map_one]; rfl⟩

/-- A linear form on `ℂ` is multiplication by its value at `1`. -/
lemma dual_apply_eq (f : Module.Dual ℂ ℂ) (x : ℂ) : f x = x * f 1 := by
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- The Schur integrand of `triv` is the constant `ũ₁(u₁) ũ₂(u₂)`. -/
lemma schurIntegrand_triv (u₁ u₂ : ℂ) (ũ₁ ũ₂ : triv.dual.smoothVectors) :
    triv.schurIntegrand u₁ u₂ ũ₁ ũ₂ = fun _ =>
      (ũ₁ : Module.Dual ℂ ℂ) u₁ * (ũ₂ : Module.Dual ℂ ℂ) u₂ := rfl

/-- `triv` is admissible (the trivial group is discrete, so in Casselman's regime). -/
lemma triv_isAdmissible : triv.IsAdmissible :=
  ⟨⟨compactOpenBasis_of_discrete, fun _ => ⟨⊤, isOpen_discrete _, fun _ _ => rfl⟩⟩,
    fun _ _ _ => inferInstance⟩

/-- The Schur integral of `triv` against `c · δ`. -/
lemma integral_schur_triv (c : ℝ≥0) (u₁ u₂ : ℂ) (ũ₁ ũ₂ : triv.dual.smoothVectors) :
    ∫ q, triv.schurIntegrand u₁ u₂ ũ₁ ũ₂ q ∂(c • Measure.dirac pt) =
      (c : ℂ) * ((ũ₁ : Module.Dual ℂ ℂ) u₂ * (ũ₂ : Module.Dual ℂ ℂ) u₁) := by
  have hswap : (ũ₁ : Module.Dual ℂ ℂ) u₁ * (ũ₂ : Module.Dual ℂ ℂ) u₂ =
      (ũ₁ : Module.Dual ℂ ℂ) u₂ * (ũ₂ : Module.Dual ℂ ℂ) u₁ := by
    rw [dual_apply_eq (ũ₁ : Module.Dual ℂ ℂ) u₁, dual_apply_eq (ũ₂ : Module.Dual ℂ ℂ) u₂,
      dual_apply_eq (ũ₁ : Module.Dual ℂ ℂ) u₂, dual_apply_eq (ũ₂ : Module.Dual ℂ ℂ) u₁]
    ring
  rw [schurIntegrand_triv, integral_const, hswap]
  simp [measureReal_def, Complex.real_smul]

/-- The trivial representation of the trivial group is square-integrable for `δ` (`Z\G` a point
of mass one). -/
theorem isSquareIntegrable_triv : triv.IsSquareIntegrable (Measure.dirac pt) :=
  ⟨triv_isAdmissible, inferInstance, fun u₁ u₂ ũ₁ ũ₂ => by
    rw [schurIntegrand_triv]; exact integrable_const _⟩

/-- On a point of infinite mass the trivial representation is not square-integrable. -/
theorem not_isSquareIntegrable_triv_top : ¬ triv.IsSquareIntegrable (∞ • Measure.dirac pt) := by
  intro h
  have hi := h.2.2 1 1 idDual idDual
  rw [schurIntegrand_triv, integrable_const_iff] at hi
  rcases hi with hi | hi
  · simp [idDual] at hi
  · exact measure_ne_top (∞ • Measure.dirac pt) Set.univ (by simp)

/-- The zero representation is not square-integrable (it is not irreducible). -/
theorem not_isSquareIntegrable_zero (μ : Measure (Unit ⧸ Subgroup.center Unit)) :
    ¬ (Representation.trivial ℂ Unit PUnit).IsSquareIntegrable μ := by
  rintro ⟨-, hirr, -⟩
  obtain ⟨x, y, hxy⟩ := hirr.exists_pair_ne
  exact hxy (SetLike.ext fun v => by
    rw [Subsingleton.elim v 0]
    exact ⟨fun _ => y.toSubmodule.zero_mem, fun _ => x.toSubmodule.zero_mem⟩)

/-- `triv` has formal degree `c⁻¹` for `c · δ`, `c > 0`. -/
lemma hasFormalDegree_triv (c : ℝ≥0) (hc : 0 < c) :
    triv.HasFormalDegree (c • Measure.dirac pt) (c : ℝ)⁻¹ := by
  refine ⟨⟨triv_isAdmissible, inferInstance, fun u₁ u₂ ũ₁ ũ₂ => ?_⟩,
    inv_pos.2 (by exact_mod_cast hc), fun u₁ u₂ ũ₁ ũ₂ => ?_⟩
  · rw [schurIntegrand_triv]; exact integrable_const _
  · rw [integral_schur_triv]; simp

/-- On the trivial group, with `Z\G` a point of mass `c`, the formal degree is `c⁻¹`; at `c = 2`
it is `1/2` (the classical `dim / vol`). -/
theorem formalDegree_triv_two : triv.formalDegree ((2 : ℝ≥0) • Measure.dirac pt) = 1 / 2 := by
  rw [formalDegree_eq (hasFormalDegree_triv 2 two_pos) idDual 1 one_ne_zero]
  norm_num

/-- Where `ρ` is not square-integrable the formal degree is `0`. -/
theorem formalDegree_triv_top : triv.formalDegree (∞ • Measure.dirac pt) = 0 :=
  dif_neg fun ⟨_, hd⟩ => not_isSquareIntegrable_triv_top hd.1

/-- For an abelian group `Z\G` is a point. -/
local instance {A : Type*} [CommGroup A] : Subsingleton (A ⧸ Subgroup.center A) :=
  ⟨fun a b => by
    induction a using QuotientGroup.induction_on
    induction b using QuotientGroup.induction_on
    rw [QuotientGroup.eq, CommGroup.center_eq_top]
    trivial⟩

/-- For an abelian group the point mass on `Z\G` is the counting measure. -/
lemma dirac_eq_count {A : Type*} [CommGroup A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (x : A ⧸ Subgroup.center A) : Measure.dirac x = Measure.count := by
  refine Measure.ext_of_singleton fun y => ?_
  rw [Subsingleton.elim y x, Measure.count_singleton, Measure.dirac_apply_of_mem (by rfl)]

/-- On the trivial group with `vol(Z\G) = 2`, `χ(1) = d(π) · 2 = 1 = dim π`. -/
theorem characterLimit_triv :
    triv.characterLimit ((2 : ℝ≥0) • Measure.dirac pt) (fun _ => Set.univ) 1 = 1 := by
  rw [dirac_eq_count, characterLimit_of_finite_group triv two_pos, map_one, LinearMap.trace_one,
    Module.finrank_self, Nat.cast_one]

/-- The non-real character `n ↦ iⁿ` of `ℤ` (written multiplicatively). -/
def chiI : Multiplicative ℤ →* ℂˣ := zpowersHom ℂˣ (Units.mk0 Complex.I Complex.I_ne_zero)

/-- The one-dimensional representation of the discrete group `ℤ` by `chiI`. -/
def repI : Representation ℂ (Multiplicative ℤ) ℂ :=
  (Algebra.lmul ℂ ℂ).toMonoidHom.comp ((Units.coeHom ℂ).comp chiI)

lemma repI_apply (g : Multiplicative ℤ) (x : ℂ) : repI g x = (chiI g : ℂ) * x := rfl

/-- `ℤ` is discrete: every subset is measurable. -/
local instance : MeasurableSpace (Multiplicative ℤ) := ⊤

/-- The point of `Z\G` for `G = ℤ` (abelian, so `Z = G`). -/
abbrev ptZ : Multiplicative ℤ ⧸ Subgroup.center (Multiplicative ℤ) := QuotientGroup.mk 1

/-- Convention test: for the non-real character `n ↦ iⁿ` of the discrete group `ℤ` (`Z\G` a point
of mass one), the character limit at `1` is `i`, the character's value, not its conjugate `-i`. -/
theorem characterLimit_repI :
    repI.characterLimit (Measure.dirac ptZ) (fun _ => Set.univ) (Multiplicative.ofAdd 1) =
      Complex.I := by
  have h := characterLimit_of_finite repI one_pos _
    (isInvariantInnerProduct_stdForm repI fun g => by simp [repI_apply, chiI])
    (fun _ => Set.univ) (Eventually.of_forall fun _ => rfl) (Multiplicative.ofAdd 1)
  have e : repI (Multiplicative.ofAdd 1) = Complex.I • 1 :=
    LinearMap.ext fun x => by simp [repI_apply, chiI]
  rw [dirac_eq_count, ← one_smul ℝ≥0 Measure.count, h, e, map_smul, LinearMap.trace_one,
    Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- On the trivial group with `vol(Z\G) = 1`, `π(φ)` for `φ ≡ 2` is `2 · id`. -/
theorem centralConvolutionOperator_triv :
    triv.centralConvolutionOperator (Measure.dirac pt) (fun _ => 2) = 2 • LinearMap.id := by
  have key : ∀ A, triv.IsCentralConvolutionOperator (Measure.dirac pt) (fun _ => 2) A →
      A = 2 • LinearMap.id := fun A hA => LinearMap.ext fun v => by
    have := hA v idDual
    simpa [idDual, measureReal_def] using this
  have hA : triv.IsCentralConvolutionOperator (Measure.dirac pt) (fun _ => 2)
      (2 • LinearMap.id) := fun v w => by
    simp [measureReal_def]
    exact map_smul (w : Module.Dual ℂ ℂ) (2 : ℂ) v
  rw [centralConvolutionOperator, dif_pos ⟨_, hA⟩]
  exact key _ (⟨_, hA⟩ : ∃ A, _).choose_spec

/-- `π(0) = 0` when the smooth dual separates points (so that `π(φ)` is unique). -/
theorem centralConvolutionOperator_zero {G V : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [MeasurableSpace G] [AddCommGroup V] [Module ℂ V]
    (μ : Measure (G ⧸ Subgroup.center G)) (ρ : Representation ℂ G V)
    (hsep : ∀ v : V, (∀ w : ρ.dual.smoothVectors, (w : Module.Dual ℂ V) v = 0) → v = 0) :
    ρ.centralConvolutionOperator μ 0 = 0 := by
  have h0 : ρ.IsCentralConvolutionOperator μ 0 0 := fun v w => by
    simp only [LinearMap.zero_apply, map_zero, Pi.zero_apply, zero_mul, integral_zero]
  rw [centralConvolutionOperator, dif_pos ⟨_, h0⟩]
  have hA := (⟨_, h0⟩ : ∃ A, ρ.IsCentralConvolutionOperator μ 0 A).choose_spec
  exact LinearMap.ext fun v => hsep _ fun w => by
    rw [hA v w]; simp only [Pi.zero_apply, zero_mul, integral_zero]

/-- The zero function is admissible for every `η`. -/
theorem isAdmissibleFor_zero (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (η : Fˣ →* ℂˣ) : IsAdmissibleFor F η 0 :=
  ⟨IsLocallyConstant.const 0, fun _ _ => by simp, by simp⟩

section LocalField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The constant `1` is not admissible for `η` when some `η a ≠ 1` (it fails the
`Z_F`-equivariance). -/
theorem not_isAdmissibleFor_one (η : Fˣ →* ℂˣ) (a : Fˣ) (ha : η a ≠ 1) :
    ¬ IsAdmissibleFor F η (fun _ => 1) := by
  rintro ⟨-, heq, -⟩
  exact ha (by simpa using heq a 1)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `diag(1, 1) = 1` over `𝒪_F`. -/
lemma diagonal_one_one : (diagonal ![1, 1] : Matrix (Fin 2) (Fin 2) 𝒪[F]) = 1 := by
  rw [← diagonal_one]; congr 1; ext i; fin_cases i <;> rfl

/-- `T_0 = Z_F · GL(2, 𝒪_F)`: `h ∈ T_0` iff `h = a · k` with `a ∈ F^×`, `k ∈ GL(2, 𝒪_F)`. -/
theorem mem_boundedElementaryDivisorSet_zero (h : GL (Fin 2) F) :
    h ∈ boundedElementaryDivisorSet F 0 ↔ ∃ (a : Fˣ) (k : GL (Fin 2) 𝒪[F]),
      (h : Matrix (Fin 2) (Fin 2) F) = (a : F) • (k : Matrix (Fin 2) (Fin 2) 𝒪[F]).map
        (fun x => (x : F)) := by
  constructor
  · rintro ⟨a, k₁, k₂, t, ht, hh⟩
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.span_singleton_eq_top] at ht
    have hdet : IsUnit (diagonal ![1, t]).det := by simpa [det_diagonal, Fin.prod_univ_two] using ht
    exact ⟨a, k₁ * nonsingInvUnit _ hdet * k₂, hh⟩
  · rintro ⟨a, k, hk⟩
    refine ⟨a, k, 1, 1, by rw [Ideal.span_singleton_one]; exact le_top, ?_⟩
    rw [hk, diagonal_one_one]; simp

/-- `T_r ⊆ T_{r+1}`. -/
theorem boundedElementaryDivisorSet_mono (r : ℕ) :
    boundedElementaryDivisorSet F r ⊆ boundedElementaryDivisorSet F (r + 1) :=
  fun _ ⟨a, k₁, k₂, t, ht, hh⟩ =>
    ⟨a, k₁, k₂, t, (Ideal.pow_le_pow_right (Nat.le_succ r)).trans ht, hh⟩

/-- The formula on `GL(2, F)`, tried with a point mass at some `g ∈ T_s` in place of the Haar
measure (for which no one-dimensional representation is square-integrable): the trivial
representation has the character `1`. -/
theorem character_pointMass [MeasurableSpace (GL (Fin 2) F)] (s : ℕ) (g : GL (Fin 2) F)
    (hg : g ∈ boundedElementaryDivisorSet F s) (h : GL (Fin 2) F) :
    character (Measure.dirac (g : GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)))
      (Representation.trivial ℂ (GL (Fin 2) F) ℂ) h = 1 := by
  set q : GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F) := QuotientGroup.mk g
  have hd : (Representation.trivial ℂ (GL (Fin 2) F) ℂ).HasFormalDegree (Measure.dirac q) 1 := by
    refine ⟨⟨⟨⟨JacquetLanglandsAdmissibleSanity.compactOpenBasis_generalLinearGroup F, fun _ =>
      ⟨⊤, isOpen_univ, fun _ _ => rfl⟩⟩, fun _ _ _ => inferInstance⟩, inferInstance,
      fun u₁ u₂ ũ₁ ũ₂ => ?_⟩, one_pos, fun u₁ u₂ ũ₁ ũ₂ => ?_⟩
    · exact integrable_const ((ũ₁ : Module.Dual ℂ ℂ) u₁ * (ũ₂ : Module.Dual ℂ ℂ) u₂)
    · change ∫ _, (ũ₁ : Module.Dual ℂ ℂ) u₁ * (ũ₂ : Module.Dual ℂ ℂ) u₂ ∂Measure.dirac q = _
      rw [integral_const, dual_apply_eq (ũ₁ : Module.Dual ℂ ℂ) u₁,
        dual_apply_eq (ũ₂ : Module.Dual ℂ ℂ) u₂, dual_apply_eq (ũ₁ : Module.Dual ℂ ℂ) u₂,
        dual_apply_eq (ũ₂ : Module.Dual ℂ ℂ) u₁]
      simp [measureReal_def]
      ring
  refine characterLimit_eq ⟨⟨stdForm, 1, isInvariantInnerProduct_stdForm _ fun _ => by simp,
    by simp [stdForm]⟩, fun B u _ hu => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop s] with r hr
  have hq : q ∈ boundedElementaryDivisorSetMod F r :=
    ⟨g, monotone_nat_of_le_succ (boundedElementaryDivisorSet_mono F) hr hg, rfl⟩
  have e : Representation.truncatedCoefficientIntegral (Measure.dirac q)
      (Representation.trivial ℂ (GL (Fin 2) F) ℂ) B u (boundedElementaryDivisorSetMod F r) h =
        ∫ _ in boundedElementaryDivisorSetMod F r, B u u ∂Measure.dirac q := rfl
  rw [e, setIntegral_const, hu, formalDegree_eq hd ⟨LinearMap.id, ⊤, isOpen_univ, fun _ _ => rfl⟩ 1
    one_ne_zero, measureReal_def, Measure.dirac_apply_of_mem hq]
  simp

/-- The Weyl element `w = (0 1; -1 0)` is not in `K₀`. -/
theorem weyl_not_mem_iwahori (g : GL (Fin 2) F)
    (hg : (g : Matrix (Fin 2) (Fin 2) F) = !![0, 1; -1, 0]) : g ∉ iwahori F := by
  rintro ⟨k, hk, rfl⟩
  have hk' : (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 ∈ 𝓂[F] := hk
  have h10 : (((k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 : 𝒪[F]) : F) = -1 := by
    simpa using congrFun (congrFun hg 1) 0
  have : (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 = -1 := Subtype.ext (by simpa using h10)
  rw [this] at hk'
  exact (IsLocalRing.mem_maximalIdeal _).1 hk' isUnit_one.neg

/-- Upper-triangular elements of `GL(2, 𝒪_F)` lie in `K₀`. -/
theorem mem_iwahoriIntegral_of_lower_zero (k : GL (Fin 2) 𝒪[F])
    (hk : (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 = 0) : k ∈ iwahoriIntegral F :=
  show (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 ∈ 𝓂[F] by rw [hk]; exact zero_mem _

/-- The diagonal entries of an element of `K₀` have a unit product. -/
lemma mul_diag_not_mem_of_mem_iwahoriIntegral {k : GL (Fin 2) 𝒪[F]} (hk : k ∈ iwahoriIntegral F) :
    (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 0 0 * (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 1 ∉ 𝓂[F] := by
  have hk' : (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 ∈ 𝓂[F] := hk
  intro had
  have hdet : (k : Matrix (Fin 2) (Fin 2) 𝒪[F]).det ∈ 𝓂[F] := by
    rw [det_fin_two]; exact sub_mem had (Ideal.mul_mem_left _ _ hk')
  exact (IsLocalRing.mem_maximalIdeal _).1 hdet (isUnits_det_units k)

/-- Bruhat decomposition for `K₀`: `GL(2, 𝒪_F) = K₀ ⊔ K₀ w K₀` with
`w = (0 1; -1 0)`, a disjoint union. -/
theorem iwahoriIntegral_bruhat (w : GL (Fin 2) 𝒪[F])
    (hw : (w : Matrix (Fin 2) (Fin 2) 𝒪[F]) = !![0, 1; -1, 0]) (k : GL (Fin 2) 𝒪[F]) :
    (k ∈ iwahoriIntegral F ∨
      ∃ k₁ ∈ iwahoriIntegral F, ∃ k₂ ∈ iwahoriIntegral F, k = k₁ * w * k₂) ∧
    ¬ (k ∈ iwahoriIntegral F ∧
      ∃ k₁ ∈ iwahoriIntegral F, ∃ k₂ ∈ iwahoriIntegral F, k = k₁ * w * k₂) := by
  refine ⟨?_, ?_⟩
  · by_cases hc : (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 ∈ 𝓂[F]
    · exact Or.inl hc
    right
    set a := (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 0 0
    set b := (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 0 1
    set c := (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0
    set d := (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 1
    have hcu : IsUnit c := by
      by_contra h; exact hc ((IsLocalRing.mem_maximalIdeal _).2 h)
    set u := hcu.unit
    have huc : ((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) * c = 1 := hcu.val_inv_mul
    have hD : IsUnit (k : Matrix (Fin 2) (Fin 2) 𝒪[F]).det := isUnits_det_units k
    have hdet : (k : Matrix (Fin 2) (Fin 2) 𝒪[F]).det = a * d - b * c := det_fin_two _
    refine ⟨nonsingInvUnit !![1, a * (u⁻¹ : 𝒪[F]ˣ); 0, 1] (by simp [det_fin_two_of]), ?_,
      nonsingInvUnit !![-c, -d; 0, -(k : Matrix (Fin 2) (Fin 2) 𝒪[F]).det * (u⁻¹ : 𝒪[F]ˣ)]
        (by
          rw [det_fin_two_of]
          convert hD using 1
          linear_combination (k : Matrix (Fin 2) (Fin 2) 𝒪[F]).det * huc), ?_, ?_⟩
    · show (!![1, a * (u⁻¹ : 𝒪[F]ˣ); 0, 1] : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 ∈ 𝓂[F]
      simp
    · show (!![-c, -d; 0, -(k : Matrix (Fin 2) (Fin 2) 𝒪[F]).det * (u⁻¹ : 𝒪[F]ˣ)] :
        Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 ∈ 𝓂[F]
      simp
    · refine Units.ext (Matrix.ext fun i j => ?_)
      rw [Units.val_mul, Units.val_mul, hw]
      fin_cases i <;> fin_cases j <;> simp [nonsingInvUnit, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (-a) * huc
      · linear_combination (-b) * huc + ((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) * hdet
      · rfl
      · rfl
  · rintro ⟨hk, k₁, hk₁, k₂, hk₂, rfl⟩
    have e10 : ((k₁ * w * k₂ : GL (Fin 2) 𝒪[F]) : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 =
        -((k₁ : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 1 * (k₂ : Matrix (Fin 2) (Fin 2) 𝒪[F]) 0 0) +
          (k₁ : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 * (k₂ : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 := by
      rw [Units.val_mul, Units.val_mul, hw]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h10 : (k₁ : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 ∈ 𝓂[F] := hk₁
    have hk' : ((k₁ * w * k₂ : GL (Fin 2) 𝒪[F]) : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 ∈ 𝓂[F] := hk
    rw [e10] at hk'
    have hda : (k₁ : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 1 * (k₂ : Matrix (Fin 2) (Fin 2) 𝒪[F]) 0 0 ∈
        𝓂[F] := by
      have := sub_mem (Ideal.mul_mem_right ((k₂ : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0) _ h10) hk'
      convert this using 1; ring
    rcases (IsLocalRing.maximalIdeal.isMaximal _).isPrime.mem_or_mem hda with h | h
    · exact mul_diag_not_mem_of_mem_iwahoriIntegral F hk₁ (Ideal.mul_mem_left _ _ h)
    · exact mul_diag_not_mem_of_mem_iwahoriIntegral F hk₂ (Ideal.mul_mem_right _ _ h)

/-- The trivial representation has the `K₀`-eigenvector `1` with `ω = 1`, `ω₀ = 1`. -/
theorem isIwahoriEigenvector_trivial (ϖ : 𝒪[F]) (hϖ : Irreducible ϖ) :
    IsIwahoriEigenvector ϖ 1 1 1 (Representation.trivial ℂ (GL (Fin 2) F) ℂ) 1 :=
  ⟨hϖ, one_ne_zero, fun _ _ _ _ _ _ => by simp, fun _ _ => by simp⟩

/-- The trivial representation has no `K₀`-eigenvector with Weyl eigenvalue `ω₀ = 2`. -/
theorem not_isIwahoriEigenvector_trivial_two (ϖ : 𝒪[F]) (hϖ : Irreducible ϖ) :
    ¬ IsIwahoriEigenvector ϖ 1 1 2 (Representation.trivial ℂ (GL (Fin 2) F) ℂ) 1 := by
  rintro ⟨-, -, -, hw⟩
  have hϖ0 : (ϖ : F) ≠ 0 := by exact_mod_cast hϖ.ne_zero
  have := hw (GeneralLinearGroup.mkOfDetNeZero !![0, 1; (ϖ : F), 0]
    (by simpa [det_fin_two_of] using hϖ0)) rfl
  norm_num at this

/-- The zero vector is never a `K₀`-eigenvector. -/
theorem not_isIwahoriEigenvector_zero {V : Type*} [AddCommGroup V] [Module ℂ V] (ϖ : 𝒪[F])
    (ω₁ ω₂ : 𝒪[F]ˣ →* ℂˣ) (ω₀ : ℂ) (π : Representation ℂ (GL (Fin 2) F) V) :
    ¬ IsIwahoriEigenvector ϖ ω₁ ω₂ ω₀ π 0 :=
  fun h => h.2.1 rfl

end LocalField

open ComplementaryLemmas.DepthZero in
/-- A supercuspidal representation of `GL(2, ℚ₂)`: the one induced from the sign character of
`GL(2, 𝔽₂) ≃ S₃`, extended to `ℚ₂^× GL(2, ℤ₂)`. If the image of `GL(2, ℤ₂)` has measure `1` modulo
the centre, then its formal degree is `1`, and at a matrix of order three its character is `1`, the
sign of a cycle of length three. -/
theorem character_supercuspidal_padic [MeasurableSpace (GL (Fin 2) ℚ_[2])]
    [BorelSpace (GL (Fin 2) ℚ_[2])] :
    ∃ μ : Measure (GL (Fin 2) ℚ_[2] ⧸ Subgroup.center (GL (Fin 2) ℚ_[2])), μ.IsHaarMeasure ∧
      μ (integersMod ℚ_[2]) = 1 ∧
      (supercuspidal ℚ_[2] (card_padicResidueField 2)).HasFormalDegree μ 1 ∧
      character μ (supercuspidal ℚ_[2] (card_padicResidueField 2))
        (incl (orderThree 𝒪[ℚ_[2]])) = 1 := by
  obtain ⟨μ, _, hμ⟩ := exists_measure ℚ_[2]
  exact ⟨μ, isHaarMeasure μ hμ, hμ, hasFormalDegree_supercuspidal _ μ hμ,
    character_supercuspidal _ μ hμ (orderOf_red_orderThree _)⟩

end DiscreteSeriesSanity

end
