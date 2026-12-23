import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section

/-- The characters `χ 1 = pr₂`, `χ ν = pr₁` (`ν ≠ 1`) of `u⁰ = ℚ × ℚ`. -/
def exampleChar (ν : ℤ) : (⊤ : Subalgebra ℚ (ℚ × ℚ)) →ₐ[ℚ] ℚ :=
  if ν = 1 then (AlgHom.snd ℚ ℚ ℚ).comp (⊤ : Subalgebra ℚ (ℚ × ℚ)).val
  else (AlgHom.fst ℚ ℚ ℚ).comp (⊤ : Subalgebra ℚ (ℚ × ℚ)).val

/-- The swapped characters `χ 1 = pr₁`, `χ ν = pr₂` (`ν ≠ 1`). -/
def exampleCharSwap (ν : ℤ) : (⊤ : Subalgebra ℚ (ℚ × ℚ)) →ₐ[ℚ] ℚ :=
  if ν = 1 then (AlgHom.fst ℚ ℚ ℚ).comp (⊤ : Subalgebra ℚ (ℚ × ℚ)).val
  else (AlgHom.snd ℚ ℚ ℚ).comp (⊤ : Subalgebra ℚ (ℚ × ℚ)).val

/-- The grading of `ℚ × ℚ` with `M_0 = ℚ × 0`, `M_1 = 0 × ℚ`, `M_ν = 0` otherwise. -/
def exampleGrading (ν : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if ν = 0 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  else if ν = 1 then LinearMap.range (LinearMap.inr ℚ ℚ ℚ) else ⊥

/-- `ℚ × ℚ`, graded with `M_0 = ℚ × 0` and `M_1 = 0 × ℚ`, is weight-compatible for the characters
`pr₁` on weight `0` and `pr₂` on weight `1`. -/
theorem isWeightGrading_example :
    Module.IsWeightGrading (⊤ : Subalgebra ℚ (ℚ × ℚ)) exampleChar exampleGrading := by
  intro ν x hx h
  unfold exampleGrading at hx
  unfold exampleChar
  split_ifs at hx ⊢ with h0 h1
  · omega
  · obtain ⟨a, rfl⟩ := hx
    ext <;> simp
  · obtain ⟨a, rfl⟩ := hx
    ext <;> simp
  · rw [Submodule.mem_bot] at hx
    subst hx
    simp

/-- With the characters swapped, the same grading is not weight-compatible. -/
theorem not_isWeightGrading_swap :
    ¬ Module.IsWeightGrading (⊤ : Subalgebra ℚ (ℚ × ℚ)) exampleCharSwap exampleGrading := by
  intro H
  have h := H 0 (1, 0) (by rw [exampleGrading, if_pos rfl]; exact ⟨1, rfl⟩)
    ⟨(1, 0), Algebra.mem_top⟩
  simp [exampleCharSwap] at h

/-- Degenerate: the zero family `M_ν = 0` is a weight grading for any characters. -/
theorem isWeightGrading_bot {X R U L : Type*} [CommRing R] [Ring U] [Algebra R U] [AddCommGroup L]
    [Module R L] [Module U L] (u0 : Subalgebra R U) (χ : X → u0 →ₐ[R] R) :
    Module.IsWeightGrading u0 χ (fun _ => (⊥ : Submodule R L)) := by
  intro ν x hx h
  simp [(Submodule.mem_bot R).1 hx]

/-- Degenerate: with `u⁰ = ⊥` (the scalars) every graded module lies in the category. -/
theorem weightGraded_bot {X R U : Type*} [DecidableEq X] [AddMonoid X] [CommRing R] [Ring U]
    [Algebra R U] (𝒜 : X → Submodule R U) [GradedAlgebra 𝒜]
    (χ : X → (⊥ : Subalgebra R U) →ₐ[R] R) (A : GradedModuleCat 𝒜) :
    GradedModuleCat.weightGraded 𝒜 ⊥ χ A := by
  intro ν x _ h
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 h.2
  obtain rfl : h = algebraMap R (⊥ : Subalgebra R U) r := Subtype.ext hr.symm
  simp [AlgHom.commutes, algebraMap_smul]

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

/-- `α(0) = 0` (the weight `0` is dominant). -/
theorem negIndicator_zero (α : ι) :
    P.negIndicator α 0 = 0 := by
  simp [negIndicator]

/-- `α(λ) = 0` for `λ` dominant (`⟨λ, α_j^∨⟩ ≥ 0` for the simple coroots of a base `b`)
and `α` positive (`α^∨` a sum of simple coroots of `b`). -/
theorem negIndicator_eq_zero_of_dominant [Fintype ι] (b : P.Base) (l : M)
    (hl : ∀ j ∈ b.support, 0 ≤ P.coroot' j l) (α : ι)
    (hα : P.coroot α ∈ AddSubmonoid.closure (P.coroot '' b.support)) :
    P.negIndicator α l = 0 := by
  have key : ∀ x ∈ AddSubmonoid.closure (P.coroot '' b.support), 0 ≤ P.toLinearMap l x := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact hl j hj
    | zero => simp
    | add x y _ _ hx hy => simpa using add_nonneg hx hy
  exact if_neg (not_lt.2 (key _ hα))

/-- `α(α) = 0`, since `⟨α, α^∨⟩ = 2`. -/
theorem negIndicator_root_self (α : ι) :
    P.negIndicator α (P.root α) = 0 := by
  simp [negIndicator, pairing_same]

/-- `α(-α) = 1`, since `⟨-α, α^∨⟩ = -2 < 0`. -/
theorem negIndicator_neg_root (α : ι) :
    P.negIndicator α (-P.root α) = 1 := by
  simp [negIndicator, pairing_same]

/-- `[K_α; 0] = 1` at `K_α = v_α` (the quantum integer `[1]`). -/
theorem quantumBracket_self_zero {K : Type*} [Field K] (v : ι → Kˣ) (α : ι)
    (hv : (v α : K) - ((v α)⁻¹ : Kˣ) ≠ 0) : quantumBracket v v α 0 = 1 := by
  simp only [quantumBracket, zpow_zero, mul_one]
  exact div_self hv

/-- `[1; 2] = v_α + v_α⁻¹` (the quantum integer `[2]`). -/
theorem quantumBracket_one_two {K : Type*} [Field K] (v : ι → Kˣ) (α : ι)
    (hv : (v α : K) - ((v α)⁻¹ : Kˣ) ≠ 0) :
    quantumBracket 1 v α 2 = v α + ((v α)⁻¹ : Kˣ) := by
  have hx : (v α : K) ≠ 0 := (v α).ne_zero
  simp only [quantumBracket, Pi.one_apply, one_mul, Units.val_inv_eq_inv_val, Units.val_mul,
    zpow_two] at hv ⊢
  rw [div_eq_iff hv]
  field_simp
  ring

/-- A helper weight-space family: `L = ℚ` concentrated in weight `0`. -/
def trivialWeights : M → Submodule ℚ ℚ := by
  classical exact fun ν => if ν = 0 then ⊤ else ⊥

namespace Base

variable {P} [Fintype ι] (b : P.Base)

/-- `d(μ, λ, α) = 1` when `⟨μ - λ, α^∨⟩ ≥ 0`. -/
theorem bracketRatio_of_nonneg {K : Type*} [Field K] (br : ι → ℤ → K) (μ ν : M) (α : ι)
    (h : 0 ≤ P.coroot' α (μ - ν)) : b.bracketRatio br μ ν α = 1 := by
  rw [bracketRatio, negIndicator, if_neg (not_lt.2 h), pow_zero]

/-- Case 1, `μ = λ - α`: `d(λ - α, λ, α) = (h_α + ⟨λ + ρ, α^∨⟩ - 2) / (h_α + ⟨λ + ρ, α^∨⟩)`. -/
theorem bracketRatio_cartanBracket_sub_root {K : Type*} [Field K] (h : ι → K) (ν : M) (α : ι) :
    b.bracketRatio (cartanBracket h) (ν - P.root α) ν α =
      (h α + ((b.shiftedPairing ν α - 2 : ℤ) : K)) / (h α + (b.shiftedPairing ν α : K)) := by
  have h1 : b.shiftedPairing (ν - P.root α) α = b.shiftedPairing ν α - 2 := by
    simp only [shiftedPairing, map_sub, root_coroot'_eq_pairing, pairing_same]
    ring
  have h2 : P.negIndicator α (ν - P.root α - ν) = 1 := by
    simp [negIndicator, pairing_same]
  rw [bracketRatio, h1, h2, pow_one]
  rfl

/-- The dot reflection `s_β·ν = ν - ⟨ν + ρ, β^∨⟩ β` lies in the rank-one orbit of `ν`. -/
theorem dotReflection_mem_rankOneDotOrbit (p : ℕ) (β : ι) (ν : M) :
    ν - b.shiftedPairing ν β • P.root β ∈ b.rankOneDotOrbit p β ν := by
  refine ⟨P.affineReflection β ((0 : ℤ) * p - b.rhoPairing β),
    Subgroup.subset_closure ⟨0, rfl⟩, ?_⟩
  simp only [affineReflection_apply, reflection_apply, shiftedPairing, zero_mul, zero_sub,
    add_smul, neg_smul]
  abel

omit [Fintype ι] in
/-- The weight `0` of the trivial module is extremal. -/
theorem isExtremalWeight_trivial_zero : b.IsExtremalWeight (trivialWeights (M := M)) 0 := by
  refine ⟨by simp [trivialWeights], 1, fun ν' hν' => ?_⟩
  have : ν' = 0 := by
    by_contra h
    simp [trivialWeights, h] at hν'
  subst this
  simp

omit [Fintype ι] in
/-- Non-instance: a simple root is not an extremal weight of the trivial module (not a weight). -/
theorem not_isExtremalWeight_trivial_root (i : ι) (_hi : i ∈ b.support) :
    ¬ b.IsExtremalWeight (trivialWeights (M := M)) (P.root i) := by
  rintro ⟨h, -⟩
  simp [trivialWeights, P.ne_zero i] at h

/-- With `L` the trivial module, the setup forces `μ = λ`. -/
theorem RankOneTranslationSetup.mu_eq_lam_of_trivial [DecidableEq M] {U : Type*} [Ring U]
    [Algebra ℚ U] {𝒜 : M → Submodule ℚ U} [GradedAlgebra 𝒜] {u0 : Subalgebra ℚ U}
    {χ : M → u0 →ₐ[ℚ] ℚ} {p : ℕ} [Module U ℚ] [IsScalarTower ℚ U ℚ]
    (S : b.RankOneTranslationSetup 𝒜 u0 χ p ℚ)
    (hS : S.wt = trivialWeights) : S.mu = S.lam := by
  have he := S.e_mem
  rw [hS] at he
  by_contra h
  have h' : S.mu - S.lam ≠ 0 := sub_ne_zero.2 h
  simp [trivialWeights, h'] at he
  exact S.e_ne_zero he

/-- `e` is a basis vector: it spans the extremal weight space `L_{μ-λ}`. -/
theorem RankOneTranslationSetup.span_e_eq_wt [DecidableEq M] {K U L : Type*} [Field K] [Ring U]
    [Algebra K U] {𝒜 : M → Submodule K U} [GradedAlgebra 𝒜] {u0 : Subalgebra K U}
    {χ : M → u0 →ₐ[K] K} {p : ℕ} [AddCommGroup L] [Module K L] [Module U L] [IsScalarTower K U L]
    [Module.Finite K L]
    (S : b.RankOneTranslationSetup 𝒜 u0 χ p L) : K ∙ S.e = S.wt (S.mu - S.lam) := by
  refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 S.e_mem) ?_
  rw [finrank_span_singleton S.e_ne_zero, S.finrank_wt]

/-- The arithmetic of the alcoves of `SL₂`: if `m'` lies in the closure of the facet of `m`, then no
other point of the orbit of `m'` lies between `m'` and its mirror image at `m`. -/
theorem eq_zero_of_facet {p : ℕ} {m m' c : ℤ} (h3 : 0 ≤ -c * (c + m' - m)) (hp : (p : ℤ) ∣ c ∨ (p : ℤ) ∣ c + m')
    (hf : ∀ n : ℤ, (m < n * p → m' ≤ n * p) ∧ (n * p < m → n * p ≤ m') ∧ (m = n * p → m' = n * p)) :
    c = 0 := by
  by_contra hc
  rcases hp with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hp0 : (0 : ℤ) < p := by
      refine (Nat.cast_nonneg p).lt_of_ne fun h => hc ?_
      rw [hr, ← h, zero_mul]
    have h1 : m = p * (m / p) + m % p := (Int.mul_ediv_add_emod m p).symm
    have h2 := Int.emod_nonneg m hp0.ne'
    have h4 := Int.emod_lt_of_pos m hp0
    obtain ⟨-, a1, a2⟩ := hf (m / p)
    obtain ⟨b1, -, -⟩ := hf (m / p + 1)
    have hcp : p ≤ |c| := Int.le_of_dvd (abs_pos.2 hc) ((dvd_abs _ _).2 ⟨r, hr⟩)
    have hmm : |m' - m| < p := by
      rw [abs_lt]
      rcases h2.eq_or_lt with h2 | h2
      · rw [a2 (by linarith)]; constructor <;> linarith
      · have := a1 (by linarith); have := b1 (by linarith); constructor <;> linarith
    rw [abs_lt] at hmm
    rcases lt_or_gt_of_ne hc with h | h
    · rw [abs_of_neg h] at hcp; nlinarith
    · rw [abs_of_pos h] at hcp; nlinarith
  · obtain ⟨a1, a2, a3⟩ := hf r
    have e : c = r * p - m' := by linarith
    rcases lt_trichotomy m (r * p) with h | h | h
    · have := a1 h
      have : 0 < c := lt_of_le_of_ne (by linarith) (Ne.symm hc)
      nlinarith
    · exact hc (by rw [e, a3 h, sub_self])
    · have := a2 h
      have : c < 0 := lt_of_le_of_ne (by linarith) hc
      nlinarith

omit [Fintype ι] in
/-- The cone `ℕΣ` holds no element with its negative but `0`. -/
theorem eq_zero_of_mem_closure_of_neg_mem {x : M}
    (h : x ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι)))
    (h' : -x ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι))) : x = 0 := by
  have key : ∀ y ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι)),
      ∃ f : ι → ℕ, y = ∑ i ∈ b.support, (f i : ℤ) • P.root i := by
    classical
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      exact ⟨Pi.single i 1, by simp [Pi.single_apply, show i ∈ b.support from hi]⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨f, rfl⟩ := hy
      obtain ⟨g, rfl⟩ := hz
      exact ⟨f + g, by simp [add_smul, Finset.sum_add_distrib]⟩
  obtain ⟨f, hf⟩ := key x h
  obtain ⟨g, hg⟩ := key _ h'
  have h0 := linearIndepOn_finset_iff.1 b.linearIndepOn_root (fun i => (f i : ℤ) + g i) <| by
    simp only [add_smul, Finset.sum_add_distrib, ← hf, ← hg, add_neg_cancel]
  rw [hf]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := h0 i hi
  rw [show (f i : ℤ) = 0 by omega, zero_smul]

omit [Fintype ι] in
/-- Two integral multiples of a root that lie in the cone `ℕΣ` do not have opposite signs. -/
theorem mul_nonneg_of_smul_root_mem_closure {k : ι} {m n : ℤ}
    (hm : m • P.root k ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι)))
    (hn : n • P.root k ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι))) : 0 ≤ m * n := by
  by_contra! h
  have key : (m * n) • P.root k = 0 := by
    rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine b.eq_zero_of_mem_closure_of_neg_mem ?_ ?_
      · have := AddSubmonoid.nsmul_mem _ hn m.toNat
        rwa [← natCast_zsmul, Int.toNat_of_nonneg h1.le, smul_smul] at this
      · have := AddSubmonoid.nsmul_mem _ hm (-n).toNat
        rwa [← natCast_zsmul, Int.toNat_of_nonneg (by omega), smul_smul, neg_mul, mul_comm,
          neg_smul] at this
    · refine b.eq_zero_of_mem_closure_of_neg_mem ?_ ?_
      · have := AddSubmonoid.nsmul_mem _ hm n.toNat
        rwa [← natCast_zsmul, Int.toNat_of_nonneg h2.le, smul_smul, mul_comm] at this
      · have := AddSubmonoid.nsmul_mem _ hn (-m).toNat
        rwa [← natCast_zsmul, Int.toNat_of_nonneg (by omega), smul_smul, neg_mul,
          neg_smul] at this
  have h2 := congrArg (P.coroot' k) key
  rw [map_smul, map_zero, root_coroot'_eq_pairing, pairing_same, smul_eq_mul] at h2
  omega

open scoped Pointwise in
omit [Fintype ι] in
/-- An extremal weight is conjugate to a weight of `L` that lies above all others. -/
theorem IsExtremalWeight.exists_highest {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {wt : M → Submodule R L} {ν : M} (h : b.IsExtremalWeight wt ν) :
    ∃ w : P.weylGroup, wt (w • ν) ≠ ⊥ ∧ ∀ ν', wt ν' ≠ ⊥ →
      w • ν - ν' ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι)) := by
  obtain ⟨h, w, hw⟩ := h
  refine ⟨w, ?_, hw⟩
  have := MulAction.mem_stabilizer_iff.1 w.2
  have h2 : (w : P.weylGroup) • ν ∈ (w : P.weylGroup) • {ν' | wt ν' ≠ ⊥} :=
    Set.smul_mem_smul_set h
  rwa [this] at h2

open scoped Pointwise in
omit [Fintype ι] in
/-- If the Weyl group permutes the weights of `L`, as in the source, then the extremal weights are
the conjugates of the highest weight. -/
theorem isExtremalWeight_iff {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {wt : M → Submodule R L} (hL : ∀ (w : P.weylGroup) ν, wt (w • ν) ≠ ⊥ ↔ wt ν ≠ ⊥) {ν : M} :
    b.IsExtremalWeight wt ν ↔ ∃ η, wt η ≠ ⊥ ∧
      (∀ ν', wt ν' ≠ ⊥ → η - ν' ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι))) ∧
        ∃ w : P.weylGroup, w • η = ν := by
  constructor
  · intro h
    obtain ⟨w, h1, h2⟩ := h.exists_highest
    exact ⟨w • ν, h1, h2, w⁻¹, inv_smul_smul _ _⟩
  · rintro ⟨η, h, hη, w, rfl⟩
    refine ⟨(hL _ _).2 h, ⟨w⁻¹, ?_⟩, fun ν' hν' => ?_⟩
    · refine MulAction.mem_stabilizer_iff.2 (Set.ext fun ν' => ?_)
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      exact hL _ _
    · have e := hη _ hν'
      rwa [← inv_smul_smul w η] at e

/-- The group generated by the `s_{β,rp}` moves a weight `ν` to `ν + c β`, where `c` or
`c + ⟨ν + ρ, β^∨⟩` is a multiple of `p`. -/
theorem exists_add_smul_of_mem_rankOneDotOrbit {p : ℕ} {β : ι} {ν μ : M}
    (h : μ ∈ b.rankOneDotOrbit p β ν) :
    ∃ c : ℤ, μ = ν + c • P.root β ∧ ((p : ℤ) ∣ c ∨ (p : ℤ) ∣ c + b.shiftedPairing ν β) := by
  obtain ⟨w, hw, rfl⟩ := h
  have shift : ∀ (v : M) (c : ℤ), b.shiftedPairing (v + c • P.root β) β =
      b.shiftedPairing v β + 2 * c := fun v c => by
    simp only [shiftedPairing, map_add, map_smul, root_coroot'_eq_pairing, pairing_same,
      smul_eq_mul]
    ring
  induction hw using Subgroup.closure_induction generalizing ν with
  | mem w hw =>
    obtain ⟨r, rfl⟩ := hw
    refine ⟨r * p - b.shiftedPairing ν β, ?_, .inr ⟨r, by ring⟩⟩
    rw [affineReflection_apply, reflection_apply, shiftedPairing]
    module
  | one => exact ⟨0, by simp, .inl (dvd_zero _)⟩
  | mul v w _ _ hv hw =>
    obtain ⟨c, hc, h⟩ := hw (ν := ν)
    obtain ⟨d, hd, h'⟩ := hv (ν := w ν)
    rw [hc, shift] at h'
    refine ⟨c + d, ?_, ?_⟩
    · change v (w ν) = _
      rw [hd, hc, add_smul, add_assoc]
    · rcases h with ⟨r, h⟩ | ⟨r, h⟩ <;> rcases h' with ⟨s, h'⟩ | ⟨s, h'⟩
      · exact .inl ⟨r + s, by linear_combination h + h'⟩
      · exact .inr ⟨s - r, by linear_combination h' - h⟩
      · exact .inr ⟨r + s, by linear_combination h + h'⟩
      · exact .inl ⟨s - r, by linear_combination h' - h⟩
  | inv w _ hw =>
    obtain ⟨c, hc, h⟩ := hw (ν := w⁻¹ ν)
    have e : w (w⁻¹ ν) = ν := w.apply_symm_apply ν
    rw [e] at hc
    refine ⟨-c, ?_, ?_⟩
    · rw [neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq, ← hc]
    · have h2 := shift (w⁻¹ ν) c
      rw [← hc] at h2
      rcases h with ⟨r, h⟩ | ⟨r, h⟩
      · exact .inl ⟨-r, by linear_combination -h⟩
      · exact .inr ⟨r, by linear_combination h + h2⟩

/-- If the Weyl group permutes the weights of `L`, as it does in the source, then `μ - λ` is the
only weight of `L` that carries `λ` into the orbit `Γ` of `μ`. -/
theorem RankOneTranslationSetup.eq_sub_of_add_mem_orbits [DecidableEq M] {K U L : Type*} [Field K]
    [Ring U] [Algebra K U] {𝒜 : M → Submodule K U} [GradedAlgebra 𝒜] {u0 : Subalgebra K U}
    {χ : M → u0 →ₐ[K] K} {p : ℕ} [AddCommGroup L] [Module K L] [Module U L] [IsScalarTower K U L]
    [Module.Finite K L] (S : b.RankOneTranslationSetup 𝒜 u0 χ p L)
    (hL : ∀ (w : P.weylGroup) ν, S.wt (w • ν) ≠ ⊥ ↔ S.wt ν ≠ ⊥) {ν : M} (hν : S.wt ν ≠ ⊥)
    (h : S.lam + ν ∈ S.orbits.2) : ν = S.mu - S.lam := by
  unfold orbits at h
  split_ifs at h with hB
  swap
  · rw [← Set.mem_singleton_iff.1 h, add_sub_cancel_left]
  obtain ⟨c, hc, hp⟩ := b.exists_add_smul_of_mem_rankOneDotOrbit h
  replace hc : ν = S.mu - S.lam + c • P.root S.β := by rw [← eq_sub_iff_add_eq'] at hc; rw [hc]; abel
  obtain ⟨w, -, hw⟩ := S.extremal.exists_highest
  set m := b.shiftedPairing S.lam S.β with hm
  set m' := b.shiftedPairing S.mu S.β with hm'
  have hd : P.coroot' S.β ν = m' - m + 2 * c := by
    rw [hc, hm, hm']
    simp only [shiftedPairing, map_add, map_sub, map_smul, root_coroot'_eq_pairing, pairing_same,
      smul_eq_mul]
    ring
  -- both `w ν` and `w s_β ν` lie below `w (μ - λ)`
  have h1 := hw _ ((hL w _).2 hν)
  have h2 := hw _ ((hL w _).2 ((hL (weylGroup.ofIdx P S.β) _).2 hν))
  have e1 : w • (S.mu - S.lam) - w • ν = (-c) • P.root (P.weylGroupToPerm w S.β) := by
    rw [← smul_sub, ← weylGroup_apply_root, hc, smul_comm (-c) w]
    congr 1
    module
  have e2 : w • (S.mu - S.lam) - w • weylGroup.ofIdx P S.β • ν =
      (c + m' - m) • P.root (P.weylGroupToPerm w S.β) := by
    have : weylGroup.ofIdx P S.β • ν = ν - (m' - m + 2 * c) • P.root S.β := by
      rw [← hd]; exact reflection_apply P S.β ν
    rw [← smul_sub, ← weylGroup_apply_root, this, hc, smul_comm (c + m' - m) w]
    congr 1
    module
  rw [e1] at h1
  rw [e2] at h2
  have h3 := b.mul_nonneg_of_smul_root_mem_closure h1 h2
  rw [hc, eq_zero_of_facet h3 hp (S.facet hB), zero_smul, add_zero]

end Base

end RootPairing

namespace RootPairing.Sl2Prep

/-- `ℤˣ = {1, -1}`. -/
theorem units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
theorem isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℤ`, for `c ≠ 0`. -/
def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

@[simp] theorem unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

/-- The root datum of `SL₂`: `X = Y = ℤ`, roots `±2`, coroots `±1`, indexed by `ℤˣ`. -/
def sl2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp only [unitsScale_apply,
      Units.val_one, mul_one, LinearMap.mul_apply_apply, Units.val_neg, Int.reduceNeg, mul_neg,
      map_neg, LinearMap.neg_apply, neg_neg]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceMul, Int.reduceSub, Equiv.neg_apply, Units.val_neg,
        Int.reduceNeg, mul_neg, map_neg, LinearMap.neg_apply, neg_mul, sub_neg_eq_add,
        Int.reduceAdd, neg_neg]
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceSub, Equiv.neg_apply, Units.val_neg, Int.reduceNeg, mul_neg,
        sub_neg_eq_add, Int.reduceAdd, neg_neg, map_neg, LinearMap.neg_apply]

theorem sl2_root (u : ℤˣ) : sl2.root u = 2 * u := by simp only [sl2, unitsScale_apply]

theorem sl2_coroot' (u : ℤˣ) (x : ℤ) : sl2.coroot' u x = x * u := by simp only [sl2,
    LinearMap.flip_apply, unitsScale_apply, one_mul, LinearMap.mul_apply_apply]

theorem sl2_pairing (u v : ℤˣ) : sl2.pairing u v = 2 * u * v := by
  rw [← root_coroot_eq_pairing]; simp only [sl2, unitsScale_apply, one_mul,
      LinearMap.mul_apply_apply, mul_assoc]

/-- The base `{α}`, `α = 2`, of `sl2`. -/
def sl2Base : sl2.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true])
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, one_ne_zero, not_false_eq_true])
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)

theorem sl2Base_isPos_one : sl2Base.IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

theorem sl2Base_not_isPos_neg_one : ¬ sl2Base.IsPos (-1) := by
  rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base) (f := fun _ => -1) ?_] <;>
    simp only [sl2, sl2Base, Int.reduceNeg, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_singleton, Int.nsmul_eq_mul, Nat.cast_one, mul_one, Int.neg_pos, Int.reduceLT,
        not_false_eq_true, unitsScale_apply, Units.val_neg, Units.val_one, mul_neg,
        Int.zsmul_eq_mul, neg_mul, one_mul, Finset.sum_singleton]

theorem sl2Base_isPos_iff (u : ℤˣ) : sl2Base.IsPos u ↔ u = 1 := by
  rcases units_int_cases u with rfl | rfl
  · exact iff_of_true sl2Base_isPos_one rfl
  · exact iff_of_false sl2Base_not_isPos_neg_one (by decide)

theorem sl2Base_filter_isPos {d : DecidablePred sl2Base.IsPos} :
    @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
  ext u
  rw [Finset.mem_filter, sl2Base_isPos_iff, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem sl2_rhoPairing (u : ℤˣ) : sl2Base.rhoPairing u = u := by
  rw [Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton, sl2_pairing]
  rcases units_int_cases u with rfl | rfl <;> norm_num

theorem sl2_shiftedPairing (μ : ℤ) (u : ℤˣ) : sl2Base.shiftedPairing μ u = (μ + 1) * u := by
  rw [Base.shiftedPairing, sl2_coroot', sl2_rhoPairing]; ring

/-- The weight spaces of the natural representation: `L_1 = ℚ × 0`, `L_{-1} = 0 × ℚ`. -/
def natWt (ν : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if ν = 1 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  else if ν = -1 then LinearMap.range (LinearMap.inr ℚ ℚ ℚ) else ⊥

/-- `u⁰ = ℚ × ℚ` acting diagonally on `ℚ²`, as a subalgebra of `u = End ℚ ℚ²`. -/
def natCartan : Subalgebra ℚ (Module.End ℚ (ℚ × ℚ)) := (Algebra.lmul ℚ (ℚ × ℚ)).range

/-- `u⁰ ≅ ℚ × ℚ`. -/
def natCartanEquiv : (ℚ × ℚ) ≃ₐ[ℚ] natCartan :=
  AlgEquiv.ofInjective _ (Algebra.lmul_injective (R := ℚ) (A := ℚ × ℚ))

/-- The characters of `u⁰`: `pr₂` on the weight `-1`, `pr₁` otherwise (on the weight `1`). -/
def natChar (ν : ℤ) : natCartan →ₐ[ℚ] ℚ :=
  if ν = -1 then (AlgHom.snd ℚ ℚ ℚ).comp natCartanEquiv.symm.toAlgHom
  else (AlgHom.fst ℚ ℚ ℚ).comp natCartanEquiv.symm.toAlgHom

theorem natCartan_elim (h : natCartan) : h = natCartanEquiv (natCartanEquiv.symm h) := by simp

/-- `ℚ² = L_1 ⊕ L_{-1}`. -/
theorem natWt_isInternal : DirectSum.IsInternal natWt := by
  have hle : ∀ i j : ℤ, j ≠ i → i = 1 ∨ i = -1 → natWt j ≤ natWt (-i) := by
    intro i j hji hi
    unfold natWt
    rcases hi with rfl | rfl <;> split_ifs <;>
      first | (exfalso; omega) | exact le_rfl | exact bot_le
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro i
    by_cases hi : i = 1 ∨ i = -1
    · refine Disjoint.mono_right (iSup₂_le fun j hj => hle i j hj hi) ?_
      rcases hi with rfl | rfl
      · simpa [natWt] using LinearMap.disjoint_inl_inr
      · simpa [natWt] using (LinearMap.disjoint_inl_inr (R := ℚ) (M := ℚ) (M₂ := ℚ)).symm
    · rw [not_or] at hi
      simp [natWt, hi.1, hi.2]
  · refine eq_top_iff.2 ?_
    rw [← LinearMap.sup_range_inl_inr]
    exact sup_le (le_iSup_of_le 1 (by simp [natWt])) (le_iSup_of_le (-1) (by simp [natWt]))

instance natWt_decomposition : DirectSum.Decomposition natWt :=
  natWt_isInternal.chooseDecomposition

/-- The degree-`ν` endomorphisms of `ℚ²`: those carrying `L_j` into `L_{ν + j}` for every `j`. -/
def natDeg (ν : ℤ) : Submodule ℚ (Module.End ℚ (ℚ × ℚ)) where
  carrier := {a | ∀ j, ∀ x ∈ natWt j, a x ∈ natWt (ν + j)}
  add_mem' ha hb j x hx := Submodule.add_mem _ (ha j x hx) (hb j x hx)
  zero_mem' _ _ _ := Submodule.zero_mem _
  smul_mem' c _ ha j x hx := Submodule.smul_mem _ c (ha j x hx)

instance natDeg_gradedSMul : SetLike.GradedSMul natDeg natWt where
  smul_mem _ _ _ _ ha hx := ha _ _ hx

/-- `1 ∈ natDeg 0` and `natDeg i * natDeg j ⊆ natDeg (i + j)`. -/
instance natDeg_gradedMonoid : SetLike.GradedMonoid natDeg where
  one_mem j x hx := by simpa using hx
  mul_mem i j a b ha hb k x hx := by
    rw [add_assoc]
    exact ha _ _ (hb k x hx)

/-- The projection onto `L_1 = ℚ × 0` along `L_{-1}`. -/
def natP₁ : Module.End ℚ (ℚ × ℚ) := (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)

/-- The projection onto `L_{-1} = 0 × ℚ` along `L_1`. -/
def natP₂ : Module.End ℚ (ℚ × ℚ) := (LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)

/-- The Cartan element `H = diag(1, -1)`, acting on `L_j` by `j`. -/
def natH : Module.End ℚ (ℚ × ℚ) := natP₁ - natP₂

theorem natH_apply_of_mem {j : ℤ} {x : ℚ × ℚ} (hx : x ∈ natWt j) : natH x = (j : ℚ) • x := by
  unfold natWt at hx
  split_ifs at hx with h1 h2
  · subst h1; obtain ⟨c, rfl⟩ := hx; ext <;> simp [natH, natP₁, natP₂]
  · subst h2; obtain ⟨c, rfl⟩ := hx; ext <;> simp [natH, natP₁, natP₂]
  · rw [Submodule.mem_bot] at hx; subst hx; simp

/-- `ad H : a ↦ H a - a H` on `u = End ℚ ℚ²`. -/
def natAdH : Module.End ℚ (Module.End ℚ (ℚ × ℚ)) :=
  LinearMap.mulLeft ℚ natH - LinearMap.mulRight ℚ natH

/-- Degree-`ν` endomorphisms are `ad H`-eigenvectors of eigenvalue `ν`. -/
theorem natDeg_le_eigenspace (ν : ℤ) : natDeg ν ≤ Module.End.eigenspace natAdH (ν : ℚ) := by
  intro a ha
  rw [Module.End.mem_eigenspace_iff]
  have key : ∀ x ∈ ⨆ j, natWt j, natAdH a x = ((ν : ℚ) • a) x := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem j x hx =>
      simp only [natAdH, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        Module.End.mul_apply, natH_apply_of_mem hx, natH_apply_of_mem (ha j x hx), map_smul,
        LinearMap.smul_apply]
      push_cast
      rw [add_smul, add_sub_cancel_right]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  exact LinearMap.ext fun x => key x (natWt_isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top)

theorem natP₁_add_natP₂ : natP₁ + natP₂ = 1 := by
  ext <;> simp [natP₁, natP₂]

theorem natP₁_mul_mem (a : Module.End ℚ (ℚ × ℚ)) : natP₁ * a * natP₁ ∈ natDeg 0 := by
  intro j x hx
  unfold natWt at hx ⊢
  split_ifs at hx ⊢ <;> first
    | (exfalso; omega)
    | (rw [Submodule.mem_bot] at hx; subst hx; simp)
    | (obtain ⟨c, rfl⟩ := hx; exact ⟨_, rfl⟩)
    | (obtain ⟨c, rfl⟩ := hx; simp [natP₁, Prod.mk_zero_zero])

theorem natP₂_mul_mem (a : Module.End ℚ (ℚ × ℚ)) : natP₂ * a * natP₂ ∈ natDeg 0 := by
  intro j x hx
  unfold natWt at hx ⊢
  split_ifs at hx ⊢ <;> first
    | (exfalso; omega)
    | (rw [Submodule.mem_bot] at hx; subst hx; simp)
    | (obtain ⟨c, rfl⟩ := hx; exact ⟨_, rfl⟩)
    | (obtain ⟨c, rfl⟩ := hx; simp [natP₂, Prod.mk_zero_zero])

theorem natP₁_mul_natP₂_mem (a : Module.End ℚ (ℚ × ℚ)) : natP₁ * a * natP₂ ∈ natDeg 2 := by
  intro j x hx
  unfold natWt at hx ⊢
  split_ifs at hx ⊢ <;> first
    | (exfalso; omega)
    | (rw [Submodule.mem_bot] at hx; subst hx; simp)
    | (obtain ⟨c, rfl⟩ := hx; exact ⟨_, rfl⟩)
    | (obtain ⟨c, rfl⟩ := hx; simp [natP₁, natP₂, Prod.mk_zero_zero])

theorem natP₂_mul_natP₁_mem (a : Module.End ℚ (ℚ × ℚ)) : natP₂ * a * natP₁ ∈ natDeg (-2) := by
  intro j x hx
  unfold natWt at hx ⊢
  split_ifs at hx ⊢ <;> first
    | (exfalso; omega)
    | (rw [Submodule.mem_bot] at hx; subst hx; simp)
    | (obtain ⟨c, rfl⟩ := hx; exact ⟨_, rfl⟩)
    | (obtain ⟨c, rfl⟩ := hx; simp [natP₁, natP₂, Prod.mk_zero_zero])

/-- `u = ⊕_ν natDeg ν` (`= natDeg (-2) ⊕ natDeg 0 ⊕ natDeg 2`). -/
theorem natDeg_isInternal : DirectSum.IsInternal natDeg := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (((Module.End.eigenspaces_iSupIndep natAdH).comp Int.cast_injective).mono
      natDeg_le_eigenspace) ?_
  refine eq_top_iff.2 fun a _ => ?_
  have ha : a = natP₁ * a * natP₁ + natP₂ * a * natP₂ + natP₁ * a * natP₂ + natP₂ * a * natP₁ :=
    calc a = (natP₁ + natP₂) * a * (natP₁ + natP₂) := by rw [natP₁_add_natP₂, one_mul, mul_one]
      _ = _ := by simp only [add_mul, mul_add]; abel
  rw [ha]
  exact add_mem (add_mem (add_mem (Submodule.mem_iSup_of_mem 0 (natP₁_mul_mem a))
    (Submodule.mem_iSup_of_mem 0 (natP₂_mul_mem a)))
    (Submodule.mem_iSup_of_mem 2 (natP₁_mul_natP₂_mem a)))
    (Submodule.mem_iSup_of_mem (-2) (natP₂_mul_natP₁_mem a))

instance natDeg_decomposition : DirectSum.Decomposition natDeg :=
  natDeg_isInternal.chooseDecomposition

/-- `u = End ℚ ℚ²` is an `X`-graded algebra, graded by the degree of an endomorphism. -/
instance natDeg_gradedAlgebra : GradedAlgebra natDeg :=
  { natDeg_gradedMonoid, natDeg_decomposition with }

theorem finrank_natWt_one : Module.finrank ℚ (natWt 1) = 1 := by
  rw [show natWt 1 = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) by simp [natWt],
    LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]

end RootPairing.Sl2Prep

namespace RootPairing.Sl2Prep

/-- The natural representation is weight-compatible: `u⁰` acts on `L_{±1}` by `χ (±1)`. -/
theorem natWt_isWeightGrading : Module.IsWeightGrading natCartan natChar natWt := by
  intro ν x hx h
  rw [natCartan_elim h]
  generalize natCartanEquiv.symm h = a
  have hcoe : ((natCartanEquiv a : natCartan) : Module.End ℚ (ℚ × ℚ)) = Algebra.lmul ℚ _ a :=
    AlgEquiv.ofInjective_apply _ _ a
  rw [Module.End.smul_def, hcoe]
  unfold natWt at hx
  unfold natChar
  split_ifs at hx ⊢
  all_goals first
    | (exfalso; omega)
    | (obtain ⟨c, rfl⟩ := hx; ext <;> simp)

/-- The §11 data for `sl₂`, `p = 3`, situation (B): `β = α`, `λ = 0`, `μ = 1` (in the upper closure
of the facet of `0`, `⟨λ + ρ, α^∨⟩ = 1`, `⟨μ + ρ, α^∨⟩ = 2`), `L = ℚ²` the natural representation
of extremal weight `μ - λ = 1` (weights `±1`, `u` graded non-trivially), `e = (1, 0)` its highest
weight vector.
Catalogue: rt-con-rank-one-translation-setup. -/
def sl2Setup_prepWitness :
    sl2Base.RankOneTranslationSetup natDeg natCartan natChar 3 (ℚ × ℚ) where
  β := 1
  isPos := sl2Base_isPos_one
  lam := 0
  mu := 1
  rankOne := true
  facet _ n := by
    simp only [sl2_shiftedPairing, Units.val_one, mul_one, Nat.cast_ofNat]
    omega
  wt := natWt
  compatible := natWt_isWeightGrading
  extremal := by
    refine ⟨?_, 1, fun ν' hν' => ?_⟩
    · intro h
      have hm : ((1 : ℚ), (0 : ℚ)) ∈ natWt (1 - 0) := by simp [natWt]
      rw [h, Submodule.mem_bot] at hm
      simp at hm
    · rw [one_smul, sub_zero]
      unfold natWt at hν'
      split_ifs at hν' with h1 h2
      · subst h1; simp
      · subst h2
        exact AddSubmonoid.subset_closure ⟨1, by simp [sl2Base], by rw [sl2_root]; rfl⟩
      · exact absurd rfl hν'
  finrank_wt := finrank_natWt_one
  e := (1, 0)
  e_mem := by simp [natWt]
  e_ne_zero := by simp

/-- Non-degeneracy: in the `sl₂` setup `μ ≠ λ`, so `L` is not the trivial module (contrast
`RankOneTranslationSetup.mu_eq_lam_of_trivial`).
Catalogue: rt-con-rank-one-translation-setup. -/
theorem sl2Setup_prepWitness_mu_ne_lam : sl2Setup_prepWitness.mu ≠ sl2Setup_prepWitness.lam := by
  show (1 : ℤ) ≠ 0
  norm_num

/-- The Weyl group of `SL₂` acts on the weights by signs. -/
theorem sl2_weylGroup_smul (w : sl2.weylGroup) (ν : ℤ) : w • ν = ν ∨ w • ν = -ν := by
  obtain ⟨w, hw⟩ := w
  refine weylGroup.induction sl2 (pred := fun w _ => ∀ ν : ℤ, w • ν = ν ∨ w • ν = -ν)
    (fun i ν => .inr ?_) (fun ν => .inl (one_smul _ ν)) (fun v w _ _ hv hw ν => ?_) hw ν
  · change sl2.reflection i ν = -ν
    rw [reflection_apply, sl2_coroot', sl2_root]
    rcases units_int_cases i with rfl | rfl <;> simp <;> ring
  · rw [mul_smul]
    rcases hw ν with h | h <;> rw [h]
    · exact hv ν
    · rw [or_comm, ← neg_inj, neg_neg]
      simpa [neg_eq_iff_eq_neg] using hv (-ν)

/-- The weights `±1` of the natural representation are permuted by the Weyl group. -/
theorem natWt_smul_ne_bot (w : sl2.weylGroup) (ν : ℤ) : natWt (w • ν) ≠ ⊥ ↔ natWt ν ≠ ⊥ := by
  have h : ∀ ν, natWt ν ≠ ⊥ ↔ ν = 1 ∨ ν = -1 := fun ν => by
    unfold natWt
    split_ifs with h1 h2
    · exact iff_of_true (fun h => one_ne_zero (congrArg Prod.fst
        (LinearMap.congr_fun (LinearMap.range_eq_bot.1 h) (1 : ℚ)))) (.inl h1)
    · exact iff_of_true (fun h => one_ne_zero (congrArg Prod.snd
        (LinearMap.congr_fun (LinearMap.range_eq_bot.1 h) (1 : ℚ)))) (.inr h2)
    · simp [h1, h2]
  rw [h, h]
  rcases sl2_weylGroup_smul w ν with e | e
  · rw [e]
  · rw [e]; omega

/-- In the `sl₂` setup `1` is the only weight of `L` that carries `λ = 0` into the orbit of `μ`. -/
theorem sl2Setup_prepWitness_unique {ν : ℤ} (hν : natWt ν ≠ ⊥)
    (h : (0 : ℤ) + ν ∈ sl2Setup_prepWitness.orbits.2) : ν = 1 :=
  sl2Setup_prepWitness.eq_sub_of_add_mem_orbits sl2Base natWt_smul_ne_bot hν h

/-- The middle weight of a module of `SL₂` with the weights `-1, -3, -5` is not extremal, although
`3 = s(-3)` lies above all of them: `3` is no weight. -/
theorem not_isExtremalWeight_middle {L : Type*} [AddCommGroup L] [Module ℚ L]
    {wt : ℤ → Submodule ℚ L} (h : ∀ ν, wt ν ≠ ⊥ ↔ ν = -1 ∨ ν = -3 ∨ ν = -5) :
    ¬ sl2Base.IsExtremalWeight wt (-3) := by
  intro he
  obtain ⟨w, hw, hle⟩ := he.exists_highest
  have e : w • (-3 : ℤ) = -3 := by
    rcases sl2_weylGroup_smul w (-3) with e | e
    · exact e
    · rw [e, h] at hw; omega
  have h1 := hle (-1) ((h _).2 (.inl rfl))
  rw [e] at h1
  have h2 := sl2Base.mul_nonneg_of_smul_root_mem_closure (k := 1) (m := -1) (n := 1)
    (by rw [sl2_root]; exact h1) (by
      rw [one_smul]
      exact AddSubmonoid.subset_closure ⟨1, by simp [sl2Base], rfl⟩)
  omega

/-- The integers `d_α` of `SL₂`: `d_{±α} = 1`.
Catalogue: rt-def-function-d. -/
def sl2Symmetriser : sl2.RootSymmetriser :=
  { d := fun _ ↦ 1
    symm := fun u v ↦ by simp only [sl2_pairing, Nat.cast_one, one_mul]; ring
    exists_one := fun u ↦ ⟨u, by rw [pairing_same]; norm_num, rfl⟩ }

end RootPairing.Sl2Prep

namespace RootOfUnityRepresentationFallback

open RootPairing RootPairing.Sl2Prep

/-- The unit `2` of `ℚ`. -/
def twoUnit : ℚˣ := Units.mk0 2 two_ne_zero

/-- `[K_α; 0] = 1` at `K_α = v_α = 2` over `ℚ` (guard `2 - 2⁻¹ ≠ 0` holds), which differs from the
fallback `0`. -/
theorem quantumBracket_test :
    quantumBracket (fun _ : Unit => twoUnit) (fun _ => twoUnit) () 0 = 1 ∧
      quantumBracket (fun _ : Unit => twoUnit) (fun _ => twoUnit) () 0 ≠ 0 := by
  have h : quantumBracket (fun _ : Unit => twoUnit) (fun _ => twoUnit) () 0 = 1 :=
    quantumBracket_self_zero _ () (by norm_num [twoUnit])
  exact ⟨h, by rw [h]; exact one_ne_zero⟩

/-- Case 1 for `SL₂`, `h = 0`, `λ = 0`, `μ = λ - α = -2`: `d(-2, 0, α) = [-1] / [1] = -1` (guard
`[1] = 1 ≠ 0` holds), which differs from the fallback `0 ^ α(-2) = 0`. -/
theorem bracketRatio_test :
    sl2Base.bracketRatio (cartanBracket fun _ => (0 : ℚ)) (-2) 0 1 = -1 ∧
      sl2Base.bracketRatio (cartanBracket fun _ => (0 : ℚ)) (-2) 0 1 ≠
        (0 : ℚ) ^ sl2.negIndicator 1 ((-2 : ℤ) - 0) := by
  have hn : sl2.negIndicator 1 ((-2 : ℤ) - 0) = 1 := by
    rw [negIndicator, sl2_coroot']
    norm_num
  have h : sl2Base.bracketRatio (cartanBracket fun _ => (0 : ℚ)) (-2) 0 1 = -1 := by
    rw [Base.bracketRatio, hn, pow_one, sl2_shiftedPairing, sl2_shiftedPairing]
    norm_num [cartanBracket]
  exact ⟨h, by rw [h, hn]; norm_num⟩

end RootOfUnityRepresentationFallback

namespace RootOfUnityRepresentationFrac

/-- `u - u⁻¹ ≠ 0` for a unit `u` of a field with `u² ≠ 1`. -/
theorem units_sub_inv_ne_zero {F : Type*} [Field F] (u : Fˣ) (h : (u : F) ^ 2 ≠ 1) :
    (u : F) - ((u⁻¹ : Fˣ) : F) ≠ 0 := by
  intro h0
  apply h
  rw [sq]
  nth_rewrite 2 [sub_eq_zero.mp h0]
  exact u.mul_inv

/-- `[K⁻¹; -n] = -[K; n]` for the bracket `quantumBracket` at equal `v`. -/
theorem quantumBracket_neg {ι K : Type*} [Field K] (κ v : ι → Kˣ) (α β : ι)
    (hκ : κ β = (κ α)⁻¹) (hv : v β = v α) (n : ℤ) :
    RootPairing.quantumBracket κ v β (-n) = -RootPairing.quantumBracket κ v α n := by
  simp only [RootPairing.quantumBracket, hκ, hv, zpow_neg, ← mul_inv, inv_inv]
  rw [← neg_div, neg_sub]

/-- In a root pairing indexed by `ℤˣ` over `ℤ`, the reflection in `1` takes `1` to `-1`. -/
theorem reflectionPerm_one_one (P : RootPairing ℤˣ ℤ ℤ ℤ) : P.reflectionPerm 1 1 = -1 := by
  rcases Int.units_eq_one_or (P.reflectionPerm 1 1) with h | h
  · exfalso
    have h1 := P.root_reflectionPerm 1 1
    rw [h, RootPairing.reflection_apply_self] at h1
    exact P.ne_zero 1 (by omega)
  · exact h

end RootOfUnityRepresentationFrac

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

/-- A.3, Case 1: `H_{-α} + (-n) = -(H_α + n)`. -/
theorem fracCartanBracket_reflectionPerm_self (k : Type*) [Field k] [Module.Free ℤ N] (α : ι)
    (n : ℤ) : P.fracCartanBracket k (P.reflectionPerm α α) (-n) = -P.fracCartanBracket k α n := by
  simp only [fracCartanBracket, cartanBracket, coroot_reflectionPerm, coreflection_apply_self,
    map_neg, Int.cast_neg]
  ring

/-- A.5, Case 1: in characteristic `p`, `H_α + n + rp = H_α + n`. -/
theorem fracCartanBracket_add_mul (k : Type*) [Field k] [Module.Free ℤ N] (p : ℕ) [CharP k p]
    (α : ι) (n r : ℤ) : P.fracCartanBracket k α (n + r * p) = P.fracCartanBracket k α n := by
  have hp : ((p : ℤ) : FractionRing (MvPolynomial (Module.Free.ChooseBasisIndex ℤ N) k)) = 0 := by
    rw [Int.cast_natCast,
      ← map_natCast (algebraMap (MvPolynomial (Module.Free.ChooseBasisIndex ℤ N) k) _),
      CharP.cast_eq_zero, map_zero]
  simp only [fracCartanBracket, cartanBracket, Int.cast_add, Int.cast_mul, hp, mul_zero, add_zero]

/-- `H_α + n ≠ 0` in the fraction field of `U⁰` whenever `2 ≠ 0` in `k`. -/
theorem fracCartanBracket_ne_zero (k : Type*) [Field k] [Module.Free ℤ N] (h2 : (2 : k) ≠ 0)
    (α : ι) (n : ℤ) : P.fracCartanBracket k α n ≠ 0 := by
  let B := Module.Free.chooseBasis ℤ N
  let φ : MvPolynomial (Module.Free.ChooseBasisIndex ℤ N) k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval fun i ↦
      Polynomial.C ((P.toLinearMap (P.root α) (B i) : ℤ) : k) * Polynomial.X
  have key : φ.toRingHom.toAddMonoidHom.toIntLinearMap ∘ₗ
      (Finsupp.linearCombination ℤ MvPolynomial.X ∘ₗ B.repr.toLinearMap) =
      (P.toLinearMap (P.root α)).smulRight (Polynomial.X : Polynomial k) := by
    refine B.ext fun i ↦ ?_
    simp only [map_intCast, AlgHom.toRingHom_eq_coe, RingHom.toAddMonoidHom_eq_coe,
      AlgHom.toRingHom_toAddMonoidHom, LinearMap.coe_comp, AddMonoidHom.coe_toIntLinearMap,
      AddMonoidHom.coe_coe, LinearEquiv.coe_coe, Function.comp_apply, Module.Basis.repr_self,
      Finsupp.linearCombination_single, one_smul, MvPolynomial.aeval_X, LinearMap.coe_smulRight,
      zsmul_eq_mul, φ]
  have hH := LinearMap.congr_fun key (P.coroot α)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at hH
  simp only [fracCartanBracket, cartanBracket]
  rw [← map_intCast (algebraMap (MvPolynomial (Module.Free.ChooseBasisIndex ℤ N) k)
    (FractionRing (MvPolynomial (Module.Free.ChooseBasisIndex ℤ N) k))), ← map_add,
    map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro h0
  have h1 := congrArg (fun q ↦ Polynomial.coeff (φ q) 1) h0
  simp only [map_add, map_intCast, map_zero, Polynomial.coeff_zero] at h1
  have : φ (Finsupp.linearCombination ℤ MvPolynomial.X (B.repr (P.coroot α))) =
      (2 : ℤ) • Polynomial.X := by
    rw [← P.root_coroot_two α]
    exact hH
  rw [this, Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_X_one,
    ← Polynomial.C_eq_intCast, Polynomial.coeff_C, if_neg one_ne_zero, add_zero, two_zsmul,
    one_add_one_eq_two] at h1
  exact h2 h1

/-- A.5, Case 2: `[K_α; n + rp] = [K_α; n]` when `ζ^p = 1`. -/
theorem fracQuantumBracket_add_mul (k : Type*) [Field k] [Module.Free ℤ M] (ζ : kˣ)
    (d : P.RootSymmetriser)
    (p : ℕ) (hζ : ζ ^ p = 1) (α : ι) (n r : ℤ) :
    P.fracQuantumBracket k ζ d α (n + r * p) = P.fracQuantumBracket k ζ d α n := by
  have hv : (Units.map (algebraMap k (FractionRing
      (AddMonoidAlgebra k (Module.Free.ChooseBasisIndex ℤ M →₀ ℤ)))).toMonoidHom (ζ ^ d.d α)) ^
      (r * p) = 1 := by
    rw [← map_zpow, mul_comm, zpow_mul, zpow_natCast, ← pow_mul, mul_comm, pow_mul, hζ, one_pow,
      one_zpow, map_one]
  simp only [fracQuantumBracket, quantumBracket, zpow_add, hv, mul_one]

/-- `[K_α; n] ≠ 0` in the fraction field of `k[X]` whenever `ζ^{2 d_α} ≠ 1`. -/
theorem fracQuantumBracket_ne_zero (k : Type*) [Field k] [Module.Free ℤ M] (ζ : kˣ)
    (d : P.RootSymmetriser)
    (α : ι) (hζ : ζ ^ (2 * d.d α) ≠ 1) (n : ℤ) : P.fracQuantumBracket k ζ d α n ≠ 0 := by
  let A := AddMonoidAlgebra k (Module.Free.ChooseBasisIndex ℤ M →₀ ℤ)
  let F := FractionRing A
  let g := (Module.Free.chooseBasis ℤ M).repr (P.root α)
  have hinj : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  have hk : ∀ c : k, algebraMap k F c = algebraMap A F (AddMonoidAlgebra.single 0 c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k A F]
    rfl
  refine div_ne_zero (RootOfUnityRepresentationFrac.units_sub_inv_ne_zero _ ?_)
    (RootOfUnityRepresentationFrac.units_sub_inv_ne_zero _ ?_)
  · beta_reduce
    rw [Units.val_mul, Units.val_mk0, ← map_zpow, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, hk, ← map_mul,
      AddMonoidAlgebra.single_mul_single, add_zero, one_mul, ← map_pow, Ne,
      ← map_one (algebraMap A F), hinj.eq_iff, sq, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_inj]
    rintro (⟨hg, -⟩ | ⟨-, h10⟩)
    · have hg0 : g = 0 := by
        ext i
        have := DFunLike.congr_fun hg i
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this
        show (Module.Free.chooseBasis ℤ M).repr (P.root α) i =
          (0 : Module.Free.ChooseBasisIndex ℤ M →₀ ℤ) i
        rw [Finsupp.coe_zero, Pi.zero_apply]
        omega
      exact P.ne_zero α ((Module.Free.chooseBasis ℤ M).repr.map_eq_zero_iff.mp hg0)
    · exact one_ne_zero h10
  · beta_reduce
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, ← map_pow, Ne,
      ← map_one (algebraMap k F), (algebraMap k F).injective.eq_iff]
    intro h
    apply hζ
    rw [pow_mul', Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    exact h

variable {P} in
/-- `d_{-α} = d_α`: the integers of the root system agree on `α` and `s_α α = -α`. -/
theorem RootSymmetriser.d_reflectionPerm_self (d : P.RootSymmetriser) (α : ι) :
    d.d (P.reflectionPerm α α) = d.d α := by
  have h := d.symm α (P.reflectionPerm α α)
  rw [pairing_reflectionPerm_self_left, pairing_reflectionPerm_self_right, pairing_same] at h
  omega

/-- A.3, Case 2: `[K_{-α}; -n] = -[K_α; n]`. -/
theorem fracQuantumBracket_reflectionPerm_self (k : Type*) [Field k] [Module.Free ℤ M] (ζ : kˣ)
    (d : P.RootSymmetriser) (α : ι) (n : ℤ) :
    P.fracQuantumBracket k ζ d (P.reflectionPerm α α) (-n) = -P.fracQuantumBracket k ζ d α n := by
  unfold fracQuantumBracket
  refine RootOfUnityRepresentationFrac.quantumBracket_neg _ _ α _ ?_ ?_ n
  · rw [eq_inv_iff_mul_eq_one, Units.ext_iff]
    simp only [Units.val_mul, Units.val_mk0, Units.val_one, ← map_mul,
      AddMonoidAlgebra.single_mul_single, mul_one, root_reflectionPerm, reflection_apply_self,
      map_neg, neg_add_cancel]
    rw [← AddMonoidAlgebra.one_def, map_one]
  · simp only [RootSymmetriser.d_reflectionPerm_self d α]

namespace Base

variable {P} [Fintype ι] (b : P.Base)

/-- Case 1, `μ = λ - α`: `d(λ - α, λ, α) = (H_α + ⟨λ + ρ, α^∨⟩ - 2) / (H_α + ⟨λ + ρ, α^∨⟩)`. -/
theorem fracCartanRatio_sub_root (k : Type*) [Field k] [Module.Free ℤ N] (ν : M) (α : ι) :
    b.fracCartanRatio k (ν - P.root α) ν α =
      P.fracCartanBracket k α (b.shiftedPairing ν α - 2) /
        P.fracCartanBracket k α (b.shiftedPairing ν α) := by
  rw [fracCartanRatio]
  exact b.bracketRatio_cartanBracket_sub_root _ ν α

/-- `d(μ, λ, α) ≠ 0` in Case 1 whenever `2 ≠ 0` in `k`. -/
theorem fracCartanRatio_ne_zero (k : Type*) [Field k] [Module.Free ℤ N] (h2 : (2 : k) ≠ 0)
    (μ ν : M) (α : ι) : b.fracCartanRatio k μ ν α ≠ 0 :=
  pow_ne_zero _ (div_ne_zero (P.fracCartanBracket_ne_zero k h2 α _)
    (P.fracCartanBracket_ne_zero k h2 α _))

/-- `d(μ, λ, α) ≠ 0` in Case 2 whenever `ζ^{2 d_α} ≠ 1`. -/
theorem fracQuantumRatio_ne_zero (k : Type*) [Field k] [Module.Free ℤ M] (ζ : kˣ)
    (d : P.RootSymmetriser)
    (μ ν : M) (α : ι) (hζ : ζ ^ (2 * d.d α) ≠ 1) : b.fracQuantumRatio k ζ d μ ν α ≠ 0 :=
  pow_ne_zero _ (div_ne_zero (P.fracQuantumBracket_ne_zero k ζ d α hζ _)
    (P.fracQuantumBracket_ne_zero k ζ d α hζ _))

end Base

end RootPairing

namespace RootOfUnityRepresentationFrac

/-- There are a root pairing and a root with `H_α + 0 ≠ 0` in the fraction field of `U⁰` over
`ℚ`. -/
theorem exists_fracCartanBracket_ne_zero :
    ∃ (P : RootPairing ℤˣ ℤ ℤ ℤ) (α : ℤˣ), P.fracCartanBracket ℚ α 0 ≠ 0 :=
  ⟨RootPairing.Sl2Prep.sl2, 1, RootPairing.fracCartanBracket_ne_zero _ ℚ two_ne_zero 1 0⟩

/-- There are a root pairing, a base and weights with `⟨λ + ρ, α^∨⟩ = 0`, `α(μ - λ) = 1` and
`d(μ, λ, α) ≠ 0` in Case 1 over `ℚ`. -/
theorem exists_fracCartanRatio_ne_zero :
    ∃ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base) (μ ν : ℤ) (α : ℤˣ), b.shiftedPairing ν α = 0 ∧
      P.negIndicator α (μ - ν) = 1 ∧ b.fracCartanRatio ℚ μ ν α ≠ 0 := by
  refine ⟨RootPairing.Sl2Prep.sl2, RootPairing.Sl2Prep.sl2Base, -3, -1, 1, ?_, ?_,
    RootPairing.Base.fracCartanRatio_ne_zero _ ℚ two_ne_zero _ _ _⟩
  · rw [RootPairing.Sl2Prep.sl2_shiftedPairing]
    norm_num
  · rw [RootPairing.negIndicator, RootPairing.Sl2Prep.sl2_coroot']
    norm_num

/-- In every root pairing indexed by `ℤˣ` over `ℤ` (rank one), the integers `d_α` of the root
system are `1` at both roots. -/
theorem rootSymmetriser_d_eq_one (P : RootPairing ℤˣ ℤ ℤ ℤ) (d : P.RootSymmetriser) (u : ℤˣ) :
    d.d u = 1 := by
  have hneg : d.d (-1) = d.d 1 := by
    rw [← reflectionPerm_one_one P]
    exact RootPairing.RootSymmetriser.d_reflectionPerm_self d 1
  obtain ⟨β, -, hβ⟩ := d.exists_one 1
  rcases Int.units_eq_one_or β with rfl | rfl <;> rcases Int.units_eq_one_or u with rfl | rfl <;>
    omega

/-- There is a root pairing (`SL₂`) with a `RootSymmetriser`, and on it every `RootSymmetriser`
takes the value `d_α = 1` at both roots `±α`. -/
theorem exists_rootSymmetriser_eq_one :
    ∃ P : RootPairing ℤˣ ℤ ℤ ℤ, Nonempty P.RootSymmetriser ∧
      ∀ (d : P.RootSymmetriser) (u : ℤˣ), d.d u = 1 :=
  ⟨RootPairing.Sl2Prep.sl2, ⟨RootPairing.Sl2Prep.sl2Symmetriser⟩,
    RootOfUnityRepresentationFrac.rootSymmetriser_d_eq_one _⟩

/-- `ZMod 7` is a field. -/
theorem zmod7_isField : IsField (ZMod 7) := ⟨⟨0, 1, by decide⟩, mul_comm, by decide⟩

/-- `2` is a primitive cube root of unity in `ZMod 7`. -/
theorem zmod7_two_pow (l : ℕ) (hl : 0 < l) (hl3 : l < 3) : (2 : ZMod 7) ^ l ≠ 1 := by
  interval_cases l <;> decide

/-- There are a field `k`, a primitive cube root of unity `ζ` in `k`, a root pairing with its
integers `d_α`, and a root with `[K_α; 0] ≠ 0`. -/
theorem exists_fracQuantumBracket_ne_zero :
    ∃ (k : Type) (_ : Field k) (ζ : kˣ) (P : RootPairing ℤˣ ℤ ℤ ℤ) (d : P.RootSymmetriser)
      (α : ℤˣ), ζ ^ 3 = 1 ∧ ζ ≠ 1 ∧ P.fracQuantumBracket k ζ d α 0 ≠ 0 := by
  let _ : Field (ZMod 7) := RootOfUnityRepresentationFrac.zmod7_isField.toField
  refine ⟨ZMod 7, inferInstance, Units.mk0 2 (by decide), RootPairing.Sl2Prep.sl2,
    RootPairing.Sl2Prep.sl2Symmetriser, 1, ?_, ?_,
    RootPairing.fracQuantumBracket_ne_zero _ _ _ _ 1 ?_ 0⟩
  · rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    decide
  · rw [Ne, Units.ext_iff, Units.val_mk0, Units.val_one]
    decide
  · rw [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    exact zmod7_two_pow _ (by simp [RootPairing.Sl2Prep.sl2Symmetriser])
      (by simp [RootPairing.Sl2Prep.sl2Symmetriser])

/-- There are a field `k`, a primitive cube root of unity `ζ` in `k`, a root pairing with a base
and its integers `d_α`, and weights with `α(μ - λ) = 1` and `d(μ, λ, α) ≠ 0` in Case 2. -/
theorem exists_fracQuantumRatio_ne_zero :
    ∃ (k : Type) (_ : Field k) (ζ : kˣ) (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base)
      (d : P.RootSymmetriser) (μ ν : ℤ) (α : ℤˣ), ζ ^ 3 = 1 ∧ ζ ≠ 1 ∧
        P.negIndicator α (μ - ν) = 1 ∧ b.fracQuantumRatio k ζ d μ ν α ≠ 0 := by
  let _ : Field (ZMod 7) := RootOfUnityRepresentationFrac.zmod7_isField.toField
  refine ⟨ZMod 7, inferInstance, Units.mk0 2 (by decide), RootPairing.Sl2Prep.sl2,
    RootPairing.Sl2Prep.sl2Base, RootPairing.Sl2Prep.sl2Symmetriser, -3, -1, 1, ?_, ?_, ?_,
    RootPairing.Base.fracQuantumRatio_ne_zero _ _ _ _ _ _ _ ?_⟩
  · rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    decide
  · rw [Ne, Units.ext_iff, Units.val_mk0, Units.val_one]
    decide
  · rw [RootPairing.negIndicator, RootPairing.Sl2Prep.sl2_coroot']
    norm_num
  · rw [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    exact zmod7_two_pow _ (by simp [RootPairing.Sl2Prep.sl2Symmetriser])
      (by simp [RootPairing.Sl2Prep.sl2Symmetriser])

end RootOfUnityRepresentationFrac

namespace RootOfUnityRepresentationFrac

/-- Over `U⁰ = S(ℚ) = ℚ[H]`, the trivial module `ℚ[H] ⧸ (H)` placed in degree `1` is
weight-compatible for the constant character `χ ν = π` (the augmentation `H ↦ 0`). -/
theorem isWeightGrading_augmentation_degOne :
    Module.IsWeightGrading (⊤ : Subalgebra ℚ (Polynomial ℚ))
      (fun _ : ℤ ↦ (Polynomial.aeval (0 : ℚ)).comp (⊤ : Subalgebra ℚ (Polynomial ℚ)).val)
      (fun ν : ℤ ↦ if ν = 1 then
        (⊤ : Submodule ℚ (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)})) else ⊥) := by
  intro ν x _ h
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq, Ideal.mem_span_singleton, smul_eq_mul, Polynomial.smul_eq_C_mul,
    ← sub_mul]
  refine dvd_mul_of_dvd_left ?_ g
  simpa only [AlgHom.coe_comp, Subalgebra.coe_val, Function.comp_apply,
    Polynomial.coe_aeval_eq_eval, Polynomial.coeff_zero_eq_eval_zero]
    using Polynomial.X_dvd_sub_C (p := (h : Polynomial ℚ))

/-- With the printed characters `χ ν = π ∘ ν̃` (`ν̃ H = H + ν`, so `χ ν = evaluation at ν`), the
same module in degree `1` is not weight-compatible: `H` acts by `0`, not by `1`. -/
theorem not_isWeightGrading_shifted_degOne :
    ¬ Module.IsWeightGrading (⊤ : Subalgebra ℚ (Polynomial ℚ))
      (fun ν : ℤ ↦ (Polynomial.aeval (ν : ℚ)).comp (⊤ : Subalgebra ℚ (Polynomial ℚ)).val)
      (fun ν : ℤ ↦ if ν = 1 then
        (⊤ : Submodule ℚ (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)})) else ⊥) := by
  intro hw
  have h1 := hw 1 (Ideal.Quotient.mk _ 1)
    (by beta_reduce; rw [if_pos rfl]; exact Submodule.mem_top) ⟨Polynomial.X, Algebra.mem_top⟩
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq, Ideal.mem_span_singleton, smul_eq_mul, Polynomial.smul_eq_C_mul,
    ← sub_mul, mul_one] at h1
  simp only [AlgHom.coe_comp, Subalgebra.coe_val, Function.comp_apply, Polynomial.aeval_X,
    Int.cast_one, map_one] at h1
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
    Polynomial.coeff_one_zero] at h1
  norm_num at h1

end RootOfUnityRepresentationFrac

end
