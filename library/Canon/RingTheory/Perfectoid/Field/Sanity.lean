import Canon.RingTheory.Perfectoid.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.Complex

open Filter Topology

open scoped NNReal

universe u

section PerfectoidField

/-- Characterisation (residue characteristic `p`): in a perfectoid field of residue characteristic
`p`, the element `p` is topologically nilpotent (`pⁿ → 0`). -/
theorem IsPerfectoidField.isTopologicallyNilpotent_natCast {K : Type u} [Field K]
    [TopologicalSpace K] {p : ℕ} (h : IsPerfectoidField K p) :
    IsTopologicallyNilpotent (p : K) := by
  obtain ⟨v, hv⟩ := h.exists_definesPerfectoidField
  have hb := hv.definesNonarchimedeanField.hasBasis_nhds 0
  show Tendsto (fun n : ℕ => (p : K) ^ n) atTop (𝓝 0)
  refine hb.tendsto_right_iff.2 fun ε hε => ?_
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg (p : K)) hv.lt_one
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  show v ((p : K) ^ n - 0) < ε
  rw [sub_zero, v.map_pow]
  exact hn

/-- A complete nonarchimedean field of characteristic `p` with nondiscrete rank-one
valuation which is perfect is a perfectoid field. -/
theorem isPerfectoidField_of_perfectRing {K : Type u} [Field K] [TopologicalSpace K] (p : ℕ)
    [hp : Fact p.Prime] [CharP K p] [PerfectRing K p] (v : AbsoluteValue K ℝ)
    (hv : v.DefinesNonarchimedeanField)
    (hnd : ∀ ε : ℝ, 1 < ε → ∃ x : K, 1 < v x ∧ v x < ε) : IsPerfectoidField K p where
  prime := hp.out
  exists_definesPerfectoidField := by
    refine ⟨v, ⟨hv, ?_, hnd, fun x hx => ?_⟩⟩
    · rw [CharP.cast_eq_zero K p, v.map_zero]
      exact zero_lt_one
    · refine ⟨(frobeniusEquiv K p).symm x, 0, ?_, by rw [v.map_zero]; exact zero_le_one, ?_⟩
      · have h : v ((frobeniusEquiv K p).symm x) ^ p ≤ 1 := by
          rw [← v.map_pow, ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
          exact hx
        exact (pow_le_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 h
      · rw [mul_zero, add_zero, ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

/-- Test (non-instance): `ℚ_p` is a nonarchimedean field of residue characteristic `p` on which
Frobenius is surjective mod `p`, but it is not perfectoid: its valuation is discrete. -/
theorem not_isPerfectoidField_padic (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsPerfectoidField ℚ_[p] p := by
  rintro ⟨-, v, hv⟩
  have hb := hv.definesNonarchimedeanField.hasBasis_nhds 0
  have key : ∀ z : ℚ_[p], v z < 1 → ‖z‖ ≤ (p : ℝ)⁻¹ := by
    intro z hz
    have h1 : Tendsto (fun n : ℕ => z ^ n) atTop (𝓝 0) := by
      refine hb.tendsto_right_iff.2 fun ε hε => ?_
      have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg z) hz
      filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
      show v (z ^ n - 0) < ε
      rw [sub_zero, v.map_pow]
      exact hn
    have h2 : Tendsto (fun n : ℕ => ‖z‖ ^ n) atTop (𝓝 0) := by
      simpa [norm_pow] using h1.norm
    have h3 : ‖z‖ < 1 := by
      have := tendsto_pow_atTop_nhds_zero_iff.1 h2
      rwa [abs_of_nonneg (norm_nonneg z)] at this
    have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one z (-1)).2 (by simpa using h3)
    simpa [zpow_neg_one] using this
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hvp : 0 < v (p : ℚ_[p]) := v.pos_iff.2 hp0
  obtain ⟨x, hx1, hx2⟩ := hv.exists_between_one (v (p : ℚ_[p]))⁻¹ ((one_lt_inv₀ hvp).2 hv.lt_one)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [v.map_zero] at hx1
    exact absurd hx1 (not_lt.2 zero_le_one)
  have hy : v ((p : ℚ_[p]) * x) < 1 := by
    rw [v.map_mul]
    calc v (p : ℚ_[p]) * v x < v (p : ℚ_[p]) * (v (p : ℚ_[p]))⁻¹ :=
          mul_lt_mul_of_pos_left hx2 hvp
      _ = 1 := mul_inv_cancel₀ hvp.ne'
  have hz : v x⁻¹ < 1 := by
    have hvx : v x * v x⁻¹ = 1 := by rw [← v.map_mul, mul_inv_cancel₀ hx0, v.map_one]
    have hx' : 0 < v x := zero_lt_one.trans hx1
    nlinarith [v.nonneg x⁻¹]
  have hn : ‖(p : ℚ_[p])‖ = ‖(p : ℚ_[p]) * x‖ * ‖x⁻¹‖ := by
    rw [← norm_mul, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
  rw [Padic.norm_p] at hn
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpi : 0 < (p : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hp1)
  have hpi1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hle : (p : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
    calc (p : ℝ)⁻¹ = ‖(p : ℚ_[p]) * x‖ * ‖x⁻¹‖ := hn
      _ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := mul_le_mul (key _ hy) (key _ hz) (norm_nonneg _) hpi.le
  nlinarith

/-- Sufficiency form of the Frobenius clause: if `|·|` makes `K` a nonarchimedean field with
`|p| < 1` and nondiscrete value group, and every `x ∈ K°` has an approximate `p`-th root `y ∈ K°`
with `|x - yᵖ| ≤ |p|`, then `|·|` exhibits `K` as perfectoid. Catches a Frobenius clause on `K°`
itself instead of `K°/p` (it is false for a characteristic-0 perfectoid field with an element of
`K°` that is not a `p`-th power, e.g. the completion of `ℚ_p(p^{1/p^∞})`). -/
theorem AbsoluteValue.definesPerfectoidField_of_approx {K : Type u} [Field K] [TopologicalSpace K]
    (p : ℕ) [Fact p.Prime] (v : AbsoluteValue K ℝ) (hv : v.DefinesNonarchimedeanField)
    (hlt : v (p : K) < 1) (hnd : ∀ ε : ℝ, 1 < ε → ∃ x : K, 1 < v x ∧ v x < ε)
    (happrox : ∀ x : K, v x ≤ 1 → ∃ y : K, v y ≤ 1 ∧ v (x - y ^ p) ≤ v (p : K)) :
    v.DefinesPerfectoidField p := by
  refine ⟨hv, hlt, hnd, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := happrox x hx
  by_cases hp0 : (p : K) = 0
  · refine ⟨y, 0, hy, by simp, ?_⟩
    rw [hp0, v.map_zero] at hxy
    have := v.eq_zero.1 (le_antisymm hxy (v.nonneg _))
    rw [mul_zero, add_zero]
    exact sub_eq_zero.1 this
  · refine ⟨y, (x - y ^ p) / p, hy, ?_, by field_simp; ring⟩
    rw [map_div₀]
    exact div_le_one_of_le₀ hxy (v.nonneg _)

end PerfectoidField

section Tilt

/-- Characterisation (agreement with Mathlib at `ϖ = p`): `lim_Φ K°/p` is Mathlib's
`PreTilt K° p`, definitionally. Catches a carrier other than the perfection of `K°/ϖ`. -/
theorem PerfectoidField.TiltIntegers.natCast_eq_preTilt {K : Type u} [Field K]
    (v : Valuation K ℝ≥0) (p : ℕ) :
    PerfectoidField.TiltIntegers v p (p : v.integer) = PreTilt v.integer p :=
  rfl

variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) (p : ℕ) (ϖ : v.integer)
  [Fact p.Prime] [CharP (v.integer ⧸ Ideal.span {ϖ}) p]

/-- In a perfection, a coordinate vanishes once a later coordinate does. -/
theorem perfection_val_eq_zero_of_add {R : Type*} [CommMonoidWithZero R] {q : ℕ} (hq : q ≠ 0)
    (x : Perfection R q) : ∀ k i, x.1 (i + k) = 0 → x.1 i = 0
  | 0, _, h => h
  | k + 1, i, h => by
    have h' : x.1 (i + 1 + k) = 0 := by rwa [show i + 1 + k = i + (k + 1) by omega]
    rw [← x.2 i, perfection_val_eq_zero_of_add hq x k (i + 1) h', zero_pow hq]

/-- Characterisation (Lemma 3.4(ii)): the ring `lim_Φ K°/ϖ` is perfect of characteristic `p`
(Frobenius is bijective on it). -/
theorem PerfectoidField.TiltIntegers.perfectRing :
    PerfectRing (PerfectoidField.TiltIntegers v p ϖ) p :=
  inferInstanceAs (PerfectRing (Perfection (v.integer ⧸ Ideal.span {ϖ}) p) p)

section Sharp

variable [IsAdicComplete (Ideal.span {ϖ}) v.integer]

/-- Characterisation (the tilt inverts `ϖ♭`): the image of `ϖ♭` in `K♭` is a unit. -/
theorem PerfectoidField.Tilt.isUnit_algebraMap (ϖflat : PerfectoidField.TiltIntegers v p ϖ)
    (hϖflat : PerfectoidField.TiltIntegers.IsAdmissible v p ϖ ϖflat) :
    IsUnit (algebraMap (PerfectoidField.TiltIntegers v p ϖ)
      (PerfectoidField.Tilt v p ϖ ϖflat hϖflat) ϖflat) :=
  IsLocalization.Away.algebraMap_isUnit ϖflat

/-- Characterisation (Lemma 3.4(i)): the sharp map lifts the zeroth coordinate, `x♯ ≡ x₀ mod ϖ`.
Catches a sharp map that is not a lift (the constant `1`, or `0`). -/
theorem PerfectoidField.TiltIntegers.mk_sharp (x : PerfectoidField.TiltIntegers v p ϖ) :
    Ideal.Quotient.mk (Ideal.span {ϖ}) (PerfectoidField.TiltIntegers.sharp v p ϖ x) =
      PerfectoidField.TiltIntegers.coeff v p ϖ 0 x :=
  Perfection.mk_teichmuller x

/-- Degenerate case (boundary of the interface): `ϖ♭ = 0` is not an admissible choice, since
`|0♯| = 0 ≠ |ϖ|`. Catches an interface admitting `ϖ♭ = 0`, whose tilt is the zero ring. -/
theorem PerfectoidField.TiltIntegers.not_isAdmissible_zero :
    ¬ PerfectoidField.TiltIntegers.IsAdmissible v p ϖ 0 := by
  rintro ⟨hϖ, hv⟩
  have h0 : PerfectoidField.TiltIntegers.sharp v p ϖ 0 = 0 := Perfection.teichmuller_zero
  rw [h0, ZeroMemClass.coe_zero, map_zero] at hv
  exact hϖ (v.zero_iff.1 hv.symm)

/-- Degenerate case decided by the notes (`ϖ♭` nilpotent gives the zero ring): for admissible `ϖ♭`
the tilt `K♭` is not the zero ring. Catches an interface without the condition `|(ϖ♭)♯| = |ϖ|`. -/
theorem PerfectoidField.Tilt.nontrivial (ϖflat : PerfectoidField.TiltIntegers v p ϖ)
    (hϖflat : PerfectoidField.TiltIntegers.IsAdmissible v p ϖ ϖflat) :
    Nontrivial (PerfectoidField.Tilt v p ϖ ϖflat hϖflat) := by
  rw [← not_subsingleton_iff_nontrivial,
    IsLocalization.subsingleton_iff (M := Submonoid.powers ϖflat)]
  rintro ⟨n, hn⟩
  obtain ⟨hϖ, hv⟩ := hϖflat
  have h1 : PerfectoidField.TiltIntegers.sharp v p ϖ ϖflat ^ n = 0 := by
    rw [← map_pow, show ϖflat ^ n = 0 from hn]
    exact Perfection.teichmuller_zero
  have h2 : (PerfectoidField.TiltIntegers.sharp v p ϖ ϖflat : K) = 0 := by
    have h3 := congrArg (fun x : v.integer => (x : K)) h1
    simp only [SubmonoidClass.coe_pow, ZeroMemClass.coe_zero] at h3
    exact pow_eq_zero_iff'.1 h3 |>.1
  rw [h2, map_zero] at hv
  exact hϖ (v.zero_iff.1 hv.symm)

end Sharp

/-- Characterisation (inverse limit topology, each `K°/ϖ` discrete): the kernels of the
coordinates `x ↦ xₙ` form a basis of neighbourhoods of `0` in `lim_Φ K°/ϖ`. -/
theorem PerfectoidField.TiltIntegers.hasBasis_nhds_zero :
    (𝓝 (0 : PerfectoidField.TiltIntegers v p ϖ)).HasBasis (fun _ : ℕ => True)
      fun n => {x | PerfectoidField.TiltIntegers.coeff v p ϖ n x = 0} := by
  let _ : TopologicalSpace (v.integer ⧸ Ideal.span {ϖ}) := ⊥
  have : DiscreteTopology (v.integer ⧸ Ideal.span {ϖ}) := ⟨rfl⟩
  have key : 𝓝 (0 : PerfectoidField.TiltIntegers v p ϖ) =
      Filter.comap (fun x : Perfection (v.integer ⧸ Ideal.span {ϖ}) p => x.1)
        (𝓝 (fun _ => 0)) := nhds_induced _ _
  rw [key, nhds_pi]
  refine ⟨fun t => ⟨fun ht => ?_, fun ⟨n, _, hn⟩ => ?_⟩⟩
  · obtain ⟨s, hs, hst⟩ := Filter.mem_comap.1 ht
    obtain ⟨I, hI, u, hu, hIu⟩ := Filter.mem_pi.1 hs
    obtain ⟨N, hN⟩ := bddAbove_def.1 hI.bddAbove
    refine ⟨N, trivial, fun x hx => hst (hIu fun i hi => ?_)⟩
    have h0 : (0 : v.integer ⧸ Ideal.span {ϖ}) ∈ u i := by
      have := hu i
      rwa [nhds_discrete, Filter.mem_pure] at this
    have hxi : x.1 i = 0 :=
      perfection_val_eq_zero_of_add (Fact.out : p.Prime).ne_zero x (N - i) i
        (by rw [show i + (N - i) = N by have := hN i hi; omega]; exact hx)
    show x.1 i ∈ u i
    rw [hxi]
    exact h0
  · refine Filter.mem_comap.2 ⟨{f | f n = 0}, Filter.mem_pi.2 ⟨{n}, Set.finite_singleton n,
      fun _ => {0}, fun _ => ?_, fun f hf => hf n rfl⟩, fun x hx => hn hx⟩
    rw [nhds_discrete]
    exact Filter.mem_pure.2 rfl

end Tilt

section TiltStatements

/-- Statement (Lemma 3.4(ii),(iii); characterisation 2), stated, not proved: for `K` perfectoid and
admissible `ϖ♭`, `K♭` is a field, and for some topology in which `lim_Φ K°/ϖ → K♭` is an open
embedding (`lim_Φ K°/ϖ` with its inverse-limit topology) it is a perfectoid field of
characteristic `p`. -/
def PerfectoidField.Tilt.PerfectoidFieldClaim : Prop :=
  ∀ (K : Type u) [Field K] [TopologicalSpace K] (v : Valuation K ℝ≥0) (p : ℕ) [Fact p.Prime]
    (ϖ : v.integer) [CharP (v.integer ⧸ Ideal.span {ϖ}) p]
    [IsAdicComplete (Ideal.span {ϖ}) v.integer],
    (∃ a : AbsoluteValue K ℝ, a.DefinesPerfectoidField p ∧ ∀ x, a x = v x) →
    ∀ (ϖflat : PerfectoidField.TiltIntegers v p ϖ)
      (hϖflat : PerfectoidField.TiltIntegers.IsAdmissible v p ϖ ϖflat),
      ∃ (hF : IsField (PerfectoidField.Tilt v p ϖ ϖflat hϖflat))
        (t : TopologicalSpace (PerfectoidField.Tilt v p ϖ ϖflat hϖflat)),
        @IsPerfectoidField _ hF.toField t p ∧
        CharP (PerfectoidField.Tilt v p ϖ ϖflat hϖflat) p ∧
        @Topology.IsOpenEmbedding _ _ _ t
          (algebraMap (PerfectoidField.TiltIntegers v p ϖ)
            (PerfectoidField.Tilt v p ϖ ϖflat hϖflat))

/-- Statement (characterisation 4 in the source), stated, not proved: for `K` perfectoid of
characteristic `p` and admissible `ϖ♭`, `K♭ ≃+* K`. -/
def PerfectoidField.Tilt.CharPClaim : Prop :=
  ∀ (K : Type u) [Field K] [TopologicalSpace K] (v : Valuation K ℝ≥0) (p : ℕ) [Fact p.Prime]
    [CharP K p] (ϖ : v.integer) [CharP (v.integer ⧸ Ideal.span {ϖ}) p]
    [IsAdicComplete (Ideal.span {ϖ}) v.integer],
    (∃ a : AbsoluteValue K ℝ, a.DefinesPerfectoidField p ∧ ∀ x, a x = v x) →
    ∀ (ϖflat : PerfectoidField.TiltIntegers v p ϖ)
      (hϖflat : PerfectoidField.TiltIntegers.IsAdmissible v p ϖ ϖflat),
      Nonempty (PerfectoidField.Tilt v p ϖ ϖflat hϖflat ≃+* K)

/-- Statement (agreement with Mathlib; characterisation 3), stated, not proved: for `K`
perfectoid and admissible `ϖ♭`, `K♭` is Mathlib's `Tilt K v K° _ p`, the fraction field of
`lim_Φ K°/p`. -/
def PerfectoidField.Tilt.MathlibTiltClaim : Prop :=
  ∀ (K : Type u) [Field K] [TopologicalSpace K] (v : Valuation K ℝ≥0) (p : ℕ) [Fact p.Prime]
    [Fact (v p ≠ 1)] (ϖ : v.integer) [CharP (v.integer ⧸ Ideal.span {ϖ}) p]
    [IsAdicComplete (Ideal.span {ϖ}) v.integer],
    (∃ a : AbsoluteValue K ℝ, a.DefinesPerfectoidField p ∧ ∀ x, a x = v x) →
    ∀ (ϖflat : PerfectoidField.TiltIntegers v p ϖ)
      (hϖflat : PerfectoidField.TiltIntegers.IsAdmissible v p ϖ ϖflat),
      Nonempty (PerfectoidField.Tilt v p ϖ ϖflat hϖflat ≃+*
        _root_.Tilt K v v.integer (Valuation.integer.integers v) p)

end TiltStatements

section PadicComplex

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `p`-adic absolute value `|·| = ‖·‖` on `ℂ_p`. -/
def padicComplexAbs : AbsoluteValue ℂ_[p] ℝ := NormedField.toAbsoluteValue ℂ_[p]

theorem padicComplexAbs_apply (x : ℂ_[p]) : padicComplexAbs p x = ‖x‖ := rfl

/-- `|p| < 1` in `ℂ_p`. -/
theorem padicComplexAbs_natCast_lt_one : padicComplexAbs p (p : ℂ_[p]) < 1 := by
  rw [padicComplexAbs_apply, show (p : ℂ_[p]) = ((p : ℚ_[p]) : ℂ_[p]) by simp,
    PadicComplex.norm_extends', Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

/-- `ℂ_p` with `|·|` is a (complete, nontrivially valued) nonarchimedean field. -/
theorem padicComplexAbs_definesNonarchimedeanField :
    (padicComplexAbs p).DefinesNonarchimedeanField where
  isNonarchimedean := PadicComplex.isNonarchimedean p
  isNontrivial := by
    refine ⟨p, Nat.cast_ne_zero.2 hp.out.ne_zero, (padicComplexAbs_natCast_lt_one p).ne⟩
  hasBasis_nhds x := by
    refine (Metric.nhds_basis_ball (x := x)).congr (fun _ => Iff.rfl) fun ε _ => ?_
    ext y
    simp [Metric.mem_ball, dist_eq_norm, padicComplexAbs_apply]
  exists_tendsto u hu := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => by simpa [dist_eq_norm, padicComplexAbs_apply] using hN m hm n hn⟩

/-- `ℂ_p` is a perfectoid field of residue characteristic `p`, via its `p`-adic norm. -/
theorem padicComplexAbs_definesPerfectoid :
    (padicComplexAbs p).DefinesPerfectoidField p where
  definesNonarchimedeanField := padicComplexAbs_definesNonarchimedeanField p
  lt_one := padicComplexAbs_natCast_lt_one p
  exists_between_one ε hε := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p : ℝ) hε
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hn
      linarith
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ_[p])⁻¹) (Nat.pos_of_ne_zero hn0)
    have hxn : padicComplexAbs p x ^ n = p := by
      rw [← map_pow, hx, map_inv₀, padicComplexAbs_apply,
        show (p : ℂ_[p]) = ((p : ℚ_[p]) : ℂ_[p]) by simp, PadicComplex.norm_extends',
        Padic.norm_p, inv_inv]
    have h0 := (padicComplexAbs p).nonneg x
    refine ⟨x, ?_, ?_⟩
    · by_contra h
      have := pow_le_one₀ h0 (not_lt.1 h) (n := n)
      linarith
    · by_contra h
      have := pow_le_pow_left₀ (zero_le_one.trans hε.le) (not_lt.1 h) n
      linarith
  exists_pow_add_mul x hx := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hp.out.pos
    refine ⟨y, 0, ?_, by simp, by rw [hy, mul_zero, add_zero]⟩
    have h : padicComplexAbs p y ^ p ≤ 1 := by rwa [← map_pow, hy]
    exact (pow_le_one_iff_of_nonneg ((padicComplexAbs p).nonneg y) hp.out.ne_zero).1 h

/-- `ℂ_p` is a perfectoid field of residue characteristic `p`, for every prime `p`. -/
theorem isPerfectoidField_padicComplex : IsPerfectoidField ℂ_[p] p :=
  ⟨hp.out, ⟨padicComplexAbs p, padicComplexAbs_definesPerfectoid p⟩⟩

/-- `ℂ₂` with its `2`-adic absolute value is a perfectoid field of residue characteristic `2`
(the concrete instance `p = 2`). -/
theorem padicComplexTwo_definesPerfectoid :
    (padicComplexAbs 2).DefinesPerfectoidField 2 :=
  padicComplexAbs_definesPerfectoid 2

/-- `ℂ₂` is a perfectoid field of residue characteristic `2` (the concrete instance `p = 2`). -/
theorem isPerfectoidField_padicComplexTwo : IsPerfectoidField ℂ_[2] 2 :=
  isPerfectoidField_padicComplex 2

end

end PadicComplex

