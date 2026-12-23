/-
Tests of the growth rates of the Turaev–Viro invariants at the odd levels.
-/
import Canon.TuraevViro.GrowthRate
import Canon.Topology.ThreeManifold.TuraevViro.VolumeConjecture
import Canon.TuraevViro.InvariantOdd.Sanity
import Canon.Lemmas.TuraevViro.FoldedTetrahedron.GrowthRate
import Canon.Lemmas.TuraevViro.ExponentialBound
import Canon.Lemmas.TuraevViro.OddLevels
import Canon.TuraevViro.Models.ZeroVolumeComplements
import Canon.TuraevViro.Models.OneVertexSphere

/-!
# Tests of the growth rates of the Turaev–Viro invariants

The lower rate is at most the upper one; the rates of `exp(a r / 2π)` are `a`, of a constant that
is not zero `0` and of zero `-∞`; the even levels do not count; a sequence that alternates over
the odd levels between two exponentials has its two exponents as rates, and one that vanishes at
arbitrarily large odd levels has the lower rate `-∞`.  On triangulations the rates agree with the
growth rate of the volume conjecture where that exists, do not change when the triangulation is
carried along a homeomorphism, and are `0` for the empty manifold and for the 3-sphere, whose
invariants `η_r² / 2` tend to `0`, but more slowly than any exponential.  A family of invariants
that is bounded by another one, as under Dehn filling, has the smaller rates.  Two link complements of zero
simplicial volume are computed at every odd level: the solid torus with constant invariants and the
thickened torus with invariants that grow linearly in `r`, both with the rates `0`.

On every triangulation both rates are at most `110 π log 2` for each tetrahedron, so neither is
`+∞`: the invariants grow at most exponentially in the level and linearly in the complexity.

Two triangulations of the 3-sphere that differ in their numbers of vertices and edges, the folded
tetrahedron and a tetrahedron glued to one vertex, have the same invariant at every odd level and
so the same rates.
-/

namespace TuraevViro.GrowthRateSanity

open Filter
open scoped Topology

variable {v w : ℕ → ℂ}

/-- Away from zeros the rate at a level is the real number `(2π/r) log |v r|`. -/
theorem levelRate_of_ne_zero {r : ℕ} (h : v r ≠ 0) :
    levelRate v r = ((2 * Real.pi / r * Real.log ‖v r‖ : ℝ) : EReal) := by
  rw [levelRate, ← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 h),
    ← EReal.coe_mul]

/-- At a zero, at a positive level, the rate is `-∞`. -/
theorem levelRate_of_eq_zero {r : ℕ} (hr : r ≠ 0) (h : v r = 0) : levelRate v r = ⊥ := by
  rw [levelRate, h, enorm_zero, ENNReal.log_zero,
    EReal.coe_mul_bot_of_pos (by positivity)]

/-- The lower rate is at most the upper rate. -/
theorem lowerRate_le_upperRate (v : ℕ → ℂ) : lowerRate v ≤ upperRate v :=
  have := OddLevels.neBot
  liminf_le_limsup

/-- The rates depend only on the terms at the large odd levels. -/
theorem rates_congr (h : ∀ᶠ r in (atTop ⊓ 𝓟 {r : ℕ | Odd r}), v r = w r) :
    upperRate v = upperRate w ∧ lowerRate v = lowerRate w := by
  have h' : levelRate v =ᶠ[(atTop ⊓ 𝓟 {r : ℕ | Odd r})] levelRate w :=
    h.mono fun r hr => by simp only [levelRate, hr]
  exact ⟨limsup_congr h', liminf_congr h'⟩

/-- Where the growth rate of the volume conjecture exists, both rates are equal to it. -/
theorem rates_of_hasGrowthRate {V : ℝ} (h : VolumeConjecture.HasGrowthRate v V) :
    upperRate v = (V : EReal) ∧ lowerRate v = (V : EReal) := by
  have := OddLevels.neBot
  have ht : Tendsto (levelRate v) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 (V : EReal)) :=
    (EReal.tendsto_coe.2 h.2).congr' (h.1.mono fun r hr => (levelRate_of_ne_zero hr).symm)
  exact ⟨ht.limsup_eq, ht.liminf_eq⟩

/-- Value: the numbers `exp(a r / 2π)` have both rates equal to `a`. -/
theorem rates_exp (a : ℝ) :
    upperRate (fun r : ℕ => Complex.exp ((r * a / (2 * Real.pi) : ℝ))) = (a : EReal) ∧
      lowerRate (fun r : ℕ => Complex.exp ((r * a / (2 * Real.pi) : ℝ))) = (a : EReal) := by
  refine rates_of_hasGrowthRate ⟨Eventually.of_forall fun r => Complex.exp_ne_zero _, ?_⟩
  refine tendsto_const_nhds.congr' (OddLevels.eventually_iff.2 ⟨1, fun r hr _ => ?_⟩)
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Complex.norm_exp_ofReal, Real.log_exp]
  field_simp

/-- Value: with `a = 1` the rates are not `0`, so they measure exponential growth. -/
theorem upperRate_exp_one_ne_zero :
    upperRate (fun r : ℕ => Complex.exp ((r * 1 / (2 * Real.pi) : ℝ))) ≠ 0 := by
  rw [(rates_exp 1).1]
  simp

/-- Value: a constant that is not zero has both rates `0`. -/
theorem rates_const {c : ℂ} (hc : c ≠ 0) :
    upperRate (fun _ => c) = 0 ∧ lowerRate (fun _ => c) = 0 := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).mul_const (Real.log ‖c‖)
  rw [zero_mul] at h
  simpa using rates_of_hasGrowthRate
    (show VolumeConjecture.HasGrowthRate (fun _ => c) 0 from
      ⟨Eventually.of_forall fun _ => hc, h.mono_left inf_le_left⟩)

/-- Value: `log 0 = -∞`, so the zero sequence has both rates `-∞`. -/
theorem rates_zero : upperRate (fun _ => 0) = ⊥ ∧ lowerRate (fun _ => 0) = ⊥ := by
  have := OddLevels.neBot
  have h : Tendsto (levelRate fun _ => 0) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 ⊥) :=
    tendsto_const_nhds.congr' (OddLevels.eventually_iff.2
      ⟨1, fun r hr _ => (levelRate_of_eq_zero (v := fun _ => 0) (by omega) rfl).symm⟩)
  exact ⟨h.limsup_eq, h.liminf_eq⟩

/-- The even levels do not count: zeros there change nothing. -/
theorem rates_ite_even (a : ℝ) :
    upperRate (fun r : ℕ => if Even r then 0 else Complex.exp ((r * a / (2 * Real.pi) : ℝ))) = a ∧
      lowerRate (fun r : ℕ => if Even r then 0 else Complex.exp ((r * a / (2 * Real.pi) : ℝ))) =
        a := by
  have h := rates_congr (v := fun r : ℕ =>
      if Even r then 0 else Complex.exp ((r * a / (2 * Real.pi) : ℝ)))
    (w := fun r : ℕ => Complex.exp ((r * a / (2 * Real.pi) : ℝ)))
    (OddLevels.eventually_iff.2 ⟨0, fun r _ hr => by simp [Nat.not_even_iff_odd.2 hr]⟩)
  rw [h.1, h.2]
  exact rates_exp a

/-- Upper and lower limit differ: a sequence that is `1` at the levels `4k + 1` and `0` at the
levels `4k + 3` has the upper rate `0` and the lower rate `-∞`. -/
theorem rates_alternating :
    upperRate (fun r : ℕ => if r % 4 = 1 then 1 else 0) = 0 ∧
      lowerRate (fun r : ℕ => if r % 4 = 1 then 1 else 0) = ⊥ := by
  set u : ℕ → ℂ := fun r => if r % 4 = 1 then 1 else 0 with hu
  have key : ∀ r, r ≠ 0 → levelRate u r = if r % 4 = 1 then (0 : EReal) else ⊥ := by
    intro r hr
    by_cases h : r % 4 = 1
    · rw [if_pos h, levelRate_of_ne_zero (by simp [hu, h])]
      simp [hu, h]
    · rw [if_neg h, levelRate_of_eq_zero hr (by simp [hu, h])]
  have h1 : ∃ᶠ r in (atTop ⊓ 𝓟 {r : ℕ | Odd r}), levelRate u r = 0 := by
    rw [frequently_inf_principal, frequently_atTop]
    intro n
    refine ⟨4 * n + 1, by omega, ⟨2 * n, by omega⟩, ?_⟩
    rw [key _ (by omega), if_pos (by omega)]
  have h2 : ∃ᶠ r in (atTop ⊓ 𝓟 {r : ℕ | Odd r}), levelRate u r = ⊥ := by
    rw [frequently_inf_principal, frequently_atTop]
    intro n
    refine ⟨4 * n + 3, by omega, ⟨2 * n + 1, by omega⟩, ?_⟩
    rw [key _ (by omega), if_neg (by omega)]
  refine ⟨le_antisymm ?_ (le_limsup_of_frequently_le (h1.mono fun r hr => hr.ge)),
    le_bot_iff.1 (liminf_le_of_frequently_le (h2.mono fun r hr => hr.le))⟩
  refine limsup_le_of_le (by isBoundedDefault)
    (OddLevels.eventually_iff.2 ⟨1, fun r hr _ => ?_⟩)
  rw [key r (by omega)]
  split_ifs <;> simp

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']

/-- On every triangulation `lTV ≤ LTV`. -/
theorem lowerGrowthRate_le_upperGrowthRate (T : GluedTetrahedra M) :
    T.lowerGrowthRate ≤ T.upperGrowthRate :=
  lowerRate_le_upperRate _

/-- The Chen–Yang growth rate, where it exists, is both `lTV` and `LTV`. -/
theorem growthRates_of_hasGrowthRate (T : GluedTetrahedra M) {V : ℝ}
    (h : VolumeConjecture.HasGrowthRate T.invariantOdd V) :
    T.upperGrowthRate = (V : EReal) ∧ T.lowerGrowthRate = (V : EReal) :=
  rates_of_hasGrowthRate h

/-- On every triangulation both rates are at most a universal multiple of the number of
tetrahedra; in particular neither is `+∞`. -/
theorem growthRates_le_card_tet (T : GluedTetrahedra M) :
    T.upperGrowthRate ≤ ((110 * Real.pi * Real.log 2 * Fintype.card T.Tet : ℝ) : EReal) ∧
      T.lowerGrowthRate ≤ ((110 * Real.pi * Real.log 2 * Fintype.card T.Tet : ℝ) : EReal) ∧
      T.upperGrowthRate ≠ ⊤ ∧ T.lowerGrowthRate ≠ ⊤ :=
  have h := T.upperGrowthRate_le_card_tet
  have h' := (lowerGrowthRate_le_upperGrowthRate T).trans h
  ⟨h, h', ne_top_of_le_ne_top (EReal.coe_ne_top _) h, ne_top_of_le_ne_top (EReal.coe_ne_top _) h'⟩

/-- The rates do not change when the triangulation is carried along a homeomorphism. -/
theorem growthRates_transport (T : GluedTetrahedra M) (e : M ≃ₜ M') :
    (InvariantOddSanity.transport T e).upperGrowthRate = T.upperGrowthRate ∧
      (InvariantOddSanity.transport T e).lowerGrowthRate = T.lowerGrowthRate :=
  rates_congr (Eventually.of_forall fun r => InvariantOddSanity.invariantOdd_transport T e r)

/-- An example: the empty manifold, triangulated by no tetrahedra, has `TV_r = 1` at every level,
so both rates are `0`. -/
theorem exists_growthRates_eq_zero :
    ∃ T : GluedTetrahedra PEmpty.{1}, T.upperGrowthRate = 0 ∧ T.lowerGrowthRate = 0 := by
  classical
  let side : Empty × Bool ≃ Empty × Fin 4 := Equiv.equivOfIsEmpty _ _
  let perm : Empty → Equiv.Perm (Fin 4) := fun f => f.elim
  let ideal : Empty → Fin 4 → Prop := fun t => t.elim
  have : IsEmpty (GluedSpace side perm ideal) :=
    ⟨fun x => (Quot.exists_rep x).elim fun p _ => p.1.elim⟩
  let T : GluedTetrahedra PEmpty.{1} :=
    { Tet := Empty
      Face := Empty
      side := side
      perm := perm
      perm_apex := fun f => f.elim
      ideal := ideal
      ideal_perm := fun f => f.elim
      homeo := Homeomorph.empty }
  have hV : IsEmpty T.Vertex := ⟨fun x => (Quot.exists_rep x).elim fun p _ => p.1.1.elim⟩
  have hE : IsEmpty T.Edge := ⟨fun x => (Quot.exists_rep x).elim fun p _ => p.1.elim⟩
  have hT : IsEmpty T.Tet := inferInstanceAs (IsEmpty Empty)
  have hC : T.numClosedComponents = 0 := by
    have : IsEmpty (ConnectedComponents PEmpty.{1}) :=
      ⟨fun x => (ConnectedComponents.surjective_coe x).elim fun p _ => p.elim⟩
    rw [GluedTetrahedra.numClosedComponents]
    simp
  have h : ∀ r, T.invariantOdd r = T.invariantOdd 3 := fun r => by
    have hc : ∀ m, T.admissibleColourings m = {isEmptyElim} := fun m => by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun c _ => Subsingleton.elim _ _⟩
      simp [GluedTetrahedra.admissibleColourings]
      exact funext isEmptyElim
    simp [GluedTetrahedra.invariantOdd, hc, hC]
  have hne : T.invariantOdd 3 ≠ 0 := by
    rw [InvariantOddSanity.invariantOdd_three]
    exact zpow_ne_zero _ two_ne_zero
  refine ⟨T, ?_⟩
  have := rates_congr (v := T.invariantOdd) (w := fun _ => T.invariantOdd 3)
    (Eventually.of_forall h)
  exact ⟨this.1.trans (rates_const hne).1, this.2.trans (rates_const hne).2⟩

/-- The rates are monotone: if `|v r| ≤ |w r|` at all large odd levels, then the rates of `v` are
at most those of `w`. -/
theorem rates_mono (h : ∀ᶠ r in (atTop ⊓ 𝓟 {r : ℕ | Odd r}), ‖v r‖ ≤ ‖w r‖) :
    upperRate v ≤ upperRate w ∧ lowerRate v ≤ lowerRate w := by
  have h' : levelRate v ≤ᶠ[(atTop ⊓ 𝓟 {r : ℕ | Odd r})] levelRate w := h.mono fun r hr => by
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_) (EReal.coe_nonneg.2 (by positivity))
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hr
  exact ⟨limsup_le_limsup h', liminf_le_liminf h'⟩

/-- Monotonicity under Dehn filling: if the invariants of `M` are bounded by those of `M'` at all
odd levels `r ≥ 3`, as they are when `M` is a Dehn filling of `M'`, then `lTV(M) ≤ lTV(M')` and
`LTV(M) ≤ LTV(M')`. -/
theorem growthRates_le_of_norm_le (T : GluedTetrahedra M) (T' : GluedTetrahedra M')
    (h : ∀ r, Odd r → 3 ≤ r → ‖T.invariantOdd r‖ ≤ ‖T'.invariantOdd r‖) :
    T.upperGrowthRate ≤ T'.upperGrowthRate ∧ T.lowerGrowthRate ≤ T'.lowerGrowthRate :=
  rates_mono (OddLevels.eventually_iff.2 ⟨3, fun r hr hr' => h r hr' hr⟩)

/-- Example of the source's kind: the 3-sphere has a triangulation by one tetrahedron, with no
ideal vertex, on which `TV_r = η_r² / 2` with `η_r = 2 sin(2π/r) / √r` at every odd level `r ≥ 3`.
These numbers tend to `0`, but not exponentially fast: both rates are `0`, not `-∞`. -/
theorem exists_triangulation_sphere_growthRates :
    ∃ T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ t a, ¬ T.ideal t a) ∧ Nat.card T.Tet = 1 ∧
        (∀ r : ℕ, Odd r → 3 ≤ r → T.invariantOdd r =
          ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ^ 2 / 2) ∧
        Tendsto T.invariantOdd (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 0) ∧
        T.upperGrowthRate = 0 ∧ T.lowerGrowthRate = 0 := by
  refine ⟨FoldedTetrahedron.triangulation, fun _ _ => id, Nat.card_unique,
    fun r hr hr3 => FoldedTetrahedron.invariantOdd_eq hr hr3, ?_,
    FoldedTetrahedron.growthRates_eq_zero⟩
  have hlim : Tendsto (fun r : ℕ => (2 : ℝ) / r) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 2).mono_left inf_le_left
  refine squeeze_zero_norm' (OddLevels.eventually_iff.2 ⟨3, fun r hr hr' => ?_⟩) hlim
  rw [FoldedTetrahedron.invariantOdd_eq hr' hr, norm_div, norm_pow, Complex.norm_real,
    RCLike.norm_ofNat, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  rw [div_div, div_le_div_iff₀ (by positivity) hr0]
  nlinarith [Real.sin_sq_le_one (2 * Real.pi / r)]

/-- Every space homeomorphic to the 3-sphere has a triangulation with both rates `0`. -/
theorem exists_growthRates_eq_zero_of_homeomorph_sphere
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ M) :
    ∃ T : GluedTetrahedra M, T.upperGrowthRate = 0 ∧ T.lowerGrowthRate = 0 := by
  obtain ⟨T, -, -, -, -, h₁, h₂⟩ := exists_triangulation_sphere_growthRates
  exact ⟨_, (growthRates_transport T e).1.trans h₁, (growthRates_transport T e).2.trans h₂⟩

/-- Value: the numbers `c (r - a)^k`, `c ≠ 0`, have both rates `0`: only exponential growth
counts. -/
theorem rates_polynomial {c : ℂ} (hc : c ≠ 0) (k a : ℕ) :
    upperRate (fun r : ℕ => c * ((r - a : ℕ) : ℂ) ^ k) = 0 ∧
      lowerRate (fun r : ℕ => c * ((r - a : ℕ) : ℂ) ^ k) = 0 := by
  refine rates_of_hasGrowthRate (V := 0) ⟨?_, ?_⟩
  · exact OddLevels.eventually_iff.2 ⟨a + 1, fun r hr _ =>
      mul_ne_zero hc (pow_ne_zero k (Nat.cast_ne_zero.2 (by omega)))⟩
  · have hlog : Tendsto (fun r : ℕ => Real.log r / r) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have hup : Tendsto (fun r : ℕ => 2 * Real.pi / r * Real.log ‖c‖ +
        2 * Real.pi * k * (Real.log r / r)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).mul_const
        (Real.log ‖c‖)).add (hlog.const_mul (2 * Real.pi * k))
    have hlow : Tendsto (fun r : ℕ => 2 * Real.pi / r * Real.log ‖c‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).mul_const (Real.log ‖c‖)
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_).mono_left inf_le_left
    all_goals
      filter_upwards [eventually_ge_atTop (a + 1)] with r hr
      have ha : (1 : ℝ) ≤ (r - a : ℕ) := by exact_mod_cast (show 1 ≤ r - a by omega)
      have hle : ((r - a : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r a
      rw [norm_mul, norm_pow, Complex.norm_natCast,
        Real.log_mul (norm_ne_zero_iff.2 hc) (pow_ne_zero k (by linarith)), Real.log_pow, mul_add]
    · exact le_add_of_nonneg_right
        (mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.log_nonneg ha)))
    · rw [show 2 * Real.pi * k * (Real.log r / r) = 2 * Real.pi / r * (k * Real.log r) by ring]
      gcongr

/-- Example with boundary and zero simplicial volume: the complement of the unknot, a solid torus.
On its ideal triangulation by two tetrahedra `TV_r = TV_3 ≠ 0` at every odd level `r ≥ 3`, so both
rates are `0`. -/
theorem growthRates_unknotComplement :
    (∀ r : ℕ, Odd r → 3 ≤ r → unknotComplement.invariantOdd r = unknotComplement.invariantOdd 3) ∧
      unknotComplement.upperGrowthRate = 0 ∧ unknotComplement.lowerGrowthRate = 0 := by
  have hne : unknotComplement.invariantOdd 3 ≠ 0 := by
    rw [InvariantOddSanity.invariantOdd_three]
    exact zpow_ne_zero _ two_ne_zero
  have h := rates_congr (v := unknotComplement.invariantOdd)
    (w := fun _ => unknotComplement.invariantOdd 3)
    (OddLevels.eventually_iff.2 ⟨3, fun r hr hr' => unknotComplement.invariantOdd_eq hr' hr⟩)
  exact ⟨fun r hr hr3 => unknotComplement.invariantOdd_eq hr hr3,
    h.1.trans (rates_const hne).1, h.2.trans (rates_const hne).2⟩

/-- Example with two boundary tori and zero simplicial volume: the complement of the Hopf link, a
thickened torus.  On its ideal triangulation by three tetrahedra `TV_r = TV_3 (r - 1)/2`, which is
unbounded, and both rates are `0`. -/
theorem growthRates_hopfLinkComplement :
    (∀ r : ℕ, Odd r → 3 ≤ r → hopfLinkComplement.invariantOdd r =
        hopfLinkComplement.invariantOdd 3 * (((r - 1) / 2 : ℕ) : ℂ)) ∧
      hopfLinkComplement.upperGrowthRate = 0 ∧ hopfLinkComplement.lowerGrowthRate = 0 := by
  have hne : hopfLinkComplement.invariantOdd 3 / 2 ≠ 0 := by
    rw [InvariantOddSanity.invariantOdd_three]
    exact div_ne_zero (zpow_ne_zero _ two_ne_zero) two_ne_zero
  have h := rates_congr (v := hopfLinkComplement.invariantOdd)
    (w := fun r => hopfLinkComplement.invariantOdd 3 / 2 * ((r - 1 : ℕ) : ℂ) ^ 1)
    (OddLevels.eventually_iff.2 ⟨3, fun r hr hr' => by
      rw [hopfLinkComplement.invariantOdd_eq hr' hr]
      obtain ⟨n, rfl⟩ := hr'
      rw [show (2 * n + 1 - 1) / 2 = n by omega, show 2 * n + 1 - 1 = 2 * n by omega]
      push_cast
      ring⟩)
  exact ⟨fun r hr hr3 => hopfLinkComplement.invariantOdd_eq hr hr3,
    h.1.trans (rates_polynomial hne 1 1).1, h.2.trans (rates_polynomial hne 1 1).2⟩

/-- The choice of the triangulation does not matter on the 3-sphere: its triangulation by the
folded tetrahedron, with two vertices, and that by a tetrahedron glued to one vertex have the same
invariant at every odd level, and the same rates, both `0`. -/
theorem exists_two_triangulations_sphere_growthRates :
    ∃ T T' : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Nat.card T.Vertex = 2 ∧ Nat.card T'.Vertex = 1 ∧
        (∀ r, Odd r → 3 ≤ r → T.invariantOdd r = T'.invariantOdd r) ∧
        T.upperGrowthRate = T'.upperGrowthRate ∧ T'.upperGrowthRate = 0 ∧
        T.lowerGrowthRate = T'.lowerGrowthRate ∧ T'.lowerGrowthRate = 0 := by
  let T' := InvariantOddSanity.transport QuantumTeichmuller.TrefoilSphere.triangulation
    (Homeomorph.Set.univ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have h : ∀ r, Odd r → 3 ≤ r →
      FoldedTetrahedron.triangulation.invariantOdd r = T'.invariantOdd r := fun r hr hr3 => by
    rw [InvariantOddSanity.invariantOdd_transport, OneVertexSphere.invariantOdd_eq hr hr3,
      FoldedTetrahedron.invariantOdd_eq hr hr3]
  obtain ⟨h₁, h₂⟩ := rates_congr (OddLevels.eventually_iff.2 ⟨3, fun r hr hr' => h r hr' hr⟩)
  obtain ⟨h₁', h₂'⟩ := FoldedTetrahedron.growthRates_eq_zero
  exact ⟨FoldedTetrahedron.triangulation, T', FoldedTetrahedron.card_vertex,
    QuantumTeichmuller.TrefoilSphere.card_vertex, h, h₁, h₁.symm.trans h₁', h₂,
    h₂.symm.trans h₂'⟩

end TuraevViro.GrowthRateSanity
