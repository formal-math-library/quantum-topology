import Canon.Other.Proofs.Lemmas.Skein.Bullock.PlanarKnot
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicShadow
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.SharedArc

/-!
# Replacing consecutive pieces of a loop by one piece

Two families of pieces with embedded shadows agree except that some consecutive pieces of the first
correspond to a single piece of the second. If the paths over these are homotopic relative to
their ends off one point of the next piece, then the skeins of links through the two families
differ by a scalar.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.IsShadowFamily

open Skein
open SimpleClosedCurve (IsParameterChange)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {ι ι' : Type*} {succ : Equiv.Perm ι}
  {succ' : Equiv.Perm ι'}
  {P : ι → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {P' : ι' → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

/-- A family obtained from another by making one piece `z` out of the `n + 1` consecutive pieces
that start at `φ z`, all others being unchanged over the surface. -/
structure IsSplice (succ : Equiv.Perm ι) (succ' : Equiv.Perm ι')
    (P : ι → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (P' : ι' → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (φ : ι' → ι) (z : ι') (n : ℕ) : Prop where
  injective : Injective φ
  step : ∀ w, w ≠ z → succ (φ w) = φ (succ' w)
  jump : (succ ^ (n + 1)) (φ z) = φ (succ' z)
  outside : ∀ x, x ∉ range φ ↔ ∃ i, 0 < i ∧ i ≤ n ∧ x = (succ ^ i) (φ z)
  succ_ne : succ' z ≠ z
  same : ∀ w, w ≠ z → ∀ τ ∈ Icc (0 : ℝ) 1, (P' w (0, τ)).proj.1 = (P (φ w) (0, τ)).proj.1

namespace IsSplice

variable {φ : ι' → ι} {z : ι'} {n : ℕ} (hs : IsSplice succ succ' P P' φ z n) [Finite ι']
include hs

omit [IsManifold I ∞ F] in
/-- Up to the spliced piece the orbits of the piece after it correspond, and the orbit of the
first family is `n` pieces longer. -/
lemma orbit : 2 ≤ minimalPeriod succ' (succ' z) ∧
    (∀ i, i + 1 < minimalPeriod succ' (succ' z) → (succ' ^ i) (succ' z) ≠ z) ∧
    (∀ i, i < minimalPeriod succ' (succ' z) →
      (succ ^ i) (φ (succ' z)) = φ ((succ' ^ i) (succ' z))) ∧
    (succ' ^ (minimalPeriod succ' (succ' z) - 1)) (succ' z) = z ∧
    minimalPeriod succ (φ (succ' z)) = minimalPeriod succ' (succ' z) + n := by
  set r := succ' z
  set k := minimalPeriod succ' r
  have hk : 0 < k := IsPieceFamily.minimalPeriod_pos succ' r
  have hper : (succ' ^ k) r = r := by
    rw [Equiv.Perm.coe_pow]
    exact isPeriodicPt_minimalPeriod succ' r
  have hlast : (succ' ^ (k - 1)) r = z := succ'.injective (by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk, hper])
  have hne : ∀ i, i + 1 < k → (succ' ^ i) r ≠ z := by
    intro i hi he
    refine not_isPeriodicPt_of_pos_of_lt_minimalPeriod (f := succ') (Nat.succ_ne_zero i) hi ?_
    show succ'^[i + 1] r = r
    rw [← Equiv.Perm.coe_pow, pow_succ', Equiv.Perm.mul_apply, he]
  have hk2 : 2 ≤ k := by
    by_contra h
    refine hs.succ_ne ?_
    rwa [show k - 1 = 0 by omega, pow_zero, Equiv.Perm.one_apply] at hlast
  have hiter : ∀ i, i < k → (succ ^ i) (φ r) = φ ((succ' ^ i) r) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hs.step _ (hne i hi), pow_succ',
        Equiv.Perm.mul_apply]
  refine ⟨hk2, hne, hiter, hlast, ?_⟩
  have hz : (succ ^ (k - 1)) (φ r) = φ z := by rw [hiter _ (by omega), hlast]
  refine le_antisymm (IsPeriodicPt.minimalPeriod_le (by omega) ?_) ?_
  · show succ^[k + n] (φ r) = φ r
    rw [← Equiv.Perm.coe_pow, show k + n = n + 1 + (k - 1) by omega, pow_add,
      Equiv.Perm.mul_apply, hz]
    exact hs.jump
  · by_contra hlt
    set j := minimalPeriod succ (φ r)
    have hj : (succ ^ j) (φ r) = φ r := by
      rw [Equiv.Perm.coe_pow]
      exact isPeriodicPt_minimalPeriod succ (φ r)
    have hj0 : 0 < j := by
      refine minimalPeriod_pos_of_mem_periodicPts ⟨k + n, by omega, ?_⟩
      show succ^[k + n] (φ r) = φ r
      rw [← Equiv.Perm.coe_pow, show k + n = n + 1 + (k - 1) by omega, pow_add,
        Equiv.Perm.mul_apply, hz]
      exact hs.jump
    rcases lt_or_ge j k with hjk | hjk
    · rw [hiter j hjk] at hj
      refine not_isPeriodicPt_of_pos_of_lt_minimalPeriod (f := succ') hj0.ne' hjk ?_
      show succ'^[j] r = r
      rw [← Equiv.Perm.coe_pow]
      exact hs.injective hj
    · have hj' : (succ ^ (j - (k - 1))) (φ z) = φ r := by
        rw [← hz, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), hj]
      exact (hs.outside _).2 ⟨j - (k - 1), by omega, by omega, hj'.symm⟩ ⟨r, rfl⟩

variable [Finite ι]

omit [IsManifold I ∞ F] in
/-- Apart from the cycles of the spliced piece the two families have the same shadow. -/
lemma shadow_other_cycles :
    (⋃ w ∈ {w | ¬succ'.SameCycle (succ' z) w}, (fun τ => (P' w (0, τ)).proj.1) '' Icc 0 1) =
      ⋃ x ∈ {x | ¬succ.SameCycle (φ (succ' z)) x}, (fun τ => (P x (0, τ)).proj.1) '' Icc 0 1 := by
  obtain ⟨hk2, -, hiter, hlast, hk⟩ := hs.orbit
  set r := succ' z
  set k := minimalPeriod succ' r
  have hz : (succ ^ (k - 1)) (φ r) = φ z := by rw [hiter _ (by omega), hlast]
  have hout : ∀ x, x ∉ range φ → succ.SameCycle (φ r) x := fun x hx => by
    obtain ⟨i, -, -, rfl⟩ := (hs.outside x).1 hx
    rw [← hz]
    exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.sameCycle_pow_right.2 (.refl _ _))
  have hcyc : ∀ w, succ.SameCycle (φ r) (φ w) ↔ succ'.SameCycle r w := by
    intro w
    constructor
    · intro h
      obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow, ← iterate_mod_minimalPeriod_eq, hk, ← Equiv.Perm.coe_pow] at hi
      set j := i % (k + n)
      have hjlt : j < k + n := Nat.mod_lt _ (by omega)
      rcases lt_or_ge j k with hjk | hjk
      · rw [hiter j hjk] at hi
        exact ⟨j, by rw [zpow_natCast]; exact hs.injective hi⟩
      · refine absurd ⟨w, rfl⟩ ((hs.outside _).2 ⟨j - (k - 1), by omega, by omega, ?_⟩)
        rw [← hz, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), hi]
    · intro h
      obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow, ← iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow] at hi
      rw [← hi, ← hiter _ (Nat.mod_lt _ (by omega))]
      exact Equiv.Perm.sameCycle_pow_right.2 (.refl _ _)
  have hzc : succ'.SameCycle r z := Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)
  refine subset_antisymm (iUnion₂_subset fun w hw => ?_) (iUnion₂_subset fun x hx => ?_)
  · have hwz : w ≠ z := fun e => hw (e ▸ hzc)
    rintro _ ⟨τ, hτ, rfl⟩
    exact mem_iUnion₂.2 ⟨φ w, fun h => hw ((hcyc w).1 h), τ, hτ, (hs.same w hwz τ hτ).symm⟩
  · obtain ⟨w, rfl⟩ : x ∈ range φ := by_contra fun h => hx (hout x h)
    have hwz : w ≠ z := fun e => hx ((hcyc w).2 (e ▸ hzc))
    rintro _ ⟨τ, hτ, rfl⟩
    exact mem_iUnion₂.2 ⟨w, fun h => hx ((hcyc w).2 h), τ, hτ, hs.same w hwz τ hτ⟩

omit [Finite ι] in
/-- Before the spliced piece the two loops agree. -/
lemma shadowPath_eq_of_le (h : IsShadowFamily succ P) (h' : IsShadowFamily succ' P') {v : ℝ}
    (hv₀ : 0 ≤ v) (hv : v ≤ (minimalPeriod succ' (succ' z) : ℝ) - 1) :
    shadowPath succ P (φ (succ' z)) v = shadowPath succ' P' (succ' z) v := by
  obtain ⟨hk2, hne, hiter, -, -⟩ := hs.orbit
  set r := succ' z
  set k := minimalPeriod succ' r
  set i := min ⌊v⌋₊ (k - 2)
  have hi : i + 1 < k := by omega
  have hτ : v - i ∈ Icc (0 : ℝ) 1 := by
    have h1 : (i : ℝ) ≤ v := (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hv₀)
    refine ⟨by linarith, ?_⟩
    rcases le_total ⌊v⌋₊ (k - 2) with hle | hle
    · rw [show i = ⌊v⌋₊ from min_eq_left hle]
      linarith [Nat.lt_floor_add_one v]
    · rw [show i = k - 2 from min_eq_right hle, Nat.cast_sub hk2]
      push_cast
      linarith
  rw [show v = (v - i) + ((i : ℤ) : ℝ) by simp, shadowPath_add_intCast, shadowPath_add_intCast,
    zpow_natCast, zpow_natCast, hiter i (by omega),
    h.shadowPath_eq _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    h'.shadowPath_eq _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]
  exact (hs.same _ (hne i hi) _ hτ).symm

/-- If the replaced pieces are homotopic to the new one relative to the ends, off a point of the
next piece, the skeins of links through the families differ by a scalar. -/
theorem exists_mk_eq_smul [FiniteDimensional ℝ E] [T2Space F] (hE : finrank ℝ E = 2)
    (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ) (h : IsShadowFamily succ P)
    (h' : IsShadowFamily succ' P') {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) (G : ℝ × ℝ → F)
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1))
    (hG0 : ∀ v ∈ Icc (0 : ℝ) 1, G (0, v) = shadowPath succ P (φ z) ((n + 1) * v))
    (hG1 : ∀ v ∈ Icc (0 : ℝ) 1, G (1, v) = shadowPath succ' P' z v)
    (hGa : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 0) = shadowPath succ P (φ z) 0)
    (hGb : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 1) = shadowPath succ P (φ z) (n + 1))
    (havoid : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      G p ≠ (P (φ (succ' z)) (0, τ₀)).proj.1)
    {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hL : L.support = ⋃ x, (fun τ => P x (0, τ)) '' Icc 0 1)
    (hL' : L'.support = ⋃ w, (fun τ => P' w (0, τ)) '' Icc 0 1) :
    ∃ u : R, SkeinAlgebra.mk o R A L = u • SkeinAlgebra.mk o R A L' := by
  obtain ⟨hk2, -, hiter, hlast, hk⟩ := hs.orbit
  set r := succ' z with hr
  set k := minimalPeriod succ' r with hkdef
  obtain ⟨c, hc⟩ := h.exists_loopCurve (φ r)
  obtain ⟨d, hd⟩ := h'.exists_loopCurve r
  rw [hk] at hc
  rw [← hkdef] at hd
  obtain ⟨L₀, hv, hi, hsh, hmk⟩ :=
    h.exists_mk_eq_flatLift_mul hL o R A (r := φ r) (c := c) (by rw [hk]; exact hc)
  obtain ⟨L₀', hv', hi', hsh', hmk'⟩ := h'.exists_mk_eq_flatLift_mul hL' o R A hd
  have h₀ : SkeinAlgebra.mk o R A L₀ = SkeinAlgebra.mk o R A L₀' :=
    SkeinAlgebra.mk_eq_of_shadowPoints_eq o R A hv hi hv' hi'
      (by rw [hsh, hsh', hs.shadow_other_cycles])
  suffices hknot : IsFramingMultiple (thickeningOrientation o) R A
      (SkeinAlgebra.mk o R A c.flatLift) (SkeinAlgebra.mk o R A d.flatLift) by
    obtain ⟨j, hj⟩ := hknot
    refine ⟨↑((-(A ^ 3)) ^ j), ?_⟩
    rw [hmk, hmk', h₀, hj]
    exact smul_mul_assoc (_ : R) (SkeinAlgebra.mk o R A d.flatLift) _
  set C := shadowPath succ P (φ r)
  set D := shadowPath succ' P' r
  -- the loops in units of pieces
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hk2
  have hkn : (0 : ℝ) < (k : ℝ) + n := by positivity
  have hCc : ∀ v, C v = c (v / ((k : ℝ) + n)) := fun v => by
    rw [hc, Nat.cast_add, mul_div_cancel₀ _ hkn.ne']
  have hDc : ∀ v, D v = d (v / k) := fun v => by rw [hd, mul_div_cancel₀ _ hk0.ne']
  have hCcont : Continuous C := by
    rw [funext hCc]
    exact c.contMDiff_toFun.continuous.comp (continuous_id.div_const _)
  have hzit : (succ ^ (k - 1)) (φ r) = φ z := by rw [hiter _ (by omega), hlast]
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hCz : ∀ v, C (v + ((k : ℝ) - 1)) = shadowPath succ P (φ z) v := fun v => by
    show shadowPath succ P (φ r) _ = _
    rw [show (k : ℝ) - 1 = (((k - 1 : ℕ) : ℤ) : ℝ) by rw [hk1]; push_cast; ring,
      shadowPath_add_intCast, zpow_natCast, hzit]
  have hDz : ∀ v, D (v + ((k : ℝ) - 1)) = shadowPath succ' P' z v := fun v => by
    show shadowPath succ' P' r _ = _
    rw [show (k : ℝ) - 1 = (((k - 1 : ℕ) : ℤ) : ℝ) by rw [hk1]; push_cast; ring,
      shadowPath_add_intCast, zpow_natCast, hlast]
  have hCper : ∀ v, C (v + ((k : ℝ) + n)) = C v := fun v => by
    rw [hCc, hCc, add_div, div_self hkn.ne']; exact c.periodic _
  have hDper : ∀ v, D (v + k) = D v := fun v => by
    rw [hDc, hDc, add_div, div_self hk0.ne']; exact d.periodic _
  have hCD : ∀ v, 0 ≤ v → v ≤ (k : ℝ) - 1 → C v = D v := fun v h₀ h₁ =>
    hs.shadowPath_eq_of_le h h' h₀ h₁
  -- the homotopy of the spliced pieces for all arguments, and its distance from the core
  let G' : ℝ × ℝ → F := fun p =>
    G ((projIcc 0 1 zero_le_one p.1 : ℝ), (projIcc 0 1 zero_le_one p.2 : ℝ))
  have hG'cont : Continuous G' := hG.comp_continuous
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
    fun p => ⟨(projIcc (0 : ℝ) 1 zero_le_one p.1).2, (projIcc (0 : ℝ) 1 zero_le_one p.2).2⟩
  have hG' : ∀ s v, s ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → G' (s, v) = G (s, v) :=
      fun s v a b => by
    simp only [G', projIcc_of_mem _ a, projIcc_of_mem _ b]
  have hclosed : IsClosed (G '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hG).isClosed
  have hq : C τ₀ ∉ G '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨p, hp, e⟩
    refine havoid p hp (e.trans ?_)
    exact h.shadowPath_eq _ ⟨by linarith [hτ₀.1], by linarith [hτ₀.2]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hCcont.continuousAt.eventually (hclosed.isOpen_compl.mem_nhds hq))
  set a := min (1 / 12) (min (τ₀ / 2) ((1 - τ₀) / 2))
  have ha : 0 < a := lt_min (by norm_num) (lt_min (by linarith [hτ₀.1]) (by linarith [hτ₀.2]))
  have ha12 : a ≤ 1 / 12 := min_le_left _ _
  have haτ : a ≤ τ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have haτ' : a ≤ (1 - τ₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set α := min (a / 2) (ε / 2)
  have hα : 0 < α := lt_min (by linarith) (by linarith)
  have hαa : α < a := (min_le_left _ _).trans_lt (by linarith)
  have hαε : α < ε := (min_le_right _ _).trans_lt (by linarith)
  -- parameters that run at unit speed near `τ₀`
  have hparam : ∀ N : ℝ, 1 ≤ N → ∃ w : ℝ → ℝ, IsParameterChange (fun t => w t / N) ∧
      StrictMono w ∧ (∀ t, w (t + 1) = w t + N) ∧ ∀ t, |t| ≤ 1 / 12 → w t = τ₀ + t := by
    intro N hN
    have hN0 : 0 < N := by linarith
    obtain ⟨u, hu, huS, hu1⟩ := BandModel.exists_parameterChange_eq (S := fun t => t / N)
      (contDiff_id.div_const _) (fun t _ => by simp [hN0]) fun t => by
        rw [show t * (t / N - t) = -(t ^ 2 * (1 - 1 / N)) by ring, neg_nonpos]
        exact mul_nonneg (sq_nonneg t) (sub_nonneg.2 ((div_le_one hN0).2 hN))
    have hmono : StrictMono u := by
      rcases hu.contDiff.continuous.strictMono_of_inj hu.injective with h | h
      · exact h
      · have h1 := hu1 0
        rw [zero_add] at h1
        linarith [h (show (0 : ℝ) < 1 by norm_num)]
    refine ⟨fun t => τ₀ + N * u t, ?_, fun s t hst => ?_, fun t => ?_, fun t ht => ?_⟩
    · refine ⟨(contDiff_const.add (contDiff_const.mul hu.contDiff)).div_const _, fun t => ?_,
        1, .inl rfl, fun t => ?_⟩
      · simp [hN0.ne', hu.deriv_ne_zero t]
      · simp only [hu1]; field_simp; push_cast; ring
    · simpa using mul_lt_mul_of_pos_left (hmono hst) hN0
    · simp only [hu1]; ring
    · simp only [huS t ht, mul_div_cancel₀ _ hN0.ne']
  obtain ⟨w, hwu, hwm, hw1, hwc⟩ := hparam ((k : ℝ) + n) (by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  obtain ⟨w', hwu', hwm', hw1', hwc'⟩ := hparam (k : ℝ) (by exact_mod_cast (by omega : 1 ≤ k))
  let γ := c.reparam _ hwu
  let δ := d.reparam _ hwu'
  have hγ : ∀ t, γ t = C (w t) := fun t => (hCc (w t)).symm
  have hδ : ∀ t, δ t = D (w' t) := fun t => (hDc (w' t)).symm
  have hsame : ∀ t ∈ Icc (-a) a, δ t = γ t := fun t ht => by
    have ht' : |t| ≤ 1 / 12 := (abs_le.2 ht).trans ha12
    rw [hγ, hδ, hwc t ht', hwc' t ht', hCD _ (by linarith [ht.1]) ?_]
    linarith [ht.2, (show (2 : ℝ) ≤ k by exact_mod_cast hk2)]
  -- the endpoints of the moving part
  have hwa : w a = τ₀ + a ∧ w' a = τ₀ + a := by
    constructor
    · exact hwc a (by rwa [abs_of_pos ha])
    · exact hwc' a (by rwa [abs_of_pos ha])
  have hwb : w (1 - a) = τ₀ - a + (k + n) ∧ w' (1 - a) = τ₀ - a + k := by
    rw [show (1 : ℝ) - a = -a + 1 by ring, hw1, hw1', hwc _ (by rwa [abs_neg, abs_of_pos ha]),
      hwc' _ (by rwa [abs_neg, abs_of_pos ha])]
    exact ⟨rfl, rfl⟩
  set m : ℝ := (k : ℝ) - 1 with hm
  have hm1 : 1 ≤ m := by linarith [(show (2 : ℝ) ≤ k by exact_mod_cast hk2)]
  let θ : ℝ → ℝ := fun v => v + n * max 0 (min 1 (v - m))
  have hθle : ∀ v, v ≤ m → θ v = v := fun v hv => by
    simp [θ, max_eq_left (min_le_of_right_le (sub_nonpos.2 hv))]
  have hθge : ∀ v, m + 1 ≤ v → θ v = v + n := fun v hv => by
    simp [θ, min_eq_left (show 1 ≤ v - m by linarith)]
  let K : ℝ × ℝ → F := fun p =>
    if p.2 ≤ m then C p.2 else if p.2 ≤ m + 1 then G' (p.1, p.2 - m) else C (p.2 + n)
  let P₁ : ℝ × ℝ → F := fun p => C ((1 - 2 * p.1) * w p.2 + 2 * p.1 * θ (w' p.2))
  let P₂ : ℝ × ℝ → F := fun p => K (2 * p.1 - 1, w' p.2)
  have hKcont : Continuous K := by
    refine Continuous.if_le (hCcont.comp continuous_snd) (Continuous.if_le
      (hG'cont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)))
      (hCcont.comp (continuous_snd.add continuous_const)) continuous_snd continuous_const ?_)
      continuous_snd continuous_const ?_
    · intro p hp
      show G' (p.1, p.2 - m) = C (p.2 + n)
      rw [hp, show m + 1 - m = 1 by ring]
      simp only [G']
      rw [show ((projIcc (0 : ℝ) 1 zero_le_one 1 : Icc (0 : ℝ) 1) : ℝ) = 1 by simp,
        hGb _ (projIcc (0 : ℝ) 1 zero_le_one p.1).2, ← hCz]
      congr 1
      ring
    · intro p hp
      rw [if_pos (by linarith : p.2 ≤ m + 1), hp, sub_self]
      simp only [G']
      rw [show ((projIcc (0 : ℝ) 1 zero_le_one 0 : Icc (0 : ℝ) 1) : ℝ) = 0 by simp,
        hGa _ (projIcc (0 : ℝ) 1 zero_le_one p.1).2, ← hCz, zero_add]
  have hK0 : ∀ v, K (0, v) = C (θ v) := by
    intro v
    simp only [K]
    split_ifs with h₁ h₂
    · rw [hθle v h₁]
    · rw [hG' _ _ (by simp) ⟨by linarith, by linarith⟩, hG0 _ ⟨by linarith, by linarith⟩, ← hCz]
      congr 1
      simp [θ, min_eq_right (show v - m ≤ 1 by linarith),
        max_eq_right (show 0 ≤ v - m by linarith)]
      ring
    · rw [hθge v (by linarith)]
  have hmem : ∀ t ∈ Icc a (1 - a), w t ∈ Icc (τ₀ + a) (τ₀ - a + (k + n)) ∧
      w' t ∈ Icc (τ₀ + a) (τ₀ - a + k) := fun t ht =>
    ⟨⟨hwa.1 ▸ hwm.monotone ht.1, hwb.1 ▸ hwm.monotone ht.2⟩,
      ⟨hwa.2 ▸ hwm'.monotone ht.1, hwb.2 ▸ hwm'.monotone ht.2⟩⟩
  have hθmem : ∀ t ∈ Icc a (1 - a), θ (w' t) ∈ Icc (τ₀ + a) (τ₀ - a + (k + n)) := fun t ht => by
    obtain ⟨h₁, h₂⟩ := (hmem t ht).2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h₃ : max 0 (min 1 (w' t - m)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h₄ := mul_le_mul_of_nonneg_left h₃ hn
    have h₅ := mul_nonneg hn (le_max_left 0 (min 1 (w' t - m)))
    constructor <;> simp only [θ] <;> linarith
  -- the core stays free
  have hcore : ∀ x ∈ Icc (τ₀ + a) (τ₀ - a + (k + n)), C x ∉ γ.toFun '' Icc (-α) α := by
    rintro x hx ⟨t, ht, e⟩
    have e' : C (w t) = C x := (hγ t).symm.trans e
    rw [hwc t ((abs_le.2 ht).trans (hαa.le.trans ha12))] at e'
    obtain ⟨j, hj⟩ := h.exists_eq_add_of_shadowPath_eq e'
    rw [hk] at hj
    push_cast at hj
    rcases le_or_gt j 0 with hj0 | hj0
    · have : ((k : ℝ) + n) * j ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hkn.le (by exact_mod_cast hj0)
      linarith [hx.1, ht.2, hαa]
    · have : (k : ℝ) + n ≤ ((k : ℝ) + n) * j :=
        le_mul_of_one_le_right hkn.le (by exact_mod_cast hj0)
      linarith [hx.2, ht.1, hαa]
  have hfree : ∀ p, G' p ∉ γ.toFun '' Icc (-α) α := by
    rintro p ⟨t, ht, e⟩
    have e' : C (τ₀ + t) = G' p := by
      rw [← hwc t ((abs_le.2 ht).trans (hαa.le.trans ha12)), ← hγ]; exact e
    refine hball (show dist (τ₀ + t) τ₀ < ε by
      rw [Real.dist_eq, add_sub_cancel_left]; exact (abs_le.2 ht).trans_lt hαε) ?_
    exact e' ▸ ⟨_, ⟨(projIcc (0 : ℝ) 1 zero_le_one p.1).2,
      (projIcc (0 : ℝ) 1 zero_le_one p.2).2⟩, rfl⟩
  have hknot := isFramingMultiple_mk_flatLift_of_sharedArc hE o R A γ δ hα hαa (by linarith)
    hsame (fun p => if p.1 ≤ 1 / 2 then P₁ p else P₂ p) ?_ ?_ ?_ ?_ ?_ ?_
  · have hcγ : SkeinAlgebra.mk o R A c.flatLift = SkeinAlgebra.mk o R A γ.flatLift :=
      SkeinAlgebra.mk_eq_of_isIsotopic o R A (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq
        (SimpleClosedCurve.range_reparam c hwu).symm)
    have hdδ : SkeinAlgebra.mk o R A d.flatLift = SkeinAlgebra.mk o R A δ.flatLift :=
      SkeinAlgebra.mk_eq_of_isIsotopic o R A (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq
        (SimpleClosedCurve.range_reparam d hwu').symm)
    rw [hcγ, hdδ]
    exact hknot
  · have hwc₀ : Continuous w := by
      have := (contDiff_const (c := (k : ℝ) + n)).mul hwu.contDiff |>.continuous
      simpa [mul_div_cancel₀ _ hkn.ne'] using this
    have hwc₁ : Continuous w' := by
      have := (contDiff_const (c := (k : ℝ))).mul hwu'.contDiff |>.continuous
      simpa [mul_div_cancel₀ _ hk0.ne'] using this
    refine (Continuous.if_le (f' := P₁) (g' := P₂) (hCcont.comp ?_) (hKcont.comp (by fun_prop))
      continuous_fst continuous_const fun p hp => ?_).continuousOn
    · simp only [θ]; fun_prop
    · show P₁ p = P₂ p
      simp only [P₁, P₂, hp]
      norm_num
      exact (hK0 _).symm
  · rintro ⟨s, t⟩ ⟨hs', ht⟩
    change s ∈ Icc (0 : ℝ) 1 at hs'
    change t ∈ Icc a (1 - a) at ht
    obtain ⟨h₁, h₂⟩ := hmem t ht
    show (if s ≤ 1 / 2 then P₁ (s, t) else P₂ (s, t)) ∉ _
    split_ifs with hhalf
    · exact hcore _ (convex_Icc _ _ h₁ (hθmem t ht) (show (0 : ℝ) ≤ 1 - 2 * s by linarith)
        (show (0 : ℝ) ≤ 2 * s by linarith [hs'.1]) (by ring))
    · simp only [P₂, K]
      split_ifs with g₁ g₂
      · exact hcore _ ⟨h₂.1, by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n), h₂.2]⟩
      · exact hfree _
      · exact hcore _ ⟨by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n), h₂.1], by linarith [h₂.2]⟩
  · intro t ht
    simp [P₁, hγ]
  · intro t ht
    obtain ⟨-, h₂⟩ := hmem t ht
    simp only [show ¬(1 : ℝ) ≤ 1 / 2 by norm_num, if_false, P₂, K, hδ]
    norm_num
    split_ifs with g₁ g₂
    · exact hCD _ (by linarith [h₂.1, hτ₀.1]) g₁
    · rw [hG' _ _ (by simp) ⟨by linarith, by linarith⟩, hG1 _ ⟨by linarith, by linarith⟩, ← hDz]
      congr 1
      ring
    · rw [show w' t = w' t - k + k by ring, hDper, show w' t - k + k + n = w' t - k + ((k : ℝ) + n)
        by ring, hCper, hCD _ (by linarith) (by linarith [h₂.2])]
  · intro s hs'
    simp only [P₁, P₂, K, hwa, hγ]
    rw [hθle _ (by linarith : τ₀ + a ≤ m), if_pos (by linarith : τ₀ + a ≤ m)]
    split_ifs <;> congr 1; ring
  · intro s hs'
    simp only [P₁, P₂, K, hwb, hγ]
    rw [hθge _ (by linarith : m + 1 ≤ τ₀ - a + k), if_neg (by linarith : ¬τ₀ - a + k ≤ m),
      if_neg (by linarith : ¬τ₀ - a + k ≤ m + 1)]
    split_ifs <;> congr 1 <;> ring

end IsSplice

end Canon.IsShadowFamily

end
