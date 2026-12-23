import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxMix
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxPerturb
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxSection

/-!
# Close diagrams in general position differ by graph moves

Two close curve systems in general position with a diagram without crossings are joined window by
window: in each window the first is mixed with the second and the two transitions are brought to
general position. Each step changes the curves in one box only, so it is a graph move.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B : CurveDiagram S}

/-- Curves that agree near a parameter have one velocity there. -/
lemma velocity_eq_of_eqOn {isArc : Bool} {f g : ℝ → S.carrier} {U : Set ℝ} {t : ℝ} (hU : IsOpen U)
    (ht : t ∈ U) (htP : t ∈ paramDomain isArc) (h : ∀ u ∈ U ∩ paramDomain isArc, f u = g u) :
    curveVelocityWithin S isArc f t = curveVelocityWithin S isArc g t := by
  have he : f =ᶠ[𝓝[paramDomain isArc] t] g := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ht)] with u hu hu'
    exact h u ⟨hu', hu⟩
  rw [curveVelocityWithin, curveVelocityWithin, he.mfderivWithin_eq (h t ⟨ht, htP⟩)]
  rfl

/-- The weight of the window `k` of `N`: one on it and zero half a window away. -/
def windowWeight (N k : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((N * t - k + 2 / 5) * (10 / 3)) *
    Real.smoothTransition ((7 / 5 - (N * t - k)) * (10 / 3))

lemma isMixWeight_windowWeight {N k : ℕ} (hN : 0 < N) :
    IsMixWeight (windowWeight N k) (((k : ℝ) - 1 / 2) / N) (((k : ℝ) + 3 / 2) / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, fun t => ⟨mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩, fun t ht => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp ((((contDiff_const.mul contDiff_id).sub
      contDiff_const).add contDiff_const).mul contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
          contDiff_const))
  · rw [mem_Ioo, not_and_or, not_lt, not_lt, le_div_iff₀ hN', div_le_iff₀ hN'] at ht
    rcases ht with h | h
    · rw [windowWeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [windowWeight, Real.smoothTransition.zero_of_nonpos
        (x := (7 / 5 - (N * t - k)) * (10 / 3)) (by linarith), mul_zero]

lemma windowWeight_eq_zero_or_one {N k : ℕ} {t : ℝ}
    (h₁ : (N : ℝ) * t - k ∉ Icc (-(2 / 5) : ℝ) (-(1 / 10)))
    (h₂ : (N : ℝ) * t - k ∉ Icc (11 / 10 : ℝ) (7 / 5)) :
    windowWeight N k t = 0 ∨ windowWeight N k t = 1 := by
  set u := (N : ℝ) * t - k
  rcases lt_or_ge u (-(2 / 5)) with a | a
  · exact .inl (by rw [windowWeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  rcases lt_or_ge (7 / 5) u with b | b
  · exact .inl (by rw [windowWeight, Real.smoothTransition.zero_of_nonpos
      (x := (7 / 5 - u) * (10 / 3)) (by linarith), mul_zero])
  have c : -(1 / 10) < u := not_le.1 fun hh => h₁ ⟨a, hh⟩
  have d : u < 11 / 10 := not_le.1 fun hh => h₂ ⟨hh, b⟩
  exact .inr (by rw [windowWeight, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (x := (7 / 5 - u) * (10 / 3)) (by linarith), one_mul])

lemma windowWeight_eq_one {N k : ℕ} {t : ℝ} (h : (N : ℝ) * t - k ∈ Icc (-(1 / 10) : ℝ) (11 / 10)) :
    windowWeight N k t = 1 := by
  rw [windowWeight, Real.smoothTransition.one_of_one_le (by linarith [h.1]),
    Real.smoothTransition.one_of_one_le (x := (7 / 5 - (N * t - k)) * (10 / 3))
      (by linarith [h.2]), one_mul]

/-- The parameters of the two transitions of the window `k` of `N`. -/
def windowTransition (isArc : Bool) (N k : ℕ) : Set ℝ :=
  {t : ℝ | (N : ℝ) * t - k ∈ Icc (-(2 / 5) : ℝ) (-(1 / 10)) ∪ Icc (11 / 10 : ℝ) (7 / 5)} ∩
    paramDomain isArc

namespace BoxSystem

variable {W : BoxSystem A B}

/-- In the windows below `m` the curves `g` are those of `c'`, away from them those of `c`. -/
structure IsPartlyChanged (D : W.Windows) (m : Fin B.numCurves → ℕ)
    (c c' g : Fin B.numCurves → ℝ → S.carrier) : Prop where
  done : ∀ j, ∀ t ∈ paramDomain (B.isArc j), m j ≠ 0 → 0 ≤ (D.num j : ℝ) * t →
    (D.num j : ℝ) * t ≤ m j → g j t = c' j t
  untouched : ∀ j, ∀ t ∈ paramDomain (B.isArc j),
    (m j = 0 ∨ (m j : ℝ) + 1 / 2 ≤ D.num j * t ∧ (D.num j : ℝ) * t ≤ D.num j - 1 / 2) →
      g j t = c j t

namespace IsPartlyChanged

variable {D : W.Windows} {m : Fin B.numCurves → ℕ} {c c' g : Fin B.numCurves → ℝ → S.carrier}
  (h : IsPartlyChanged D m c c' g) (hg : B.IsShapedCurves g)

include h hg

lemma eq_done (hc' : B.IsShapedCurves c') {j : Fin B.numCurves} {t : ℝ}
    (ht : t ∈ paramDomain (B.isArc j)) {z : ℤ} (hz : IsShift (B.isArc j) z)
    (h0 : 0 < (D.num j : ℝ) * (t + z)) (h1 : (D.num j : ℝ) * (t + z) < m j) :
    g j t = c' j t ∧ curveVelocityWithin S (B.isArc j) (g j) t =
      curveVelocityWithin S (B.isArc j) (c' j) t := by
  have hm : m j ≠ 0 := fun e => by rw [e] at h1; simp at h1; linarith
  have htz := add_mem_paramDomain hz ht
  constructor
  · rw [← hg.apply_add hz, ← hc'.apply_add hz]
    exact h.done j _ htz hm h0.le h1.le
  · rw [← hg.velocity_add hz, ← hc'.velocity_add hz]
    exact velocity_eq_of_eqOn (isOpen_Ioo.preimage (continuous_const.mul continuous_id))
      (show t + z ∈ (fun u : ℝ => (D.num j : ℝ) * u) ⁻¹' Ioo 0 (m j : ℝ) from ⟨h0, h1⟩) htz
      fun u hu => h.done j u hu.2 hm hu.1.1.le hu.1.2.le

lemma eq_untouched (hc : B.IsShapedCurves c) {j : Fin B.numCurves} {t : ℝ}
    (ht : t ∈ paramDomain (B.isArc j)) {z : ℤ} (hz : IsShift (B.isArc j) z)
    (h0 : m j = 0 ∨ (m j : ℝ) + 1 / 2 < D.num j * (t + z) ∧
      (D.num j : ℝ) * (t + z) < D.num j - 1 / 2) :
    g j t = c j t ∧ curveVelocityWithin S (B.isArc j) (g j) t =
      curveVelocityWithin S (B.isArc j) (c j) t := by
  have htz := add_mem_paramDomain hz ht
  constructor
  · rw [← hg.apply_add hz, ← hc.apply_add hz]
    exact h.untouched j _ htz (h0.imp id fun hh => ⟨hh.1.le, hh.2.le⟩)
  · rw [← hg.velocity_add hz, ← hc.velocity_add hz]
    rcases h0 with h0 | ⟨h0, h1⟩
    · exact velocity_eq_of_eqOn isOpen_univ (mem_univ _) htz
        fun u hu => h.untouched j u hu.2 (.inl h0)
    · exact velocity_eq_of_eqOn (isOpen_Ioo.preimage (continuous_const.mul continuous_id))
        (show t + z ∈ (fun u : ℝ => (D.num j : ℝ) * u) ⁻¹'
          Ioo ((m j : ℝ) + 1 / 2) (D.num j - 1 / 2) from ⟨h0, h1⟩) htz
        fun u hu => h.untouched j u hu.2 (.inr ⟨hu.1.1.le, hu.1.2.le⟩)

end IsPartlyChanged

variable {P : (Fin B.numCurves → ℝ → S.carrier) → Prop}

/-- When it is asked for, a zone of a window is brought to general position. -/
lemma exists_zone_step (hP : B.IsOpenInFamilies P)
    (hPc : ∀ g, B.IsShapedCurves g → P g → W.IsControlled g) (x : B.ends ⊕ Fin W.numInner) {l : ℤ}
    (hl : IsShift (B.isArc (W.box x).curve) l) {N k : ℕ} (hN : 8 ≤ N)
    (hmem : ∀ t ∈ Icc (((k : ℝ) - 3) / N) (((k : ℝ) + 3) / N),
      t + l ∈ Ioo (W.box x).left (W.box x).right)
    (hcar : ∀ g, B.IsShapedCurves g → P g → ∀ t ∈ Icc (((k : ℝ) - 3) / N) (((k : ℝ) + 3) / N) ∩
      innerDomain (B.isArc (W.box x).curve), g (W.box x).curve (t + l) ∈ (W.box x).region.carrier)
    {p q : ℝ} (hp : -(1 / 2) ≤ p) (hq : q ≤ 3 / 2)
    {g : Fin B.numCurves → ℝ → S.carrier} (hg : B.IsShapedCurves g) (hPg : P g) (cond : Prop) :
    ∃ g', B.IsShapedCurves g' ∧ P g' ∧
      (∀ j (t : ℝ), (cond → j = (W.box x).curve → ∀ z : ℤ, IsShift (B.isArc j) z →
        (N : ℝ) * (t + z) - k ∉ Ioo p q) → g' j t = g j t) ∧
      (cond → ∀ t ∈ paramDomain (B.isArc (W.box x).curve), (N : ℝ) * t - k ∈ Ioo p q →
        IsGoodAt A B g' (W.box x).curve t) ∧
      ∀ j, ∀ t ∈ paramDomain (B.isArc j), IsGoodAt A B g j t → IsGoodAt A B g' j t := by
  by_cases hcond : cond
  swap
  · exact ⟨g, hg, hPg, fun _ _ _ => rfl, fun h => absurd h hcond, fun _ _ _ h => h⟩
  have hN' : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hsub : ∀ t ∈ Icc (((k : ℝ) + p) / N - 1 / N) (((k : ℝ) + q) / N + 1 / N),
      t ∈ Icc (((k : ℝ) - 3) / N) (((k : ℝ) + 3) / N) := fun t ht => by
    rw [← sub_div, ← add_div, mem_Icc, div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)] at ht
    rw [mem_Icc, div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpc : W.IsPiece x l (((k : ℝ) + p) / N) (((k : ℝ) + q) / N) (1 / N) := by
    refine ⟨hl, by positivity, ?_, fun t ht => hmem t (hsub t ht.1)⟩
    rw [← sub_div, ← add_div, div_add_one (by linarith), div_le_div_iff_of_pos_right (by linarith)]
    linarith
  obtain ⟨G, hG, -, hGP, heq, hgood, hold⟩ := hpc.exists_good_step (hPc g hg hPg) (fun t ht => by
    have hpos : (0 : ℝ) < 1 / N := by positivity
    exact hcar g hg hPg t ⟨hsub t ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, ht.2⟩) hP hPc hPg
  have hiff : ∀ u : ℝ, (N : ℝ) * u - k ∈ Ioo p q ↔
      u ∈ Ioo (((k : ℝ) + p) / N) (((k : ℝ) + q) / N) := fun u => by
    rw [mem_Ioo, mem_Ioo, div_lt_iff₀ (by linarith), lt_div_iff₀ (by linarith)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  exact ⟨G 1, hG.isShapedCurves 1, hGP 1, fun j t h => heq 1 j t fun hj z hz hm =>
      h hcond hj z hz ((hiff _).2 hm), fun _ t ht hu => hgood t ⟨(hiff t).1 hu, ht⟩, hold⟩

/-- Curves as close as `η` on the transitions of the window `k` of the curve `i` mix to curves as
close as the two, with a bound not below `ε`. -/
def Windows.Mixes (D : W.Windows) (i : Fin B.numCurves) (k : ℕ) (ε η : ℝ) : Prop :=
  ∀ d e, B.IsShapedCurves d →
      B.IsShapedCurves e → ∀ ε' ≥ ε, W.IsClose ε' d → W.IsClose ε' e →
      (∀ t ∈ windowTransition (B.isArc i) (D.num i) k, ∀ f, f = d ∨ f = e →
        ‖(W.box (D.box i k)).point f (t + D.shift i k) -
            (W.box (D.box i k)).point B.curve (t + D.shift i k)‖ ≤ η ∧
        ‖(W.box (D.box i k)).velocity f (t + D.shift i k) -
            (W.box (D.box i k)).velocity B.curve (t + D.shift i k)‖ ≤ η) →
      ∃ g, B.IsShapedCurves g ∧ W.IsClose ε' g ∧
        (∀ j, ∀ t ∈ paramDomain (B.isArc j), (j = i → ∀ z : ℤ, IsShift (B.isArc j) z →
            t + z ∈ Ioo (((k : ℝ) - 1 / 2) / D.num i) (((k : ℝ) + 3 / 2) / D.num i) →
              windowWeight (D.num i) k (t + z) = 0) →
          g j t = d j t ∧
            curveVelocityWithin S (B.isArc j) (g j) t = curveVelocityWithin S (B.isArc j) (d j) t) ∧
        (∀ t ∈ Ioo (((k : ℝ) - 1 / 2) / D.num i) (((k : ℝ) + 3 / 2) / D.num i) ∩
            paramDomain (B.isArc i), windowWeight (D.num i) k t = 1 →
          g i t = e i t ∧
            curveVelocityWithin S (B.isArc i) (g i) t = curveVelocityWithin S (B.isArc i) (e i) t) ∧
        (∀ t ∈ Ioo (((k : ℝ) - 1 / 2) / D.num i) (((k : ℝ) + 3 / 2) / D.num i) ∩
            paramDomain (B.isArc i), d i t = e i t → g i t = e i t ∧
          (curveVelocityWithin S (B.isArc i) (d i) t = curveVelocityWithin S (B.isArc i) (e i) t →
            curveVelocityWithin S (B.isArc i) (g i) t =
              curveVelocityWithin S (B.isArc i) (e i) t)) ∧
        ∀ j (t : ℝ), (j = i → ∀ z : ℤ, IsShift (B.isArc j) z →
            t + z ∉ Ioo (((k : ℝ) - 1 / 2) / D.num i) (((k : ℝ) + 3 / 2) / D.num i)) →
          g j t = d j t

lemma Windows.eventually_mixes (D : W.Windows) (i : Fin B.numCurves) {k : ℕ} (hk : k < D.num i)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ η in 𝓝[>] (0 : ℝ), D.Mixes i k ε η := by
  unfold Windows.Mixes
  obtain ⟨x, l, hx, hl, hmem, ex, el⟩ :
      ∃ x l, (W.box x).curve = i ∧ IsShift (B.isArc i) l ∧
        (∀ t ∈ Icc (((k : ℝ) - 3) / D.num i) (((k : ℝ) + 3) / D.num i),
          t + (l : ℤ) ∈ Ioo (W.box x).left (W.box x).right ∧
            (t ∈ innerDomain (B.isArc i) → t + (l : ℤ) ∈ (W.box x).core)) ∧
        D.box i k = x ∧ D.shift i k = l :=
    ⟨_, _, D.curve_eq i k hk.le, D.isShift i k hk.le, D.mem i k hk.le, rfl, rfl⟩
  simp only [ex, el]
  clear ex el
  subst hx
  set N := D.num (W.box x).curve
  have hN : (8 : ℝ) ≤ N := by exact_mod_cast D.le_num _
  have hsub : ∀ t : ℝ, (N : ℝ) * t - k ∈ Icc (-(3 / 4) : ℝ) (7 / 4) →
      t ∈ Icc (((k : ℝ) - 3) / N) (((k : ℝ) + 3) / N) := fun t ht => by
    rw [mem_Icc, div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpc : W.IsPiece x l (((k : ℝ) - 1 / 2) / N) (((k : ℝ) + 3 / 2) / N) (1 / (4 * N)) := by
    refine ⟨hl, by positivity, ?_, fun t ht => (hmem t (hsub t ?_)).1⟩
    · field_simp
      linarith
    · obtain ⟨⟨h1, h2⟩, -⟩ := ht
      field_simp at h1 h2
      exact ⟨by linarith, by linarith⟩
  have hTmem : ∀ t ∈ windowTransition (B.isArc (W.box x).curve) (D.num (W.box x).curve) k,
      t ∈ innerDomain (B.isArc (W.box x).curve) := by
    rintro t ⟨htu, htP⟩
    refine (mem_innerDomain_or_eq_endParam htP).resolve_right ?_
    rintro ⟨-, β, rfl⟩
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hint : (k : ℝ) = 0 ∨ 1 ≤ (k : ℝ) := by
      rcases k.eq_zero_or_pos with h | h
      · exact .inl (by exact_mod_cast h)
      · exact .inr (by exact_mod_cast h)
    have hint' : (k : ℝ) + 1 = N ∨ (k : ℝ) + 2 ≤ N := by
      rcases (Nat.succ_le_of_lt hk).eq_or_lt with h | h
      · exact .inl (by exact_mod_cast h)
      · exact .inr (by exact_mod_cast h)
    cases β <;> simp only [endParam, Bool.cond_false, Bool.cond_true, mem_ofPred_eq, mem_union,
        mem_Icc, mul_zero, mul_one] at htu <;>
      rcases htu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hint with e | e <;>
      rcases hint' with e' | e' <;> simp only [N] at * <;> linarith
  refine hpc.eventually_mix (isMixWeight_windowWeight (by exact_mod_cast (by linarith : (0:ℝ) < N)))
    (T := windowTransition (B.isArc (W.box x).curve) (D.num (W.box x).curve) k) ?_ ?_
    (fun t ht => ?_) (fun t htP htT => ?_) hε
  · refine IsCompact.of_isClosed_subset
      (isCompact_Icc (a := ((k : ℝ) - 3) / N) (b := ((k : ℝ) + 3) / N)) (((isClosed_Icc.union
      isClosed_Icc).preimage ((continuous_const.mul continuous_id).sub continuous_const)).inter
        (by cases B.isArc (W.box x).curve <;> simp [paramDomain, isClosed_Icc])) fun t ht => ?_
    refine hsub t ?_
    rcases ht.1 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · refine fun t ht => ⟨?_, hTmem t ht⟩
    rw [mem_Icc, div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
    rcases ht.1 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact (hmem t (hsub t (by
      rcases ht.1 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩))).2 (hTmem t ht)
  · exact windowWeight_eq_zero_or_one (fun h => htT ⟨.inl h, htP⟩) fun h => htT ⟨.inr h, htP⟩

namespace IsPartlyChanged

variable {D : W.Windows} {m : Fin B.numCurves → ℕ} {c c' g g' : Fin B.numCurves → ℝ → S.carrier}

/-- A change of one window that leaves the rest changes one window more. -/
lemma update (hst : IsPartlyChanged D m c c' g) {i : Fin B.numCurves} {k : ℕ} (hk : m i = k)
    (hlt : k < D.num i)
    (heq : ∀ j (t : ℝ), (j = i → ∀ z : ℤ, IsShift (B.isArc j) z →
      (D.num i : ℝ) * (t + z) - k ∉ Ioo (-(1 / 2) : ℝ) (3 / 2)) → g' j t = g j t)
    (hcore : ∀ t ∈ paramDomain (B.isArc i), 0 ≤ (D.num i : ℝ) * t →
      (D.num i : ℝ) * t ≤ k + 1 → g' i t = c' i t) :
    IsPartlyChanged D (Function.update m i (k + 1)) c c' g' := by
  have hkN : (k : ℝ) + 1 ≤ D.num i := by exact_mod_cast hlt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN : (8 : ℝ) ≤ D.num i := by exact_mod_cast D.le_num i
  refine ⟨fun j t ht hm0 h0 h1 => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self] at h1
      push_cast at h1
      exact hcore t ht h0 h1
    · rw [Function.update_of_ne hj] at hm0 h1
      rw [heq j t fun hj' => absurd hj' hj]
      exact hst.done j t ht hm0 h0 h1
  · intro j t ht h0
    by_cases hj : j = i
    swap
    · rw [Function.update_of_ne hj] at h0
      rw [heq j t fun hj' => absurd hj' hj]
      exact hst.untouched j t ht h0
    subst j
    rw [Function.update_self] at h0
    obtain ⟨h0, h1⟩ := h0.resolve_left (Nat.succ_ne_zero k)
    push_cast at h0
    rw [heq i t fun _ z hz hm => ?_]
    · refine hst.untouched i t ht (.inr ⟨?_, h1⟩)
      rw [hk]; linarith
    · rcases lt_trichotomy z 0 with hc | rfl | hc
      · have : (z : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hc)
        nlinarith [hm.1]
      · push_cast at hm; linarith [hm.2]
      · have : (1 : ℝ) ≤ z := by exact_mod_cast hc
        nlinarith [hm.2]

/-- One more window can be changed, by a graph move. -/
theorem exists_step (hst : IsPartlyChanged D m c c' g) (hA : A.IsCrossingless)
    (hP : B.IsOpenInFamilies P) (hPc : ∀ g, B.IsShapedCurves g → P g → W.IsControlled g)
    {ε η : ℝ} (hε : 0 < ε) (hη : η ≤ ε / 2)
    (hPε : ∀ g, P g ↔ ∃ η₁ < ε, W.IsClose η₁ g)
    (hctl : ∀ i, ∀ k ≤ D.num i, ∀ g, B.IsShapedCurves g → P g →
      ∀ t ∈ Icc (((k : ℝ) - 3) / D.num i) (((k : ℝ) + 3) / D.num i) ∩ innerDomain (B.isArc i),
        g i (t + D.shift i k) ∈ (W.box (D.box i k)).region.carrier)
    (hc : B.IsShapedCurves c) (hc' : B.IsShapedCurves c') (hcl : W.IsClose η c)
    (hcl' : W.IsClose η c') (h' : W.IsControlled c') (hgp' : A.IsInGeneralPosition h'.diagram)
    (hgc : W.IsControlled g) (hPg : P g) (hggp : A.IsInGeneralPosition hgc.diagram)
    {i : Fin B.numCurves} {k : ℕ} (hk : m i = k) (hlt : k < D.num i)
    (hmx : D.Mixes i k (ε / 2) η) :
    ∃ g', ∃ h : W.IsControlled g', P g' ∧ A.IsInGeneralPosition h.diagram ∧
      A.IsGraphMove hgc.diagram h.diagram ∧
      IsPartlyChanged D (Function.update m i (k + 1)) c c' g' := by
  obtain ⟨x, l, hx, hl, hmem, hcar, ex, el⟩ :
      ∃ x l, (W.box x).curve = i ∧ IsShift (B.isArc i) l ∧
        (∀ t ∈ Icc (((k : ℝ) - 3) / D.num i) (((k : ℝ) + 3) / D.num i),
          t + (l : ℤ) ∈ Ioo (W.box x).left (W.box x).right) ∧
        (∀ g, B.IsShapedCurves g → P g → ∀ t ∈ Icc (((k : ℝ) - 3) / D.num i)
            (((k : ℝ) + 3) / D.num i) ∩ innerDomain (B.isArc i),
          g i (t + (l : ℤ)) ∈ (W.box x).region.carrier) ∧ D.box i k = x ∧ D.shift i k = l :=
    ⟨_, _, D.curve_eq i k hlt.le, D.isShift i k hlt.le,
      fun t ht => (D.mem i k hlt.le t ht).1,
      hctl i k hlt.le, rfl, rfl⟩
  simp only [Windows.Mixes, ex, el] at hmx
  clear ex el
  subst hx
  set i := (W.box x).curve
  set N := D.num i
  have hN : (8 : ℝ) ≤ N := by exact_mod_cast D.le_num i
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hlt
  have hkcases : k = 0 ∨ 1 ≤ (k : ℝ) :=
    k.eq_zero_or_pos.imp id fun h => by exact_mod_cast h
  have hNcases : k + 1 = N ∨ (k : ℝ) + 2 ≤ N :=
    (Nat.succ_le_of_lt hlt).eq_or_lt.imp id fun h => by exact_mod_cast h
  have hu : ∀ u : ℝ, u ∈ Ioo (((k : ℝ) - 1 / 2) / N) (((k : ℝ) + 3 / 2) / N) ↔
      (N : ℝ) * u - k ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) := fun u => by
    rw [mem_Ioo, mem_Ioo, div_lt_iff₀ (by linarith), lt_div_iff₀ (by linarith)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  obtain ⟨η₁, hη₁, hgcl⟩ := (hPε g).1 hPg
  -- on the transitions the two ingredients are among `c` and `c'`
  have hold : ∀ t ∈ paramDomain (B.isArc i),
      (N : ℝ) * t - k ∈ Icc (-(2 / 5) : ℝ) (-(1 / 10)) ∧ k ≠ 0 ∨
        (N : ℝ) * t - k ∈ Icc (11 / 10 : ℝ) (7 / 5) ∧ k + 1 = N →
      g i t = c' i t ∧ curveVelocityWithin S (B.isArc i) (g i) t =
        curveVelocityWithin S (B.isArc i) (c' i) t := by
    rintro t ht (⟨hu', hk'⟩ | ⟨hu', hk'⟩)
    · refine hst.eq_done hgc.shaped hc' ht (z := 0) (fun _ => rfl) ?_ ?_
      · have := hkcases.resolve_left hk'
        push_cast
        linarith [hu'.1]
      · simp only [i] at hk
        rw [hk]
        push_cast
        linarith [hu'.2]
    · have hk' : (k : ℝ) + 1 = N := by exact_mod_cast hk'
      have hia : B.isArc i = false := by
        cases hb : B.isArc i
        · rfl
        · rw [hb] at ht
          have := ht.2
          nlinarith [hu'.1]
      refine hst.eq_done hgc.shaped hc' ht (z := -1) (isShift_of_eq_false hia _) ?_ ?_
      · push_cast; nlinarith [hu'.1]
      · simp only [i] at hk
        rw [hk]; push_cast; nlinarith [hu'.2]
  have hnear : ∀ t ∈ windowTransition (B.isArc i) N k, ∀ f, f = g ∨ f = c' →
      ‖(W.box x).point f (t + l) - (W.box x).point B.curve (t + l)‖ ≤ η ∧
        ‖(W.box x).velocity f (t + l) - (W.box x).velocity B.curve (t + l)‖ ≤ η := by
    intro t ⟨htu, htP⟩ f hf
    have hmemd : t + (l : ℝ) ∈ (W.box x).domain := by
      refine ⟨Ioo_subset_Icc_self (hmem t ?_), add_mem_paramDomain hl htP⟩
      rw [mem_Icc, div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
      rcases htu with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    rcases hf with rfl | rfl
    swap
    · exact ((hcl'.isCloseOn x) _ hmemd).2
    obtain ⟨f', hf', hfc, e1, e2⟩ : ∃ f', B.IsShapedCurves f' ∧ W.IsClose η f' ∧
        f i t = f' i t ∧ curveVelocityWithin S (B.isArc i) (f i) t =
          curveVelocityWithin S (B.isArc i) (f' i) t := by
      by_cases hcase : (N : ℝ) * t - k ∈ Icc (-(2 / 5) : ℝ) (-(1 / 10)) ∧ k ≠ 0 ∨
          (N : ℝ) * t - k ∈ Icc (11 / 10 : ℝ) (7 / 5) ∧ k + 1 = N
      · exact ⟨c', hc', hcl', hold t htP hcase⟩
      refine ⟨c, hc, hcl, hst.eq_untouched hgc.shaped hc htP (z := 0) (fun _ => rfl) ?_⟩
      by_cases hk' : k = 0
      · exact .inl (hk.trans hk')
      simp only [hk', ne_eq, not_false_eq_true, and_true, not_or, not_and] at hcase
      rcases htu with hu' | hu'
      · exact absurd hu' hcase.1
      · have := hNcases.resolve_left (hcase.2 hu')
        refine .inr ⟨?_, ?_⟩ <;> (simp only [i] at hk; rw [hk] at *; push_cast) <;>
          linarith [hu'.1, hu'.2]
    have := ((hfc.isCloseOn x) _ hmemd).2
    simp only [i] at e1 e2
    simp only [Box.point, Box.velocity, hgc.shaped.apply_add (i := (W.box x).curve) hl,
      hgc.shaped.velocity_add (i := (W.box x).curve) hl, hf'.apply_add (i := (W.box x).curve) hl,
      hf'.velocity_add (i := (W.box x).curve) hl, e1, e2] at this ⊢
    exact this
  obtain ⟨g₁, hg₁, hg₁cl, hoff, hone, hsame, hoffpt⟩ := hmx g c' hgc.shaped hc' (max η₁ (ε / 2))
    (le_max_right _ _) ⟨hgcl.1, fun y => (hgcl.isCloseOn y).mono (le_max_left _ _)⟩
    ⟨hcl'.1, fun y => (hcl'.isCloseOn y).mono (hη.trans (le_max_right _ _))⟩ hnear
  have hPg₁ : P g₁ := (hPε g₁).2 ⟨_, max_lt hη₁ (by linarith), hg₁cl⟩
  obtain ⟨g₂, hg₂, hPg₂, heq₂, hL, hkeep₂⟩ := exists_zone_step hP hPc x hl (D.le_num i) hmem hcar
    (p := -(9 / 20)) (q := -(1 / 20)) (by norm_num) (by norm_num) hg₁ hPg₁ (k = 0)
  obtain ⟨g₃, hg₃, hPg₃, heq₃, hR, hkeep₃⟩ := exists_zone_step hP hPc x hl (D.le_num i) hmem hcar
    (p := 21 / 20) (q := 29 / 20) (by norm_num) (by norm_num) hg₂ hPg₂ (k + 1 ≠ N)
  have h3 := hPc g₃ hg₃ hPg₃
  have hgood : ∀ j, ∀ t ∈ paramDomain (B.isArc j), IsGoodAt A B g j t :=
    fun j t _ => hgc.isGoodAt_of_isInGeneralPosition hA hggp
  have hgood' : ∀ j, ∀ t ∈ paramDomain (B.isArc j), IsGoodAt A B c' j t :=
    fun j t _ => h'.isGoodAt_of_isInGeneralPosition hA hgp'
  have hgp₃ : A.IsInGeneralPosition h3.diagram := by
    refine h3.isInGeneralPosition fun j t ht => ?_
    by_cases hz : j = i ∧ ∃ z : ℤ, IsShift (B.isArc j) z ∧
        t + z ∈ Ioo (((k : ℝ) - 1 / 2) / N) (((k : ℝ) + 3 / 2) / N) ∧
        windowWeight N k (t + z) ≠ 0
    swap
    · push Not at hz
      obtain ⟨e1, e2⟩ := hoff j t ht fun hj z hs hm => hz hj z hs hm
      exact hkeep₃ j t ht (hkeep₂ j t ht ((hgood j t ht).congr e1 e2))
    obtain ⟨rfl, z, hzs, hzI, hρ⟩ := hz
    refine .of_add h3.shaped hzs ?_
    set s := t + (z : ℝ)
    have hs : s ∈ paramDomain (B.isArc i) := add_mem_paramDomain hzs ht
    by_cases h1 : windowWeight N k s = 1
    · obtain ⟨e1, e2⟩ := hone s ⟨hzI, hs⟩ h1
      exact hkeep₃ i s hs (hkeep₂ i s hs ((hgood' i s hs).congr e1 e2))
    have hzone : (N : ℝ) * s - k ∈ Icc (-(2 / 5) : ℝ) (-(1 / 10)) ∨
        (N : ℝ) * s - k ∈ Icc (11 / 10 : ℝ) (7 / 5) := by
      by_contra hno
      push Not at hno
      exact (windowWeight_eq_zero_or_one hno.1 hno.2).elim hρ h1
    have hfix : g i s = c' i s ∧ curveVelocityWithin S (B.isArc i) (g i) s =
        curveVelocityWithin S (B.isArc i) (c' i) s → IsGoodAt A B g₃ i s := fun ⟨e1, e2⟩ => by
      obtain ⟨e3, e4⟩ := hsame s ⟨hzI, hs⟩ e1
      exact hkeep₃ i s hs (hkeep₂ i s hs ((hgood' i s hs).congr e3 (e4 e2)))
    rcases hzone with hz' | hz'
    · by_cases hk' : k = 0
      · exact hkeep₃ i s hs (hL hk' s hs ⟨by linarith [hz'.1], by linarith [hz'.2]⟩)
      · exact hfix (hold s hs (.inl ⟨hz', hk'⟩))
    · by_cases hk' : k + 1 = N
      · exact hfix (hold s hs (.inr ⟨hz', hk'⟩))
      · exact hR hk' s hs ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  -- outside the window nothing changes
  have heq : ∀ j (t : ℝ), (j = i → ∀ z : ℤ, IsShift (B.isArc j) z →
      (N : ℝ) * (t + z) - k ∉ Ioo (-(1 / 2) : ℝ) (3 / 2)) → g₃ j t = g j t := fun j t hh => by
    rw [heq₃ j t fun _ hj z hz hm => hh hj z hz ⟨by linarith [hm.1], by linarith [hm.2]⟩,
      heq₂ j t fun _ hj z hz hm => hh hj z hz ⟨by linarith [hm.1], by linarith [hm.2]⟩]
    exact hoffpt j t fun hj z hz hm => hh hj z hz ((hu _).1 hm)
  have hmv : A.IsGraphMove hgc.diagram h3.diagram := by
    have h4 : (1 : ℝ) / (4 * N) > 0 := by positivity
    refine isGraphMove_of_window hA hgc h3 hggp x rfl hl
      (p := ((k : ℝ) - 1 / 2) / N) (q := ((k : ℝ) + 3 / 2) / N) h4 ?_ ?_ ?_ ?_ (fun t ht => ?_)
      fun j t ht hh => (heq j t fun hj z hz hm => ?_).symm
    · rw [div_lt_div_iff_of_pos_right (by linarith)]
      linarith
    · rw [div_lt_one (by linarith)]
      linarith
    · positivity
    · field_simp
      linarith
    · have htI : t ∈ Icc (((k : ℝ) - 3) / N) (((k : ℝ) + 3) / N) := by
        obtain ⟨⟨h1, h2⟩, -⟩ := ht
        field_simp at h1 h2
        rw [mem_Icc, div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
        exact ⟨by linarith, by linarith⟩
      exact ⟨hmem t htI, fun hti => ⟨hcar g hgc.shaped hPg t ⟨htI, hti⟩,
        hcar g₃ hg₃ hPg₃ t ⟨htI, hti⟩⟩⟩
    · exact hh hj z (by rw [hj] at hz; exact hz) (Ioo_subset_Icc_self ((hu _).2 hm))
  refine ⟨g₃, h3, hPg₃, hgp₃, hmv, hst.update hk hlt heq fun t ht h0 h1 => ?_⟩
  -- the zones of the perturbations are avoided
  have hzone : ∀ z : ℤ, IsShift (B.isArc i) z → (N : ℝ) * (t + z) - k ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) →
      z = 0 ∨ z = 1 ∧ k + 1 = N ∧ (N : ℝ) * t < 1 / 2 ∨
        z = -1 ∧ k = 0 ∧ (1 : ℝ) / 2 < N * t := by
    intro z _ hm
    have hz1 : z < 2 := by
      by_contra hc
      have : (2 : ℝ) ≤ z := by exact_mod_cast not_lt.1 hc
      nlinarith [hm.2]
    have hz2 : -2 < z := by
      by_contra hc
      have : (z : ℝ) ≤ -2 := by exact_mod_cast not_lt.1 hc
      nlinarith [hm.1]
    obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = -1 := by omega
    · exact .inl rfl
    · push_cast at hm
      refine .inr (.inl ⟨rfl, hNcases.resolve_right fun hh => by linarith [hm.2], ?_⟩)
      nlinarith [hm.2]
    · push_cast at hm
      refine .inr (.inr ⟨rfl, hkcases.resolve_right fun hh => by nlinarith [hm.1], ?_⟩)
      nlinarith [hm.1]
  rw [heq₃ i t fun hc _ z hz hm => ?_, heq₂ i t fun hc _ z hz hm => ?_]
  · by_cases hone' : -(1 / 10) ≤ (N : ℝ) * t - k
    · refine (hone t ⟨(hu t).2 ⟨by linarith, by linarith⟩, ht⟩
        (windowWeight_eq_one ⟨hone', by linarith⟩)).1
    push Not at hone'
    have hk1 : k ≠ 0 := fun e => by subst e; push_cast at hone'; linarith
    have hgt : g i t = c' i t :=
      hst.done i t ht (by simp only [i] at hk ⊢; omega) h0 (by
        simp only [i] at hk; rw [hk]; linarith)
    by_cases hin : ∃ z : ℤ, IsShift (B.isArc i) z ∧
        t + z ∈ Ioo (((k : ℝ) - 1 / 2) / N) (((k : ℝ) + 3 / 2) / N)
    · obtain ⟨z, hz, hzI⟩ := hin
      rw [← hg₁.apply_add hz, ← hc'.apply_add hz]
      refine (hsame _ ⟨hzI, add_mem_paramDomain hz ht⟩ ?_).1
      rw [hgc.shaped.apply_add (i := i) hz, hc'.apply_add (i := i) hz, hgt]
    · push Not at hin
      rw [hoffpt i t fun _ z hz hm => hin z hz hm]
      exact hgt
  · rcases hzone z hz ⟨by linarith [hm.1], by linarith [hm.2]⟩ with rfl | ⟨rfl, e, -⟩ | ⟨rfl, -, e⟩
    · have : (k : ℝ) = 0 := by exact_mod_cast hc
      push_cast at hm; linarith [hm.2, h0]
    · have : (k : ℝ) + 1 = N := by exact_mod_cast e
      push_cast at hm; nlinarith [hm.2]
    · push_cast at hm
      have : (k : ℝ) = 0 := by exact_mod_cast hc
      nlinarith [hm.1, hm.2]
  · rcases hzone z hz ⟨by linarith [hm.1], by linarith [hm.2]⟩ with rfl | ⟨rfl, e, -⟩ | ⟨rfl, e, -⟩
    · push_cast at hm; linarith [hm.1, h1]
    · exact hc e
    · push_cast at hm
      have : (k : ℝ) = 0 := by exact_mod_cast e
      nlinarith [hm.1, h1]

end IsPartlyChanged

/-- Two close systems of curves in general position with a diagram without crossings have one
value of every function that graph moves keep. -/
theorem eventually_eq_of_isClose (W : BoxSystem A B) (hA : A.IsCrossingless) {α : Sort*}
    (F : CurveDiagram S → α)
    (himg : ∀ D D' : CurveDiagram S, D.IsCrossingless → D.image = D'.image → F D = F D')
    (hmove : ∀ D D' : CurveDiagram S, D.IsCrossingless → D'.IsCrossingless →
      A.IsInGeneralPosition D → A.IsInGeneralPosition D' → A.IsGraphMove D D' → F D = F D') :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c c', B.IsShapedCurves c → B.IsShapedCurves c' →
      W.IsClose η c → W.IsClose η c' → ∀ (h : W.IsControlled c) (h' : W.IsControlled c'),
        A.IsInGeneralPosition h.diagram → A.IsInGeneralPosition h'.diagram →
          F h.diagram = F h'.diagram := by
  obtain ⟨D⟩ := W.nonempty_windows
  obtain ⟨ε, hεpos, hctl⟩ : ∃ ε > 0, ∀ c, B.IsShapedCurves c → W.IsClose ε c →
      W.IsControlled c ∧ ∀ i, ∀ k ≤ D.num i, ∀ t ∈ Icc (((k : ℝ) - 3) / D.num i)
          (((k : ℝ) + 3) / D.num i) ∩ innerDomain (B.isArc i),
        c i (t + D.shift i k) ∈ (W.box (D.box i k)).region.carrier := by
    obtain ⟨ε, h, hε⟩ := (D.eventually_mem_carrier.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, h⟩
  set P := fun g => ∃ η₁ < ε, W.IsClose η₁ g
  have hPclose : ∀ g, P g → W.IsClose ε g := fun g ⟨η₁, h1, h⟩ =>
    ⟨h.1, fun x => (h.isCloseOn x).mono h1.le⟩
  have hPc : ∀ g, B.IsShapedCurves g → P g → W.IsControlled g :=
    fun g hg hp => (hctl g hg (hPclose g hp)).1
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun k : Fin (D.num i) =>
      D.eventually_mixes i k.2 (half_pos hεpos),
    eventually_le_of_pos (half_pos hεpos)] with η hmix hη c c' hc hc' hcl hcl' h h' hgp hgp'
  suffices key : ∀ n, ∀ m : Fin B.numCurves → ℕ, (∀ j, m j ≤ D.num j) →
      ∑ j, (D.num j - m j) = n → ∀ g (hg : W.IsControlled g), P g →
      A.IsInGeneralPosition hg.diagram → IsPartlyChanged D m c c' g →
      F hg.diagram = F h'.diagram by
    refine key _ (fun _ => 0) (fun _ => Nat.zero_le _) rfl c h ⟨η, by linarith, hcl⟩ hgp
      ⟨fun j t _ h0 => absurd rfl h0, fun _ _ _ _ => rfl⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m hm hsum g hgc hPg hggp hst
  by_cases hall : ∀ j, m j = D.num j
  · -- all windows are changed
    refine himg _ _ hgc.isCrossingless_diagram ?_
    have heq : ∀ j, ∀ t ∈ paramDomain (B.isArc j), g j t = c' j t := fun j t ht => by
      obtain ⟨z, hz, htz⟩ : ∃ z : ℤ, IsShift (B.isArc j) z ∧ t + z ∈ Icc (0 : ℝ) 1 := by
        cases hi : B.isArc j
        · exact ⟨-⌊t⌋, isShift_of_eq_false rfl _, by push_cast; linarith [Int.floor_le t],
            by push_cast; linarith [Int.lt_floor_add_one t]⟩
        · exact ⟨0, fun _ => rfl, by simpa [hi, paramDomain] using ht⟩
      rw [← hgc.shaped.apply_add hz, ← h'.shaped.apply_add hz]
      refine hst.done j _ (add_mem_paramDomain hz ht) ?_ (mul_nonneg (Nat.cast_nonneg _) htz.1) ?_
      · rw [hall]; have := D.le_num j; omega
      · rw [hall]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) htz.2
    exact iUnion_congr fun j => image_congr (heq j)
  -- change one more window
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  have hlt : m i < D.num i := lt_of_le_of_ne (hm i) hi
  obtain ⟨g', hg', hPg', hgp'', hmv, hst'⟩ := hst.exists_step hA (W.isOpenInFamilies_isClose ε)
    hPc hεpos hη (fun _ => Iff.rfl) (fun i k hk g hg hp => (hctl g hg (hPclose g hp)).2 i k hk)
    hc hc' hcl hcl' h' hgp' hgc hPg hggp rfl hlt (hmix i ⟨m i, hlt⟩)
  rw [hmove _ _ hgc.isCrossingless_diagram hg'.isCrossingless_diagram hggp hgp'' hmv]
  refine ih _ ?_ _ (fun j => ?_) rfl g' hg' hPg' hgp'' hst'
  · rw [← hsum]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hj : j = i
      · subst hj; rw [Function.update_self]; omega
      · rw [Function.update_of_ne hj]
    · rw [Function.update_self]; omega
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hlt
    · rw [Function.update_of_ne hj]; exact hm j

end BoxSystem

end Canon.MarkedSurface.CurveDiagram

end
