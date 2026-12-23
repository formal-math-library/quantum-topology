import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxControl

/-!
# Windows of parameters in the boxes

For every curve a number `N` is fixed such that the windows of radius `3 / N` round the multiples
of `1 / N` lie, after shifts, in boxes of the system, the inner parameters in their cores. Curves
close enough run on these windows in the open regions.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B : CurveDiagram S}

/-- In the box at an end of an arc controlled curves stay to the right of the vertex. -/
lemma BoxSystem.IsControlled.lt_point_endBox {W : BoxSystem A B}
    {c : Fin B.numCurves → ℝ → S.carrier} (h : W.IsControlled c) (e : B.ends) {t : ℝ}
    (ht : t ∈ (W.endBox e).domain) (hne : t ≠ endParam e.1.2) :
    (W.endBox e).region.a < (W.endBox e).point c t 0 := by
  have he := (Finset.mem_filter.1 e.2).2
  have hX := W.endBox_isAtEnd e
  obtain ⟨hw, -⟩ := h.end_slope e
  set X := W.endBox e
  obtain ⟨σ, hσ, hpos⟩ := X.exists_sign h.shaped (W.uniqueDiffOn_domain (.inl e))
    (h.source (.inl e)) (h.velocity_ne (.inl e))
  have he₀ := hX.end_mem_domain he
  have hvert : c e.1.1 (endParam e.1.2) = X.region.vertex :=
    (h.end_eq _ e.2).trans hX.vertex_eq
  have hu0 : X.point c (endParam e.1.2) 0 = X.region.a := by
    rw [Box.point, hX.curve_eq, hvert, hX.apply_vertex]
    simp [planePoint]
  have hV : X.velocity c (endParam e.1.2) 0 = (bif e.1.2 then (-1 : ℝ) else 1) *
      X.region.coords.differential X.region.vertex (endVelocity S (c e.1.1) e.1.2) 0 := by
    rw [endVelocity, map_smul, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, Box.velocity,
      hX.curve_eq, hvert, he]
    cases e.1.2 <;> simp
  have htI : t ∈ Icc (0 : ℝ) 1 := by simpa [hX.curve_eq, he, paramDomain] using ht.2
  have h0 := hpos _ he₀
  have hmono := X.strictMonoOn_point h.shaped (h.source (.inl e)) hpos
  rw [hV] at h0
  cases hb : e.1.2 <;> simp only [hb, Bool.cond_false, Bool.cond_true] at h0 hw
  · obtain rfl : σ = 1 := hσ.resolve_right fun hs => by subst hs; nlinarith
    have := hmono he₀ ht (lt_of_le_of_ne (by simpa [hb, endParam] using htI.1) (Ne.symm hne))
    simpa [hu0] using this
  · obtain rfl : σ = -1 := hσ.resolve_left fun hs => by subst hs; nlinarith
    have := hmono ht he₀ (lt_of_le_of_ne (by simpa [hb, endParam] using htI.2) hne)
    simpa [hu0] using this

/-- Windows of parameters round the multiples of `1 / num i` in boxes of a system. -/
structure BoxSystem.Windows (W : BoxSystem A B) where
  /-- The number of windows of a curve. -/
  num : Fin B.numCurves → ℕ
  /-- The box of a window. -/
  box : Fin B.numCurves → ℕ → B.ends ⊕ Fin W.numInner
  /-- The shift into the box. -/
  shift : Fin B.numCurves → ℕ → ℤ
  le_num : ∀ i, 8 ≤ num i
  curve_eq : ∀ i, ∀ k ≤ num i, (W.box (box i k)).curve = i
  isShift : ∀ i, ∀ k ≤ num i, IsShift (B.isArc i) (shift i k)
  mem : ∀ i, ∀ k ≤ num i, ∀ t ∈ Icc (((k : ℝ) - 3) / num i) (((k : ℝ) + 3) / num i),
    t + shift i k ∈ Ioo (W.box (box i k)).left (W.box (box i k)).right ∧
      (t ∈ innerDomain (B.isArc i) → t + shift i k ∈ (W.box (box i k)).core)

namespace BoxSystem

variable (W : BoxSystem A B)

theorem nonempty_windows : Nonempty W.Windows := by
  choose N hN hsub using W.exists_subdivision
  have key : ∀ i (k : ℕ), ∃ x, ∃ l : ℤ, k ≤ N i → (W.box x).curve = i ∧ IsShift (B.isArc i) l ∧
      ∀ t ∈ Icc (((k : ℝ) - 3) / N i) (((k : ℝ) + 3) / N i),
        t + l ∈ Ioo (W.box x).left (W.box x).right ∧
          (t ∈ innerDomain (B.isArc i) → t + l ∈ (W.box x).core) := fun i k => by
    have hpos : (0 : ℝ) < N i := by exact_mod_cast (show 0 < N i by linarith [hN i])
    have hdom : ∀ j ≤ N i, ((j : ℝ) / N i) ∈ paramDomain (B.isArc i) := fun j hj =>
      B.Icc_subset_paramDomain i ⟨by positivity, (div_le_one hpos).2 (by exact_mod_cast hj)⟩
    by_cases hk : k ≤ N i
    · obtain ⟨x, hx, l, hl, h⟩ := hsub i _ (hdom k hk)
      exact ⟨x, l, fun _ => ⟨hx, hl, fun t ht => h t (by rwa [← sub_div, ← add_div])⟩⟩
    · obtain ⟨x, -, l, -⟩ := hsub i _ (hdom 0 (Nat.zero_le _))
      exact ⟨x, l, fun h => absurd h hk⟩
  choose x l h using key
  exact ⟨⟨N, x, l, hN, fun i k hk => (h i k hk).1, fun i k hk => (h i k hk).2.1,
    fun i k hk => (h i k hk).2.2⟩⟩

/-- Curves close enough run on the windows in the open regions. -/
theorem Windows.eventually_mem_carrier {W : BoxSystem A B} (D : W.Windows) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, B.IsShapedCurves c → W.IsClose η c →
      W.IsControlled c ∧ ∀ i, ∀ k ≤ D.num i, ∀ t ∈ Icc (((k : ℝ) - 3) / D.num i)
          (((k : ℝ) + 3) / D.num i) ∩ innerDomain (B.isArc i),
        c i (t + D.shift i k) ∈ (W.box (D.box i k)).region.carrier := by
  suffices key : ∀ i, ∀ k ≤ D.num i, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, B.IsShapedCurves c →
      W.IsClose η c → W.IsControlled c → ∀ t ∈ Icc (((k : ℝ) - 3) / D.num i)
          (((k : ℝ) + 3) / D.num i) ∩ innerDomain (B.isArc i),
        c i (t + D.shift i k) ∈ (W.box (D.box i k)).region.carrier by
    filter_upwards [W.exists_isControlled,
      eventually_all.2 fun i => eventually_all.2 fun k : Fin (D.num i + 1) =>
        key i k (Nat.lt_succ_iff.1 k.2)] with η h1 h2 c hc hcl
    exact ⟨h1 c hc hcl, fun i k hk => h2 i ⟨k, Nat.lt_succ_of_le hk⟩ c hc hcl (h1 c hc hcl)⟩
  intro i k hk
  set x := D.box i k
  set X := W.box x
  set l := D.shift i k
  have hi : X.curve = i := D.curve_eq i k hk
  set J := Icc (((k : ℝ) - 3) / D.num i) (((k : ℝ) + 3) / D.num i) ∩ paramDomain (B.isArc i)
  have hJd : ∀ t ∈ J, t + l ∈ X.domain := fun t ht =>
    ⟨Ioo_subset_Icc_self (D.mem i k hk t ht.1).1,
      hi ▸ add_mem_paramDomain (D.isShift i k hk) ht.2⟩
  have hcore : ∀ t ∈ J, t ∈ innerDomain (B.isArc i) →
      X.point B.curve (t + l) 0 ∈ Ioo X.region.a X.region.b := fun t ht hti =>
    ((D.mem i k hk t ht.1).2 hti).2
  have hJc : IsCompact J :=
    isCompact_Icc.inter_right (by cases B.isArc i <;> simp [paramDomain, isClosed_Icc])
  have hend : ∀ t ∈ J, t ∉ innerDomain (B.isArc i) → ∃ e : B.ends, x = .inl e ∧
      t + l = endParam e.1.2 := by
    intro t ht hti
    obtain ⟨he, β, rfl⟩ := (mem_innerDomain_or_eq_endParam ht.2).resolve_left hti
    have hm := (D.mem i k hk _ ht.1).1
    rw [D.isShift i k hk he, Int.cast_zero, add_zero] at hm
    refine ⟨_, W.eq_endBox he hi hm, ?_⟩
    simp [l, D.isShift i k hk he]
  have hpB : ContinuousOn (fun t => X.point B.curve (t + l) 0) J :=
    (GraphRegion.continuous_apply 0).comp_continuousOn
      ((X.continuousOn_point B.isShapedCurves X.source).comp (by fun_prop) hJd)
  -- margins from both sides of the interval of the region
  obtain ⟨m, hm, hmb⟩ : ∃ m > 0, ∀ t ∈ J, m < X.region.b - X.point B.curve (t + l) 0 := by
    obtain ⟨m, hm, hle⟩ : ∃ m, 0 < m ∧ ∀ t ∈ J, m ≤ X.region.b - X.point B.curve (t + l) 0 := by
      refine hJc.exists_forall_le' (continuousOn_const.sub hpB) fun t ht => ?_
      by_cases hti : t ∈ innerDomain (B.isArc i)
      · exact sub_pos.2 (hcore t ht hti).2
      · obtain ⟨e, he, hte⟩ := hend t ht hti
        have hX : X.IsAtEnd e.1 := by
          have := W.endBox_isAtEnd e
          rw [show W.endBox e = X by rw [show X = W.box x from rfl, he]; rfl] at this
          exact this
        show (0 : ℝ) < X.region.b - X.point B.curve (t + l) 0
        simp only [hte, Box.point]
        rw [hX.curve_eq, hX.vertex_eq, hX.apply_vertex]
        simpa [planePoint] using X.region.lt
    exact ⟨m / 2, half_pos hm, fun t ht => by linarith [hle t ht]⟩
  obtain ⟨m', hm', hma⟩ : ∃ m' > 0, (∃ e, x = .inl e) ∨
      ∀ t ∈ J, m' < X.point B.curve (t + l) 0 - X.region.a := by
    by_cases he : ∃ e, x = .inl e
    · exact ⟨1, one_pos, .inl he⟩
    obtain ⟨m, hm, hle⟩ : ∃ m, 0 < m ∧ ∀ t ∈ J, m ≤ X.point B.curve (t + l) 0 - X.region.a := by
      refine hJc.exists_forall_le' (hpB.sub continuousOn_const) fun t ht => ?_
      refine sub_pos.2 (hcore t ht ?_).1
      by_contra hti
      obtain ⟨e, hx, -⟩ := hend t ht hti
      exact he ⟨e, hx⟩
    exact ⟨m / 2, half_pos hm, .inr fun t ht => by linarith [hle t ht]⟩
  filter_upwards [eventually_le_of_pos (lt_min hm hm')] with η hη c hc hcl hcon t ht
  have htJ : t ∈ J := ⟨ht.1, innerDomain_subset _ ht.2⟩
  obtain ⟨hs, hclose, -⟩ := hcl.isCloseOn x _ (hJd t htJ)
  have h0 := abs_le.1 (((PiLp.norm_apply_le _ 0).trans hclose).trans hη)
  simp only [PiLp.sub_apply] at h0
  have hb : X.point c (t + l) 0 < X.region.b := by
    linarith [hmb t htJ, min_le_left m m']
  have ha : X.region.a < X.point c (t + l) 0 := by
    rcases hma with ⟨e, he⟩ | hma
    · have := hcon.lt_point_endBox e (t := t + l) (by
        rw [show W.endBox e = X by rw [show X = W.box x from rfl, he]; rfl]; exact hJd t htJ) ?_
      · rw [show W.endBox e = X by rw [show X = W.box x from rfl, he]; rfl] at this
        exact this
      · intro hte
        have harc := (Finset.mem_filter.1 e.2).2
        have hi' : e.1.1 = i := by
          rw [← hi, show X = W.box x from rfl, he]; exact ((W.endBox_isAtEnd e).curve_eq).symm
        rw [hi'] at harc
        have := innerDomain_add (D.isShift i k hk) ht.2
        rw [show t + (D.shift i k : ℝ) = endParam e.1.2 from hte, harc] at this
        rcases Bool.eq_false_or_eq_true e.1.2 with h | h <;>
          simp [innerDomain, endParam, h] at this
    · linarith [hma t htJ, min_le_right m m']
  rw [show c i (t + l) = c X.curve (t + l) by rw [hi], GraphRegion.carrier_eq]
  exact ⟨hs, ⟨ha, hb⟩, hcon.mem_band x _ (hJd t htJ) ⟨ha.le, hb.le⟩ fun _ => ha.ne'⟩

end BoxSystem

end Canon.MarkedSurface.CurveDiagram

end
