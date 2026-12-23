import Canon.Other.Proofs.Lemmas.Skein.Reduced.Basic
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Reordering
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcRemoval
import Canon.Other.Proofs.Lemmas.Skein.UprightArc.EndMove
import Canon.Other.Proofs.Lemmas.Skein.UprightArc.Turns

/-!
# Homotopic upright arcs with equal signs

When every boundary circle has a marked point, two upright arcs with one sign at all four ends
whose shadows are homotopic with ends moving in the boundary have classes that differ by a unit:
the ends are first moved along their edges to common germs, the shadow of one is then swept to that
of the other, and the turns of the framing and the order of the end heights each cost a unit.

## Main results

* `Canon.Skein.StatedTangle.exists_unit_mk_of_areHomotopicArcs`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- An arc that is near each time a proper arc is proper. -/
lemma IsProperArc_o.of_eventuallyEq {x : ℝ → F}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ y, IsProperArc_o y ∧ x =ᶠ[𝓝[Icc 0 1] t] y) : IsProperArc_o x := by
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, x =ᶠ[𝓝[Icc (0 : ℝ) 1] t] y →
      x t = y t ∧ shadowVelocity x t = shadowVelocity y t := fun t ht y e =>
    ⟨e.self_of_nhdsWithin ht, congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1 : ℝ))
      (e.mfderivWithin_eq (e.self_of_nhdsWithin ht))⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun b => ?_, fun t ht => ?_, fun b => ?_⟩
  · obtain ⟨y, hy, e⟩ := h t ht
    exact (hy.smooth t ht).congr_of_eventuallyEq e (e.self_of_nhdsWithin ht)
  · obtain ⟨y, hy, e⟩ := h t (Ioo_subset_Icc_self ht)
    exact (hv _ (Ioo_subset_Icc_self ht) y e).1 ▸ hy.interior t ht
  · obtain ⟨y, hy, e⟩ := h _ (endTime_mem b)
    exact (hv _ (endTime_mem b) y e).1 ▸ hy.boundary b
  · obtain ⟨y, hy, e⟩ := h t ht
    exact (hv t ht y e).2 ▸ hy.immersed t ht
  · obtain ⟨y, hy, e⟩ := h _ (endTime_mem b)
    exact (hv _ (endTime_mem b) y e).2 ▸ hy.transverse b

variable {o : ManifoldOrientation (𝓡∂ 2) F} {f₀ f₁ : EuclideanHalfSpace 2 → F}

/-- **Both ends of a proper arc move along edges**, to stand straight across them at the origins of
two charts with one small speed, while the middle half rests. -/
theorem IsProperArc_o.exists_endsMove (hf₀ : IsPositiveHalfPlaneChart o f₀)
    (hf₁ : IsPositiveHalfPlaneChart o f₁) {x : ℝ → F} (hx : IsProperArc_o x)
    (h0 : x 0 ∈ range f₀) (h1 : x 1 ∈ range f₁) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioc 0 c₀, ∃ (g : ℝ × ℝ → F) (d : ℝ), 0 < d ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g (univ ×ˢ Icc 0 1) ∧
      (∀ s, IsProperArc_o fun t => g (s, t)) ∧ (∀ t ∈ Icc (0 : ℝ) 1, g (0, t) = x t) ∧
      (∀ s, ∀ t ∈ Icc (0 : ℝ) 1, |t - 1 / 2| < 1 / 4 → g (s, t) = x t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t ≤ d → g (1, t) = f₀ (edgeCoordsPoint ⟨0, c * t⟩)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 1 - d ≤ t → g (1, t) = f₁ (edgeCoordsPoint ⟨0, c * (1 - t)⟩)) ∧
      ∀ s, g (s, 0) ∈ range (f₀ ∘ edgePoint) ∧ g (s, 1) ∈ range (f₁ ∘ edgePoint) := by
  classical
  obtain ⟨w₀, c₁, hc₁, -, hA⟩ := hx.exists_startMove hf₀ h0 0
  obtain ⟨w₁, c₂, hc₂, -, hB⟩ := hx.reverse.exists_startMove hf₁ (by simpa using h1) 0
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun c hc => ?_⟩
  obtain ⟨gA, dA, hdA, hgA, hpA, hA0, hArest, hA1, hAe⟩ :=
    hA c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩ (1 / 4) (by norm_num)
  obtain ⟨gB, dB, hdB, hgB, hpB, hB0, hBrest, hB1, hBe⟩ :=
    hB c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩ (1 / 4) (by norm_num)
  have hflip : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  set g : ℝ × ℝ → F := fun q => if q.2 < 1 / 2 then gA q else gB (q.1, 1 - q.2)
  have hmid : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, 1 / 4 ≤ t → t ≤ 3 / 4 →
      gA (s, t) = x t ∧ gB (s, 1 - t) = x t := fun s t ht h h' =>
    ⟨hArest s t ht h, by simpa using hBrest s _ (hflip t ht) (by linarith)⟩
  have hleft : ∀ q : ℝ × ℝ, q.2 ∈ Icc (0 : ℝ) 1 → q.2 < 3 / 4 → g q = gA q := fun q hq h => by
    by_cases h' : q.2 < 1 / 2
    · exact if_pos h'
    · obtain ⟨eA, eB⟩ := hmid q.1 q.2 hq (by linarith) h.le
      exact (if_neg h').trans (eB.trans eA.symm)
  have hright : ∀ q : ℝ × ℝ, q.2 ∈ Icc (0 : ℝ) 1 → 1 / 4 < q.2 → g q = gB (q.1, 1 - q.2) :=
    fun q hq h => by
    by_cases h' : q.2 < 1 / 2
    · obtain ⟨eA, eB⟩ := hmid q.1 q.2 hq h.le (by linarith)
      exact (if_pos h').trans (eA.trans eB.symm)
    · exact if_neg h'
  refine ⟨g, min (min dA dB) (1 / 4), lt_min (lt_min hdA hdB) (by norm_num), ?_, fun s => ?_,
    fun t ht => ?_, fun s t ht h => ?_, fun t ht h => ?_, fun t ht h => ?_, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨s, t⟩ hst
    obtain ⟨-, ht⟩ := hst
    rcases lt_or_ge t (3 / 4) with h | h
    · refine (hgA (s, t) ⟨trivial, ht⟩).congr_of_eventuallyEq ?_ (hleft _ ht h)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (((isOpen_Iio (a := (3 / 4 : ℝ))).preimage continuous_snd).mem_nhds h)] with q hq hq'
      exact hleft q hq.2 hq'
    · have hr : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => gB (q.1, 1 - q.2))
          (univ ×ˢ Icc 0 1) (s, t) :=
        (hgB.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contMDiff.contMDiffOn
          fun q hq => ⟨trivial, hflip _ hq.2⟩) (s, t) ⟨trivial, ht⟩
      refine hr.congr_of_eventuallyEq ?_ (hright _ ht (by linarith))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (((isOpen_Ioi (a := (1 / 4 : ℝ))).preimage continuous_snd).mem_nhds
          (show (1 / 4 : ℝ) < t by linarith))] with q hq hq'
      exact hright q hq.2 hq'
  · refine .of_eventuallyEq fun t ht => ?_
    rcases lt_or_ge t (3 / 4) with h | h
    · refine ⟨_, hpA s, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds h)] with u hu hu'
      exact hleft (s, u) hu hu'
    · refine ⟨_, (hpB s).reverse, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (eventually_gt_nhds (show (1 / 4 : ℝ) < t by linarith))] with u hu hu'
      exact hright (s, u) hu hu'
  · rcases lt_or_ge t (3 / 4) with h | h
    · rw [hleft _ ht h, hA0 t ht]
    · rw [hright _ ht (by linarith), hB0 _ (hflip t ht), sub_sub_cancel]
  · obtain ⟨h1', h2'⟩ := abs_lt.1 h
    rw [hleft _ ht (by linarith)]
    exact hArest s t ht (by linarith)
  · have h4 : t < 3 / 4 := by linarith [h.trans (min_le_right _ _)]
    rw [hleft _ ht h4]
    exact hA1 t ht (h.trans ((min_le_left _ _).trans (min_le_left _ _)))
  · have h4 : 1 / 4 < t := by linarith [h, min_le_right (min dA dB) (1 / 4 : ℝ)]
    rw [hright _ ht h4]
    refine hB1 _ (hflip t ht) ?_
    linarith [h, min_le_left (min dA dB) (1 / 4 : ℝ), min_le_right dA dB]
  · rw [hleft (s, 0) (left_mem_Icc.2 zero_le_one) (by norm_num)]
    exact ⟨_, (hAe s).symm⟩
  · rw [hright (s, 1) (right_mem_Icc.2 zero_le_one) (by norm_num), sub_self]
    exact ⟨_, (hBe s).symm⟩

/-- The coordinate of a path in the edge of a chart is continuous. -/
lemma exists_continuousOn_edgeCoord (hf : IsPositiveHalfPlaneChart o f₀) {y : ℝ → F} {J : Set ℝ}
    (hy : ContinuousOn y J) (hm : ∀ s ∈ J, y s ∈ range (f₀ ∘ edgePoint)) :
    ∃ w : ℝ → ℝ, ContinuousOn w J ∧ ∀ s ∈ J, y s = f₀ (edgePoint (w s)) := by
  have : Nonempty (EuclideanHalfSpace 2) := ⟨edgePoint 0⟩
  refine ⟨fun s => (invFun f₀ (y s)).1 1,
    (PiLp.continuous_apply 2 _ 1).comp_continuousOn (continuous_subtype_val.comp_continuousOn
      fun s hs => ?_), fun s hs => ?_⟩
  · obtain ⟨q, hq⟩ := hm s hs
    have h := (hf.contMDiffAt_invFun (edgePoint q)).continuousAt
    rw [show f₀ (edgePoint q) = y s from hq] at h
    exact h.comp_continuousWithinAt (hy s hs)
  · obtain ⟨q, hq⟩ := hm s hs
    simp only [← hq, comp_apply, leftInverse_invFun hf.1.injective (edgePoint q), edgePoint_val,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A homotopy whose ends run on two loops that are contractible along given curves is changed to
one that holds the ends fixed. -/
theorem exists_homotopy_relEnds {M : Type*} [TopologicalSpace M] {K : ℝ × ℝ → M}
    (hK : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1)) {e₀ e₁ : ℝ → M} (he₀ : Continuous e₀)
    (he₁ : Continuous e₁) {w₀ w₁ : ℝ → ℝ} (hw₀ : ContinuousOn w₀ (Icc 0 1))
    (hw₁ : ContinuousOn w₁ (Icc 0 1))
    (h₀ : ∀ s ∈ Icc (0 : ℝ) 1, K (s, 0) = e₀ (w₀ s))
    (h₁ : ∀ s ∈ Icc (0 : ℝ) 1, K (s, 1) = e₁ (w₁ s))
    (hw : w₀ 0 = 0 ∧ w₀ 1 = 0 ∧ w₁ 0 = 0 ∧ w₁ 1 = 0) :
    ∃ G : ℝ × ℝ → M, ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = K (0, t) ∧ G (1, t) = K (1, t)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, G (s, 0) = K (0, 0) ∧ G (s, 1) = K (0, 1) := by
  let cl : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hcl : ∀ x, cl x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl0 : ∀ x, x ≤ 0 → cl x = 0 := fun x hx =>
    max_eq_left ((min_le_right _ _).trans hx)
  have hcl1 : ∀ x, 1 ≤ x → cl x = 1 := fun x hx => by
    show max 0 (min 1 x) = 1
    rw [min_eq_left hx, max_eq_right zero_le_one]
  have hclid : ∀ x ∈ Icc (0 : ℝ) 1, cl x = x := fun x hx => by
    show max 0 (min 1 x) = x
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have hclc : Continuous cl := by fun_prop
  -- the middle stage: the loops first, the homotopy, the loops back
  let A : ℝ × ℝ → M := fun p => K (cl p.1, cl (3 * p.2 - 1))
  let B₀ : ℝ × ℝ → M := fun p => e₀ (w₀ (cl p.1) * cl (3 * p.2))
  let B₁ : ℝ × ℝ → M := fun p => e₁ (w₁ (cl p.1) * cl (3 - 3 * p.2))
  let L : ℝ × ℝ → M := fun p =>
    if p.2 ≤ 1 / 3 then B₀ p else if p.2 ≤ 2 / 3 then A p else B₁ p
  have hA : Continuous A := hK.comp_continuous (by fun_prop) fun p => ⟨hcl _, hcl _⟩
  have hB₀ : Continuous B₀ := he₀.comp ((hw₀.comp_continuous (hclc.comp continuous_fst)
    fun p => hcl _).mul (by fun_prop))
  have hB₁ : Continuous B₁ := he₁.comp ((hw₁.comp_continuous (hclc.comp continuous_fst)
    fun p => hcl _).mul (by fun_prop))
  have hL : Continuous L := by
    refine Continuous.if_le hB₀ (Continuous.if_le hA hB₁ continuous_snd continuous_const
      fun p hp => ?_) continuous_snd continuous_const fun p hp => ?_
    · simp only [A, B₁]
      rw [hp]
      norm_num [hcl1]
      rw [h₁ _ (hcl _)]
    · simp only [A, B₀]
      rw [hp, if_pos (by norm_num)]
      norm_num [hcl1, hcl0]
      rw [h₀ _ (hcl _)]
  -- the side stages wait
  let ρ : ℝ × ℝ → ℝ := fun p => cl ((1 - cl p.1) * p.2 + cl p.1 * cl (3 * p.2 - 1))
  have hρ : Continuous ρ := by fun_prop
  let P₀ : ℝ × ℝ → M := fun p => K (0, ρ (3 * p.1, p.2))
  let P₁ : ℝ × ℝ → M := fun p => K (1, ρ (3 - 3 * p.1, p.2))
  let G : ℝ × ℝ → M := fun p =>
    if p.1 ≤ 1 / 3 then P₀ p else if p.1 ≤ 2 / 3 then L (3 * p.1 - 1, p.2) else P₁ p
  have hside : ∀ i : ℝ, (i = 0 ∨ i = 1) → ∀ t, L (i, t) = K (i, cl (3 * t - 1)) := fun i hi t => by
    have hci : cl i = i := hclid i (by rcases hi with rfl | rfl <;> simp)
    have hi' : i ∈ Icc (0 : ℝ) 1 := by rcases hi with rfl | rfl <;> simp
    have e0 : w₀ i = 0 := by rcases hi with rfl | rfl; exacts [hw.1, hw.2.1]
    have e1 : w₁ i = 0 := by rcases hi with rfl | rfl; exacts [hw.2.2.1, hw.2.2.2]
    simp only [L, A, B₀, B₁, hci, e0, e1, zero_mul]
    split_ifs with h h'
    · rw [hcl0 _ (show 3 * t - 1 ≤ 0 by linarith), h₀ i hi', e0]
    · rfl
    · rw [hcl1 _ (show 1 ≤ 3 * t - 1 by linarith), h₁ i hi', e1]
  have hGc : Continuous G := by
    refine Continuous.if_le (hK.comp_continuous (by fun_prop) fun p => ⟨by simp, hcl _⟩)
      (Continuous.if_le (hL.comp (by fun_prop))
        (hK.comp_continuous (by fun_prop) fun p => ⟨by simp, hcl _⟩) continuous_fst
        continuous_const fun p hp => ?_) continuous_fst continuous_const fun p hp => ?_
    · simp only [P₁, ρ, hp]
      norm_num [hside 1 (.inr rfl), hcl1, hclid _ (hcl _)]
    · simp only [P₀, ρ, hp]
      rw [if_pos (by norm_num)]
      norm_num [hside 0 (.inl rfl), hcl1, hclid _ (hcl _)]
  refine ⟨G, hGc.continuousOn, fun t ht => ⟨?_, ?_⟩, fun s hs => ?_⟩
  · norm_num [G, P₀, ρ, hcl0, hclid t ht]
  · norm_num [G, P₁, ρ, hcl0, hclid t ht]
  · have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have key : ∀ t, (t = 0 ∨ t = 1) → G (s, t) = K (0, t) := fun t ht => by
      have ht' : cl (3 * t - 1) = t := by
        rcases ht with rfl | rfl
        exacts [hcl0 _ (by norm_num), hcl1 _ (by norm_num)]
      have hti : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
      have hK1 : K (1, t) = K (0, t) := by
        rcases ht with rfl | rfl
        · rw [h₀ 1 (by simp), h₀ 0 h01, hw.1, hw.2.1]
        · rw [h₁ 1 (by simp), h₁ 0 h01, hw.2.2.1, hw.2.2.2]
      have hρt : ∀ x, ρ (x, t) = t := fun x => by
        simp only [ρ, ht']
        rw [show (1 - cl x) * t + cl x * t = t by ring, hclid t hti]
      simp only [G, P₀, P₁, hρt]
      split_ifs with h h'
      · rfl
      · simp only [L, B₀, B₁]
        rcases ht with rfl | rfl
        · rw [if_pos (by norm_num), hcl0 (3 * 0) (by norm_num), mul_zero, h₀ 0 h01, hw.1]
        · rw [if_neg (by norm_num), if_neg (by norm_num), hcl0 (3 - 3 * 1) (by norm_num),
            mul_zero, h₁ 0 h01, hw.2.2.1]
      · exact hK1
    exact ⟨key 0 (.inl rfl), key 1 (.inr rfl)⟩

namespace StatedTangle

variable {S : MarkedSurface} {R : Type*} [CommRing R] {u : Rˣ}

/-- Over an injective shadow, upright arcs with one sign at both ends differ by a unit for any
heights of the ends. -/
lemma exists_unit_mk_linearArc_heights {x : ℝ → S.punctured} (hinj : InjOn x (Icc 0 1))
    {a b a' b' : ℝ} (hx : IsTangle (oneArc (linearPoints x a b)))
    (hx' : IsTangle (oneArc (linearPoints x a' b'))) (ε : ℤˣ) :
    ∃ c : Rˣ, StatedSkeinAlgebra.mk S.puncturedOrientation u (ofStrands _ hx fun _ => ε) =
      (c : R) • StatedSkeinAlgebra.mk S.puncturedOrientation u (ofStrands _ hx' fun _ => ε) :=
  exists_unit_mk_of_shadow_eq (α := ofStrands _ hx fun _ => ε)
    ⟨fun i => i.elim0, fun _ _ _ => ⟨1, one_pos, rfl⟩, fun i => i.elim0, fun i => i.elim0,
      fun i j _ hs _ ht e => ⟨Subsingleton.elim (α := Fin 1) i j, hinj hs ht e⟩⟩
    (ofStrands _ hx' fun _ => ε).isTangleBand (fun i => i.elim0) (fun i => i.elim0)
    (fun _ _ _ => rfl) (fun _ _ _ => ⟨1, one_pos, rfl⟩) fun _ _ _ _ _ => .inl rfl

/-- A path in the boundary stays in one edge. -/
lemma sameBoundaryEdge_of_path {y : ℝ → S.punctured} (hy : ContinuousOn y (Icc 0 1))
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (y s)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    SameBoundaryEdge (y 0) (y s) :=
  (isPreconnected_Icc.image y hy).subset_connectedComponentIn (F := (𝓡∂ 2).boundary S.punctured)
    (mem_image_of_mem y (left_mem_Icc.2 zero_le_one))
    (image_subset_iff.2 fun v hv => hbd v hv) (mem_image_of_mem y hs)

/-- **Homotopic upright arcs with equal signs differ by a unit** when every boundary circle has a
marked point. -/
theorem exists_unit_mk_of_areHomotopicArcs
    (hm : ∀ z : S.punctured, (𝓡∂ 2).IsBoundaryPoint z → HasMarkedCircle z)
    {T T' : StatedTangle S.punctured} (hT : T.toTangle.IsUprightArc)
    (hT' : T'.toTangle.IsUprightArc) {ε : ℤˣ} (hε : ∀ p, T.state p = ε)
    (hε' : ∀ p, T'.state p = ε) {i : Fin T.numArcs} {j : Fin T'.numArcs}
    (h : T.toTangle.AreHomotopicArcs i T'.toTangle j) :
    ∃ c : Rˣ, StatedSkeinAlgebra.mk S.puncturedOrientation u T =
      (c : R) • StatedSkeinAlgebra.mk S.puncturedOrientation u T' := by
  classical
  have := S.secondCountableTopology_carrier
  obtain ⟨a, b, hx₀, hx, ha, hb, hab, hTx⟩ := hT.exists_linearArc hε i
  obtain ⟨a', b', hz₀, hz', -, -, hab', hTz⟩ := hT'.exists_linearArc hε' j
  obtain ⟨r, H, hH, hH0, hH1, hHb⟩ := h
  set x : ℝ → S.punctured := fun t => (T.arc i t).proj.1
  -- the target in the time of the homotopy
  set z : ℝ → S.punctured := fun t => (T'.arc j (if r then 1 - t else t)).proj.1
  obtain ⟨a'', b'', hzT, hz, hzinj, hz''⟩ : ∃ (a'' b'' : ℝ)
      (hzT : IsTangle (oneArc (linearPoints z a'' b''))), IsProperArc_o z ∧ InjOn z (Icc 0 1) ∧
        (ofStrands _ hz₀ fun _ => ε).IsIsotopic (ofStrands _ hzT fun _ => ε) := by
    cases r
    · exact ⟨a', b', hz₀, hz', hT'.injOn j, .refl _⟩
    · have hp : IsProperArc_o z := hz'.reverse
      have hflip : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hrev : ∀ t, linearPoints z b' a' t =
          linearPoints (fun t => (T'.arc j t).proj.1) a' b' (1 - t) := fun t => by
        simp only [linearPoints, z, if_true]
        congr 1
        ring
      have hband := (ofStrands _ hz₀ fun _ => ε).isTangleBand
      have hT'' : IsTangle (oneArc (linearPoints z b' a')) := hp.isTangle_linearPoints
        (by simpa [StatedTangle.ofStrands, oneArc, linearPoints, endTime] using
          hband.arc_height ⟨0, Nat.one_pos⟩ (endTime true) (endTime_mem true))
        (by simpa [StatedTangle.ofStrands, oneArc, linearPoints, endTime] using
          hband.arc_height ⟨0, Nat.one_pos⟩ (endTime false) (endTime_mem false)) hab'.symm
      refine ⟨b', a', hT'', hp, fun s hs t ht e => ?_,
        isIsotopic_oneArc_reverse hz₀ hT'' ε fun t _ => hrev t⟩
      have := hT'.injOn j (hflip s hs) (hflip t ht) e
      linarith
  have hzl : IsTangle (oneArc (linearPoints z a b)) := hz.isTangle_linearPoints ha hb hab
  -- charts around the paths of the ends
  have hcol : ∀ e, ContinuousOn (fun s => H (s, endTime e)) (Icc 0 1) := fun e =>
    hH.comp (by fun_prop) fun s hs => ⟨hs, endTime_mem e⟩
  have hchart : ∀ e, ∃ f, IsPositiveHalfPlaneChart S.puncturedOrientation f ∧
      ∀ s ∈ Icc (0 : ℝ) 1, H (s, endTime e) ∈ range f := fun e => by
    obtain ⟨f, hf, hsub⟩ := exists_edgeChart_compact (hHb e 0 (left_mem_Icc.2 zero_le_one))
      (hm _ (hHb e 0 (left_mem_Icc.2 zero_le_one))) (isCompact_Icc.image_of_continuousOn (hcol e))
      (forall_mem_image.2 fun s hs => sameBoundaryEdge_of_path (hcol e) (hHb e) hs)
    exact ⟨f, hf, fun s hs => hsub (mem_insert_of_mem _ (mem_image_of_mem _ hs))⟩
  choose f hf hfH using hchart
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hends : ∀ e, x (endTime e) = H (0, endTime e) ∧ z (endTime e) = H (1, endTime e) :=
    fun e => ⟨(hH0 _ (endTime_mem e)).symm, (hH1 _ (endTime_mem e)).symm⟩
  obtain ⟨cx, hcx, hmx⟩ := hx.exists_endsMove (hf false) (hf true)
    ((hends false).1 ▸ hfH false 0 h01.1) ((hends true).1 ▸ hfH true 0 h01.1)
  obtain ⟨cz, hcz, hmz⟩ := hz.exists_endsMove (hf false) (hf true)
    ((hends false).2 ▸ hfH false 1 h01.2) ((hends true).2 ▸ hfH true 1 h01.2)
  obtain ⟨gx, dx, hdx, hgx, hpx, hgx0, -, hgxs, hgxe, hgxb⟩ :=
    hmx (min cx cz) ⟨lt_min hcx hcz, min_le_left _ _⟩
  obtain ⟨gz, dz, hdz, hgz, hpz, hgz0, hgzrest, hgzs, hgze, hgzb⟩ :=
    hmz (min cx cz) ⟨lt_min hcx hcz, min_le_right _ _⟩
  set x₁ : ℝ → S.punctured := fun t => gx (1, t)
  set z₁ : ℝ → S.punctured := fun t => gz (1, t)
  -- the homotopy between the moved arcs
  let K : ℝ × ℝ → S.punctured := fun p =>
    if p.1 ≤ 1 / 3 then gx (1 - 3 * p.1, p.2)
    else if p.1 ≤ 2 / 3 then H (3 * p.1 - 1, p.2) else gz (3 * p.1 - 2, p.2)
  have hKc : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1) := by
    refine ContinuousOn.if (fun p hp => ?_) ?_ (ContinuousOn.if (fun p hp => ?_) ?_ ?_)
    · have e : p.1 = 1 / 3 := by
        simpa using frontier_le_subset_eq continuous_fst continuous_const hp.2
      rw [e]
      norm_num
      rw [hgx0 _ hp.1.2, hH0 _ hp.1.2]
    · exact hgx.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun p hp =>
        ⟨trivial, hp.1.2⟩
    · have e : p.1 = 2 / 3 := by
        simpa using frontier_le_subset_eq continuous_fst continuous_const hp.2
      rw [e]
      norm_num
      rw [hgz0 _ hp.1.1.2, hH1 _ hp.1.1.2]
    · refine hH.comp (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨?_, hp.1.1.2⟩
      have e1 : 1 / 3 ≤ p.1 := closure_minimal (fun q hq => (not_le.1 hq).le)
        (isClosed_le continuous_const continuous_fst) hp.1.2
      have e2 : p.1 ≤ 2 / 3 :=
        closure_minimal (subset_refl _) (isClosed_le continuous_fst continuous_const) hp.2
      exact ⟨by linarith, by linarith⟩
    · exact hgz.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun p hp =>
        ⟨trivial, hp.1.1.2⟩
  have hK0 : ∀ t, K (0, t) = x₁ t ∧ K (1, t) = z₁ t := fun t => by
    constructor <;> norm_num [K, x₁, z₁]
  have hKe : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, K (s, endTime e) ∈ range (f e ∘ edgePoint) :=
      fun e s hs => by
    simp only [K]
    split_ifs with h1 h2
    · cases e
      exacts [(hgxb _).1, (hgxb _).2]
    · have hs' : 3 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [not_le.1 h1], by linarith⟩
      obtain ⟨v, hv⟩ := (hf e).eq_edgePoint (hHb e _ hs') (hfH e _ hs')
      exact ⟨v, hv⟩
    · cases e
      exacts [(hgzb _).1, (hgzb _).2]
  choose w hwc hw using fun e => exists_continuousOn_edgeCoord (hf e)
    (y := fun s => K (s, endTime e)) (hKc.comp (by fun_prop) fun s hs => ⟨hs, endTime_mem e⟩)
    (hKe e)
  have hgerm : edgeCoordsPoint ⟨0, 0⟩ = edgePoint 0 := rfl
  have hwzero : ∀ e, w e 0 = 0 ∧ w e 1 = 0 := fun e => by
    have hxe : x₁ (endTime e) = f e (edgePoint 0) ∧ z₁ (endTime e) = f e (edgePoint 0) := by
      cases e
      · simp only [x₁, z₁, endTime, cond_false, hgxs 0 h01.1 hdx.le, hgzs 0 h01.1 hdz.le,
          mul_zero, hgerm, and_self]
      · simp only [x₁, z₁, endTime, cond_true, hgxe 1 h01.2 (by linarith),
          hgze 1 h01.2 (by linarith), sub_self, mul_zero, hgerm, and_self]
    have hinj : ∀ v, f e (edgePoint v) = f e (edgePoint 0) → v = 0 := fun v hv => by
      simpa [edgePoint_val] using
        congrArg (fun q : EuclideanHalfSpace 2 => q.1 1) ((hf e).1.injective hv)
    exact ⟨hinj _ (((hw e 0 h01.1).symm.trans (hK0 _).1).trans hxe.1),
      hinj _ (((hw e 1 h01.2).symm.trans (hK0 _).2).trans hxe.2)⟩
  obtain ⟨G, hG, hGs, hGe⟩ := exists_homotopy_relEnds hKc
    ((hf false).1.continuous.comp continuous_edgePoint)
    ((hf true).1.continuous.comp continuous_edgePoint) (hwc false) (hwc true)
    (fun s hs => hw false s hs) (fun s hs => hw true s hs)
    ⟨(hwzero false).1, (hwzero false).2, (hwzero true).1, (hwzero true).2⟩
  -- smoothed, and swept
  set e := min (min dx dz) (1 / 4) / 3 with hed
  have he : 0 < e := div_pos (lt_min (lt_min hdx hdz) (by norm_num)) (by norm_num)
  have he3 : 2 * e ≤ dx ∧ 2 * e ≤ dz ∧ e < 1 / 4 := by
    have l1 := min_le_left (min dx dz) (1 / 4 : ℝ)
    have l2 := min_le_right (min dx dz) (1 / 4 : ℝ)
    have l3 := min_le_left dx dz
    have l4 := min_le_right dx dz
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨g, d, hd, hg, hg0, hgrest, hgint, -, hg1⟩ := exists_smooth_homotopy_relEnds
    (x := x₁) (z := z₁) isOpen_univ (hpx 1).smooth (hpx 1).interior (hpz 1).smooth (hpz 1).interior
    he he3.2.2 (fun t ht h => by
      rcases h with h | h
      · show gz (1, t) = gx (1, t)
        rw [hgzs t ht (h.trans he3.2.1), hgxs t ht (h.trans he3.1)]
      · show gz (1, t) = gx (1, t)
        rw [hgze t ht (by linarith), hgxe t ht (by linarith)])
    (K := G) hG (fun _ _ => trivial) (fun t ht => (hGs t ht).1.trans (hK0 t).1)
    (fun t ht => (hGs t ht).2.trans (hK0 t).2)
    fun s hs => ⟨(hGe s hs).1.trans (hK0 0).1, (hGe s hs).2.trans (hK0 1).1⟩
  have hx₁ : IsTangle (oneArc (linearPoints x₁ a b)) := (hpx 1).isTangle_linearPoints ha hb hab
  have hiso₁ : (ofStrands _ hx₀ fun _ => ε).IsIsotopic (ofStrands _ hx₁ fun _ => ε) :=
    isIsotopic_linearArc_of_family _ hgx (fun s _ => hpx s) hgx0 (fun _ _ => rfl) ha hb hab _ _
  set α₁ : StatedTangle S.punctured := ofStrands _ hx₁ fun _ => ε
  obtain ⟨γ, hTγ, hiso₂, hγ⟩ := α₁.exists_isIsotopic_swept S.puncturedOrientation
    ⟨fun k => k.elim0, fun _ _ _ => ⟨1, one_pos, rfl⟩⟩ (⟨0, Nat.one_pos⟩ : Fin 1)
    (a₀ := a) (b₀ := b - a) (sub_ne_zero.2 hab.symm) (fun _ _ => rfl) hg (fun t _ => hg0 t) hd
    (fun s _ t _ h => (hgrest s t h).trans (hg0 t).symm) hgint
    fun _ _ _ _ => ⟨fun k => k.elim0, fun k hk => (hk (Subsingleton.elim (α := Fin 1) _ _)).elim⟩
  have hupd : update α₁.strands (Sum.inr (⟨0, Nat.one_pos⟩ : Fin 1)) γ = oneArc γ := by
    funext k
    rcases k with k | k
    · exact k.elim0
    · rw [show k = (⟨0, Nat.one_pos⟩ : Fin 1) from Subsingleton.elim (α := Fin 1) _ _,
        update_self]
      rfl
  have hγT : IsTangle (oneArc γ) := hupd ▸ hTγ
  have hiso₃ : (ofStrands _ hTγ α₁.state).IsIsotopic (ofStrands _ hγT fun _ => ε) :=
    .rel _ _ (isAdmissibleStep_ofStrands (ι := Empty) (b := nofun) (r := nofun) hTγ hγT
      (fun c t _ => (congrFun (congrFun hupd c) t).symm) fun e => e.elim).isotopyStep
  -- the turns and the height order
  obtain ⟨v, hv⟩ := IsProperArc_o.exists_unit_mk_linearArc (R := R) S.puncturedOrientation u
    (y := z) hz hzinj (g := fun q => gz (1 - q.1, q.2))
    (hgz.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
      fun q hq => ⟨trivial, hq.2⟩) (fun s _ => hpz (1 - s)) (x := z₁)
    (fun t _ => by simp [z₁]) (fun t ht => by simpa using hgz0 t ht) (d := 1 / 4) (by norm_num)
    (fun s _ t ht h => hgzrest _ t ht h) ha hb hab (P := γ) hγT
    (fun t ht => by rw [hγ t ht, hg1 t ht]; rfl) (fun _ => ε) hzl
  obtain ⟨v', hv'⟩ := exists_unit_mk_linearArc_heights (R := R) (u := u) hzinj hzl hzT ε
  refine ⟨v * v', ?_⟩
  rw [StatedSkeinAlgebra.mk_congr (hTx.trans _ _ _ (hiso₁.trans _ _ _ (hiso₂.trans _ _ _ hiso₃))),
    hv, hv', smul_smul, ← Units.val_mul, ← StatedSkeinAlgebra.mk_congr hz'',
    ← StatedSkeinAlgebra.mk_congr hTz]

end StatedTangle

/-- Homotopic upright arcs with equal signs are multiples of each other in the reduced algebra. -/
theorem ReducedStatedSkeinAlgebra.exists_smul_mk_of_areHomotopicArcs {S : MarkedSurface}
    {R : Type*} [CommRing R] {u : Rˣ}
    (hm : ∀ z : S.punctured, (𝓡∂ 2).IsBoundaryPoint z → HasMarkedCircle z)
    {T T' : StatedTangle S.punctured} (hT : T.toTangle.IsUprightArc)
    (hT' : T'.toTangle.IsUprightArc) {ε : ℤˣ} (hε : ∀ p, T.state p = ε)
    (hε' : ∀ p, T'.state p = ε) {i : Fin T.numArcs} {j : Fin T'.numArcs}
    (h : T.toTangle.AreHomotopicArcs i T'.toTangle j) :
    ∃ c : R, mk S u T = c • mk S u T' := by
  obtain ⟨c, hc⟩ := StatedTangle.exists_unit_mk_of_areHomotopicArcs (u := u) hm hT hT' hε hε' h
  exact ⟨c, by rw [mk, hc, map_smul, mk]⟩

end Canon.Skein

end
