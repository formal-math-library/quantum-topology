import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FreeHomotopy
import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Other.Proofs.Lemmas.Topology.SegmentValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Homotopies of curves and the values of their segments

A homotopy of curves inside a set changes the value of a segment by the values of the paths of its
two ends. Conversely segments with the same ends and the same value are homotopic with the ends
fixed, and closed curves with conjugate values are homotopic through closed curves.

## Main results

* `Canon.segmentValue_homotopy`, `Canon.segmentValue_eq_of_homotopy`,
  `Canon.isConj_segmentValue_of_homotopy`;
* `Canon.exists_homotopy_of_segmentValue_eq`, `Canon.exists_periodic_homotopy_of_isConj`.
-/

noncomputable section

open Set Function
open scoped unitInterval

namespace Canon

variable {Y : Type*} [TopologicalSpace Y] {U : Set Y} {x₀ : U}

/-- A segment without length has trivial value. -/
lemma segmentValue_self {f : ℝ → Y} {a : ℝ} (h : RunsIn x₀ f (uIcc a a)) :
    segmentValue x₀ f a a = 1 :=
  mul_right_cancel (b := segmentValue x₀ f a a)
    ((segmentValue_mul left_mem_uIcc left_mem_uIcc left_mem_uIcc h).trans (one_mul _).symm)

/-- A constant segment has trivial value. -/
lemma segmentValue_of_const {f : ℝ → Y} {a b : ℝ} (h : RunsIn x₀ f (uIcc a b))
    (hc : ∀ t ∈ uIcc a b, f t = f a) : segmentValue x₀ f a b = 1 := by
  have ha : RunsIn x₀ f (Icc a a) := h.mono (by simp)
  have e := segmentValue_comp (φ := fun _ => a) (a := a) (b := b) le_rfl ha continuousOn_const
    fun _ _ => left_mem_Icc.2 le_rfl
  rw [segmentValue_self (h.mono (by simp))] at e
  rw [← e]
  exact (segmentValue_congr h fun t ht => hc t ht).symm

/-- A curve that stays in `U` on a connected set of parameters stays in one path component. -/
lemma RunsIn.of_joined {f : ℝ → Y} {s : Set ℝ} (hf : ContinuousOn f s) (hs : IsPreconnected s)
    (hU : ∀ t ∈ s, f t ∈ U) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hj : Joined x₀ ⟨f t₀, hU t₀ ht₀⟩) :
    RunsIn x₀ f s := by
  refine ⟨hf, fun t ht => ⟨hU t ht, hj.trans ?_⟩⟩
  have hsub : ∀ v, Path.segment t₀ t v ∈ s := fun v => hs.ordConnected.uIcc_subset ht₀ ht (by
    rw [← segment_eq_uIcc, ← Path.range_segment]
    exact mem_range_self v)
  let γ : Path (⟨f t₀, hU t₀ ht₀⟩ : U) ⟨f t, hU t ht⟩ :=
    { toFun := fun v => ⟨f (Path.segment t₀ t v), hU _ (hsub v)⟩
      continuous_toFun := (hf.comp_continuous (Path.segment t₀ t).continuous hsub).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  exact ⟨γ⟩

variable {H : ℝ → ℝ → Y} {s : Set ℝ}
  (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ s))
  (hU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ s, H u t ∈ U) (h₀ : RunsIn x₀ (H 0) s)
include hH hU h₀

/-- The paths of the points of a family that starts in the component of `x₀` run there. -/
lemma RunsIn.track {t : ℝ} (ht : t ∈ s) : RunsIn x₀ (fun u => H u t) (Icc 0 1) :=
  RunsIn.of_joined (hH.comp (continuousOn_id.prodMk continuousOn_const) fun _ hu => ⟨hu, ht⟩)
    isPreconnected_Icc (fun u hu => hU u hu t ht) (left_mem_Icc.2 zero_le_one) (h₀.2 t ht).2

/-- A family that starts in the component of `x₀` stays there. -/
theorem RunsIn.of_family {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : RunsIn x₀ (H u) s :=
  ⟨hH.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht => ⟨hu, ht⟩,
    fun _ ht => (RunsIn.track hH hU h₀ ht).2 u hu⟩

omit hH hU h₀ in
/-- **Homotopy changes the value of a segment by the values of the paths of its ends.** -/
theorem segmentValue_homotopy {a b : ℝ}
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ uIcc a b))
    (hU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ uIcc a b, H u t ∈ U) (h₀ : RunsIn x₀ (H 0) (uIcc a b)) :
    segmentValue x₀ (H 0) a b * segmentValue x₀ (fun u => H u b) 0 1 =
      segmentValue x₀ (fun u => H u a) 0 1 * segmentValue x₀ (H 1) a b := by
  let c : ℝ → ℝ := fun u => projIcc 0 1 zero_le_one u
  let d : ℝ → ℝ := fun t => projIcc (min a b) (max a b) min_le_max t
  have hcd : ∀ p : ℝ × ℝ, (c p.1, d p.2) ∈ Icc (0 : ℝ) 1 ×ˢ uIcc a b := fun p =>
    ⟨Subtype.prop _, Subtype.prop _⟩
  let G : C(ℝ × ℝ, U) := ⟨fun p => ⟨H (c p.1) (d p.2), hU _ (hcd p).1 _ (hcd p).2⟩,
    (hH.comp_continuous
      (((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd))
      hcd).subtype_mk _⟩
  have hG : ∀ p, Joined x₀ (G p) := fun p =>
    ((RunsIn.of_family hH hU h₀ (hcd p).1).2 _ (hcd p).2).2
  -- the value of the image of a segment of the plane depends on its ends alone
  let V : ℝ × ℝ → ℝ × ℝ → FundamentalGroup U x₀ := fun p q =>
    throughLoop (hG q) (hG p) ((Path.segment q p).map G.continuous)
  have hV : ∀ p q r, V p q * V q r = V p r := fun p q r => by
    simp only [V]
    rw [throughLoop_mul, ← Path.map_trans]
    exact throughLoop_homotopic _ _ ((SimplyConnectedSpace.paths_homotopic _ _).map G)
  have key : ∀ (f : ℝ → Y) (p q : ℝ) (φ : C(ℝ, ℝ × ℝ)), RunsIn x₀ f (uIcc p q) →
      (∀ t ∈ uIcc p q, (G (φ t) : Y) = f t) → segmentValue x₀ f p q = V (φ p) (φ q) :=
    fun f p q φ hf he => by
    rw [segmentValue_eq hf (G.comp φ) (fun t => hG _) he, continuousSegmentValue]
    exact Eq.trans (throughLoop_congr (q := ((Path.segment q p).map φ.continuous).map G.continuous)
      fun _ => rfl) (throughLoop_homotopic _ _ ((SimplyConnectedSpace.paths_homotopic _ _).map G))
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, c u = u := fun u hu => by simp [c, projIcc_of_mem _ hu]
  have hd : ∀ t ∈ uIcc a b, d t = t := fun t ht => by
    show (projIcc (min a b) (max a b) min_le_max t : ℝ) = t
    rw [projIcc_of_mem _ ht]
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hrow : ∀ u ∈ Icc (0 : ℝ) 1, segmentValue x₀ (H u) a b = V (u, a) (u, b) := fun u hu =>
    key (H u) a b ⟨fun t => (u, t), by fun_prop⟩ (RunsIn.of_family hH hU h₀ hu) fun t ht => by
      show H (c u) (d t) = _
      rw [hc u hu, hd t ht]
  have hcol : ∀ t ∈ uIcc a b, segmentValue x₀ (fun u => H u t) 0 1 = V (0, t) (1, t) :=
    fun t ht => key _ 0 1 ⟨fun u => (u, t), by fun_prop⟩
      (h01 ▸ RunsIn.track hH hU h₀ ht) fun u hu => by
      show H (c u) (d t) = _
      rw [hc u (h01 ▸ hu), hd t ht]
  rw [hrow 0 (left_mem_Icc.2 zero_le_one), hrow 1 (right_mem_Icc.2 zero_le_one),
    hcol a left_mem_uIcc, hcol b right_mem_uIcc, hV, hV]

omit hH hU h₀ in
/-- A homotopy with fixed ends keeps the value. -/
theorem segmentValue_eq_of_homotopy {a b : ℝ}
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ uIcc a b))
    (hU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ uIcc a b, H u t ∈ U) (h₀ : RunsIn x₀ (H 0) (uIcc a b))
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, H u a = H 0 a) (hb : ∀ u ∈ Icc (0 : ℝ) 1, H u b = H 0 b) :
    segmentValue x₀ (H 0) a b = segmentValue x₀ (H 1) a b := by
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have e := segmentValue_homotopy hH hU h₀
  rwa [segmentValue_of_const (h01 ▸ RunsIn.track hH hU h₀ right_mem_uIcc)
      fun u hu => hb u (h01 ▸ hu),
    segmentValue_of_const (h01 ▸ RunsIn.track hH hU h₀ left_mem_uIcc)
      fun u hu => ha u (h01 ▸ hu), mul_one, one_mul] at e

omit hH hU h₀ in
/-- A homotopy through closed segments keeps the value up to conjugation. -/
theorem isConj_segmentValue_of_homotopy {a b : ℝ}
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ uIcc a b))
    (hU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ uIcc a b, H u t ∈ U) (h₀ : RunsIn x₀ (H 0) (uIcc a b))
    (hab : ∀ u ∈ Icc (0 : ℝ) 1, H u a = H u b) :
    IsConj (segmentValue x₀ (H 0) a b) (segmentValue x₀ (H 1) a b) := by
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have e := segmentValue_homotopy hH hU h₀
  rw [segmentValue_congr (h01 ▸ RunsIn.track hH hU h₀ left_mem_uIcc)
    fun u hu => hab u (h01 ▸ hu)] at e
  refine isConj_iff.2 ⟨(segmentValue x₀ (fun u => H u a) 0 1)⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, e, inv_mul_cancel_left]

omit hH hU h₀

/-- Paths between two points with one value are homotopic with fixed ends. -/
lemma homotopic_of_throughLoop_eq {Z : Type*} [TopologicalSpace Z] {z₀ y z : Z}
    (hy : Joined z₀ y) (hz : Joined z₀ z) {p q : Path y z}
    (h : throughLoop hy hz p = throughLoop hy hz q) : p.Homotopic q := by
  rw [← Path.Homotopic.Quotient.eq]
  replace h : Path.Homotopic.Quotient.trans (.mk hy.somePath)
      (.trans (.mk p) (.mk hz.somePath.symm)) =
      Path.Homotopic.Quotient.trans (.mk hy.somePath)
        (.trans (.mk q) (.mk hz.somePath.symm)) := h
  have h' := congrArg (fun r => Path.Homotopic.Quotient.trans
    (Path.Homotopic.Quotient.symm (.mk hy.somePath))
    (Path.Homotopic.Quotient.trans r (.mk hz.somePath))) h
  simpa [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm (.mk hy.somePath)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] using h'

/-- **Segments with the same ends and the same value are homotopic with fixed ends.** -/
theorem exists_homotopy_of_segmentValue_eq {f g : ℝ → Y} {a b : ℝ} (hab : a < b)
    (hf : RunsIn x₀ f (Icc a b)) (hg : RunsIn x₀ g (Icc a b)) (ha : f a = g a) (hb : f b = g b)
    (h : segmentValue x₀ f a b = segmentValue x₀ g a b) :
    ∃ H : ℝ → ℝ → Y, Continuous (fun p : ℝ × ℝ => H p.1 p.2) ∧ (∀ u t, H u t ∈ U) ∧
      EqOn (H 0) f (Icc a b) ∧ EqOn (H 1) g (Icc a b) ∧
      ∀ u, H u a = f a ∧ H u b = f b := by
  obtain ⟨F, hF, hFf⟩ := hf.exists_extension hab.le
  obtain ⟨G, hG, hGg⟩ := hg.exists_extension hab.le
  have hs : uIcc b a = Icc a b := uIcc_of_ge hab.le
  have hs' : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hFa : G a = F a := Subtype.ext (by
    rw [hGg a (left_mem_Icc.2 hab.le), hFf a (left_mem_Icc.2 hab.le), ha])
  have hFb : G b = F b := Subtype.ext (by
    rw [hGg b (right_mem_Icc.2 hab.le), hFf b (right_mem_Icc.2 hab.le), hb])
  let p : Path (F a) (F b) := (Path.segment a b).map F.continuous
  let q : Path (F a) (F b) := ((Path.segment a b).map G.continuous).cast hFa.symm hFb.symm
  have hpq : throughLoop (hF a) (hF b) p = throughLoop (hF a) (hF b) q := by
    have e : segmentValue x₀ f b a = segmentValue x₀ g b a := by
      rw [segmentValue_swap (x₀ := x₀) (f := f) (a := a) (b := b) (by rw [hs']; exact hf),
        segmentValue_swap (x₀ := x₀) (f := g) (a := a) (b := b) (by rw [hs']; exact hg), h]
    rw [segmentValue_eq (hs ▸ hf) F hF fun t ht => hFf t (hs ▸ ht),
      segmentValue_eq (hs ▸ hg) G hG fun t ht => hGg t (hs ▸ ht)] at e
    exact e.trans (throughLoop_congr fun _ => rfl)
  obtain ⟨K⟩ := homotopic_of_throughLoop_eq _ _ hpq
  let v : ℝ → I := fun t => projIcc 0 1 zero_le_one ((t - a) / (b - a))
  have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hv : ∀ t ∈ Icc a b, (v t : ℝ) = (t - a) / (b - a) := fun t ht => by
    show ((projIcc 0 1 zero_le_one _ : I) : ℝ) = _
    rw [projIcc_of_mem _ ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_pos.2 hab).le,
      (div_le_one (sub_pos.2 hab)).2 (by linarith [ht.2])⟩]
  have hback : ∀ t ∈ Icc a b, Path.segment a b (v t) = t := fun t ht => by
    simp [hv t ht, AffineMap.lineMap_apply_module]
    field_simp
    ring
  refine ⟨fun u t => (K (projIcc 0 1 zero_le_one u, v t) : Y),
    continuous_subtype_val.comp (K.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_projIcc.comp (by fun_prop)))), fun u t => Subtype.prop _,
    fun t ht => ?_, fun t ht => ?_, fun u => ⟨?_, ?_⟩⟩
  · show (K (projIcc 0 1 zero_le_one 0, v t) : Y) = f t
    rw [show projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) from projIcc_left _, K.apply_zero]
    show (F (Path.segment a b (v t)) : Y) = f t
    rw [hback t ht, hFf t ht]
  · show (K (projIcc 0 1 zero_le_one 1, v t) : Y) = g t
    rw [show projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) from projIcc_right _, K.apply_one]
    show (G (Path.segment a b (v t)) : Y) = g t
    rw [hback t ht, hGg t ht]
  · show (K (_, v a) : Y) = f a
    rw [show v a = 0 from Subtype.ext (by rw [hv a (left_mem_Icc.2 hab.le)]; simp)]
    simp only [K.source]
    exact hFf a (left_mem_Icc.2 hab.le)
  · show (K (_, v b) : Y) = f b
    rw [show v b = 1 from Subtype.ext (by rw [hv b (right_mem_Icc.2 hab.le)]; simp [hne])]
    simp only [K.target]
    exact hFf b (right_mem_Icc.2 hab.le)

/-- A closed curve represents the value of its period, run forwards. -/
lemma loopRepresents_segmentValue (F : C(ℝ, U)) (hF : ∀ t, Joined x₀ (F t))
    (hper : Periodic F 1) :
    LoopRepresents F (segmentValue x₀ (fun t => (F t : Y)) 1 0) := by
  have e : F 1 = F 0 := by simpa using hper 0
  let ℓ : Path (F 0) (F 0) := ((Path.segment 0 1).map F.continuous).cast rfl e.symm
  refine ⟨ℓ, (hF 0).somePath, fun t => ?_, ?_⟩
  · simp [ℓ, AffineMap.lineMap_apply_module]
  · have hr : RunsIn x₀ (fun t => (F t : Y)) (uIcc 1 0) :=
      ⟨(continuous_subtype_val.comp F.continuous).continuousOn,
        fun t _ => ⟨(F t).2, hF t⟩⟩
    rw [segmentValue_eq hr F hF fun _ _ => rfl, continuousSegmentValue]
    refine Eq.trans (throughLoop_congr (hy' := hF 0) (hz' := hF 0) (q := ℓ) fun _ => rfl) ?_
    rw [throughLoop]
    congr 1
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- **Closed curves with conjugate values are homotopic through closed curves.** -/
theorem exists_periodic_homotopy_of_isConj {f g : ℝ → Y} (hf : RunsIn x₀ f univ)
    (hg : RunsIn x₀ g univ) (hfp : Periodic f 1) (hgp : Periodic g 1)
    (h : IsConj (segmentValue x₀ f 0 1) (segmentValue x₀ g 0 1)) :
    ∃ H : ℝ → ℝ → Y, Continuous (fun p : ℝ × ℝ => H p.1 p.2) ∧ (∀ u t, H u t ∈ U) ∧
      (∀ u, Periodic (H u) 1) ∧ H 0 = f ∧ H 1 = g := by
  let F : C(ℝ, U) := ⟨fun t => ⟨f t, (hf.2 t trivial).1⟩,
    (continuousOn_univ.1 hf.1).subtype_mk _⟩
  let G : C(ℝ, U) := ⟨fun t => ⟨g t, (hg.2 t trivial).1⟩,
    (continuousOn_univ.1 hg.1).subtype_mk _⟩
  have hFp : Periodic F 1 := fun t => Subtype.ext (hfp t)
  have hGp : Periodic G 1 := fun t => Subtype.ext (hgp t)
  have h' : IsConj (segmentValue x₀ g 1 0) (segmentValue x₀ f 1 0) := by
    rw [segmentValue_swap (hf.mono (subset_univ _)), segmentValue_swap (hg.mono (subset_univ _))]
    obtain ⟨c, hc⟩ := isConj_iff.1 h.symm
    exact isConj_iff.2 ⟨c, by rw [← hc, conj_inv]⟩
  obtain ⟨H, hHp, hH₀, hH₁⟩ :=
    (loopRepresents_segmentValue F (fun t => (hf.2 t trivial).2) hFp).exists_homotopy
      ((loopRepresents_segmentValue G (fun t => (hg.2 t trivial).2) hGp).of_isConj h') hFp hGp
  exact ⟨fun u t => (H (u, t) : Y), continuous_subtype_val.comp H.continuous,
    fun u t => Subtype.prop _, fun u t => congrArg Subtype.val (hHp u t),
    funext fun t => congrArg Subtype.val (hH₀ 0 le_rfl t),
    funext fun t => congrArg Subtype.val (hH₁ 1 le_rfl t)⟩

end Canon
