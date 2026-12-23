import Canon.Other.Proofs.Lemmas.Skein.Bigon.HalfTurn
import Canon.Other.Proofs.Lemmas.Skein.Splitting.EdgeExchange
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcValue

/-!
# A cap alone in an outlet

In the stated skein algebra of an oriented surface a round cap that fills an outlet is the value of
a small arc times the tangle without it. The cap with the higher end later on the edge is a half
circle over the half plane inserted in the column at the middle heights of the slot, so its
value is `-u ^ 6` times that of a small arc.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet loneCap edgePoint roundCapArcs turnedArc)
open BigonSkeinAlgebra (capValue)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {O : Outlet o}
  {T : StatedTangle F}

/-- The round cap with the higher end later on the edge. -/
def reversedLoneCap : StripCurve :=
  Bigon.uCurve Bigon.roundCapX Bigon.roundCapY fun s => 1 / 2 + Bigon.roundCapY s / 4

/-- The reversed round cap has one bend. -/
lemma isUShape_reversedLoneCap : Bigon.IsUShape (1 / 64) (-1) 0 Bigon.roundCapX Bigon.roundCapY
    fun s => 1 / 2 + Bigon.roundCapY s / 4 := by
  have h := Bigon.isCap_round.shape
  have hy : ∀ s, |Bigon.roundCapY s| ≤ 1 / 4 := fun s => by
    rw [Bigon.roundCapY, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith [Real.abs_sin_le_one (Real.pi / 2 * s)]
  exact ⟨⟨h.smooth.1, h.smooth.2.1, contDiff_const.add (h.smooth.2.1.div_const 4)⟩, h.ends,
    h.interior, fun s _ => by constructor <;> linarith [abs_le.1 (hy s)], h.deriv_nonneg,
    h.deriv_pos, h.deriv_side⟩

/-- The reversed round cap is an arc. -/
lemma isArc_reversedLoneCap : reversedLoneCap.IsArc :=
  isUShape_reversedLoneCap.isArc ⟨by norm_num, by norm_num⟩ (.inl rfl)
    (by norm_num [Bigon.roundCapY, Real.sin_neg])

/-- The half circle over the half plane that rises from `(0, -1/4)` to `(0, 1/4)`. -/
def risingBand (t : ℝ) : FramedPoint (EuclideanHalfSpace 2) :=
  verticalPoint (Real.sin (Real.pi * t) / 2) (-Real.cos (Real.pi * t) / 4)
    (1 / 2 - Real.cos (Real.pi * t) / 8) (1 / 2)

/-- The rising half circle is a tangle. -/
lemma isTangleBand_risingBand :
    IsTangleBand (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => risingBand) := by
  have hx : ∀ t, HasDerivAt (fun t => Real.sin (Real.pi * t) / 2)
      (Real.cos (Real.pi * t) * Real.pi / 2) t := fun t => by
    simpa using (((hasDerivAt_id t).const_mul Real.pi).sin).div_const 2
  have hy : ∀ t, HasDerivAt (fun t => -Real.cos (Real.pi * t) / 4)
      (Real.sin (Real.pi * t) * Real.pi / 4) t := fun t => by
    simpa using ((((hasDerivAt_id t).const_mul Real.pi).cos).neg).div_const 4
  have hπ := Real.pi_pos
  refine isTangleBand_single (by norm_num) (by fun_prop) (by fun_prop) (by fun_prop) (by simp)
    (by simp) (fun t ht => ?_) (fun t ht => ?_) (by norm_num) ?_ ?_ (fun t ht => ?_)
    (fun s hs t ht _ hcos _ => ?_)
  · exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ ht.1) (by nlinarith [ht.2])) two_pos
  · constructor <;> nlinarith [Real.cos_le_one (Real.pi * t), Real.neg_one_le_cos (Real.pi * t)]
  · rw [(hx 0).deriv]
    simp [hπ.ne']
  · rw [(hx 1).deriv]
    simp [hπ.ne']
  · rw [(hx t).deriv, (hy t).deriv]
    by_contra h
    push Not at h
    have h1 : Real.cos (Real.pi * t) = 0 := by simpa [hπ.ne'] using h.1
    have h2 : Real.sin (Real.pi * t) = 0 := by simpa [hπ.ne'] using h.2
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  · exact mul_left_cancel₀ hπ.ne' (Real.injOn_cos
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      (by linarith))

/-- The rising half circle with sign `a` at its lower and `b` at its higher end. -/
def risingStated (a b : ℤˣ) : StatedTangle (EuclideanHalfSpace 2) :=
  ⟨⟨0, 1, fun i => i.elim0, fun _ => risingBand, isTangleBand_risingBand⟩, fun p => cond p.2 b a⟩

/-- The rising half circle is upright. -/
lemma isUprightArc_risingStated (a b : ℤˣ) : (risingStated a b).toTangle.IsUprightArc := by
  have hπ := Real.pi_pos
  refine ⟨rfl, rfl, fun _ t _ => ⟨1 / 2, by norm_num, rfl⟩, fun _ s hs t ht e => ?_⟩
  have hx : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (Real.pi * u) / 2 := fun u hu =>
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le hu.1)
      (by nlinarith [hu.2])) two_pos.le
  obtain ⟨-, e1⟩ := halfPlanePoint_inj (by simpa using hx s hs) (by simpa using hx t ht) e
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at e1
  exact mul_left_cancel₀ hπ.ne' (Real.injOn_cos
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    (by linarith))

/-- The round cap is the model of a small arc over the window at the edge. -/
lemma coordSet_loneCap :
    coordSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => loneCap) =
      edgePoint (1 / 2) '' (capModel ∩ halfBox) := by
  have hl : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  ext q
  have key : q ∈ coordSet (fun i : Fin 0 => i.elim0) (roundCapArcs (1 / 2) (1 / 2)) ↔
      q ∈ coordSet (fun i : Fin 0 => i.elim0) (turnedArc (1 / 2) (1 / 2)) ∨
        q ∈ edgePoint (1 / 2) '' (capModel ∩ halfBox) := by
    rw [Bigon.coordSet_roundCap, mem_union]
  have hsplit : q ∈ coordSet (fun i : Fin 0 => i.elim0) (roundCapArcs (1 / 2) (1 / 2)) ↔
      q ∈ coordSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => loneCap) ∨
        q ∈ coordSet (fun i : Fin 0 => i.elim0) (turnedArc (1 / 2) (1 / 2)) := by
    simp only [Bigon.mem_coordSet_arcs, Fin.exists_fin_two, Fin.exists_fin_one]
    rfl
  constructor
  · intro hq
    refine (key.1 (hsplit.2 (.inl hq))).resolve_left fun h => ?_
    obtain ⟨_, t, ht, rfl⟩ := Bigon.mem_coordSet_arcs.1 hq
    linarith [Bigon.lt_of_mem_turnedArc h,
      (Bigon.isCap_round.near _ (Bigon.two_mul_sub_one_mem ht)).1,
      show (loneCap.coord t).1 = Bigon.roundCapX (2 * t - 1) from rfl]
  · intro hq
    refine (hsplit.1 (key.2 (.inr hq))).resolve_right fun h => ?_
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hq
    have := Bigon.lt_of_mem_turnedArc h
    rw [Bigon.edgePoint_eq hp] at this
    linarith [(abs_lt.1 (hp.2 0)).2]

namespace Outlet.IsFilled

/-- A single arc short of the far side may be taken out of an outlet. -/
theorem exists_removeArc [T2Space F] {c : StripCurve} (hc : c.IsArc)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, c.x t < 1) {ν μ : Fin 1 → ℤˣ}
    (h : O.IsFilled (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => c) ν μ T) :
    ∃ T₀, O.IsFilled (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) T₀ := by
  set C := O.point '' coordSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => c) with hC
  have hin : C ⊆ O.inner := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨_, t, ht, rfl⟩ := Bigon.mem_coordSet_arcs.1 hq
    exact ⟨_, ⟨⟨(hc.x_mem ht).1, hx t ht⟩, hc.height t ht⟩, rfl⟩
  obtain ⟨T₀, h₁, h₂⟩ := T.exists_removal
    (O.isClosed_image_coordSet (Bigon.isStripTangle_single hc)) O.isOpen_inner fun p hp =>
      ⟨fun hU => by
        obtain ⟨q, hq, rfl⟩ := (h.cases hp).resolve_left fun hr => O.avoids p hr hU
        exact ⟨q, hq, rfl⟩,
      fun hp' => hin hp'⟩
  have e₁ : coordSet (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) = ∅ := by
    ext q; simp [coordSet]
  refine ⟨T₀, ?_, ?_⟩
  · rw [h₁, e₁, image_empty, union_empty, h.support_eq]
    ext p
    constructor
    · rintro ⟨hr | ⟨q, hq, rfl⟩, hn⟩
      exacts [hr, absurd ⟨q, hq, rfl⟩ hn]
    · exact fun hr => ⟨.inl hr, fun hp => O.avoids p hr (hin hp)⟩
  · rw [h₂, edgeEnds_eq_empty fun i => i.elim0, image_empty, union_empty, h.statedEnds_eq]
    ext e
    constructor
    · rintro ⟨hr | ⟨q, hq, rfl⟩, hn⟩
      · exact hr
      obtain ⟨i, b, rfl, -⟩ := exists_of_mem_edgeEnds hq
      exact absurd ⟨_, Bigon.mem_coordSet_arcs.2 ⟨i, endTime b, endTime_mem b, rfl⟩, rfl⟩ hn
    · exact fun hr => ⟨.inl hr, fun he => O.avoids_ends e hr (hin he)⟩

/-- A round cap in an outlet is a small arc added to the tangle without it. -/
theorem isCapExtension_loneCap (ε ε' : ℤˣ) {T₀ : StatedTangle F}
    (h₀ : O.IsFilled (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) T₀)
    (h : O.IsFilled (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => loneCap) (fun _ => ε)
      (fun _ => ε') T) :
    IsCapExtension o ε ε' T₀ T := by
  have hG := fun p (hp : p ∈ halfBox) => O.column_edgeWindow (m := 256) (b := 1 / 2) hp.1
  have e₀ : coordSet (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) = ∅ := by
    ext q; simp [coordSet]
  refine ⟨O.edgeWindow 256 (1 / 2), O.center, O.size / 4,
    O.isPositiveHalfPlaneChart_edgeWindow (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  all_goals rw [h₀.support_eq, e₀]
  · exact O.isColumn (G := edgePoint (1 / 2)) hG (fun p hp => Bigon.inWindow_edgePoint hp)
      (fun q hq => hq.elim) fun p _ hq => hq.elim
  · rw [O.edgeWindow_origin]
    exact O.isHeightGap fun q hq => hq.elim
  · rw [h₀.statedEnds_eq, edgeEnds_eq_empty fun i => i.elim0]
    refine h.agreesInColumn (G := edgePoint (1 / 2)) hG ?_ ?_ ?_
    · rintro q (rfl | rfl) <;> refine ⟨le_rfl, fun i => ?_⟩ <;>
        fin_cases i <;> norm_num [capHighEnd, capLowEnd]
    · rw [empty_union, coordSet_loneCap]
    · rw [edgeEnds, Bigon.endSet_one, empty_union, image_pair, Bigon.edgePoint_capEnds.1,
        Bigon.edgePoint_capEnds.2]
      ext q
      norm_num [StripCurve.coord, loneCap, Bigon.uCurve, Bigon.roundCapX, Bigon.roundCapY,
        Real.sin_neg]
      aesop

/-- A round cap alone in an outlet, with the higher end earlier on the edge, is the value of a small
arc with these signs. -/
theorem exists_mk_loneCap [T2Space F] {R : Type*} [CommRing R] {u : Rˣ} (a b : ℤˣ)
    (h : O.IsFilled (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => loneCap) (fun _ => a)
      (fun _ => b) T) :
    ∃ T₀, O.IsFilled (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
        (fun i => i.elim0) T₀ ∧
      StatedSkeinAlgebra.mk o u T =
        (capValue u a b : R) • StatedSkeinAlgebra.mk o u T₀ := by
  obtain ⟨T₀, h₀⟩ := h.exists_removeArc Bigon.isArc_loneCap fun t ht =>
    (Bigon.isCap_round.near _ (Bigon.two_mul_sub_one_mem ht)).1.trans (by norm_num)
  exact ⟨T₀, h₀, StatedSkeinAlgebra.mk_capExtension_capValue (isCapExtension_loneCap a b h₀ h)⟩

/-- The middle heights over a window at the edge form a free column of a tangle without strands
near the edge. -/
theorem isFreeColumn
    (h : O.IsFilled (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) T) :
    IsFreeColumn o (O.edgeWindow 256 1) O.center (O.size / 4) T := by
  have hs := O.size_pos
  have e₀ : coordSet (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) = ∅ := by
    ext q; simp [coordSet]
  have hsupp : T.support = O.rest := by rw [h.support_eq, e₀, image_empty, union_empty]
  refine ⟨O.isPositiveHalfPlaneChart_edgeWindow (by norm_num) one_pos, by positivity,
    by linarith [O.bottom], by linarith [O.top], fun p z hz => ?_, ?_⟩
  · rintro ⟨k, hk, e⟩
    rw [hsupp] at hk
    refine O.avoids k hk ?_
    rw [e]
    refine ⟨(Bigon.wideRamp (p.1 0) / 256, p.1 1,
      1 / 2 + (z - O.center) / O.size), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · exact div_nonneg
        (Bigon.wideRamp_zero.ge.trans (Bigon.strictMono_wideRamp.monotone p.2)) (by norm_num)
    · show Bigon.wideRamp (p.1 0) / 256 < 1
      linarith [le_abs_self (Bigon.wideRamp (p.1 0)), Bigon.abs_wideRamp_lt (p.1 0)]
    · show 0 < 1 / 2 + (z - O.center) / O.size
      have : -(1 / 2) < (z - O.center) / O.size := by rw [lt_div_iff₀ hs]; linarith [hz.1]
      linarith
    · show 1 / 2 + (z - O.center) / O.size < 1
      have : (z - O.center) / O.size < 1 / 2 := by rw [div_lt_iff₀ hs]; linarith [hz.2]
      linarith
    · refine Prod.ext ?_ ?_
      · simp [Slot.edgeWindow, Slot.window, Slot.point, Bigon.windowCoord]
      · show O.center + O.size * (1 / 2 + (z - O.center) / O.size - 1 / 2) = z
        rw [show 1 / 2 + (z - O.center) / O.size - 1 / 2 = (z - O.center) / O.size by ring,
          mul_div_cancel₀ _ hs.ne']
        ring
  · rw [O.edgeWindow_origin, hsupp]
    exact O.gap

/-- The reversed round cap in an outlet is the rising half circle inserted in the column. -/
theorem isIsotopic_insert_rising [T2Space F] {T₀ : StatedTangle F} (a b : ℤˣ)
    (h₀ : O.IsFilled (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) T₀)
    (h : O.IsFilled (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => reversedLoneCap) (fun _ => a)
      (fun _ => b) T) :
    T.IsIsotopic ((isFreeColumn h₀).insert (risingStated a b)) := by
  have hc := isFreeColumn h₀
  have hπ := Real.pi_pos
  have e₀ : coordSet (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) = ∅ := by
    ext q; simp [coordSet]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      insertPoint (O.edgeWindow 256 1) O.center (O.size / 4) (risingBand t) =
        O.frame (reversedLoneCap.coord t) := fun t ht => by
    have hang : Real.pi / 2 * (2 * t - 1) = Real.pi * t - Real.pi / 2 := by ring
    have hsin : 0 ≤ Real.sin (Real.pi * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le ht.1) (by nlinarith [ht.2])
    refine framedPoint_ext (Prod.ext ?_ ?_) ?_
    · show O.edgeWindow 256 1 (halfPlanePoint _) = O.surf _ _
      rw [Slot.edgeWindow, Slot.window,
        val_halfPlanePoint (by simpa using div_nonneg hsin two_pos.le)]
      simp only [Bigon.windowCoord, reversedLoneCap, Bigon.uCurve, StripCurve.coord,
        Bigon.roundCapX, Bigon.roundCapY, hang, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
      have := Real.sin_le_one (Real.pi * t)
      simp [Bigon.wideRamp_of_abs_le (show |Real.sin (Real.pi * t) / 2| ≤ 3 by
        rw [abs_of_nonneg (div_nonneg hsin two_pos.le)]; linarith)]
      congr 1; ring
    · show 2 * (O.size / 4) * (1 / 2 - Real.cos (Real.pi * t) / 8) + (O.center - O.size / 4) =
        O.height (reversedLoneCap.z t)
      simp only [Slot.height, reversedLoneCap, Bigon.uCurve, Bigon.roundCapY, hang,
        Real.sin_sub_pi_div_two]
      ring
    · rw [hc.vector_insertPoint, vector_frame]
      exact Prod.ext (map_zero _) (by show 2 * (O.size / 4) * (1 / 2) = O.size / 4; ring)
  have hsupp : T.support = (hc.insert (risingStated a b)).support := by
    rw [hc.support_insert, h.support_eq, h₀.support_eq, e₀, image_empty, union_empty,
      support_single (risingStated a b) rfl risingBand rfl fun _ => rfl, image_image]
    congr 1
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨_, t, ht, rfl⟩ := Bigon.mem_coordSet_arcs.1 hq
      exact ⟨t, ht, hpt t ht⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, Bigon.mem_coordSet_arcs.2 ⟨0, t, ht, rfl⟩, (hpt t ht).symm⟩
  refine StatedTangle.isIsotopic_of_support_eq hsupp fun p q e => ?_
  have hends : T.statedEnds = (hc.insert (risingStated a b)).statedEnds := by
    rw [hc.statedEnds_insert, h.statedEnds_eq, h₀.statedEnds_eq,
      edgeEnds_eq_empty fun i : Fin 0 => i.elim0, image_empty, union_empty]
    congr 1
    have hb : ∀ c : Bool, insertMap (O.edgeWindow 256 1) O.center (O.size / 4)
        (risingBand (endTime c)).proj = O.point (reversedLoneCap.coord (endTime c)) := fun c =>
      congrArg (fun x : FramedPoint F => x.proj) (hpt _ (endTime_mem c))
    have hx : ∀ c : Bool, reversedLoneCap.x (endTime c) = 0 := fun c => by
      cases c <;> norm_num [reversedLoneCap, Bigon.uCurve, Bigon.roundCapX, endTime, Real.cos_neg]
    ext e
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i, c, rfl, -⟩ := exists_of_mem_edgeEnds hw
      exact ⟨_, ⟨((⟨0, Nat.one_pos⟩ : Fin 1), c), rfl⟩, Prod.ext (hb c) (by cases c <;> rfl)⟩
    · rintro ⟨_, ⟨⟨_, c⟩, rfl⟩, rfl⟩
      exact ⟨_, mem_edgeEnds (0 : Fin 1) c (hx c), Prod.ext (hb c).symm (by cases c <;> rfl)⟩
  obtain ⟨q', hq'⟩ : ((T.endPoint p).proj, T.state p) ∈
      (hc.insert (risingStated a b)).statedEnds := hends ▸ ⟨p, rfl⟩
  obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ hq'
  obtain rfl : q' = q := (hc.insert (risingStated a b)).endPoint_injective (e1.trans e)
  exact e2

/-- A round cap alone in an outlet, with the higher end later on the edge, is `-u ^ 6` times the
value of a small arc with these signs. -/
theorem exists_mk_reversedLoneCap [T2Space F] {R : Type*} [CommRing R] {u : Rˣ} (a b : ℤˣ)
    (h : O.IsFilled (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => reversedLoneCap) (fun _ => a)
      (fun _ => b) T) :
    ∃ T₀, O.IsFilled (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
        (fun i => i.elim0) T₀ ∧
      StatedSkeinAlgebra.mk o u T =
        (-(u : R) ^ 6 * capValue u b a) • StatedSkeinAlgebra.mk o u T₀ := by
  obtain ⟨T₀, h₀⟩ := h.exists_removeArc isArc_reversedLoneCap fun t ht =>
    (Bigon.isCap_round.near _ (Bigon.two_mul_sub_one_mem ht)).1.trans (by norm_num)
  refine ⟨T₀, h₀, ?_⟩
  rw [StatedSkeinAlgebra.mk_congr (isIsotopic_insert_rising a b h₀ h),
    (isFreeColumn h₀).mk_insert_uprightArc (isUprightArc_risingStated a b)
      (p := ((0 : Fin 1), true)) (q := ((0 : Fin 1), false))
      (show (risingBand 0).height < (risingBand 1).height by
        norm_num [risingBand, FramedPoint.height, verticalPoint]),
    if_neg]
  · rfl
  · show ¬(risingBand 1).proj.1.1 1 < (risingBand 0).proj.1.1 1
    norm_num [risingBand, verticalPoint, val_halfPlanePoint]

end Outlet.IsFilled

end Canon.Skein.Splitting

end
