import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Canon.Other.Proofs.Lemmas.Skein.EndColumn.Column
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.Exchange
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.StraightShadow
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart

/-!
# Exchanging two consecutive heights of ends of an embedded diagram

Over the shadow of an embedded diagram the exchange of the heights of two ends consecutive on a
boundary edge multiplies the class by a unit when the two signs are equal, and also when the end
earlier on the edge is the lower one with the sign `-` and the other has the sign `+`.

## Main results

* `Canon.Skein.StatedTangle.mk_withEndHeights_exchange`
* `Canon.Skein.StatedTangle.exists_zpow_mk_withEndHeights_swap_of_eq`
* `Canon.Skein.StatedTangle.exists_mk_withEndHeights_swap_of_eq`
* `Canon.Skein.StatedTangle.mk_withEndHeights_swap_of_one`
* `Canon.Skein.StatedTangle.exists_mk_withEndHeights_swap_of_precedes`
* `Canon.Skein.StatedTangle.exists_mk_withEndHeights_swap_of_boundaryPrecedes`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open StatedSkeinAlgebra (mk_congr)

/-- The affine map of the half plane that scales the distance from the edge by `ρ` and the edge by
`s` and moves the origin to `m`. -/
def edgeScale (ρ s m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[ρ * v 0, m + s * v 1]

lemma isPositiveHalfPlaneChart_edgeScale {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (m : ℝ) :
    IsPositiveHalfPlaneChart (ManifoldOrientation.halfSpace 2)
      fun p => planeCoords (edgeScale ρ s m p.1 0) (edgeScale ρ s m p.1 1) := by
  set P : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i => EuclideanSpace.proj (𝕜 := ℝ) i
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ρ • P 0).smulRight (EuclideanSpace.single 0 1) + 
      (s • P 1).smulRight (EuclideanSpace.single 1 1)
  have he : edgeScale ρ s m = fun v => !₂[0, m] + L v := funext fun v => by
    ext l
    fin_cases l <;> simp [edgeScale, L, P]
  have hd : ∀ v, fderiv ℝ (edgeScale ρ s m) v = L := fun v => by
    rw [he]
    exact (L.hasFDerivAt.const_add _).fderiv
  refine isPositiveHalfPlaneChart_planeCoords (he ▸ contDiff_const.add L.contDiff)
    (fun v w e => ?_) (fun v => by simp [edgeScale, mul_nonneg_iff_of_pos_left hρ]) fun v => ?_
  · ext l
    fin_cases l
    · simpa [edgeScale, hρ.ne'] using congrArg (· 0) e
    · simpa [edgeScale, hs.ne'] using congrArg (· 1) e
  · simp [hd, L, P, SmoothDisc.cross]
    positivity

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [SigmaCompactSpace F]
  {o : ManifoldOrientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}

/-- A vertical band over the shadow of an embedded diagram whose ends keep the order of their
heights is an embedded diagram isotopic to it. -/
lemma Tangle.IsEmbeddedDiagram.isIsotopic_of_forall_shadow_eq {T : Tangle F}
    (hT : T.IsEmbeddedDiagram) {loop : Fin T.numLoops → ℝ → FramedPoint F}
    {arc : Fin T.numArcs → ℝ → FramedPoint F} (hb : IsTangleBand loop arc)
    (hl : ∀ i t, (loop i t).proj.1 = (T.loop i t).proj.1)
    (hlv : ∀ i t, ∃ c > (0 : ℝ), (loop i t).vector = (0, c))
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc i t).proj.1 = (T.arc i t).proj.1)
    (hav : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (arc i t).vector = (0, c))
    (hord : ∀ p q : T.End, T.endComponent p = T.endComponent q →
      (T.endPoint p).height < (T.endPoint q).height →
      (arc p.1 (endTime p.2)).height < (arc q.1 (endTime q.2)).height) :
    (⟨T.numLoops, T.numArcs, loop, arc, hb⟩ : Tangle F).IsEmbeddedDiagram ∧
      ∀ σ : T.End → ℤˣ, (⟨T, σ⟩ : StatedTangle F).IsIsotopic
        ⟨⟨T.numLoops, T.numArcs, loop, arc, hb⟩, σ⟩ := by
  have hD : (⟨T.numLoops, T.numArcs, loop, arc, hb⟩ : Tangle F).IsEmbeddedDiagram :=
    ⟨hlv, hav, fun i j s t e => hT.2.2.1 i j s t ((hl i s).symm.trans (e.trans (hl j t))),
      fun i j s t ht e => hT.2.2.2.1 i j s t ht ((hl i s).symm.trans (e.trans (ha j t ht))),
      fun i j s hs t ht e =>
        hT.2.2.2.2 i j s hs t ht ((ha i s hs).symm.trans (e.trans (ha j t ht)))⟩
  have key : ∀ p q : T.End, (T.endPoint p).proj.1 = (arc q.1 (endTime q.2)).proj.1 → p = q :=
    fun p q e => by
      rw [ha _ _ (endTime_mem q.2)] at e
      obtain ⟨h1, h2⟩ := hT.2.2.2.2 p.1 q.1 _ (endTime_mem p.2) _ (endTime_mem q.2) e
      exact Prod.ext h1 (by
        cases hp : p.2 <;> cases hq : q.2 <;> simp [hp, hq, endTime] at h2 ⊢)
  refine ⟨hD, fun σ => StatedTangle.isIsotopic_of_shadow_eq (α := ⟨T, σ⟩)
    (β := ⟨⟨T.numLoops, T.numArcs, loop, arc, hb⟩, σ⟩) hT hD ?_
    (fun p q e => congrArg σ (key p q e).symm) fun p p' q q' e e' he hlt => ?_⟩
  · rw [← Tangle.range_shadow, ← Tangle.range_shadow]
    refine congrArg range (funext ?_)
    rintro (⟨i, t⟩ | ⟨i, t, ht⟩)
    exacts [(hl i t).symm, (ha i t ht).symm]
  · obtain rfl := key p q e
    obtain rfl := key p' q' e'
    exact hord p p' ((Tangle.sameBoundaryEdge_iff_endComponent_eq p p').1 he) hlt

namespace Tangle

omit [T2Space F] [SigmaCompactSpace F]

variable {T : Tangle F}

/-- Chosen heights of the ends, kept on the first and last third of the time of each arc. -/
def stepHeight (T : Tangle F) (u : T.End → Ioo (0 : ℝ) 1) (i : Fin T.numArcs) (t : ℝ) : ℝ :=
  T.affineHeight u i (Real.smoothTransition (3 * t - 1))

lemma stepHeight_eq (T : Tangle F) (u : T.End → Ioo (0 : ℝ) 1) (e : T.End) (t : ℝ)
    (h : Skein.endParam e.2 t ≤ 1 / 3) : T.stepHeight u e.1 t = u e := by
  obtain ⟨i, b⟩ := e
  cases b
  · simp [Skein.endParam] at h
    simp [stepHeight, affineHeight,
      Real.smoothTransition.zero_of_nonpos (show 3 * t - 1 ≤ 0 by linarith)]
  · simp [Skein.endParam] at h
    simp [stepHeight, affineHeight,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 1 by linarith)]

/-- The arcs of an embedded diagram with such heights and vectors of one length form a band. -/
lemma IsEmbeddedDiagram.isTangleBand_stepHeight (hT : T.IsEmbeddedDiagram)
    {u : T.End → Ioo (0 : ℝ) 1} (hu : Injective fun e => (T.endComponent e, u e)) {r : ℝ}
    (hr : 0 < r) :
    IsTangleBand T.loop fun i t => vertPoint (T.arc i t).proj.1 (T.stepHeight u i t) r := by
  set W := hT.withEndHeights u hu
  have hW := hT.isEmbeddedDiagram_withEndHeights hu
  have hHe : ∀ e : T.End, T.stepHeight u e.1 (endTime e.2) = u e := fun e =>
    T.stepHeight_eq u e _ (by rw [endParam_endTime]; norm_num)
  let H : W.Heights :=
    { loopHeight := fun i t => (T.loop i t).height
      loopLength := fun i t => (T.loop i t).vector.2
      arcHeight := T.stepHeight u
      arcLength := fun _ _ => r
      contDiff_loopHeight := fun i =>
        contMDiff_iff_contDiff.1 (contMDiff_height.comp (T.isTangleBand.loops.smooth i))
      contDiff_loopLength := fun i =>
        contMDiff_iff_contDiff.1 (contMDiff_vectorSnd.comp (T.isTangleBand.loops.smooth i))
      contDiffOn_arcHeight := fun i => ((contDiff_affineHeight u i).comp
        (Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const))).contDiffOn
      contDiffOn_arcLength := fun _ => contDiffOn_const
      periodic_loopHeight := fun i t => by simp only [T.isTangleBand.loops.periodic i t]
      periodic_loopLength := fun i t => by simp only [T.isTangleBand.loops.periodic i t]
      loopHeight_mem := T.isTangleBand.loop_height
      arcHeight_mem := fun i _ _ => affineHeight_mem u i
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      loopLength_pos := fun i t => by obtain ⟨d, hd, e⟩ := hT.1 i t; simp [e, hd]
      arcLength_pos := fun _ _ _ => hr
      mul_pos := fun x y hxy h => by
        rcases h with h | h
        · exact absurd (hW.proj_eq h) hxy
        have hend : ∀ z : W.Param, (𝓡∂ 2).IsBoundaryPoint (W.pointAt z).proj.1 →
            ∃ e : W.End, W.endParam e = z := by
          rintro (⟨i, t⟩ | ⟨i, t, ht⟩) hz
          · exact absurd hz (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
              (W.isTangleBand.loop_interior i t))
          · obtain ⟨b, rfl⟩ := W.mem_endTimes_of_boundary i ht hz
            exact ⟨(i, b), rfl⟩
        obtain ⟨e, rfl⟩ := hend x h.mem_boundary
        obtain ⟨e', rfl⟩ := hend y h.symm.mem_boundary
        rw [pointAt_endParam, pointAt_endParam] at hxy h ⊢
        have he : (W.endPoint e).height = u e := affineHeight_endTime u e.1 e.2
        have he' : (W.endPoint e').height = u e' := affineHeight_endTime u e'.1 e'.2
        simp only [Tangle.endParam, Sum.elim_inr, hHe]
        rw [he, he']
        refine mul_self_pos.2 (sub_ne_zero.2 fun e'' => hxy ?_)
        rw [show e = e' from hu (Prod.ext
          ((sameBoundaryEdge_iff_endComponent_eq e e').1 h) (Subtype.ext e''))] }
  convert H.isTangleBand_stage hW.isVertical ⟨zero_le_one, le_rfl⟩ using 1
  · funext i t
    obtain ⟨d, -, e⟩ := hT.1 i t
    simp [Heights.loopStage, H, W, e, ← eq_vertPoint e]
  · funext i t
    simp [Heights.arcStage, H, W]

end Tangle

namespace StatedTangle

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- Exchange of two consecutive heights at straight shadows: the higher end is earlier on the
edge. -/
lemma mk_withEndHeights_exchange_of_straight (α : StatedTangle F)
    (hT : α.toTangle.IsEmbeddedDiagram) (hψ : IsPositiveHalfPlaneChart o ψ) {p q : α.End}
    {v w : ℝ} (hvw : v < w)
    (hp : ∃ η ∈ Ioc (0 : ℝ) (1 / 3), ∃ κ > 0, ∀ t ∈ Icc (0 : ℝ) 1, endParam p.2 t ≤ η →
      (α.arc p.1 t).proj.1 = ψ (planeCoords (κ * endParam p.2 t) v))
    (hq : ∃ η ∈ Ioc (0 : ℝ) (1 / 3), ∃ κ > 0, ∀ t ∈ Icc (0 : ℝ) 1, endParam q.2 t ≤ η →
      (α.arc q.1 t).proj.1 = ψ (planeCoords (κ * endParam q.2 t) w))
    {u : α.End → Ioo (0 : ℝ) 1} (hu : Injective fun e => (α.toTangle.endComponent e, u e))
    (hlt : u p < u q)
    (hgap : ∀ e, α.toTangle.endComponent e = α.toTangle.endComponent p →
      ¬(u p < u e ∧ u e < u q)) (hu') :
    (α.state p = α.state q → StatedSkeinAlgebra.mk o A ⟨hT.withEndHeights u hu, α.state⟩ =
        (↑(A ^ 2)⁻¹ : R) • StatedSkeinAlgebra.mk o A
          ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩) ∧
      (α.state p = 1 → α.state q = -1 → StatedSkeinAlgebra.mk o A
          ⟨hT.withEndHeights u hu, α.state⟩ =
        ((A ^ 2 : Rˣ) : R) • StatedSkeinAlgebra.mk o A
          ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩) ∧
      (A = 1 → StatedSkeinAlgebra.mk o A ⟨hT.withEndHeights u hu, α.state⟩ =
        StatedSkeinAlgebra.mk o A ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩) ∧
      (α.state p = -1 → α.state q = 1 → ∃ b : R,
        StatedSkeinAlgebra.mk o A ⟨hT.withEndHeights u hu, α.state⟩ =
          ((A ^ 2 : Rˣ) : R) • StatedSkeinAlgebra.mk o A
              ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩ +
            b • StatedSkeinAlgebra.mk o A
              ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state ∘ Equiv.swap p q⟩) := by
  classical
  obtain ⟨ηp, hηp, κp, hκp, hstp⟩ := hp
  obtain ⟨ηq, hηq, κq, hκq, hstq⟩ := hq
  set η := min ηp ηq
  have hη : 0 < η := lt_min hηp.1 hηq.1
  have hxp : (α.endPoint p).proj.1 = ψ (planeCoords 0 v) := by
    show (α.arc p.1 (endTime p.2)).proj.1 = _
    rw [hstp _ (endTime_mem _) (by rw [endParam_endTime]; exact hηp.1.le), endParam_endTime,
      mul_zero]
  have hxq : (α.endPoint q).proj.1 = ψ (planeCoords 0 w) := by
    show (α.arc q.1 (endTime q.2)).proj.1 = _
    rw [hstq _ (endTime_mem _) (by rw [endParam_endTime]; exact hηq.1.le), endParam_endTime,
      mul_zero]
  have hline : ∀ a b, SameBoundaryEdge (ψ (planeCoords 0 a)) (ψ (planeCoords 0 b)) := fun a b =>
    hψ.sameBoundaryEdge (planeCoords_zero le_rfl) (planeCoords_zero le_rfl)
  have hpq : α.toTangle.endComponent p = α.toTangle.endComponent q :=
    (Tangle.sameBoundaryEdge_iff_endComponent_eq p q).1 (by rw [hxp, hxq]; exact hline v w)
  have hne : p ≠ q := fun e => hlt.ne (congrArg u e)
  -- the heights in the middle
  set c : ℝ := ((u p : ℝ) + u q) / 2 with hc
  set r : ℝ := ((u q : ℝ) - u p) / 4 with hr
  have hlt' : (u p : ℝ) < u q := hlt
  have hr0 : 0 < r := by linarith
  have hp01 := (u p).2
  have hq01 := (u q).2
  let u₁ : α.End → Ioo (0 : ℝ) 1 :=
    update (update u p ⟨c - r / 4, by constructor <;> linarith [hp01.1, hq01.2]⟩) q
      ⟨c + r / 4, by constructor <;> linarith [hp01.1, hq01.2]⟩
  have hu₁p : (u₁ p : ℝ) = c - r / 4 := by simp [u₁, hne]
  have hu₁q : (u₁ q : ℝ) = c + r / 4 := by simp [u₁]
  have hu₁o : ∀ e, e ≠ p → e ≠ q → u₁ e = u e := fun e h1 h2 => by simp [u₁, h1, h2]
  have hout : ∀ e, e ≠ p → e ≠ q → α.toTangle.endComponent e = α.toTangle.endComponent p →
      (u e : ℝ) < u p ∨ (u q : ℝ) < u e := fun e h1 h2 he => by
    rcases lt_trichotomy (u e : ℝ) (u p) with h | h | h
    · exact .inl h
    · exact absurd (hu (Prod.ext he (Subtype.ext h))) h1
    refine .inr (lt_of_le_of_ne (not_lt.1 fun h' => hgap e he ⟨h, h'⟩) fun h' => ?_)
    exact h2 (hu (Prod.ext (he.trans hpq) (Subtype.ext h'.symm)))
  have hsame : ∀ e e', α.toTangle.endComponent e = α.toTangle.endComponent e' →
      ((u e : ℝ) < u e' ↔ (u₁ e : ℝ) < u₁ e') := by
    intro e e' hee
    rcases eq_or_ne e p with rfl | h1
    · rcases eq_or_ne e' e with rfl | h1'
      · simp
      rcases eq_or_ne e' q with rfl | h2'
      · exact iff_of_true hlt' (by linarith)
      rw [hu₁p, hu₁o e' h1' h2']
      rcases hout e' h1' h2' hee.symm with h | h <;> constructor <;> intro <;> linarith
    rcases eq_or_ne e q with rfl | h2
    · rcases eq_or_ne e' e with rfl | h2'
      · simp
      rcases eq_or_ne e' p with rfl | h1'
      · exact iff_of_false (by linarith) (by linarith)
      rw [hu₁q, hu₁o e' h1' h2']
      rcases hout e' h1' h2' (hee.symm.trans hpq.symm) with h | h <;> constructor <;> intro <;>
        linarith
    rw [hu₁o e h1 h2]
    rcases eq_or_ne e' p with rfl | h1'
    · rw [hu₁p]
      rcases hout e h1 h2 hee with h | h <;> constructor <;> intro <;> linarith
    rcases eq_or_ne e' q with rfl | h2'
    · rw [hu₁q]
      rcases hout e h1 h2 (hee.trans hpq.symm) with h | h <;> constructor <;> intro <;> linarith
    rw [hu₁o e' h1' h2']
  -- constant heights near the ends
  let H := α.toTangle.stepHeight u₁
  have hH : ∀ (e : α.End) t, endParam e.2 t ≤ 1 / 3 → H e.1 t = u₁ e :=
    α.toTangle.stepHeight_eq u₁
  have hHe : ∀ e : α.End, H e.1 (endTime e.2) = u₁ e := fun e =>
    hH e _ (by rw [endParam_endTime]; norm_num)
  have hu₁ : Injective fun e => (α.toTangle.endComponent e, u₁ e) := fun e e' h => by
    by_contra hn
    obtain ⟨hee, h2⟩ := Prod.mk.inj h
    have h2' : (u₁ e : ℝ) = u₁ e' := congrArg Subtype.val h2
    rcases lt_trichotomy (u e : ℝ) (u e') with h3 | h3 | h3
    · exact ((hsame e e' hee).1 h3).ne h2'
    · exact hn (hu (Prod.ext hee (Subtype.ext h3)))
    · exact ((hsame e' e hee.symm).1 h3).ne h2'.symm
  have hHb := hT.isTangleBand_stepHeight hu₁ hr0
  set T₁ : Tangle F := ⟨α.numLoops, α.numArcs, α.loop,
    fun i t => vertPoint (α.arc i t).proj.1 (H i t) r, hHb⟩
  obtain ⟨hT₁, hiso₁⟩ :=
    (hT.isEmbeddedDiagram_withEndHeights hu).isIsotopic_of_forall_shadow_eq hHb (fun _ _ => rfl)
      hT.1 (fun _ _ _ => rfl) (fun _ _ _ => ⟨r, hr0, rfl⟩) fun e e' he h => by
        have h1 : ((hT.withEndHeights u hu).endPoint e).height = u e :=
          Tangle.affineHeight_endTime u e.1 e.2
        have h2 : ((hT.withEndHeights u hu).endPoint e').height = u e' :=
          Tangle.affineHeight_endTime u e'.1 e'.2
        rw [h1, h2] at h
        show H e.1 (endTime e.2) < H e'.1 (endTime e'.2)
        rw [hHe, hHe]
        exact (hsame e e' he).1 h
  have hend₁ : ∀ e : α.End, (T₁.endPoint e).proj = ((α.endPoint e).proj.1, (u₁ e : ℝ)) := fun e =>
    Prod.ext rfl (hHe e)
  -- the column
  set m := (v + w) / 2 with hm
  set s := 2 * (w - v) with hs
  have hs0 : 0 < s := by linarith
  have hcl : ∀ (j i : Fin α.numArcs) (b : Bool), IsClosed {t : ℝ | j = i → η ≤ endParam b t} :=
    fun j i b => by
      by_cases hj : j = i
      · simp only [hj, forall_true_left]
        exact isClosed_le continuous_const (continuous_endParam b)
      · simp [hj]
  obtain ⟨ρ₀, hρ₀, hclear⟩ := exists_clearance T₁ hψ
    (J := fun j => {t | (j = p.1 → η ≤ endParam p.2 t) ∧ (j = q.1 → η ≤ endParam q.2 t)})
    (fun j => (hcl j p.1 p.2).inter (hcl j q.1 q.2))
    (C := ((fun a => (!₂[0, a] : EuclideanSpace ℝ (Fin 2))) '' Icc (m - s) (m + s)) ×ˢ
      Icc (c - r) (c + r))
    ((isCompact_Icc.image (by fun_prop)).prod isCompact_Icc)
    (fun x hx => by obtain ⟨a, -, ha⟩ := hx.1; rw [← ha]; simp)
    (fun e he x hx ee => by
      obtain ⟨h1, h2⟩ := he
      have hep : e ≠ p := fun e' => by
        have := h1 (congrArg Prod.fst e')
        rw [e', endParam_endTime] at this
        linarith
      have heq : e ≠ q := fun e' => by
        have := h2 (congrArg Prod.fst e')
        rw [e', endParam_endTime] at this
        linarith
      rw [hend₁, hu₁o e hep heq] at ee
      obtain ⟨e1, e2⟩ := Prod.mk.inj ee
      have he' := (Tangle.sameBoundaryEdge_iff_endComponent_eq (T := α.toTangle) e p).1
        (by rw [e1, hxp]; exact hline _ _)
      rcases hout e hep heq he' with h | h <;> rw [e2] at h <;> linarith [hx.2.1, hx.2.2])
  set ρ := min ρ₀ (min (κp * η) (κq * η))
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min (by positivity) (by positivity))
  set ψ' : EuclideanHalfSpace 2 → F :=
    ψ ∘ fun z => planeCoords (edgeScale ρ s m z.1 0) (edgeScale ρ s m z.1 1)
  have hψ' : IsPositiveHalfPlaneChart o ψ' :=
    hψ.comp (isPositiveHalfPlaneChart_edgeScale hρ hs0 m)
  have hcol : ∀ x : EuclideanSpace ℝ (Fin 3), 0 ≤ x 0 →
      column (ψ' ∘ halfPlanePoint) c r x =
        (ψ (planeCoords (ρ * x 0) (m + s * x 1)), c + r * x 2) := fun x hx => by
    simp [column, ψ', edgeScale, val_halfPlanePoint hx]
  set S : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 1 ^ 2 = 1 / 16 ∧ x 2 = x 1}
  have hbox : ∀ x ∈ halfBox, (x : EuclideanSpace ℝ (Fin 3)) 0 < 1 := fun x hx =>
    (le_abs_self _).trans_lt (hx.2 0)
  have hstrand : ∀ x ∈ S ∩ halfBox,
      (⟨column (ψ' ∘ halfPlanePoint) c r x, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ : FramedPoint F)
        ∈ T₁.support := by
    rintro x ⟨⟨hx1, hx2⟩, hx0, hxi⟩
    have hρx : ρ * x 0 ≤ ρ := mul_le_of_le_one_right hρ.le (hbox x ⟨hx0, hxi⟩).le
    have hone : ∀ (e : α.End) (κ a : ℝ), 0 < κ → ρ ≤ κ * η →
        (∀ t ∈ Icc (0 : ℝ) 1, endParam e.2 t ≤ η →
          (α.arc e.1 t).proj.1 = ψ (planeCoords (κ * endParam e.2 t) a)) →
        a = m + s * x 1 → (u₁ e : ℝ) = c + r * x 2 →
        (⟨column (ψ' ∘ halfPlanePoint) c r x, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ :
          FramedPoint F) ∈ T₁.support := by
      intro e κ a hκ hρκ hst ha hh
      have hu : ρ * x 0 / κ ≤ η := by
        rw [div_le_iff₀ hκ]
        linarith
      have hu01 : ρ * x 0 / κ ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
        hu.trans ((min_le_left _ _).trans (hηp.2.trans (by norm_num)))⟩
      refine .inr (mem_iUnion.2 ⟨e.1, endParam e.2 (ρ * x 0 / κ), endParam_mem hu01, ?_⟩)
      refine framedPoint_ext ?_ rfl
      show ((α.arc e.1 _).proj.1, H e.1 _) = _
      rw [hst _ (endParam_mem hu01) (by rwa [endParam_endParam]),
        hH e _ (by rw [endParam_endParam]; linarith [(min_le_left ηp ηq).trans hηp.2]),
        endParam_endParam, mul_div_cancel₀ _ hκ.ne', hcol x hx0, ha, hh]
    rcases (sq_eq_sq_iff_eq_or_eq_neg (a := x 1) (b := 1 / 4)).1 (by rw [hx1]; norm_num) with
      h1 | h1
    · exact hone q κq w hκq ((min_le_right _ _).trans (min_le_right _ _))
        (fun t ht h => hstq t ht (h.trans (min_le_right _ _))) (by rw [h1, hm, hs]; ring)
        (by rw [hu₁q, hx2, h1]; ring)
    · exact hone p κp v hκp ((min_le_right _ _).trans (min_le_left _ _))
        (fun t ht h => hstp t ht (h.trans (min_le_left _ _))) (by rw [h1, hm, hs]; ring)
        (by rw [hu₁p, hx2, h1]; ring)
  set P := column (ψ' ∘ halfPlanePoint) c r !₂[0, -1 / 4, -(1 / 4)] with hP
  set Q := column (ψ' ∘ halfPlanePoint) c r !₂[0, 1 / 4, 1 / 4] with hQ
  have hPp : (T₁.endPoint p).proj = P := by
    rw [hend₁, hP, hcol _ (by simp), hxp, hu₁p]
    simp [hm, hs]
    constructor
    · congr 2; ring
    · ring
  have hQq : (T₁.endPoint q).proj = Q := by
    rw [hend₁, hQ, hcol _ (by simp), hxq, hu₁q]
    simp [hm, hs]
    constructor
    · congr 2; ring
    · ring
  have hlow : !₂[0, -1 / 4, -(1 / 4)] ∈ S ∩ halfBox := by
    refine ⟨⟨by norm_num, (by ring : (-(1 / 4) : ℝ) = -1 / 4)⟩, by simp, fun l => ?_⟩
    fin_cases l <;> norm_num
  have hhigh : !₂[0, 1 / 4, 1 / 4] ∈ S ∩ halfBox := by
    refine ⟨⟨by norm_num, rfl⟩, by simp, fun l => ?_⟩
    fin_cases l <;> norm_num
  set K : Set (FramedPoint F) :=
    T₁.support \ columnPiece (ψ' ∘ halfPlanePoint) c r (S ∩ halfBox)
  have hpiece : columnPiece (ψ' ∘ halfPlanePoint) c r (S ∩ halfBox) ⊆ T₁.support :=
    image_subset_iff.2 hstrand
  have hc' : IsColumn (ψ' ∘ halfPlanePoint) halfBox c r K := by
    refine ⟨hr0, by linarith [hp01.1], by linarith [hq01.2], Set.disjoint_left.2 ?_⟩
    rintro _ ⟨k, ⟨hk, hkp⟩, rfl⟩ ⟨x, ⟨hx0, hxi⟩, hx⟩
    rw [hcol x hx0] at hx
    have hxh := abs_lt.1 (hxi 2)
    have hxy := abs_lt.1 (hxi 1)
    have hnear : ∃ y ∈ ((fun a => (!₂[0, a] : EuclideanSpace ℝ (Fin 2))) '' Icc (m - s) (m + s)) ×ˢ
        Icc (c - r) (c + r), dist (!₂[ρ * x 0, m + s * x 1] : EuclideanSpace ℝ (Fin 2)) y.1 < ρ₀ ∧
        dist (c + r * x 2) y.2 < ρ₀ := by
      refine ⟨(!₂[0, m + s * x 1], c + r * x 2), ⟨⟨_, ⟨by nlinarith, by nlinarith⟩, rfl⟩,
        ⟨by nlinarith, by nlinarith⟩⟩, ?_, by rw [dist_self]; exact hρ₀⟩
      rw [dist_eq_norm, show (!₂[ρ * x 0, m + s * x 1] : EuclideanSpace ℝ (Fin 2)) -
        !₂[0, m + s * x 1] = (ρ * x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
          ext l; fin_cases l <;> simp, norm_smul]
      simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg hρ.le hx0)]
      exact (mul_lt_of_lt_one_right hρ (hbox x ⟨hx0, hxi⟩)).trans_le (min_le_left _ _)
    obtain ⟨harc, hloop⟩ := hclear _ _ hnear
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at harc hloop
    -- a point of a straight part over the box belongs to a strand
    have hzone : ∀ (e : α.End) (κ a : ℝ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        k = vertPoint (ψ (planeCoords (κ * endParam e.2 t) a)) (u₁ e) r → 0 ≤ κ →
        ((a = v ∧ (u₁ e : ℝ) = c - r / 4) ∨ (a = w ∧ (u₁ e : ℝ) = c + r / 4)) → False := by
      intro e κ a t ht hk' hκ hah
      rw [hk', proj_vertPoint] at hx
      obtain ⟨hxp, hxz⟩ := Prod.mk_inj.1 hx
      obtain ⟨e1, e2⟩ := planeCoords_inj (mul_nonneg hρ.le hx0)
        (mul_nonneg hκ (endParam_nonneg (b := e.2) ht)) (hψ.1.injective hxp)
      refine hkp ⟨x, ⟨?_, hx0, hxi⟩, ?_⟩
      · obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ : (x 1 = -1 / 4 ∧ x 2 = -1 / 4) ∨
            (x 1 = 1 / 4 ∧ x 2 = 1 / 4) := by
          rcases hah with ⟨rfl, hh⟩ | ⟨rfl, hh⟩ <;> rw [hh] at hxz
          · exact .inl ⟨mul_left_cancel₀ hs0.ne' (by linarith),
              mul_left_cancel₀ hr0.ne' (by linarith)⟩
          · exact .inr ⟨mul_left_cancel₀ hs0.ne' (by linarith),
              mul_left_cancel₀ hr0.ne' (by linarith)⟩
        all_goals exact ⟨by rw [h1]; norm_num, by rw [h1, h2]⟩
      · rw [hk']
        refine framedPoint_ext ?_ rfl
        show column _ c r x = _
        rw [hcol x hx0, e1, e2, hxz]
        rfl
    rcases hk with hk | hk
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hk
      exact hloop j t hx
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hk
      by_cases hjp : j = p.1 ∧ endParam p.2 t < η
      · obtain ⟨rfl, hlt''⟩ := hjp
        refine hzone p κp v t ht ?_ hκp.le (.inl ⟨rfl, hu₁p⟩)
        show vertPoint _ _ r = _
        rw [hstp t ht (hlt''.le.trans (min_le_left _ _)),
          hH p t (by linarith [(min_le_left ηp ηq).trans hηp.2])]
      by_cases hjq : j = q.1 ∧ endParam q.2 t < η
      · obtain ⟨rfl, hlt''⟩ := hjq
        refine hzone q κq w t ht ?_ hκq.le (.inr ⟨rfl, hu₁q⟩)
        show vertPoint _ _ r = _
        rw [hstq t ht (hlt''.le.trans (min_le_right _ _)),
          hH q t (by linarith [(min_le_left ηp ηq).trans hηp.2])]
      exact harc j t ht ⟨fun h' => not_lt.1 fun h'' => hjp ⟨h', h''⟩,
        fun h' => not_lt.1 fun h'' => hjq ⟨h', h''⟩⟩ hx
  have hgap' : IsHeightGap (ψ' (halfPlanePoint 0)) c r K := by
    rintro k ⟨hk, hkp⟩ hedge hh
    obtain ⟨e, rfl⟩ := T₁.exists_endPoint_of_mem_support hk
      (connectedComponentIn_subset ((𝓡∂ 2).boundary F) _ hedge)
    refine hkp ?_
    by_cases hep : e = p
    · exact ⟨_, hlow, framedPoint_ext (by rw [hep]; exact hPp.symm) rfl⟩
    by_cases heq : e = q
    · exact ⟨_, hhigh, framedPoint_ext (by rw [heq]; exact hQq.symm) rfl⟩
    have h0 : ψ' (halfPlanePoint 0) = ψ (planeCoords 0 m) := by
      simpa [column] using congrArg Prod.fst (hcol 0 le_rfl)
    have he : α.toTangle.endComponent e = α.toTangle.endComponent p := by
      refine (Tangle.sameBoundaryEdge_iff_endComponent_eq (T := α.toTangle) e p).1
        (SameBoundaryEdge.symm ?_)
      rw [hxp]
      refine (hline v m).trans ?_
      rw [← h0]
      exact hedge
    have hh' : (u₁ e : ℝ) ∈ Ioo (c - r) (c + r) := by
      have h : (T₁.endPoint e).height = (u₁ e : ℝ) := congrArg Prod.snd (hend₁ e)
      rw [← h]
      exact hh
    rw [hu₁o e hep heq] at hh'
    rcases hout e hep heq he with h | h <;> exfalso <;> linarith [hh'.1, hh'.2]
  have hag : AgreesInColumn (ψ' ∘ halfPlanePoint) halfBox c r K
      ((fun e => ((T₁.endPoint e).proj, α.state e)) '' {e | e ≠ p ∧ e ≠ q}) S
      {(!₂[0, -1 / 4, -(1 / 4)], α.state p), (!₂[0, 1 / 4, 1 / 4], α.state q)}
      (⟨T₁, α.state⟩ : StatedTangle F) := by
    refine ⟨(sdiff_union_of_subset hpiece).symm, ?_⟩
    rw [StatedTangle.statedEnds, columnEnds, image_pair]
    ext z
    constructor
    · rintro ⟨e, rfl⟩
      by_cases hep : e = p
      · exact .inr (.inl (by rw [hep, ← hP, ← hPp]))
      by_cases heq : e = q
      · exact .inr (.inr (by rw [heq, ← hQ, ← hQq]; rfl))
      exact .inl ⟨e, ⟨hep, heq⟩, rfl⟩
    · rintro (⟨e, -, rfl⟩ | rfl | rfl)
      exacts [⟨e, rfl⟩, ⟨p, Prod.ext hPp rfl⟩, ⟨q, Prod.ext hQq rfl⟩]
  obtain ⟨loop, arc, hb, hloop, harc, hheight, heq, hopp, hone, hmix⟩ :=
    exists_mk_exchange_of_strands (u := A) (R := R) hψ' hc' hgap' hag
  -- the exchanged tangle
  set u₂ := u ∘ Equiv.swap p q
  have hlv : ∀ i t, ∃ d > (0 : ℝ), (loop i t).vector = (0, d) := fun i t => by
    obtain ⟨d, hd, e⟩ := hT.1 i t
    obtain ⟨h1, h2⟩ := (hloop i t).2.1 ⟨congrArg Prod.fst e, (congrArg Prod.snd e).symm ▸ hd⟩
    exact ⟨_, h2, Prod.ext h1 rfl⟩
  have hav : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ d > (0 : ℝ), (arc i t).vector = (0, d) := fun i t ht => by
    obtain ⟨h1, h2⟩ := (harc i t ht).2.1 ⟨rfl, hr0⟩
    exact ⟨_, h2, Prod.ext h1 rfl⟩
  obtain ⟨-, hiso₂⟩ :=
    (hT.isEmbeddedDiagram_withEndHeights hu').isIsotopic_of_forall_shadow_eq hb
      (fun i t => (hloop i t).1) hlv (fun i t ht => (harc i t ht).1) hav fun e e' he h => by
        have h1 : ((hT.withEndHeights u₂ hu').endPoint e).height = u₂ e :=
          Tangle.affineHeight_endTime u₂ e.1 e.2
        have h2 : ((hT.withEndHeights u₂ hu').endPoint e').height = u₂ e' :=
          Tangle.affineHeight_endTime u₂ e'.1 e'.2
        rw [h1, h2] at h
        have hval : ∀ e : α.End,
            (arc e.1 (endTime e.2)).height = u₁ (Equiv.swap p q e) := fun e => by
          have hh : (T₁.endPoint e).height = u₁ e := hHe e
          by_cases hep : e = p
          · rw [hep] at hh ⊢
            rw [(hheight _).1 (.inl hPp), hh, hu₁p, Equiv.swap_apply_left, hu₁q]
            ring
          by_cases heq : e = q
          · rw [heq] at hh ⊢
            rw [(hheight _).1 (.inr hQq), hh, hu₁q, Equiv.swap_apply_right, hu₁p]
            ring
          rw [(hheight e).2 fun hm => ?_, hh, Equiv.swap_apply_of_ne_of_ne hep heq]
          rcases hm with hm | hm
          · exact hep (T₁.endPoint_injective (hm.trans hPp.symm))
          · exact heq (T₁.endPoint_injective (hm.trans hQq.symm))
        have hσ : ∀ e, α.toTangle.endComponent (Equiv.swap p q e) = α.toTangle.endComponent e :=
          fun e => by
            rcases eq_or_ne e p with rfl | h1
            · rw [Equiv.swap_apply_left, hpq]
            rcases eq_or_ne e q with rfl | h2
            · rw [Equiv.swap_apply_right, hpq]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [hval, hval]
        exact (hsame _ _ ((hσ e).trans (he.trans (hσ e').symm))).1 h
  rw [mk_congr (hiso₁ α.state), mk_congr (hiso₂ α.state), mk_congr (hiso₂ (α.state ∘ _))]
  refine ⟨fun h => heq h, hopp, hone, fun hp' hq' => hmix hp' hq' _ fun e => ⟨fun he => ?_,
    fun he => ?_⟩⟩
  · rcases he with he | he
    · have h : e = p := T₁.endPoint_injective (he.trans hPp.symm)
      show α.state (Equiv.swap p q e) = -α.state e
      rw [h, Equiv.swap_apply_left, hp', hq', neg_neg]
    · have h : e = q := T₁.endPoint_injective (he.trans hQq.symm)
      show α.state (Equiv.swap p q e) = -α.state e
      rw [h, Equiv.swap_apply_right, hp', hq']
  · show α.state (Equiv.swap p q e) = α.state e
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => he (.inl (by rw [h]; exact hPp)))
      fun h => he (.inr (by rw [h]; exact hQq))]

/-- Exchange of two consecutive heights over one shadow, the higher end earlier on the edge: the
class is multiplied by `A⁻²` for equal signs and by `A²` for a sign `+` below a sign `-`, and
for `A = 1` it is unchanged whatever the signs. For `-` below `+` it is a combination of the
classes with the heights exchanged and with these or the exchanged signs. -/
theorem mk_withEndHeights_exchange (α : StatedTangle F) (hT : α.toTangle.IsEmbeddedDiagram)
    (hψ : IsPositiveHalfPlaneChart o ψ) {p q : α.End} {v w : ℝ}
    (hxp : (α.endPoint p).proj.1 = ψ (planeCoords 0 v))
    (hxq : (α.endPoint q).proj.1 = ψ (planeCoords 0 w)) (hvw : v < w)
    {u : α.End → Ioo (0 : ℝ) 1} (hu : Injective fun e => (α.toTangle.endComponent e, u e))
    (hlt : u p < u q)
    (hgap : ∀ e, α.toTangle.endComponent e = α.toTangle.endComponent p →
      ¬(u p < u e ∧ u e < u q)) (hu') :
    (α.state p = α.state q → StatedSkeinAlgebra.mk o A
          ⟨hT.withEndHeights u hu, α.state⟩ =
        (↑(A ^ 2)⁻¹ : R) • StatedSkeinAlgebra.mk o A
          ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩) ∧
      (α.state p = 1 → α.state q = -1 → StatedSkeinAlgebra.mk o A
          ⟨hT.withEndHeights u hu, α.state⟩ =
        ((A ^ 2 : Rˣ) : R) • StatedSkeinAlgebra.mk o A
          ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩) ∧
      (A = 1 → StatedSkeinAlgebra.mk o A ⟨hT.withEndHeights u hu, α.state⟩ =
        StatedSkeinAlgebra.mk o A ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩) ∧
      (α.state p = -1 → α.state q = 1 → ∃ b : R,
        StatedSkeinAlgebra.mk o A ⟨hT.withEndHeights u hu, α.state⟩ =
          ((A ^ 2 : Rˣ) : R) • StatedSkeinAlgebra.mk o A
              ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩ +
            b • StatedSkeinAlgebra.mk o A
              ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state ∘ Equiv.swap p q⟩) := by
  obtain ⟨arc₁, hb₁, hD₁, -, hends₁, ⟨η₁, hη₁, κ₁, hκ₁, hst₁⟩, hiso₁⟩ :=
    hT.exists_straightShadow hψ p.1 p.2 (η₀ := 1 / 2) hxp one_half_pos
  set D₁ : Tangle F := ⟨α.numLoops, α.numArcs, α.loop, arc₁, hb₁⟩
  obtain ⟨arc₂, hb₂, hD₂, hkeep₂, hends₂, ⟨η₂, hη₂, κ₂, hκ₂, hst₂⟩, hiso₂⟩ :=
    Tangle.IsEmbeddedDiagram.exists_straightShadow (T := D₁) hD₁ hψ q.1 q.2 (η₀ := 1 / 3)
      ((hends₁ q).trans hxq) (by norm_num)
  set D₂ : StatedTangle F := ⟨⟨α.numLoops, α.numArcs, α.loop, arc₂, hb₂⟩, α.state⟩
  have hc₁ : D₁.endComponent = α.toTangle.endComponent := funext fun e =>
    congrArg (connectedComponentIn _) (hends₁ e)
  have hc₂ : D₂.toTangle.endComponent = α.toTangle.endComponent :=
    (funext fun e => congrArg (connectedComponentIn _) (hends₂ e)).trans hc₁
  have hne : p ≠ q := fun e => hlt.ne (congrArg u e)
  have hp₂ : ∃ η ∈ Ioc (0 : ℝ) (1 / 3), ∃ κ > 0, ∀ t ∈ Icc (0 : ℝ) 1, endParam p.2 t ≤ η →
      (D₂.arc p.1 t).proj.1 = ψ (planeCoords (κ * endParam p.2 t) v) := by
    refine ⟨min η₁ (1 / 3), ⟨lt_min hη₁.1 (by norm_num), min_le_right _ _⟩, κ₁, hκ₁,
      fun t ht h => ?_⟩
    refine (hkeep₂ p.1 t ht fun e => ?_).trans (hst₁ t ht (h.trans (min_le_left _ _)))
    have hb : q.2 = !p.2 := Bool.eq_not_iff.2 fun e' => hne (Prod.ext e e'.symm)
    have := h.trans (min_le_right _ _)
    rw [hb]
    cases hp : p.2 <;> simp [endParam, hp] at this ⊢ <;> linarith
  have hq₂ : ∃ η ∈ Ioc (0 : ℝ) (1 / 3), ∃ κ > 0, ∀ t ∈ Icc (0 : ℝ) 1, endParam q.2 t ≤ η →
      (D₂.arc q.1 t).proj.1 = ψ (planeCoords (κ * endParam q.2 t) w) :=
    ⟨min η₂ (1 / 3), ⟨lt_min hη₂.1 (by norm_num), min_le_right _ _⟩, κ₂, hκ₂,
      fun t ht h => hst₂ t ht (h.trans (min_le_left _ _))⟩
  have hu₁ : Injective fun e => (D₁.endComponent e, u e) := by rwa [hc₁]
  have hu₁' : Injective fun e => (D₁.endComponent e, (u ∘ Equiv.swap p q) e) := by rwa [hc₁]
  have hu₂ : Injective fun e => (D₂.toTangle.endComponent e, u e) := by rwa [hc₂]
  have hu₂' : Injective fun e => (D₂.toTangle.endComponent e, (u ∘ Equiv.swap p q) e) := by
    rwa [hc₂]
  have key := mk_withEndHeights_exchange_of_straight (R := R) (A := A) D₂ hD₂ hψ hvw hp₂ hq₂ hu₂
    hlt (fun e he => hgap e (by rwa [hc₂] at he)) hu₂'
  rw [mk_congr (hiso₁ u hu hu₁ α.state), mk_congr (hiso₁ _ hu' hu₁' α.state),
    mk_congr (hiso₁ _ hu' hu₁' (α.state ∘ _)), mk_congr (hiso₂ _ hu₁' hu₂' (α.state ∘ _)),
    mk_congr (hiso₂ u hu₁ hu₂ α.state), mk_congr (hiso₂ _ hu₁' hu₂' α.state)]
  exact key

section Swap

variable (α : StatedTangle F) (hT : α.toTangle.IsEmbeddedDiagram) {p q : α.End}
  {u : α.End → Ioo (0 : ℝ) 1} (hu : Injective fun e => (α.toTangle.endComponent e, u e))
  (hpq : α.toTangle.endComponent p = α.toTangle.endComponent q) (hlt : u p < u q)
  (hgap : ∀ e, α.toTangle.endComponent e = α.toTangle.endComponent p →
    ¬(u p < u e ∧ u e < u q)) (hu')

omit [T2Space F] [SigmaCompactSpace F] in
include hpq hgap in
/-- After the exchange the two ends are again consecutive. -/
lemma gap_comp_swap : ∀ e, α.toTangle.endComponent e = α.toTangle.endComponent q →
    ¬((u ∘ Equiv.swap p q) q < (u ∘ Equiv.swap p q) e ∧
      (u ∘ Equiv.swap p q) e < (u ∘ Equiv.swap p q) p) := by
  intro e he
  rcases eq_or_ne e p with rfl | h1
  · simp
  rcases eq_or_ne e q with rfl | h2
  · simp
  simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hgap e (he.trans hpq.symm)

omit [SigmaCompactSpace F] in
include hT hpq hlt in
/-- The two ends lie at different points of the edge of one chart. -/
lemma exists_chart_endPoints (o : ManifoldOrientation (𝓡∂ 2) F) :
    ∃ (ψ : EuclideanHalfSpace 2 → F) (v w : ℝ), IsPositiveHalfPlaneChart o ψ ∧ v ≠ w ∧
      (α.endPoint p).proj.1 = ψ (planeCoords 0 v) ∧
      (α.endPoint q).proj.1 = ψ (planeCoords 0 w) := by
  have hse := (Tangle.sameBoundaryEdge_iff_endComponent_eq p q).2 hpq
  obtain ⟨ψ, hψ, hr⟩ := exists_edgeChart_finite (o := o) (α.isTangleBand.end_boundary p.1 p.2)
    (finite_singleton (α.endPoint q).proj.1) (fun y hy => by rw [mem_singleton_iff.1 hy]; exact hse)
  obtain ⟨v, hv⟩ := hψ.eq_edgePoint (α.isTangleBand.end_boundary p.1 p.2) (hr (mem_insert _ _))
  obtain ⟨w, hw⟩ := hψ.eq_edgePoint (α.isTangleBand.end_boundary q.1 q.2)
    (hr (mem_insert_of_mem _ rfl))
  refine ⟨ψ, v, w, hψ, fun hvw => ?_, hv.symm, hw.symm⟩
  obtain ⟨h1, h2⟩ := hT.2.2.2.2 p.1 q.1 _ (endTime_mem p.2) _ (endTime_mem q.2)
    (hv.symm.trans (hvw ▸ hw))
  exact absurd (congrArg u (Prod.ext h1 (by
    cases hp : p.2 <;> cases hq : q.2 <;> simp [hp, hq, endTime] at h2 ⊢) : p = q)) hlt.ne

omit [T2Space F] [SigmaCompactSpace F] in
include hu in
/-- The exchange of the exchange. -/
lemma injective_comp_swap_swap : Injective fun e => (α.toTangle.endComponent e,
    ((u ∘ Equiv.swap p q) ∘ Equiv.swap q p) e) := by
  simpa [Equiv.swap_comm q p, comp_assoc] using hu

include hpq hlt hgap in
/-- Exchanging the heights of two ends consecutive on a boundary edge with equal signs multiplies
the class by a power of `A`. -/
theorem exists_zpow_mk_withEndHeights_swap_of_eq (hs : α.state p = α.state q) :
    ∃ z : ℤ, StatedSkeinAlgebra.mk o A ⟨hT.withEndHeights u hu, α.state⟩ =
      ((A ^ z : Rˣ) : R) • StatedSkeinAlgebra.mk o A
        ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩ := by
  obtain ⟨ψ, v, w, hψ, hne, hxp, hxq⟩ := α.exists_chart_endPoints hT hpq hlt o
  rcases hne.lt_or_gt with hvw | hvw
  · refine ⟨-2, ?_⟩
    rw [show (A ^ (-2 : ℤ) : Rˣ) = (A ^ 2)⁻¹ by rw [zpow_neg]; rfl]
    exact (mk_withEndHeights_exchange (R := R) α hT hψ hxp hxq hvw hu hlt hgap hu').1 hs
  · have h := (mk_withEndHeights_exchange (R := R) (A := A) α hT hψ hxq hxp hvw hu'
      (by simpa using hlt) (α.gap_comp_swap hpq hgap) (α.injective_comp_swap_swap hu)).1 hs.symm
    refine ⟨2, ?_⟩
    rw [h, smul_smul, show (A ^ (2 : ℤ) : Rˣ) = A ^ 2 from zpow_natCast A 2, Units.mul_inv,
      one_smul]
    congr 3
    funext e
    simp [Equiv.swap_comm q p]

include hpq hlt hgap in
/-- Exchanging the heights of two ends consecutive on a boundary edge with equal signs multiplies
the class by a unit. -/
theorem exists_mk_withEndHeights_swap_of_eq (hs : α.state p = α.state q) :
    ∃ c : R, IsUnit c ∧ StatedSkeinAlgebra.mk o A ⟨hT.withEndHeights u hu, α.state⟩ =
      c • StatedSkeinAlgebra.mk o A ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩ :=
  let ⟨_, h⟩ := α.exists_zpow_mk_withEndHeights_swap_of_eq hT hu hpq hlt hgap hu' hs
  ⟨_, Units.isUnit _, h⟩

include hpq hlt hgap in
/-- For `A = 1` exchanging the heights of two ends consecutive on a boundary edge keeps the
class, whatever the signs. -/
theorem mk_withEndHeights_swap_of_one :
    StatedSkeinAlgebra.mk o (1 : Rˣ) ⟨hT.withEndHeights u hu, α.state⟩ =
      StatedSkeinAlgebra.mk o (1 : Rˣ)
        ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩ := by
  obtain ⟨ψ, v, w, hψ, hne, hxp, hxq⟩ := α.exists_chart_endPoints hT hpq hlt o
  rcases hne.lt_or_gt with hvw | hvw
  · exact (mk_withEndHeights_exchange (R := R) α hT hψ hxp hxq hvw hu hlt hgap hu').2.2.1 rfl
  · rw [(mk_withEndHeights_exchange (R := R) (A := 1) α hT hψ hxq hxp hvw hu'
      (by simpa using hlt) (α.gap_comp_swap hpq hgap) (α.injective_comp_swap_swap hu)).2.2.1 rfl]
    congr 3
    funext e
    simp [Equiv.swap_comm q p]

include hpq hlt hgap in
/-- Exchanging consecutive heights of ends with the sign `-` on the lower one, which is earlier on
the edge, and `+` on the other multiplies the class by a unit. -/
theorem exists_mk_withEndHeights_swap_of_precedes
    (hψ : IsPositiveHalfPlaneChart o ψ) {v w : ℝ}
    (hxp : (α.endPoint p).proj.1 = ψ (planeCoords 0 v))
    (hxq : (α.endPoint q).proj.1 = ψ (planeCoords 0 w)) (hwv : w < v)
    (hp : α.state p = -1) (hq : α.state q = 1) :
    ∃ c : R, IsUnit c ∧ StatedSkeinAlgebra.mk o A ⟨hT.withEndHeights u hu, α.state⟩ =
      c • StatedSkeinAlgebra.mk o A ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩ := by
  have h := (mk_withEndHeights_exchange (R := R) (A := A) α hT hψ hxq hxp hwv hu'
    (by simpa using hlt) (α.gap_comp_swap hpq hgap) (α.injective_comp_swap_swap hu)).2.1 hq hp
  refine ⟨(↑(A ^ 2)⁻¹ : R), Units.isUnit _, ?_⟩
  rw [h, smul_smul, Units.inv_mul, one_smul]
  congr 3
  funext e
  simp [Equiv.swap_comm q p]

end Swap

/-- On a marked surface: exchanging consecutive heights of two ends on an edge in a circle with a
marked point, the lower with the sign `-` earlier on it and the other with `+`, multiplies the
class by a unit. -/
theorem exists_mk_withEndHeights_swap_of_boundaryPrecedes {S : MarkedSurface}
    (α : StatedTangle S.punctured) (hT : α.toTangle.IsEmbeddedDiagram) {p q : α.End}
    {u : α.End → Ioo (0 : ℝ) 1} (hu : Injective fun e => (α.toTangle.endComponent e, u e))
    (hpq : α.toTangle.endComponent p = α.toTangle.endComponent q) (hlt : u p < u q)
    (hgap : ∀ e, α.toTangle.endComponent e = α.toTangle.endComponent p →
      ¬(u p < u e ∧ u e < u q))
    (hu') (hm : HasMarkedCircle (α.endPoint p).proj.1)
    (hprec : S.BoundaryPrecedes (α.endPoint p).proj.1.1 (α.endPoint q).proj.1.1)
    (hp : α.state p = -1) (hq : α.state q = 1) :
    ∃ c : R, IsUnit c ∧ StatedSkeinAlgebra.mk S.puncturedOrientation A
        ⟨hT.withEndHeights u hu, α.state⟩ =
      c • StatedSkeinAlgebra.mk S.puncturedOrientation A
        ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩ := by
  have := S.secondCountableTopology_carrier
  have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
  obtain ⟨ψ, hψ, hr⟩ := exists_edgeChart_finite (o := S.puncturedOrientation)
    (α.isTangleBand.end_boundary p.1 p.2) (finite_singleton (α.endPoint q).proj.1)
    (fun y hy => by
      rw [mem_singleton_iff.1 hy]
      exact (Tangle.sameBoundaryEdge_iff_endComponent_eq p q).2 hpq)
  obtain ⟨v, hv⟩ := hψ.eq_edgePoint (α.isTangleBand.end_boundary p.1 p.2) (hr (mem_insert _ _))
  obtain ⟨w, hw⟩ := hψ.eq_edgePoint (α.isTangleBand.end_boundary q.1 q.2)
    (hr (mem_insert_of_mem _ rfl))
  exact exists_mk_withEndHeights_swap_of_precedes α hT hu hpq hlt hgap hu' hψ hv.symm hw.symm
    ((hψ.boundaryPrecedes_iff (hv.symm ▸ hm)).1 (by rw [hv, hw]; exact hprec)) hp hq

end StatedTangle

end Canon.Skein

end
