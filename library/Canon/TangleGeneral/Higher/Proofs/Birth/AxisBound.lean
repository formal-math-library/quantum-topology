import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongSet
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkValueSet

/-!
# Members whose data along the axis allow bounded second derivatives

A member has the bound `b` along its axis when in a chart the second derivative of its profile is
at most `b` in size and the data of its marks lie in the condition with all second derivatives of
this size.  Such a bound passes to smaller boxes and to the contraction across the axis, and with
it contracting along the axis keeps the form of a birth.

## Main definitions

* `TangleGeneral.Higher.HasAxisBound p Q σ s b`: the bound.

## Main results

* `TangleGeneral.Higher.HasAxisBound.cutDown`, `TangleGeneral.Higher.HasAxisBound.acrossFamily`:
  **it is kept.**
* `TangleGeneral.Higher.HasAxisBound.exists_chart_hasAxisValueAt`: the data at the shrunk points.
* `TangleGeneral.Higher.IsBirthChart.hasAxisValueAt_of_mem_axisValueSet`: the allowed second
  derivatives are allowed in a chart of a member.
* `TangleGeneral.Higher.mem_axisValueSet_pointMark_zero`: zero is allowed along the fold of
  members with the form.
-/

open Set Filter HigherBord HigherTangle
open CobordismGeneral (CriticalData axisRestriction)
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open TangleGeneral.Continuous
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {K K' : Fin (k + (n + 1)) → ℕ}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {s : ExtSimplex l} {b : ℝ}

/-- **The mark of a point pulls back.** -/
theorem pointMark_spatial (f : Fin (m + 1) → Fin (l + 1)) (z : (σ.spatial f).M) (z' : σ.M)
    (h : z'.1 = Total.map f z.1) : pointMark (σ.spatial f) z = pointMark σ z' :=
  congrArg (fun v : Labels.PathSpace (markProj π (Mark k n)) ↦ v.1.1.2)
    (σ.label_congr (congrArg
      (fun y : Total 0 (k + (n + 1)) l ↦ (euclid 0 (k + (n + 1)) (y.1, y.2.1), y.2.2)) h).symm)

/-- The label of a point of a member has its mark. -/
theorem pointMark_eq_of_label {y : Fin (k + (n + 1)) → ℝ} {z}
    (hz : (simplexMembers σ s).label ((0 : ℕ → ℝ), y) = some z)
    (hy : ((0 : Fin 0 → ℝ), y, s) ∈ σ.M) : z.1.1.2 = pointMark σ ⟨_, hy⟩ := by
  rw [label_simplexMembers_of_mem σ ((mem_union_simplexMembers_iff σ).2 ⟨rfl, hy⟩),
    Option.some.injEq] at hz
  subst hz
  refine congrArg (fun v : Labels.PathSpace (markProj π (Mark k n)) ↦ v.1.1.2)
    (σ.label_congr (Prod.ext (PiLp.ext fun i ↦ ?_) rfl))
  rcases i with i | i
  · exact i.elim0
  · rfl

/-- **The bound `b` along the axis of a member**: in some chart the second derivative of the
profile is at most `b` in size, and with all second derivatives of this size the data of the marks
lie in the condition. -/
def HasAxisBound (p : Fin (n + 1)) (Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop)
    (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)
    (s : ExtSimplex l) (b : ℝ) : Prop :=
  ∃ D ψ G sg, IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg ∧
    ∀ Y : ℝ, ((Pi.single p Y : Coord (n + 1)), pointParam) ∈ D →
      |deriv (deriv (axisRestriction (fun y ↦ G (y, pointParam)) p)) Y| ≤ b ∧
      ∀ z, (simplexMembers σ s).label ((0 : ℕ → ℝ), ψ (Pi.single p Y, pointParam)) = some z →
        ∀ a, |a| ≤ b → HasAxisValueAt p Q z.1.1.2 (sheetVelocity ψ (Pi.single p Y, pointParam))
          (fun y ↦ G (y, pointParam)) Y a

/-- **Smaller boxes keep the bound.** -/
theorem HasAxisBound.cutDown (h : HasAxisBound p Q σ s b) (J : ∀ i, IntSimplex (K' i) l)
    (hJ : boxFamily J ⊆ boxFamily σ.I)
    (hcut : ∀ i j, ∀ x ∈ σ.M, x.2 ∈ boxFamily J → (J i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (J i).b j x.2.2 →
      IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' σ.M) (cutProj 0 (k + (n + 1)) l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient) :
    HasAxisBound p Q (σ.cutDown J hJ hcut) s b := by
  obtain ⟨D, ψ, G, sg, g, hg⟩ := h
  let V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin 1 → ℝ)) :=
    (fun z ↦ euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), z.1)) ⁻¹'
      {v | (fun j ↦ v (Sum.inr j), s) ∈ boxFamily J}
  have hV : IsOpen V := (isOpen_setOf_mem_boxFamily 0 J s).preimage
    ((euclid 0 (k + (n + 1))).continuous.comp (continuous_const.prodMk continuous_fst))
  have g' : IsBirthChart (l := 0) p (memberOverPoint (σ.cutDown J hJ hcut).M s) _ ψ G sg :=
    { g.inter_open hV with mem_iff := fun y o ↦ (g.inter_open hV).mem_iff y o }
  refine ⟨_, ψ, G, sg, g', fun Y hY ↦ ⟨(hg Y hY.1).1, fun z hz a ha ↦ ?_⟩⟩
  have hmem : ((0 : Fin 0 → ℝ), ψ (Pi.single p Y, pointParam), s) ∈ σ.M :=
    (g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hY.1, rfl⟩
  have hmem' : ((0 : Fin 0 → ℝ), ψ (Pi.single p Y, pointParam), s) ∈ (σ.cutDown J hJ hcut).M :=
    (g'.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hY, rfl⟩
  rw [pointMark_eq_of_label hz hmem',
    show pointMark (σ.cutDown J hJ hcut) ⟨_, hmem'⟩ = pointMark σ ⟨_, hmem⟩ from rfl]
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, (simplexMembers σ s).label
      ((0 : ℕ → ℝ), ψ (Pi.single p Y, pointParam)) = some z₀ :=
    ⟨_, label_simplexMembers_of_mem σ ((mem_union_simplexMembers_iff σ).2 ⟨rfl, hmem⟩)⟩
  rw [← pointMark_eq_of_label hz₀ hmem]
  exact (hg Y hY.1).2 z₀ hz₀ a ha

/-- **The contraction across the axis keeps the bound.** -/
theorem HasAxisBound.acrossFamily {J : ∀ i, IntSimplex (K i) l} {T : (Fin (l + 1) → ℝ) → ℝ}
    (hn : 1 ≤ n) (hroom : IsAcrossRoom p σ.toPBordSimplex J) (hT : ContDiff ℝ ∞ T)
    (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
    (hcut : HasAcrossCuts p σ.toPBordSimplex T J) (hmiss : MissesVertical p σ T J)
    (h : HasAxisBound p Q σ s b) :
    HasAxisBound p Q (Higher.acrossFamily hn hroom hT hT01 hcut hmiss) s b := by
  obtain ⟨D, ψ, G, sg, g, hg⟩ := h
  have g' := g.acrossMember (J := J) (T := T) hn
  refine ⟨_, _, _, _, g', fun Y hY ↦ ?_⟩
  have hY₀ : ((Pi.single p Y : Fin (n + 1) → ℝ), pointParam) ∈ D := by simpa using hY.1.1
  obtain ⟨hb, hd⟩ := hg Y hY₀
  refine ⟨by rwa [axisRestriction_acrossHeight g.contDiff_height], fun z hz a ha ↦ ?_⟩
  rw [g.acrossPath_single hY₀] at hz
  obtain ⟨z₀, hz₀, hmark⟩ := exists_label_acrossFamily hn hroom hT hT01 hcut hmiss g hY₀ hz
  have hV : sheetVelocity (fun q ↦ acrossPath p ψ G (T s.1) q) (Pi.single p Y, pointParam) =
      sheetVelocity ψ (Pi.single p Y, pointParam) := by
    rw [g'.sheetVelocity_eq_fderiv hY, g.sheetVelocity_eq_fderiv hY₀]
    exact g.fderiv_acrossPath_single hY₀
  have hH : fderiv ℝ (fderiv ℝ fun y ↦ acrossHeight p G (T s.1) (y, pointParam)) (Pi.single p Y) =
      fderiv ℝ (fderiv ℝ fun y ↦ G (y, pointParam)) (Pi.single p Y) := by
    ext u v
    exact hessian_acrossHeight g.contDiff_height g.isAxisFunction _ _ _ u v
  rw [hmark]
  intro M hM
  rw [hV] at hM ⊢
  simp only [CobordismGeneral.Generation.axisJet, axisRestriction_acrossHeight g.contDiff_height,
    hH]
  exact hd z₀ hz₀ a ha M hM

/-- **With the bound the data at the shrunk points allow all second derivatives up to those of
the profile at the points**, which contracting along the axis asks. -/
theorem HasAxisBound.exists_chart_hasAxisValueAt (h : HasAxisBound p Q σ s b) (c t : ℝ) :
    ∃ D ψ G sg, IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg ∧
      ∀ Y, HoldsAxis p D pointParam c t Y →
        ∀ z, (simplexMembers σ s).label
            ((0 : ℕ → ℝ), ψ (Pi.single p (c + t • (Y - c)), pointParam)) = some z →
          ∀ a ∈ uIcc 0 (deriv (deriv (axisRestriction (fun y ↦ G (y, pointParam)) p)) Y),
            HasAxisValueAt p Q z.1.1.2 (sheetVelocity ψ (Pi.single p (c + t • (Y - c)), pointParam))
              (fun y ↦ G (y, pointParam)) (c + t • (Y - c)) a := by
  obtain ⟨D, ψ, G, sg, g, hg⟩ := h
  refine ⟨D, ψ, G, sg, g, fun Y hY z hz a ha ↦ (hg _ hY.shrunk).2 z hz a ?_⟩
  simpa using (abs_sub_left_of_mem_uIcc ha).trans (by simpa using (hg Y hY.1).1)

/-- **The allowed second derivatives are allowed in a chart of the member.** -/
theorem IsBirthChart.hasAxisValueAt_of_mem_axisValueSet (hn : 1 ≤ n)
    (hch : HasMemberCharts σ.toPBordSimplex p) {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg) {Y a : ℝ}
    (hY : ((Pi.single p Y : Fin (n + 1) → ℝ), pointParam) ∈ D)
    (ha : ((s, Y), a) ∈ axisValueSet p Q σ.toPBordSimplex (pointMark σ)) {z}
    (hz : (simplexMembers σ s).label ((0 : ℕ → ℝ), ψ (Pi.single p Y, pointParam)) = some z) :
    HasAxisValueAt p Q z.1.1.2 (sheetVelocity ψ (Pi.single p Y, pointParam))
      (fun y ↦ G (y, pointParam)) Y a := by
  obtain ⟨V, dom', φ', F', sh', -, hc, hx', he, hv, hF⟩ := exists_chart_near_single
    (σ := σ.toPBordSimplex) (W₀ := univ) isOpen_univ (by simpa using g) hY
  have hmem : ((0 : Fin 0 → ℝ), φ' (Pi.single p Y, s.1), s) ∈ σ.M :=
    ((hc.mem_iff _ s).2 ⟨_, hx', rfl⟩).1
  rw [he] at hmem
  rw [pointMark_eq_of_label hz hmem]
  have := Higher.hasAxisValueAt_of_mem_axisValueSet hn hch ha hc inter_subset_left hx'
    ⟨_, hmem⟩ (Prod.ext rfl (Prod.ext he.symm rfl))
  rwa [hv, hF] at this

/-- **Zero is allowed along the fold of members with the form.** -/
theorem mem_axisValueSet_pointMark_zero (hn : 1 ≤ n)
    (hform : ∃ dom φ F sh, IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh ∧
      HasMemberAxisData p Q (simplexMembers σ s) dom φ F) {Y : ℝ}
    (hY : Y ∈ foldSet σ.toPBordSimplex s) :
    ((s, Y), 0) ∈ axisValueSet p Q σ.toPBordSimplex (pointMark σ) := by
  obtain ⟨D, ψ, G, sg, g, hd⟩ := hform
  obtain ⟨y, hy⟩ := hY
  obtain ⟨hD, -⟩ := (mem_foldPoints_iff hn g).1 hy
  refine mem_axisValueSet_zero (σ := σ.toPBordSimplex) (W₀ := univ) isOpen_univ
    (by simpa using g) hD fun z hz ↦ ?_
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, (simplexMembers σ s).label
      ((0 : ℕ → ℝ), ψ (Pi.single p Y, pointParam)) = some z₀ :=
    ⟨_, label_simplexMembers_of_mem σ ((mem_union_simplexMembers_iff σ).2 ⟨rfl, hz ▸ z.2⟩)⟩
  have := hd Y hD z₀ hz₀
  rwa [pointMark_eq_of_label hz₀ (hz ▸ z.2),
    show (⟨_, hz ▸ z.2⟩ : σ.M) = z from Subtype.ext hz.symm] at this

end TangleGeneral.Higher
