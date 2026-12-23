import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Walk
import Canon.Other.Proofs.Lemmas.Skein.Generation
import Canon.Other.Proofs.Lemmas.Skein.Layers.PushCurve
import Canon.Other.Proofs.Lemmas.Skein.Layers.WalkHomotopy
import Canon.Other.Proofs.Lemmas.Skein.Layers.WalkOfList

/-!
# The diagrams of closed walks span

When a band graph carries the loops of a connected surface without a point beside one of its
middle lines, the flat lift of every simple closed curve is, up to framing, the skein of the chord
diagram of a closed walk. So the skeins of chord diagrams generate the skein algebra.

## Main results

* `Canon.Skein.BandModel.exists_walkState_isFramingMultiple`: one curve.
* `Canon.Skein.BandModel.adjoin_diagramSkein_eq_top`: generation.
-/

noncomputable section

open Set Filter Function Module Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}
  {ψ : V → F} {v : V} {s : ℝ} {P P' : ℝ → F}
  {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

/-- Drop paths whose rests are homotopic as paths off the middle of the segment have the same knot
up to a framing. -/
theorem IsDropPath.mk_isFramingMultiple_of_homotopic (hE : finrank ℝ E = 2)
    (hψ : Topology.IsOpenEmbedding ψ) (h : IsDropPath I ψ v s P) (h' : IsDropPath I ψ v s P')
    (hL : IsDropKnot s P L) (hL' : IsDropKnot s P' L') {S : Set F} (hS : ψ 0 ∉ S)
    (hPS : MapsTo P (Icc s (1 - s)) S) (hPS' : MapsTo P' (Icc s (1 - s)) S) {a b : S}
    {p p' : Path a b} (hp : IsChartPath P (Icc s (1 - s)) s (1 - s) p)
    (hp' : IsChartPath P' (Icc s (1 - s)) s (1 - s) p') (hh : p.Homotopic p') :
    IsFramingMultiple (thickeningOrientation o) R A (SkeinAlgebra.mk o R A L)
      (SkeinAlgebra.mk o R A L') := by
  have hs := h.lt_half
  have hline : ∀ {Q : ℝ → F}, Continuous Q → MapsTo Q (Icc s (1 - s)) S →
      ∀ {q : Path a b}, IsChartPath Q (Icc s (1 - s)) s (1 - s) q →
      ∃ l : Path a b, (∀ t : unitInterval, (l t : F) = Q (s + t * (1 - 2 * s))) ∧ q.Homotopic l :=
          by
    intro Q hQ hQS q hq
    have hm : ∀ t : unitInterval, s + t * (1 - 2 * s) ∈ Icc s (1 - s) := fun t =>
      ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
    let f : Path s (1 - s) :=
      ⟨⟨fun t => s + t * (1 - 2 * s), by fun_prop⟩, by simp, by simp; ring⟩
    let l : Path a b := ⟨⟨fun t => ⟨Q (s + t * (1 - 2 * s)), hQS (hm t)⟩,
      (hQ.comp (by fun_prop)).subtype_mk _⟩, Subtype.ext (by simp [hq.left.2]),
      Subtype.ext (by simp only [Icc.coe_one, one_mul, hq.right.2]; ring_nf)⟩
    exact ⟨l, fun t => rfl,
      hq.homotopic (convex_Icc _ _) hQ.continuousOn hQS ⟨f, fun t => ⟨hm t, rfl⟩⟩⟩
  obtain ⟨l, hl, hpl⟩ := hline h.smooth.continuous hPS hp
  obtain ⟨l', hl', hpl'⟩ := hline h'.smooth.continuous hPS' hp'
  obtain ⟨K⟩ := (hpl.symm.trans hh).trans hpl'
  let G : ℝ × ℝ → F := fun z => (K (projIcc 0 1 zero_le_one z.1,
    projIcc 0 1 zero_le_one ((z.2 - s) / (1 - 2 * s))) : F)
  have hG : Continuous G := continuous_subtype_val.comp (K.continuous.comp
    ((continuous_projIcc.comp (by fun_prop)).prodMk (continuous_projIcc.comp (by fun_prop))))
  have hτ : ∀ t ∈ Icc s (1 - s), (t - s) / (1 - 2 * s) ∈ Icc (0 : ℝ) 1 ∧
      s + (t - s) / (1 - 2 * s) * (1 - 2 * s) = t := fun t ht =>
    ⟨⟨div_nonneg (by linarith [ht.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [ht.2])⟩,
      by rw [div_mul_cancel₀ _ (by linarith)]; ring⟩
  refine h.mk_isFramingMultiple hE hψ h' hL hL' G hG.continuousOn
    (fun z _ he => hS (he ▸ Subtype.prop _)) (fun t ht => ?_) (fun t ht => ?_) (fun r _ => ?_)
    fun r _ => ?_
  · obtain ⟨h1, h2⟩ := hτ t ht
    simp only [G, projIcc_left, projIcc_of_mem _ h1]
    rw [show K ((⟨0, _⟩ : unitInterval), (⟨_, h1⟩ : unitInterval)) = l ⟨_, h1⟩ from K.apply_zero _,
        hl]
    exact congrArg P h2
  · obtain ⟨h1, h2⟩ := hτ t ht
    simp only [G, projIcc_right, projIcc_of_mem _ h1]
    rw [show K ((⟨1, _⟩ : unitInterval), (⟨_, h1⟩ : unitInterval)) = l' ⟨_, h1⟩ from K.apply_one _,
        hl']
    exact congrArg P' h2
  · have e : projIcc (0 : ℝ) 1 zero_le_one ((s - s) / (1 - 2 * s)) = 0 := by simp
    simp only [G, e, Path.Homotopy.source, hp.left.2]
  · have e : projIcc (0 : ℝ) 1 zero_le_one ((1 - s - s) / (1 - 2 * s)) = 1 := by
      rw [show 1 - s - s = 1 - 2 * s by ring, div_self (by linarith), projIcc_right]; rfl
    simp only [G, e, Path.Homotopy.target, hp.right.2]

namespace BandModel

variable [I.Boundaryless] [PreconnectedSpace F] {G : BandData F} {e : Fin G.numEdges} {q : ℝ}
  {above : Bool} {c : ({G.sidePoint e q above}ᶜ : Set F)}

variable (o R A) in
/-- When the band graph carries the loops of the surface without a point beside a middle line,
the flat lift of a simple closed curve is up to framing the skein of a closed walk. -/
theorem exists_walkState_isFramingMultiple (hE : finrank ℝ E = 2) (hG : IsBandGraph o G)
    (hq : q ∈ Icc (1 / 8) (G.length e - 1 / 8))
    (hcar : CarriesLoops (G.avoiding c) (G.src e)) (γ : SimpleClosedCurve I F) :
    ∃ w : ClosedWalk G, IsFramingMultiple (thickeningOrientation o) R A
      (SkeinAlgebra.mk o R A γ.flatLift) (diagramSkein o R A G (w.state above)) := by
  obtain ⟨φ, hφ, hsrc, hφ0, hφax, -⟩ := exists_besideChart hG e hq above
  have hemb : Topology.IsOpenEmbedding φ := φ.isOpenEmbedding hsrc
  obtain ⟨γ', hiso, hγ'⟩ := γ.exists_isIsotopic_apply_eq hE (φ 0)
  obtain ⟨δ, hδ, s₁, hs₁⟩ := exists_isIsotopic_isDropPath hφ hsrc (e := axisVec)
    (by simp [axisVec]) γ' hγ'
  rw [SkeinAlgebra.mk_eq_of_isIsotopic o R A hiso.flatLift,
    SkeinAlgebra.mk_eq_of_isIsotopic o R A hδ.flatLift]
  let S : Set F := {G.sidePoint e q above}ᶜ
  set h₀ := sideHeight above
  -- the axis of the chart in the strip of the band
  let g : ℝ → ℝ := fun t => q + 1 / 8 * (√(1 + t ^ 2))⁻¹ * t
  let z : ℝ → Plane := fun t => !₂[g t, h₀]
  have hgb : ∀ t : ℝ, |1 / 8 * (√(1 + t ^ 2))⁻¹ * t| ≤ 1 / 8 := fun t => by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
      abs_inv, abs_of_pos (Real.sqrt_pos.2 (by positivity)), mul_assoc]
    refine mul_le_of_le_one_right (by norm_num) ((inv_mul_le_iff₀ (by positivity)).2 ?_)
    rw [mul_one]
    exact Real.abs_le_sqrt (by linarith)
  have hzc : Continuous z := by
    refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun k => ?_)
    have hg : Continuous g := continuous_const.add ((continuous_const.mul
      ((by fun_prop : Continuous fun t : ℝ => √(1 + t ^ 2)).inv₀ fun t =>
        (Real.sqrt_pos.2 (by positivity)).ne')).mul continuous_id)
    fin_cases k
    exacts [hg, continuous_const]
  have hh : |h₀| = 1 / 4 := by cases above <;> norm_num [h₀, sideHeight]
  have hzm : ∀ t, z t ∈ bandBox (G.length e) ∧ z t ∈ G.strip e := fun t => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hgb t)
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      simp only [z, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      linarith [hq.1, hq.2, hh]
  have hzφ : ∀ t : ℝ, φ (t • axisVec) = G.stripMap e (z t) := fun t => by
    rw [hφax, hG.stripMap_eq_band (hzm t).1]
  have hgsign : ∀ t : ℝ, (0 < t → q < z t 0) ∧ (t < 0 → z t 0 < q) := fun t => by
    have hp : 0 < 1 / 8 * (√(1 + t ^ 2))⁻¹ := by positivity
    constructor <;> intro ht <;>
      simp only [z, g, Matrix.cons_val_zero, lt_add_iff_pos_right, add_lt_iff_neg_left]
    exacts [mul_pos hp ht, mul_neg_of_pos_of_neg hp ht]
  set K₁ : Set Plane := G.strip e ∩ {x | q < x 0}
  set K₂ : Set Plane := G.strip e ∩ {x | x 0 < q}
  have hlin := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℝ) 0).isLinear
  have hcv₁ : Convex ℝ K₁ := (G.convex_strip e).inter (convex_halfSpace_gt hlin q)
  have hcv₂ : Convex ℝ K₂ := (G.convex_strip e).inter (convex_halfSpace_lt hlin q)
  have hne : ∀ x ∈ G.strip e, x 0 ≠ q → G.stripMap e x ∈ S := fun x hx hxq =>
    hG.stripMap_ne_sidePoint hq above hx fun _ h => hxq (by rw [h]; simp)
  have hm₁ : MapsTo (G.stripMap e) K₁ S := fun x hx => hne x hx.1 (ne_of_gt hx.2)
  have hm₂ : MapsTo (G.stripMap e) K₂ S := fun x hx => hne x hx.1 (ne_of_lt hx.2)
  have hc₁ := (hG.continuousOn_stripMap e).mono (inter_subset_left : K₁ ⊆ G.strip e)
  have hc₂ := (hG.continuousOn_stripMap e).mono (inter_subset_left : K₂ ⊆ G.strip e)
  have hl := hG.one_le_length e
  have hend : ∀ b, G.endPoint e b ∈ G.middleStrip e := fun b => by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> cases b <;> simp [BandData.endPoint] <;> linarith
  have hend₁ : G.endPoint e true ∈ K₁ :=
    ⟨(hend true).1, by simp [BandData.endPoint]; linarith [hq.2]⟩
  have hend₂ : G.endPoint e false ∈ K₂ :=
    ⟨(hend false).1, by simp [BandData.endPoint]; linarith [hq.1]⟩
  have hcentre : ∀ b, ((G.avoiding c).center (G.sideSquare (e, b)) : F) =
      G.stripMap e (G.endPoint e b) := fun b => by
    rw [hG.val_center hq above c, hG.stripMap_eq_disc (b := b) (hend b).1
      (by cases b <;> simp [BandData.endPoint]), BandData.endPort_endPoint]
  -- the edge as a path in the surface without the point
  obtain ⟨π, hπ, -⟩ := exists_edgePath hG e
  have hπm : ∀ t : unitInterval, (!₂[-1 + (G.length e + 2) * (t : ℝ), 0] : Plane) ∈ G.middleStrip e
      := by
    intro t
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp <;> nlinarith [t.2.1, t.2.2]
  have hπS : ∀ t, π t ∈ S := fun t => by
    rw [hπ, G.edgePoint_eq_stripMap]
    exact hG.mapsTo_middleStrip hq above e (hπm t)
  let π' : Path ((G.avoiding c).center (G.src e)) ((G.avoiding c).center (G.tgt e)) :=
    ⟨⟨fun t => ⟨π t, hπS t⟩, π.continuous.subtype_mk _⟩,
      Subtype.ext (π.source.trans (hG.val_center hq above c _).symm),
      Subtype.ext (π.target.trans (hG.val_center hq above c _).symm)⟩
  have hπ' : ∀ t : unitInterval, π' t =
      (G.avoiding c).edgePoint e (-1 + ((G.avoiding c).length e + 2) * t) := fun t => by
    refine Subtype.ext ((hπ t).trans (G.val_avoiding_edgePoint ?_).symm)
    rw [← hπ t]
    exact hπS t
  -- the rest of the curve and the walk
  have hδS : ∀ {s : ℝ} {P : ℝ → F}, IsDropPath I φ axisVec s P → MapsTo P (Icc s (1 - s)) S :=
    fun h t ht he => h.bulk t ht ⟨0, by simpa using h.pos, hφ0.trans (mem_singleton_iff.1 he).symm⟩
  have hrest : ∀ {s : ℝ} {P : ℝ → F}, IsDropPath I φ axisVec s P →
      ∃ (a b : S) (p : Path a b), (a : F) = φ (s • axisVec) ∧ (b : F) = φ ((-s) • axisVec) ∧
        IsChartPath P (Icc s (1 - s)) s (1 - s) p := fun {s P} h => by
    have hs := h.lt_half
    have ea : P s = φ (s • axisVec) := h.drop s (abs_of_pos h.pos).le
    have eb : P (1 - s) = φ ((-s) • axisVec) := by
      rw [show 1 - s = -s + 1 by ring, h.periodic]
      exact h.drop _ (by rw [abs_neg]; exact (abs_of_pos h.pos).le)
    obtain ⟨p, hp⟩ := IsChartPath.exists_path (a := (⟨_, hδS h ⟨le_rfl, by linarith⟩⟩ : S))
      (b := ⟨_, hδS h ⟨by linarith, le_rfl⟩⟩) (convex_Icc s (1 - s))
      h.smooth.continuous.continuousOn (hδS h) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ rfl rfl
    exact ⟨_, _, p, ea, eb, hp⟩
  have hzK₁ : ∀ {t : ℝ}, 0 < t → z t ∈ K₁ := fun {t} ht => ⟨(hzm t).2, (hgsign t).1 ht⟩
  have hzK₂ : ∀ {t : ℝ}, t < 0 → z t ∈ K₂ := fun {t} ht => ⟨(hzm t).2, (hgsign t).2 ht⟩
  have hconn : ∀ {s : ℝ}, 0 < s → ∀ {a b : S}, (a : F) = φ (s • axisVec) →
      (b : F) = φ ((-s) • axisVec) →
      ∃ (c₁ : Path a ((G.avoiding c).center (G.tgt e)))
        (c₂ : Path ((G.avoiding c).center (G.src e)) b),
        IsChartPath (G.stripMap e) K₁ (z s) (G.endPoint e true) c₁ ∧
          IsChartPath (G.stripMap e) K₂ (G.endPoint e false) (z (-s)) c₂ := by
    intro s hs a b ha hb
    obtain ⟨c₁, h₁⟩ := IsChartPath.exists_path (a := a)
      (b := (G.avoiding c).center (G.tgt e)) hcv₁ hc₁ hm₁ (hzK₁ hs) hend₁ (ha.trans (hzφ s))
      (hcentre true)
    obtain ⟨c₂, h₂⟩ := IsChartPath.exists_path (a := (G.avoiding c).center (G.src e)) (b := b)
      hcv₂ hc₂ hm₂ hend₂ (hzK₂ (neg_neg_of_pos hs)) (hcentre false) (hb.trans (hzφ _))
    exact ⟨c₁, c₂, h₁, h₂⟩
  obtain ⟨a₁, b₁, p₁, ha₁, hb₁, hp₁⟩ := hrest hs₁
  obtain ⟨d₁, d₂, hd₁, hd₂⟩ := hconn hs₁.pos ha₁ hb₁
  set m := d₁.symm.trans (p₁.trans d₂.symm)
  have hfol : (G.avoiding c).Follows m := by
    refine .trans (.symm (BandData.Follows.edge (G := G.avoiding c) e π' hπ'))
      (hcar (π'.trans m)) ?_
    rw [← Path.Homotopic.Quotient.eq]
    simp [← Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨L, hL⟩ := hfol.exists_isEdgeWalk
  obtain ⟨w, hw, hlen, hsteps⟩ := ClosedWalk.exists_of_isEdgeWalk hL
  obtain ⟨x, u, s₀, hx, hxK, hu, humono, hu0, hu1, hs₀, hdropW, hknot⟩ :=
    w.exists_walkKnot (φ := φ) above hG hE hsrc (by rw [hw]; exact hq)
      (fun t => by rw [hw]; exact hφax t) R A
  set K : ℝ := ((2 * (w.size + 1) : ℕ) : ℝ)
  have hK : 0 < K := by positivity
  -- a short segment
  obtain ⟨s, hs, hss₁, hss₀, hsa, hsb, hsb1⟩ : ∃ s, 0 < s ∧ s ≤ s₁ ∧ s ≤ s₀ ∧
      (x + u s) * K < 1 ∧ (x + u (1 - s) - 1) * K < 1 ∧ 1 < x + u (1 - s) := by
    have c₁ : Continuous fun s => (x + u s) * K := by fun_prop
    have c₂ : Continuous fun s => (x + u (1 - s) - 1) * K := by fun_prop
    have c₃ : Continuous fun s => x + u (1 - s) := by fun_prop
    have ev : ∀ᶠ s in 𝓝 (0 : ℝ), s ≤ s₁ ∧ s ≤ s₀ ∧ (x + u s) * K < 1 ∧
        (x + u (1 - s) - 1) * K < 1 ∧ 1 < x + u (1 - s) :=
      (eventually_le_nhds hs₁.pos).and <| (eventually_le_nhds hs₀).and <|
        (c₁.continuousAt.eventually (Iio_mem_nhds (by simpa [hu0] using hxK))).and <|
        (c₂.continuousAt.eventually (Iio_mem_nhds (by
          simpa [hu1] using hxK))).and <|
        c₃.continuousAt.eventually (Ioi_mem_nhds (by simpa [hu1] using hx))
    obtain ⟨s, ⟨h1, h2, h3, h4, h5⟩, h6⟩ :=
      ((ev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
    exact ⟨s, h6, h1, h2, h3, h4, h5⟩
  set P' := w.walkPath I above x u
  have hP' := hdropW s hs hss₀
  have hδs := hs₁.mono hemb.injective hs hss₁
  have hs2 := hδs.lt_half
  obtain ⟨a, b, p, ha, hb, hp⟩ := hrest hδs
  obtain ⟨e₁, e₂, he₁, he₂⟩ := hconn hs ha hb
  -- the curve between the two segments
  have hps : p.Homotopic (e₁.trans (m.trans e₂)) := by
    have hseg : Icc s₁ (1 - s₁) ⊆ Icc s (1 - s) := Icc_subset_Icc hss₁ (by linarith)
    have hs12 := hs₁.lt_half
    obtain ⟨M, q₁, q', hq₁, hq', hpq⟩ := hp.exists_split (convex_Icc _ _)
      δ.contMDiff_toFun.continuous.continuousOn (hδS hδs) (convex_Icc s s₁)
      (convex_Icc s₁ (1 - s)) (Icc_subset_Icc_right (by linarith)) (Icc_subset_Icc_left hss₁)
      ⟨le_rfl, hss₁⟩ (z := s₁) ⟨hss₁, le_rfl⟩ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    obtain ⟨M', q₂, q₃, hq₂, hq₃, hpq'⟩ := hq'.exists_split (convex_Icc _ _)
      δ.contMDiff_toFun.continuous.continuousOn ((hδS hδs).mono_left (Icc_subset_Icc_left hss₁))
      (convex_Icc s₁ (1 - s₁)) (convex_Icc (1 - s₁) (1 - s))
      (Icc_subset_Icc_right (by linarith)) (Icc_subset_Icc_left (by linarith))
      ⟨le_rfl, by linarith⟩ (z := 1 - s₁) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
      ⟨by linarith, le_rfl⟩
    obtain rfl : M = a₁ := Subtype.ext (hq₁.right.2.trans (hp₁.left.2.symm))
    obtain rfl : M' = b₁ := Subtype.ext (hq₂.right.2.trans (hp₁.right.2.symm))
    have h₂ : q₂.Homotopic p₁ := hq₂.homotopic (convex_Icc _ _)
      δ.contMDiff_toFun.continuous.continuousOn (hδS hs₁) hp₁
    have k₁ : (q₁.trans d₁).Homotopic e₁ := by
      have h := hq₁.comp (Θ' := G.stripMap e) (K' := K₁) hzc.continuousOn
        (fun t ht => hzK₁ (hs.trans_le ht.1)) fun t ht => by
          rw [← hzφ]; exact hs₁.drop t (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)
      exact (h.trans hd₁).homotopic hcv₁ hc₁ hm₁ he₁
    have k₂ : (d₂.trans q₃).Homotopic e₂ := by
      have h := hq₃.comp (Θ' := G.stripMap e) (K' := K₂) (g := fun t => z (t - 1))
        (hzc.comp (by fun_prop)).continuousOn
        (fun t ht => hzK₂ (by linarith [ht.2])) fun t ht => by
          rw [← hzφ, ← δ.periodic.sub_eq t]
          exact hs₁.drop _ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      simp only [sub_sub_cancel_left] at h
      exact (hd₂.trans h).homotopic hcv₂ hc₂ hm₂ he₂
    simp only [m, ← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm] at hpq hpq' h₂ k₁ k₂ ⊢
    rw [hpq, hpq', h₂, ← k₁, ← k₂]
    simp [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk d₁) (Path.Homotopic.Quotient.symm _),
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _)
        (Path.Homotopic.Quotient.mk d₂)]
  -- the knot of the walk between the two segments
  obtain ⟨p', hp'⟩ := IsChartPath.exists_path (Θ := P') (a := a) (b := b) (convex_Icc s (1 - s))
    hP'.smooth.continuous.continuousOn (hδS hP') ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    (ha.trans (hP'.drop s (abs_of_pos hs).le).symm) (hb.trans (by
      rw [show 1 - s = -s + 1 by ring, hP'.periodic]
      exact (hP'.drop _ (by rw [abs_neg]; exact (abs_of_pos hs).le)).symm))
  have hps' : p'.Homotopic (e₁.trans (m.trans e₂)) := by
    have hxu : ∀ t ∈ Icc s (1 - s), x + u t ∈ Icc (x + u s) (x + u (1 - s)) := fun t ht =>
      ⟨by linarith [humono.monotone ht.1], by linarith [humono.monotone ht.2]⟩
    have hW := hp'.comp (Θ' := fun t => (w.walkLoop I above t).proj.1)
      (K' := Icc (x + u s) (x + u (1 - s))) (g := fun t => x + u t)
      (continuous_const.add hu).continuousOn hxu fun t _ => rfl
    have hfirst : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, G.band e !₂[w.firstTime above τ, h₀] =
        φ (t • axisVec) → w.firstTime above τ = g t := fun τ hτ t h => by
      have hm := ((w.strandCurve_walk above hG 0).2.1 τ hτ).1
      rw [w.strandCurve_first, hw] at hm
      rw [hzφ, hG.stripMap_eq_band (hzm t).1] at h
      simpa [z] using congrArg (fun y : Plane => y 0) ((hG.band_patch e).injOn hm (hzm t).1 h)
    have hband : ∀ t ∈ Icc (0 : ℝ) (1 / K), (w.walkLoop I above t).proj.1 =
        G.band e !₂[w.firstTime above (t * K), h₀] := fun t ht => by
      rw [w.walkLoop_fst (I := I) above hG 0 ⟨by rw [Nat.cast_zero, zero_div]; exact ht.1,
        by rw [Nat.cast_zero, zero_add]; exact ht.2⟩, iterate_zero, id_eq, Nat.cast_zero, sub_zero]
      show G.band (w.step 0).1 (G.strandCurve _ _ (w.exitPort above 0).1 _) = _
      rw [w.forward, if_pos rfl, w.strandCurve_first, hw]
    have hus : 0 < u s := hu0 ▸ humono hs
    have ha' : (x + u s) * K ∈ Icc (0 : ℝ) 1 := ⟨by positivity, hsa.le⟩
    have hb' : (x + u (1 - s) - 1) * K ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (by linarith) hK.le, hsb.le⟩
    have eqa : w.firstTime above ((x + u s) * K) = g s := hfirst _ ha' s (by
      rw [← hband _ ⟨by linarith, (le_div_iff₀ hK).2 hsa.le⟩]
      exact (hP'.drop s (abs_of_pos hs).le))
    have eqb : w.firstTime above ((x + u (1 - s) - 1) * K) = g (-s) := hfirst _ hb' (-s) (by
      rw [← hband _ ⟨by linarith, (le_div_iff₀ hK).2 hsb.le⟩]
      refine (congrArg (fun v => v.proj.1)
        ((w.periodic_walkLoop I above).sub_eq (x + u (1 - s)))).trans ?_
      show P' (1 - s) = _
      rw [show 1 - s = -s + 1 by ring, hP'.periodic]
      exact hP'.drop _ (by rw [abs_neg]; exact (abs_of_pos hs).le))
    refine w.homotopic_walkRest above hG hq hw hL hlen hsteps ha' hb' ?_ ?_ (fun t ht => ?_) hW
      (by rw [eqa]; exact he₁) (by rw [eqb]; exact he₂)
    · rw [eqa]; simpa [z] using (hgsign s).1 hs
    · rw [eqb]; simpa [z] using (hgsign (-s)).2 (neg_neg_of_pos hs)
    · obtain ⟨t', ht', rfl⟩ := intermediate_value_Icc (show s ≤ 1 - s by linarith)
        (continuous_const.add hu).continuousOn ht
      exact hδS hP' ht'
  obtain ⟨M, hM⟩ := hP'.exists_isDropKnot hE hemb.injective
  obtain ⟨N, hN, hδN⟩ := hδs.exists_isDropKnot_isFramingMultiple (o := o) (R := R) (A := A) hE
    hemb.injective (L := δ.flatLift) rfl (fun _ _ => rfl) δ.immersion
    fun _ t ht t' ht' he htt => by
      obtain ⟨n, hn⟩ := δ.injective_mod t t' he
      have h0 : (0 : ℝ) < n := by linarith
      have h1 : (n : ℝ) < 1 := by linarith [ht.1, ht'.2]
      norm_cast at h0 h1
      omega
  refine ⟨w, (hδN.trans ?_).trans (hknot s hP' M hM).symm⟩
  exact hδs.mk_isFramingMultiple_of_homotopic hE hemb hP' hN hM (S := S)
    (fun h => h hφ0) (hδS hδs) (hδS hP') hp hp' (hps.trans hps'.symm)

variable (o R A) in
/-- When the band graph carries the loops of the surface without a point beside a middle line,
the skeins of its chord diagrams generate the skein algebra. -/
theorem adjoin_diagramSkein_eq_top (hE : finrank ℝ E = 2) (hG : IsBandGraph o G)
    (hq : q ∈ Icc (1 / 8) (G.length e - 1 / 8))
    (hcar : CarriesLoops (G.avoiding c) (G.src e)) :
    Algebra.adjoin R (diagramSkein o R A G '' {l | ChordCalculus.IsState G.sideDisc l}) = ⊤ := by
  rw [eq_top_iff, ← SkeinAlgebra.adjoin_simpleClosedCurve_eq_top o R A hE]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨w, k, hk⟩ := exists_walkState_isFramingMultiple o R A (above := above) hE hG hq hcar γ
  show SkeinAlgebra.mk o R A γ.flatLift ∈ _
  rw [hk]
  exact Subalgebra.smul_mem _
    (Algebra.subset_adjoin (mem_image_of_mem _ (w.isState above))) _

end BandModel

end Canon.Skein
