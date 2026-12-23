import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CrossingWord
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeCusps
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLinkValue.SlideHomotopy

/-!
# Cusps at the ends of a slid edge

An arc that is arc homotopic to an edge joins, slid and lifted, the boundary sides before the two
ends of the edge: the corners that follow these sides on the sheets of the lift are the corners at
the ends of a side along the edge.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.exists_cuspMk_eq_of_slideCurve`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold unitInterval

namespace Canon.MarkedSurface.ShiftBoxes

open Skein Skein.Shift IdealTriangulation

variable {S : MarkedSurface} (B : ShiftBoxes S) {D : CurveDiagram S} {i : Fin D.numCurves}
  {T : IdealTriangulation S}
  [TopologicalSpace (FreeGroup (Fin T.numEdges))] [DiscreteTopology (FreeGroup (Fin T.numEdges))]

/-- A slid arc that is arc homotopic to an edge starts and ends on the sides that are followed by
the corners at the ends of the edge. -/
theorem exists_cuspMk_eq_of_slideCurve (hi : D.isArc i = true) {f : Fin T.numFaces} {k : Fin 3}
    {b : Bool} (hh : IsArcHomotopic (D.curve i)
      fun u => T.edge (T.side f k) (bif b then 1 - u else u))
    {G : ℝ → T.CrossingSpace T.freeSheets} (hG : ContinuousOn G (Icc 0 1))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, (T.crossingProj T.freeSheets (G u)).1 = B.slideCurve D i u)
    {s t : Fin T.numFaces × Fin 3} (hs : (T.edge (T.side s.1 s.2)).IsBoundary)
    (ht : (T.edge (T.side t.1 t.2)).IsBoundary)
    (hs₀ : B.slideCurve D i 0 ∈ (T.edge (T.side s.1 s.2)).inner)
    (ht₁ : B.slideCurve D i 1 ∈ (T.edge (T.side t.1 t.2)).inner) :
    ∃ y, s(T.cuspMk T.freeSheets f k y, T.cuspMk T.freeSheets f (k + 1) y) =
      s(T.cuspMk T.freeSheets s.1 (s.2 + 1) (T.sheet T.freeSheets (.inr (T.side s.1 s.2)) (G 0)),
        T.cuspMk T.freeSheets t.1 (t.2 + 1)
          (T.sheet T.freeSheets (.inr (T.side t.1 t.2)) (G 1))) := by
  set m : ℝ → ℝ := fun u => bif b then 1 - u else u
  have hmc : Continuous m := by cases b <;> simp [m] <;> fun_prop
  have hmI : MapsTo m (Ioo 0 1) (Ioo 0 1) := fun u hu => by cases b <;> simp [m, hu.1, hu.2]
  have hmm : ∀ u, m (m u) = u := fun u => by cases b <;> simp [m]
  set η := B.tailedSlide D hi
  have hhη : IsArcHomotopic η fun u => T.edge (T.side f k) (m u) :=
    (B.isArcHomotopic_tailedSlide hi).symm.trans hh
  obtain ⟨H, hc, h₀, h₁, he, hmk⟩ := hhη
  have hηc : ContinuousOn η (Icc 0 1) := (hc.comp (Continuous.prodMk_right (0 : ℝ)).continuousOn
    fun u hu => ⟨left_mem_Icc.2 zero_le_one, hu⟩).congr fun u hu => (h₀ u hu).symm
  obtain ⟨hη₀, hη₁⟩ := (B.isArcHomotopic_tailedSlide hi).apply_zero_one
  have hηm : ∀ c, η (endParam c) ∈ S.marked := fun c => by
    cases c
    · show η 0 ∈ S.marked
      rw [show η 0 = _ from hη₀]
      exact D.isTransverse.end_mem_marked hi false
    · show η 1 ∈ S.marked
      rw [show η 1 = _ from hη₁]
      exact D.isTransverse.end_mem_marked hi true
  have hηn : ∀ u ∈ Ioo (0 : ℝ) 1, η u ∉ S.marked := fun u hu => by
    rw [← h₀ u (Ioo_subset_Icc_self hu)]
    exact hmk 0 (left_mem_Icc.2 zero_le_one) u hu
  have hηmid : ∀ u ∈ Icc (1 / 3 : ℝ) (2 / 3), η u = B.slideCurve D i (3 * u - 1) := by
    intro u hu
    simp only [η, tailedSlide]
    split_ifs with h h'
    · obtain rfl : u = 1 / 3 := le_antisymm h hu.1
      rw [show (3 : ℝ) * (1 / 3) - 1 = endParam false by norm_num [endParam],
        B.slideCurve_end D hi]
      norm_num [tailPath]
      rfl
    · rfl
    · obtain rfl : u = 2 / 3 := le_antisymm hu.2 (not_lt.1 h')
      rw [show (3 : ℝ) * (2 / 3) - 1 = endParam true by norm_num [endParam],
        B.slideCurve_end D hi]
      norm_num [tailPath]
      rfl
  have hI : ∀ {u : ℝ}, u ∈ Icc (1 / 3 : ℝ) (2 / 3) → 3 * u - 1 ∈ Icc (0 : ℝ) 1 := fun hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) := by norm_num
  -- the lift of the slid arc with tails through that of the slid arc
  obtain ⟨Γ, c, c', hΓ, hΓh⟩ := exists_liftJoins_of_continuousOn (T := T) (w := T.freeSheets) hηc
    (hηm false) (hηm true) hηn (e := G (3 * (1 / 2) - 1)) (s₀ := 1 / 2) (by norm_num)
    ((hp _ (hI hhalf)).trans (hηmid _ hhalf).symm)
  have hΓG : EqOn Γ (fun u => G (3 * u - 1)) (Icc (1 / 3) (2 / 3)) := by
    have hsub : Icc (1 / 3 : ℝ) (2 / 3) ⊆ Ioo 0 1 := Icc_subset_Ioo (by norm_num) (by norm_num)
    refine (T.isCoveringMap_crossingProj T.freeSheets).eqOn_of_comp_eqOn isPreconnected_Icc
      (hΓ.1.mono hsub) (hG.comp (by fun_prop) fun u hu => hI hu) (fun u hu => Subtype.ext ?_)
      hhalf hΓh
    exact (hΓ.2.1 u (hsub hu)).trans ((hηmid u hu).trans (hp _ (hI hu)).symm)
  -- its two cusps are those of a lift of the edge
  obtain ⟨d, d', G', hd, hd'⟩ := exists_lift_family (T := T) (w := T.freeSheets)
    (H := fun p => H ((p.1 : ℝ), p.2)) (hc.comp (by fun_prop) fun p hp => ⟨p.1.2, hp.2⟩)
    (hηm false) (hηm true) (fun r => (he r r.2).1) (fun r => (he r r.2).2)
    (fun r u hu => hmk r r.2 u hu) hΓ.1
    (fun u hu => (hΓ.2.1 u hu).trans (h₀ u (Ioo_subset_Icc_self hu)).symm)
  obtain ⟨rfl, rfl⟩ := (hd.congr fun u hu => h₀ u (Ioo_subset_Icc_self hu)).unique hΓ
  have hd₁ := hd'.congr (γ' := fun u => T.edge (T.side f k) (m u))
    fun u hu => h₁ u (Ioo_subset_Icc_self hu)
  obtain ⟨y, hy⟩ : s(d, d') ∈
      range fun a => s(T.cuspMk T.freeSheets f k a, T.cuspMk T.freeSheets f (k + 1) a) := by
    rw [← T.cuspPairs_edge T.freeSheets f k]
    obtain ⟨hr₀, hr₁⟩ := hd₁.reparam hmc.continuousOn hmI
    have heq : EqOn ((fun u => T.edge (T.side f k) (m u)) ∘ m) (T.edge (T.side f k))
        (Ioo 0 1) := fun u _ => by simp [hmm]
    cases hb : b
    · exact ⟨_, _, _, (hr₀ (by simp [m, hb]) (by simp [m, hb])).congr heq, rfl⟩
    · exact ⟨_, _, _, (hr₁ (by simp [m, hb]) (by simp [m, hb])).congr heq, Sym2.eq_swap⟩
  -- the cusp of a tail
  have hside : ∀ (e : Bool) {s : Fin T.numFaces × Fin 3}, (T.edge (T.side s.1 s.2)).IsBoundary →
      B.slideCurve D i (endParam e) ∈ (T.edge (T.side s.1 s.2)).inner → ∀ {a : T.Cusp T.freeSheets},
      (∀ᶠ r in 𝓝[>] (0 : ℝ), T.HasCusp T.freeSheets (Γ (bif e then 1 - r else r)) a) →
      a = T.cuspMk T.freeSheets s.1 (s.2 + 1)
        (T.sheet T.freeSheets (.inr (T.side s.1 s.2)) (G (endParam e))) := by
    intro e s hs hse a ha
    set ρ : ℝ → ℝ := fun r => bif e then 1 - r else r
    set p : S.marked := ⟨_, D.isTransverse.end_mem_marked hi e⟩
    set A := B.endCoord p (endVelocity S (D.curve i) e)
    have hA : A ∈ Ioc (0 : ℝ) 2 :=
      ⟨(shiftAngle_mem _).1, (shiftAngle_mem _).2.le.trans (by norm_num)⟩
    have hend : B.slideCurve D i (endParam e) = B.tailPath p A := B.slideCurve_end D hi e
    obtain ⟨s', hs', hmap, htail⟩ := B.exists_side_tailPath p T
    obtain rfl : s' = s := T.eq_of_isBoundarySide hs hse (hend ▸ hmap hA)
    have hmem : ∀ r ∈ Ioc (0 : ℝ) (1 / 3), 3 * r * A ∈ Ioc (0 : ℝ) 2 := fun r hr =>
      ⟨mul_pos (by linarith [hr.1]) hA.1,
        (mul_le_of_le_one_left hA.1.le (by linarith [hr.2])).trans hA.2⟩
    have hηt : ∀ r ∈ Ioc (0 : ℝ) (1 / 3), η (ρ r) = B.tailPath p (3 * r * A) := by
      intro r hr
      cases e
      · exact if_pos hr.2
      · have h₁ : ¬(1 - r) ≤ (1 / 3 : ℝ) := by linarith [hr.2]
        have h₂ : ¬(1 - r) < (2 / 3 : ℝ) := by linarith [hr.2]
        simp only [η, tailedSlide, ρ, cond_true, if_neg h₁, if_neg h₂, sub_sub_cancel]
        rfl
    have hρ : MapsTo ρ (Ioc 0 (1 / 3)) (Ioo 0 1) := fun r hr => by
      cases e <;> simp [ρ] <;> constructor <;> linarith [hr.1, hr.2]
    have hρG : Γ (ρ (1 / 3)) = G (endParam e) := by
      rw [hΓG (by cases e <;> norm_num [ρ])]
      cases e <;> norm_num [ρ, endParam]
    have hproj : ∀ r ∈ Ioc (0 : ℝ) (1 / 3),
        (T.crossingProj T.freeSheets (Γ (ρ r))).1 = B.tailPath p (3 * r * A) := fun r hr =>
      (hΓ.2.1 _ (hρ hr)).trans (hηt r hr)
    have htail' : T.IsTail (fun r => B.tailPath p (3 * r * A)) (𝓝[>] 0) s' (s'.2 + 1) := by
      have hlim : Tendsto (fun r => 3 * r * A) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono
          fun r (hr : 0 < r) => mul_pos (by linarith) hA.1⟩
        simpa using ((continuous_id.const_mul (3 : ℝ)).mul_const A).tendsto' 0 0
          (by simp) |>.mono_left nhdsWithin_le_nhds
      exact fun δ hδ => hlim.eventually (htail δ hδ)
    have hev := htail'.eventually_hasCusp (w := T.freeSheets) (G := fun r => Γ (ρ r))
      (a := T.sheet T.freeSheets (.inr (T.side s'.1 s'.2)) (G (endParam e))) (by
        filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with r hr
        refine ⟨hproj r hr, ?_⟩
        have hρc : Continuous ρ := by cases e <;> simp [ρ] <;> fun_prop
        rw [show T.freeSheets s'.1 s'.2
            (T.sheet T.freeSheets (.inr (T.side s'.1 s'.2)) (G (endParam e))) =
          T.sheet T.freeSheets (.inr (T.side s'.1 s'.2)) (G (endParam e)) by
            simp [freeSheets, T.sideWeight_of_isBoundary hs], ← hρG]
        refine T.sheet_eq_of_isPreconnected T.freeSheets (c := Sum.inr (T.side s'.1 s'.2))
          isPreconnected_Ioc (g := fun r => Γ (ρ r))
          (hΓ.1.comp hρc.continuousOn hρ) (fun x hx => Or.inl ?_) hr
          (right_mem_Ioc.2 (by norm_num))
        rw [hproj x hx]
        exact hmap (hmem x hx))
    obtain ⟨r, hr, hr'⟩ := (ha.and hev).exists
    exact cusp_unique hr hr'
  obtain rfl := hside false hs hs₀ hΓ.2.2.1
  obtain rfl := hside true ht ht₁ (by
    have hlim : Tendsto (fun r : ℝ => 1 - r) (𝓝[>] 0) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono
        fun r (hr : 0 < r) => mem_Iio.2 (by linarith)⟩
      exact (Continuous.tendsto' (by fun_prop) 0 1 (by simp)).mono_left nhdsWithin_le_nhds
    exact hlim.eventually hΓ.2.2.2)
  exact ⟨y, hy⟩

end Canon.MarkedSurface.ShiftBoxes

end
