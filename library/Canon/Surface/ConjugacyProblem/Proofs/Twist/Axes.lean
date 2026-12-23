/-
The lines over a simple closed curve and their two sides.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Components
import Canon.Surface.ConjugacyProblem.Proofs.WallParity
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Walls

/-!
# Lines over a curve

A lift of a simple closed curve to a simply connected covering, moved one period by a deck
transformation, is the line of that transformation.  Its complement has two sides, each connected,
and a transverse lift which meets it once changes its side.  Sides of translates of two points
by powers of a transformation which does not keep the line agree far out.

## Main definitions

* `NormalSurfaces.Conjugacy.Line`: a lift of a curve with the transformation moving it a period.
* `NormalSurfaces.Conjugacy.IsSide`: a side function of such a line.

## Main results

* `NormalSurfaces.Conjugacy.exists_isSide`: side functions exist.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {E : Type} [TopologicalSpace E] {p : E → F}

/-- A lift of a simple closed curve with the deck transformation which moves it one period. -/
structure Line (p : E → F) where
  /-- The curve. -/
  curve : SimpleClosedCurve (𝓡 2) F
  /-- The lift. -/
  lift : C(ℝ, E)
  /-- The transformation. -/
  elt : deckTransformations p
  /-- The line lies over the curve. -/
  proj : ∀ t, p (lift t) = curve t
  /-- The transformation moves it one period. -/
  add_one : ∀ t, lift (t + 1) = elt • lift t

/-- The points of a line. -/
abbrev Line.range (L : Line p) : Set E :=
  Set.range L.lift

/-- A side function of the line `A`. -/
structure IsSide (p : E → F) (A : C(ℝ, E)) (σ : E → Bool) : Prop where
  /-- The line is on no positive side. -/
  off : ∀ y ∈ range A, σ y = false
  /-- The side is constant on connected sets off the line. -/
  const : ∀ {S : Set E}, IsPreconnected S → Disjoint S (range A) →
    ∀ {u v}, u ∈ S → v ∈ S → σ u = σ v
  /-- Each side is connected. -/
  joinedIn : ∀ {u v}, u ∉ range A → v ∉ range A → σ u = σ v → JoinedIn (range A)ᶜ u v
  /-- A transverse lift which meets the line once changes its side. -/
  flip : ∀ {a c : SimpleClosedCurve (𝓡 2) F}, (∀ t, p (A t) = a t) → a.IsTransverse c →
    ∀ {γ : C(ℝ, E)}, (∀ t, p (γ t) = c t) → ∀ {x t z : ℝ}, x < t → t < z → γ t ∈ range A →
      (∀ s ∈ Icc x z, γ s ∈ range A → s = t) → σ (γ x) ≠ σ (γ z)
  /-- A transformation which keeps the line keeps its sides. -/
  keep : ∀ h : deckTransformations p, h • A 0 ∈ range A → ∀ u, σ (h • u) = σ u
  /-- Sides of translates agree far out unless the line is kept. -/
  far : ∀ h : deckTransformations p, (∀ j : ℤ, j ≠ 0 → h ^ j • A 0 ∉ range A) →
    ∀ u v, {j : ℤ | σ (h ^ j • u) ≠ σ (h ^ j • v)}.Finite

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- The interval on one side of zero with the middle of that side. -/
private theorem exists_half_interval {r : ℝ} (hr : r ≠ 0) (hr1 : -1 < r ∧ r < 1) :
    ∃ I : Set ℝ, Convex ℝ I ∧ (0 : ℝ) ∉ I ∧ r ∈ I ∧
      (if 0 < r then (1 / 2 : ℝ) else -(1 / 2)) ∈ I ∧
      ∃ᶠ y in 𝓝 (0 : ℝ), y ∈ I ∧ decide (0 < y) = decide (0 < r) := by
  rcases hr.lt_or_gt with hlt | hlt
  · refine ⟨Ioo (-1) 0, convex_Ioo _ _, fun h => lt_irrefl _ h.2, ⟨hr1.1, hlt⟩,
      by rw [if_neg hlt.le.not_gt]; norm_num, ?_⟩
    refine ((Filter.Eventually.frequently (Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by
      norm_num))).filter_mono nhdsWithin_le_nhds).mono fun y hy => ⟨hy, ?_⟩
    simp [hlt.le.not_gt, (show y < 0 from hy.2).le.not_gt]
  · refine ⟨Ioo 0 1, convex_Ioo _ _, fun h => lt_irrefl _ h.1, ⟨hlt, hr1.2⟩,
      by rw [if_pos hlt]; norm_num, ?_⟩
    refine ((Filter.Eventually.frequently (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by
      norm_num))).filter_mono nhdsWithin_le_nhds).mono fun y hy => ⟨hy, ?_⟩
    simp [hlt, (show (0 : ℝ) < y from hy.1)]

/-- A transverse lift changes every side function with two connected sides. -/
private theorem flip_of_joinedIn (o : ManifoldOrientation (𝓡 2) F) (hp : IsCoveringMap p)
    {A : C(ℝ, E)} {σ : E → Bool}
    (hjoin : ∀ {u v}, u ∉ range A → v ∉ range A → σ u = σ v → JoinedIn (range A)ᶜ u v)
    {a c : SimpleClosedCurve (𝓡 2) F} (ha : ∀ t, p (A t) = a t) (hac : a.IsTransverse c)
    {γ : C(ℝ, E)} (hγ : ∀ t, p (γ t) = c t) {x t z : ℝ} (hxt : x < t) (htz : t < z)
    (htA : γ t ∈ range A) (honly : ∀ s ∈ Icc x z, γ s ∈ range A → s = t) :
    σ (γ x) ≠ σ (γ z) := by
  obtain ⟨W, hWp, hWset, hflip⟩ := exists_wallFamily o a hp
  subst hWp
  obtain ⟨D, -, hD0⟩ := TwoSidedFamily.exists_wall (F := W) (i := ()) (y := A 0)
    (by rw [hWset, ha]; exact mem_range_self _)
  have hD : D.1.2 = range A := by
    rw [D.eq_connectedComponentIn hD0, hWset,
      a.component_eq_range W.isCoveringMap A.continuous ha]
  have hne := hflip hac hγ hxt htz (hD.symm ▸ htA) fun s hs h => honly s hs (hD ▸ h)
  intro hsame
  refine hne ?_
  have hxA : γ x ∉ range A := fun h => hxt.ne (honly x (left_mem_Icc.2 (hxt.trans htz).le) h)
  have hzA : γ z ∉ range A := fun h => htz.ne' (honly z (right_mem_Icc.2 (hxt.trans htz).le) h)
  obtain ⟨α, hα⟩ := hjoin hxA hzA hsame
  exact decide_eq_decide.2 (TwoSidedLift.pos_iff_of_isPreconnected
    (map_continuous D.sideFun) (isPreconnected_range α.continuous)
    (fun w ⟨r, hr⟩ e => hα r (hr.symm ▸ hD ▸ (D.sideFun_eq_zero w).1 e))
    ⟨0, α.source⟩ ⟨1, α.target⟩)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A transformation which keeps the line moves a lifted band along itself, so keeps the sides. -/
private theorem keep_of_band (hp : IsCoveringMap p) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) (a : SimpleClosedCurve (𝓡 2) F) {A : C(ℝ, E)}
    (hproj : ∀ t, p (A t) = a t) {B : C(ℝ × ℝ, E)} (hBp : ∀ q, p (B q) = e q)
    (hBA : ∀ t, B (t, 0) = A t) {σ : E → Bool} (hoff : ∀ y ∈ range A, σ y = false)
    (hconst : ∀ {S : Set E}, IsPreconnected S → Disjoint S (range A) →
      ∀ {u v}, u ∈ S → v ∈ S → σ u = σ v)
    (hside : ∀ q : ℝ × ℝ, q.2 ≠ 0 → |q.2| < 1 → σ (B q) = decide (0 < q.2))
    (hbase : ∀ w, w ∉ range A →
      JoinedIn (range A)ᶜ w (B (0, if σ w then 1 / 2 else -(1 / 2))))
    (h : deckTransformations p) (hh : h • A 0 ∈ range A) (u : E) : σ (h • u) = σ u := by
  obtain ⟨t, ht⟩ := hh
  obtain ⟨n, hn⟩ := a.injective_mod 0 t (by
    rw [← hproj, ← hproj, ht, show p (h • A 0) = p (A 0) from h.2 _])
  have hshift : ∀ q : ℝ × ℝ, h • B q = B (q.1 + n, q.2) := congrFun
    (hp.eq_of_comp_eq (g₁ := fun q : ℝ × ℝ => h • B q)
      (g₂ := fun q : ℝ × ℝ => B (q.1 + n, q.2)) (h.1.continuous.comp B.continuous) (by fun_prop)
      (funext fun q => by
        show p (h • B q) = p (B (q.1 + n, q.2))
        rw [show p (h • B q) = p (B q) from h.2 _, hBp, hBp,
          show q.1 + (n : ℝ) = q.1 + n * 1 by ring]
        exact ((show Periodic (fun r => e (r, q.2)) 1 from
          fun r => he.periodic r q.2).int_mul n q.1).symm)
      (0, 0) (show h • B (0, 0) = B (0 + n, 0) by rw [hBA, hBA, ← ht, hn]))
  have hline : ∀ z, z ∈ range A → h • z ∈ range A := by
    rintro _ ⟨r, rfl⟩
    exact ⟨r + n, by rw [← hBA, ← hshift (r, 0), hBA]⟩
  have hline' : ∀ z, h • z ∈ range A → z ∈ range A := by
    rintro z ⟨r, hr⟩
    refine ⟨r - n, MulAction.injective h ?_⟩
    show h • A (r - n) = h • z
    rw [← hBA, hshift, ← hr, show r - (n : ℝ) + n = r by ring, hBA]
  by_cases hu : u ∈ range A
  · rw [hoff u hu, hoff _ (hline u hu)]
  obtain ⟨α, hα⟩ := hbase u hu
  have hab := hconst ((isPreconnected_range α.continuous).image _ h.1.continuous.continuousOn)
    (disjoint_left.2 (by rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩ hz; exact hα r (hline' _ hz)))
    ⟨u, ⟨0, α.source⟩, rfl⟩ ⟨_, ⟨1, α.target⟩, rfl⟩
  refine hab.trans ?_
  show σ (h • B _) = σ u
  rw [hshift, hside (_, _) (by dsimp only; split_ifs <;> norm_num)
    (by dsimp only; split_ifs <;> norm_num)]
  cases σ u <;> simp

/-- **Side functions exist.** -/
theorem exists_isSide (o : ManifoldOrientation (𝓡 2) F) (hp : IsCoveringMap p)
    (L : Line p) : ∃ σ, IsSide p L.lift σ := by
  obtain ⟨a, A, g, hproj, -⟩ := L
  obtain ⟨e, he, hcore⟩ := exists_annularBand o a
  have hea : (he.parallel 0).range = a.range := congrArg range (funext hcore)
  obtain ⟨W, hWp, hWset, hheight⟩ := exists_twoSidedFamily hp he
  subst hWp
  obtain ⟨D, -, hD0⟩ := TwoSidedFamily.exists_wall (F := W) (i := ()) (y := A 0)
    (by rw [hWset, hea, hproj]; exact mem_range_self _)
  have hD : D.1.2 = range A := by
    rw [D.eq_connectedComponentIn hD0, hWset, hea,
      a.component_eq_range W.isCoveringMap A.continuous hproj]
  set σ : E → Bool := W.configuration.side D with hσ
  have hoff : ∀ y ∈ range A, σ y = false := fun y hy => by
    show decide (0 < D.sideFun y) = false
    rw [(D.sideFun_eq_zero y).2 (hD ▸ hy), decide_eq_false_iff_not]
    exact lt_irrefl 0
  have hconst : ∀ {S : Set E}, IsPreconnected S → Disjoint S (range A) →
      ∀ {u v}, u ∈ S → v ∈ S → σ u = σ v := fun {S} hS hdis {u v} hu hv =>
    decide_eq_decide.2 (TwoSidedLift.pos_iff_of_isPreconnected (map_continuous D.sideFun) hS
      (fun z hz e => disjoint_left.1 hdis hz (hD ▸ (D.sideFun_eq_zero z).1 e)) hu hv)
  -- the lifted band shows that there are two sides
  obtain ⟨B, ⟨hB0, hB⟩, -⟩ := W.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨e, he.contMDiff.continuous⟩ ((0 : ℝ), (0 : ℝ)) (A 0)
    (by rw [hproj]; exact (hcore 0).symm)
  have hBp : ∀ q, W.proj (B q) = e q := congrFun hB
  have hBA : ∀ t, B (t, 0) = A t := congrFun (W.isCoveringMap.eq_of_comp_eq
    (g₁ := fun t : ℝ => B (t, (0 : ℝ))) (g₂ := A) (by fun_prop) A.continuous
    (funext fun t => by
      show W.proj (B (t, 0)) = W.proj (A t)
      rw [hBp, hproj]
      exact hcore t) 0 hB0)
  have hcomp : IsLocalHomeomorph (W.proj ∘ B) := by
    rw [show W.proj ∘ B = e from funext hBp]
    exact he.isLocalDiffeomorph.isLocalHomeomorph
  have hBopen : IsOpenMap B :=
    (IsLocalHomeomorph.of_comp hcomp W.isCoveringMap.isLocalHomeomorph B.continuous).isOpenMap
  have hBoff : ∀ q : ℝ × ℝ, B q ∈ range A → q.2 = 0 := by
    rintro q ⟨t, ht⟩
    refine ((he.injective_mod (t, 0) q ?_).1).symm
    rw [← hBp q, ← ht, hproj]
    exact hcore t
  have hsign : ∀ t : ℝ, ∀ᶠ y in 𝓝 (0 : ℝ), σ (B (t, y)) = decide (0 < y) := by
    intro t
    have hmem : B (t, 0) ∈ D.1.2 := by rw [hD, hBA]; exact mem_range_self t
    have h1 := (show ContinuousAt (fun y : ℝ => B (t, y)) 0 by fun_prop).eventually
      (D.eventually_sign_sideFun hmem)
    filter_upwards [h1, eventually_abs_sub_lt (0 : ℝ) one_pos] with y hy hy1
    rw [hBp, show W.collar D.1.1 = W.collar () from rfl,
      hheight (t, y) (by simpa using hy1)] at hy
    exact decide_eq_decide.2 (by rw [← sign_eq_one_iff, hy, sign_eq_one_iff])
  have hhalf : ∀ q : ℝ × ℝ, q.2 ≠ 0 → |q.2| < 1 → σ (B q) = decide (0 < q.2) ∧
      JoinedIn (range A)ᶜ (B q) (B (0, if 0 < q.2 then 1 / 2 else -(1 / 2))) := by
    intro q hq hq1
    rw [abs_lt] at hq1
    obtain ⟨I, hI, hI0, hqI, hmid, hlim⟩ := exists_half_interval hq hq1
    have hdis : Disjoint (B '' (univ ×ˢ I)) (range A) := disjoint_left.2 fun _ ⟨r, hr, er⟩ hz =>
      hI0 (hBoff r (er ▸ hz) ▸ hr.2)
    have hpc : IsPathConnected (B '' (univ ×ˢ I)) :=
      (((convex_univ (𝕜 := ℝ) (E := ℝ)).prod hI).isPathConnected ⟨q, mem_univ _, hqI⟩).image
        B.continuous
    refine ⟨?_, (hpc.joinedIn (B q) (mem_image_of_mem B ⟨trivial, hqI⟩)
      (B ((0 : ℝ), (if 0 < q.2 then (1 / 2 : ℝ) else -(1 / 2))))
      (mem_image_of_mem B ⟨trivial, hmid⟩)).mono
        (subset_compl_iff_disjoint_right.2 hdis)⟩
    obtain ⟨y, ⟨hy, hyq⟩, hys⟩ := (hlim.and_eventually (hsign q.1)).exists
    rw [hconst hpc.isConnected.isPreconnected hdis ⟨q, ⟨trivial, hqI⟩, rfl⟩
      ⟨(q.1, y), ⟨trivial, hy⟩, rfl⟩, hys, hyq]
  have hbase : ∀ w, w ∉ range A →
      JoinedIn (range A)ᶜ w (B (0, if σ w then 1 / 2 else -(1 / 2))) := by
    intro w hw
    obtain ⟨γ, t, hγ, ht0, h0, htD, hbefore⟩ := exists_firstHit D (hD ▸ hw) hD0
    obtain ⟨x, hx⟩ := hD ▸ htD
    have hnhds : B '' {q | |q.2| < 1} ∈ 𝓝 (γ t) := by
      rw [← hx, ← hBA]
      exact hBopen.image_mem_nhds ((isOpen_lt (continuous_snd.abs) continuous_const).mem_nhds
        (by simp))
    obtain ⟨s, ⟨q, hq, hqs⟩, hs⟩ := (((hγ.continuousAt.eventually hnhds).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT ht0)).exists
    have hseg : JoinedIn (range A)ᶜ w (γ s) := by
      refine ((((convex_Icc 0 s).isPathConnected ⟨0, left_mem_Icc.2 hs.1.le⟩).image hγ).joinedIn
        _ ⟨0, left_mem_Icc.2 hs.1.le, h0⟩ _ ⟨s, right_mem_Icc.2 hs.1.le, rfl⟩).mono ?_
      rintro _ ⟨r, hr, rfl⟩
      rw [mem_compl_iff, ← hD]
      exact hbefore r ⟨hr.1, hr.2.trans_lt hs.2⟩
    have hq0 : q.2 ≠ 0 := fun e0 => by
      refine hbefore s ⟨hs.1.le, hs.2⟩ ?_
      rw [hD, ← hqs, show q = (q.1, 0) from Prod.ext rfl e0, hBA]
      exact mem_range_self _
    obtain ⟨hσq, hjq⟩ := hhalf q hq0 hq
    have hws : σ w = σ (γ s) := by
      obtain ⟨α, hα⟩ := hseg
      exact hconst (isPreconnected_range α.continuous)
        (disjoint_left.2 fun z ⟨r, hr⟩ => hr ▸ hα r) ⟨0, α.source⟩ ⟨1, α.target⟩
    rw [← hqs, hσq] at hws
    refine hseg.trans ?_
    rw [← hqs]
    simpa [hws] using hjq
  have hjoin : ∀ {u v}, u ∉ range A → v ∉ range A → σ u = σ v → JoinedIn (range A)ᶜ u v :=
    fun {u v} hu hv huv => (hbase u hu).trans (huv ▸ (hbase v hv).symm)
  refine ⟨σ, hoff, hconst, hjoin, ?_, keep_of_band W.isCoveringMap he a hproj hBp hBA hoff hconst
    (fun q hq hq1 => (hhalf q hq hq1).1) hbase, fun h hh u v => ?_⟩
  · exact fun {a' c} ha' hac {γ} hγ {x t z} hxt htz htA honly =>
      flip_of_joinedIn o W.isCoveringMap hjoin ha' hac hγ hxt htz htA honly
  · exact TwoSidedFamily.finite_setOf_side_ne h D hD0 (fun j hj => hD.symm ▸ hh j hj) u v

end NormalSurfaces.Conjugacy

end
