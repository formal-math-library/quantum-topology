import Canon.Lemmas.Manifold.SquareFamilies
import Canon.Lemmas.MarkedSurface.HalfPlaneOvalArcs
import Canon.Skein.GeneralizedMarkedSurfaceCompatibleArcs
import Canon.Skein.GeneralizedMarkedSurfaceEssentialArc.Sanity

/-!
# Tests for `Skein.PointedSurface.AreCompatibleArcs`

* Properties: compatible curves are arcs; the relation is symmetric; two arcs which meet only
  at ends of both are compatible; the condition on the two curves which the isotopies reach
  says that these curves, without their ends, are disjoint, and also that they meet only at
  ends of both; the relation only depends on the isotopy classes of the two arcs: an isotopy of
  arcs applied to one of them does not change it.
* Examples in the closed half-plane with the four marked points of heights `-3`, `-1 / 2`,
  `1 / 3`, `2` on the boundary line. The half circles between two of these points which are not
  neighbours are arcs, and each of them is compatible with itself: the half oval of twice the
  width with the same ends is isotopic to it and meets it only at the ends. The half circles
  from `-3` to `1 / 3` and from `-3` to `2` are compatible: they meet only at their first end.
* Non-example there: the half circle from `-3` to `1 / 3` and the half circle from `-1 / 2` to
  `2` are arcs which are not compatible. The ends do not move during an isotopy of arcs, and
  two curves of the half-plane whose ends are linked on the boundary line meet.
* Example with a puncture: in the closed half-plane with the marked points `(0, 0)` and
  `(2, 0)`, the segment from `(0, 0)` to the puncture `(2, 0)` is compatible with itself,
  although every curve isotopic to it ends at `(2, 0)`, which is not on the boundary.
* Non-example: a curve which is not an arc is compatible with nothing.
-/

namespace Skein.PointedSurface.CompatibleArcsSanity

open Manifold Set Topology
open scoped Manifold ContDiff

section Properties

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {S : PointedSurface F} {γ₁ γ₂ : Icc (0 : ℝ) 1 → F}

/-- Compatible curves are arcs. -/
theorem isEssentialArc_of_areCompatibleArcs (h : S.AreCompatibleArcs γ₁ γ₂) :
    S.IsEssentialArc γ₁ ∧ S.IsEssentialArc γ₂ := by
  obtain ⟨h₁, h₂, -, -, a₁, a₂, e₁, e₂, -⟩ := h
  exact ⟨(funext e₁ : (fun t => h₁ (0, t)) = γ₁) ▸ a₁ 0,
    (funext e₂ : (fun t => h₂ (0, t)) = γ₂) ▸ a₂ 0⟩

/-- Compatibility is symmetric. -/
theorem areCompatibleArcs_symm (h : S.AreCompatibleArcs γ₁ γ₂) : S.AreCompatibleArcs γ₂ γ₁ := by
  obtain ⟨h₁, h₂, c₁, c₂, a₁, a₂, e₁, e₂, hm⟩ := h
  refine ⟨h₂, h₁, c₂, c₁, a₂, a₁, e₂, e₁, fun t t' htt' => ?_⟩
  rcases hm t' t htt'.symm with hb | ⟨hb, hb'⟩
  · exact Or.inl (htt' ▸ hb)
  · exact Or.inr ⟨hb', hb⟩

/-- Compatibility does not depend on the order of the two arcs. -/
theorem areCompatibleArcs_comm : S.AreCompatibleArcs γ₁ γ₂ ↔ S.AreCompatibleArcs γ₂ γ₁ :=
  ⟨areCompatibleArcs_symm, areCompatibleArcs_symm⟩

/-- **Arcs which meet only at ends.** Two arcs which have no common point except for points
which are ends of both are compatible: no isotopy is needed. -/
theorem areCompatibleArcs_of_forall_mem_boundary (h₁ : S.IsEssentialArc γ₁)
    (h₂ : S.IsEssentialArc γ₂)
    (hm : ∀ t t', γ₁ t = γ₂ t' → t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ∧
      t' ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) : S.AreCompatibleArcs γ₁ γ₂ :=
  ⟨fun p => γ₁ p.2, fun p => γ₂ p.2, h₁.1.1.2.1.comp contMDiff_snd,
    h₂.1.1.2.1.comp contMDiff_snd, fun _ => h₁, fun _ => h₂, fun _ => rfl, fun _ => rfl,
    fun t t' h => Or.inr (hm t t' h)⟩

/-- For two arcs `c` and `d`, the three ways of saying that they do not meet in the interior of
the surface, apart from common ends, agree: every common point is on the boundary of the surface
or an end of both; every common point is an end of both; the two curves without their ends are
disjoint. -/
theorem meet_conditions {c d : Icc (0 : ℝ) 1 → F} (hc : S.IsEssentialArc c)
    (hd : S.IsEssentialArc d) :
    ((∀ t t', c t = d t' → c t ∈ (𝓡∂ 2).boundary F ∨
        t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ∧ t' ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ↔
      ∀ t t', c t = d t' → t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ∧
        t' ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ∧
    ((∀ t t', c t = d t' → t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ∧
        t' ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ↔
      Disjoint (c '' (𝓡∂ 1).interior (Icc (0 : ℝ) 1)) (d '' (𝓡∂ 1).interior (Icc (0 : ℝ) 1))) := by
  have bd : ∀ {α : Icc (0 : ℝ) 1 → F}, S.IsEssentialArc α → ∀ t,
      α t ∈ (𝓡∂ 2).boundary F → t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := fun hα t ht => by
    rw [mem_boundary_Icc_iff]
    rcases EssentialArcSanity.eq_zero_or_eq_one_of_isEssentialArc hα (Or.inr ht) with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  have mk : ∀ {α : Icc (0 : ℝ) 1 → F}, S.IsEssentialArc α → ∀ t,
      α t ∈ S.marked ↔ t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := fun hα t =>
    ⟨fun ht => by
      by_contra hb
      rw [← (𝓡∂ 1).compl_interior, mem_compl_iff, not_not] at hb
      exact hα.1.1.2.2.2.2.1 t hb ht, hα.1.1.2.2.2.2.2 t⟩
  refine ⟨⟨fun h t t' htt' => ?_, fun h t t' htt' => Or.inr (h t t' htt')⟩,
    ⟨fun h => ?_, fun h t t' htt' => ?_⟩⟩
  · rcases h t t' htt' with hb | hb
    · exact ⟨bd hc t hb, bd hd t' (htt' ▸ hb)⟩
    · exact hb
  · rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', htt'⟩
    exact (𝓡∂ 1).disjoint_interior_boundary.le_bot ⟨ht, (h t t' htt'.symm).1⟩
  · have key : t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ↔ t' ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
      rw [← mk hc, ← mk hd, htt']
    by_contra hcon
    have ht : t ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1) := by
      rw [← (𝓡∂ 1).compl_boundary]
      exact fun hb => hcon ⟨hb, key.1 hb⟩
    have ht' : t' ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1) := by
      rw [← (𝓡∂ 1).compl_boundary]
      exact fun hb => hcon ⟨key.2 hb, hb⟩
    exact Set.disjoint_left.1 h (mem_image_of_mem c ht) ⟨t', ht', htt'.symm⟩

/-- **The source's wording.** Two curves are compatible exactly when isotopies of arcs move them
to two curves which, without their ends, are disjoint. -/
theorem areCompatibleArcs_iff_disjoint :
    S.AreCompatibleArcs γ₁ γ₂ ↔ ∃ h₁ h₂ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → F,
      ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ h₁ ∧
      ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ h₂ ∧
      (∀ s, S.IsEssentialArc fun t => h₁ (s, t)) ∧ (∀ s, S.IsEssentialArc fun t => h₂ (s, t)) ∧
      (∀ t, h₁ (0, t) = γ₁ t) ∧ (∀ t, h₂ (0, t) = γ₂ t) ∧
      Disjoint ((fun t => h₁ (1, t)) '' (𝓡∂ 1).interior (Icc (0 : ℝ) 1))
        ((fun t => h₂ (1, t)) '' (𝓡∂ 1).interior (Icc (0 : ℝ) 1)) := by
  constructor
  · rintro ⟨h₁, h₂, c₁, c₂, a₁, a₂, e₁, e₂, hm⟩
    have h := meet_conditions (a₁ 1) (a₂ 1)
    exact ⟨h₁, h₂, c₁, c₂, a₁, a₂, e₁, e₂, h.2.1 (h.1.1 hm)⟩
  · rintro ⟨h₁, h₂, c₁, c₂, a₁, a₂, e₁, e₂, hm⟩
    have h := meet_conditions (a₁ 1) (a₂ 1)
    exact ⟨h₁, h₂, c₁, c₂, a₁, a₂, e₁, e₂, h.1.2 (h.2.2 hm)⟩

/-- **A curve which is not an arc** is compatible with no curve. -/
theorem not_areCompatibleArcs_of_not_isEssentialArc (h : ¬ S.IsEssentialArc γ₁) :
    ¬ S.AreCompatibleArcs γ₁ γ₂ ∧ ¬ S.AreCompatibleArcs γ₂ γ₁ :=
  ⟨fun hc => h (isEssentialArc_of_areCompatibleArcs hc).1,
    fun hc => h (isEssentialArc_of_areCompatibleArcs hc).2⟩

/-- **Compatibility only depends on the isotopy class of the first arc.** If an isotopy of arcs
moves `γ₁` to `γ₁'`, then `γ₁` is compatible with `γ₂` exactly when `γ₁'` is: isotopies of arcs
can be run backwards and one after the other. -/
theorem areCompatibleArcs_congr_left {γ₁' : Icc (0 : ℝ) 1 → F}
    {g : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → F} (hg : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ g)
    (ha : ∀ s, S.IsEssentialArc fun t => g (s, t)) (h0 : ∀ t, g (0, t) = γ₁ t)
    (h1 : ∀ t, g (1, t) = γ₁' t) : S.AreCompatibleArcs γ₁ γ₂ ↔ S.AreCompatibleArcs γ₁' γ₂ := by
  -- an isotopy of arcs `k` from `α'` to `α`, followed by the isotopy which starts at `α`
  have key : ∀ {α α' : Icc (0 : ℝ) 1 → F} {k : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → F},
      ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ k → (∀ s, S.IsEssentialArc fun t => k (s, t)) →
      (∀ t, k (0, t) = α' t) → (∀ t, k (1, t) = α t) → S.AreCompatibleArcs α γ₂ →
      S.AreCompatibleArcs α' γ₂ := by
    rintro α α' k hk hka k0 k1 ⟨h₁, h₂, c₁, c₂, a₁, a₂, e₁, e₂, hm⟩
    obtain ⟨G, hG, G0, G1, Gs⟩ :=
      exists_contMDiff_concat hk c₁ (fun t => (k1 t).trans (e₁ t).symm)
    refine ⟨G, h₂, hG, c₂, fun s => ?_, a₂, fun t => (G0 t).trans (k0 t), e₂,
      fun t t' htt' => ?_⟩
    · rcases Gs s with ⟨s', hs'⟩ | ⟨s', hs'⟩
      · rw [show (fun t => G (s, t)) = fun t => k (s', t) from funext hs']
        exact hka s'
      · rw [show (fun t => G (s, t)) = fun t => h₁ (s', t) from funext hs']
        exact a₁ s'
    · rw [G1] at htt' ⊢
      exact hm t t' htt'
  obtain ⟨G, hG, G0, G1, Gs⟩ := exists_contMDiff_reverse hg
  refine ⟨key hG (fun s => ?_) (fun t => (G0 t).trans (h1 t)) (fun t => (G1 t).trans (h0 t)),
    key hg ha h0 h1⟩
  obtain ⟨s', hs'⟩ := Gs s
  rw [show (fun t => G (s, t)) = fun t => g (s', t) from funext hs']
  exact ha s'

/-- **Compatibility only depends on the isotopy class of the second arc.** If an isotopy of arcs
moves `γ₂` to `γ₂'`, then `γ₁` is compatible with `γ₂` exactly when it is compatible with
`γ₂'`. -/
theorem areCompatibleArcs_congr_right {γ₂' : Icc (0 : ℝ) 1 → F}
    {g : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → F} (hg : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ g)
    (ha : ∀ s, S.IsEssentialArc fun t => g (s, t)) (h0 : ∀ t, g (0, t) = γ₂ t)
    (h1 : ∀ t, g (1, t) = γ₂' t) : S.AreCompatibleArcs γ₁ γ₂ ↔ S.AreCompatibleArcs γ₁ γ₂' := by
  rw [areCompatibleArcs_comm, areCompatibleArcs_congr_left hg ha h0 h1, areCompatibleArcs_comm]

end Properties

section HalfPlane

open Manifold.HalfPlane PLinkSanity

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

variable {S : PointedSurface (EuclideanHalfSpace 2)}

/-- In the closed half-plane, no boundary arc runs from the point of height `u` to the point of
height `v` of the boundary line when a marked point of the boundary line has its height strictly
between `u` and `v`: an arc of the boundary line between the two points passes through it. -/
theorem not_isBoundaryArc_of_linePoint_mem {α : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2}
    {u c v : ℝ} (huc : u < c) (hcv : c < v) (hc : linePoint c ∈ S.marked)
    (h0 : α 0 = linePoint u) (h1 : α 1 = linePoint v) : ¬ S.IsBoundaryArc α := fun h => by
  obtain ⟨β, hβ, hb, e0, e1⟩ := BoundaryArcSanity.exists_isPLink_of_isBoundaryArc h
  have hf : Continuous fun t : Icc (0 : ℝ) 1 => (β t).val 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp hβ.2.1.continuous)
  have hf0 : (β 0).val 1 = u := by rw [e0, h0, val_linePoint_one]
  have hf1 : (β 1).val 1 = v := by rw [e1, h1, val_linePoint_one]
  obtain ⟨t, ht⟩ : c ∈ range fun t : Icc (0 : ℝ) 1 => (β t).val 1 :=
    intermediate_value_univ 0 1 hf
      ⟨by change (β 0).val 1 ≤ c; rw [hf0]; exact huc.le,
        by change c ≤ (β 1).val 1; rw [hf1]; exact hcv.le⟩
  have ht' : (β t).val 1 = c := ht
  have ht0 : (0 : ℝ) < t := by
    refine lt_of_le_of_ne t.2.1 fun h2 => ?_
    rw [show t = 0 from Subtype.ext h2.symm, hf0] at ht'
    exact huc.ne ht'
  have ht1 : (t : ℝ) < 1 := by
    refine lt_of_le_of_ne t.2.2 fun h2 => ?_
    rw [show t = 1 from Subtype.ext h2, hf1] at ht'
    exact hcv.ne ht'.symm
  have hβc : β t = linePoint c := by rw [eq_linePoint_of_mem_boundary (hb t), ht']
  exact hβ.2.2.2.2.1 t ((mem_interior_Icc_iff t).2 ⟨ht0, ht1⟩) (hβc ▸ hc)

/-- **Half ovals are arcs.** In the closed half-plane with marked points on the boundary line
only, a half oval between two marked points is an arc as soon as a further marked point lies on
the boundary line between its two ends: the digon which it cuts out is then not unpunctured. -/
theorem isEssentialArc_ovalArc (hS : S.IsMarkedOnBoundary) {a m r c : ℝ} (ha : 0 < a) (hr : 0 < r)
    (h0 : linePoint (m - r) ∈ S.marked) (h1 : linePoint (m + r) ∈ S.marked)
    (hc : linePoint c ∈ S.marked) (hc0 : m - r < c) (hc1 : c < m + r) :
    S.IsEssentialArc (ovalArc a m r ha.le) := by
  refine EssentialArcSanity.isEssentialArc_of_ne ?_ ?_ (fun t ht => ?_)
    (not_isBoundaryArc_of_linePoint_mem hc0 hc1 hc (ovalArc_zero a m r ha.le)
      (ovalArc_one a m r ha.le))
  · rw [isPLink_iff_injOn]
    refine ⟨by simp, contMDiff_ovalArc a m r ha.le, injective_mfderiv_ovalArc ha hr m,
      (injective_ovalArc ha.le hr m).injOn, fun t ht hm => ?_, fun t ht => ?_⟩
    · obtain ⟨h0', h1'⟩ := (mem_interior_Icc_iff t).1 ht
      exact ovalArc_notMem_boundary ha m r t h0' h1' (hS _ hm)
    · rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
      · rw [show t = 0 from Subtype.ext ht, ovalArc_zero]
        exact h0
      · rw [show t = 1 from Subtype.ext ht, ovalArc_one]
        exact h1
  · rw [ovalArc_zero, ovalArc_one]
    intro h
    have := linePoint_injective h
    linarith
  · obtain ⟨h0', h1'⟩ := (mem_interior_Icc_iff t).1 ht
    exact ovalArc_notMem_boundary ha m r t h0' h1'

/-- **Every half oval which is an arc is compatible with itself.** In the setting of
`isEssentialArc_ovalArc`, the half ovals with the same ends whose widths grow from `a` to `2 a`
form an isotopy of arcs, and the half oval of width `2 a` meets the one of width `a` only at the
two ends. -/
theorem areCompatibleArcs_ovalArc_self (hS : S.IsMarkedOnBoundary) {a m r c : ℝ} (ha : 0 < a)
    (hr : 0 < r) (h0 : linePoint (m - r) ∈ S.marked) (h1 : linePoint (m + r) ∈ S.marked)
    (hc : linePoint c ∈ S.marked) (hc0 : m - r < c) (hc1 : c < m + r) :
    S.AreCompatibleArcs (ovalArc a m r ha.le) (ovalArc a m r ha.le) := by
  have haa : 0 ≤ a + a := by linarith
  refine ⟨fun p => ovalArc a m r ha.le p.2, ovalFamily a a m r ha.le haa,
    (contMDiff_ovalArc a m r ha.le).comp contMDiff_snd, contMDiff_ovalFamily a a m r ha.le haa,
    fun _ => isEssentialArc_ovalArc hS ha hr h0 h1 hc hc0 hc1,
    fun s => isEssentialArc_ovalArc hS (a := a + a * s) (by nlinarith [s.2.1]) hr h0 h1 hc hc0 hc1,
    fun _ => rfl, ovalFamily_zero a a m r ha.le haa, fun t t' h => ?_⟩
  rw [ovalFamily_one] at h
  obtain ⟨htt, hend⟩ := ovalArc_eq_ovalArc_width ha.le haa (by linarith) hr h
  exact Or.inr ⟨(mem_boundary_Icc_iff t).2 hend, htt ▸ (mem_boundary_Icc_iff t).2 hend⟩

variable (S)

/-- When the marked points are the four points `Manifold.HalfPlane.linkedPoints` of the boundary
line, the surface is a marked surface. -/
theorem isMarkedSurface_of_marked_eq (h : (S.marked : Set (EuclideanHalfSpace 2)) = linkedPoints) :
    S.IsMarkedOnBoundary := fun p hp => by
  rcases (mem_marked_iff h p).1 hp with rfl | rfl | rfl | hp
  · exact linePoint_mem_boundary _
  · exact linePoint_mem_boundary _
  · exact linePoint_mem_boundary _
  · rw [mem_singleton_iff.1 hp]
    exact linePoint_mem_boundary _

/-- **Examples of arcs.** In the closed half-plane with the four marked points of heights `-3`,
`-1 / 2`, `1 / 3`, `2` on the boundary line, the half circles from `-3` to `1 / 3`, from
`-1 / 2` to `2` and from `-3` to `2` are arcs. -/
theorem isEssentialArc_lowArc_highArc_wideArc
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = linkedPoints) :
    S.IsEssentialArc lowArc ∧ S.IsEssentialArc highArc ∧ S.IsEssentialArc wideArc := by
  have hS := isMarkedSurface_of_marked_eq S h
  have m1 : linePoint (-3) ∈ S.marked := (mem_marked_iff h _).2 (by simp [linkedPoints])
  have m2 : linePoint (-1 / 2) ∈ S.marked := (mem_marked_iff h _).2 (by simp [linkedPoints])
  have m3 : linePoint (1 / 3) ∈ S.marked := (mem_marked_iff h _).2 (by simp [linkedPoints])
  have m4 : linePoint 2 ∈ S.marked := (mem_marked_iff h _).2 (by simp [linkedPoints])
  refine ⟨isEssentialArc_ovalArc hS (by norm_num) (by norm_num) ?_ ?_ m2 (by norm_num)
      (by norm_num),
    isEssentialArc_ovalArc hS (by norm_num) (by norm_num) ?_ ?_ m3 (by norm_num) (by norm_num),
    isEssentialArc_ovalArc hS (by norm_num) (by norm_num) ?_ ?_ m2 (by norm_num)
      (by norm_num)⟩
  · convert m1 using 2; norm_num
  · convert m3 using 2; norm_num
  · convert m2 using 2; norm_num
  · convert m4 using 2; norm_num
  · convert m1 using 2; norm_num
  · convert m4 using 2; norm_num

/-- **Example: every arc is compatible with itself.** In the closed half-plane with the four
marked points of heights `-3`, `-1 / 2`, `1 / 3`, `2`, the half circle from `-3` to `1 / 3` is
compatible with itself, although it meets itself everywhere: it is isotopic to the half oval of
twice the width, which it meets only at the two ends. -/
theorem areCompatibleArcs_lowArc_self
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = linkedPoints) :
    S.AreCompatibleArcs lowArc lowArc := by
  have hS := isMarkedSurface_of_marked_eq S h
  have m1 : linePoint (-3) ∈ S.marked := (mem_marked_iff h _).2 (by simp [linkedPoints])
  have m2 : linePoint (-1 / 2) ∈ S.marked := (mem_marked_iff h _).2 (by simp [linkedPoints])
  have m3 : linePoint (1 / 3) ∈ S.marked := (mem_marked_iff h _).2 (by simp [linkedPoints])
  refine areCompatibleArcs_ovalArc_self hS (by norm_num) (by norm_num) ?_ ?_ m2 (by norm_num)
    (by norm_num)
  · convert m1 using 2; norm_num
  · convert m3 using 2; norm_num

/-- **Example: two different arcs with a common end.** In the closed half-plane with the four
marked points of heights `-3`, `-1 / 2`, `1 / 3`, `2`, the half circles from `-3` to `1 / 3` and
from `-3` to `2` are compatible: they meet only at their common first end. -/
theorem areCompatibleArcs_lowArc_wideArc
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = linkedPoints) :
    S.AreCompatibleArcs lowArc wideArc := by
  obtain ⟨hl, -, hw⟩ := isEssentialArc_lowArc_highArc_wideArc S h
  refine areCompatibleArcs_of_forall_mem_boundary hl hw fun t t' htt' => ?_
  obtain ⟨ht, ht'⟩ := ovalArc_eq_ovalArc_circle (by norm_num) (by norm_num) (by norm_num) htt'
  exact ⟨(mem_boundary_Icc_iff t).2 (Or.inl ht), (mem_boundary_Icc_iff t').2 (Or.inl ht')⟩

/-- **Non-example: two arcs which cross.** In the closed half-plane with the four marked points
of heights `-3`, `-1 / 2`, `1 / 3`, `2`, the half circle from `-3` to `1 / 3` and the half circle
from `-1 / 2` to `2` are arcs which are not compatible: the ends of an arc do not move during an
isotopy, and two curves of the half-plane whose ends are linked in this way on the boundary line
meet, at a point which is an end of neither. -/
theorem not_areCompatibleArcs_lowArc_highArc
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = linkedPoints) :
    S.IsEssentialArc lowArc ∧ S.IsEssentialArc highArc ∧ ¬ S.AreCompatibleArcs lowArc highArc := by
  obtain ⟨hl, hh, -⟩ := isEssentialArc_lowArc_highArc_wideArc S h
  refine ⟨hl, hh, ?_⟩
  rintro ⟨h₁, h₂, c₁, c₂, a₁, a₂, e₁, e₂, hm⟩
  -- the ends of the two curves reached are the ends of the two half circles
  obtain ⟨k0, k1⟩ := BoundaryArcSanity.apply_zero_eq_and_apply_one_eq c₁.continuous
    (fun s => (a₁ s).1.1) 1 0
  obtain ⟨l0, l1⟩ := BoundaryArcSanity.apply_zero_eq_and_apply_one_eq c₂.continuous
    (fun s => (a₂ s).1.1) 1 0
  have hl0 : h₁ (1, 0) = linePoint (-3) := by
    rw [k0, e₁, lowArc, ovalArc_zero]
    norm_num
  have hl1 : h₁ (1, 1) = linePoint (1 / 3) := by
    rw [k1, e₁, lowArc, ovalArc_one]
    norm_num
  have hh0 : h₂ (1, 0) = linePoint (-1 / 2) := by
    rw [l0, e₂, highArc, ovalArc_zero]
    norm_num
  have hh1 : h₂ (1, 1) = linePoint 2 := by
    rw [l1, e₂, highArc, ovalArc_one]
    norm_num
  -- the two curves meet
  obtain ⟨s, t, hst⟩ : ∃ s t, h₂ (1, s) = h₁ (1, t) :=
    exists_eq_of_linked (c := fun t => h₂ (1, t)) (d := fun t => h₁ (1, t))
      (c₂.continuous.comp (Continuous.prodMk continuous_const continuous_id))
      (c₁.continuous.comp (Continuous.prodMk continuous_const continuous_id)) hh0 hh1 hl0 hl1
  -- and the common point is an end of both
  obtain ⟨hb, hb'⟩ := ((meet_conditions (a₁ 1) (a₂ 1)).1.1 hm) t s hst.symm
  have key : ∀ y ∈ ({-3, 1 / 3} : Set ℝ), ∀ y' ∈ ({-1 / 2, 2} : Set ℝ),
      linePoint y ≠ linePoint y' := by
    intro y hy y' hy' hyy'
    have := linePoint_injective hyy'
    rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> norm_num at this
  rcases (mem_boundary_Icc_iff t).1 hb with ht | ht <;>
    rcases (mem_boundary_Icc_iff s).1 hb' with hs | hs
  · rw [show t = 0 from Subtype.ext ht, show s = 0 from Subtype.ext hs, hl0, hh0] at hst
    exact key _ (by simp) _ (by simp) hst.symm
  · rw [show t = 0 from Subtype.ext ht, show s = 1 from Subtype.ext hs, hl0, hh1] at hst
    exact key _ (by simp) _ (by simp) hst.symm
  · rw [show t = 1 from Subtype.ext ht, show s = 0 from Subtype.ext hs, hl1, hh0] at hst
    exact key _ (by simp) _ (by simp) hst.symm
  · rw [show t = 1 from Subtype.ext ht, show s = 1 from Subtype.ext hs, hl1, hh1] at hst
    exact key _ (by simp) _ (by simp) hst.symm

/-- In the closed half-plane with the marked points `(0, 0)` and `(2, 0)`, every curve
`t ↦ (2 t, b t (1 - t))` from `(0, 0)` to the puncture `(2, 0)` is an arc. -/
theorem isEssentialArc_spokeArc
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {origin, spokeTip}) (b : ℝ) :
    S.IsEssentialArc (spokeArc b) := by
  refine EssentialArcSanity.isEssentialArc_of_notMem_boundary ?_ ?_ (fun t ht => ?_) (Or.inr ?_)
  · rw [isPLink_iff_injOn]
    refine ⟨by simp, contMDiff_spokeArc b, injective_mfderiv_spokeArc b,
      (injective_spokeArc b).injOn, fun t ht hm => ?_, fun t ht => ?_⟩
    · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
      rcases (mem_marked_iff h _).1 hm with h2 | h2
      · rw [← spokeArc_zero b] at h2
        exact h0.ne' (congrArg Subtype.val (injective_spokeArc b h2))
      · rw [mem_singleton_iff, ← spokeArc_one b] at h2
        exact h1.ne (congrArg Subtype.val (injective_spokeArc b h2))
    · rw [mem_marked_iff h]
      rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
      · rw [show t = 0 from Subtype.ext ht, spokeArc_zero]
        exact mem_insert _ _
      · rw [show t = 1 from Subtype.ext ht, spokeArc_one]
        exact mem_insert_of_mem _ rfl
  · rw [spokeArc_zero, spokeArc_one]
    exact origin_ne_spokeTip
  · exact spokeArc_notMem_boundary b t ((mem_interior_Icc_iff t).1 ht).1
  · rw [spokeArc_one]
    exact spokeTip_notMem_boundary

/-- **Example: an arc to a puncture.** In the closed half-plane with the marked points `(0, 0)`
and `(2, 0)`, the segment from `(0, 0)` to the puncture `(2, 0)` is compatible with itself: it is
isotopic to the curve `t ↦ (2 t, t (1 - t))`, which it meets only at the two ends. Every curve
isotopic to the segment ends at `(2, 0)`, a point which is not on the boundary: ends which the
two curves share are allowed in the interior of the surface as well. -/
theorem areCompatibleArcs_spokeArc_self
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {origin, spokeTip}) :
    S.AreCompatibleArcs (spokeArc 0) (spokeArc 0) := by
  refine ⟨fun p => spokeArc 0 p.2, spokeFamily, (contMDiff_spokeArc 0).comp contMDiff_snd,
    contMDiff_spokeFamily, fun _ => isEssentialArc_spokeArc S h 0,
    fun s => isEssentialArc_spokeArc S h s, fun _ => rfl, fun t => ?_, fun t t' htt' => ?_⟩
  · change spokeArc ((0 : Icc (0 : ℝ) 1) : ℝ) t = spokeArc 0 t
    rw [Icc.coe_zero]
  · have h2 : spokeArc 0 t = spokeArc 1 t' := by
      refine Eq.trans htt' ?_
      change spokeArc ((1 : Icc (0 : ℝ) 1) : ℝ) t' = spokeArc 1 t'
      rw [Icc.coe_one]
    obtain ⟨htt, hend⟩ := spokeArc_eq_spokeArc zero_ne_one h2
    exact Or.inr ⟨(mem_boundary_Icc_iff t).2 hend, htt ▸ (mem_boundary_Icc_iff t).2 hend⟩

/-- **Non-example: a curve in the boundary.** The segment of the boundary line from `(0, -1)` to
`(0, 1)` is not an arc, so it is compatible with no curve, whatever the marked points are. -/
theorem not_areCompatibleArcs_boundarySegment (γ : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2) :
    ¬ S.AreCompatibleArcs boundarySegment γ ∧ ¬ S.AreCompatibleArcs γ boundarySegment :=
  not_areCompatibleArcs_of_not_isEssentialArc
    (EssentialArcSanity.not_isEssentialArc_boundarySegment S)

end HalfPlane

end Skein.PointedSurface.CompatibleArcsSanity
