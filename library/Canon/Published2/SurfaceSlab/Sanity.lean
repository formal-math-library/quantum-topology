import Canon.Lemmas.RibbonGraph.Surface.EndCollar
import Canon.Lemmas.RibbonGraph.Surface.FigureEq
import Canon.Lemmas.RibbonGraph.Surface.LevelStack
import Canon.Lemmas.RibbonGraph.Surface.Verticals
import Canon.Published2.SurfaceSlab

/-!
# Tests of slabs of ribbon graphs

The slab between the heights `0` and `1` is the whole ribbon graph, the two halves of a stack are
the ribbon graphs that are stacked, slabs of vertical ribbons are vertical ribbons, and a plane that
cuts a coupon bounds no slab.
-/

namespace Published2.SurfaceSlab.Sanity

open CategoryTheory Set TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B D A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- All parts of a ribbon graph lie at heights from `0` to `1`. -/
theorem inside_Icc (S : SurfaceDiagram U A B) :
    S.figure.inside {q | q.2 ∈ Icc (0 : ℝ) 1} = S.figure := by
  refine Prod.ext ?_ ?_
  · ext z
    exact ⟨fun h => h.1, fun h =>
      ⟨h, S.snd_mem_Icc_of_mem_support (S.fst_mem_support_of_mem_figure h)⟩⟩
  · ext w
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
    exact ⟨_, ⟨⟨(0, 0), h0⟩, rfl⟩,
      S.snd_mem_Icc_of_mem_support (S.apply_mem_support_of_mem_figure h _)⟩

/-- The slab between the heights `0` and `1` is the whole ribbon graph. -/
theorem isSlab_zero_one_iff (S : SurfaceDiagram U A B) (E : SurfaceDiagram U A' B') :
    IsSlab S 0 1 E ↔ E.figure = S.figure := by
  have h : (fun q : M × ℝ => (q.1, (q.2 - 0) / (1 - 0))) = fun q => q := by
    ext q <;> simp
  simp only [IsSlab, le_rfl, zero_lt_one, true_and, inside_Icc, h, SurfaceFigure.mapSpace_id]

/-- A slab of vertical ribbons consists of vertical ribbons. -/
theorem isSlab_verticals_iff (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (E : SurfaceDiagram U X X) :
    IsSlab (SurfaceDiagram.verticals X) a b E ↔ E.IsVertical := by
  have hba : 0 < b - a := sub_pos.2 hab
  have h1 : (SurfaceDiagram.verticals X).figure = X.segments (Icc 0 1) :=
    SurfaceDiagram.isVertical_verticals X
  have h2 : (X.segments (Icc 0 1)).inside {q | q.2 ∈ Icc a b} = X.segments (Icc a b) := by
    refine Prod.ext ?_ ?_
    · ext z
      constructor
      · rintro ⟨⟨x, hx, t, -, h⟩, ht⟩
        refine ⟨x, hx, t, ?_, h⟩
        obtain ⟨_, _, _, _, _, rfl⟩ := h
        exact ht
      · rintro ⟨x, hx, t, ht, h⟩
        refine ⟨⟨x, hx, t, ⟨ha.trans ht.1, ht.2.trans hb⟩, h⟩, ?_⟩
        obtain ⟨_, _, _, _, _, rfl⟩ := h
        exact ht
    · exact eq_empty_of_forall_notMem fun w hw => hw.1
  have h3 : (fun t : ℝ => (t - a) / (b - a)) '' Icc a b = Icc 0 1 := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨div_nonneg (sub_nonneg.2 hs.1) hba.le, (div_le_one hba).2 (by linarith [hs.2])⟩
    · intro ht
      refine ⟨a + t * (b - a), ⟨?_, ?_⟩, ?_⟩
      · nlinarith [ht.1]
      · nlinarith [ht.2]
      · field_simp
        ring
  have h4 := X.segments_across_height (φ := fun t => (t - a) / (b - a)) (I := Icc a b)
    (by fun_prop) fun t _ => by
      simp only [deriv_div_const, deriv_sub_const_fun, deriv_id'']
      positivity
  rw [IsSlab, h1, h2, ← SurfaceFigure.across_eq_mapSpace, h4, h3]
  exact ⟨fun h => h.2.2.2, fun h => ⟨ha, hab, hb, h⟩⟩

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- Retracting to one half of the heights halves the vertical components of vectors. -/
theorem spaceMapDeriv_squeeze (top : Bool) (q : M × ℝ) (v : ℝ × ℝ × ℝ) :
    spaceMapDeriv (surfaceSqueeze top) q v = (v.1, v.2.1, 1 / 2 * v.2.2) := by
  have h := spaceMapCLM_height (M := M) (φ := fun t => (level top + t) / 2) (q := q)
    (by fun_prop) v
  rw [spaceMapCLM_apply] at h
  refine h.trans ?_
  simp

/-- The heights of the lower half (`e = true`) or of the upper half (`e = false`). -/
def half (e : Bool) : Set ℝ := if e then Icc 0 (1 / 2) else Icc (1 / 2) 1

theorem mem_half_iff (e : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (level (!e) + t) / 2 ∈ half e ∧ ((level e + t) / 2 ∈ half e ↔ t = level (!e)) := by
  obtain ⟨h0, h1⟩ := ht
  cases e <;> simp only [half, level, Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true, mem_Icc] <;> refine ⟨⟨by linarith, by linarith⟩, fun h => ?_, fun h => ?_⟩
  · linarith [h.1]
  · exact ⟨by linarith, by linarith⟩
  · linarith [h.2]
  · exact ⟨by linarith, by linarith⟩

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- Of two ribbon graphs that are stacked, only the lower one has parts in the lower half, and only
the upper one in the upper half. -/
theorem inside_half {F G : SurfaceFigure M C} (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (e : Bool)
    (hF : ∀ z ∈ F.1, z.1.2 ∈ Icc (0 : ℝ) 1) (hG : ∀ z ∈ G.1, z.1.2 ∈ Icc (0 : ℝ) 1)
    (hF' : ∀ z, z.1.2 = level e → z ∈ X.cylinder.1 → z ∈ F.1)
    (hG' : ∀ z, z.1.2 = level (!e) → z ∈ G.1 → z ∈ X.cylinder.1)
    (hF2 : ∀ w ∈ F.2, ∀ q, (w.1 q).2 ∈ Ioo (0 : ℝ) 1)
    (hG2 : ∀ w ∈ G.2, ∀ q, (w.1 q).2 ∈ Ioo (0 : ℝ) 1) :
    (F.mapSpace (surfaceSqueeze (!e)) ⊔ G.mapSpace (surfaceSqueeze e)).inside
      {q | q.2 ∈ half e} = F.mapSpace (surfaceSqueeze (!e)) := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨h | ⟨z, hz, rfl⟩, hK⟩
      · exact h
      · have ht := ((mem_half_iff e (hG z hz)).2).1 hK
        obtain ⟨a, ha, t, -, x, hx, y, hy, w, rfl⟩ := hG' z ht hz
        obtain rfl : t = level (!e) := ht
        refine ⟨_, hF' ((a.1.proj, level e), _) rfl ⟨a, ha, level e, level_mem_Icc e, x, hx, y, hy,
          w, rfl⟩, ?_⟩
        simp only [spaceMapDeriv_squeeze, surfaceSqueeze, add_comm]
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Or.inl ⟨z, hz, rfl⟩, (mem_half_iff e (hF z hz)).1⟩
  · ext w
    constructor
    · rintro ⟨h | ⟨w, hw, rfl⟩, _, ⟨q, rfl⟩, hK⟩
      · exact h
      · have hq := hG2 w hw q
        have ht := ((mem_half_iff e (Ioo_subset_Icc_self hq)).2).1 hK
        rw [ht] at hq
        cases e <;> simp [level] at hq
    · rintro ⟨w, hw, rfl⟩
      have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
      exact ⟨Or.inl ⟨w, hw, rfl⟩, _, ⟨⟨(0, 0), h0⟩, rfl⟩,
        (mem_half_iff e (Ioo_subset_Icc_self (hF2 w hw _))).1⟩

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- A smooth change of heights is differentiable. -/
theorem mdifferentiableAt_height {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (q : M × ℝ) :
    MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun y : M × ℝ => (y.1, φ y.2)) q :=
  (contMDiff_fst.prodMk (hφ.contMDiff.comp contMDiff_snd)).mdifferentiableAt (by simp)

/-- Stretching a half back to all heights undoes the retraction to this half. -/
theorem mapSpace_squeeze (S : SurfaceDiagram U A B) (top : Bool) (c d : ℝ)
    (h : ∀ t : ℝ, ((level top + t) / 2 - c) / (d - c) = t) :
    (S.figure.mapSpace (surfaceSqueeze top)).mapSpace (fun q => (q.1, (q.2 - c) / (d - c))) =
      S.figure := by
  rw [SurfaceFigure.mapSpace_comp]
  · convert S.figure.mapSpace_id using 2
    ext q
    · rfl
    · exact h q.2
  · exact fun z _ => mdifferentiableAt_height (φ := fun t => (t - c) / (d - c)) (by fun_prop) _
  · exact fun z _ => mdifferentiableAt_height (φ := fun t => (level top + t) / 2) (by fun_prop) _

/-- The halves of a stack are the ribbon graphs that are stacked. -/
theorem isSlab_of_isStack {F : SurfaceDiagram U A B} {G : SurfaceDiagram U B D}
    {H : SurfaceDiagram U A D} (h : SurfaceDiagram.IsStack F G H) :
    IsSlab H 0 (1 / 2) F ∧ IsSlab H (1 / 2) 1 G := by
  obtain ⟨δ, hδ, hδ', hF, hF2⟩ := F.exists_end_collar
  obtain ⟨ε, hε, hε', hG, hG2⟩ := G.exists_end_collar
  have hFI : ∀ z ∈ F.figure.1, z.1.2 ∈ Icc (0 : ℝ) 1 := fun z hz =>
    F.snd_mem_Icc_of_mem_support (F.fst_mem_support_of_mem_figure hz)
  have hGI : ∀ z ∈ G.figure.1, z.1.2 ∈ Icc (0 : ℝ) 1 := fun z hz =>
    G.snd_mem_Icc_of_mem_support (G.fst_mem_support_of_mem_figure hz)
  have hF2' : ∀ w ∈ F.figure.2, ∀ q, (w.1 q).2 ∈ Ioo (0 : ℝ) 1 := fun w hw q =>
    ⟨hδ.trans (hF2 w hw q).1, (hF2 w hw q).2.trans (by linarith)⟩
  have hG2' : ∀ w ∈ G.figure.2, ∀ q, (w.1 q).2 ∈ Ioo (0 : ℝ) 1 := fun w hw q =>
    ⟨hε.trans (hG2 w hw q).1, (hG2 w hw q).2.trans (by linarith)⟩
  have hH : H.figure = F.figure.mapSpace (surfaceSqueeze false) ⊔
      G.figure.mapSpace (surfaceSqueeze true) := Prod.ext h.1 h.2
  have h1 := inside_half B true hFI hGI
    (fun z hz => (hF true z (by rw [hz, sub_self, abs_zero]; exact hδ.le)).2)
    (fun z hz => (hG false z (by rw [hz, Bool.not_true, sub_self, abs_zero]; exact hε.le)).1)
    hF2' hG2'
  have h2 := inside_half B false hGI hFI
    (fun z hz => (hG false z (by rw [hz, sub_self, abs_zero]; exact hε.le)).2)
    (fun z hz => (hF true z (by rw [hz, Bool.not_false, sub_self, abs_zero]; exact hδ.le)).1)
    hG2' hF2'
  refine ⟨⟨le_rfl, by norm_num, by norm_num, ?_⟩, by norm_num, by norm_num, le_rfl, ?_⟩
  · rw [hH]
    refine Eq.trans ?_ (congrArg (SurfaceFigure.mapSpace _) h1.symm)
    refine (mapSpace_squeeze F false 0 (1 / 2) fun t => ?_).symm
    simp [level]
  · rw [hH, sup_comm]
    refine Eq.trans ?_ (congrArg (SurfaceFigure.mapSpace _) h2.symm)
    refine (mapSpace_squeeze G true (1 / 2) 1 fun t => ?_).symm
    simp [level]
    ring

/-- A plane that cuts a coupon bounds no slab. -/
theorem not_isSlab_of_cut (S : SurfaceDiagram U A B) {a b : ℝ} (c : Fin S.graph.coupons)
    {p q : ℝ × ℝ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) (h1 : (S.plaque c p).2 < a)
    (h2 : (S.plaque c q).2 ∈ Icc a b) (E : SurfaceDiagram U A' B') : ¬ IsSlab S a b E := by
  rintro ⟨-, hab, -, h⟩
  have hw : (unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c)) ∈
      (S.figure.inside {q | q.2 ∈ Icc a b}).2 :=
    ⟨⟨c, rfl⟩, _, ⟨⟨q, hq⟩, rfl⟩, h2⟩
  have hw' := mem_image_of_mem
    (fun w => ((fun q : M × ℝ => (q.1, (q.2 - a) / (b - a))) ∘ w.1, w.2)) hw
  have hE : ((fun q : M × ℝ => (q.1, (q.2 - a) / (b - a))) ∘ unitSquare.domRestrict (S.plaque c),
      Arrow.mk (S.colouring.coupon c)) ∈ E.figure.2 := by
    rw [h]
    exact hw'
  have h3 := (E.snd_mem_Icc_of_mem_support (E.apply_mem_support_of_mem_figure hE ⟨p, hp⟩)).1
  exact (div_neg_of_neg_of_pos (sub_neg.2 h1) (sub_pos.2 hab)).not_ge h3

end Published2.SurfaceSlab.Sanity
