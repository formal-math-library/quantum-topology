import Canon.Lemmas.Links2.RibbonSlices.Drawings
import Canon.Lemmas.RibbonGraph.Surface.EndCollar
import Canon.Lemmas.RibbonGraph.Surface.LevelStack
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Level
import Canon.Published2.RibbonSlices.Level
import Canon.Published2.SurfaceLevel
import Canon.Published2.SurfaceSlab

/-!
# Tests for level surfaces of ribbon graphs

* Real examples: vertical ribbons over a boundary are cut in this boundary; every ribbon graph over
  a surface is cut in its bottom and in its top; the two planes that bound a slab cut the graph in
  the bottom and the top of the slab; every level surface in general position cuts the graph in a
  boundary.
* Over the square the planes in general position, `Published2.RibbonSlices.IsRegularLevel`, are the
  regular levels in which no ribbon lies behind another one.
* Values: the point of a single strand, with the projection of its framing to the surface; a leaning
  strand with its band upright.
* Every strand that crosses the level gives a point, with its colour and its direction.
* Failing examples: a plane through a coupon, a plane that touches a minimum.
* The boundary of a level is unique, up to positive multiples of the framing vectors.
-/

namespace Published2.SurfaceLevel.Sanity

open CategoryTheory RibbonGraphB Set TopologicalSpace Bundle
open scoped ContDiff Manifold

universe v u

section

variable {C : Type u} [Category.{v} C] {M : Type*}

/-- Over the square a plane is in general position for a ribbon graph in the cube exactly when it is
a regular level in which no ribbon lies behind another one. -/
theorem isRegularLevel_iff_toSurface (T : Figure C) (h : ℝ) :
    RibbonSlices.IsRegularLevel T h ↔ IsRegularLevel T.toSurface h ∧
      ∀ z ∈ T.1, ∀ z' ∈ T.1, z.1.2.2 = h → z.1.2 = z'.1.2 → z.1 = z'.1 := by
  simp only [IsRegularLevel, RibbonSlices.IsRegularLevel, Figure.toSurface, forall_mem_image,
    and_assoc]

/-- Failing example. A level surface that meets a coupon is not in general position. -/
theorem not_isRegularLevel_coupon (κ : unitSquare → M × ℝ) (f : Arrow C) (q : unitSquare) :
    ¬ IsRegularLevel ((∅, {(κ, f)}) : SurfaceFigure M C) (κ q).2 :=
  fun h => h.2 _ rfl q rfl

variable [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}

/-- Failing example. At a level through a coupon the graph has no boundary, not even an empty
one. -/
theorem not_isLevelBoundary_coupon (κ : unitSquare → M × ℝ) (f : Arrow C) (q : unitSquare)
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    ¬ IsLevelBoundary ((∅, {(κ, f)}) : SurfaceFigure M C) (κ q).2 X :=
  fun h => not_isRegularLevel_coupon κ f q h.1

/-- A level depends only on the parts of the graph at its height. -/
theorem congr {T T' : SurfaceFigure M C} {h : ℝ} {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (H : IsLevelBoundary T h X) (h1 : ∀ z, z.1.2 = h → (z ∈ T'.1 ↔ z ∈ T.1))
    (h2 : ∀ κ ∈ T'.2, ∀ q, (κ.1 q).2 ≠ h) : IsLevelBoundary T' h X := by
  refine ⟨⟨fun z hz hh => H.1.1 z ((h1 z hh).1 hz) hh, h2⟩, fun p ξ Y ε => ?_⟩
  rw [← H.2 p ξ Y ε]
  exact exists_congr fun τ => exists_congr fun n => and_congr_left' (h1 _ rfl)

/-- At a crossing the horizontal vectors `b • n + c • τ` are the multiples by `b` of the projection
of the framing vector `n` to the surface along the tangent vector `τ`. -/
theorem exists_eq_add_smul_iff {τ : ℝ × ℝ × ℝ} (hτ : τ.2.2 ≠ 0) (n : ℝ × ℝ × ℝ) (ξ : ℝ × ℝ)
    (b : ℝ) : (∃ c : ℝ, (ξ.1, ξ.2, 0) = b • n + c • τ) ↔
      ξ = b • (n.1 - n.2.2 / τ.2.2 * τ.1, n.2.1 - n.2.2 / τ.2.2 * τ.2.1) := by
  constructor
  · rintro ⟨c, e⟩
    have h3 : 0 = b * n.2.2 + c * τ.2.2 := congrArg (fun x => x.2.2) e
    have hc : c = -(b * (n.2.2 / τ.2.2)) := by
      field_simp
      linarith
    refine Prod.ext ((congrArg Prod.fst e).trans ?_) ((congrArg (fun x => x.2.1) e).trans ?_)
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hc]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hc]
      ring
  · rintro rfl
    refine ⟨-(b * (n.2.2 / τ.2.2)), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring

/-- A strand with the vertical speed `x` has the sign `+` exactly when `x` is positive. -/
theorem outward_mul_pos_iff {x : ℝ} (hx : x ≠ 0) (ε : Bool) :
    0 < outward ε * x ↔ ε = decide (0 < x) := by
  rcases lt_or_gt_of_ne hx with h | h <;> cases ε <;> simp [outward, h, h.le]

/-- Every strand that crosses the level gives a point of the boundary, with its colour and its
direction, framed by the projection of its framing vector up to a positive factor. -/
theorem exists_mem_of_crossing {T : SurfaceFigure M C} {h : ℝ}
    {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (H : IsLevelBoundary T h X) {p : M} {τ n : ℝ × ℝ × ℝ}
    {Y : C} (hz : ((p, h), τ, n, Y) ∈ T.1) : ∃ c > (0 : ℝ),
      (⟨p, c • (n.1 - n.2.2 / τ.2.2 * τ.1, n.2.1 - n.2.2 / τ.2.2 * τ.2.1)⟩, Y, decide (0 < τ.2.2)) ∈
        X.pts := by
  have hτ : τ.2.2 ≠ 0 := H.1.1 _ hz rfl
  exact (H.2 p _ Y _).1 ⟨τ, n, hz, (outward_mul_pos_iff hτ _).2 rfl, 1, one_pos,
    (exists_eq_add_smul_iff hτ n _ 1).2 (one_smul ℝ _).symm⟩

/-- Values. A single strand through `p`, with tangent vector `τ` and framing vector `n`, meets the
level surface in one point, framed by the projection of `n` along `τ`, with the sign `+` when the
strand runs upwards. -/
theorem isLevelBoundary_singleton_iff (p : M) (τ n : ℝ × ℝ × ℝ) (Y : C) (h : ℝ)
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    IsLevelBoundary ({((p, h), τ, n, Y)}, ∅) h X ↔ τ.2.2 ≠ 0 ∧ ∃ c > (0 : ℝ), X.pts =
      {(⟨p, c • (n.1 - n.2.2 / τ.2.2 * τ.1, n.2.1 - n.2.2 / τ.2.2 * τ.2.1)⟩, Y,
        decide (0 < τ.2.2))} := by
  constructor
  · intro H
    obtain ⟨c, hc, hm⟩ := exists_mem_of_crossing H (mem_singleton _)
    refine ⟨H.1.1 _ rfl rfl, c, hc, eq_singleton_iff_unique_mem.2 ⟨hm, fun a ha => ?_⟩⟩
    refine X.position_injective a ha _ hm ?_
    obtain ⟨⟨q, η⟩, Y', ε⟩ := a
    have e1 : (1 : ℝ) • (η : ℝ × ℝ) = η := one_smul ℝ (η : ℝ × ℝ)
    obtain ⟨τ', n', hz, -⟩ := (H.2 q η Y' ε).2 ⟨1, one_pos, e1.symm ▸ ha⟩
    exact congrArg (fun z => z.1.1) (mem_singleton_iff.1 hz)
  · rintro ⟨hτ, c, hc, hX⟩
    refine ⟨⟨?_, fun κ hκ => hκ.elim⟩, fun q ξ Y' ε => ?_⟩
    · rintro _ rfl -
      exact hτ
    · rw [hX]
      constructor
      · rintro ⟨τ', n', hz, ho, b, hb, hξ⟩
        simp only [mem_singleton_iff, Prod.mk.injEq, and_true] at hz
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
        obtain rfl := (exists_eq_add_smul_iff hτ _ ξ b).1 hξ
        obtain rfl := (outward_mul_pos_iff hτ ε).1 ho
        refine ⟨c * b⁻¹, mul_pos hc (inv_pos.2 hb), ?_⟩
        rw [smul_smul, inv_mul_cancel_right₀ hb.ne']
        rfl
      · rintro ⟨d, hd, hm⟩
        have h1 : q = p := congrArg (fun z => z.1.proj) hm
        subst h1
        simp only [mem_singleton_iff, Prod.mk.injEq] at hm
        obtain ⟨hξ, rfl, rfl⟩ := hm
        have hξ' := eq_of_heq (TotalSpace.mk.inj hξ).2
        refine ⟨τ, n, rfl, (outward_mul_pos_iff hτ _).2 rfl, d⁻¹ * c, mul_pos (inv_pos.2 hd) hc,
          (exists_eq_add_smul_iff hτ n ξ _).2 ?_⟩
        rw [mul_smul, ← hξ', inv_smul_smul₀ hd.ne']

/-- Values. The strand through `p` at the height `h` leans in the first direction of the chart, and
its framing vector is upright: the level surface meets it in the point `p` with sign `+`, framed
against this direction. -/
theorem isLevelBoundary_leaning_iff (p : M) (Y : C) (h : ℝ) (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    IsLevelBoundary ({((p, h), (1, 0, 1), (0, 0, 1), Y)}, ∅) h X ↔
      ∃ c < (0 : ℝ), X.pts = {(⟨p, (c, 0)⟩, Y, true)} := by
  rw [isLevelBoundary_singleton_iff]
  constructor
  · rintro ⟨-, c, hc, hX⟩
    refine ⟨-c, neg_lt_zero.2 hc, hX.trans ?_⟩
    simp
  · rintro ⟨c, hc, hX⟩
    refine ⟨one_ne_zero, -c, neg_pos.2 hc, hX.trans ?_⟩
    simp

/-- Real example. Vertical ribbons over a boundary are cut in this boundary. -/
theorem isLevelBoundary_segments (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) {I : Set ℝ} {h : ℝ}
    (hh : h ∈ I) : IsLevelBoundary (X.segments I) h X := by
  refine ⟨⟨?_, fun κ hκ => hκ.elim⟩, fun p ξ Y ε => ⟨?_, ?_⟩⟩
  · rintro _ ⟨a, -, t, -, x, hx, y, -, w, rfl⟩ -
    exact mul_ne_zero hx.ne' (by cases a.2.2 <;> simp [outward])
  · rintro ⟨τ, n, ⟨⟨ξ', Y', ε'⟩, ha, t, -, x, hx, y, hy, w, e⟩, ho, b, hb, c, hξ⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, -⟩, rfl, rfl, rfl⟩ := e
    refine ⟨(b * y)⁻¹, inv_pos.2 (mul_pos hb hy), ?_⟩
    have hξ' : (b * y)⁻¹ • ξ = (ξ'.snd : ℝ × ℝ) := by
      have h1 : ξ.1 = b * (y * (ξ'.snd : ℝ × ℝ).1) + c * 0 := congrArg Prod.fst hξ
      have h2 : ξ.2 = b * (y * (ξ'.snd : ℝ × ℝ).2) + c * 0 := congrArg (fun x => x.2.1) hξ
      refine Prod.ext ?_ ?_
      · simp [h1, ← mul_assoc, hb.ne', hy.ne']
      · simp [h2, ← mul_assoc, hb.ne', hy.ne']
    have hε : ε = ε' := by
      cases ε <;> cases ε' <;> simp [outward] at ho ⊢ <;> linarith
    rw [hξ', hε]
    exact ha
  · rintro ⟨c, hc, ha⟩
    refine ⟨(0, 0, 1 * outward ε), (c • ξ.1, c • ξ.2, 0), ⟨_, ha, h, hh, 1, one_pos, 1, one_pos, 0,
      ?_⟩, ?_, c⁻¹, inv_pos.2 hc, 0, ?_⟩
    · simp
    · cases ε <;> simp [outward]
    · simp [hc.ne']

/-- The boundary of a level is unique: positions, colours and signs are the same, and the framing
vectors are positive multiples of each other. -/
theorem exists_mem_of_mem {T : SurfaceFigure M C} {h : ℝ} {X X' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (H : IsLevelBoundary T h X) (H' : IsLevelBoundary T h X') {p : M} {ξ : ℝ × ℝ} {Y : C}
    {ε : Bool} (ha : (⟨p, ξ⟩, Y, ε) ∈ X.pts) : ∃ c > (0 : ℝ), (⟨p, c • ξ⟩, Y, ε) ∈ X'.pts :=
  (H'.2 p ξ Y ε).1 ((H.2 p ξ Y ε).2 ⟨1, one_pos, by rwa [one_smul]⟩)

end

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Failing example. The plane that touches a minimum is not in general position. -/
theorem not_isRegularLevel_cup (V : C) :
    ¬ IsRegularLevel (RibbonDiagramB.cup V).figure.toSurface (1 / 2) := by
  have e : (RibbonDiagramB.cup V).figure = arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-1) V := by
    show Boundary.arcsFigure true 0
      (Boundary.point (1 / 2, 1 / 2) RibbonDiagramB.centre_mem_openSquare V true) = _
    rw [Boundary.arcsFigure_point]
    simp [outward]
  rw [e]
  intro h
  refine forall_mem_image.1 h.1 (RibbonSlices.mem_arcFigure_centre.2 ⟨1 / 2,
    ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩) ?_ ?_
  · norm_num [level, outward, arcHeight_half]
  · rw [deriv_arcHeight_half, mul_zero, neg_zero, mul_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Real example. Every ribbon graph over a surface is cut in its bottom and in its top. -/
theorem isLevelBoundary_ends (S : SurfaceDiagram U A B) :
    IsLevelBoundary S.figure 0 A ∧ IsLevelBoundary S.figure 1 B := by
  obtain ⟨δ, hδ, hδ', h1, h2⟩ := S.exists_end_collar
  constructor
  · refine congr (isLevelBoundary_segments A (I := Icc 0 1) ⟨le_rfl, zero_le_one⟩)
      (fun z hz => h1 false z (by simp [hz, level, hδ.le])) fun κ hκ q hq => ?_
    linarith [(h2 κ hκ q).1]
  · refine congr (isLevelBoundary_segments B (I := Icc 0 1) ⟨zero_le_one, le_rfl⟩)
      (fun z hz => h1 true z (by simp [hz, level, hδ.le])) fun κ hκ q hq => ?_
    linarith [(h2 κ hκ q).2]

/-- Real example. Every level surface in general position cuts the ribbon graph in a boundary, also
where the ribbons lean. -/
theorem exists_isLevelBoundary (S : SurfaceDiagram U A B) {t : ℝ}
    (h : IsRegularLevel S.figure t) :
    ∃ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C, IsLevelBoundary S.figure t X := by
  have hv : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (S.strand r s).2 = t → S.speed r s ≠ 0 := by
    intro r s hs ht h0
    refine h.1 _ ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩ ht ?_
    show _ * (spaceDeriv (S.strand r) s 1).2.2 = 0
    rw [S.spaceDeriv_snd_snd, h0, mul_zero]
  have hreg : S.IsRegularLevel t := ⟨fun c q hq => h.2 _ ⟨c, rfl⟩ ⟨q, hq⟩, hv⟩
  -- the point in which the ribbon `r` crosses the level at the parameter `s`
  let g : Fin S.graph.ribbons → ℝ → TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool := fun r s =>
    (⟨(S.strand r s).1,
      ((S.framing r s).1 - (S.framing r s).2.2 / S.speed r s * (spaceDeriv (S.strand r) s 1).1,
        (S.framing r s).2.1 -
          (S.framing r s).2.2 / S.speed r s * (spaceDeriv (S.strand r) s 1).2.1)⟩,
      S.colouring.ribbon r, decide (0 < outward (S.graph.dir r) * S.speed r s))
  have hgp : ∀ r, S.graph.annular r = true → ∀ s, g r (s + 1) = g r s := by
    intro r hr s
    have hd : MDifferentiable 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (S.strand r) := fun x =>
      ((S.strand_contMDiff r).1.mdifferentiable (by simp) x).prodMk
        ((S.strand_contMDiff r).2.contMDiff.mdifferentiable (by simp) x)
    simp only [g]
    rw [(S.annular_periodic r hr).1 s, (S.annular_periodic r hr).2 s, S.speed_periodic r hr s,
      spaceDeriv_periodic hd (S.annular_periodic r hr).1 s 1]
  refine ⟨⟨{a | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, (S.strand r s).2 = t ∧ a = g r s}, ?_, ?_, ?_, ?_⟩, h,
    fun p ξ Y ε => ?_⟩
  · refine (Set.finite_iUnion fun r => (hreg.finite_crossings r).image (g r)).subset ?_
    rintro _ ⟨r, s, hs, hst, rfl⟩
    exact mem_iUnion.2 ⟨r, s, ⟨hs, hst⟩, rfl⟩
  · rintro _ ⟨r, s, hs, -, rfl⟩
    exact S.strand_fst_mem r hs
  · rintro _ ⟨r, s, hs, hst, rfl⟩ h0
    obtain ⟨c, hc⟩ := (exists_eq_add_smul_iff (τ := spaceDeriv (S.strand r) s 1)
      ((S.spaceDeriv_snd_snd r s).symm ▸ hv r s hs hst) (S.framing r s) 0 1).2 (by
        rw [one_smul, S.spaceDeriv_snd_snd]
        exact h0.symm)
    refine one_ne_zero (LinearIndependent.pair_iff.1 (S.framing_independent r s hs) c 1 ?_).2
    rw [add_comm]
    exact hc.symm
  · rintro _ ⟨r, s, hs, hst, rfl⟩ _ ⟨r', s', hs', hst', rfl⟩ hp
    obtain ⟨rfl, rfl | ⟨hr, h1⟩⟩ :=
      S.strand_injective r r' s s' hs hs' (Prod.ext hp (hst.trans hst'.symm))
    · rfl
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 h1 with h2 | h2
      · rw [show s = s' + 1 by linarith, hgp r hr]
      · rw [show s' = s + 1 by linarith, hgp r hr]
  · constructor
    · rintro ⟨τ, n, ⟨r, s, hs, a, ha, b, hb, c, e⟩, ho, d, hd, c', e'⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, rfl, rfl, rfl⟩ := e
      have hst : (S.strand r s).2 = t := (congrArg Prod.snd e1).symm
      obtain rfl : p = (S.strand r s).1 := congrArg Prod.fst e1
      have key := (exists_eq_add_smul_iff (τ := spaceDeriv (S.strand r) s 1)
        ((S.spaceDeriv_snd_snd r s).symm ▸ hv r s hs hst) (S.framing r s) ξ (d * b)).1
        ⟨d * c + c' * (a * outward (S.graph.dir r)), e'.trans (by module)⟩
      rw [S.spaceDeriv_snd_snd] at key
      refine ⟨(d * b)⁻¹, inv_pos.2 (mul_pos hd hb), r, s, hs, hst, ?_⟩
      have hε : ε = decide (0 < outward (S.graph.dir r) * S.speed r s) := by
        refine (outward_mul_pos_iff (mul_ne_zero ?_ (hv r s hs hst)) ε).1 ?_
        · cases S.graph.dir r <;> simp [outward]
        · refine (mul_pos_iff_of_pos_left ha).1 (ho.trans_eq ?_)
          rw [← S.spaceDeriv_snd_snd]
          simp only [Prod.smul_snd, smul_eq_mul]
          ring
      rw [key, inv_smul_smul₀ (mul_pos hd hb).ne', hε]
    · rintro ⟨c, hc, r, s, hs, hst, e⟩
      obtain rfl : p = (S.strand r s).1 := congrArg (fun x => x.1.proj) e
      obtain rfl : Y = S.colouring.ribbon r := congrArg (fun x => x.2.1) e
      have hε : ε = decide (0 < outward (S.graph.dir r) * S.speed r s) :=
        congrArg (fun x => x.2.2) e
      have hξ : c • ξ =
          ((S.framing r s).1 - (S.framing r s).2.2 / S.speed r s * (spaceDeriv (S.strand r) s 1).1,
            (S.framing r s).2.1 -
              (S.framing r s).2.2 / S.speed r s * (spaceDeriv (S.strand r) s 1).2.1) :=
        eq_of_heq (TotalSpace.mk.inj (congrArg Prod.fst e)).2
      obtain ⟨c', e'⟩ := (exists_eq_add_smul_iff (τ := spaceDeriv (S.strand r) s 1)
        ((S.spaceDeriv_snd_snd r s).symm ▸ hv r s hs hst) (S.framing r s) ξ c⁻¹).2 (by
          rw [S.spaceDeriv_snd_snd, ← hξ, inv_smul_smul₀ hc.ne'])
      refine ⟨(1 * outward (S.graph.dir r)) • spaceDeriv (S.strand r) s 1, _,
        ⟨r, s, hs, 1, one_pos, 1, one_pos, c * c', by rw [← hst]⟩, ?_, c⁻¹, inv_pos.2 hc, 0, ?_⟩
      · have h1 := (outward_mul_pos_iff (mul_ne_zero (by cases S.graph.dir r <;> simp [outward])
          (hv r s hs hst)) ε).2 hε
        rw [← S.spaceDeriv_snd_snd] at h1
        simpa using h1
      · rw [e', smul_add, smul_smul, smul_smul, inv_mul_cancel_left₀ hc.ne', mul_one, zero_smul,
          add_zero]

/-- The two level surfaces that bound a slab cut the ribbon graph in the bottom and in the top of
the slab. -/
theorem isLevelBoundary_of_isSlab {S : SurfaceDiagram U A B} {a b : ℝ} {E : SurfaceDiagram U A' B'}
    (h : SurfaceSlab.IsSlab S a b E) :
    IsLevelBoundary S.figure a A' ∧ IsLevelBoundary S.figure b B' := by
  obtain ⟨-, hab, -, hE⟩ := h
  have hba : 0 < (b - a)⁻¹ := inv_pos.2 (sub_pos.2 hab)
  have hD : ∀ (q : M × ℝ) (v : ℝ × ℝ × ℝ),
      spaceMapDeriv (fun q : M × ℝ => (q.1, (q.2 - a) / (b - a))) q v =
        (v.1, v.2.1, (b - a)⁻¹ * v.2.2) := by
    intro q v
    have := spaceMapCLM_height (M := M) (φ := fun t => (t - a) / (b - a)) (q := q) (by fun_prop) v
    rw [spaceMapCLM_apply] at this
    refine this.trans ?_
    simp
  have key : ∀ (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C), ∀ t ∈ Icc a b,
      IsLevelBoundary E.figure ((t - a) / (b - a)) X → IsLevelBoundary S.figure t X := by
    rintro X t ht ⟨⟨H1, H2⟩, H3⟩
    rw [hE] at H1 H2 H3
    have hz : ∀ z ∈ S.figure.1, z.1.2 = t →
        ((z.1.1, (t - a) / (b - a)), (z.2.1.1, z.2.1.2.1, (b - a)⁻¹ * z.2.1.2.2),
          (z.2.2.1.1, z.2.2.1.2.1, (b - a)⁻¹ * z.2.2.1.2.2), z.2.2.2) ∈
        ((S.figure.inside {q | q.2 ∈ Icc a b}).mapSpace fun q => (q.1, (q.2 - a) / (b - a))).1 := by
      rintro z hz rfl
      refine ⟨z, ⟨hz, ht⟩, ?_⟩
      simp only [hD]
    refine ⟨⟨fun z hz' hzt h0 => ?_, fun κ hκ q hq => ?_⟩, fun p ξ Y ε => ?_⟩
    · refine H1 _ (hz z hz' hzt) rfl ?_
      simp [h0]
    · exact H2 _ ⟨κ, ⟨hκ, _, ⟨q, rfl⟩, by rw [← hq] at ht; exact ht⟩, rfl⟩ q (by simp [hq])
    · rw [← H3 p ξ Y ε]
      constructor
      · rintro ⟨τ, n, hτ, ho, d, hd, c, e⟩
        refine ⟨_, _, hz _ hτ rfl, ?_, d, hd, c, ?_⟩
        · have := mul_pos hba ho
          simp only
          linarith
        · have e3 : 0 = d * n.2.2 + c * τ.2.2 := congrArg (fun x => x.2.2) e
          refine Prod.ext (congrArg Prod.fst e :) (Prod.ext (congrArg (fun x => x.2.1) e :) ?_)
          show 0 = d * ((b - a)⁻¹ * n.2.2) + c * ((b - a)⁻¹ * τ.2.2)
          linear_combination (b - a)⁻¹ * e3
      · rintro ⟨τ, n, ⟨⟨q, τ', n', Y'⟩, ⟨hz', -⟩, e⟩, ho, d, hd, c, e'⟩
        simp only [hD, Prod.mk.injEq] at e
        obtain ⟨⟨rfl, h1⟩, rfl, rfl, rfl⟩ := e
        have h5 : q.2 = t := by
          have := (div_left_inj' (sub_pos.2 hab).ne').1 h1
          linarith
        refine ⟨τ', n', by rwa [← h5], ?_, d, hd, c, ?_⟩
        · refine (mul_pos_iff_of_pos_left hba).1 ?_
          simp only at ho
          linarith
        · have e3 : 0 = d * ((b - a)⁻¹ * n'.2.2) + c * ((b - a)⁻¹ * τ'.2.2) :=
            congrArg (fun x => x.2.2) e'
          refine Prod.ext (congrArg Prod.fst e' :) (Prod.ext (congrArg (fun x => x.2.1) e' :) ?_)
          show 0 = d * n'.2.2 + c * τ'.2.2
          refine mul_left_cancel₀ hba.ne' ?_
          linear_combination e3
  obtain ⟨h0, h1⟩ := isLevelBoundary_ends E
  exact ⟨key A' a ⟨le_rfl, hab.le⟩ (by rwa [sub_self, zero_div]),
    key B' b ⟨hab.le, le_rfl⟩ (by rwa [div_self (sub_pos.2 hab).ne'])⟩

end

end Published2.SurfaceLevel.Sanity
