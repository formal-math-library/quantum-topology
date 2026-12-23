/-
Tests for the diagrams of links of a marked surface.
-/
import Canon.Lemmas.MixedLemmas.Skein.DrawnEnds
import Canon.Lemmas.MixedLemmas.Skein.DrawnSkein
import Canon.Lemmas.MixedLemmas.Skein.LoopDiagram
import Canon.Lemmas.MixedLemmas.Skein.MovedDrawing
import Canon.Skein.DiagramSkein.Statements.DrawnLink

/-!
# Tests for `MixedLemmas.Skein.IsDrawnBy`

The push moves the points over a marked point forward along the boundary, the higher ones further,
and never as far as the next marked point; without marked points it is the projection.  A diagram
has as many ends as the links that it represents, and isotopic diagrams represent isotopic links.
Without marked points a diagram represents the links with flat annuli whose regular projection it
is, and the skein class of a link corresponds to the class of its diagram.  Over the half-plane two
crossing arcs beyond the marked point represent two loops with their ends over this point, while an
arc before the marked point represents no link.  A ribbon that turns about its centre line is not
drawn by it.  The higher of two ends of a link comes further down the boundary line.
-/

namespace MixedLemmas.SkeinDrawnLinkSanity

open Set MixedLemmas.Skein
open _root_.Skein _root_.Skein.HalfPlaneBoundary
open scoped Manifold ContDiff Topology

section Push

/-- **The higher end goes further.**  The orientation of the half-plane `{x₀ ≥ 0}` directs its
boundary line downwards.  The push along a forward flow moves each point of the vertical line over
a marked point down, and of two such points the higher one further. -/
theorem push_lt_push {B : Set (EuclideanHalfSpace 2)}
    {φ : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hφ : IsForwardFlow halfPlaneOrientation B φ) {b : EuclideanHalfSpace 2} (hb : b ∈ B)
    {h k : ℝ} (hhk : h < k) :
    (push φ (b, k)).1 1 < (push φ (b, h)).1 1 ∧ (push φ (b, h)).1 1 < b.1 1 := by
  refine ⟨hφ.strictAnti hb (Real.exp_lt_exp.2 hhk), ?_⟩
  have h0 : (φ (Real.exp h) b).1 1 < (φ 0 b).1 1 := hφ.strictAnti hb (Real.exp_pos h)
  rwa [hφ.2.1] at h0

/-- **Never past the next marked point.**  With the marked points `(0, 0)` and `(0, 5)` on the
boundary line of the half-plane, the whole vertical line over `(0, 5)` is pushed between the two. -/
theorem push_mem_Ioo {φ : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hφ : IsForwardFlow halfPlaneOrientation {bpt 0, bpt 5} φ) (h : ℝ) :
    (push φ (bpt 5, h)).1 1 ∈ Ioo (0 : ℝ) 5 := by
  have h5 : bpt 5 ∈ ({bpt 0, bpt 5} : Set (EuclideanHalfSpace 2)) := Or.inr rfl
  have h1 := hφ.lt_val_one h5 (Or.inl rfl)
    (by rw [bpt_val_one, bpt_val_one]; norm_num) (Real.exp h)
  have h2 := (push_lt_push hφ h5 (lt_add_one h)).2
  rw [bpt_val_one] at h1 h2
  exact ⟨h1, h2⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] (o : Manifold.Orientation (𝓡∂ 2) F)

/-- **Only the marked points are pushed.**  Without marked points the push is the vertical
projection. -/
theorem push_eq_fst {φ : ℝ → F → F} (hφ : IsForwardFlow o ∅ φ) (x : F × ℝ) : push φ x = x.1 :=
  hφ.apply_eq_of_empty _ _

/-- Finitely many marked points on the boundary of an oriented surface have a forward flow. -/
theorem exists_isForwardFlow [T2Space F] {B : Set F} (hB : B.Finite)
    (hBb : B ⊆ (𝓡∂ 2).boundary F) : ∃ φ, IsForwardFlow o B φ := by
  obtain ⟨r, κ, hκ⟩ := exists_isEndCharts o hB hBb
  obtain ⟨φ, hφ, -⟩ := hκ.exists_isForwardFlow one_pos
  exact ⟨φ, hφ⟩

end Push

section General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {L : MarkedLink (𝓡∂ 2) B}
  {D : SurfaceDiagram B}

/-- A diagram has as many ends as each link that it represents has points over the marked points. -/
theorem ncard_ends (h : IsDrawnBy o L D) :
    (D.carrier ∩ (𝓡∂ 2).boundary F).ncard = {x ∈ L.1 | x.1 ∈ B}.ncard := by
  obtain ⟨φ, -, hi, he⟩ := h.exists_push_ends
  rw [he, hi.ncard_image]

/-- Isotopic diagrams represent isotopic links. -/
theorem exists_isotopic {D' : SurfaceDiagram B} (h : IsDrawnBy o L D) (hD : D.IsotopicB D') :
    ∃ L' : MarkedLink (𝓡∂ 2) B, IsDrawnBy o L' D' ∧ L.IsotopicB L' :=
  h.exists_isotopicB hD

end General

section Closed

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] (o : Manifold.Orientation (𝓡∂ 2) F)

/-- **Projections of annuli.**  A system of annuli in the thickened surface projects to a diagram
if and only if the framing is parallel to the surface and the centre lines have a regular projection
with this diagram. -/
theorem isDiagramOf_iff {n : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    (hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c) {D : SurfaceDiagram (∅ : Set F)} :
    IsDiagramOf o D c Fin.elim0 ↔ (∀ i, IsFlatBand (𝓡∂ 2) (c i)) ∧
      Export.IsLinkDiagramOver (thickenedOrientation o) Prod.fst (fun i t => c i (t, 0)) D :=
  ⟨fun h => ⟨h.1, (isDiagramOf_iff_isLinkDiagramOver hc h.1).1 h⟩,
    fun h => (isDiagramOf_iff_isLinkDiagramOver hc h.1).2 h.2⟩

/-- **Closed curves.**  On a surface without marked points a diagram represents the links made of
annuli that project to it. -/
theorem isDrawnBy_iff {L : MarkedLink (𝓡∂ 2) (∅ : Set F)} {D : SurfaceDiagram (∅ : Set F)} :
    IsDrawnBy o L D ↔ ∃ (n : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ),
      IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c ∧ L.1 = bandSet c ∧ IsDiagramOf o D c Fin.elim0 := by
  rw [isDrawnBy_iff_isLinkDiagramOver]
  refine exists_congr fun n => exists_congr fun c => ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h3, ?_⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, ((isDiagramOf_iff o h1).1 h3).1, h2, ((isDiagramOf_iff o h1).1 h3).2⟩⟩
  exact (isDiagramOf_iff o h1).2 ⟨h2, h4⟩

/-- **Links and diagrams in the skein module.**  On a surface without marked points the skein module
of framed links is isomorphic to that of link diagrams, the class of a link corresponding to the
class of every diagram that represents it. -/
theorem exists_linearEquiv (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : MarkedSkeinModule o (∅ : Set F) R A ≃ₗ[R] DiagramSkeinModule R A (∅ : Set F),
      ∀ (L : MarkedLink (𝓡∂ 2) (∅ : Set F)) (D : SurfaceDiagram (∅ : Set F)), IsDrawnBy o L D →
        e (MarkedSkeinModule.mk o R A L) = DiagramSkeinModule.mk R A D :=
  exists_linearEquiv_isDrawnBy o R A

end Closed

section Example

open SurfaceDiagram.Parabolas CrossedArcs

/-- **The upper strand.**  The arcs of the parabolas `x₀ = 1 - x₁²` and `x₀ = 1 - (x₁ - 1)²` in the
half-plane cross at the point `c₀`, and the diagram `twoArcs` marks the two corners there that the
first arc sweeps when it is turned anticlockwise into the second.  This diagram is the projection of
two bands about the arcs, on the graphs of `ζ` and `ξ`, if and only if the first band is the higher
one at the crossing. -/
theorem isDiagramOf_twoArcs_iff {ζ ξ : EuclideanHalfSpace 2 → ℝ} (hζ : Continuous ζ)
    (hξ : Continuous ξ) (hends : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
      ζ (arcPoint 0 p) = 0 ∧ ξ (arcPoint 1 p) = 0) (hne : ζ c₀ ≠ ξ c₀) :
    IsDiagramOf halfPlaneOrientation twoArcs Fin.elim0 ![arcBand 0 ζ, arcBand 1 ξ] ↔ ξ c₀ < ζ c₀ :=
  CrossedArcs.isDiagramOf_iff hζ hξ hends hne

/-- **The ends lie in the level zero.**  An arc is the projection of the flat band about it in the
level `h` exactly for `h = 0`. -/
theorem isDiagramOf_level_iff {h : ℝ} :
    IsDiagramOf halfPlaneOrientation oneArc Fin.elim0 (fun _ : Fin 1 => arcBand 0 fun _ => h) ↔
      h = 0 := by
  refine ⟨fun H => H.2.2.1 0 _ (Loop.mk_zero_mem_bandRect (left_mem_Icc.2 zero_le_one)) (Or.inl rfl),
    ?_⟩
  rintro rfl
  have hcore {x : EuclideanHalfSpace 2 × ℝ} :
      x ∈ relCoreSet (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
        (fun _ : Fin 1 => arcBand 0 fun _ => 0) ↔ x.1 ∈ arc 0 ∧ x.2 = 0 :=
    Iff.trans ⟨fun h => h.elim (fun ⟨i, _⟩ => i.elim0) fun ⟨_, h⟩ => h, fun h => Or.inr ⟨0, h⟩⟩
      exists_arcBand_eq_iff
  refine ⟨fun i => i.elim0, fun _ => isFlatBand_arcBand _ _, fun _ _ _ _ => rfl, ?_,
    fun x hx y hy _ hlt => ?_⟩
  · ext q
    exact ⟨fun hq => ⟨(q, 0), hcore.2 ⟨hq, rfl⟩, rfl⟩, fun ⟨x, hx, e⟩ => e ▸ (hcore.1 hx).1⟩
  · rw [(hcore.1 hx).2, (hcore.1 hy).2] at hlt
    exact absurd hlt (lt_irrefl _)

/-- The ribbon about the arc of parabola `x₀ = 1 - x₁²` in the level `0` that turns `k` times about
its centre line. -/
noncomputable def turnedRibbon (k : ℤ) (p : ℝ × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (arcPoint 0 (p.1, Real.cos (2 * Real.pi * k * p.1) * p.2), Real.sin (2 * Real.pi * k * p.1) * p.2)

/-- **The framing is parallel to the surface.**  An arc is the projection of the ribbon that turns
`k` times about it exactly for `k = 0`. -/
theorem isDiagramOf_turnedRibbon_iff {k : ℤ} :
    IsDiagramOf halfPlaneOrientation oneArc Fin.elim0 (fun _ : Fin 1 => turnedRibbon k) ↔
      k = 0 := by
  constructor
  · intro h
    by_contra hk
    have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    obtain ⟨t, ht, hc⟩ : ∃ t ∈ Icc (0 : ℝ) 1, Real.cos (2 * Real.pi * k * t) = 0 := by
      refine ⟨1 / (4 * |(k : ℝ)|), ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩, ?_⟩
      have e : |2 * Real.pi * k * (1 / (4 * |(k : ℝ)|))| = Real.pi / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos,
          abs_of_nonneg (a := 1 / (4 * |(k : ℝ)|)) (by positivity)]
        field_simp
        norm_num
      rw [← Real.cos_abs, e, Real.cos_pi_div_two]
    have hp : (t, (0 : ℝ)) ∈ bandRect := Loop.mk_zero_mem_bandRect ht
    let g : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, Real.cos (2 * Real.pi * k * q.1) * q.2)
    obtain ⟨g', hg, hg'⟩ : ∃ g' : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt g g' (t, 0) ∧ g' (0, 1) = 0 := by
      refine ⟨_, hasFDerivAt_fst.prodMk (HalfPlaneBand.hasFDerivAt_mul_fst_snd
        (a := fun t => Real.cos (2 * Real.pi * k * t)) (b := fun s => s)
        ((hasDerivAt_id _).const_mul (2 * Real.pi * (k : ℝ))).cos (hasDerivAt_id _)), ?_⟩
      simp [hc]
    have hy : DifferentiableAt ℝ (fun p : ℝ × ℝ => 0 + (1 - 2 * p.1) * (1 + p.2 / 8))
        (g (t, 0)) := by fun_prop
    have hd := HalfPlaneBand.hasMFDerivWithinAt_pt hp
      ((Loop.hasFDerivAt_loopX _).comp (t, (0 : ℝ)) hg).hasFDerivWithinAt
      (hy.hasFDerivAt.comp (t, (0 : ℝ)) hg).hasFDerivWithinAt fun q hq => Loop.loopX_nonneg ?_
    · have hi := h.2.1 0 _ hp
      have e : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (turnedRibbon k q).1) bandRect
          (t, (0 : ℝ)) = _ := hd.mfderivWithin (HalfPlaneBand.uniqueMDiffOn_bandRect _ hp)
      rw [e] at hi
      have hz (x' y' : ℝ × ℝ →L[ℝ] ℝ) : HalfPlaneBand.planeMap (x' ∘L g') (y' ∘L g') (0, 1) =
          HalfPlaneBand.planeMap (x' ∘L g') (y' ∘L g') 0 := by
        ext i
        fin_cases i
        exacts [congrArg x' (hg'.trans g'.map_zero.symm), congrArg y' (hg'.trans g'.map_zero.symm)]
      exact one_ne_zero (congrArg Prod.snd (hi (hz _ _)))
    · have h1 := Real.abs_cos_le_one (2 * Real.pi * k * q.1)
      have h2 : |q.2| ≤ 1 := abs_le.2 hq.2
      refine ⟨hq.1, abs_le.1 ?_⟩
      rw [abs_mul]
      exact mul_le_one₀ h1 (abs_nonneg _) h2
  · rintro rfl
    have e : turnedRibbon 0 = arcBand 0 fun _ => 0 := by
      funext p
      simp [turnedRibbon, arcBand]
    exact e ▸ isDiagramOf_level_iff.2 rfl

/-- **Two crossing arcs.**  With the marked point `(0, 5)` on the boundary line of the half-plane,
two crossing arcs with the ends `(0, 2)`, `(0, 1)`, `(0, 0)` and `(0, -1)` represent a link which
lies over the marked point at the heights `log 3`, `log 4`, `log 5` and `log 6`. -/
theorem exists_isDrawnBy_twoArcs : ∃ L : MarkedLink (𝓡∂ 2) B₀,
    IsDrawnBy halfPlaneOrientation L twoArcs ∧
      {h | (b₀, h) ∈ L.1} = {Real.log 3, Real.log 4, Real.log 5, Real.log 6} :=
  ⟨Loop.twoLoops, Loop.isDrawnBy_twoArcs, Set.ext fun _ => Loop.mem_twoLoops_iff⟩

/-- **The order of the ends.**  Over the half-plane with one marked point `b`, the points of a link
over `b` go to the ends of its diagram: the higher ones further down the boundary line, and the two
ends of an arc of the link to the two ends of an arc of the diagram. -/
theorem exists_strictAnti {b : EuclideanHalfSpace 2} {L : MarkedLink (𝓡∂ 2) {b}}
    {D : SurfaceDiagram {b}} (h : IsDrawnBy halfPlaneOrientation L D) :
    ∃ f : ℝ → EuclideanHalfSpace 2, StrictAnti (fun k => (f k).1 1) ∧
      f '' {k | (b, k) ∈ L.1} = D.carrier ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ∧
      ∀ k l, JoinedIn L.1 (b, k) (b, l) → JoinedIn D.carrier (f k) (f l) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨φ, n, m, c, a, hφ, hp, hL, hends, hC⟩ := h.exists_push
  refine ⟨fun k => push φ (b, k), fun k l hkl => (push_lt_push hφ rfl hkl).1, ?_, fun k l hkl => ?_⟩
  · rw [hC, hφ.push_inter_boundary hp hends, ← hL]
    ext y
    exact ⟨fun ⟨k, hk, e⟩ => ⟨(b, k), ⟨hk, rfl⟩, e⟩, fun ⟨⟨_, k⟩, ⟨hk, rfl⟩, e⟩ => ⟨k, hk, e⟩⟩
  · rw [hC]
    exact hφ.joinedIn_push hp hends rfl rfl (hL ▸ hkl)

/-- **The ends lie beyond the marked point.**  Over the half-plane with one marked point, every end
of a diagram that represents a link lies below this point. -/
theorem ends_below {b : EuclideanHalfSpace 2} {L : MarkedLink (𝓡∂ 2) {b}} {D : SurfaceDiagram {b}}
    (h : IsDrawnBy halfPlaneOrientation L D) {x : EuclideanHalfSpace 2} (hx : x ∈ D.carrier)
    (hb : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) : x.1 1 < b.1 1 := by
  obtain ⟨φ, hφ, -, he⟩ := h.exists_push_ends
  have hm : x ∈ D.carrier ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := ⟨hx, hb⟩
  rw [he] at hm
  obtain ⟨⟨_, k⟩, ⟨-, rfl⟩, rfl⟩ := hm
  exact (push_lt_push hφ rfl (lt_add_one k)).2

/-- **An arc that represents no link.**  The arc of parabola with the ends `(0, 9)` and `(0, 11)` on
the boundary line of the half-plane, whose only marked point is `(0, 5)`, represents no link. -/
theorem not_isDrawnBy_highArc (L : MarkedLink (𝓡∂ 2) B₀) :
    ¬ IsDrawnBy halfPlaneOrientation L highArc := by
  intro h
  have h9 : bpt 9 ∈ highArc.carrier := by
    show (bpt 9).1 0 = 1 - ((bpt 9).1 1 - 10) ^ 2
    rw [bpt_val_zero, bpt_val_one]
    norm_num
  have h5 : (9 : ℝ) < 5 :=
    ends_below h h9 ((Manifold.HalfPlaneCollar.mem_boundary_iff _).2 (bpt_val_zero 9))
  norm_num at h5

end Example

end MixedLemmas.SkeinDrawnLinkSanity
