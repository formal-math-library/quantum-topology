/-
Tests for `Canon.Published3.ProperLink.Immersion`: proper immersions of arcs and circles.
-/
import Canon.Published3.ProperLink.Immersion
import Canon.Lemmas.Links3.ProperLink.Immersion
import Canon.Lemmas.Links3.ProperLink.TangentArc
import Canon.Lemmas.Clasper.SingularLink
import Canon.Lemmas.Knot.NonSmoothCurve
import Canon.Lemmas.Manifold.KinkedPlane
import Canon.Lemmas.Manifold.TwoOriginLine

namespace Published3.ProperLink.Sanity

open scoped Manifold ContDiff
open Clasper

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}

/-- The curves of a link of a pattern are a proper immersion. -/
theorem isProperImmersion_link {P : Fin a × Bool → M} (γ : Link I M P c) :
    IsProperImmersion I γ.curves where
  isManifold := γ.isManifold
  t2Space := γ.t2Space
  eq_of_sameParam _ _ := γ.curves_eq_of_sameParam
  contMDiff_arc := γ.arc_contMDiff
  contMDiff_circle := γ.toLink.contMDiff
  velocity_ne_zero := γ.velocity_curves_ne_zero
  isProper := γ.isProper_curves

/-- Links are exactly the injective proper immersions. -/
theorem exists_link_iff (S : CurveParam a c → M) :
    (∃ (P : Fin a × Bool → M) (γ : Link I M P c), γ.curves = S) ↔
      IsProperImmersion I S ∧ ∀ x y, S x = S y → SameParam x y := by
  constructor
  · rintro ⟨P, γ, rfl⟩
    exact ⟨isProperImmersion_link γ, fun x y => γ.curves_eq_iff.1⟩
  · rintro ⟨h, hinj⟩
    have := h.isManifold
    have := h.t2Space
    exact ⟨fun e => S (Sum.inl (e.1, if e.2 then 1 else 0)), Link.exists_curves_eq h.contMDiff_arc
      h.contMDiff_circle h.velocity_ne_zero h.isProper
      (fun x y => ⟨hinj x y, h.eq_of_sameParam x y⟩) fun i => ⟨rfl, rfl⟩⟩

/-- The curves of a singular link are a proper immersion. -/
theorem isProperImmersion_singularLink {P : Fin a × Bool → M} (γ : SingularLink I M P c) :
    IsProperImmersion I γ.curves where
  isManifold := γ.isManifold
  t2Space := γ.t2Space
  eq_of_sameParam := γ.curves_eq_of_sameParam
  contMDiff_arc := γ.arc_contMDiff
  contMDiff_circle := γ.circle_contMDiff
  velocity_ne_zero := γ.velocity_ne_zero
  isProper := γ.isProper

/-- A proper immersion is a singular link exactly when the arcs end in different points, finitely
many points are the image of two points of the source and none of three, and the two strands
through such a point are not tangent. -/
theorem exists_singularLink_iff (S : CurveParam a c → M) :
    (∃ (P : Fin a × Bool → M) (γ : SingularLink I M P c), γ.curves = S) ↔
      IsProperImmersion I S ∧
        (Function.Injective fun e : Fin a × Bool => S (Sum.inl (e.1, if e.2 then 1 else 0))) ∧
        {p | ∃ x y, ¬ SameParam x y ∧ S x = p ∧ S y = p}.Finite ∧
        (∀ x y z, S x = S y → S y = S z → SameParam x y ∨ SameParam y z ∨ SameParam x z) ∧
        ∀ x y, ¬ SameParam x y → S x = S y →
          LinearIndependent ℝ ![velocity I S x, velocity I S y] := by
  constructor
  · rintro ⟨P, γ, rfl⟩
    refine ⟨isProperImmersion_singularLink γ, ?_, ?_, γ.sameParam_of_eq,
      γ.linearIndependent_velocity⟩
    · convert γ.pattern_injective using 1
      funext e
      exact γ.curves_endPoint e
    · exact γ.doublePoints.finite_toSet.subset fun p hp => (γ.mem_doublePoints p).2 hp
  · rintro ⟨h, hends, hfin, htriple, hli⟩
    have := h.isManifold
    have := h.t2Space
    exact ⟨fun e => S (Sum.inl (e.1, if e.2 then 1 else 0)),
      { curves := S
        doublePoints := hfin.toFinset
        curves_eq_of_sameParam := h.eq_of_sameParam
        arc_contMDiff := h.contMDiff_arc
        circle_contMDiff := h.contMDiff_circle
        velocity_ne_zero := h.velocity_ne_zero
        isProper := h.isProper
        arc_zero := fun _ => rfl
        arc_one := fun _ => rfl
        pattern_injective := hends
        mem_doublePoints := fun p => hfin.mem_toFinset
        sameParam_of_eq := htriple
        linearIndependent_velocity := hli }, rfl⟩

/-- The empty system is a proper immersion exactly when the ambient space is a Hausdorff smooth
manifold. -/
theorem isProperImmersion_empty_iff (S : CurveParam 0 0 → M) :
    IsProperImmersion I S ↔ IsManifold I ∞ M ∧ T2Space M :=
  ⟨fun h => ⟨h.isManifold, h.t2Space⟩, fun h =>
    { isManifold := h.1
      t2Space := h.2
      eq_of_sameParam := fun x => x.elim (fun p => p.1.elim0) fun p => p.1.elim0
      contMDiff_arc := fun i => i.elim0
      contMDiff_circle := fun j => j.elim0
      velocity_ne_zero := fun x => x.elim (fun p => p.1.elim0) fun p => p.1.elim0
      isProper := ⟨fun i => i.elim0, fun i => i.elim0, fun j => j.elim0⟩ }⟩

/-- A proper immersion in a manifold without boundary has no arcs. -/
theorem arcs_eq_zero [BoundarylessManifold I M] {S : CurveParam a c → M}
    (h : IsProperImmersion I S) : a = 0 := by
  by_contra ha
  have h1 := (h.isProper.1 ⟨0, Nat.pos_of_ne_zero ha⟩ 0).2 (Or.inl rfl)
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h1
  exact h1

end General

/-! ### Charted spaces that are not Hausdorff smooth manifolds -/

/-- In the plane with two incompatible charts there is no proper immersion, not even the empty
one. -/
theorem not_isProperImmersion_kinkedPlane {a c : ℕ} (S : CurveParam a c → KinkedPlane) :
    ¬ IsProperImmersion 𝓘(ℝ, ℝ × ℝ) S :=
  fun h => KinkedPlane.not_isManifold h.isManifold

/-- In the line with two origins there is no proper immersion, not even the empty one. -/
theorem not_isProperImmersion_twoOriginLine {a c : ℕ} (S : CurveParam a c → TwoOriginLine) :
    ¬ IsProperImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) S :=
  fun h => TwoOriginLine.not_t2Space h.t2Space

/-! ### Closed curves in a normed space -/

section ClosedCurve

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A closed curve in a normed space is a proper immersion exactly when it is smooth, has the
period `2π`, and has a derivative without zeros. -/
theorem isProperImmersion_closedCurve_iff (g : ℝ → F) :
    IsProperImmersion 𝓘(ℝ, F) (closedCurve g) ↔
      ContDiff ℝ ∞ g ∧ Function.Periodic g (2 * Real.pi) ∧ ∀ s, deriv g s ≠ 0 := by
  constructor
  · intro h
    refine ⟨(h.contMDiff_circle 0).contDiff, (closedCurve_eq_of_sameParam_iff g).1
      h.eq_of_sameParam, fun s hs => h.velocity_ne_zero (Sum.inr (0, s)) ?_⟩
    rw [velocity_closedCurve, hs]
  · rintro ⟨hg, hper, hd⟩
    exact
      { isManifold := inferInstance
        t2Space := inferInstance
        eq_of_sameParam := (closedCurve_eq_of_sameParam_iff g).2 hper
        contMDiff_arc := fun i => i.elim0
        contMDiff_circle := fun j => hg.contMDiff
        velocity_ne_zero := by
          rintro (p | ⟨j, s⟩)
          · exact p.1.elim0
          · rw [velocity_closedCurve]
            exact hd s
        isProper := isProper_of_boundaryless _ }

end ClosedCurve

/-- The figure-eight curve `s ↦ (cos s, sin 2s, 0)` is a proper immersion. -/
theorem isProperImmersion_figureEight :
    IsProperImmersion (𝓡 3) (closedCurve (Vassiliev.figureEight 0)) :=
  (isProperImmersion_closedCurve_iff _).2 ⟨Vassiliev.contDiff_figureEight_right 0,
    Vassiliev.periodic_figureEight 0, Vassiliev.deriv_figureEight_ne_zero 0⟩

/-- The figure-eight curve crosses itself, so it is not the curve of a link. -/
theorem not_exists_link_figureEight :
    ¬ ∃ (P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3))
      (γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 1),
      γ.curves = closedCurve (Vassiliev.figureEight 0) := by
  rintro ⟨P, γ, h⟩
  refine not_sameParam_figureEightA_B 0 (γ.curves_eq_iff.1 ?_)
  rw [h]
  exact Vassiliev.figureEight_zero_double

/-- The astroid `s ↦ (cos³ s, sin³ s, 0)` is not a proper immersion: its velocity vanishes at the
cusps. -/
theorem not_isProperImmersion_astroid :
    ¬ IsProperImmersion (𝓡 3) (closedCurve Knot.astroidCurve) := fun h =>
  ((isProperImmersion_closedCurve_iff _).1 h).2.2 0 Knot.deriv_astroidCurve_zero

/-- The curve `s ↦ (cos s, sin s, sin s |sin s|)` is not a proper immersion: it is continuously
differentiable, but not smooth. -/
theorem not_isProperImmersion_roughCircle :
    ¬ IsProperImmersion (𝓡 3) (closedCurve Knot.roughCircle) := fun h =>
  Knot.not_contDiff_roughCircle ((isProperImmersion_closedCurve_iff _).1 h).1

/-- A line, which does not close up, is not a proper immersion of the circle. -/
theorem not_isProperImmersion_line : ¬ IsProperImmersion 𝓘(ℝ, ℝ) (closedCurve fun s : ℝ => s) :=
  fun h => by
    have h1 := ((isProperImmersion_closedCurve_iff _).1 h).2.1 0
    simp at h1

/-! ### Arcs -/

section Arcs

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Any finite family of graphs of smooth functions on the interval is a proper immersion in
`F × [0, 1]`, however they meet. -/
theorem isProperImmersion_graphSystem (q : Fin n → ℝ → F) (hq : ∀ i, ContDiff ℝ ∞ (q i)) :
    IsProperImmersion (𝓘(ℝ, F).prod (𝓡∂ 1)) (graphSystem q) where
  isManifold := inferInstance
  t2Space := inferInstance
  eq_of_sameParam := graphSystem_eq_of_sameParam q
  contMDiff_arc := contMDiff_graphSystem_arc q hq
  contMDiff_circle j := j.elim0
  velocity_ne_zero := velocity_graphSystem_ne_zero q fun i => (hq i).differentiable (by simp)
  isProper := isProper_graphSystem q

/-- Three strands through one point are a proper immersion that is not a singular link. -/
theorem isProperImmersion_tripleCrossing (v : Fin 3 → ℂ) :
    IsProperImmersion (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (graphSystem (fanStrand (fun t => t - 1 / 2) v)) ∧
      ¬ ∃ (P : Fin 3 × Bool → ℂ × unitInterval)
        (γ : SingularLink (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval) P 0),
        γ.curves = graphSystem (fanStrand (fun t => t - 1 / 2) v) := by
  refine ⟨isProperImmersion_graphSystem _ fun i =>
    contDiff_fanStrand (contDiff_id.sub contDiff_const) v i, ?_⟩
  rintro ⟨P, γ, hγ⟩
  have h : ∀ i, γ.curves (Sum.inl (i, halfTime)) = ((0 : ℂ), halfTime) := fun i => by
    rw [hγ, graphSystem_inl]
    simp [fanStrand, halfTime]
  rcases γ.sameParam_of_eq (Sum.inl (0, halfTime)) (Sum.inl (1, halfTime)) (Sum.inl (2, halfTime))
      ((h 0).trans (h 1).symm) ((h 1).trans (h 2).symm) with h1 | h1 | h1 <;>
    exact absurd (congrArg Prod.fst (sameParam_inl_inl.1 h1)) (by decide)

end Arcs

/-- The graph of `t ↦ 1/2 + (t - 1/2)/2 + (t - 1/2) |t - 1/2|` over the interval is not a proper
immersion: it is continuously differentiable, but not smooth. -/
theorem not_isProperImmersion_roughGraph :
    ¬ IsProperImmersion (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) roughGraph :=
  fun h => not_contMDiff_roughGraph (h.contMDiff_arc 0)

/-- The arc `t ↦ (t, 3t² - 2t³)` in the strip `ℝ × [0, 1]` is not a proper immersion: it is tangent
to the boundary at its end points. -/
theorem not_isProperImmersion_tangentArc :
    ¬ IsProperImmersion (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) tangentArc := fun h => by
  obtain ⟨f, hf, h0, hd⟩ := h.isProper.2.1 0 0 (Or.inl rfl)
  exact hd (mfderiv_comp_tangentArc hf h0)

/-- A segment in the real line is not a proper immersion: it does not end on the boundary. -/
theorem not_isProperImmersion_segment : ¬ IsProperImmersion 𝓘(ℝ, ℝ) unitSegment :=
  fun h => one_ne_zero (arcs_eq_zero h)

end Published3.ProperLink.Sanity
