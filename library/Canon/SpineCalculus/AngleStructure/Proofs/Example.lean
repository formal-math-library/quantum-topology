import Canon.Bridge.Proofs.TuraevViro.ExteriorDouble
import Canon.Bridge.Proofs.TuraevViro.FigureEightIdeal
import Canon.SpineCalculus.AngleStructure.Statements
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.EuclideanOrientationPair
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# An example for the 1-efficiency of strict angle structures

The exterior of the figure-eight knot is a compact oriented manifold bounded by one torus, and its
triangulation by two regular ideal tetrahedra has all angles `π / 3`.  So the hypotheses of
`SpineCalculus.isOneEfficient_of_strictAngleStructure` hold together.

## Main results

* `SpineCalculus.exists_strictAngleStructure_figureEightExterior`
-/

open Set Metric Topology Function
open scoped Manifold
open Canon.UpperHalfSpace3.FigureEight TuraevViro Knot

noncomputable section

namespace SpineCalculus

/-- When six edges of tetrahedra meet at every edge, all angles `π / 3` make a strict angle
structure. -/
theorem nonempty_strictAngleStructure_of_valence_six {M : Type*} [TopologicalSpace M]
    (T : GluedTetrahedra M)
    (h6 : ∀ e : T.Edge, ∀ [DecidableEq T.Edge], 
      (Finset.univ.filter fun x : T.Tet × TetEdge => T.edge x.1 x.2 = e).card = 6) :
    Nonempty (StrictAngleStructure T) := by
  classical
  have := Real.pi_pos
  refine ⟨⟨fun _ _ => Real.pi / 3, fun _ _ => ⟨by positivity, by linarith⟩, fun _ _ _ _ => rfl,
    fun t a => ?_, fun e => ?_⟩⟩
  · have : (Finset.univ.filter fun s : TetEdge => a ∈ s.1).card = 3 := by revert a; decide +kernel
    simp [this]; ring
  · have h := h6 e
    rw [Finset.card_filter, Fintype.sum_prod_type] at h
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul]
    have : (∑ t, ((Finset.univ.filter fun s : TetEdge => T.edge t s = e).card : ℝ)) = 6 := by
      rw [← Nat.cast_sum]; simp only [Finset.card_filter]; exact_mod_cast h
    rw [this]; ring

/-- A space whose interior is an open subset of `ℝ³` is orientable. -/
theorem nonempty_orientation_of_interior_isOpenEmbedding {M : Type} [TopologicalSpace M]
    (g : ↥(TopManifold.manifoldInterior 3 M) → EuclideanSpace ℝ (Fin 3)) (hg : IsOpenEmbedding g) :
    Nonempty (TopManifold.Orientation 3 M) := by
  have : T2Space ↥(TopManifold.manifoldInterior 3 M) := hg.isEmbedding.t2Space
  obtain ⟨ν⟩ := TopManifold.ROrientation.nonempty_euclideanSpace ℤ 3
  obtain ⟨σ, -⟩ := TopManifold.ROrientation.exists_map_eq g hg ν
  refine ⟨⟨fun x => σ.toFun x, fun x => ?_⟩⟩
  have : Nonempty ↥(TopManifold.manifoldInterior 3 M) := ⟨x⟩
  obtain ⟨e, hx, het⟩ := AlgebraicTopology.exists_chart_target_eq_univ
    (hg.toOpenPartialHomeomorph g) (x := x) (Set.mem_univ x)
  obtain ⟨r, hr, μB, hB, hμB⟩ := AlgebraicTopology.homologyAlong.exists_ball_of_isLocallyConsistent
    ℤ σ.isLocallyConsistent (fun y => (σ.toFun y).span_eq_top) e hx
  exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

/-- The deep orbits of the figure-eight orbit space are the exterior of every tube of the knot. -/
theorem nonempty_deepCore_homeomorph_exterior (T : Knot.Tube Knot.figureEight.toSphere) :
    Nonempty (deepCore ≃ₜ T.exterior) := by
  obtain ⟨T₀, -, -, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere
    Knot.figureEight.toSphere isOpen_univ (Set.subset_univ _)
  have him : Knot.figureEight.toPeriodOne.image = Canon.KnotExample.eightKnot.image := by
    refine Set.iUnion_congr fun i => congrArg Set.range (funext fun t => ?_)
    show figureEightCurve (2 * Real.pi * t) = Canon.KnotExample.eightCurve t
    simp only [Canon.KnotExample.eightCurve, Canon.KnotExample.eightRadius, figureEightCurve]
    ring_nf
  have hcar : Knot.figureEight.toSphere.carrier = Canon.KnotExample.eightKnot.sphereImage := by
    rw [← Link.sphereImage_toPeriodOne, Canon.Link.sphereImage, Canon.Link.sphereImage, him]
  have hcore : (range fun z => T₀.circleTube 0 (z, 0)) = Canon.KnotExample.eightKnot.sphereImage :=
    (T₀.range_circleTube_core 0).trans (Tube.range_eq_carrier.trans hcar)
  obtain ⟨e⟩ := Hyperbolic.nonempty_eightKnot_compl_homeomorph_orbitSpace
  have hΦ : IsOpenEmbedding (Subtype.val ∘ e.symm) := IsOpenEmbedding.comp
    (IsOpen.isOpenEmbedding_subtypeVal (hcar ▸ T₀.tubeCore_solidTorus ▸
      (isCompact_range (T₀.isTube_solidTorus.isEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const :
          Continuous Canon.SolidTorus.core))).isClosed.isOpen_compl))
    e.symm.isOpenEmbedding
  obtain ⟨f₃, hf₃, hcore₃, ⟨h⟩⟩ := exists_deepCore_homeomorph_exterior
    (T₀.isOpenEmbedding_circleTube 0) hΦ (by
      rw [e.symm.surjective.range_comp, Subtype.range_coe, hcore])
  obtain ⟨h'⟩ := Canon.IsTube.nonempty_homeomorph_knotExterior_of_isSmoothTube
    ⟨f₃, hf₃, fun _ => rfl⟩ T₀.isSmoothTube_solidTorus (hcore₃ : _ = _)
  obtain ⟨h''⟩ := T.nonempty_homeomorph_exterior_figureEight (Link.IsotopicB.refl _) T₀
  exact ⟨((h.trans h').trans (Homeomorph.setCongr T₀.knotExterior_solidTorus)).trans h''.symm⟩

/-- One gluing of edges in the two tetrahedra of the figure-eight knot. -/
abbrev coreAdj (x y : Fin 2 × TetEdge) : Prop :=
  ∃ f : Fin 4, x.1 = 0 ∧ f ∉ x.2.1 ∧ y.1 = 1 ∧ y.2.1 = x.2.1.image (pairingPerm f)

/-- A set of edges with their neighbours. -/
def coreGrow (S : Finset (Fin 2 × TetEdge)) : Finset (Fin 2 × TetEdge) :=
  Finset.univ.filter fun y => y ∈ S ∨ ∃ x ∈ S, coreAdj x y ∨ coreAdj y x

/-- The edges glued to a given one. -/
def coreClass (x : Fin 2 × TetEdge) : Finset (Fin 2 × TetEdge) := coreGrow^[5] {x}

/-- Every edge is glued to six, itself among them, and their set is closed under gluing. -/
theorem coreClass_spec :
    ∀ x, (coreClass x).card = 6 ∧ x ∈ coreClass x ∧ coreGrow (coreClass x) = coreClass x := by
  decide +kernel

/-- The edges of the set of an edge are glued to it. -/
theorem eqvGen_of_mem_coreClass (x y : Fin 2 × TetEdge) (h : y ∈ coreClass x) :
    Relation.EqvGen coreAdj x y := by
  have key : ∀ n y, y ∈ coreGrow^[n] {x} → Relation.EqvGen coreAdj x y := by
    intro n
    induction n with
    | zero => intro y hy; rw [show y = x by simpa using hy]; exact .refl _
    | succ n ih =>
      intro y hy
      rw [Function.iterate_succ_apply', coreGrow, Finset.mem_filter] at hy
      rcases hy.2 with h | ⟨z, hz, h | h⟩
      · exact ih _ h
      · exact (ih z hz).trans _ _ _ (.rel _ _ h)
      · exact (ih z hz).trans _ _ _ (.symm _ _ (.rel _ _ h))
  exact key 5 y h

/-- The edges glued to an edge are those of its set. -/
theorem eqvGen_iff_mem_coreClass (x y : Fin 2 × TetEdge) :
    Relation.EqvGen coreAdj x y ↔ y ∈ coreClass x := by
  refine ⟨fun h => ?_, eqvGen_of_mem_coreClass x y⟩
  suffices key : ∀ a b, Relation.EqvGen coreAdj a b → (a ∈ coreClass x ↔ b ∈ coreClass x) from
    (key x y h).1 (coreClass_spec x).2.1
  intro a b hab
  induction hab with
  | rel a b hr =>
    have e := (coreClass_spec x).2.2
    constructor <;> intro hm <;> rw [← e, coreGrow, Finset.mem_filter] <;>
      exact ⟨Finset.mem_univ _, Or.inr ⟨_, hm, by first | exact Or.inl hr | exact Or.inr hr⟩⟩
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The hypotheses hold together.**  A compact oriented manifold bounded by one torus has an
ideal triangulation with a strict angle structure: the exterior of the figure-eight knot. -/
theorem exists_strictAngleStructure_figureEightExterior :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
    (_ : ChartedSpace (EuclideanHalfSpace 3) M), Nonempty (TopManifold.Orientation 3 M) ∧
    Nonempty (Manifold3.BoundaryTori M 1) ∧
    ∃ T : GluedTetrahedra M, T.IsIdeal ∧ Nonempty (StrictAngleStructure T) := by
  obtain ⟨T, -, -, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere
    Knot.figureEight.toSphere isOpen_univ (Set.subset_univ _)
  obtain ⟨cs, hM, o, hbd⟩ := T.exists_orientedAtlas
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  refine ⟨T.exterior, inferInstance, inferInstance, this, cs, ?_, ?_, ?_⟩
  · have hint : TopManifold.manifoldInterior 3 T.exterior = (range T.exteriorPoint)ᶜ := by
      rw [← hbd, ← TopManifold.boundary_eq_modelBoundary]
      exact Set.ext fun _ => ⟨fun h => h, fun h _ => h⟩
    have hc : Continuous T.solidTorus := (T.isOpenEmbedding_circleTube 0).continuous.comp
        (by fun_prop : Continuous fun p : Canon.SolidTorus => (p.1, (p.2 : ℂ)))
    have hopen : IsOpen (range T.solidTorus)ᶜ := (isCompact_range hc).isClosed.isOpen_compl
    have himg : range (fun x : ↥(TopManifold.manifoldInterior 3 T.exterior) =>
        ((x : T.exterior) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = (range T.solidTorus)ᶜ := by
      ext x
      rw [Set.mem_range]
      constructor
      · rintro ⟨⟨⟨y, hy⟩, hyi⟩, rfl⟩ ⟨⟨z, w⟩, hp⟩
        rw [hint] at hyi
        rcases (mem_closedBall_zero_iff.1 w.2).lt_or_eq with h | h
        · rw [← T.knotExterior_solidTorus] at hy
          refine hy ?_
          simp only [iUnion_const]
          exact ⟨(z, w), h, hp⟩
        · exact hyi ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 h⟩), Subtype.ext hp⟩
      · intro hx
        have hy : x ∈ T.exterior := by
          rw [← T.knotExterior_solidTorus]
          intro h
          simp only [iUnion_const] at h
          obtain ⟨p, -, hp⟩ := h
          exact hx ⟨p, hp⟩
        refine ⟨⟨⟨x, hy⟩, ?_⟩, rfl⟩
        rw [hint]
        rintro ⟨p, hp⟩
        exact hx ⟨_, congrArg Subtype.val hp⟩
    obtain ⟨P, hP⟩ : ∃ P, P ∈ range T.solidTorus := ⟨_, mem_range_self ((1 : Circle), ⟨0, by simp⟩)⟩
    let j : ↥(TopManifold.manifoldInterior 3 T.exterior) →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      fun x => ((x : T.exterior) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    have hemb : IsOpenEmbedding j :=
      ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, himg ▸ hopen⟩
    have hsrc : ∀ x, j x ∈ (stereographic' 3 P).source := fun x => by
      rw [stereographic'_source]
      exact fun h => himg.le (mem_range_self x) (show j x ∈ range T.solidTorus by
        rw [show j x = P from h]
        exact hP)
    have hj' : IsOpenEmbedding (fun x => (⟨j x, hsrc x⟩ : (stereographic' 3 P).source)) :=
      IsOpenEmbedding.of_comp _ (stereographic' 3 P).open_source.isOpenEmbedding_subtypeVal hemb
    exact nonempty_orientation_of_interior_isOpenEmbedding _
      ((stereographic' 3 P).isOpenEmbedding_restrict.comp hj')
  · refine ⟨⟨fun _ => T.exteriorPoint, fun _ => ?_, fun i j h => absurd (Subsingleton.elim i j) h,
      by rw [iUnion_const, hbd]⟩⟩
    have hc : Continuous T.exteriorPoint :=
      ((T.isOpenEmbedding_circleTube 0).continuous.comp
        (by fun_prop : Continuous fun p : Canon.Torus => (p.1, (p.2 : ℂ)))).subtype_mk _
    refine (hc.isClosedEmbedding fun p q h => ?_).isEmbedding
    have h2 := (T.isOpenEmbedding_circleTube 0).injective (congrArg Subtype.val h)
    exact Prod.ext (Prod.ext_iff.1 h2).1 (Subtype.ext (Prod.ext_iff.1 h2).2)
  · obtain ⟨e⟩ := nonempty_deepCore_homeomorph_exterior T
    obtain ⟨e₀⟩ := nonempty_homeomorph_deepCore
    let G : GluedTetrahedra T.exterior :=
      { Tet := Fin 2
        Face := Fin 4
        side := coreSide
        perm := pairingEquiv
        perm_apex := fun f => (pairingEquiv_apply f f).trans (pairing_spec f).2.1
        ideal := fun _ _ => True
        ideal_perm := fun _ _ _ => Iff.rfl
        homeo := e₀.trans e }
    have hstep : ∀ x y, G.EdgeStep x y ↔ coreAdj x y := fun x y => by
      show (∃ f : Fin 4, _) ↔ ∃ f : Fin 4, _
      refine exists_congr fun f => ?_
      have h1 : coreSide (f, false) = (0, f) := by revert f; decide +kernel
      have h2 : (coreSide (f, true)).1 = 1 := by revert f; decide +kernel
      show x.1 = (coreSide (f, false)).1 ∧ (coreSide (f, false)).2 ∉ x.2.1 ∧
        y.1 = (coreSide (f, true)).1 ∧ y.2.1 = x.2.1.image (pairingEquiv f) ↔ _
      rw [h1, h2]
      rfl
    have hrel : G.EdgeStep = coreAdj := funext fun x => funext fun y => propext (hstep x y)
    refine ⟨G, ⟨fun _ _ => trivial, ?_⟩,
      nonempty_strictAngleStructure_of_valence_six G fun q _ => ?_⟩
    · rintro ⟨t, b, c, hbc, h⟩
      have hswap : ∀ (t : Fin 2) (b c : Fin 4), b ≠ c →
          decide ((t, b, c) ∈ forwardEdges) ≠ decide ((t, c, b) ∈ forwardEdges) := by decide +kernel
      have hdata : ∀ f b c : Fin 4, b ≠ f → c ≠ f →
          decide ((0, b, c) ∈ forwardEdges) =
            decide ((1, pairingPerm f b, pairingPerm f c) ∈ forwardEdges) := by decide +kernel
      refine hswap t b c hbc ?_
      suffices key : ∀ x y, Relation.EqvGen G.DirectedEdgeStep x y →
          decide (x ∈ forwardEdges) = decide (y ∈ forwardEdges) from key _ _ h
      intro x y hxy
      induction hxy with
      | rel x y hr =>
        obtain ⟨f, hx, hb, hc, rfl⟩ := hr
        obtain ⟨i, b, c⟩ := x
        obtain rfl : i = 0 := hx
        exact hdata f b c hb hc
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · obtain ⟨x, rfl⟩ := Quot.exists_rep q
      refine (congrArg Finset.card (Finset.ext fun y => ?_)).trans (coreClass_spec x).1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← eqvGen_iff_mem_coreClass x y]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact hrel ▸ (Quot.eqvGen_exact (show Quot.mk G.EdgeStep y = Quot.mk _ x from h)).symm _ _
      · exact Quot.eqvGen_sound (hrel.symm ▸ h.symm _ _)


end SpineCalculus

end
