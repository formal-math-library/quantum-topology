/-
Sheared surfaces cut their circles in regular arcs.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.ShearArc
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.ShearEmbedding

/-!
# The pattern of a sheared surface

Read through the shear with the families of its arcs, a triangulated surface cuts its circles in
regular arcs of class `C¹`.

## Main results

* `ShortProofs.TuraevViroExtended.Vectors.exists_regularPattern`
-/

open Function Set AbstractSimplicialComplex BordismB TuraevViro TuraevViro.Surfaces
open ShortProofs.TuraevViro (eq_of_isCirclePoint)
open scoped Manifold ContDiff unitInterval

noncomputable section

/-- A narrow shear keeps the carrier of every point. -/
theorem TuraevViro.Surfaces.IsNarrowShear.apply_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (V × V)} {F : V × V → ℝ → ℝ → ℝ} (h : IsNarrowShear E F)
    (K : AbstractSimplicialComplex V) {y : V → ℝ} (hy : y ∈ K.stdRealization) (v : V) :
    shearMap E F y v = 0 ↔ y v = 0 := by
  induction E using Finset.induction_on with
  | empty => simp [shearMap]
  | insert p E hp ih =>
    have h' := h.mono (Finset.subset_insert p E)
    obtain ⟨e, he⟩ := h'.exists_homeomorph K
    obtain ⟨s, hs, hes⟩ := mem_iUnion₂.1 (e ⟨y, hy⟩).2
    rw [he] at hes
    rw [map_insert hp h hy, (h.isShear K (Finset.mem_insert_self p E)).apply_eq_zero_iff hs hes,
      ih h']

namespace ShortProofs.TuraevViroExtended.Vectors

variable {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
  (T : SurfaceTriangulation reversed S p)

/-- **The arc of an edge on the circles.** -/
theorem exists_edgeArc {q : Fin T.triangulation.numVertices × Fin T.triangulation.numVertices}
    (hq : q.1 ≠ q.2) (h : T.OnCircles {q.1, q.2}) :
    ∃ γ : I → N.carrier, Continuous γ ∧ Injective γ ∧ edgeGraph T q = arcGraph γ ∧
      ∀ s, T.IsCirclePoint (edgePoint q s) (γ s) := by
  choose γ m hm using exists_isCirclePoint_edgePoint h
  refine ⟨γ, ?_, fun s t hst => ?_, Set.ext fun x => (mem_edgeGraph_iff hq).trans ?_,
    fun s => ⟨m s, hm s⟩⟩
  · refine ((continuous_circlePoint (S := S)).isClosedEmbedding
      injective_circlePoint).isEmbedding.continuous_iff.2 ?_
    refine Continuous.congr ?_ hm
    refine T.triangulation.toHomeomorph.continuous.comp (Continuous.subtype_mk
      (continuous_pi fun v => ?_) m)
    simp only [coe_edgePoint, Pi.add_apply, Pi.single_apply]
    split_ifs <;> fun_prop
  · have h₁ := congrArg Subtype.val (T.triangulation.toHomeomorph.injective
      ((hm s).trans ((congrArg (fun y => S.outCollar (⟨0, le_rfl⟩, y)) hst).trans (hm t).symm)))
    have h₂ := congrFun h₁ q.2
    simp only [coe_edgePoint] at h₂
    exact Subtype.ext (by simpa [hq.symm] using h₂)
  · exact ⟨fun ⟨s, hs, hy⟩ => ⟨s, Prod.ext hs (eq_of_isCirclePoint ⟨m s, hm s⟩ hy)⟩,
      fun ⟨s, hs⟩ => hs ▸ ⟨s, rfl, m s, hm s⟩⟩

/-- The shear moves a point of an edge on the circles along it. -/
theorem circleShear_edgePoint (Φ : Set (ℝ × N.carrier) → {F : ℝ → ℝ → ℝ // IsNarrow F})
    {q : Fin T.triangulation.numVertices × Fin T.triangulation.numVertices} (hq : q ∈ circleEdges T)
    (s : I) (hs : (edgePoint q s : Fin T.triangulation.numVertices → ℝ) ∈
      T.triangulation.complex.stdRealization) :
    ∃ t : I, (t : ℝ) = (Φ (edgeGraph T q)).1 0 s ∧
      (circleShear Φ T ⟨_, hs⟩ : Fin T.triangulation.numVertices → ℝ) = edgePoint q t := by
  have hF := (Φ (edgeGraph T q)).2
  refine ⟨⟨(Φ (edgeGraph T q)).1 0 s, (hF.map_zero 0).ge.trans ((hF.strictMono 0).monotone s.2.1),
    ((hF.strictMono 0).monotone s.2.2).trans (hF.map_one 0).le⟩, rfl, ?_⟩
  exact (coe_circleShear Φ T _).trans ((isNarrowShear_circleEdges Φ T).map_edge hq s)

/-- **The sheared surface cuts its circles in regular arcs.** -/
theorem exists_regularPattern {q : N.carrier → Circle} (hq : HasPlacedArcs q) :
    ∃ (B : TriangulationB N.carrier)
      (j : Fin B.numVertices → Fin T.triangulation.numVertices), B.IsOfClass (𝓡 1) 1 ∧
      StrictMono j ∧ ∀ y : B.complex.stdRealization,
        (sheared (fun A => arcFamily (Prod.map id q '' A)) T).IsCirclePoint
          (stdSimplex.map j ⟨y, B.complex.realization_subset_stdSimplex y.2⟩)
          (B.toHomeomorph y) := by
  classical
  set Φ : Set (ℝ × N.carrier) → {F : ℝ → ℝ → ℝ // IsNarrow F} :=
    fun A => arcFamily (Prod.map id q '' A) with hΦ
  obtain ⟨B, j, hj, hpt⟩ : ∃ (B : TriangulationB N.carrier)
      (j : Fin B.numVertices → Fin T.triangulation.numVertices), StrictMono j ∧
      ∀ y : B.complex.stdRealization, (sheared Φ T).IsCirclePoint
        (stdSimplex.map j ⟨y, B.complex.realization_subset_stdSimplex y.2⟩) (B.toHomeomorph y) :=
    exists_restriction (sheared Φ T)
  refine ⟨B, j, isOfClass_of_edges fun r hr => ?_, hj, hpt⟩
  obtain ⟨-, hlt, hf⟩ := Finset.mem_filter.1 hr
  have hR : ∀ s, (edgePoint r s : Fin B.numVertices → ℝ) ∈ B.complex.stdRealization := fun s =>
    closedFace_subset_realization B.complex hf ⟨(edgePoint r s).2, fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      show (edgePoint r s : Fin B.numVertices → ℝ) v = 0
      simp [coe_edgePoint, hv.1, hv.2]⟩
  have hpt' : ∀ s, ∃ hs, T.triangulation.toHomeomorph (circleShear Φ T
      ⟨(edgePoint (Prod.map j j r) s : Fin T.triangulation.numVertices → ℝ), hs⟩) =
        S.outCollar (⟨0, le_rfl⟩, B.toHomeomorph ⟨_, hR s⟩) := fun s =>
    map_edgePoint j r s ▸ hpt ⟨_, hR s⟩
  have hc : T.OnCircles {j r.1, j r.2} := by
    obtain ⟨hs, he⟩ := hpt' ⟨1 / 2, by norm_num, by norm_num⟩
    refine ⟨⟨_, T.triangulation.complex.realization_subset_stdSimplex (circleShear Φ T ⟨_, hs⟩).2⟩,
      _, ⟨_, he⟩, fun v hv => ?_⟩
    refine lt_of_le_of_ne ((T.triangulation.complex.realization_subset_stdSimplex
      (circleShear Φ T ⟨_, hs⟩).2).1 v) fun h0 => ?_
    have h1 := ((isNarrowShear_circleEdges Φ T).apply_eq_zero_iff T.triangulation.complex hs v).1
      ((congrFun (coe_circleShear Φ T ⟨_, hs⟩) v).symm.trans h0.symm)
    have hne : j r.1 ≠ j r.2 := (hj hlt).ne
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [coe_edgePoint, hne, hne.symm] at h1
    norm_num at h1
  have hq' : Prod.map j j r ∈ circleEdges T := mem_circleEdges.2 ⟨hj hlt, hc⟩
  obtain ⟨γ, hγ, hγi, hG, hγT⟩ := exists_edgeArc T (q := Prod.map j j r) (hj hlt).ne hc
  obtain ⟨g, hg, hgd, hgs⟩ := hq γ hγ hγi
  refine ⟨g, hg, hgd, fun y hy => ?_⟩
  obtain ⟨hyI, hye⟩ := mem_and_eq_of_mem_pair hlt.ne hy
  let s : I := ⟨_, hyI⟩
  have hys : y = ⟨_, hR s⟩ := Subtype.ext hye
  obtain ⟨hs, he⟩ := hpt' s
  obtain ⟨t, ht, het⟩ := circleShear_edgePoint T Φ hq' s hs
  have hF : Φ (edgeGraph T (Prod.map j j r)) = arcFamily (arcGraph (q ∘ γ)) := by
    rw [hG]
    exact congrArg arcFamily (range_comp _ _).symm
  rw [hF] at ht
  refine (hgs s t ht).trans (Eq.trans ?_ (congrArg B.toHomeomorph hys).symm)
  exact eq_of_isCirclePoint (hγT t) ⟨het ▸ (circleShear Φ T ⟨_, hs⟩).2,
    (congrArg T.triangulation.toHomeomorph (Subtype.ext het.symm)).trans he⟩

end ShortProofs.TuraevViroExtended.Vectors
