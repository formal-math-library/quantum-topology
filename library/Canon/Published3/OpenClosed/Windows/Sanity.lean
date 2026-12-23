/-
Tests of the windows.
-/
import Canon.Geometry.Manifold.Bordism.OpenClosed.Generators
import Canon.Lemmas.OpenClosedBordism.WordObjects
import Canon.Lemmas.Surface.Circle
import Canon.Published3.OpenClosed.Surface
import Canon.Published3.OpenClosed.Windows

/-!
# Tests of windows

* In a compact oriented one-manifold the windows are the components without a boundary point.
* Values: the disjoint union of `n` circles has `n` windows, an interval has none.
* Comparison: the window number of a coloured open-closed cobordism is the number of the windows of
  its coloured boundary that carry the colour; the windows of a cobordism between sequences are
  those of its free boundary.
-/

namespace Published3.WindowsSanity

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

/-- No connected space that maps injectively to the line is a circle. -/
theorem not_nonempty_homeomorph_of_injective {F : Type*} [TopologicalSpace F] {f : F → ℝ}
    (hf : Continuous f) (hi : Function.Injective f) : ¬ Nonempty (F ≃ₜ Circle) :=
  fun ⟨e⟩ => Circle.not_injective_of_continuous_real (hf.comp e.symm.continuous)
    (hi.comp e.symm.injective)

/-- In a compact oriented one-manifold with boundary, a component is a window exactly if it
contains no boundary point. -/
theorem mk_mem_windows_iff (X : CompactOrientedCurve) (x : X.carrier) :
    ConnectedComponents.mk x ∈ windows X.carrier ↔
      ∀ y ∈ connectedComponent x, y ∉ (𝓡∂ 1).boundary X.carrier := by
  have : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 1) X.carrier
  let U : TopologicalSpace.Opens X.carrier :=
    ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hU : ConnectedComponents.mk x ∈ windows X.carrier ↔ Nonempty (U ≃ₜ Circle) := by
    constructor
    · rintro ⟨y, hy, ⟨e⟩⟩
      have h : connectedComponent y = connectedComponent x := ConnectedComponents.coe_eq_coe.1 hy
      exact ⟨(Homeomorph.setCongr h.symm).trans e⟩
    · exact fun h => ⟨x, rfl, h⟩
  have hb (y : U) : (𝓡∂ 1).IsBoundaryPoint y ↔ (𝓡∂ 1).IsBoundaryPoint (y : X.carrier) :=
    (isLocalDiffeomorph_subtype_val (n := ∞) U y).isBoundaryPoint_iff (by simp)
  rw [hU]
  constructor
  · intro h y hy hyb
    obtain ⟨e, -⟩ := exists_diffeomorph_icc_preserves (X.orientation.restrictOpens U)
      ((hb ⟨y, hy⟩).2 hyb)
    exact not_nonempty_homeomorph_of_injective (continuous_subtype_val.comp e.symm.continuous)
      (Subtype.val_injective.comp e.symm.injective) h
  · intro h
    obtain ⟨e, -⟩ := exists_diffeomorph_overHalfSpace_circle_preserves
      (X.orientation.restrictOpens U) fun y hy => h y y.2 ((hb y).1 hy)
    exact ⟨(e.toHomeomorph.symm.trans (OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.symm)⟩

/-- The disjoint union of `n` circles has `n` windows. -/
theorem ncard_windows_circles (n : ℕ) : (windows (Fin n × Circle)).ncard = n := by
  have hc (p : Fin n × Circle) : connectedComponent p = {p.1} ×ˢ univ := by
    rw [← Prod.mk.eta (p := p), connectedComponent_prod, connectedComponent_eq_singleton,
      PreconnectedSpace.connectedComponent_eq_univ]
  have hw : windows (Fin n × Circle) = univ := by
    refine eq_univ_of_forall fun c => ?_
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    refine ⟨p, rfl, ⟨?_⟩⟩
    rw [hc]
    exact (Homeomorph.Set.prod _ _).trans
      ((Homeomorph.uniqueProd _ _).trans (Homeomorph.Set.univ Circle))
  have hb : Function.Bijective fun i : Fin n =>
      ConnectedComponents.mk ((i, 1) : Fin n × Circle) := by
    constructor
    · intro i j h
      have h' := ConnectedComponents.coe_eq_coe.1 h
      rw [hc, hc] at h'
      have : ((i, 1) : Fin n × Circle) ∈ ({j} : Set (Fin n)) ×ˢ (univ : Set Circle) :=
        h' ▸ ⟨rfl, trivial⟩
      exact this.1
    · intro c
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
      refine ⟨p.1, ConnectedComponents.coe_eq_coe.2 ?_⟩
      rw [hc, hc]
  rw [hw, ncard_univ, ← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_fin]

/-- An interval has no window. -/
theorem windows_interval : windows unitInterval = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro c ⟨x, -, h⟩
  exact not_nonempty_homeomorph_of_injective
    (continuous_subtype_val.comp continuous_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective) h

/-- The number of the windows of colour `s` of an open-closed cobordism is the number of the
windows of its coloured boundary which carry the colour `s`. -/
theorem windowNumber_eq {S : Type*} (C : OpenClosedCobordism S) (s : S) :
    C.windowNumber s = {c ∈ windows (C.faces.face 1) | C.colouring c = s}.ncard := by
  rw [OpenClosedCobordism.windowNumber]
  congr 1
  ext c
  exact and_comm

/-- The windows of an open-closed cobordism between sequences of circles and intervals, as sets of
points, are the windows of its free boundary. -/
theorem openClosed_windows_eq {v w : OpenClosedWord}
    (W : OpenClosedBordism v.toCurve w.toCurve) : OpenClosed.windows W =
      (fun c => Subtype.val '' {x | ConnectedComponents.mk x = c}) '' windows W.freeBoundary := by
  have h (x : W.freeBoundary) : Subtype.val '' {y | ConnectedComponents.mk y = .mk x} =
      connectedComponentIn W.freeBoundary x := by
    rw [connectedComponentIn_eq_image x.2]
    congr 1
    ext y
    exact ConnectedComponents.coe_eq_coe'
  have e (x : W.freeBoundary) : connectedComponent x ≃ₜ connectedComponentIn W.freeBoundary x :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image x.2).symm)
  ext C
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, ⟨f⟩⟩
    exact ⟨.mk ⟨p, hp⟩, ⟨_, rfl, ⟨(e ⟨p, hp⟩).trans f⟩⟩, h ⟨p, hp⟩⟩
  · rintro ⟨_, ⟨x, rfl, ⟨f⟩⟩, rfl⟩
    exact ⟨⟨x, x.2, h x⟩, ⟨(Homeomorph.setCongr (h x)).trans ((e x).symm.trans f)⟩⟩

end

end Published3.WindowsSanity
