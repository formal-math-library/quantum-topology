import Canon.Topology.Pseudogroup.Taut.OneTransversal
import Canon.Topology.Pseudogroup.Taut.Sanity
import Canon.Lemmas.Topology.Pseudogroup.TransverseDirection
import Canon.Lemmas.Topology.Pseudogroup.ReebFoliation
import Canon.Lemmas.FurtherNotions.Taut.OneCurve
import Canon.Lemmas.FurtherNotions.Taut.ReebComponent

/-!
# Tests for tautness with one transversal

The source's notion is given back: a transversely oriented foliation has one transversal through
all leaves exactly when it has one that crosses every leaf in the positive direction.  The
fibrations over the circle by slices, among them `S² × S¹` by spheres, are transversely oriented
and have one.  The foliation of `S² × S¹` by two Reeb components is transversely oriented and
smooth, and has none: no closed transversal meets its torus leaf.  More generally, a foliation of a
three-manifold with a Reeb component has none.  The horizontal planes of space and an empty
foliation have none, and in `ℝ² × (S¹ ⊔ S¹)` every leaf has one but no curve serves all of them.
On a closed connected manifold, for smooth foliations, this does not happen, and the curve can be
taken embedded when the dimension is at least three.
-/

namespace Topology.Pseudogroup.TautWithOneTransversalSanity

open scoped _root_.Manifold ContDiff
open Set TautSanity

/-- One transversal through all leaves gives every leaf a transversal. -/
theorem isTaut_of_isTautWithOneTransversal {V H M : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ V H}
    [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ} {F : CodimensionFoliation n 1 M}
    (h : IsTautWithOneTransversal I F) : IsTaut I F :=
  let ⟨γ, hγ, hy⟩ := h
  ⟨hγ.1, fun y => ⟨γ, hγ, hy y⟩⟩

/-- The foliation of `S² × S¹` by spheres has one transversal through all leaves. -/
theorem isTautWithOneTransversal_spheres :
    IsTautWithOneTransversal ((𝓡 2).prod (𝓡 1)) spheres :=
  spheres_taut.2.2.2.2.2

/-- The source's notion given back: a transversely oriented foliation is taut, with one closed
curve transverse to every leaf, exactly when it has charts with coherent transverse coordinates
and a closed transversal that meets every leaf and along which all these coordinates increase. -/
theorem isCoorientable_and_isTautWithOneTransversal_iff {V H M : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ V H}
    [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ} {F : CodimensionFoliation n 1 M} :
    IsCoorientable F ∧ IsTautWithOneTransversal I F ↔
      ∃ S ⊆ F.charts, (∀ x, ∃ φ ∈ S, x ∈ φ.source) ∧
        (∀ φ ∈ S, ∀ ψ ∈ S, PreservesTransverseDirection φ ψ) ∧
        ∃ γ, IsC1ClosedTransversal I F γ ∧ (∀ y, ∃ t, γ t ∈ leaf F y) ∧
          ∀ t, ∀ φ ∈ S, γ t ∈ φ.source → ∃ δ > 0,
            StrictMonoOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ) (t + δ)) := by
  constructor
  · rintro ⟨⟨S, hS, hcover, hP⟩, γ, hγ, hy⟩
    refine ⟨S, hS, hcover, hP, ?_⟩
    rcases hγ.isClosedTransversal.crossesUpward_or hS hcover hP with h | h
    · exact ⟨γ, hγ, hy, h⟩
    · refine ⟨_, hγ.comp_neg, fun y => ?_, h⟩
      obtain ⟨t, ht⟩ := hy y
      exact ⟨-t, by simpa using ht⟩
  · rintro ⟨S, hS, hcover, hP, γ, hγ, hy, -⟩
    exact ⟨⟨S, hS, hcover, hP⟩, γ, hγ, hy⟩

/-- On a closed connected manifold, a foliation with continuously differentiable charts has one
closed transversal through all leaves exactly when every leaf has one of its own. -/
theorem isTautWithOneTransversal_iff_isTaut {V H M : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ V H}
    [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M] [ConnectedSpace M] {n : ℕ}
    {F : CodimensionFoliation n 1 M} (hF : ∀ x, ∃ φ ∈ F.charts, x ∈ φ.source ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × Vec1) 1 φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × Vec1) I 1 φ.symm φ.target) :
    IsTautWithOneTransversal I F ↔ IsTaut I F :=
  (FurtherNotions.isTaut_iff_isTautWithOneTransversal fun x =>
    let ⟨φ, hφ, hx, h₁, h₂⟩ := hF x
    ⟨φ, ⟨hφ, h₁, h₂⟩, hx⟩).symm

/-- On a closed connected manifold of dimension at least three, the curve through all leaves of a
smooth foliation can be taken to be an embedded circle. -/
theorem isTautWithOneTransversal_iff_exists_embedded_circle {V H M : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ V H}
    [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [ConnectedSpace M] {n : ℕ}
    (hn : 3 ≤ n) {F : CodimensionFoliation n 1 M} (hF : IsSmoothFoliation I F) :
    IsTautWithOneTransversal I F ↔
      ∃ c : AddCircle (1 : ℝ) → M, _root_.Topology.IsEmbedding c ∧
        IsC1ClosedTransversal I F (fun t : ℝ => c t) ∧ ∀ x, ∃ s, c s ∈ leaf F x :=
  (FurtherNotions.isTaut_iff_isTautWithOneTransversal
    (FurtherNotions.exists_isC1Chart_of_isSmoothFoliation hF)).symm.trans
    (FurtherNotions.isTaut_iff_exists_isEmbedding_of_isSmoothFoliation hn hF)

/-- A product with the circle, foliated by connected slices, is transversely oriented and has one
closed transversal through all leaves. -/
theorem isTautWithOneTransversal_slices_circle {n : ℕ} {L : Type*} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) L] [T2Space L] [SecondCountableTopology L]
    [IsManifold (𝓡 (n - 1)) ∞ L] [PreconnectedSpace L] [Nonempty L] :
    IsCoorientable (slices n L Circle) ∧
      IsTautWithOneTransversal ((𝓡 (n - 1)).prod (𝓡 1)) (slices n L Circle) := by
  obtain ⟨l⟩ := ‹Nonempty L›
  refine ⟨isCoorientable_slices_circle n L, _, (transversal_circle l).2,
    fun p => ⟨Complex.arg (p.2 : ℂ) / (2 * Real.pi), ?_⟩⟩
  rw [leaf_productFoliation]
  show Circle.exp (2 * Real.pi * _) = p.2
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]

/-- The source's notion holds of `S² × S¹` foliated by spheres: it is transversely oriented and
one closed transversal meets every leaf. -/
theorem isCoorientable_and_isTautWithOneTransversal_spheres :
    IsCoorientable spheres ∧ IsTautWithOneTransversal ((𝓡 2).prod (𝓡 1)) spheres :=
  ⟨spheres_taut.2.2.1, isTautWithOneTransversal_spheres⟩

attribute [local instance] finrank_reebSpace in
/-- Transverse orientation and smoothness do not give a transversal: the foliation of the compact
connected manifold `S² × S¹` by two Reeb components has both, and no closed transversal meets all
its leaves, as none meets the torus between the components. -/
theorem not_isTautWithOneTransversal_reebFoliation :
    IsSmoothFoliation ((𝓡 2).prod (𝓡 1)) reebFoliation ∧
      HasContinuousTangentField ((𝓡 2).prod (𝓡 1)) reebFoliation ∧
      IsCoorientable reebFoliation ∧
      ¬ IsTautWithOneTransversal ((𝓡 2).prod (𝓡 1)) reebFoliation :=
  ⟨isSmoothFoliation_reebFoliation, isSmoothFoliation_reebFoliation.hasContinuousTangentField,
    isCoorientable_reebFoliation, fun ⟨_, hγ, hy⟩ =>
      not_isTopologicallyTaut_reebFoliation fun p => ⟨_, hγ.isClosedTransversal, hy p⟩⟩

/-- Taut foliations have no Reeb components: if a solid torus embeds into a three-manifold and
takes the leaves of the Reeb foliation to leaves, then no closed transversal meets all leaves. -/
theorem not_isReebComponent_of_isTautWithOneTransversal {V H M : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ V H}
    [ChartedSpace H M] [IsManifold I 1 M] {F : CodimensionFoliation 3 1 M}
    (h : IsTautWithOneTransversal I F) (j : ReebSphere × Circle → M) :
    ¬ FurtherNotions.IsReebComponent F j :=
  let ⟨_, hγ, hy⟩ := h
  fun hj => hj.not_isTopologicallyTaut fun x => ⟨_, hγ.isClosedTransversal, hy x⟩

/-- The foliation of `S² × S¹` by two Reeb components has a Reeb component, its upper half. -/
theorem isReebComponent_reebFoliation : FurtherNotions.IsReebComponent reebFoliation id :=
  FurtherNotions.isReebComponent_reebFoliation

/-- The curve through all leaves is a closed transversal in the topological sense as well. -/
theorem exists_closedTransversal_of_isTautWithOneTransversal {V H M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H] [TopologicalSpace M]
    {I : ModelWithCorners ℝ V H} [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ}
    {F : CodimensionFoliation n 1 M} (h : IsTautWithOneTransversal I F) :
    ∃ γ, IsClosedTransversal F γ ∧ ∀ y, ∃ t, γ t ∈ leaf F y :=
  let ⟨γ, hγ, hy⟩ := h
  ⟨γ, hγ.isClosedTransversal, hy⟩

/-- The curve through all leaves is closed. -/
theorem exists_periodic_of_isTautWithOneTransversal {V H M : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ V H}
    [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ} {F : CodimensionFoliation n 1 M}
    (h : IsTautWithOneTransversal I F) :
    ∃ γ : ℝ → M, Continuous γ ∧ Function.Periodic γ 1 ∧ ∀ y, ∃ t, γ t ∈ leaf F y :=
  let ⟨γ, hγ, hy⟩ := h
  ⟨γ, hγ.2.1.continuous, hγ.2.2.1, hy⟩

/-- No closed curve is a transversal through all horizontal planes of space. -/
theorem not_isTautWithOneTransversal_horizontalPlanes :
    ¬ IsTautWithOneTransversal (n := 3) ((𝓡 2).prod (𝓡 1))
      (productFoliation (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))) :=
  fun ⟨γ, hγ, _⟩ => horizontalPlanes_C1.2.1 γ hγ

/-- A foliation of the empty space has no transversal at all. -/
theorem not_isTautWithOneTransversal_of_isEmpty {V H M : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ V H}
    [ChartedSpace H M] [IsManifold I 1 M] [IsEmpty M] {n : ℕ} (F : CodimensionFoliation n 1 M) :
    ¬ IsTautWithOneTransversal I F :=
  fun ⟨γ, _, _⟩ => IsEmpty.false (γ 0)

/-- In the plane times two circles no closed transversal meets all leaves. -/
theorem not_isTautWithOneTransversal_two_circles :
    ¬ IsTautWithOneTransversal (n := 3) ((𝓡 2).prod (𝓡 1))
      (productFoliation (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 2)) (Circle ⊕ Circle)) := by
  rintro ⟨γ, hγ, h⟩
  obtain ⟨t₁, h₁⟩ := h (0, Sum.inl 1)
  obtain ⟨t₂, h₂⟩ := h (0, Sum.inr 1)
  rw [leaf_productFoliation] at h₁ h₂
  have hU := (IsClopen.preimage (s := range (Sum.inl : Circle → Circle ⊕ Circle))
    ⟨isClosed_range_inl, isOpen_range_inl⟩ (continuous_snd.comp hγ.2.1.continuous)).eq_univ
    ⟨t₁, ⟨1, h₁.symm⟩⟩
  obtain ⟨c, hc⟩ := Set.eq_univ_iff_forall.1 hU t₂
  exact Sum.inl_ne_inr (hc.trans h₂)

end Topology.Pseudogroup.TautWithOneTransversalSanity
