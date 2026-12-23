/-
Tests for punctured bordered surfaces.
-/
import Canon.Surface.PuncturedBordered
import Canon.Manifold.Models.ClosedBall
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Surface.CutExamples
import Canon.Lemmas.Surface.PuncturedBoundary
import Canon.Lemmas.Surface.PuncturedBoundaryFinite
import Canon.Lemmas.Surface.PuncturedFiniteType
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Tests for `Surface.IsPuncturedBordered`

The closed half-plane is a punctured bordered surface, the monogon: it is the closed disc minus
one point of its boundary circle.  No compact surface is one, because a point is removed: not
the closed disc, not the torus.  A punctured bordered surface is Hausdorff, second countable and
not compact, none of its boundary components is compact, and the notion is carried along
orientation-preserving diffeomorphisms and by reversing the orientation.

The second part gives the definition of the sources back for a given compact surface: a compact
Hausdorff oriented surface with boundary minus a finite non-empty set of points is a punctured
bordered surface exactly when every connected component of its boundary contains one of the
points, whatever the compact surface and the points are.  For the closed disc minus finitely
many points this means that one of the points lies on the boundary circle; so the ideal triangle
is a punctured bordered surface, and the closed disc minus its centre is not one.  Punctures in
the interior are allowed: the once-punctured torus and the once-punctured monogon are punctured
bordered surfaces.  The closed annulus minus one point is not one: a puncture is needed on each
of the two boundary circles.  The surface need not be connected: two discs, each with one
puncture on its boundary circle, form one.  So do two tori with one puncture in all: a closed
component needs no puncture of its own.

The last part tests the compactness of the surface and the finiteness of the set of points: a
punctured bordered surface has finitely many connected components and finitely many boundary
edges, and the closed half-plane minus the horizontal lines at integer heights, a disjoint
union of infinitely many monogons, is not a punctured bordered surface, and neither is the
torus minus infinitely many parallel circles.  It also has finitely
many ends: there is a number `N`, the number of punctures, such that every compact subset lies
in a compact subset whose complement is the union of `N` connected pieces.  The closed
half-plane minus infinitely many points, the boundary point `0` and the interior points
`(1, k)`, has no such `N` and is not a punctured bordered surface, although it is a non-compact
surface minus one boundary point.
-/

namespace Surface.PuncturedBorderedSanity

open scoped Manifold ContDiff
open Set Manifold

universe u

section General

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- A surface charted over the closed half-plane has no isolated point. -/
theorem not_isOpen_singleton {K : Type*} [TopologicalSpace K]
    [ChartedSpace (EuclideanHalfSpace 2) K] (p : K) : ¬ IsOpen ({p} : Set K) := by
  intro h
  set Φ := chartAt (EuclideanHalfSpace 2) p
  have hps : p ∈ Φ.source := mem_chart_source _ p
  have h1 : IsOpen (Φ '' {p}) := Φ.isOpen_image_of_subset_source h (singleton_subset_iff.2 hps)
  rw [image_singleton] at h1
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have h2 : IsClopen ({Φ p} : Set (EuclideanHalfSpace 2)) := ⟨isClosed_singleton, h1⟩
  rcases isClopen_iff.1 h2 with h3 | h3
  · exact singleton_ne_empty _ h3
  · have hne : ∃ q : EuclideanHalfSpace 2, q ≠ Φ p := by
      by_contra hall
      simp only [ne_eq, not_exists, not_not] at hall
      have e1 := hall ⟨EuclideanSpace.single 0 1, by simp⟩
      have e2 := hall ⟨EuclideanSpace.single 0 2, by simp⟩
      have := congrArg (fun q : EuclideanHalfSpace 2 => q.1 0) (e1.trans e2.symm)
      simp at this
    obtain ⟨q, hq⟩ := hne
    have : q ∈ ({Φ p} : Set (EuclideanHalfSpace 2)) := h3 ▸ mem_univ q
    exact hq this

/-- The embedding form: a punctured bordered surface has a smooth open embedding into a compact
Hausdorff oriented surface, preserving the orientations, whose image is the complement of a
finite non-empty set that meets every connected component of the boundary. -/
theorem exists_isOpenEmbedding_of_isPuncturedBordered (h : IsPuncturedBordered o) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K)
      (_ : IsManifold (𝓡∂ 2) ∞ K) (oK : Manifold.Orientation (𝓡∂ 2) K) (P : Set K) (j : S → K),
      CompactSpace K ∧ T2Space K ∧ P.Finite ∧ P.Nonempty ∧
        (∀ y ∈ (𝓡∂ 2).boundary K,
          (connectedComponentIn ((𝓡∂ 2).boundary K) y ∩ P).Nonempty) ∧
        Topology.IsOpenEmbedding j ∧ range j = Pᶜ ∧ ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧
        o.Preserves oK j := by
  obtain ⟨K, tK, cK, mK, oK, P, U, e, hK, hK2, hP, hP', hb, hU, ho⟩ := h
  refine ⟨K, tK, cK, mK, oK, P, fun x => (e x : K), hK, hK2, hP, hP', hb, ?_, ?_, ?_, ho⟩
  · exact U.isOpen.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding
  · rw [← hU]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).2
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, by simp⟩
  · exact contMDiff_subtype_val.comp e.contMDiff

/-- No boundary component of a punctured bordered surface is compact: every one of them is an
open arc, a boundary edge. -/
theorem not_isCompact_connectedComponentIn_boundary (h : IsPuncturedBordered o) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) :
    ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S) x) := by
  obtain ⟨K, _, _, _, oK, P, j, _, _, hP, -, hb, hj, hr, -, -⟩ :=
    exists_isOpenEmbedding_of_isPuncturedBordered h
  exact (forall_not_isCompact_connectedComponentIn_boundary_iff hP hj hr).2 hb x hx

/-- No compact surface is a punctured bordered surface: at least one point is removed from the
compact surface.  This excludes the closed surfaces without puncture, the compact surfaces with
boundary, and the empty surface. -/
theorem not_isPuncturedBordered_of_compactSpace [CompactSpace S] : ¬ IsPuncturedBordered o := by
  intro h
  obtain ⟨K, _, _, _, oK, P, j, _, _, hP, ⟨p, hp⟩, -, hj, hr, -, -⟩ :=
    exists_isOpenEmbedding_of_isPuncturedBordered h
  have hcl : IsClosed (range j) := (isCompact_range hj.continuous).isClosed
  have hPo : IsOpen P := by
    rw [← isClosed_compl_iff, ← hr]
    exact hcl
  have hp1 : IsOpen ({p} : Set K) := by
    have h1 : ({p} : Set K) = P ∩ (P \ {p})ᶜ := by
      ext q
      simp only [mem_singleton_iff, mem_inter_iff, mem_compl_iff, mem_sdiff, not_and, not_not]
      constructor
      · rintro rfl
        exact ⟨hp, fun _ => rfl⟩
      · rintro ⟨h1, h2⟩
        exact h2 h1
    rw [h1]
    exact hPo.inter (hP.subset sdiff_subset).isClosed.isOpen_compl
  exact not_isOpen_singleton p hp1

/-- A punctured bordered surface is not compact. -/
theorem noncompactSpace_of_isPuncturedBordered (h : IsPuncturedBordered o) : NoncompactSpace S := by
  rw [← not_compactSpace_iff]
  intro hc
  exact not_isPuncturedBordered_of_compactSpace h

/-- A punctured bordered surface is Hausdorff. -/
theorem t2Space_of_isPuncturedBordered (h : IsPuncturedBordered o) : T2Space S := by
  obtain ⟨K, _, _, _, oK, P, j, _, _, -, -, -, hj, -, -, -⟩ :=
    exists_isOpenEmbedding_of_isPuncturedBordered h
  exact hj.isEmbedding.t2Space

/-- A punctured bordered surface is second countable. -/
theorem secondCountableTopology_of_isPuncturedBordered (h : IsPuncturedBordered o) :
    SecondCountableTopology S := by
  obtain ⟨K, _, _, _, oK, P, j, _, _, -, -, -, hj, -, -, -⟩ :=
    exists_isOpenEmbedding_of_isPuncturedBordered h
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology K :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) K
  exact hj.isEmbedding.secondCountableTopology

/-- No boundary edge of a punctured bordered surface is a single point. -/
theorem connectedComponentIn_boundary_ne_singleton (h : IsPuncturedBordered o) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) : connectedComponentIn ((𝓡∂ 2).boundary S) x ≠ {x} := by
  intro he
  exact not_isCompact_connectedComponentIn_boundary h hx (he ▸ isCompact_singleton)

/-- The notion does not depend on which of its orientations the surface carries: with the
reversed orientation it is the complement of the same points in the same compact surface, the
orientation of which is reversed too. -/
theorem isPuncturedBordered_neg (h : IsPuncturedBordered o) : IsPuncturedBordered (-o) := by
  obtain ⟨K, tK, cK, mK, oK, P, U, e, hK, hK2, hP, hP', hb, hU, ho⟩ := h
  exact ⟨K, tK, cK, mK, -oK, P, U, e, hK, hK2, hP, hP', hb, hU,
    fun x => Orientation.PreservesAt.neg_neg (ho x)⟩

/-- The notion is carried along orientation-preserving diffeomorphisms. -/
theorem isPuncturedBordered_of_diffeomorph {S' : Type u} [TopologicalSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
    {o' : Manifold.Orientation (𝓡∂ 2) S'} (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S') (he : o.Preserves o' e)
    (h : IsPuncturedBordered o) : IsPuncturedBordered o' := by
  obtain ⟨K, tK, cK, mK, oK, P, U, e₀, hK, hK2, hP, hP', hb, hU, ho⟩ := h
  refine ⟨K, tK, cK, mK, oK, P, U, e.symm.trans e₀, hK, hK2, hP, hP', hb, hU, ?_⟩
  have hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x : S => (e₀ x : K) :=
    contMDiff_subtype_val.comp e₀.contMDiff
  show o'.Preserves oK ((fun x : S => (e₀ x : K)) ∘ e.symm)
  exact Orientation.Preserves.comp ho he.diffeomorph_symm
    (hs.mdifferentiable (by simp)) (e.symm.mdifferentiable (by simp))

end General

/-! ### The definition of the sources, for a given compact surface -/

/-- **The definition of the sources.**  Let `K` be a compact Hausdorff oriented surface with
boundary and `P` a finite non-empty subset of `K`, and let the oriented surface `S` be the
complement of `P` in `K`, through an orientation-preserving diffeomorphism `e` of `S` onto the
open subset `U = K ∖ P`.  Then `S` is a punctured bordered surface if and only if every
connected component of the boundary of `K` contains a point of `P`.  In particular the
condition does not depend on how `S` is written as a compact surface minus finitely many
points. -/
theorem isPuncturedBordered_iff_of_diffeomorph {S K : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} [TopologicalSpace K]
    [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) ∞ K] [CompactSpace K] [T2Space K]
    {oK : Manifold.Orientation (𝓡∂ 2) K} {P : Set K} (hP : P.Finite) (hP' : P.Nonempty)
    {U : TopologicalSpace.Opens K} (hU : (U : Set K) = Pᶜ) (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U)
    (ho : o.Preserves oK fun x => (e x : K)) :
    IsPuncturedBordered o ↔ ∀ y ∈ (𝓡∂ 2).boundary K,
      (connectedComponentIn ((𝓡∂ 2).boundary K) y ∩ P).Nonempty := by
  constructor
  · intro h
    have hj : Topology.IsOpenEmbedding fun x : S => (e x : K) :=
      U.isOpen.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding
    have hr : (range fun x : S => (e x : K)) = Pᶜ := by
      rw [← hU]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact (e x).2
      · intro hy
        exact ⟨e.symm ⟨y, hy⟩, by simp⟩
    exact (forall_not_isCompact_connectedComponentIn_boundary_iff hP hj hr).1
      fun x hx => not_isCompact_connectedComponentIn_boundary h hx
  · exact fun h => ⟨K, inferInstance, inferInstance, inferInstance, oK, P, U, e, inferInstance,
      inferInstance, hP, hP', h, hU, ho⟩

/-! ### The closed disc minus finitely many points -/

/-- The boundary circle of the closed disc is connected. -/
theorem isPreconnected_boundary_closedBall :
    IsPreconnected ((𝓡∂ 2).boundary (Manifold.ClosedBall 2)) := by
  rw [Manifold.ClosedBall.boundary_eq,
    ← Manifold.ClosedBall.isEmbedding_val.isInducing.isPreconnected_image]
  have himg : Manifold.ClosedBall.val '' {x : Manifold.ClosedBall 2 | ‖x.val‖ = 1} =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hv
      have hv' : ‖v‖ = 1 := by simpa using hv
      exact ⟨Manifold.ClosedBall.mk v hv'.le, hv', rfl⟩
  rw [himg]
  refine isPreconnected_sphere (Module.lt_rank_of_lt_finrank ?_) _ _
  rw [finrank_euclideanSpace_fin]
  norm_num

/-- The closed half-plane, with any of its orientations, is a punctured bordered surface, the
monogon: the inverse of the stereographic chart of the closed disc embeds it as the complement
of one point of the boundary circle. -/
theorem isPuncturedBordered_halfPlane
    (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) : IsPuncturedBordered o := by
  let c := Manifold.ClosedBall.chart (n := 2) (LinearIsometryEquiv.refl ℝ _)
  have hc : c ∈ atlas (EuclideanHalfSpace 2) (Manifold.ClosedBall 2) := by
    rw [Manifold.ClosedBall.atlas_eq]
    exact Or.inl rfl
  have hmd : c.MDifferentiable (𝓡∂ 2) (𝓡∂ 2) := mdifferentiable_of_mem_atlas hc
  have hbij : ∀ y, Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) c.symm y) := fun y =>
    hmd.symm.mfderiv_bijective (mem_univ y)
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ c.symm := by
    have h := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞)
      (Manifold.ClosedBall.chart_mem_maximalAtlas (n := 2) (LinearIsometryEquiv.refl ℝ _))
    rwa [Manifold.ClosedBall.chart_target, contMDiffOn_univ] at h
  have hsm1 : ∀ y ∈ (univ : Set (EuclideanHalfSpace 2)),
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) 1 c.symm y := fun y _ => (hsm.of_le (by simp)).contMDiffAt
  obtain ⟨oK, hoK⟩ : ∃ oK : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2),
      o.Preserves oK c.symm := by
    rcases Orientation.preservesAt_or_neg o (Manifold.ClosedBall.orientation 2)
      (hbij (0 : EuclideanHalfSpace 2)) with h | h
    · exact ⟨_, fun x => h.of_isPreconnected isPreconnected_univ hsm1 (fun y _ => hbij y)
        (mem_univ _) (mem_univ x)⟩
    · exact ⟨_, fun x => h.of_isPreconnected isPreconnected_univ hsm1 (fun y _ => hbij y)
        (mem_univ _) (mem_univ x)⟩
  have hpole : ∀ x : Manifold.ClosedBall 2, x ∈ c.sourceᶜ ↔ x.val = Manifold.ClosedBall.pole 2 :=
    fun x => by simp [c]
  let p₀ : Manifold.ClosedBall 2 :=
    Manifold.ClosedBall.mk (Manifold.ClosedBall.pole 2) Manifold.ClosedBall.norm_pole.le
  have hp₀ : p₀ ∈ c.sourceᶜ := (hpole p₀).2 rfl
  let U : TopologicalSpace.Opens (Manifold.ClosedBall 2) := ⟨c.source, c.open_source⟩
  have hcsm : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas
      (Manifold.ClosedBall.chart_mem_maximalAtlas (n := 2) (LinearIsometryEquiv.refl ℝ _))
  let e : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U :=
    { toFun := fun y => ⟨c.symm y, c.map_target (mem_univ y)⟩
      invFun := fun x => c x
      left_inv := fun y => c.right_inv (mem_univ y)
      right_inv := fun x => Subtype.ext (c.left_inv x.2)
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U _).1 hsm
      contMDiff_invFun := fun x =>
        contMDiffAt_subtype_iff.2 (hcsm.contMDiffAt (c.open_source.mem_nhds x.2)) }
  refine ⟨Manifold.ClosedBall 2, inferInstance, inferInstance, inferInstance, oK, c.sourceᶜ,
    U, e, inferInstance, inferInstance, ?_, ⟨p₀, hp₀⟩, ?_, (compl_compl _).symm, hoK⟩
  · refine Set.Subsingleton.finite fun x hx y hy => ?_
    exact Manifold.ClosedBall.ext (((hpole x).1 hx).trans ((hpole y).1 hy).symm)
  · intro y hy
    rw [isPreconnected_boundary_closedBall.connectedComponentIn hy]
    refine ⟨p₀, ?_, hp₀⟩
    rw [Manifold.ClosedBall.boundary_eq]
    exact Manifold.ClosedBall.norm_pole

/-- **The closed disc minus a finite non-empty set of points**, with the orientation of the disc,
is a punctured bordered surface exactly when one of the points lies on the boundary circle.
With `n ≥ 1` points, all on the circle, these are the ideal polygons: the monogon, the bigon,
the ideal triangle, and so on, possibly with punctures in the interior. -/
theorem isPuncturedBordered_closedBall_compl_iff {P : Set (Manifold.ClosedBall 2)}
    (hP : P.Finite) (hP' : P.Nonempty) :
    IsPuncturedBordered ((Manifold.ClosedBall.orientation 2).restrictOpens
      ⟨Pᶜ, hP.isClosed.isOpen_compl⟩) ↔ ∃ p ∈ P, ‖p.val‖ = 1 := by
  rw [isPuncturedBordered_iff_of_diffeomorph hP hP'
    (U := ⟨Pᶜ, hP.isClosed.isOpen_compl⟩) rfl (Diffeomorph.refl (𝓡∂ 2) _ ∞)
    (Orientation.restrictOpens_preserves _ _)]
  have hmem : ∀ y : Manifold.ClosedBall 2,
      y ∈ (𝓡∂ 2).boundary (Manifold.ClosedBall 2) ↔ ‖y.val‖ = 1 := fun y => by
    rw [Manifold.ClosedBall.boundary_eq]
    rfl
  constructor
  · intro h
    obtain ⟨p, hp, hpP⟩ := h (Manifold.ClosedBall.mk (EuclideanSpace.single 0 1) (by simp))
      ((hmem _).2 (by simp))
    exact ⟨p, hpP, (hmem p).1 (connectedComponentIn_subset _ _ hp)⟩
  · rintro ⟨p, hpP, hp⟩ y hy
    rw [isPreconnected_boundary_closedBall.connectedComponentIn hy]
    exact ⟨p, (hmem p).2 hp, hpP⟩

/-- The ideal triangle, the closed disc minus the three points `(1, 0)`, `(0, 1)` and `(-1, 0)`
of its boundary circle, is a punctured bordered surface. -/
theorem isPuncturedBordered_idealTriangle :
    IsPuncturedBordered ((Manifold.ClosedBall.orientation 2).restrictOpens
      ⟨({Manifold.ClosedBall.mk (EuclideanSpace.single 0 1) (by simp),
            Manifold.ClosedBall.mk (EuclideanSpace.single 1 1) (by simp),
            Manifold.ClosedBall.mk (-EuclideanSpace.single 0 1) (by simp)} :
              Set (Manifold.ClosedBall 2))ᶜ,
          (Set.toFinite _).isClosed.isOpen_compl⟩) :=
  (isPuncturedBordered_closedBall_compl_iff (Set.toFinite _) ⟨_, Or.inl rfl⟩).2
    ⟨_, Or.inl rfl, by simp⟩

/-- The closed disc minus its centre is not a punctured bordered surface, although it is a
compact oriented surface minus one point: its boundary circle carries no puncture. -/
theorem not_isPuncturedBordered_puncturedDisc :
    ¬ IsPuncturedBordered ((Manifold.ClosedBall.orientation 2).restrictOpens
      ⟨({Manifold.ClosedBall.mk 0 (by simp)} : Set (Manifold.ClosedBall 2))ᶜ,
          (Set.finite_singleton _).isClosed.isOpen_compl⟩) := by
  rw [isPuncturedBordered_closedBall_compl_iff (Set.finite_singleton _) (Set.singleton_nonempty _)]
  rintro ⟨p, hp, h1⟩
  rw [mem_singleton_iff.1 hp] at h1
  simp at h1

/-- The closed disc, with no point removed, is not a punctured bordered surface. -/
theorem not_isPuncturedBordered_closedBall
    (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) : ¬ IsPuncturedBordered o :=
  not_isPuncturedBordered_of_compactSpace

/-- The torus, a closed surface with no point removed, is not a punctured bordered surface. -/
theorem not_isPuncturedBordered_torus
    (o : Manifold.Orientation (𝓡∂ 2) Manifold.TorusOverHalfSpace) : ¬ IsPuncturedBordered o :=
  not_isPuncturedBordered_of_compactSpace

/-- The once-punctured torus, with either orientation of the torus, is a punctured bordered
surface: a closed surface minus one point, with no boundary and so no condition on boundary
components.  Punctures in the interior are allowed. -/
theorem isPuncturedBordered_torus_compl_singleton
    (oK : Manifold.Orientation (𝓡∂ 2) Manifold.TorusOverHalfSpace)
    (p : Manifold.TorusOverHalfSpace) :
    IsPuncturedBordered (oK.restrictOpens ⟨{p}ᶜ, isOpen_compl_singleton⟩) := by
  rw [isPuncturedBordered_iff_of_diffeomorph (finite_singleton p) (singleton_nonempty p)
    (U := ⟨{p}ᶜ, isOpen_compl_singleton⟩) rfl (Diffeomorph.refl (𝓡∂ 2) _ ∞)
    (Orientation.restrictOpens_preserves _ _)]
  intro y hy
  rw [Manifold.TorusOverHalfSpace.boundary_eq_empty] at hy
  exact absurd hy (notMem_empty y)

/-- The closed disc minus its centre and one point of its boundary circle, the once-punctured
monogon, is a punctured bordered surface: one puncture in the interior, one on the boundary. -/
theorem isPuncturedBordered_puncturedMonogon :
    IsPuncturedBordered ((Manifold.ClosedBall.orientation 2).restrictOpens
      ⟨({Manifold.ClosedBall.mk 0 (by simp),
            Manifold.ClosedBall.mk (EuclideanSpace.single 0 1) (by simp)} :
              Set (Manifold.ClosedBall 2))ᶜ,
          (Set.toFinite _).isClosed.isOpen_compl⟩) :=
  (isPuncturedBordered_closedBall_compl_iff (Set.toFinite _) ⟨_, Or.inl rfl⟩).2
    ⟨_, Or.inr rfl, by simp⟩

/-! ### The closed annulus minus one point -/

/-- The closed annulus `S¹ × [0, 1]` minus one point is not a punctured bordered surface,
whatever the point and the orientation: the point lies on at most one of the two boundary
circles, and the other one carries no puncture.  So a puncture is needed on *every* component
of the boundary, not just one puncture on the boundary. -/
theorem not_isPuncturedBordered_annulus_compl_singleton
    (oK : Manifold.Orientation (𝓡∂ 2) CutExamples.Annulus) (p : CutExamples.Annulus) :
    ¬ IsPuncturedBordered (oK.restrictOpens ⟨{p}ᶜ, isOpen_compl_singleton⟩) := by
  rw [isPuncturedBordered_iff_of_diffeomorph (finite_singleton p) (singleton_nonempty p)
    (U := ⟨{p}ᶜ, isOpen_compl_singleton⟩) rfl (Diffeomorph.refl (𝓡∂ 2) _ ∞)
    (Orientation.restrictOpens_preserves _ _)]
  intro h
  let e : (Circle × Icc (0 : ℝ) 1) ≃ₜ CutExamples.Annulus :=
    Manifold.ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _
  let t : CutExamples.Annulus → ℝ := fun x => ((e.symm x).2 : ℝ)
  have ht : Continuous t :=
    continuous_subtype_val.comp (continuous_snd.comp e.symm.continuous)
  have hmem : ∀ x : CutExamples.Annulus,
      x ∈ (𝓡∂ 2).boundary CutExamples.Annulus ↔ t x = 0 ∨ t x = 1 := by
    intro x
    rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq,
      ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    constructor
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      have hq' : t (Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _ q) = (q.2 : ℝ) :=
        congrArg (fun z : Circle × Icc (0 : ℝ) 1 => (z.2 : ℝ)) (e.symm_apply_apply q)
      rw [hq']
      rcases hq with hq | hq
      · exact Or.inl (by rw [hq]; rfl)
      · exact Or.inr (by rw [mem_singleton_iff.1 hq]; rfl)
    · intro hx
      refine ⟨e.symm x, ⟨mem_univ _, ?_⟩, e.apply_symm_apply x⟩
      rcases hx with hx | hx
      · exact Or.inl (Subtype.ext hx)
      · exact Or.inr (Subtype.ext hx)
  have key : ∀ y ∈ (𝓡∂ 2).boundary CutExamples.Annulus,
      ∀ z ∈ connectedComponentIn ((𝓡∂ 2).boundary CutExamples.Annulus) y, t z = t y := by
    intro y hy z hz
    have hpre : IsPreconnected
        (t '' connectedComponentIn ((𝓡∂ 2).boundary CutExamples.Annulus) y) :=
      isPreconnected_connectedComponentIn.image t ht.continuousOn
    have hoc := hpre.ordConnected
    have h1 : t y ∈ t '' connectedComponentIn ((𝓡∂ 2).boundary CutExamples.Annulus) y :=
      ⟨y, mem_connectedComponentIn hy, rfl⟩
    have h2 : t z ∈ t '' connectedComponentIn ((𝓡∂ 2).boundary CutExamples.Annulus) y :=
      ⟨z, hz, rfl⟩
    by_contra hne
    have hmid : (1 / 2 : ℝ) ∈
        t '' connectedComponentIn ((𝓡∂ 2).boundary CutExamples.Annulus) y := by
      rcases (hmem y).1 hy with a | a <;>
        rcases (hmem z).1 (connectedComponentIn_subset _ _ hz) with b | b
      · exact absurd (b.trans a.symm) hne
      · exact hoc.out h1 h2 ⟨by rw [a]; norm_num, by rw [b]; norm_num⟩
      · exact hoc.out h2 h1 ⟨by rw [b]; norm_num, by rw [a]; norm_num⟩
      · exact absurd (b.trans a.symm) hne
    obtain ⟨w, hw, hw'⟩ := hmid
    rcases (hmem w).1 (connectedComponentIn_subset _ _ hw) with c | c <;> rw [c] at hw' <;>
      norm_num at hw'
  have ht₀ : t (e ((1 : Circle), ⊥)) = 0 := by
    simp only [t]
    rw [e.symm_apply_apply]
    rfl
  have ht₁ : t (e ((1 : Circle), ⊤)) = 1 := by
    simp only [t]
    rw [e.symm_apply_apply]
    rfl
  have hy₀ : e ((1 : Circle), ⊥) ∈ (𝓡∂ 2).boundary CutExamples.Annulus :=
    (hmem _).2 (Or.inl ht₀)
  have hy₁ : e ((1 : Circle), ⊤) ∈ (𝓡∂ 2).boundary CutExamples.Annulus :=
    (hmem _).2 (Or.inr ht₁)
  obtain ⟨z₀, hz₀, hz₀p⟩ := h _ hy₀
  obtain ⟨z₁, hz₁, hz₁p⟩ := h _ hy₁
  rw [mem_singleton_iff] at hz₀p hz₁p
  have e0 : t p = 0 := by rw [← hz₀p, key _ hy₀ z₀ hz₀, ht₀]
  have e1 : t p = 1 := by rw [← hz₁p, key _ hy₁ z₁ hz₁, ht₁]
  rw [e0] at e1
  norm_num at e1

/-! ### Finiteness: a compact surface, finitely many punctures -/

/-- A punctured bordered surface has only finitely many connected components: the compact
surface is covered by finitely many coordinate half-discs. -/
theorem finite_connectedComponents_of_isPuncturedBordered {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : IsPuncturedBordered o) :
    (range (connectedComponent : S → Set S)).Finite := by
  obtain ⟨K, _, _, _, oK, P, j, _, _, hP, -, -, hj, hr, -, -⟩ :=
    exists_isOpenEmbedding_of_isPuncturedBordered h
  exact finite_range_connectedComponent hP hj hr

/-- A punctured bordered surface has only finitely many boundary edges: the boundary of the
compact surface consists of finitely many circles, from which finitely many points are
removed. -/
theorem finite_boundaryEdges_of_isPuncturedBordered {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : IsPuncturedBordered o) :
    (connectedComponentIn ((𝓡∂ 2).boundary S) '' (𝓡∂ 2).boundary S).Finite := by
  obtain ⟨K, _, _, _, oK, P, j, _, _, hP, -, -, hj, hr, -, -⟩ :=
    exists_isOpenEmbedding_of_isPuncturedBordered h
  exact finite_image_connectedComponentIn_boundary hP hj hr

/-- The closed half-plane minus the horizontal lines at integer heights is an open subset of
the closed half-plane. -/
theorem isOpen_halfStrips : IsOpen {p : EuclideanHalfSpace 2 | ∀ n : ℤ, p.1 1 ≠ n} := by
  have hc : Continuous fun p : EuclideanHalfSpace 2 => p.1 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  have h := Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.preimage hc
  convert h using 1
  ext p
  simp [eq_comm]

/-- **A surface with infinitely many boundary edges is not a punctured bordered surface.**  The
closed half-plane minus the horizontal lines at integer heights is a disjoint union of
infinitely many closed half-strips, each of them a monogon, so that every connected component
of its boundary is an open arc.  With any orientation it is not a punctured bordered surface:
its boundary edges are infinitely many, one between any two consecutive integer heights on the
bounding line, so it is not a compact surface minus finitely many points. -/
theorem not_isPuncturedBordered_halfStrips
    (o : Manifold.Orientation (𝓡∂ 2)
      (⟨{p | ∀ n : ℤ, p.1 1 ≠ n}, isOpen_halfStrips⟩ :
        TopologicalSpace.Opens (EuclideanHalfSpace 2))) :
    ¬ IsPuncturedBordered o := by
  intro h
  have hfin := finite_boundaryEdges_of_isPuncturedBordered h
  set U : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
    ⟨{p | ∀ n : ℤ, p.1 1 ≠ n}, isOpen_halfStrips⟩ with hU
  have hbd : ∀ x : U, x ∈ (𝓡∂ 2).boundary U ↔ x.1.1 0 = 0 := by
    intro x
    rw [← TopManifold.boundary_eq_modelBoundary]
    have h1 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2)
      U.isOpen.isOpenEmbedding_subtypeVal x
    rw [TopManifold.boundary_halfSpace] at h1
    exact h1.symm
  -- the point at height `n + 1 / 2` on the bounding line
  let a : ℤ → U := fun n => ⟨⟨!₂[0, (n : ℝ) + 1 / 2], by simp⟩, fun m => by
    show (!₂[(0 : ℝ), (n : ℝ) + 1 / 2] : EuclideanSpace ℝ (Fin 2)) 1 ≠ m
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    intro h
    have h2 : (2 * n + 1 : ℤ) = 2 * m := by
      have : ((2 * n + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega⟩
  have ha : ∀ n, a n ∈ (𝓡∂ 2).boundary U := fun n => (hbd _).2 (by simp [a])
  have hval : ∀ n : ℤ, (a n).1.1 1 = (n : ℝ) + 1 / 2 := fun n => by simp [a]
  have hc : Continuous fun p : U => p.1.1 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  -- the height takes no integer value on a boundary edge, so it separates the points `a n`
  have key : ∀ n m : ℤ, n < m →
      connectedComponentIn ((𝓡∂ 2).boundary U) (a n) ≠
        connectedComponentIn ((𝓡∂ 2).boundary U) (a m) := by
    intro n m hlt heq
    have hm : a m ∈ connectedComponentIn ((𝓡∂ 2).boundary U) (a n) := by
      rw [heq]
      exact mem_connectedComponentIn (ha m)
    have hpre : IsPreconnected ((fun p : U => p.1.1 1) ''
        connectedComponentIn ((𝓡∂ 2).boundary U) (a n)) :=
      isPreconnected_connectedComponentIn.image _ hc.continuousOn
    have hIcc := hpre.Icc_subset ⟨a n, mem_connectedComponentIn (ha n), rfl⟩ ⟨a m, hm, rfl⟩
    have hnm : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    obtain ⟨p, -, hp⟩ := hIcc (show ((n : ℝ) + 1) ∈ Icc _ _ from
      ⟨by show (a n).1.1 1 ≤ _; rw [hval]; linarith,
        by show _ ≤ (a m).1.1 1; rw [hval]; linarith⟩)
    exact p.2 (n + 1) (by simpa using hp)
  have hinj : Function.Injective fun n : ℤ =>
      connectedComponentIn ((𝓡∂ 2).boundary U) (a n) := by
    intro n m hnm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact key n m hlt hnm
    · exact key m n hgt hnm.symm
  exact (Set.infinite_range_of_injective hinj).mono
    (range_subset_iff.2 fun n => mem_image_of_mem _ (ha n)) hfin

/-- The torus minus the circles over the points of the first circle with real part `0` or
`1 / (n + 1)` is open: those values form a closed set. -/
theorem isOpen_torusArcs : IsOpen {x : Manifold.TorusOverHalfSpace |
        ((Manifold.TorusOverHalfSpace.ofProd.symm x).1 : ℂ).re ∉
          insert (0 : ℝ) (range fun n : ℕ => 1 / ((n : ℝ) + 1))} := by
  have hv : IsClosed (insert (0 : ℝ) (range fun n : ℕ => 1 / ((n : ℝ) + 1))) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range.isClosed
  exact hv.isOpen_compl.preimage (Complex.continuous_re.comp (continuous_subtype_val.comp
    (continuous_fst.comp Manifold.TorusOverHalfSpace.ofProd.symm.continuous)))

/-- **A surface with infinitely many components is not a punctured bordered surface.**  The torus
minus the meridian circles over the points of the first circle whose real part is `0` or
`1 / (n + 1)` is a compact surface without boundary minus an infinite closed set, and a disjoint
union of infinitely many open annuli: it is not a punctured bordered surface. -/
theorem not_isPuncturedBordered_torusArcs
    (oK : Manifold.Orientation (𝓡∂ 2) Manifold.TorusOverHalfSpace) :
    ¬ IsPuncturedBordered (oK.restrictOpens ⟨{x : Manifold.TorusOverHalfSpace |
        ((Manifold.TorusOverHalfSpace.ofProd.symm x).1 : ℂ).re ∉
          insert (0 : ℝ) (range fun n : ℕ => 1 / ((n : ℝ) + 1))}, isOpen_torusArcs⟩) := by
  intro h
  have hfin := finite_connectedComponents_of_isPuncturedBordered h
  set U : TopologicalSpace.Opens Manifold.TorusOverHalfSpace := ⟨_, isOpen_torusArcs⟩ with hU
  -- a point between the values `1 / (n + 2)` and `1 / (n + 1)`
  let c : ℕ → ℝ := fun n => 2 / (2 * (n : ℝ) + 3)
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  have hc1 : ∀ n, c n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hmem : ∀ n, Manifold.TorusOverHalfSpace.mk (Circle.exp (Real.arccos (c n))) 1 ∈ U := by
    intro n hn
    simp only [Manifold.TorusOverHalfSpace.mk, Diffeomorph.symm_apply_apply, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Real.cos_arccos (by linarith [hc0 n]) (hc1 n)] at hn
    rcases hn with hn | ⟨m, hm⟩
    · exact (hc0 n).ne' hn
    · change (1 : ℝ) / ((m : ℝ) + 1) = 2 / (2 * (n : ℝ) + 3) at hm
      rw [div_eq_div_iff (by positivity) (by positivity)] at hm
      have h2 : ((2 * n + 3 : ℕ) : ℝ) = ((2 * (m + 1) : ℕ) : ℝ) := by push_cast; linarith
      have h3 : 2 * n + 3 = 2 * (m + 1) := Nat.cast_injective h2
      omega
  let b : ℕ → U := fun n => ⟨_, hmem n⟩
  let f : U → ℝ := fun x => ((Manifold.TorusOverHalfSpace.ofProd.symm x.1).1 : ℂ).re
  have hf : Continuous f := Complex.continuous_re.comp (continuous_subtype_val.comp
    (continuous_fst.comp (Manifold.TorusOverHalfSpace.ofProd.symm.continuous.comp
      continuous_subtype_val)))
  have hfb : ∀ n, f (b n) = c n := fun n => by
    simp [f, b, Manifold.TorusOverHalfSpace.mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Real.cos_arccos (by linarith [hc0 n]) (hc1 n)]
  have key : ∀ n m : ℕ, n < m → connectedComponent (b n) ≠ connectedComponent (b m) := by
    intro n m hlt heq
    have hm : b m ∈ connectedComponent (b n) := heq ▸ mem_connectedComponent
    have hpre : IsPreconnected (f '' connectedComponent (b n)) :=
      isPreconnected_connectedComponent.image _ hf.continuousOn
    have hnm : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    obtain ⟨x, -, hx⟩ := hpre.Icc_subset ⟨b m, hm, hfb m⟩ ⟨b n, mem_connectedComponent, hfb n⟩
      (show (1 / ((n : ℝ) + 2)) ∈ Icc (c m) (c n) from by
        constructor
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith)
    refine x.2 (Or.inr ⟨n + 1, ?_⟩)
    show (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) = f x
    rw [hx]
    push_cast
    ring
  have hinj : Function.Injective fun n : ℕ => connectedComponent (b n) := by
    intro n m hnm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact key n m hlt hnm
    · exact key m n hgt hnm.symm
  exact (Set.infinite_range_of_injective hinj).mono
    (range_subset_iff.2 fun n => mem_range_self (b n)) hfin

/-! ### Finitely many ends -/

/-- **Finitely many ends.**  A punctured bordered surface has a number `N`, the number of its
punctures, such that every compact subset lies in a compact subset whose complement is the union
of `N` connected pieces, the punctured neighbourhoods of the punctures.  This rests on the
compactness of the surface that is punctured and on the finiteness of the set of punctures. -/
theorem exists_forall_isCompact_compl_eq_iUnion_isPreconnected {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : IsPuncturedBordered o) :
    ∃ N : ℕ, ∀ C : Set S, IsCompact C → ∃ C' : Set S, IsCompact C' ∧ C ⊆ C' ∧
      ∃ F : Fin N → Set S, (∀ i, IsPreconnected (F i)) ∧ C'ᶜ = ⋃ i, F i := by
  obtain ⟨K, _, _, _, oK, P, j, _, _, hP, -, -, hj, hr, -, -⟩ :=
    exists_isOpenEmbedding_of_isPuncturedBordered h
  exact ⟨Nat.card P, fun C hC => exists_isCompact_compl_eq_iUnion_isPreconnected hP hj hr hC⟩

/-- Infinitely many points of the closed half-plane: the point `0` of the bounding line and the
interior points `(1, k)`, `k = 0, 1, 2, …`. -/
def infinitePunctures : Set (EuclideanHalfSpace 2) :=
  {x | x.1 = 0 ∨ (x.1 0 = 1 ∧ x.1 1 ∈ range ((↑) : ℕ → ℝ))}

/-- The set of the points `0` and `(1, k)` is closed in the half-plane. -/
theorem isClosed_infinitePunctures : IsClosed infinitePunctures := by
  have h1 : IsClosed {x : EuclideanHalfSpace 2 | x.1 = 0} :=
    isClosed_eq continuous_subtype_val continuous_const
  have h2 : IsClosed {x : EuclideanHalfSpace 2 | x.1 0 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {x : EuclideanHalfSpace 2 | x.1 1 ∈ range ((↑) : ℕ → ℝ)} :=
    Nat.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)
  exact h1.union (h2.inter h3)

/-- **Infinitely many punctures.**  The closed half-plane minus the boundary point `0` and the
infinitely many interior points `(1, k)`, `k = 0, 1, 2, …`, with any orientation, is not a
punctured bordered surface: circles around `N + 1` of the interior punctures cut off `N + 1`
pieces, so it has infinitely many ends.  It is a surface minus one point of its boundary, but
the surface, the half-plane minus the interior points, is not compact. -/
theorem not_isPuncturedBordered_halfPlane_compl_infinitePunctures
    (o : Manifold.Orientation (𝓡∂ 2)
      (⟨infinitePuncturesᶜ, isClosed_infinitePunctures.isOpen_compl⟩ :
        TopologicalSpace.Opens (EuclideanHalfSpace 2))) :
    ¬ IsPuncturedBordered o := by
  intro h
  obtain ⟨N, hN⟩ := exists_forall_isCompact_compl_eq_iUnion_isPreconnected h
  have hz0 : ∀ k : ℕ, (0 : ℝ) ≤ (!₂[(1 : ℝ), (k : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0 := by
    intro k
    simp
  refine not_forall_isCompact_compl_eq_iUnion_isPreconnected_halfPlane (Z := infinitePunctures)
    rfl (z := fun k => ⟨!₂[(1 : ℝ), (k : ℝ)], hz0 k⟩) ?_ ?_ ?_ N hN
  · intro k l hkl
    have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) hkl
    simpa using h1
  · intro k
    exact Or.inr ⟨by simp, k, by simp⟩
  · intro k x hx hd
    have h0 : |x.1 0 - 1| < 1 := by
      have := PiLp.norm_apply_le (x.1 - !₂[(1 : ℝ), (k : ℝ)]) 0
      rw [← dist_eq_norm] at this
      simpa [Real.norm_eq_abs] using this.trans_lt hd
    have h1 : |x.1 1 - k| < 1 := by
      have := PiLp.norm_apply_le (x.1 - !₂[(1 : ℝ), (k : ℝ)]) 1
      rw [← dist_eq_norm] at this
      simpa [Real.norm_eq_abs] using this.trans_lt hd
    rcases hx with hx | ⟨hx0, m, hm⟩
    · rw [hx] at h0
      norm_num at h0
    · rw [← hm] at h1
      have hmk : m = k := by
        have h2 := abs_lt.1 h1
        have h3 : (m : ℝ) < k + 1 := by linarith [h2.2]
        have h4 : (k : ℝ) < m + 1 := by linarith [h2.1]
        have h5 : m < k + 1 := by exact_mod_cast h3
        have h6 : k < m + 1 := by exact_mod_cast h4
        omega
      subst hmk
      refine Subtype.ext ?_
      ext i
      fin_cases i
      · simpa using hx0
      · simpa using hm.symm

/-- The same non-example in coordinates: the closed half-plane minus the origin and the interior
points `(1, k)`.  A smooth Hausdorff surface minus one point of its boundary is not enough; the
surface from which the points are removed has to be compact. -/
theorem not_isPuncturedBordered_halfPlane_compl_lattice
    (hZ : IsClosed {x : EuclideanHalfSpace 2 | x.1 = 0 ∨ (x.1 0 = 1 ∧ x.1 1 ∈ range ((↑) : ℕ → ℝ))})
    (o : Manifold.Orientation (𝓡∂ 2)
      (⟨{x : EuclideanHalfSpace 2 | x.1 = 0 ∨ (x.1 0 = 1 ∧ x.1 1 ∈ range ((↑) : ℕ → ℝ))}ᶜ,
        hZ.isOpen_compl⟩ : TopologicalSpace.Opens (EuclideanHalfSpace 2))) :
    ¬ IsPuncturedBordered o :=
  not_isPuncturedBordered_halfPlane_compl_infinitePunctures o

/-! ### Connectedness is not required -/

/-- **A punctured bordered surface need not be connected.**  The disjoint union of two closed
discs, each minus one point of its boundary circle, is a punctured bordered surface. -/
theorem exists_isPuncturedBordered_not_connectedSpace :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S),
      IsPuncturedBordered o ∧ ¬ ConnectedSpace S := by
  let p₀ : Manifold.ClosedBall 2 :=
    Manifold.ClosedBall.mk (Manifold.ClosedBall.pole 2) Manifold.ClosedBall.norm_pole.le
  have hp₀ : p₀ ∈ (𝓡∂ 2).boundary (Manifold.ClosedBall 2) := by
    rw [Manifold.ClosedBall.boundary_eq]
    exact Manifold.ClosedBall.norm_pole
  let P : Set (Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2) := {Sum.inl p₀, Sum.inr p₀}
  have hP : P.Finite := (Set.finite_singleton _).insert _
  let U : TopologicalSpace.Opens (Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2) :=
    ⟨Pᶜ, hP.isClosed.isOpen_compl⟩
  let oK := (Manifold.ClosedBall.orientation 2).sum (Manifold.ClosedBall.orientation 2)
  refine ⟨U, inferInstance, inferInstance, inferInstance, oK.restrictOpens U, ?_, ?_⟩
  · refine (isPuncturedBordered_iff_of_diffeomorph hP ⟨_, Or.inl rfl⟩ rfl
      (Diffeomorph.refl (𝓡∂ 2) _ ∞) (Orientation.restrictOpens_preserves oK U)).2 ?_
    intro y hy
    have key : ∀ (f : Manifold.ClosedBall 2 → Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2),
        Continuous f → (∀ z, z ∈ (𝓡∂ 2).boundary (Manifold.ClosedBall 2) →
          f z ∈ (𝓡∂ 2).boundary (Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2)) →
        ∀ z ∈ (𝓡∂ 2).boundary (Manifold.ClosedBall 2),
          f p₀ ∈ connectedComponentIn
            ((𝓡∂ 2).boundary (Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2)) (f z) := by
      intro f hf hb z hz
      have hsub : f '' (𝓡∂ 2).boundary (Manifold.ClosedBall 2) ⊆
          (𝓡∂ 2).boundary (Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2) :=
        Set.image_subset_iff.2 fun w hw => hb w hw
      exact (isPreconnected_boundary_closedBall.image f hf.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem f hz) hsub (mem_image_of_mem f hp₀)
    rw [ModelWithCorners.boundary_disjointUnion] at hy
    rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · refine ⟨_, key Sum.inl continuous_inl (fun w hw => ?_) z hz, Or.inl rfl⟩
      rw [ModelWithCorners.boundary_disjointUnion]
      exact Or.inl ⟨w, hw, rfl⟩
    · refine ⟨_, key Sum.inr continuous_inr (fun w hw => ?_) z hz, Or.inr rfl⟩
      rw [ModelWithCorners.boundary_disjointUnion]
      exact Or.inr ⟨w, hw, rfl⟩
  · intro hc
    let c : Manifold.ClosedBall 2 := Manifold.ClosedBall.mk 0 (by simp)
    have hcp : c ≠ p₀ := fun h => by
      have := congrArg (fun x : Manifold.ClosedBall 2 => ‖x.val‖) h
      simp [c, p₀, Manifold.ClosedBall.norm_pole] at this
    have hl : Sum.inl c ∈ U := by
      show Sum.inl c ∉ P
      simp [P, hcp]
    have hr : Sum.inr c ∈ U := by
      show Sum.inr c ∉ P
      simp [P, hcp]
    have hclopen : IsClopen {x : U | (x.1).isLeft = true} := by
      have h : IsClopen (range (Sum.inl : Manifold.ClosedBall 2 → _ ⊕ Manifold.ClosedBall 2)) :=
        ⟨isClosed_range_inl, isOpen_range_inl⟩
      have he : {x : U | (x.1).isLeft = true} = Subtype.val ⁻¹' range Sum.inl := by
        ext ⟨x, hx⟩
        rcases x with x | x <;> simp
      exact he ▸ h.preimage continuous_subtype_val
    rcases isClopen_iff.1 hclopen with h | h
    · have hm : (⟨Sum.inl c, hl⟩ : U) ∈ {x : U | (x.1).isLeft = true} := rfl
      rw [h] at hm
      exact hm
    · have := (h ▸ mem_univ (⟨Sum.inr c, hr⟩ : U) : (⟨Sum.inr c, hr⟩ : U) ∈ {x : U | (x.1).isLeft = true})
      simp at this

/-- **A closed component needs no puncture** if another component has one: the disjoint union of two
tori minus one point is a punctured bordered surface. -/
theorem isPuncturedBordered_torus_sum_torus_compl_singleton
    (oK : Manifold.Orientation (𝓡∂ 2) (Manifold.TorusOverHalfSpace ⊕ Manifold.TorusOverHalfSpace))
    (p : Manifold.TorusOverHalfSpace) :
    IsPuncturedBordered (oK.restrictOpens ⟨{Sum.inr p}ᶜ, isOpen_compl_singleton⟩) := by
  refine (isPuncturedBordered_iff_of_diffeomorph (finite_singleton _) (singleton_nonempty _) rfl
    (Diffeomorph.refl (𝓡∂ 2) _ ∞) (Orientation.restrictOpens_preserves oK _)).2 fun y hy => ?_
  rw [ModelWithCorners.boundary_disjointUnion, Manifold.TorusOverHalfSpace.boundary_eq_empty,
    image_empty, image_empty, empty_union] at hy
  exact hy.elim

end Surface.PuncturedBorderedSanity
