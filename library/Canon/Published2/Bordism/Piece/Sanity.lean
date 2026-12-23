/-
Tests for pieces of a manifold.
-/
import Canon.Bordism.Domain
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.RoundDisc
import Canon.Lemmas.Links2.Manifold.ImmersionLift
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Published2.Bordism.Piece

/-!
# Tests for pieces of a manifold

* Every bordism is a piece of its own manifold, and a piece of a piece is a piece.
* A piece has the dimension of the manifold and is compact.  Its interior is open in the manifold;
  in a manifold without boundary, the points of the two ends are exactly the frontier points.
* A piece without ends is a union of components of the manifold: in a connected manifold it is
  empty or everything.
* A piece is determined by its set of points.
* An oriented bordism realised as a closed domain of an oriented manifold is a piece.
* The closed unit disc is a piece of the plane, from the empty manifold to the unit circle.
* The plane has no non-empty piece without ends.
-/

namespace Published2.BordismPieceSanity

open Bordism Filter Function Module Set Topology
open scoped Manifold ContDiff

variable {m : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {A B C D : Unoriented.BordismB.ClosedManifold m}

/-- Every bordism is a piece of its own manifold. -/
def whole (W : Unoriented.BordismB A B) : Piece (𝓡∂ (m + 1)) W.carrier A B where
  toBordismB := W
  incl := id
  contMDiff_incl := contMDiff_id
  injective_incl := injective_id
  bijective_mfderiv_incl x := by
    rw [mfderiv_id]
    exact bijective_id

/-- A piece of a piece of `M` is a piece of `M`. -/
def trans (P : Piece I M A B) (Q : Piece (𝓡∂ (m + 1)) P.carrier C D) : Piece I M C D where
  toBordismB := Q.toBordismB
  incl := P.incl ∘ Q.incl
  contMDiff_incl := P.contMDiff_incl.comp Q.contMDiff_incl
  injective_incl := P.injective_incl.comp Q.injective_incl
  bijective_mfderiv_incl x := by
    rw [mfderiv_comp x ((P.contMDiff_incl _).mdifferentiableAt (by simp))
      ((Q.contMDiff_incl x).mdifferentiableAt (by simp))]
    exact (P.bijective_mfderiv_incl _).comp (Q.bijective_mfderiv_incl x)

/-- A non-empty piece has the dimension of the manifold. -/
theorem finrank_eq (P : Piece I M A B) [Nonempty P.carrier] : finrank ℝ E = m + 1 := by
  obtain ⟨x⟩ := ‹Nonempty P.carrier›
  have h := (LinearEquiv.ofBijective (mfderiv (𝓡∂ (m + 1)) I P.incl x).toLinearMap
    (P.bijective_mfderiv_incl x)).finrank_eq
  exact h.symm.trans (finrank_euclideanSpace_fin (𝕜 := ℝ))

/-- A piece is a compact part of the manifold. -/
theorem isCompact_range (P : Piece I M A B) : IsCompact (range P.incl) :=
  _root_.isCompact_range P.contMDiff_incl.continuous

variable [FiniteDimensional ℝ E]

/-- At an interior point of a piece the embedding is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_incl (P : Piece I M A B) {x : P.carrier}
    (hx : (𝓡∂ (m + 1)).IsInteriorPoint x) : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) I ∞ P.incl x := by
  have := FiniteDimensional.complete ℝ E
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx
    (Eventually.of_forall P.contMDiff_incl) (P.bijective_mfderiv_incl x)

/-- The interior points of a piece are interior points of its image in the manifold. -/
theorem range_mem_nhds (P : Piece I M A B) {x : P.carrier}
    (hx : (𝓡∂ (m + 1)).IsInteriorPoint x) : range P.incl ∈ 𝓝 (P.incl x) := by
  have h := isLocalDiffeomorphAt_incl P hx
  filter_upwards [h.localInverse_eventuallyEq_right] with y hy
  exact ⟨_, hy⟩

/-- In a manifold without boundary, a point of the piece is an interior point of its image exactly
when it is an interior point of the bordism. -/
theorem range_mem_nhds_iff [T2Space M] [BoundarylessManifold I M] (P : Piece I M A B)
    {x : P.carrier} : range P.incl ∈ 𝓝 (P.incl x) ↔ (𝓡∂ (m + 1)).IsInteriorPoint x := by
  refine ⟨fun h => ?_, range_mem_nhds P⟩
  have hx : Nonempty P.carrier := ⟨x⟩
  have hemb := (P.contMDiff_incl.continuous.isClosedEmbedding P.injective_incl).isEmbedding
  have hr : ∀ᶠ y in 𝓝 (P.incl x), P.incl (invFun P.incl y) = y := by
    filter_upwards [h] with y hy
    exact invFun_eq hy
  have hl : invFun P.incl (P.incl x) = x := leftInverse_invFun P.injective_incl x
  have hg : ContMDiffAt I (𝓡∂ (m + 1)) ∞ (invFun P.incl) (P.incl x) := by
    refine contMDiffAt_of_comp_of_injective_mfderiv P.contMDiff_incl hemb.isInducing
      (P.bijective_mfderiv_incl _).1 ?_
    exact contMDiffAt_id.congr_of_eventuallyEq hr
  have hgd : MDifferentiableAt I (𝓡∂ (m + 1)) (invFun P.incl) (P.incl x) :=
    hg.mdifferentiableAt (by simp)
  have hsurj : Surjective (mfderiv I (𝓡∂ (m + 1)) (invFun P.incl) (P.incl x)) := by
    have hid : invFun P.incl ∘ P.incl = id := funext (leftInverse_invFun P.injective_incl)
    have hc := mfderiv_comp x hgd ((P.contMDiff_incl x).mdifferentiableAt (by simp))
    rw [hid, mfderiv_id] at hc
    exact fun v => ⟨mfderiv (𝓡∂ (m + 1)) I P.incl x v, (DFunLike.congr_fun hc v).symm⟩
  have hint := hgd.isInteriorPoint_of_surjective_mfderiv hsurj BoundarylessManifold.isInteriorPoint
  rwa [hl] at hint

/-- In a manifold without boundary, the frontier of a piece consists of its two ends. -/
theorem frontier_range_eq [T2Space M] [BoundarylessManifold I M] (P : Piece I M A B) :
    frontier (range P.incl) = P.incl '' (P.inCollar '' {p | p.1.1 0 = 0}) ∪
      P.incl '' (P.outCollar '' {p | p.1.1 0 = 0}) := by
  rw [← image_union, ← P.boundary_eq, (isCompact_range P).isClosed.frontier_eq]
  ext y
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    refine ⟨x, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds, range_mem_nhds_iff] at hx
    exact ((𝓡∂ (m + 1)).isBoundaryPoint_iff_not_isInteriorPoint x).2 hx
  · rintro ⟨x, hx, rfl⟩
    refine ⟨mem_range_self x, ?_⟩
    rw [mem_interior_iff_mem_nhds, range_mem_nhds_iff]
    exact ((𝓡∂ (m + 1)).isBoundaryPoint_iff_not_isInteriorPoint x).1 hx

/-- A piece is determined by its set of points: two pieces with the same points are identified by
exactly one diffeomorphism over the manifold. -/
theorem existsUnique_diffeomorph [T2Space M] (P : Piece I M A B) (Q : Piece I M C D)
    (h : range P.incl = range Q.incl) :
    ∃! φ : P.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ Q.carrier, ∀ x, Q.incl (φ x) = P.incl x := by
  let e : P.carrier ≃ Q.carrier := (Equiv.ofInjective _ P.injective_incl).trans
    ((Equiv.setCongr h).trans (Equiv.ofInjective _ Q.injective_incl).symm)
  have he : ∀ x, Q.incl (e x) = P.incl x := fun x =>
    Equiv.apply_ofInjective_symm Q.injective_incl _
  have he' : ∀ y, P.incl (e.symm y) = Q.incl y := fun y => by rw [← he, e.apply_symm_apply]
  refine ⟨⟨e, fun x => ?_, fun y => ?_⟩, he, fun φ hφ => ?_⟩
  · refine contMDiffAt_of_comp_of_injective_mfderiv Q.contMDiff_incl
      (Q.contMDiff_incl.continuous.isClosedEmbedding Q.injective_incl).isEmbedding.isInducing
      (Q.bijective_mfderiv_incl _).1 ?_
    rw [show Q.incl ∘ e = P.incl from funext he]
    exact P.contMDiff_incl x
  · refine contMDiffAt_of_comp_of_injective_mfderiv P.contMDiff_incl
      (P.contMDiff_incl.continuous.isClosedEmbedding P.injective_incl).isEmbedding.isInducing
      (P.bijective_mfderiv_incl _).1 ?_
    rw [show P.incl ∘ e.symm = Q.incl from funext he']
    exact Q.contMDiff_incl y
  · exact Diffeomorph.ext fun x => Q.injective_incl ((hφ x).trans (he x).symm)

section Closed

variable [IsEmpty A.carrier] [IsEmpty B.carrier]

/-- A piece without ends is open and closed in the manifold. -/
theorem isClopen_range [T2Space M] (P : Piece I M A B) : IsClopen (range P.incl) := by
  refine ⟨(isCompact_range P).isClosed, isOpen_iff_mem_nhds.2 ?_⟩
  rintro _ ⟨x, rfl⟩
  refine range_mem_nhds P (((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hx => ?_)
  have h : x ∈ (𝓡∂ (m + 1)).boundary P.carrier := hx
  rw [P.boundary_eq] at h
  rcases h with ⟨p, -, -⟩ | ⟨p, -, -⟩
  · exact isEmptyElim p.2
  · exact isEmptyElim p.2

/-- A non-empty piece without ends of a connected manifold is the whole manifold. -/
theorem bijective_incl [T2Space M] [PreconnectedSpace M] (P : Piece I M A B) [Nonempty P.carrier] :
    Bijective P.incl :=
  ⟨P.injective_incl, range_eq_univ.1 ((isClopen_range P).eq_univ (range_nonempty _))⟩

/-- Non-example.  A connected manifold that is not compact, for instance the plane, has no
non-empty piece without ends. -/
theorem isEmpty_carrier [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
    (P : Piece I M A B) : IsEmpty P.carrier := by
  by_contra h
  rw [not_isEmpty_iff] at h
  have h1 := isCompact_range P
  rw [(bijective_incl P).2.range_eq] at h1
  exact noncompact_univ M h1

end Closed

section Oriented

variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {o : Manifold.Orientation I X} {A B : BordismB.ClosedOrientedManifold m} {W : BordismB A B}

/-- A map that preserves orientation has bijective differentials. -/
theorem bijective_mfderiv_of_preserves {ι : W.carrier → X} (h : W.orientation.Preserves o ι)
    (x : W.carrier) : Bijective (mfderiv (𝓡∂ (m + 1)) I ι x) := by
  obtain ⟨e, he, -⟩ := h x
  rw [show ⇑(mfderiv (𝓡∂ (m + 1)) I ι x) = e from funext fun v => (he v).symm]
  exact e.bijective

/-- Link.  An oriented bordism realised as a closed domain of an oriented manifold is a piece of
it, once the orientations are forgotten. -/
def ofIsDomain {ι : W.carrier → X} (h : BordismB.IsDomain o W ι) : Piece I X A.forget B.forget where
  toBordismB := W.forget
  incl := ι
  contMDiff_incl := h.2.1
  injective_incl := h.1
  bijective_mfderiv_incl := bijective_mfderiv_of_preserves h.2.2.2

end Oriented

/-- Example.  The closed unit disc is a piece of the plane, from the empty manifold to the unit
circle. -/
noncomputable def disc : Piece (𝓡 2) (EuclideanSpace ℝ (Fin 2))
    (Unoriented.BordismB.ClosedManifold.empty 1)
    (BordismB.ClosedOrientedManifold.sphere 1).forget :=
  ofIsDomain (o := Manifold.Orientation.euclidean 2) (W := BordismB.roundDisc)
    (ι := BordismB.roundDiscVal) ⟨BordismB.isSmoothDomain_roundDiscVal.injective,
      BordismB.isSmoothDomain_roundDiscVal.contMDiff, BordismB.isSmoothDomain_roundDiscVal.lift,
      BordismB.preserves_roundDiscVal⟩

/-- Its points are those of the closed unit disc. -/
theorem range_disc_incl : range disc.incl = Metric.closedBall 0 1 :=
  BordismB.range_roundDiscVal

/-- Its outgoing end is the unit circle. -/
theorem disc_incl_outCollar (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    disc.incl (disc.outCollar (Manifold.halfLineMk 0, z)) = z := by
  refine (BordismB.roundDiscVal_outCollar _ z).trans ?_
  simp [Manifold.halfLineMk]

/-- Non-example.  The open unit disc is no piece of the plane: it is not compact. -/
theorem range_incl_ne_ball (P : Piece (𝓡 2) (EuclideanSpace ℝ (Fin 2)) A B) :
    range P.incl ≠ Metric.ball 0 1 := fun h => by
  have h1 := (isCompact_range P).isClosed.closure_eq
  rw [h, closure_ball _ one_ne_zero] at h1
  have h2 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Metric.closedBall 0 1 := by simp
  rw [h1] at h2
  simp at h2

end Published2.BordismPieceSanity
