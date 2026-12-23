/-
Tests for smooth collars.
-/
import Canon.AlgebraicTopology.TQFT.Extended.BoundaryCondition
import Canon.Bordism.SigmaManifold
import Canon.Lemmas.Links2.Manifold.ClosedBallCollar
import Canon.Lemmas.Manifold.HalfLine
import Canon.Published2.CollarGluing
import Canon.Published2.HalfCollar.Smooth

/-!
# Tests for smooth collars

* The radial map `(t, x) ↦ (1 + t)⁻¹ x` is a collar of the unit sphere in the closed unit ball.
* A point of a collar over a manifold without boundary lies in the boundary exactly if its height is
  zero. So a manifold without boundary has no collar, unless it is empty.
* The collars of the whole boundary in `BordismB.SigmaManifold.IsCollar` are the smooth collars that
  begin with the given identification of the boundary.
* A smooth collar of the whole boundary, with the half line squeezed into `[0, 1)`, is a collar as
  in `Manifold.BoundaryCollar`.
* The maps in the gluing data `Published2.CollarGluing` are the smooth collars with a closed bottom.
-/

namespace Published2.SmoothCollarSanity

open HalfCollar
open scoped Manifold ContDiff

/-- The radial collar of the unit sphere in the closed unit ball. -/
theorem isSmoothCollar_closedBall (m : ℕ) :
    IsSmoothCollar (𝓡 m) (𝓡∂ (m + 1)) (ClosedBall.collar (m := m)) :=
  ⟨ClosedBall.isLocalDiffeomorph_collar, ClosedBall.injective_collar⟩

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {I : ModelWithCorners ℝ E H} {N M : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {c : EuclideanHalfSpace 1 × N → M}

/-- The half line has one boundary point. -/
theorem isBoundaryPoint_halfLine (t : EuclideanHalfSpace 1) : (𝓡∂ 1).IsBoundaryPoint t ↔ t = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  refine ⟨fun h => EuclideanHalfSpace.ext _ _ (PiLp.ext fun i => ?_), fun h => ?_⟩
  · rw [Subsingleton.elim i 0]
    exact h.symm
  · subst h
    rfl

/-- Over a manifold without boundary, the boundary points of a collar are those of height zero. -/
theorem isBoundaryPoint_iff [BoundarylessManifold J N] (h : IsSmoothCollar J I c)
    (t : EuclideanHalfSpace 1) (x : N) : I.IsBoundaryPoint (c (t, x)) ↔ t = 0 := by
  rw [← (h.isLocalDiffeomorph (t, x)).isBoundaryPoint_iff (by simp), ← isBoundaryPoint_halfLine]
  change (t, x) ∈ ((𝓡∂ 1).prod J).boundary (EuclideanHalfSpace 1 × N) ↔ _
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  exact and_iff_left trivial

/-- A manifold without boundary has no collar. -/
theorem not_isSmoothCollar [Nonempty N] [BoundarylessManifold I M]
    (c : EuclideanHalfSpace 1 × N → M) : ¬ IsSmoothCollar J I c := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty N›
  have h1 : (0, x) ∈ ((𝓡∂ 1).prod J).interior (EuclideanHalfSpace 1 × N) :=
    ((h.isLocalDiffeomorph (0, x)).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint
  rw [ModelWithCorners.interior_prod] at h1
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 h1.1
    ((isBoundaryPoint_halfLine 0).2 rfl)

/-- The collars of the boundary of the library are the smooth collars that begin with the given
identification of the boundary. -/
theorem sigmaManifold_isCollar_iff {m : ℕ} {S : BordismB.ClosedOrientedManifold m}
    (A : BordismB.SigmaManifold S) (a : EuclideanHalfSpace 1 × S.carrier → A.carrier) :
    A.IsCollar a ↔ IsSmoothCollar (𝓡 m) (𝓡∂ (m + 1)) a ∧
      ∀ p, a (Manifold.halfLineMk 0, p) = A.boundaryMap p :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- The gluing data of the library are pairs of smooth collars with closed bottoms. -/
theorem exists_collarGluing_iff {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] (c : EuclideanHalfSpace 1 × N → M) (c' : EuclideanHalfSpace 1 × N → M') :
    (∃ G : CollarGluing I J M M' N, G.left = c ∧ G.right = c') ↔
      (IsSmoothCollar J I c ∧ IsClosed (Set.range fun x => c (0, x))) ∧
        IsSmoothCollar J I c' ∧ IsClosed (Set.range fun x => c' (0, x)) := by
  refine ⟨?_, fun ⟨⟨h, h0⟩, h', h0'⟩ => ⟨⟨c, c', h.1, h'.1, h.2, h'.2, h0, h0'⟩, rfl, rfl⟩⟩
  rintro ⟨G, rfl, rfl⟩
  exact ⟨⟨⟨G.isLocalDiffeomorph_left, G.injective_left⟩, G.isClosed_left⟩,
    ⟨G.isLocalDiffeomorph_right, G.injective_right⟩, G.isClosed_right⟩

/-- A smooth collar of the whole boundary, with the half line squeezed into `[0, 1)`, is a collar as
in `Manifold.BoundaryCollar`. -/
theorem exists_boundaryCollar [Nonempty N] [BoundarylessManifold J N] (h : IsSmoothCollar J I c)
    (hc : I.boundary M ⊆ Set.range fun x => c (0, x)) :
    ∃ B : Manifold.BoundaryCollar I M, ∀ x (t : Set.Ico (0 : ℝ) 1) (hx : c (0, x) ∈ I.boundary M),
      B.toFun (⟨c (0, x), hx⟩, t) = c (Manifold.halfLineMk (t / (1 - t)), x) := by
  have h0 : Manifold.halfLineMk 0 = 0 := by
    refine Manifold.halfLine_ext ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans ?_)
    rfl
  let d := Function.invFun c
  have hd : ∀ p, d (c p) = p := Function.leftInverse_invFun h.injective
  have hinv : ContMDiffOn I ((𝓡∂ 1).prod J) ∞ d (Set.range c) := by
    rintro _ ⟨p, rfl⟩
    have hp := (h.isLocalDiffeomorph p).localInverse.open_source.mem_nhds
      (h.isLocalDiffeomorph p).localInverse_mem_source
    refine (((h.isLocalDiffeomorph p).localInverse_contMDiffOn.contMDiffAt hp).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [hp] with y hy
    exact (congrArg d ((h.isLocalDiffeomorph p).localInverse_right_inv hy)).symm.trans (hd _)
  have hb : ∀ x, c (0, x) ∈ I.boundary M := fun x => (isBoundaryPoint_iff h 0 x).2 rfl
  let f : M × ℝ → M := fun p => c (Manifold.halfLineMk (p.2 / (1 - p.2)), (d p.1).2)
  let g : M → M × ℝ := fun y => (c (0, (d y).2),
    Manifold.halfLineCoord (d y).1 / (1 + Manifold.halfLineCoord (d y).1))
  have hf : ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ f (I.boundary M ×ˢ Set.Ico 0 1) := by
    refine h.isLocalDiffeomorph.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk ?_ ?_)
    · rw [Manifold.contMDiffOn_iff_halfLineCoord_comp]
      have h1 : ContDiffOn ℝ ∞ (fun t : ℝ => t / (1 - t)) (Set.Ico 0 1) :=
        contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun t ht => (sub_pos.2 ht.2).ne'
      refine (h1.contMDiffOn.comp contMDiffOn_snd fun p hp => hp.2).congr fun p hp => ?_
      exact Manifold.halfLineCoord_mk_of_nonneg (div_nonneg hp.2.1 (sub_pos.2 hp.2.2).le)
    · refine contMDiff_snd.comp_contMDiffOn (hinv.comp contMDiffOn_fst fun p hp => ?_)
      obtain ⟨x, hx⟩ := hc hp.1
      exact ⟨_, hx⟩
  have hg : ContMDiffOn I (I.prod 𝓘(ℝ)) ∞ g (Set.range c) := by
    refine ContMDiffOn.prodMk (h.isLocalDiffeomorph.contMDiff.comp_contMDiffOn
      (contMDiffOn_const.prodMk (contMDiff_snd.comp_contMDiffOn hinv))) ?_
    have h1 : ContDiffOn ℝ ∞ (fun t : ℝ => t / (1 + t)) (Set.Ici 0) :=
      contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun t ht =>
        (add_pos_of_pos_of_nonneg one_pos ht).ne'
    exact h1.contMDiffOn.comp (Manifold.contMDiff_halfLineCoord.comp_contMDiffOn
      (contMDiff_fst.comp_contMDiffOn hinv)) fun y _ => Manifold.halfLineCoord_nonneg _
  have hr : Set.range (fun p : I.boundary M × Set.Ico (0 : ℝ) 1 => f (p.1, p.2)) = Set.range c := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun p => ⟨_, rfl⟩)
      (Set.range_subset_iff.2 fun p => ?_)
    have h1 := Manifold.halfLineCoord_nonneg p.1
    have h2 : 0 < 1 + Manifold.halfLineCoord p.1 := add_pos_of_pos_of_nonneg one_pos h1
    refine ⟨(⟨_, hb p.2⟩, ⟨Manifold.halfLineCoord p.1 / (1 + Manifold.halfLineCoord p.1),
      div_nonneg h1 h2.le, (div_lt_one h2).2 (lt_one_add _)⟩), ?_⟩
    have h3 : Manifold.halfLineCoord p.1 / (1 + Manifold.halfLineCoord p.1) /
        (1 - Manifold.halfLineCoord p.1 / (1 + Manifold.halfLineCoord p.1)) =
          Manifold.halfLineCoord p.1 := by
      field_simp
      ring
    simp only [f, hd, h3, Manifold.halfLineMk_coord]
  refine ⟨⟨fun p => f (p.1, p.2), fun x => ?_, ⟨f, hf, fun p => rfl⟩,
    hr ▸ h.isLocalDiffeomorph.isOpenMap.isOpen_range, ⟨g, hr ▸ hg, fun p => ?_⟩⟩, fun x t hx => ?_⟩
  · obtain ⟨y, hy⟩ := hc x.2
    simp [f, ← hy, hd, h0]
  · obtain ⟨y, hy⟩ := hc p.1.2
    have h1 : 0 < 1 - (p.2 : ℝ) := sub_pos.2 p.2.2.2
    have h2 : (p.2 : ℝ) / (1 - p.2) / (1 + (p.2 : ℝ) / (1 - p.2)) = p.2 := by
      field_simp
      ring
    simp only [f, g, hd, Manifold.halfLineCoord_mk_of_nonneg (div_nonneg p.2.2.1 h1.le), h2]
    simp only [← hy, hd]
  · simp [f, hd]

end Published2.SmoothCollarSanity
