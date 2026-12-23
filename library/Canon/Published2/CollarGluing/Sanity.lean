/-
Tests of manifolds glued along collars.
-/
import Canon.Lemmas.Links2.CollarGluing.AttachCylinder
import Canon.Lemmas.Manifold.HalfPlaneEdge
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Bordism.Glue
import Canon.Published2.CollarGluing

/-!
# Tests of manifolds glued along collars

Two half lines glued along their end points are a real line, and two intervals can be glued, too.
A manifold without boundary has no collar of a non-empty piece.  In general the copies of the common
piece are boundary points of the two manifolds and become interior points of the glued manifold,
which loses no other boundary point; the glued manifold is Hausdorff.  The smooth functions on it
are those that are smooth on both pieces and along the two-sided collar.  For two composable
bordisms the glued manifold is the carrier of their composite in the library.
-/

namespace Published2.CollarGluingSanity

noncomputable section

open Set Function Manifold CollarGluing
open scoped ContDiff

/-! ### Two half lines -/

/-- The end point of the half line is a closed subset. -/
theorem isClosed_zero : IsClosed {(0 : EuclideanHalfSpace 1)} :=
  HalfPlaneEdge.boundary_halfLine ▸ (𝓡∂ 1).isClosed_boundary (n := 1) one_ne_zero

/-- Two half lines `[0, ∞)`, to be glued along their end points; the collar of the end point is
the half line itself. -/
def halfLines : CollarGluing (𝓡∂ 1) (𝓡 0) (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 0)) where
  left := Prod.fst
  right := Prod.fst
  isLocalDiffeomorph_left := isLocalDiffeomorph_fst_prod_euclidean_zero _ _ _
  isLocalDiffeomorph_right := isLocalDiffeomorph_fst_prod_euclidean_zero _ _ _
  injective_left _ _ h := Prod.ext h (Subsingleton.elim _ _)
  injective_right _ _ h := Prod.ext h (Subsingleton.elim _ _)
  isClosed_left := by simpa using isClosed_zero
  isClosed_right := by simpa using isClosed_zero

/-- A point of the first half line on the two-sided collar. -/
theorem inl_halfLines (t : EuclideanHalfSpace 1) :
    halfLines.inl t = halfLines.bicollar (-halfLineCoord t, 0) :=
  halfLines.inl_eq_bicollar_iff.2
    ⟨neg_nonpos.2 (halfLineCoord_nonneg t), by rw [neg_neg, halfLineMk_coord]; rfl⟩

/-- A point of the second half line on the two-sided collar. -/
theorem inr_halfLines (t : EuclideanHalfSpace 1) :
    halfLines.inr t = halfLines.bicollar (halfLineCoord t, 0) :=
  halfLines.inr_eq_bicollar_iff.2 ⟨halfLineCoord_nonneg t, by rw [halfLineMk_coord]; rfl⟩

/-- Two half lines glued along their end points are a line: there is a diffeomorphism onto `ℝ`
which is `-t` on the first and `t` on the second half line. -/
theorem exists_diffeomorph_halfLines :
    ∃ D : halfLines.Space ≃ₘ⟮𝓡∂ 1, 𝓘(ℝ)⟯ ℝ,
      (∀ t, D (halfLines.inl t) = -halfLineCoord t) ∧
        ∀ t, D (halfLines.inr t) = halfLineCoord t := by
  have hb : Bijective halfLines.bicollar := by
    refine ⟨halfLines.isOpenEmbedding_bicollar.injective, fun p => ?_⟩
    rcases halfLines.exists_inl_or_inr p with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨_, (inl_halfLines t).symm⟩
    · exact ⟨_, (inr_halfLines t).symm⟩
  have hf : Bijective (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 0) → ℝ) :=
    ⟨fun _ _ h => Prod.ext h (Subsingleton.elim _ _), fun t => ⟨(t, 0), rfl⟩⟩
  let B := halfLines.isLocalDiffeomorph_bicollar.diffeomorphOfBijective hb
  let F := (isLocalDiffeomorph_fst_prod_euclidean_zero 𝓘(ℝ) ℝ ∞).diffeomorphOfBijective hf
  refine ⟨B.symm.trans F, fun t => ?_, fun t => ?_⟩
  · have h : B.symm (halfLines.inl t) = (-halfLineCoord t, 0) := by
      rw [inl_halfLines]
      exact B.symm_apply_apply _
    show F (B.symm (halfLines.inl t)) = _
    rw [h]
    rfl
  · have h : B.symm (halfLines.inr t) = (halfLineCoord t, 0) := by
      rw [inr_halfLines]
      exact B.symm_apply_apply _
    show F (B.symm (halfLines.inr t)) = _
    rw [h]
    rfl

/-- The coordinate of the line, `-t` on the first and `t` on the second half line, is smooth. -/
theorem contMDiff_halfLines (f : halfLines.Space → ℝ)
    (h1 : ∀ t, f (GluedSpace.inl _ _ t) = -halfLineCoord t)
    (h2 : ∀ t, f (GluedSpace.inr _ _ t) = halfLineCoord t) : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ f := by
  obtain ⟨D, hl, hr⟩ := exists_diffeomorph_halfLines
  refine D.contMDiff.congr fun p => ?_
  rcases halfLines.exists_inl_or_inr p with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact (h1 t).trans (hl t).symm
  · exact (h2 t).trans (hr t).symm

/-- A real line is connected, so the two end points are indeed identified. -/
theorem connectedSpace_halfLines : ConnectedSpace halfLines.Space := by
  obtain ⟨D, -⟩ := exists_diffeomorph_halfLines
  exact D.symm.surjective.connectedSpace D.symm.continuous

/-- Two closed intervals can be glued at one end: a collar need not be closed. -/
theorem nonempty_intervals :
    Nonempty (CollarGluing (𝓡∂ 1) (𝓡 0) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)
      (EuclideanSpace ℝ (Fin 0))) := by
  have h1 : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞
      fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) => (bottomCollar p).1 := fun p =>
    (isLocalDiffeomorph_bottomCollar p).comp _ _
      (isLocalDiffeomorph_fst_prod_euclidean_zero _ _ _ _)
  have h2 : Injective
      fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) => (bottomCollar p).1 :=
    fun p q h => injective_bottomCollar (Prod.ext h (Subsingleton.elim _ _))
  have h3 : IsClosed (range fun y : EuclideanSpace ℝ (Fin 0) =>
      (bottomCollar ((0 : EuclideanHalfSpace 1), y)).1) := (finite_range _).isClosed
  exact ⟨⟨_, _, h1, h1, h2, h2, h3, h3⟩⟩

/-! ### The common piece -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] (c : CollarGluing I J X X' Y)

/-- The copy of the common piece in the first manifold lies in the boundary. -/
theorem isBoundaryPoint_left (y : Y) : I.IsBoundaryPoint (c.left (0, y)) := by
  refine ((c.isLocalDiffeomorph_left (0, y)).isBoundaryPoint_iff (by simp)).1 ?_
  have h : ((0, y) : EuclideanHalfSpace 1 × Y) ∈ ((𝓡∂ 1).prod J).boundary _ := by
    rw [ModelWithCorners.boundary_prod, HalfPlaneEdge.boundary_halfLine]
    exact Or.inr ⟨rfl, mem_univ y⟩
  exact h

/-- Nothing can be glued to a manifold without boundary along a non-empty piece. -/
theorem isEmpty_of_boundaryless [BoundarylessManifold I X] [Nonempty Y] :
    IsEmpty (CollarGluing I J X X' Y) :=
  ⟨fun c => ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1
    BoundarylessManifold.isInteriorPoint) (isBoundaryPoint_left c (Classical.arbitrary Y))⟩

/-- For instance, no point of the line has a collar. -/
theorem isEmpty_line : IsEmpty (CollarGluing 𝓘(ℝ) (𝓡 0) ℝ ℝ (EuclideanSpace ℝ (Fin 0))) :=
  isEmpty_of_boundaryless

/-- The common piece, if it has no boundary itself, lies in the interior of the glued manifold. -/
theorem isInteriorPoint_seam [BoundarylessManifold J Y] (y : Y) :
    I.IsInteriorPoint (c.inl (c.left (0, y))) := by
  rw [← bicollar_zero]
  exact ((c.isLocalDiffeomorph_bicollar (0, y)).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

/-- The other boundary points of the first manifold remain boundary points. -/
theorem isBoundaryPoint_inl_iff [BoundarylessManifold J Y] (x : X) :
    I.IsBoundaryPoint (c.inl x) ↔
      I.IsBoundaryPoint x ∧ x ∉ range fun y => c.left (0, y) := by
  by_cases hx : x ∈ range fun y => c.left (0, y)
  · obtain ⟨y, rfl⟩ := hx
    have h := (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (isInteriorPoint_seam c y)
    simp [h]
  · simp only [hx, not_false_eq_true, and_true]
    exact ((c.isLocalDiffeomorphAt_inl hx).isBoundaryPoint_iff (by simp)).symm

/-- The two-sided collar runs backwards in the first manifold and forwards in the second. -/
theorem bicollar_apply {t : ℝ} (ht : 0 ≤ t) (y : Y) :
    c.bicollar (-t, y) = c.inl (c.left (halfLineMk t, y)) ∧
      c.bicollar (t, y) = c.inr (c.right (halfLineMk t, y)) := by
  rw [c.bicollar_of_nonpos (neg_nonpos.2 ht), neg_neg, c.bicollar_of_nonneg ht]
  exact ⟨rfl, rfl⟩

/-- The two-sided collar is a diffeomorphism onto an open subset of the glued manifold. -/
theorem bicollar_smooth : IsLocalDiffeomorph (𝓘(ℝ).prod J) I ∞ c.bicollar ∧ Injective c.bicollar :=
  ⟨c.isLocalDiffeomorph_bicollar, c.isOpenEmbedding_bicollar.injective⟩

/-- The glued manifold is Hausdorff when the two manifolds are. -/
theorem t2Space [T2Space X] [T2Space X'] : T2Space c.Space :=
  inferInstance

/-- A real function on the glued manifold is smooth exactly when it is smooth on the two manifolds
away from the common piece and along the two-sided collar. -/
theorem contMDiff_real_iff (f : c.Space → ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ f ↔
      (∀ x ∉ range fun y => c.left (0, y), ContMDiffAt I 𝓘(ℝ) ∞ (fun x => f (c.inl x)) x) ∧
        (∀ x ∉ range fun y => c.right (0, y), ContMDiffAt I 𝓘(ℝ) ∞ (fun x => f (c.inr x)) x) ∧
          ∀ y, ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ) ∞ (fun p => f (c.bicollar p)) (0, y) :=
  c.contMDiff_iff

end General

/-! ### The composite of two bordisms -/

section Bordism

variable {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m} (W₁ : BordismB M N) (W₂ : BordismB N P)

/-- The outgoing collar of a bordism and the incoming collar of the next one. -/
def ofBordisms : CollarGluing (𝓡∂ (m + 1)) (𝓡 m) W₁.carrier W₂.carrier N.carrier where
  left := W₁.outCollar
  right := W₂.inCollar
  isLocalDiffeomorph_left := W₁.isLocalDiffeomorph_outCollar
  isLocalDiffeomorph_right := W₂.isLocalDiffeomorph_inCollar
  injective_left := W₁.injective_outCollar
  injective_right := W₂.injective_inCollar
  isClosed_left := by
    simpa [CollarPieces.halfLineMk_zero] using W₁.isClosedEmbedding_outCollar_zero.isClosed_range
  isClosed_right := by
    simpa [CollarPieces.halfLineMk_zero] using W₂.isClosedEmbedding_inCollar_zero.isClosed_range

/-- The manifold glued from two composable bordisms is the carrier of their composite
`BordismB.glue`, with the same inclusions. -/
theorem exists_diffeomorph_glueCarrier :
    ∃ D : (ofBordisms W₁ W₂).Space ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ BordismB.GlueCarrier W₁ W₂,
      (∀ w, D ((ofBordisms W₁ W₂).inl w) = BordismB.glueInl W₁ W₂ w) ∧
        ∀ w, D ((ofBordisms W₁ W₂).inr w) = BordismB.glueInr W₁ W₂ w := by
  let c := ofBordisms W₁ W₂
  let F : c.Space → BordismB.GlueCarrier W₁ W₂ :=
    GluedSpace.desc (BordismB.glueInl W₁ W₂) (BordismB.glueInr W₁ W₂) fun y =>
      (BordismB.glueInl_eq_glueInr_iff W₁ W₂ _ _).2
        ⟨y, (c.left_halfLineMk_zero y).symm, (c.right_halfLineMk_zero y).symm⟩
  let G : BordismB.GlueCarrier W₁ W₂ → c.Space :=
    GluedSpace.desc c.inl c.inr fun y =>
      c.inl_eq_inr_iff.2 ⟨y, c.left_halfLineMk_zero y, c.right_halfLineMk_zero y⟩
  have hF : Bijective F := by
    refine bijective_iff_has_inverse.2 ⟨G, fun p => ?_, fun p => ?_⟩
    · rcases c.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
    · rcases GluedSpace.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
  have hs : F ∘ c.bicollar =
      BordismB.bicollar W₁ W₂ (BordismB.glueInl W₁ W₂) (BordismB.glueInr W₁ W₂) := by
    funext p
    by_cases hp : p.1 ≤ 0
    · simp only [comp_apply, bicollar, BordismB.bicollar, hp, if_true]
      rfl
    · simp only [comp_apply, bicollar, BordismB.bicollar, hp, if_false]
      rfl
  have hD : IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ F := by
    refine c.isLocalDiffeomorph_iff.2 ⟨fun w hw => ?_, fun w hw => ?_, fun y => ?_⟩
    · refine BordismB.isLocalDiffeomorphAt_glueInl W₁ W₂ w ?_
      rwa [W₁.image_outCollar_zero, CollarPieces.halfLineMk_zero]
    · refine BordismB.isLocalDiffeomorphAt_glueInr W₁ W₂ w ?_
      rwa [W₂.image_inCollar_zero, CollarPieces.halfLineMk_zero]
    · rw [hs]
      exact BordismB.isLocalDiffeomorphAt_bicollar_glue W₁ W₂ (0, y)
  exact ⟨hD.diffeomorphOfBijective hF, fun _ => rfl, fun _ => rfl⟩

end Bordism

end

end Published2.CollarGluingSanity
