import Canon.Other.Proofs.Lemmas.Manifold.CutComplement
import Canon.Other.Proofs.Skein.Stated.Relations

/-!
# Columns off the cuts lift to one piece

A positive chart with range off the cuts is the projection of a positive chart of one piece. The
inverse image of a piece of tangle in the column over it is the same piece in the column over the
lifted chart, and nothing in the other pieces.
-/

noncomputable section

open Set Function Topology Module
open scoped Manifold ContDiff

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- The differential of a thickened projection. -/
lemma mfderiv_thickProj (k : Fin G.numPieces) (z : (G.piece k).punctured × ℝ) :
    mfderiv thickeningModel thickeningModel (G.thickProj k) z =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) z.1).prodMap
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) z.2) :=
  mfderiv_prodMap ((G.proj_contMDiff k).mdifferentiableAt (by simp)) mdifferentiableAt_id

/-- A vertical vector projects to the same vertical vector. -/
lemma framedProj_vertical (k : Fin G.numPieces) (z : (G.piece k).punctured) (h a : ℝ) :
    G.framedProj k ⟨(z, h), ((0 : EuclideanSpace ℝ (Fin 2)), a)⟩ =
      ⟨(G.proj k z, h), ((0 : EuclideanSpace ℝ (Fin 2)), a)⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv thickeningModel thickeningModel (G.thickProj k) (z, h) (_, a) = _
  rw [G.mfderiv_thickProj k (z, h), mfderiv_id]
  exact Prod.ext (map_zero (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) z)) rfl

/-- Framed points at one point of a piece with the same image are equal. -/
lemma framedProj_injective_at {k : Fin G.numPieces} {q q' : FramedPoint (G.piece k).punctured}
    (hp : q.proj = q'.proj) (h : G.framedProj k q = G.framedProj k q') : q = q' := by
  obtain ⟨x, v⟩ := q
  obtain ⟨y, w⟩ := q'
  obtain rfl : x = y := hp
  refine congrArg (Bundle.TotalSpace.mk x) ?_
  have hv : mfderiv thickeningModel thickeningModel (G.thickProj k) x v =
      mfderiv thickeningModel thickeningModel (G.thickProj k) x w :=
    eq_of_heq (Bundle.TotalSpace.mk.inj h).2
  rw [G.mfderiv_thickProj k x, mfderiv_id] at hv
  exact ((G.proj_orientation k x.1).bijective.injective.prodMap injective_id) hv

variable {G} {π : EuclideanSpace ℝ (Fin 3) → S.punctured} {k₀ : Fin G.numPieces}
  {π' : EuclideanSpace ℝ (Fin 3) → (G.piece k₀).punctured}

/-- The inverse image of a piece in a column off the cuts, in the piece of the column. -/
lemma preimage_columnPiece (hπ : ∀ p, G.proj k₀ (π' p) = π p) (hoff : ∀ p, π p ∈ G.offCut)
    (c r : ℝ) (A : Set (EuclideanSpace ℝ (Fin 3))) :
    G.framedProj k₀ ⁻¹' columnPiece π c r A = columnPiece π' c r A := by
  ext q
  constructor
  · rintro ⟨p, hp, e⟩
    refine ⟨p, hp, ?_⟩
    have e' : G.framedProj k₀ q =
        G.framedProj k₀ ⟨column π' c r p, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ := by
      rw [← e]
      simp only [column]
      rw [G.framedProj_vertical k₀ (π' p) _ r, hπ]
    refine (G.framedProj_injective_at (Prod.ext ?_ ?_) e').symm
    · exact (G.eq_of_proj_eq_same ((congrArg (fun w => w.proj.1) e').symm :)
        (by show G.proj k₀ (π' p) ∈ _; rw [hπ]; exact hoff p)).symm
    · exact (congrArg (fun w => w.proj.2) e' :)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, by simp only [column]; rw [G.framedProj_vertical k₀ (π' p) _ r, hπ]⟩

/-- The other pieces have no points over a column off the cuts. -/
lemma preimage_columnPiece_of_ne (hπ : ∀ p, G.proj k₀ (π' p) = π p) (hoff : ∀ p, π p ∈ G.offCut)
    (c r : ℝ) (A : Set (EuclideanSpace ℝ (Fin 3))) {k : Fin G.numPieces} (hk : k ≠ k₀) :
    G.framedProj k ⁻¹' columnPiece π c r A = ∅ := by
  refine eq_empty_of_forall_notMem fun q ⟨p, _, e⟩ => hk ?_
  have h : G.proj k₀ (π' p) = G.proj k q.proj.1 :=
    (hπ p).trans (congrArg (fun w : FramedPoint S.punctured => w.proj.1) e)
  exact (congrArg Sigma.fst (G.eq_of_proj_eq (x := ⟨k₀, π' p⟩) (y := ⟨k, q.proj.1⟩) h
    ((hπ p).symm ▸ hoff p))).symm

/-- The inverse image of a column is a column. -/
lemma isColumn_preimage (hπ : ∀ p, G.proj k₀ (π' p) = π p) {box : Set (EuclideanSpace ℝ (Fin 3))}
    {c r : ℝ} {K : Set (FramedPoint S.punctured)} (h : IsColumn π box c r K) :
    IsColumn π' box c r (G.framedProj k₀ ⁻¹' K) := by
  obtain ⟨hr, h0, h1, hd⟩ := h
  refine ⟨hr, h0, h1, disjoint_left.2 ?_⟩
  rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
  refine disjoint_left.1 hd ⟨_, hq, rfl⟩ ⟨p, hp, ?_⟩
  show (π p, _) = G.thickProj k₀ q.proj
  rw [← e, ← hπ]
  rfl

/-- The inverse image of a height gap at a point off the cuts is a height gap. -/
lemma isHeightGap_preimage {x : (G.piece k₀).punctured} (hx : G.proj k₀ x ∈ G.offCut) {c r : ℝ}
    {K : Set (FramedPoint S.punctured)} (h : IsHeightGap (G.proj k₀ x) c r K) :
    IsHeightGap x c r (G.framedProj k₀ ⁻¹' K) :=
  fun _ hq hs => h _ hq (sameBoundaryEdge_proj hs hx)

variable (G)

/-- A smooth open embedding off the cuts lifts to a smooth open embedding into a piece. -/
theorem exists_lift_chart {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [PreconnectedSpace X] [Nonempty X] {f : X → S.punctured}
    (hf : IsOpenEmbedding f) (hs : ContMDiff I (𝓡∂ 2) ∞ f) (hoff : ∀ x, f x ∈ G.offCut) :
    ∃ k, ∃ f' : X → (G.piece k).punctured, IsOpenEmbedding f' ∧ ContMDiff I (𝓡∂ 2) ∞ f' ∧
      (∀ x, G.proj k (f' x) = f x) ∧ ∀ x v, mfderiv I (𝓡∂ 2) f x v =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) (f' x) (mfderiv I (𝓡∂ 2) f' x v) := by
  obtain ⟨k, f', hc, hp⟩ := G.exists_lift hf.continuous hoff
  have : Nonempty (G.piece k).punctured := ⟨f' (Classical.arbitrary X)⟩
  obtain ⟨g, hto, hg, hgp⟩ := G.exists_smooth_inverse k
  have hmem : ∀ x, G.proj k (f' x) ∈ G.offCut := fun x => (hp x).symm ▸ hoff x
  have hfg : f' = g ∘ f := funext fun x => by rw [comp_apply, ← hp, hgp _ (hmem x)]
  have hs' : ContMDiff I (𝓡∂ 2) ∞ f' := hfg ▸
    hg.comp_contMDiff hs fun x => ⟨f' x, hmem x, hp x⟩
  have hinj : Injective f' := fun x y e => hf.injective (by rw [← hp, ← hp, e])
  refine ⟨k, f', .of_continuous_injective_isOpenMap hc hinj fun U hU => ?_, hs', hp,
    fun x v => ?_⟩
  · rw [show f' '' U = G.proj k ⁻¹' (f '' U) from Subset.antisymm
      (image_subset_iff.2 fun x hx => ⟨x, hx, (hp x).symm⟩) fun z ⟨x, hx, e⟩ =>
        ⟨x, hx, eq_of_proj_eq_same (by rw [hp, e]) (hmem x)⟩]
    exact (hf.isOpenMap U hU).preimage (G.proj_contMDiff k).continuous
  · rw [show f = G.proj k ∘ f' from funext fun x => (hp x).symm,
      mfderiv_comp x ((G.proj_contMDiff k).mdifferentiableAt (by simp))
        (hs'.mdifferentiableAt (by simp))]
    rfl

/-- A positive plane chart off the cuts lifts to one of a piece. -/
theorem exists_isPositivePlaneChart_lift {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured}
    (hψ : IsPositivePlaneChart S.puncturedOrientation ψ) (hoff : ∀ p, ψ p ∈ G.offCut) :
    ∃ k, ∃ ψ' : EuclideanSpace ℝ (Fin 2) → (G.piece k).punctured,
      IsPositivePlaneChart (G.piece k).puncturedOrientation ψ' ∧ ∀ p, G.proj k (ψ' p) = ψ p := by
  obtain ⟨k, ψ', he, hs, hp, hd⟩ := G.exists_lift_chart hψ.1 hψ.2.1 hoff
  refine ⟨k, ψ', ⟨he, hs, fun p => ?_⟩, hp⟩
  obtain ⟨h, hiff⟩ := G.proj_orientation k (ψ' p)
  refine (hiff _).2 ?_
  have h2 := hψ.2.2 p
  rw [← hp p] at h2
  exact Eq.mp (congrArg (IsPositiveFrame _) (funext fun i => hd p _)) h2

/-- A positive half plane chart off the cuts lifts to one of a piece. -/
theorem exists_isPositiveHalfPlaneChart_lift {ψ : EuclideanHalfSpace 2 → S.punctured}
    (hψ : IsPositiveHalfPlaneChart S.puncturedOrientation ψ) (hoff : ∀ p, ψ p ∈ G.offCut) :
    ∃ k, ∃ ψ' : EuclideanHalfSpace 2 → (G.piece k).punctured,
      IsPositiveHalfPlaneChart (G.piece k).puncturedOrientation ψ' ∧
        ∀ p, G.proj k (ψ' p) = ψ p := by
  have : PreconnectedSpace (EuclideanHalfSpace 2) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_halfSpace_ge
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.isLinear) 0).isPreconnected
  obtain ⟨k, ψ', he, hs, hp, hd⟩ := G.exists_lift_chart hψ.1 hψ.2.1 hoff
  refine ⟨k, ψ', ⟨he, hs, fun p => ?_⟩, hp⟩
  obtain ⟨h, hiff⟩ := G.proj_orientation k (ψ' p)
  refine (hiff _).2 ?_
  have h2 := hψ.2.2 p
  rw [← hp p] at h2
  exact Eq.mp (congrArg (IsPositiveFrame _) (funext fun i => hd p _)) h2

end Canon.SurfaceGluing

end
