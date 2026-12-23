/-
Triangulated surfaces between marked curves, closed by discs.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MarkedCurve
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Closure

/-!
# Pieces

A piece is a triangulation with full ends of a surface between two marked curves in which the
vertices of the outgoing end come before those of the incoming one.  Read from the empty curve to
the outgoing end beside the reversed incoming one it is a triangulated surface with marked
points, so it has an image of the operator of the cylinder for colours of its letters.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.Piece`: the pieces.
* `Piece.bend`, `Piece.surface`: the triangulation with both ends outgoing and the surface.
* `Piece.space`: the image of the operator of the cylinder.

## Main results

* `nonempty_piece`: every surface between marked curves has a piece.
* `Piece.isChordFree_surface`: the surface of a piece has no chord.
-/

universe w v u

open Set Function Relation CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {M N : BordismB.ClosedOrientedManifold 1} (A : MarkedCurve M) (B : MarkedCurve N)

/-- A triangulation with full ends of the surface `f` from the marked curve `A` to `B`, each
vertex of the outgoing end before each of the incoming one. -/
structure Piece (f : BordismB M N) extends
    FullEndsTriangulation f A.triangulation B.triangulation where
  out_lt_in : ∀ u x, ι₁ x < ι₀ u

/-- Every surface between marked curves has a piece. -/
theorem nonempty_piece (f : BordismB M N) : Nonempty (Piece A B f) := by
  classical
  obtain ⟨F⟩ := exists_triangulation_fullEnds f A.isOfClass B.isOfClass
  let c : Fin F.T.numVertices → ℕ := fun x => if x ∈ range F.ι₁ then 0 else 1
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono (fun x => toLex (c x, x))
    fun a b h => (Prod.ext_iff.1 (toLex.injective h)).2
  have hc₀ : ∀ u, c (F.ι₀ u) = 1 := fun u => if_neg fun ⟨x, hx⟩ => F.ne u x hx.symm
  have hc₁ : ∀ x, c (F.ι₁ x) = 0 := fun x => if_pos (mem_range_self x)
  let F' := F.transport (Diffeomorph.refl _ _ _) (EndIso.refl A.triangulation fun _ => rfl)
    (EndIso.refl B.triangulation fun _ => rfl) (fun _ => rfl) (fun _ => rfl) σ
    (fun a b h => hσ _ _ (Prod.Lex.lt_iff.2 (Or.inr ⟨by simp [EndIso.refl, hc₀],
      F.strictMono₀ h⟩)))
    (fun a b h => hσ _ _ (Prod.Lex.lt_iff.2 (Or.inr ⟨by simp [EndIso.refl, hc₁],
      F.strictMono₁ h⟩)))
  refine ⟨⟨F', fun u x => hσ _ _ (Prod.Lex.lt_iff.2 (Or.inl ?_))⟩⟩
  simp [EndIso.refl, hc₀, hc₁]

namespace Piece

variable {A B} {f : BordismB M N} (P : Piece A B f)

/-- The piece with both ends outgoing: from the empty curve to the outgoing end beside the
reversed incoming one. -/
def bend : FullEndsTriangulation f.bendIn
    (TriangulationB.ofIsEmpty (BordismB.ClosedOrientedManifold.empty 1).carrier)
    (B.sum A.reverse).triangulation where
  T := P.T
  isOfClass := P.isOfClass
  ι₀ v := v.elim0
  ι₁ := sumCasesV P.ι₁ P.ι₀
  strictMono₀ v := v.elim0
  strictMono₁ x y h := by
    rcases exists_inlV_or_inrV x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases exists_inlV_or_inrV y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact lt_of_eq_of_lt (sumCasesV_inlV _ _ a) (lt_of_lt_of_eq
        (P.strictMono₁ (strictMono_inlV.lt_iff_lt.1 h)) (sumCasesV_inlV _ _ b).symm)
    · exact lt_of_eq_of_lt (sumCasesV_inlV _ _ a) (lt_of_lt_of_eq (P.out_lt_in b a)
        (sumCasesV_inrV _ _ b).symm)
    · exact absurd (inlV_lt_inrV b a) h.asymm
    · exact lt_of_eq_of_lt (sumCasesV_inrV _ _ a) (lt_of_lt_of_eq
        (P.strictMono₀ (strictMono_inrV.lt_iff_lt.1 h)) (sumCasesV_inrV _ _ b).symm)
  mem_iff₀ s := by
    refine ⟨fun h => ?_, fun h => absurd h (notMem_empty s)⟩
    obtain ⟨w, hw⟩ := P.T.nonempty_of_mem _ h
    obtain ⟨v, -, -⟩ := Finset.mem_image.1 hw
    exact v.elim0
  mem_iff₁ s := by
    classical
    have hl : ∀ t : Finset (Fin B.triangulation.numVertices),
        (t.image inlV).image (sumCasesV (T₂ := A.triangulation) P.ι₁ P.ι₀) = t.image P.ι₁ :=
      fun t => by simp [Finset.image_image, Function.comp_def]
    have hr : ∀ t : Finset (Fin A.triangulation.numVertices),
        (t.image inrV).image (sumCasesV (T₁ := B.triangulation) P.ι₁ P.ι₀) = t.image P.ι₀ :=
      fun t => by simp [Finset.image_image, Function.comp_def]
    constructor
    · intro h
      have key : (∀ v ∈ s, ∃ i, inlV (T₁ := B.triangulation) (T₂ := A.triangulation) i = v) ∨
          ∀ v ∈ s, ∃ j, inrV (T₁ := B.triangulation) (T₂ := A.triangulation) j = v := by
        by_contra! hne
        obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hne
        obtain ⟨a, rfl⟩ := (exists_inlV_or_inrV x).resolve_left fun ⟨i, hi⟩ => hx' i hi
        obtain ⟨b, rfl⟩ := (exists_inlV_or_inrV y).resolve_right fun ⟨i, hi⟩ => hy' i hi
        refine P.notMem a b (P.T.down_closed _ h _ ?_ (Finset.insert_nonempty _ _))
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨Finset.mem_image.2 ⟨_, hx, sumCasesV_inrV _ _ a⟩,
          Finset.mem_image.2 ⟨_, hy, sumCasesV_inlV _ _ b⟩⟩
      rcases key with hk | hk
      · obtain ⟨t, rfl⟩ : ∃ t : Finset (Fin B.triangulation.numVertices), s = t.image inlV :=
          ⟨_, eq_image_filter _ hk⟩
        exact image_inlV_mem.2 ((P.mem_iff₁ t).1 ((congrArg (· ∈ P.T.faces) (hl t)).mp h))
      · obtain ⟨t, rfl⟩ : ∃ t : Finset (Fin A.triangulation.numVertices), s = t.image inrV :=
          ⟨_, eq_image_filter _ hk⟩
        exact image_inrV_mem.2 ((P.mem_iff₀ t).1 ((congrArg (· ∈ P.T.faces) (hr t)).mp h))
    · intro h
      rcases mem_sum_faces.1 h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact (congrArg (· ∈ P.T.faces) (hl t)).mpr ((P.mem_iff₁ t).2 ht)
      · exact (congrArg (· ∈ P.T.faces) (hr t)).mpr ((P.mem_iff₀ t).2 ht)
  ne a := a.elim0
  notMem a := a.elim0
  apply₀ y := by
    obtain ⟨s, hs, -⟩ := mem_iUnion₂.1 y.2
    exact absurd hs (notMem_empty s)
  apply₁ y y' h := by
    classical
    rcases exists_point_of_part y with ⟨a, ha⟩ | ⟨b, hb⟩
    · refine (P.apply₁ a y' fun v => ?_).trans ?_
      · exact ((congrArg y'.1 (sumCasesV_inlV _ _ v)).symm.trans (h _)).trans (ha v)
      · exact (congrArg (Manifold.elimCollar f.outCollar f.inCollar ∘ Prod.mk _)
          (sum_apply_inlV a y ha)).symm
    · refine (P.apply₀ b y' fun v => ?_).trans ?_
      · exact ((congrArg y'.1 (sumCasesV_inrV _ _ v)).symm.trans (h _)).trans (hb v)
      · exact (congrArg (Manifold.elimCollar f.outCollar f.inCollar ∘ Prod.mk _)
          (sum_apply_inrV b y hb)).symm

/-- The surface of a piece: the letters of the outgoing curve, then those of the incoming one. -/
theorem exists_surface :
    ∃ T : SurfaceTriangulation false f.bendIn (B.sum A.reverse).point,
      T.triangulation = P.T :=
  Surfaces.exists_surfaceTriangulation P.bend (B.sum A.reverse).isOfClass
    (B.sum A.reverse).letter (B.sum A.reverse).mark (B.sum A.reverse).letter_mark
    (B.sum A.reverse).simplex_mark (B.sum A.reverse).letter_eq (B.sum A.reverse).connected

/-- The triangulated surface of a piece, with its closure by discs. -/
def surface : SurfaceTriangulation false f.bendIn (B.sum A.reverse).point :=
  P.exists_surface.choose

/-- The surface has the triangulation of the piece. -/
theorem surface_triangulation : P.surface.triangulation = P.T :=
  P.exists_surface.choose_spec

/-- The surface of a piece has no chord. -/
theorem isChordFree_surface : P.surface.IsChordFree := by
  classical
  obtain ⟨T, hT, hTP⟩ : ∃ T, T = P.surface ∧ T.triangulation = P.bend.T :=
    ⟨_, rfl, P.surface_triangulation⟩
  rw [← hT]
  obtain ⟨K, sm, mk', sim, D⟩ := T
  dsimp only at hTP
  subst hTP
  let T₁ := (B.sum A.reverse).triangulation
  intro a ha hv
  have hrange : ∀ x ∈ a, x ∈ range P.bend.ι₁ := fun x hxa => by
    obtain ⟨z, q, ⟨hz, hq⟩, hpos⟩ := hv x hxa
    obtain ⟨y, rfl⟩ := T₁.toHomeomorph.surjective q
    obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      P.bend.strictMono₁.injective (fun s hs => (P.bend.mem_iff₁ s).2 hs) y
    have hzy : (⟨_, hz⟩ : P.bend.T.complex.stdRealization) = y' := by
      refine P.bend.T.toHomeomorph.injective (hq.trans (Eq.symm ?_))
      refine (P.bend.apply₁ y y' fun w => ?_).trans ?_
      · exact (congrFun hy' _).trans (P.bend.strictMono₁.injective.extend_apply _ _ w)
      · show f.bendIn.outCollar _ = f.bendIn.outCollar _
        rw [halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl]
    by_contra hr
    refine (hpos x (Finset.mem_singleton_self x)).ne' ?_
    exact (congrFun (congrArg Subtype.val hzy) x).trans
      ((congrFun hy' x).trans (Function.extend_apply' _ _ _ hr))
  set b := Finset.univ.filter fun w => P.bend.ι₁ w ∈ a
  have hba : b.image P.bend.ι₁ = a := (eq_image_filter _ hrange).symm
  obtain ⟨y, -, hy, -⟩ := TriangulationB.exists_barycentre (T := T₁)
    ((P.bend.mem_iff₁ b).1 (hba.symm ▸ ha))
  obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
    P.bend.strictMono₁.injective (fun s hs => (P.bend.mem_iff₁ s).2 hs) y
  refine ⟨⟨y', P.bend.T.complex.realization_subset_stdSimplex y'.2⟩, T₁.toHomeomorph y,
    ⟨y'.2, ?_⟩, fun x hx => ?_⟩
  · refine (P.bend.apply₁ y y' fun w => ?_).trans ?_
    · exact (congrFun hy' _).trans (P.bend.strictMono₁.injective.extend_apply _ _ w)
    · show f.bendIn.outCollar _ = f.bendIn.outCollar _
      rw [halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl]
  · obtain ⟨w, rfl⟩ := hrange x hx
    show 0 < y'.1 (P.bend.ι₁ w)
    rw [hy', P.bend.strictMono₁.injective.extend_apply]
    exact hy w (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The image of the operator of the cylinder of a piece, for colours of its outgoing and of its
incoming letters. -/
abbrev space (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (Y : B.Letter → Center C) (X : A.Letter → Center C) :=
  LinearMap.range (P.surface.closure.projector k (Sum.elim Y X) r)

end Piece

end ShortProofs.TuraevViroExtended.Pieces

end
