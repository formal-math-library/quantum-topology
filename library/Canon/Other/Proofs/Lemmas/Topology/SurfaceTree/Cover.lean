import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Labels
import Canon.Other.Proofs.Lemmas.Topology.UniversalCoverMonodromy

/-!
# The pieces in a universal cover

The pieces over a subset are the path components of what lies over it in a universal cover, and
the homeomorphisms over the base move them as loops do. Over the collar of a collared set lie the
slabs of its pieces, in which the sides of a piece are told apart by the height.

## Main definitions

* `Canon.IsUniversalCover.pieceAt`: the piece of a point of a universal cover.
* `Canon.IsUniversalCover.deckLoop`: the loop of a homeomorphism over the base.
* `Canon.TwoSidedCut.slab`: what lies over the collar of one piece.

## Main results

* `Canon.IsUniversalCover.pieceAt_eq_iff`: pieces are path components.
* `Canon.IsUniversalCover.pieceAt_deck`: homeomorphisms over the base move pieces as their loops.
* `Canon.TwoSidedCut.pieceAt_eq_side`: a point of a slab off the set lies on its side.
-/

noncomputable section

open Set Topology Filter
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon

variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}

namespace IsUniversalCover

variable (hp : IsUniversalCover p) (w₀ : W)

/-- The class of the paths that come from a path between two points of the cover. -/
def pathClass (w w' : W) : Quotient (p w) (p w') :=
  have := hp.simplyConnectedSpace
  (qmk (PathConnectedSpace.somePath w w')).map ⟨p, hp.isCoveringMap.continuous⟩

theorem pathClass_eq {w w' : W} (Γ : Path w w') :
    hp.pathClass w w' = qmk (Γ.map hp.isCoveringMap.continuous) := by
  have := hp.simplyConnectedSpace
  rw [pathClass, ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.eq]
  exact (SimplyConnectedSpace.paths_homotopic _ _).map ⟨p, hp.isCoveringMap.continuous⟩

theorem pathClass_trans (u v w : W) :
    (hp.pathClass u v).trans (hp.pathClass v w) = hp.pathClass u w := by
  have := hp.simplyConnectedSpace
  rw [hp.pathClass_eq (PathConnectedSpace.somePath u v),
    hp.pathClass_eq (PathConnectedSpace.somePath v w),
    hp.pathClass_eq ((PathConnectedSpace.somePath u v).trans (PathConnectedSpace.somePath v w)),
    Path.map_trans, Path.Homotopic.Quotient.mk_trans]

/-- Two points over one point with the same class of paths from the base point are equal. -/
theorem eq_of_pathClass_eq {w w' : W} (h : p w = p w')
    (he : (hp.pathClass w₀ w').cast rfl h = hp.pathClass w₀ w) : w = w' := by
  have := hp.simplyConnectedSpace
  have cov := hp.isCoveringMap
  let Γ := PathConnectedSpace.somePath w₀ w
  let Γ' := PathConnectedSpace.somePath w₀ w'
  rw [hp.pathClass_eq Γ, hp.pathClass_eq Γ', ← Path.Homotopic.Quotient.mk_cast,
    Path.Homotopic.Quotient.eq] at he
  have e := cov.liftPath_apply_one_eq_of_homotopicRel he w₀ (by simp) (by simp)
  rw [← (cov.eq_liftPath_iff' (Γ := Γ'.toContinuousMap) _).2 ⟨rfl, Γ'.source⟩,
    ← (cov.eq_liftPath_iff' (Γ := Γ.toContinuousMap) _).2 ⟨rfl, Γ.source⟩] at e
  exact (Γ.target.symm.trans e.symm).trans Γ'.target

/-- Every class of paths from the base point is that of a point of the cover. -/
theorem exists_pathClass_eq {x : M} (r : Quotient (p w₀) x) :
    ∃ (w : W) (h : p w = x), (hp.pathClass w₀ w).cast rfl h.symm = r := by
  induction r using Path.Homotopic.Quotient.ind with | mk γ => ?_
  have cov := hp.isCoveringMap
  set Γ := cov.liftPath γ w₀ γ.source
  have hΓ : ∀ t, p (Γ t) = γ t := fun t => congrFun (cov.liftPath_lifts ..) t
  refine ⟨Γ 1, (hΓ 1).trans γ.target, ?_⟩
  let Γ' : Path w₀ (Γ 1) := ⟨Γ, cov.liftPath_zero .., rfl⟩
  rw [hp.pathClass_eq Γ', ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg qmk (Path.ext (funext hΓ))

/-- The piece of a point of the cover over a subset. -/
def pieceAt (A : Set M) (w : W) (hw : p w ∈ A) : Piece (p w₀) A :=
  Piece.of hw (hp.pathClass w₀ w)

theorem exists_pieceAt_eq {A : Set M} (v : Piece (p w₀) A) :
    ∃ (w : W) (hw : p w ∈ A), hp.pieceAt w₀ A w hw = v := by
  obtain ⟨x, hx, r, rfl⟩ := v.exists_of
  obtain ⟨w, rfl, rfl⟩ := hp.exists_pathClass_eq w₀ r
  exact ⟨w, hx, by simp [pieceAt]⟩

/-- Two points over a subset lie in one piece exactly when they are joined over it. -/
theorem pieceAt_eq_iff {A : Set M} {w w' : W} (hw : p w ∈ A) (hw' : p w' ∈ A) :
    hp.pieceAt w₀ A w hw = hp.pieceAt w₀ A w' hw' ↔ JoinedIn (p ⁻¹' A) w w' := by
  have := hp.simplyConnectedSpace
  constructor
  · intro h
    obtain ⟨η, hη, he⟩ := Piece.of_eq_of_iff.1 h
    have cov := hp.isCoveringMap
    set Γ := cov.liftPath η w η.source
    have hΓ : ∀ t, p (Γ t) = η t := fun t => congrFun (cov.liftPath_lifts ..) t
    have h1 : p w' = p (Γ 1) := η.target.symm.trans (hΓ 1).symm
    let Γ' : Path w (Γ 1) := ⟨Γ, cov.liftPath_zero .., rfl⟩
    have hend : w' = Γ 1 := hp.eq_of_pathClass_eq w₀ h1 (by
      rw [← hp.pathClass_trans w₀ w (Γ 1), hp.pathClass_eq Γ', he]
      rw [quotient_trans_cast_right, ← Path.Homotopic.Quotient.mk_cast]
      congr 2
      exact Path.ext (funext hΓ))
    exact ⟨Γ'.cast rfl hend, fun t => show p (Γ t) ∈ A from (hΓ t).symm ▸ hη t⟩
  · rintro ⟨Γ, hΓ⟩
    change Piece.of hw _ = Piece.of hw' _
    rw [← hp.pathClass_trans w₀ w w', hp.pathClass_eq Γ,
      Piece.of_trans hw hw' _ _ fun t => hΓ t]

/-- The piece is locally constant over an open subset. -/
theorem eventually_pieceAt_eq [LocallyPathConnectedSpace W] {A : Set M} (hA : IsOpen A) {w : W}
    (hw : p w ∈ A) :
    ∀ᶠ z in 𝓝 w, ∃ hz : p z ∈ A, hp.pieceAt w₀ A z hz = hp.pieceAt w₀ A w hw := by
  filter_upwards [((hA.preimage hp.isCoveringMap.continuous).pathComponentIn w).mem_nhds
    (mem_pathComponentIn_self hw)] with z hz
  exact ⟨hz.target_mem, ((hp.pieceAt_eq_iff w₀ hw hz.target_mem).2 hz).symm⟩

/-- The points over a subset of one piece. -/
def pieceSet {A : Set M} (v : Piece (p w₀) A) : Set W :=
  {w | ∃ h : p w ∈ A, hp.pieceAt w₀ A w h = v}

theorem isPathConnected_pieceSet {A : Set M} (v : Piece (p w₀) A) :
    IsPathConnected (hp.pieceSet w₀ v) := by
  obtain ⟨w, hw, rfl⟩ := hp.exists_pieceAt_eq w₀ v
  refine ⟨w, ⟨hw, rfl⟩, fun {z} ⟨hz, hzv⟩ => ?_⟩
  obtain ⟨Γ, hΓ⟩ := (hp.pieceAt_eq_iff w₀ hw hz).1 hzv.symm
  refine ⟨Γ, fun t => ⟨hΓ t, ((hp.pieceAt_eq_iff w₀ hw (hΓ t)).2 ?_).symm⟩⟩
  exact ⟨(Γ.subpath 0 t).cast Γ.source.symm rfl, fun u => hΓ _⟩

/-- The loop below a path from the base point of the cover to its image under a homeomorphism
over the base, turned round so that pieces move by it. -/
def deckLoop (δ : deckTransformations p) : FundamentalGroup M (p w₀) :=
  (FundamentalGroup.fromPath ((hp.pathClass w₀ (δ • w₀)).cast rfl (δ.2 w₀).symm))⁻¹

theorem pieceAt_deck (δ : deckTransformations p) {A : Set M} (w : W) (hw : p w ∈ A)
    (hδw : p (δ • w) ∈ A) :
    hp.pieceAt w₀ A (δ • w) hδw = hp.deckLoop w₀ δ • hp.pieceAt w₀ A w hw := by
  have := hp.simplyConnectedSpace
  rw [pieceAt, pieceAt, deckLoop, Piece.smul_of, inv_inv]
  set Γ₀ := PathConnectedSpace.somePath w₀ (δ • w₀)
  set Γ := PathConnectedSpace.somePath w₀ w
  have hc : Continuous fun e => δ • e := δ.1.continuous
  rw [hp.pathClass_eq (Γ₀.trans (Γ.map hc)), hp.pathClass_eq Γ₀, hp.pathClass_eq Γ]
  refine Eq.trans ?_ (Piece.of_cast (δ.2 w) hδw hw _)
  change Piece.of hδw _ =
    Piece.of hδw (((qmk _).cast rfl _).trans (qmk _) |>.cast rfl _)
  rw [← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_cast]
  congr 2
  ext t
  simp only [Path.map_coe, Path.cast_coe, Function.comp_apply, Path.trans_apply]
  split_ifs
  · rfl
  · exact δ.2 _

theorem deckLoop_surjective [LocallyPathConnectedSpace W] :
    Function.Surjective (hp.deckLoop w₀) := fun g => by
  have := hp.simplyConnectedSpace
  obtain ⟨w₁, h₁, he⟩ := hp.exists_pathClass_eq w₀ g⁻¹.toPath
  obtain ⟨δ, hδ⟩ := exists_deckTransformation_apply_eq hp.isCoveringMap h₁
  refine ⟨δ, ?_⟩
  subst hδ
  rw [deckLoop, he]
  exact inv_inv g

end IsUniversalCover

namespace TwoSidedCut

variable (C : TwoSidedCut M) (hp : IsUniversalCover p) (w₀ : W)

/-- The piece of the set whose collar holds a point of the cover. -/
def edgeOver (w : W) (hw : p w ∈ range C.collar) : Piece (p w₀) C.surface :=
  C.collarLabelling.toFun (p w) hw (hp.pathClass w₀ w)

/-- What lies over the collar of one piece of the set. -/
def slab (e : Piece (p w₀) C.surface) : Set W :=
  {w | ∃ h : p w ∈ range C.collar, C.edgeOver hp w₀ w h = e}

/-- The height of a point of a slab. -/
def height (w : W) (hw : p w ∈ range C.collar) : ℝ :=
  (C.coord ⟨p w, hw⟩).2

theorem isOpen_slab [LocallyPathConnectedSpace W] (e : Piece (p w₀) C.surface) :
    IsOpen (C.slab hp w₀ e) := by
  refine isOpen_iff_forall_mem_open.2 fun w ⟨hw, he⟩ => ?_
  set Y := p ⁻¹' range C.collar
  refine ⟨pathComponentIn Y w, fun z hz => ⟨hz.target_mem, ?_⟩,
    ((C.isOpenEmbedding.isOpen_range.preimage hp.isCoveringMap.continuous).pathComponentIn w),
    mem_pathComponentIn_self hw⟩
  obtain ⟨Γ, hΓ⟩ := hz
  rw [← he, edgeOver, ← hp.pathClass_trans w₀ w z, hp.pathClass_eq Γ]
  exact C.collarLabelling.map_path _ _ hw _ _ _ fun t => hΓ t

theorem edgeOver_of_mem {w : W} (hw : p w ∈ C.surface) :
    C.edgeOver hp w₀ w (C.surface_subset_range hw) = hp.pieceAt w₀ C.surface w hw :=
  C.edgeAt_of_mem (C.isOpenEmbedding.injective
    ((C.collar_coord _).trans (C.collar_zero ⟨p w, hw⟩).symm)) _ _

omit [TopologicalSpace W] in
theorem height_eq_zero_iff {w : W} (hw : p w ∈ range C.collar) :
    C.height w hw = 0 ↔ p w ∈ C.surface := by
  have h := C.collar_mem_surface_iff (s := (C.coord ⟨p w, hw⟩).1) (t := C.height w hw)
  rw [← h]
  change C.collar (C.coord ⟨p w, hw⟩) ∈ C.surface ↔ _
  rw [C.collar_coord]

/-- A point of a slab off the set lies on its side of the piece. -/
theorem pieceAt_eq_side {a : ℝ} (ha : a ≠ 0) {w : W} (hw : p w ∈ range C.collar)
    (hwS : p w ∈ C.surfaceᶜ) (h : 0 < a * C.height w hw) :
    hp.pieceAt w₀ C.surfaceᶜ w hwS = C.side ha (C.edgeOver hp w₀ w hw) :=
  (C.endLabelling_eq_of ha hw hwS h (hp.pathClass w₀ w)).symm

end TwoSidedCut

end Canon

end
