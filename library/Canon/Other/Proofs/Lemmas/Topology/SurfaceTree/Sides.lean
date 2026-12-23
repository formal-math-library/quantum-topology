import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LabellingOps
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Pieces
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Product

/-!
# The two sides of a piece of a collared set

A compact set with a collar has an edge for each of its pieces and a vertex for
each piece of its complement. Pushed along the collar to either side an edge gives two vertices,
and a point of the collar has an edge, constant along paths in the collar.

## Main definitions

* `Canon.TwoSidedCut`: a compact set with a collar.
* `Canon.TwoSidedCut.side`: the vertex at the end of a piece of the set on either side.
* `Canon.TwoSidedCut.collarLabelling`: the edge of a point of the collar.
-/

noncomputable section

open Set Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient projLeft projRight)

namespace Canon

/-- A compact set with a collar, the data of a two-sided surface, connected or not. -/
structure TwoSidedCut (M : Type*) [TopologicalSpace M] where
  /-- The set. -/
  surface : Set M
  /-- The collar. -/
  collar : surface × ℝ → M
  /-- The set is compact. -/
  isCompact : IsCompact surface
  /-- The collar is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding collar
  /-- Its middle is the set. -/
  collar_zero : ∀ s, collar (s, 0) = s

namespace TwoSidedCut

private theorem trans_cast_left {X : Type*} [TopologicalSpace X] {x x' y z : X} (hx : x' = x)
    (p : Quotient x y) (q : Quotient y z) :
    (p.cast hx rfl).trans q = (p.trans q).cast hx rfl := by
  subst hx
  simp

private theorem trans_cast_middle {X : Type*} [TopologicalSpace X] {x y y' z z' : X} (hy : y' = y)
    (hz : z' = z) (p : Quotient x y) (q : Quotient y z) :
    (p.trans q).cast rfl hz = (p.cast rfl hy).trans (q.cast hy hz) := by
  subst hy hz
  simp

private theorem trans_cast_square {X : Type*} [TopologicalSpace X] {a a' b b' c d : X}
    {p : Quotient a' c} {g : Quotient c d} {e : Quotient a b} {p' : Quotient b' d}
    (ha : a' = a) (hb : b' = b) (h : p.trans g = (e.cast ha hb).trans p') :
    (p.cast ha.symm rfl).trans g = e.trans (p'.cast hb.symm rfl) := by
  subst ha hb
  simpa using h

variable {M : Type*} [TopologicalSpace M] (C : TwoSidedCut M) {x₀ : M}

/-- The coordinates in the collar. -/
def coord : range C.collar → C.surface × ℝ :=
  C.isOpenEmbedding.isEmbedding.toHomeomorph.symm

theorem continuous_coord : Continuous C.coord :=
  C.isOpenEmbedding.isEmbedding.toHomeomorph.symm.continuous

theorem collar_coord (x : range C.collar) : C.collar (C.coord x) = x :=
  congrArg Subtype.val (C.isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply x)

/-- The collar as a continuous map. -/
def collarMap : C(C.surface × ℝ, M) := ⟨C.collar, C.isOpenEmbedding.continuous⟩

theorem collar_mem_surface_iff {s : C.surface} {t : ℝ} : C.collar (s, t) ∈ C.surface ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, C.collar_zero]; exact s.2⟩
  exact (congrArg Prod.snd (C.isOpenEmbedding.injective
    (show C.collar (⟨_, h⟩, 0) = C.collar (s, t) from C.collar_zero ⟨_, h⟩))).symm

theorem surface_subset_range : C.surface ⊆ range C.collar := fun x hx =>
  ⟨(⟨x, hx⟩, 0), C.collar_zero ⟨x, hx⟩⟩

/-- A path along a fibre of the collar. -/
def fibrePath (s : C.surface) (a b : ℝ) : Path (C.collar (s, a)) (C.collar (s, b)) :=
  (Path.segment a b).map (f := fun t => C.collar (s, t))
    (C.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id))

theorem fibrePath_apply (s : C.surface) (a b : ℝ) (u : I) :
    C.fibrePath s a b u = C.collar (s, AffineMap.lineMap a b (u : ℝ)) :=
  rfl

/-- The class of the path from a point of the set along its fibre. -/
def out (s : C.surface) (a : ℝ) : Quotient (s : M) (C.collar (s, a)) :=
  (qmk (C.fibrePath s 0 a)).cast (C.collar_zero s).symm rfl

theorem map_collar_eq {z z' : C.surface × ℝ} (Γ Γ' : Quotient z z')
    (h : projLeft Γ = projLeft Γ') :
    Γ.map C.collarMap = Γ'.map C.collarMap := by
  have h' : projRight Γ = projRight Γ' := Subsingleton.elim _ _
  rw [← Path.Homotopic.prod_projLeft_projRight Γ, ← Path.Homotopic.prod_projLeft_projRight Γ',
    h, h']

theorem fibrePath_trans (s : C.surface) (a b c : ℝ) :
    (qmk (C.fibrePath s a b)).trans (qmk (C.fibrePath s b c)) = qmk (C.fibrePath s a c) := by
  rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
  have h := (SimplyConnectedSpace.paths_homotopic ((Path.segment a b).trans (Path.segment b c))
    (Path.segment a c)).map (⟨fun t => C.collar (s, t),
      C.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(ℝ, M))
  rwa [Path.map_trans] at h

theorem out_trans (s : C.surface) (a b : ℝ) :
    (C.out s a).trans (qmk (C.fibrePath s a b)) = C.out s b := by
  unfold out
  rw [← C.fibrePath_trans s 0 a b]
  exact trans_cast_left _ _ _

/-- A path in the coordinates of the collar goes along the set and then out. -/
theorem out_trans_collar {s s' : C.surface} {a b : ℝ} (Γ : Path (s, a) (s', b)) :
    (C.out s a).trans (qmk (Γ.map C.isOpenEmbedding.continuous)) =
      (qmk ((Γ.map continuous_fst).map continuous_subtype_val)).trans (C.out s' b) := by
  let η := Γ.map continuous_fst
  let Δ : Path (s, (0 : ℝ)) (s', b) := ((Path.refl s).prod (Path.segment 0 a)).trans Γ
  let Δ' : Path (s, (0 : ℝ)) (s', b) :=
    (η.prod (Path.refl 0)).trans ((Path.refl s').prod (Path.segment 0 b))
  have h := C.map_collar_eq (qmk Δ) (qmk Δ') (by
    have e1 : qmk ((Δ.map continuous_fst)) = qmk η := by
      simp only [Δ, Path.map_trans, Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.Quotient.refl_trans _
    have e2 : qmk ((Δ'.map continuous_fst)) = qmk η := by
      simp only [Δ', Path.map_trans, Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.Quotient.trans_refl _
    exact e1.trans e2.symm)
  have hl : (qmk Δ).map C.collarMap =
      (qmk (C.fibrePath s 0 a)).trans (qmk (Γ.map C.isOpenEmbedding.continuous)) := by
    show qmk (Δ.map C.collarMap.continuous) = _
    simp only [Δ, Path.map_trans, Path.Homotopic.Quotient.mk_trans]
    rfl
  have hr : (qmk Δ').map C.collarMap = ((qmk (η.map continuous_subtype_val)).cast (C.collar_zero s)
      (C.collar_zero s')).trans (qmk (C.fibrePath s' 0 b)) := by
    show qmk (Δ'.map C.collarMap.continuous) = _
    simp only [Δ', Path.map_trans, Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    exact congrArg qmk (Path.ext (funext fun u => C.collar_zero (η u)))
  rw [hl, hr] at h
  exact trans_cast_square (C.collar_zero s) (C.collar_zero s') h

/-- The point of the collar with given coordinates, and its class, pushed back to the set. -/
def edgeAt {s : C.surface} {t : ℝ} (p : Quotient x₀ (C.collar (s, t))) :
    Piece x₀ C.surface :=
  Piece.of s.2 (p.trans (C.out s t).symm)

theorem edgeAt_trans {s s' : C.surface} {a b : ℝ} (p : Quotient x₀ (C.collar (s, a)))
    (Γ : Path (s, a) (s', b)) :
    C.edgeAt (p.trans (qmk (Γ.map C.isOpenEmbedding.continuous))) = C.edgeAt p := by
  have h : (qmk (Γ.map C.isOpenEmbedding.continuous)).trans (C.out s' b).symm =
      (C.out s a).symm.trans (qmk ((Γ.map continuous_fst).map continuous_subtype_val)) := by
    have e := congrArg (fun r => ((C.out s a).symm.trans r).trans (C.out s' b).symm)
      (C.out_trans_collar Γ)
    simp only [← Path.Homotopic.Quotient.trans_assoc (C.out s a).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at e
    rw [e, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  unfold edgeAt
  rw [Path.Homotopic.Quotient.trans_assoc, h, ← Path.Homotopic.Quotient.trans_assoc]
  exact Piece.of_trans s.2 s'.2 _ _ fun u => ((Γ u).1).2

theorem smul_edgeAt (g : FundamentalGroup M x₀) {s : C.surface} {t : ℝ}
    (p : Quotient x₀ (C.collar (s, t))) :
    g • C.edgeAt p = C.edgeAt (g⁻¹.toPath.trans p) := by
  simp [edgeAt, Piece.smul_of, Path.Homotopic.Quotient.trans_assoc]

/-- The vertex of a piece of the set at height `a`. -/
def side {a : ℝ} (ha : a ≠ 0) : Piece x₀ C.surface → Piece x₀ C.surfaceᶜ :=
  Piece.lift
    { toFun := fun x hx p => Piece.of
        (show C.collar (⟨x, hx⟩, a) ∈ C.surfaceᶜ from fun h => ha (C.collar_mem_surface_iff.1 h))
        (p.trans (C.out ⟨x, hx⟩ a))
      map_loop := fun x hx g p => by
        show _ = g⁻¹ • Piece.of _ _
        rw [Piece.smul_of, inv_inv, Path.Homotopic.Quotient.trans_assoc]
      map_path := fun x y hx hy p η hη => by
        let η' : Path (⟨x, hx⟩ : C.surface) ⟨y, hy⟩ :=
          ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
            Subtype.ext η.target⟩
        have h := C.out_trans_collar (η'.prod (Path.refl a))
        change _ = (qmk η).trans _ at h
        show Piece.of _ _ = Piece.of _ _
        rw [Path.Homotopic.Quotient.trans_assoc, ← h, ← Path.Homotopic.Quotient.trans_assoc]
        exact Piece.of_trans _ _ _ _ fun u hu => ha (C.collar_mem_surface_iff.1 hu) }

theorem side_of {a : ℝ} (ha : a ≠ 0) {x : M} (hx : x ∈ C.surface) (p : Quotient x₀ x) :
    C.side ha (Piece.of hx p) = Piece.of
      (show C.collar (⟨x, hx⟩, a) ∈ C.surfaceᶜ from fun h => ha (C.collar_mem_surface_iff.1 h))
      (p.trans (C.out ⟨x, hx⟩ a)) :=
  rfl

theorem smul_side (g : FundamentalGroup M x₀) {a : ℝ} (ha : a ≠ 0) (e : Piece x₀ C.surface) :
    C.side ha (g • e) = g • C.side ha e := by
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  simp [side_of, Piece.smul_of, Path.Homotopic.Quotient.trans_assoc]

/-- A point of the collar off the set lies in the vertex on its side of its edge. -/
theorem side_edgeAt {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0) (hat : 0 < a * t) {s : C.surface}
    (p : Quotient x₀ (C.collar (s, t))) :
    C.side ha (C.edgeAt p) =
      Piece.of
        (show C.collar (s, t) ∈ C.surfaceᶜ from fun h => ht (C.collar_mem_surface_iff.1 h)) p := by
  rw [edgeAt, side_of, Path.Homotopic.Quotient.trans_assoc, ← C.out_trans s t a,
    ← Path.Homotopic.Quotient.trans_assoc (C.out s t).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  refine Piece.of_trans _ _ _ _ fun u hu => ?_
  rw [fibrePath_apply, C.collar_mem_surface_iff, AffineMap.lineMap_apply_ring'] at hu
  obtain ⟨h0, h1⟩ := u.2
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hat with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · nlinarith [mul_nonneg h0 h2.le, mul_nonneg (sub_nonneg.2 h1) h3.le]
  · nlinarith [mul_nonneg h0 (neg_nonneg.2 h2.le),
      mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 h3.le)]

/-- The vertex on a side of a piece of the set is that of a point out along the fibre. -/
theorem side_of_out {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0) (hat : 0 < a * t) (s : C.surface)
    (p : Quotient x₀ (s : M)) :
    C.side ha (Piece.of s.2 p) = Piece.of
      (show C.collar (s, t) ∈ C.surfaceᶜ from fun h => ht (C.collar_mem_surface_iff.1 h))
      (p.trans (C.out s t)) := by
  rw [← C.side_edgeAt ha ht hat, edgeAt, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- The edge of a point of the collar, a labelling of the collar by pieces of the set. -/
def collarLabelling :
    Labelling (fun (g : FundamentalGroup M x₀) (e : Piece x₀ C.surface) => g • e)
      (range C.collar) where
  toFun x hx p := C.edgeAt (s := (C.coord ⟨x, hx⟩).1) (t := (C.coord ⟨x, hx⟩).2)
    (p.cast rfl (C.collar_coord ⟨x, hx⟩))
  map_loop x hx g p := by
    rw [C.smul_edgeAt, inv_inv, quotient_trans_cast_right]
  map_path x y hx hy p η hη := by
    let η' : Path (⟨x, hx⟩ : range C.collar) ⟨y, hy⟩ :=
      ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
        Subtype.ext η.target⟩
    obtain ⟨Γ, hΓ⟩ : ∃ Γ : Path (C.coord ⟨x, hx⟩) (C.coord ⟨y, hy⟩),
        Γ.map C.isOpenEmbedding.continuous =
          η.cast (C.collar_coord ⟨x, hx⟩) (C.collar_coord ⟨y, hy⟩) :=
      ⟨η'.map C.continuous_coord, Path.ext (funext fun u => C.collar_coord (η' u))⟩
    rw [trans_cast_middle (C.collar_coord ⟨x, hx⟩) (C.collar_coord ⟨y, hy⟩),
      ← Path.Homotopic.Quotient.mk_cast, ← hΓ]
    exact C.edgeAt_trans _ Γ

theorem edgeAt_cast {z w : C.surface × ℝ} (h : w = z) (hh : C.collar w = C.collar z)
    (p : Quotient x₀ (C.collar z)) : C.edgeAt (p.cast rfl hh) = C.edgeAt p := by
  subst h
  simp

theorem collarLabelling_collar {z : C.surface × ℝ} (p : Quotient x₀ (C.collar z)) :
    C.collarLabelling.toFun _ (mem_range_self z) p = C.edgeAt p := by
  exact C.edgeAt_cast (C.isOpenEmbedding.injective (C.collar_coord ⟨_, mem_range_self z⟩)) _ p

theorem out_eq (s : C.surface) (a : ℝ) :
    C.out s a = qmk ((C.fibrePath s 0 a).cast (C.collar_zero s).symm rfl) :=
  (Path.Homotopic.Quotient.mk_cast _ _ _).symm

/-- A point of the set has its own piece as edge. -/
theorem edgeAt_of_mem {x : M} {hx : x ∈ C.surface} {z : C.surface × ℝ}
    (h : z = (⟨x, hx⟩, 0)) (hh : C.collar z = x) (p : Quotient x₀ x) :
    C.edgeAt (p.cast rfl hh) = Piece.of hx p := by
  subst h
  have hout : C.out ⟨x, hx⟩ 0 = qmk ((Path.refl x).cast rfl hh) := by
    rw [out_eq]
    exact congrArg qmk (Path.ext (funext fun u => by
      simp [fibrePath_apply, C.collar_zero]))
  rw [edgeAt, hout, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_refl]
  congr 1
  clear hout
  generalize C.collar (⟨x, hx⟩, 0) = y at hh ⊢
  subst hh
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl,
    ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]

end TwoSidedCut

end Canon

end
