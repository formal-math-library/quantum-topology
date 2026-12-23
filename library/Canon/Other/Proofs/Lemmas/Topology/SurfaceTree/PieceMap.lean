import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Path

/-!
# The action of a map that fixes the classes of loops

A map with a track from the base point to its image along which every loop goes back to its class
acts on path classes, commuting with the loops. So it acts on pieces, and, when it is a
homeomorphism keeping a collared set, on its tree. The end of a homotopy from the identity has the
track of the base point.

## Main definitions

* `Canon.IsLoopTrack`: a track along which loops go back to their classes.
* `Canon.Piece.push`: the map of pieces.

## Main results

* `Canon.IsLoopTrack.exists_conj`
* `Canon.IsLoopTrack.of_homotopy`
* `Canon.TwoSidedCut.exists_graphIso_push`
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

private theorem bijective_quotient_map {N : Type*} [TopologicalSpace N] (f : M ≃ₜ N) (x y : M) :
    Function.Bijective fun γ : Quotient x y => γ.map (f : C(M, N)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun δ => (δ.map (f.symm : C(N, M))).cast
    (f.symm_apply_apply x).symm (f.symm_apply_apply y).symm, fun γ => ?_, fun δ => ?_⟩
  · obtain ⟨a, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    exact congrArg qmk (Path.ext (funext fun t => f.symm_apply_apply (a t)))
  · obtain ⟨a, rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
    exact congrArg qmk (Path.ext (funext fun t => f.apply_symm_apply (a t)))

/-- The class `p` from the base point to its image takes every loop back to its class. -/
def IsLoopTrack (f : C(M, M)) (p : Quotient x₀ (f x₀)) : Prop :=
  ∀ γ : Quotient x₀ x₀, (p.trans (γ.map f)).trans p.symm = γ

namespace IsLoopTrack

variable {f g : C(M, M)} {p : Quotient x₀ (f x₀)} {r : Quotient x₀ (g x₀)}

theorem trans_map (hp : IsLoopTrack f p) (γ : Quotient x₀ x₀) :
    p.trans (γ.map f) = γ.trans p := by
  conv_rhs => rw [← hp γ]
  simp [Path.Homotopic.Quotient.trans_assoc]

/-- Any class between two points is carried along the classes to them. -/
theorem trans_map_path (hp : IsLoopTrack f p) {x y : M} (P : Quotient x₀ x) (R : Quotient x₀ y)
    (c : Quotient x y) : (p.trans (P.map f)).trans (c.map f) =
      ((P.trans c).trans R.symm).trans (p.trans (R.map f)) := by
  rw [← Path.Homotopic.Quotient.trans_assoc ((P.trans c).trans R.symm), ← hp.trans_map,
    Path.Homotopic.Quotient.trans_assoc p ((((P.trans c).trans R.symm)).map f),
    ← quotient_map_trans, Path.Homotopic.Quotient.trans_assoc (P.trans c),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl, quotient_map_trans,
    Path.Homotopic.Quotient.trans_assoc]

/-- The track of a composition. -/
theorem comp (hp : IsLoopTrack f p) (hr : IsLoopTrack g r) :
    IsLoopTrack (g.comp f) (r.trans (p.map g)) := fun γ => by
  rw [Path.Homotopic.Quotient.trans_assoc r, Path.Homotopic.Quotient.map_comp,
    ← quotient_map_trans, hp.trans_map, quotient_map_trans,
    ← Path.Homotopic.Quotient.trans_assoc r,
    hr.trans_map, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc r, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

/-- A track is carried to a conjugate map by a homeomorphism. -/
theorem exists_conj {N : Type*} [TopologicalSpace N] (hp : IsLoopTrack f p) (e : M ≃ₜ N)
    {g : C(N, N)} (hg : ∀ x, g (e x) = e (f x)) :
    ∃ q : Quotient (e x₀) (g (e x₀)), IsLoopTrack g q := by
  refine ⟨(p.map (e : C(M, N))).cast rfl (hg x₀), fun γ => ?_⟩
  obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  let a : Path x₀ x₀ :=
    (b.map e.symm.continuous).cast (e.symm_apply_apply x₀).symm (e.symm_apply_apply x₀).symm
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  have h := Path.Homotopic.Quotient.eq.1 (hp (qmk a))
  refine Path.Homotopic.Quotient.eq.2 ?_
  have hb : b = (a.map e.continuous) := Path.ext (funext fun t => by simp [a])
  convert (h.map (e : C(M, N))).pathCast rfl rfl using 1
  all_goals try rfl
  · ext t
    simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
    split_ifs <;> simp [a, ← hg]
  · ext t
    simp [hb]

/-- Paths and tracks of a homotopy from the identity commute. -/
theorem _root_.Canon.evalAt_trans_map {f : C(M, M)} (H : (ContinuousMap.id M).Homotopy f) {x y : M}
    (q : Quotient x y) :
    Quotient.trans (x₁ := f x) (qmk (H.evalAt x) : Quotient x (f x)) (q.map f) =
      q.trans (qmk (H.evalAt y)) := by
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  let P : ∀ z, Path z (f z) := fun z =>
    ⟨⟨fun t => H (t, z), by fun_prop⟩, H.apply_zero z, H.apply_one z⟩
  show (qmk (P x)).trans (qmk (q.map f.continuous)) = (qmk q).trans (qmk (P y))
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq]
  let F : C(ℝ × ℝ, M) := ⟨fun z => H (projIcc 0 1 zero_le_one z.1,
    q (projIcc 0 1 zero_le_one z.2)), by fun_prop⟩
  have h := (SimplyConnectedSpace.paths_homotopic
    (((Path.segment (0 : ℝ) 1).prod (Path.refl (0 : ℝ))).trans
      ((Path.refl (1 : ℝ)).prod (Path.segment (0 : ℝ) 1)))
    (((Path.refl (0 : ℝ)).prod (Path.segment (0 : ℝ) 1)).trans
      ((Path.segment (0 : ℝ) 1).prod (Path.refl (1 : ℝ))))).map F
  rw [Path.map_trans, Path.map_trans] at h
  have h0 : x = F (0, 0) := by simp [F]
  have h1 : f y = F (1, 1) := by simp [F]
  convert h.pathCast h0 h1 using 1 <;> ext t <;>
    simp [Path.trans_apply, F, P, AffineMap.lineMap_apply_ring] <;> split_ifs with ht <;>
    rw [projIcc_of_mem zero_le_one
      (show _ ∈ Icc (0 : ℝ) 1 from ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)] <;> rfl

/-- The end of a homotopy from the identity has the track of the base point. -/
theorem of_homotopy {f : C(M, M)} (H : (ContinuousMap.id M).Homotopy f) :
    IsLoopTrack f (qmk (H.evalAt x₀) : Quotient x₀ (f x₀)) := fun γ => by
  rw [evalAt_trans_map H γ, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

end IsLoopTrack

namespace Piece

variable {f g : C(M, M)} {p : Quotient x₀ (f x₀)} {r : Quotient x₀ (g x₀)} {W W' W'' : Set M}

/-- A map with a loop track moves the pieces over a set to those over a set that holds its
image. -/
def push (hp : IsLoopTrack f p) (hW : MapsTo f W W') : Piece x₀ W → Piece x₀ W' :=
  Piece.lift
    { toFun := fun _ hx q => Piece.of (hW hx) (p.trans (q.map f))
      map_loop := fun x hx h q => by
        show _ = h⁻¹ • Piece.of _ _
        rw [Piece.smul_of, inv_inv, quotient_map_trans, ← Path.Homotopic.Quotient.trans_assoc,
          hp.trans_map, Path.Homotopic.Quotient.trans_assoc]

      map_path := fun x y hx hy q η hη => by
        show Piece.of _ _ = Piece.of _ _
        rw [quotient_map_trans, ← Path.Homotopic.Quotient.trans_assoc]
        exact Piece.of_trans _ _ _ (η.map f.continuous) fun t => hW (hη t) }

theorem push_of (hp : IsLoopTrack f p) (hW : MapsTo f W W') {x : M} (hx : x ∈ W)
    (q : Quotient x₀ x) : push hp hW (Piece.of hx q) = Piece.of (hW hx) (p.trans (q.map f)) :=
  rfl

theorem push_smul (hp : IsLoopTrack f p) (hW : MapsTo f W W') (h : FundamentalGroup M x₀)
    (v : Piece x₀ W) : push hp hW (h • v) = h • push hp hW v :=
  lift_smul _ h v

theorem push_push (hp : IsLoopTrack f p) (hr : IsLoopTrack g r) (hW : MapsTo f W W')
    (hW' : MapsTo g W' W'') (v : Piece x₀ W) :
    push hr hW' (push hp hW v) = push (hp.comp hr) (hW'.comp hW) v := by
  obtain ⟨x, hx, q, rfl⟩ := v.exists_of
  rw [push_of, push_of, push_of, quotient_map_trans, Path.Homotopic.Quotient.map_comp,
    Path.Homotopic.Quotient.trans_assoc]

end Piece

namespace Piece

variable {W W' : Set M}

/-- A homeomorphism with a loop track carries the pieces over a set to those over its image one to
one. -/
theorem bijective_push {f : M ≃ₜ M} {p : Quotient x₀ (f x₀)} (hp : IsLoopTrack (f : C(M, M)) p)
    (hW : f '' W = W') :
    Function.Bijective (push hp (mapsTo_iff_image_subset.2 hW.subset : MapsTo f W W')) := by
  have hW' : ∀ x, f x ∈ W' ↔ x ∈ W := fun x =>
    ⟨fun h => by
      obtain ⟨z, hz, hzx⟩ := hW.ge h
      exact f.injective hzx ▸ hz, fun h => hW.le ⟨x, h, rfl⟩⟩
  refine ⟨fun v w h => ?_, fun v => ?_⟩
  · obtain ⟨x, hx, q, rfl⟩ := v.exists_of
    obtain ⟨y, hy, q', rfl⟩ := w.exists_of
    rw [push_of, push_of] at h
    obtain ⟨η, hη, hh⟩ := of_eq_of_iff.1 h
    let η' : Path x y := (η.map f.symm.continuous).cast (f.symm_apply_apply x).symm
      (f.symm_apply_apply y).symm
    have hη' : ∀ t, η' t ∈ W := fun t => (hW' _).1 (by simpa [η'] using hη t)
    refine of_eq_of_iff.2 ⟨η', hη', (bijective_quotient_map f _ _).1 ?_⟩
    have hη'' : η'.map f.continuous = η := Path.ext (funext fun t => f.apply_symm_apply (η t))
    rw [Path.Homotopic.Quotient.trans_assoc] at hh
    have hh' := congrArg p.symm.trans hh
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at hh'
    show q'.map (f : C(M, M)) = (q.trans (qmk η')).map (f : C(M, M))
    rw [quotient_map_trans, hh', ← hη'']
    rfl
  · obtain ⟨y, hy, q, rfl⟩ := v.exists_of
    obtain ⟨z, rfl⟩ := f.surjective y
    obtain ⟨q', hq'⟩ := (bijective_quotient_map f _ _).2 (p.symm.trans q)
    refine ⟨of ((hW' z).1 hy) q', ?_⟩
    rw [push_of]
    refine congrArg (of hy) ?_
    rw [show q'.map (f : C(M, M)) = _ from hq', ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

end Piece

/-- A homotopy from the identity to a homeomorphism, run back from its end: one to the inverse. -/
def inverseHomotopy {f : M ≃ₜ M} (H : (ContinuousMap.id M).Homotopy (f : C(M, M))) :
    (ContinuousMap.id M).Homotopy (f.symm : C(M, M)) where
  toFun z := H (unitInterval.symm z.1, f.symm z.2)
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp

/-- Along the track of a homotopy and back along the reversed one a class comes back. -/
theorem evalAt_inverseHomotopy_trans {f : M ≃ₜ M}
    (H : (ContinuousMap.id M).Homotopy (f : C(M, M))) {a y : M} (q : Quotient a y) :
    Quotient.trans (x₁ := f.symm a)
        (qmk ((inverseHomotopy H).evalAt a) : Quotient a (f.symm a))
        ((q.trans (qmk (H.evalAt y))).map (f.symm : C(M, M))) =
      q.cast rfl (f.symm_apply_apply y) := by
  rw [evalAt_trans_map (inverseHomotopy H), Path.Homotopic.Quotient.trans_assoc]
  have h1 : ((inverseHomotopy H).evalAt (f y) : Path (f y) (f.symm (f y))) =
      (H.evalAt y).symm.cast rfl (f.symm_apply_apply y) := Path.ext (funext fun t => by
    show H (unitInterval.symm t, f.symm (f y)) = H (unitInterval.symm t, y)
    rw [f.symm_apply_apply])
  erw [h1, Path.Homotopic.Quotient.mk_cast]
  erw [← quotient_trans_cast_right, ← quotient_trans_cast_right, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  rfl

/-- The reversed track undoes what a track does to pieces. -/
theorem Piece.push_inverseHomotopy {W W' : Set M} {f : M ≃ₜ M}
    (H : (ContinuousMap.id M).Homotopy (f : C(M, M))) (h : MapsTo (f : C(M, M)) W W')
    (h' : MapsTo (f.symm : C(M, M)) W' W) (v : Piece x₀ W) :
    Piece.push (IsLoopTrack.of_homotopy (inverseHomotopy H)) h'
      (Piece.push (IsLoopTrack.of_homotopy H) h v) = v := by
  have key : ∀ {y z : M} (hy : y ∈ W) (hz : z ∈ W) (e : z = y) (q : Quotient x₀ y),
      Piece.of hz (q.cast rfl e) = Piece.of hy q := by
    rintro y _ hy hz rfl q
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  obtain ⟨y, hy, q, rfl⟩ := v.exists_of
  rw [Piece.push_of, Piece.push_of, evalAt_trans_map H q]
  erw [evalAt_inverseHomotopy_trans H q]
  exact key hy _ _ q

/-- The track of a homotopy of the identity that keeps a set fixes the pieces over it. -/
theorem Piece.push_of_homotopy {W : Set M} {f : C(M, M)}
    (H : (ContinuousMap.id M).Homotopy f) (hW : ∀ t, ∀ x ∈ W, H (t, x) ∈ W)
    (h : MapsTo f W W) (v : Piece x₀ W) :
    Piece.push (IsLoopTrack.of_homotopy H) h v = v := by
  obtain ⟨y, hy, q, rfl⟩ := v.exists_of
  rw [Piece.push_of, evalAt_trans_map H q]
  exact Piece.of_trans hy (h hy) q (H.evalAt y) fun t => hW t y hy

namespace TwoSidedCut

variable (C : TwoSidedCut M)

/-- A point of the collar off the set, joined to the set inside the collar, lies in the end on
its side of that edge. -/
theorem of_trans_collar {x : M} (hx : x ∈ C.surface) {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0)
    (hat : 0 < a * t) {s : C.surface} (η : Path x (C.collar (s, t)))
    (hη : ∀ u, η u ∈ range C.collar) (P : Quotient x₀ x) :
    Piece.of (show C.collar (s, t) ∈ C.surfaceᶜ from fun h => ht (C.collar_mem_surface_iff.1 h))
      (P.trans (qmk η)) = C.side ha (Piece.of hx P) := by
  have h := C.collarLabelling.map_path x _ (C.surface_subset_range hx) (mem_range_self (s, t)) P η
    hη
  have hx' : C.collarLabelling.toFun x (C.surface_subset_range hx) P = Piece.of hx P := by
    show C.edgeAt _ = _
    exact C.edgeAt_of_mem (C.isOpenEmbedding.injective
      ((C.collar_coord ⟨x, _⟩).trans (C.collar_zero ⟨x, hx⟩).symm)) _ P
  rw [hx', C.collarLabelling_collar] at h
  rw [← h, C.side_edgeAt ha ht hat]

/-- A point off the set joined to the set inside the collar lies in an end of that edge. -/
theorem of_trans_eq_minus_or_plus {x y : M} (hx : x ∈ C.surface) (hy : y ∈ C.surfaceᶜ)
    (η : Path x y) (hη : ∀ t, η t ∈ range C.collar) (P : Quotient x₀ x) :
    Piece.of hy (P.trans (qmk η)) = C.minus (Piece.of hx P) ∨
      Piece.of hy (P.trans (qmk η)) = C.plus (Piece.of hx P) := by
  obtain ⟨⟨s, t⟩, rfl⟩ : y ∈ range C.collar := η.target ▸ hη 1
  have ht : t ≠ 0 := fun h => hy (C.collar_mem_surface_iff.2 h)
  rcases ht.lt_or_gt with ht' | ht'
  · exact .inl (C.of_trans_collar hx _ ht (by linarith) η hη P)
  · exact .inr (C.of_trans_collar hx _ ht (by linarith) η hη P)

variable {f : M ≃ₜ M} {p : Quotient x₀ (f x₀)} (hp : IsLoopTrack (f : C(M, M)) p)
  (hS : f '' C.surface = C.surface)

include hS in
theorem mapsTo_surface : MapsTo f C.surface C.surface :=
  mapsTo_iff_image_subset.2 hS.subset

include hS in
theorem mapsTo_compl : MapsTo f C.surfaceᶜ C.surfaceᶜ := fun x hx h => by
  obtain ⟨z, hz, hzx⟩ := hS.ge h
  exact hx (f.injective hzx ▸ hz)

/-- A homeomorphism keeping the set takes the ends of an edge to ends of its image. -/
theorem push_side_eq {a : ℝ} (ha : a ≠ 0) (e : Piece x₀ C.surface) :
    Piece.push hp (C.mapsTo_compl hS) (C.side ha e) =
        C.minus (Piece.push hp (C.mapsTo_surface hS) e) ∨
      Piece.push hp (C.mapsTo_compl hS) (C.side ha e) =
        C.plus (Piece.push hp (C.mapsTo_surface hS) e) := by
  obtain ⟨x, hx, q, rfl⟩ := e.exists_of
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), f (C.collar (⟨x, hx⟩, r)) ∈ range C.collar := by
    have hc : Continuous fun r : ℝ => f (C.collar (⟨x, hx⟩, r)) :=
      f.continuous.comp (C.isOpenEmbedding.continuous.comp (by fun_prop))
    refine hc.continuousAt.preimage_mem_nhds (C.isOpenEmbedding.isOpen_range.mem_nhds ?_)
    simpa [C.collar_zero] using C.surface_subset_range (C.mapsTo_surface hS hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set r := δ / 2 * (a / |a|) with hr
  have ha' : 0 < |a| := abs_pos.2 ha
  have hrabs : |r| = δ / 2 := by
    rw [hr, abs_mul, abs_of_pos (half_pos hδ), abs_div, abs_abs, div_self ha'.ne', mul_one]
  have hr0 : r ≠ 0 := fun h => by rw [h, abs_zero] at hrabs; linarith
  have har : 0 < a * r := by
    rw [show a * r = δ / 2 * (a * a / |a|) by rw [hr]; ring, ← abs_mul_abs_self a,
      mul_div_assoc, div_self ha'.ne', mul_one]
    positivity
  rw [C.side_of_out ha hr0 har ⟨x, hx⟩ q, Piece.push_of, Piece.push_of, quotient_map_trans,
    ← Path.Homotopic.Quotient.trans_assoc, C.out_eq]
  refine C.of_trans_eq_minus_or_plus _ _
    (((C.fibrePath ⟨x, hx⟩ 0 r).cast (C.collar_zero _).symm rfl).map f.continuous) (fun t => ?_) _
  refine hball ?_
  rw [Real.dist_eq, sub_zero]
  rw [Path.segment_apply, AffineMap.lineMap_apply_module, smul_zero, zero_add, smul_eq_mul,
    abs_mul, abs_of_nonneg t.2.1, hrabs]
  nlinarith [t.2.2, t.2.1]

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
include hloc

/-- A homeomorphism keeping the set with a loop track gives an automorphism of the tree. -/
theorem exists_graphIso_push :
    ∃ Φ : C.graph x₀ ≃g C.graph x₀, ∀ v, Φ v = Piece.push hp (C.mapsTo_compl hS) v := by
  have hSc : f '' C.surfaceᶜ = C.surfaceᶜ := by rw [f.image_compl, hS]
  have hb : Function.Bijective (Piece.push hp (C.mapsTo_compl hS)) := Piece.bijective_push hp hSc
  have hbs : Function.Bijective (Piece.push hp (C.mapsTo_surface hS)) := Piece.bijective_push hp hS
  have hends : ∀ e, s(Piece.push hp (C.mapsTo_compl hS) (C.minus e),
      Piece.push hp (C.mapsTo_compl hS) (C.plus e)) =
      s(C.minus (Piece.push hp (C.mapsTo_surface hS) e),
        C.plus (Piece.push hp (C.mapsTo_surface hS) e)) := fun e => by
    have hne := hb.1.ne (C.minus_ne_plus_self hloc e)
    rcases C.push_side_eq hp hS (neg_ne_zero.2 one_ne_zero) e with h1 | h1 <;>
      rcases C.push_side_eq hp hS one_ne_zero e with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact congrArg₂ (fun u v => s(u, v)) h1 h2
    · exact (congrArg₂ (fun u v => s(u, v)) h1 h2).trans Sym2.eq_swap
    · exact absurd (h1.trans h2.symm) hne
  refine ⟨⟨Equiv.ofBijective _ hb, @fun u v => ⟨fun h => ?_, fun h => ?_⟩⟩, fun v => rfl⟩
  · obtain ⟨e', he'⟩ : ∃ e', s(C.minus e', C.plus e') =
        s(Piece.push hp (C.mapsTo_compl hS) u, Piece.push hp (C.mapsTo_compl hS) v) := by
      rcases (C.graph_adj_iff hloc).1 h with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
      · exact ⟨e, by rw [h1, h2]; rfl⟩
      · exact ⟨e, by rw [h1, h2]; exact Sym2.eq_swap⟩
    obtain ⟨e, rfl⟩ := hbs.2 e'
    rw [← hends e] at he'
    rcases Sym2.eq_iff.1 he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← hb.1 h1, ← hb.1 h2]; exact C.adj_ends hloc e
    · rw [← hb.1 h1, ← hb.1 h2]; exact (C.adj_ends hloc e).symm
  · have key : ∀ e, (C.graph x₀).Adj (Piece.push hp (C.mapsTo_compl hS) (C.minus e))
        (Piece.push hp (C.mapsTo_compl hS) (C.plus e)) := fun e => by
      have := C.adj_ends hloc (Piece.push hp (C.mapsTo_surface hS) e)
      rwa [← SimpleGraph.mem_edgeSet, ← hends, SimpleGraph.mem_edgeSet] at this
    rcases (C.graph_adj_iff hloc).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    exacts [key e, (key e).symm]

end TwoSidedCut

end Canon

end
