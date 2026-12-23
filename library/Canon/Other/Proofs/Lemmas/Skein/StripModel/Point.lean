import Canon.Other.Proofs.Lemmas.Manifold.Square.Cut
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.CoordBand
import Canon.Other.Proofs.Skein.Stated.Bigon.MiddleCut

/-!
# Strip coordinates on the model triangle and the model square

The reflection of the disc in the main diagonal carries the punctured triangle and the punctured
square onto open parts of the punctured bigon, the complements of one or two boundary points. So
both have the strip coordinates of the bigon: the level `x` between `0` and `1`, the place `y` and
the height. Left out are `y = 0` on `x = 1`, and for the square also `y = 0` on `x = 0`. The levels
of `x` are the lines between the two marked points `(±1, 0)`, and the diagonal of the square is the
level `1 / 2`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.StripModel

open SmoothDisc Bigon

/-- The marked points: those of the square if `b` holds, of the triangle otherwise. -/
def points (b : Bool) : Finset SmoothDisc := cond b squarePoints trianglePoints

/-- The model square if `b` holds, the model triangle otherwise. -/
abbrev surface (b : Bool) : MarkedSurface := discSurface (points b)

/-- The coordinates that occur. -/
def stripSet (b : Bool) : Set Spot :=
  {p | p ∈ slab ∧ (p.1 = 1 → p.2.1 ≠ 0) ∧ (b = true → p.1 = 0 → p.2.1 ≠ 0)}

lemma stripSet_subset_slab (b : Bool) : stripSet b ⊆ slab := fun _ hp => hp.1

/-! ### The reflection -/

/-- The reflection of the plane in the main diagonal. -/
def planeSwap (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Canon.planePoint (v 1) (v 0)

lemma norm_planeSwap (v : EuclideanSpace ℝ (Fin 2)) : ‖planeSwap v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_plane, norm_sq_plane]
  simp [planeSwap, add_comm]

lemma contDiff_planeSwap {n : ℕ∞ω} : ContDiff ℝ n planeSwap :=
  contDiff_iff_contDiffAt.2 fun _ =>
    contDiffAt_planePoint (contDiff_piLp_apply 2 (i := 1)).contDiffAt
      (contDiff_piLp_apply 2 (i := 0)).contDiffAt

/-- The reflection of the disc in the main diagonal. -/
def discSwap (z : SmoothDisc) : SmoothDisc := clamp (planeSwap z.val)

lemma val_discSwap (z : SmoothDisc) : (discSwap z).val = planeSwap z.val :=
  val_clamp ((norm_planeSwap _).trans_le z.norm_val_le)

lemma discSwap_discSwap (z : SmoothDisc) : discSwap (discSwap z) = z := by
  refine val_injective ?_
  rw [val_discSwap, val_discSwap]
  exact plane_ext (by simp [planeSwap]) (by simp [planeSwap])

lemma contMDiff_discSwap : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ discSwap := fun z =>
  (contMDiffAt_of_map (φ := planeSwap) (Eventually.of_forall val_discSwap)
    (contDiff_planeSwap.contDiffAt (x := z.val))).1

lemma discSwap_mem_marked_iff {z : SmoothDisc} :
    discSwap z ∈ bigon.marked ↔ z.val 0 ^ 2 = 1 := by
  rw [mem_marked_iff, val_discSwap]
  simp [planeSwap]

/-- A marked point of the bigon is reflected to a marked point. -/
lemma mem_points_of_sq {b : Bool} {z : SmoothDisc} (h : z.val 0 ^ 2 = 1) : z ∈ points b := by
  have h1 : z.val 1 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [z.sq_add_sq_le, sq_nonneg (z.val 1)])
  cases b <;> simp only [points, cond_true, cond_false] <;>
    rcases sq_eq_one_iff.1 h with h0 | h0
  · exact mem_trianglePoints.2 (.inr (.inl (plane_ext h0 h1)))
  · exact mem_trianglePoints.2 (.inl (plane_ext h0 h1))
  · exact mem_squarePoints.2 (.inr (.inl (plane_ext h0 h1)))
  · exact mem_squarePoints.2 (.inl (plane_ext h0 h1))

/-- The reflection, from the punctured surface into the punctured bigon. -/
def toBigon (b : Bool) (z : (surface b).punctured) : bigon.punctured :=
  ⟨discSwap z.1, fun h => z.2 (mem_points_of_sq (discSwap_mem_marked_iff.1 h))⟩

lemma toBigon_injective (b : Bool) : Function.Injective (toBigon b) := fun z w h => by
  refine Subtype.ext ?_
  have h' := congrArg discSwap (congrArg Subtype.val h : discSwap z.1 = discSwap w.1)
  exact (discSwap_discSwap z.1).symm.trans (h'.trans (discSwap_discSwap w.1))

lemma contMDiff_toBigon (b : Bool) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (toBigon b) := fun z =>
  (ContMDiffAt.subtypeVal_comp_iff _ _ z).1 <|
    (contMDiff_discSwap.comp (contMDiff_subtype_val (n := ∞))).contMDiffAt

lemma val_discSwap_stripPoint {p : Spot} (hp : p ∈ slab) :
    (discSwap (stripPoint p.1 p.2.1).1).val =
      Canon.planePoint (p.2.1 * stripScale p.2.1) ((2 * p.1 - 1) * stripScale p.2.1) := by
  refine (val_discSwap _).trans ((congrArg planeSwap (val_stripPoint hp _)).trans ?_)
  simp [planeSwap, stripPlane]

/-- Exactly the coordinates outside `stripSet` belong to marked points. -/
lemma discSwap_stripPoint_mem_iff {b : Bool} {p : Spot} (hp : p ∈ slab) :
    discSwap (stripPoint p.1 p.2.1).1 ∈ points b ↔ p ∉ stripSet b := by
  have hs := stripScale_pos p.2.1
  have hu := sq_mul_stripScale_lt p.2.1
  have h0 : p.2.1 * stripScale p.2.1 = 0 ↔ p.2.1 = 0 := by simp [hs.ne']
  set w := (discSwap (stripPoint p.1 p.2.1).1).val with hw
  rw [val_discSwap_stripPoint hp] at hw
  have e : ∀ a c : ℝ, w = Canon.planePoint a c ↔
      p.2.1 * stripScale p.2.1 = a ∧ (2 * p.1 - 1) * stripScale p.2.1 = c := fun a c => by
    rw [hw]
    exact ⟨fun h => ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h,
      by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h⟩,
      fun h => by rw [h.1, h.2]⟩
  have hne : ∀ a c : ℝ, a ^ 2 = 1 → w ≠ Canon.planePoint a c := fun a c ha h => by
    rw [((e a c).1 h).1] at hu
    linarith
  have hm : ∀ c : ℝ, c ^ 2 = 1 → (w = Canon.planePoint 0 c ↔ p.2.1 = 0 ∧ 2 * p.1 - 1 = c) := by
    refine fun c hc => (e 0 c).trans ⟨fun h => ?_, fun h => ?_⟩
    · have hy := h0.1 h.1
      refine ⟨hy, ?_⟩
      rw [← h.2, hy]
      simp [stripScale]
    · simp [h.1, ← h.2, stripScale]
  have key : discSwap (stripPoint p.1 p.2.1).1 ∈ points b ↔
      (w = Canon.planePoint 0 1 ∨ (b = true ∧ w = Canon.planePoint 0 (-1))) := by
    cases b
    · simp only [points, cond_false, mem_trianglePoints]
      exact ⟨fun h => by
        rcases h with h | h | h
        exacts [absurd h (hne _ _ (by norm_num)), absurd h (hne _ _ (by norm_num)), .inl h],
        fun h => .inr (.inr (h.resolve_right (by simp)))⟩
    · simp only [points, cond_true, mem_squarePoints]
      exact ⟨fun h => by
        rcases h with h | h | h | h
        exacts [absurd h (hne _ _ (by norm_num)), absurd h (hne _ _ (by norm_num)), .inl h,
          .inr ⟨by trivial, h⟩],
        fun h => h.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr h.2))⟩
  rw [key, hm 1 (by norm_num), hm (-1) (by norm_num)]
  simp only [stripSet, Set.mem_ofPred_eq, hp, true_and, not_and_or, Classical.not_imp, not_not]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨hb, h1, h2⟩)
    · exact .inl ⟨by linarith, h1⟩
    · exact .inr ⟨hb, by linarith, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨hb, h1, h2⟩)
    · exact .inl ⟨h2, by linarith⟩
    · exact .inr ⟨hb, h2, by linarith⟩

/-- The surface minus its marked points is not empty. -/
lemma clamp_zero_notMem (b : Bool) : clamp (Canon.planePoint 0 0) ∉ points b := by
  have hv := val_clamp_planePoint (a := (0 : ℝ)) (b := 0) (by norm_num)
  cases b <;> simp [points, mem_trianglePoints, mem_squarePoints, hv,
    ← (WithLp.ofLp_injective 2).eq_iff, funext_iff, Fin.forall_fin_two]

open Classical in
/-- The point with given coordinates; the centre where there is none. -/
def pointAt (b : Bool) (p : Spot) : (surface b).punctured × ℝ :=
  (if h : discSwap (stripPoint p.1 p.2.1).1 ∈ points b then
      ⟨clamp (Canon.planePoint 0 0), clamp_zero_notMem b⟩
    else ⟨discSwap (stripPoint p.1 p.2.1).1, h⟩, p.2.2)

/-- The coordinates of a point. -/
def coordAt (b : Bool) (q : (surface b).punctured × ℝ) : Spot := spotOf (toBigon b q.1, q.2)

lemma pointAt_fst_val {b : Bool} {p : Spot} (hp : p ∈ stripSet b) :
    ((pointAt b p).1).1 = discSwap (stripPoint p.1 p.2.1).1 := by
  have h : ¬discSwap (stripPoint p.1 p.2.1).1 ∈ points b := fun h =>
    (discSwap_stripPoint_mem_iff hp.1).1 h hp
  simp only [pointAt, dif_neg h]; rfl

lemma coordAt_pointAt {b : Bool} {p : Spot} (hp : p ∈ stripSet b) :
    coordAt b (pointAt b p) = p := by
  have e : toBigon b (pointAt b p).1 = stripPoint p.1 p.2.1 :=
    Subtype.ext ((congrArg discSwap (pointAt_fst_val hp)).trans (discSwap_discSwap _))
  show spotOf (toBigon b (pointAt b p).1, p.2.2) = p
  rw [e]
  exact spotOf_spotPoint hp.1

lemma coordAt_mem {b : Bool} (q : (surface b).punctured × ℝ) : coordAt b q ∈ stripSet b := by
  have hs := spotOf_mem_slab (toBigon b q.1, q.2)
  by_contra h
  have h' := (discSwap_stripPoint_mem_iff (p := coordAt b q) hs).2 h
  rw [show stripPoint (coordAt b q).1 (coordAt b q).2.1 = toBigon b q.1 from
    stripPoint_stripInv _] at h'
  exact q.1.2 ((discSwap_discSwap q.1.1) ▸ h')

lemma pointAt_coordAt {b : Bool} (q : (surface b).punctured × ℝ) :
    pointAt b (coordAt b q) = q := by
  refine Prod.ext (toBigon_injective b ?_) rfl
  refine Subtype.ext ((congrArg discSwap (pointAt_fst_val (coordAt_mem q))).trans ?_)
  exact (discSwap_discSwap _).trans (congrArg Subtype.val (stripPoint_stripInv (toBigon b q.1)))

lemma coordAt_injective (b : Bool) : Function.Injective (coordAt b) := fun q q' h => by
  rw [← pointAt_coordAt q, h, pointAt_coordAt]

lemma pointAt_injOn (b : Bool) : InjOn (pointAt b) (stripSet b) := fun p hp q hq h => by
  rw [← coordAt_pointAt hp, h, coordAt_pointAt hq]

lemma contMDiff_coordAt (b : Bool) : ContMDiff thickeningModel 𝓘(ℝ, Spot) ∞ (coordAt b) :=
  contMDiff_spotOf.comp (((contMDiff_toBigon b).comp contMDiff_fst).prodMk contMDiff_snd)

lemma uniqueMDiffOn_stripSet (b : Bool) : UniqueMDiffOn 𝓘(ℝ, Spot) (stripSet b) := by
  have hc : ∀ a : ℝ, IsClosed {p : Spot | p.1 = a ∧ p.2.1 = 0} := fun a =>
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
  set O : Set Spot := {p | p.1 = 1 ∧ p.2.1 = 0}ᶜ ∩ {p | b = true ∧ p.1 = 0 ∧ p.2.1 = 0}ᶜ
  have hO : IsOpen O := by
    refine (hc 1).isOpen_compl.inter ?_
    cases b
    · simp
    · simpa using (hc 0).isOpen_compl
  have e : stripSet b = slab ∩ O := by
    ext p
    simp only [stripSet, O, mem_inter_iff, mem_compl_iff, Set.mem_ofPred_eq, not_and, ne_eq]
  rw [e]
  exact uniqueMDiffOn_slab.inter hO

lemma contMDiffOn_pointAt (b : Bool) :
    ContMDiffOn 𝓘(ℝ, Spot) thickeningModel ∞ (pointAt b) (stripSet b) := by
  refine ContMDiffOn.prodMk (fun p hp => ?_) (by
    exact (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn)
  refine (ContMDiffWithinAt.subtypeVal_comp_iff (surface b).punctured _ _ _).1 ?_
  have h : ContMDiffWithinAt 𝓘(ℝ, Spot) (𝓡∂ 2) ∞
      (fun q : Spot => (stripPoint q.1 q.2.1).1) (stripSet b) p :=
    (contMDiff_subtype_val.contMDiffAt.comp_contMDiffWithinAt p
      ((contMDiffOn_stripPoint (s := slab) (x := fun q : Spot => q.1) (y := fun q : Spot => q.2.1)
        contDiff_fst (contDiff_fst.comp contDiff_snd) (fun q hq => hq)) p hp.1)).mono
      (stripSet_subset_slab b)
  exact (contMDiff_discSwap.contMDiffAt.comp_contMDiffWithinAt p h).congr
    (fun q hq => pointAt_fst_val hq) (pointAt_fst_val hp)

/-- A point is a boundary point exactly if its level is `0` or `1`. -/
lemma isBoundaryPoint_iff {b : Bool} {q : (surface b).punctured × ℝ} :
    (𝓡∂ 2).IsBoundaryPoint q.1 ↔ (coordAt b q).1 = 0 ∨ (coordAt b q).1 = 1 := by
  refine Iff.trans ?_ (Bigon.isBoundaryPoint_iff (q := (toBigon b q.1, q.2)))
  refine (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val (x := q.1)).trans ?_
  refine Iff.trans ?_
    (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val (x := toBigon b q.1)).symm
  refine SmoothDisc.mem_boundary_iff.trans (Iff.trans ?_ SmoothDisc.mem_boundary_iff.symm)
  show ‖SmoothDisc.val q.1.1‖ = 1 ↔ ‖SmoothDisc.val (discSwap q.1.1)‖ = 1
  exact ((norm_planeSwap _).symm.trans (congrArg _ (val_discSwap q.1.1).symm)) ▸ Iff.rfl

lemma isInteriorPoint_iff {b : Bool} {q : (surface b).punctured × ℝ} :
    (𝓡∂ 2).IsInteriorPoint q.1 ↔ (coordAt b q).1 ∈ Ioo (0 : ℝ) 1 := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_iff]
  have hp := (coordAt_mem q).1
  push Not
  exact ⟨fun h => ⟨lt_of_le_of_ne hp.1 (Ne.symm h.1), lt_of_le_of_ne hp.2 h.2⟩,
    fun h => ⟨h.1.ne', h.2.ne⟩⟩

end Canon.Skein.StripModel
