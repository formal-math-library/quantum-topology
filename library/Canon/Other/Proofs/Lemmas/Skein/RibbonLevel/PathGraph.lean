import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DiagramStops
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Families of ribbon graphs from paths of diagrams

Along a continuous path of diagrams over the plane the stops of the arcs do not change. With
paths of frames at the centres of the squares such a path gives a family of ribbon graphs with
coupons, also after a change of the time.

## Main definitions

* `Canon.Skein.RibbonLevel.DiagramPath.FramePaths`: paths of frames along a path of diagrams.
* `Canon.Skein.RibbonLevel.DiagramPath.couponGraph`: the family of ribbon graphs.

## Main statements

* `Canon.Skein.RibbonLevel.DiagramPath.curve_end_eq`: the stops are constant.
-/

noncomputable section

open CategoryTheory Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonLevel

universe u v w

open RibbonTangle (Space)
open RibbonGraphCategory (cubePoint)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane} {T U : SkeinDiagram X Y}

/-- The middle of the unit square. -/
def squareMiddle : ℝ × ℝ := (1 / 2, 1 / 2)

lemma add_squareMiddle_mem {q : ℝ × ℝ} (hq : q ∈ centredSquare) :
    q + squareMiddle ∈ Icc (0 : ℝ × ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [squareMiddle] at * <;> linarith

lemma centredPlace_add_squareMiddle {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} (l : CouponLabel κ Coupon)
    (p : l.Port) : centredPlace l p + squareMiddle = l.portPoint p := by
  rcases p with j | j <;>
    (simp [centredPlace, squareMiddle, CouponLabel.portPoint, Prod.ext_iff]; norm_num)

namespace Fits

variable {loop : Fin T.graph.numLoops → ℝ → Point × Point}
  {edge : Fin T.graph.numEdges → ℝ → Point × Point}
  {square : Fin T.graph.numCoupons → ℝ × ℝ → Point}

lemma loop_periodic (h : Fits T U loop edge square) (i : Fin T.graph.numLoops) (t : ℝ) :
    loop i (t + 1) = loop i t := by
  obtain ⟨eL, eE, eC, -, -, -, h4, -, -⟩ := h
  rw [← h4, ← h4, (cubeTangle U).isFramedLinkBand.periodic (eL i) t]

lemma independent_loop (h : Fits T U loop edge square) (i : Fin T.graph.numLoops) (t : ℝ) :
    LinearIndependent ℝ ![deriv (fun u => (loop i u).1) t, (loop i t).2] := by
  obtain ⟨eL, eE, eC, -, -, -, h4, -, -⟩ := h
  have := (cubeTangle U).isFramedLinkBand.independent (eL i) t
  rw [curveVelocity_eq_deriv] at this
  rw [← h4, funext fun u => (congrArg Prod.fst (h4 i u)).symm]
  exact this

lemma independent_edge (h : Fits T U loop edge square) (i : Fin T.graph.numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![derivWithin (fun u => (edge i u).1) (Icc 0 1) t, (edge i t).2] := by
  obtain ⟨eL, eE, eC, -, -, -, -, h5, -⟩ := h
  have := (cubeTangle U).independent_edge (eE i) t ht
  rw [mfderivWithin_eq_fderivWithin] at this
  rw [← h5 i t ht, derivWithin_congr (fun u hu => (congrArg Prod.fst (h5 i u hu)).symm)
    (congrArg Prod.fst (h5 i t ht)).symm, ← fderivWithin_derivWithin]
  exact this

lemma injOn (h : Fits T U loop edge square) :
    InjOn (fun p : (Fin T.graph.numLoops ⊕ Fin T.graph.numEdges) × ℝ =>
        (Sum.elim (fun i => loop i p.2) (fun i => edge i p.2) p.1).1)
      {p | p.2 ∈ Sum.elim (fun _ => Ico (0 : ℝ) 1) (fun _ => Icc (0 : ℝ) 1) p.1} := by
  obtain ⟨eL, eE, eC, -, -, -, h4, h5, -⟩ := h
  rintro ⟨i | i, t⟩ ht ⟨j | j, t'⟩ ht' he <;>
    simp only [Sum.elim_inl, Sum.elim_inr, mem_ofPred_eq] at ht ht' he
  · rw [← h4, ← h4] at he
    obtain ⟨e, k, hk⟩ := (cubeTangle U).isFramedLinkBand.injective (eL i) (eL j) t t' he
    obtain rfl := eL.injective e
    have hk0 : k = 0 := by
      have h1 : (k : ℝ) < (1 : ℤ) := by push_cast; linarith [ht.1, ht'.2]
      have h2 : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith [ht.2, ht'.1]
      norm_cast at h1 h2
      omega
    subst hk0
    simp [hk]
  · rw [← h4, ← h5 j t' ht'] at he
    exact absurd he ((cubeTangle U).loop_ne_edge _ _ t t' ht')
  · rw [← h4, ← h5 i t ht] at he
    exact absurd he.symm ((cubeTangle U).loop_ne_edge _ _ t' t ht)
  · rw [← h5 i t ht, ← h5 j t' ht'] at he
    obtain ⟨e1, e2⟩ := Prod.mk.inj ((cubeTangle U).injOn_edge (x₁ := (eE i, t)) ht
      (x₂ := (eE j, t')) ht' he)
    rw [eE.injective e1, show t = t' from e2]

lemma loop_ne_square (h : Fits T U loop edge square) (i : Fin T.graph.numLoops) (t : ℝ)
    (c : Fin T.graph.numCoupons) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    (loop i t).1 ≠ square c p := by
  obtain ⟨eL, eE, eC, -, -, -, h4, -, h6⟩ := h
  rw [← h4, ← h6 c p hp]
  exact fun e => (cubeTangle U).loop_notMem_coupon _ _ (eC c) ⟨p, hp, e.symm⟩

lemma edge_ne_square (h : Fits T U loop edge square) (i : Fin T.graph.numEdges) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (c : Fin T.graph.numCoupons) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : (edge i t).1 ≠ square c p := by
  obtain ⟨eL, eE, eC, -, -, -, -, h5, h6⟩ := h
  rw [← h5 i t (Ioo_subset_Icc_self ht), ← h6 c p hp]
  exact fun e => (cubeTangle U).edge_notMem_coupon _ t ht (eC c) ⟨p, hp, e.symm⟩

lemma square_injective (h : Fits T U loop edge square) {c c' : Fin T.graph.numCoupons}
    {p p' : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (hp' : p' ∈ Icc (0 : ℝ × ℝ) 1)
    (he : square c p = square c' p') : c = c' ∧ p = p' := by
  obtain ⟨eL, eE, eC, -, -, -, -, -, h6⟩ := h
  rw [← h6 c p hp, ← h6 c' p' hp'] at he
  obtain ⟨e1, e2⟩ := Prod.mk.inj ((cubeTangle U).injOn_coupon (x₁ := (eC c, p)) hp
    (x₂ := (eC c', p')) hp' he)
  exact ⟨eC.injective e1, e2⟩

lemma injective_squareDeriv (h : Fits T U loop edge square) {c : Fin T.graph.numCoupons}
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) {D : ℝ × ℝ →L[ℝ] Point}
    (hD : HasFDerivAt (square c) D p) : Function.Injective D := by
  obtain ⟨eL, eE, eC, -, -, -, -, -, h6⟩ := h
  have := (cubeTangle U).immersed_coupon (eC c) p hp
  rw [differential, mfderiv_eq_fderiv, fderiv_eq_of_eqOn hp
    ((contMDiff_iff_contDiff.1 ((cubeTangle U).smooth_coupon (eC c))
      |>.differentiable (by simp)) p).hasFDerivAt hD (h6 c)] at this
  exact this

lemma loop_height (h : Fits T U loop edge square) (i : Fin T.graph.numLoops) (t : ℝ) :
    (loop i t).1 1 ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨eL, eE, eC, -, -, -, h4, -, -⟩ := h
  obtain ⟨η, hη⟩ := U.collar
  have := SkeinDiagram.IsCollarWidth.loop_mem (T := U) hη (eL i) t
  rw [← h4]
  show cubePoint (U.graph.loop (eL i) t).proj 1 ∈ _
  rw [cubePoint_one]
  exact ⟨by linarith [this.1, hη.1], by linarith [this.2, hη.1]⟩

lemma edge_height (h : Fits T U loop edge square) (i : Fin T.graph.numEdges) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (edge i t).1 1 ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨eL, eE, eC, -, -, -, -, h5, -⟩ := h
  obtain ⟨η, hη⟩ := U.collar
  have := SkeinDiagram.IsCollarWidth.edge_mem (T := U) hη (eE i) ht
  rw [← h5 i t (Ioo_subset_Icc_self ht)]
  show cubePoint (U.graph.edge (eE i) t).proj 1 ∈ _
  rw [cubePoint_one]
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

end Fits

namespace DiagramPath

variable (P : DiagramPath T)

/-- The stops of the arcs do not change along a path. -/
theorem curve_end_eq (s : ℝ) (i : Fin T.graph.numEdges) (b : Fin 2) :
    ((P.edge i).curve s ((b : ℕ) : ℝ)).1 =
      stopPoint T (P.square · s) (diagramStop T (i, b)) := by
  classical
  have hex : ∀ s, ∃ a, ((P.edge i).curve s ((b : ℕ) : ℝ)).1 = stopPoint T (P.square · s) a :=
    fun s => let ⟨U, hU⟩ := P.isDiagram s
      let ⟨a, ha, _⟩ := hU.exists_stop i b
      ⟨a, ha⟩
  choose f hf using hex
  have huniq : ∀ s a, ((P.edge i).curve s ((b : ℕ) : ℝ)).1 = stopPoint T (P.square · s) a →
      f s = a := fun s a ha => by
    obtain ⟨U, hU⟩ := P.isDiagram s
    exact hU.stopPoint_injective ((hf s).symm.trans ha)
  have hend : Continuous fun s => ((P.edge i).curve s ((b : ℕ) : ℝ)).1 :=
    ((P.edge i).continuous_curve.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ => ⟨trivial, arcEnd_mem_Icc b⟩).fst
  have hpt : ∀ a, Continuous fun s => stopPoint T (P.square · s) a := by
    rintro (p | y)
    · exact (P.continuous_square p.1).comp (continuous_id.prodMk continuous_const)
    · exact continuous_const
  have hcl : ∀ S : Set (DiagramStop T), IsClosed (f ⁻¹' S) := fun S => by
    rw [← biUnion_preimage_singleton f S]
    refine S.toFinite.isClosed_biUnion fun a _ => ?_
    rw [show f ⁻¹' {a} = {s | ((P.edge i).curve s ((b : ℕ) : ℝ)).1 =
      stopPoint T (P.square · s) a} from
        ext fun s => ⟨fun h => (show f s = a from h) ▸ hf s, huniq s a⟩]
    exact isClosed_eq hend (hpt a)
  have hloc : IsLocallyConstant f := fun S => by
    rw [← isClosed_compl_iff, ← preimage_compl]
    exact hcl _
  have h0 : f 0 = diagramStop T (i, b) := by
    refine huniq 0 _ ?_
    rw [P.edge_zero i _ (arcEnd_mem_Icc b)]
    refine (diagramStop_spec T (i, b)).1.trans ?_
    rcases diagramStop T (i, b) with p | y
    · exact (P.square_zero p.1 _ ((T.graph.label p.1).portPoint_mem p.2)).symm
    · rfl
  rw [hf s, ← h0, hloc.apply_eq_of_preconnectedSpace s 0]

/-- At each time the arcs leave their stops as they should. -/
lemma leavesAt (s : ℝ) (i : Fin T.graph.numEdges) (b : Fin 2) :
    LeavesAt T (P.square · s) ((P.edge i).curve s ((b : ℕ) : ℝ))
      ((if b = 1 then (-1 : ℝ) else 1) • (P.edge i).velocity s ((b : ℕ) : ℝ))
      (diagramStop T (i, b)) := by
  obtain ⟨U, hU⟩ := P.isDiagram s
  obtain ⟨a, ha, -, -, h⟩ := hU.exists_stop i b
  rw [← hU.stopPoint_injective (ha.symm.trans (P.curve_end_eq s i b))]
  rw [← (P.edge i).derivWithin_eq s (arcEnd_mem_Icc b)]
  exact h

/-- The frame of a square at its middle. -/
def middleFrame (c : Fin T.graph.numCoupons) (s : ℝ) : Point × Point :=
  (P.squareDeriv c s squareMiddle (1, 0), P.squareDeriv c s squareMiddle (0, 1))

/-- Paths of frames from flat ones to the frames of the squares, along the path at the times
`time`. -/
structure FramePaths (A : Type w) [TopologicalSpace A] (time : A → ℝ) where
  /-- The frames. -/
  frame : Fin T.graph.numCoupons → A → ℝ → Point × Point
  /-- Their derivatives. -/
  frameDeriv : Fin T.graph.numCoupons → A → ℝ → Point × Point
  hasDerivAt_frame : ∀ c a ρ, HasDerivAt (frame c a) (frameDeriv c a ρ) ρ
  continuous_frame : ∀ c, Continuous fun p : A × ℝ => frame c p.1 p.2
  continuous_frameDeriv : ∀ c, Continuous fun p : A × ℝ => frameDeriv c p.1 p.2
  independent_frame : ∀ c a, ∀ ρ ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![(frame c a ρ).1, (frame c a ρ).2]
  frame_one : ∀ c a, frame c a 1 = P.middleFrame c (time a)
  isFlat : ∀ c a, IsFlatFrame (frame c a 0)

variable {A : Type w} [TopologicalSpace A] {time : A → ℝ}

/-- The squares with their frames, moved to the origin. -/
def shellData (hτ : Continuous time) (F : P.FramePaths A time) (c : Fin T.graph.numCoupons) :
    ShellData A where
  square a q := P.square c (time a) (q + squareMiddle) - P.square c (time a) squareMiddle
  squareDeriv a q := P.squareDeriv c (time a) (q + squareMiddle)
  frame := F.frame c
  frameDeriv := F.frameDeriv c
  hasFDerivAt_square a q := by
    simpa using ((P.hasFDerivAt_square c (time a) (q + squareMiddle)).comp q
      ((hasFDerivAt_id q).add_const squareMiddle)).sub_const (P.square c (time a) squareMiddle)
  continuous_square :=
    ((P.continuous_square c).comp
      (f := fun p : A × (ℝ × ℝ) => (time p.1, p.2 + squareMiddle)) (by fun_prop)).sub
        ((P.continuous_square c).comp
          (f := fun p : A × (ℝ × ℝ) => (time p.1, squareMiddle)) (by fun_prop))
  continuous_squareDeriv := (P.continuous_squareDeriv c).comp
    (f := fun p : A × (ℝ × ℝ) => (time p.1, p.2 + squareMiddle)) (by fun_prop)
  square_zero a := by simp
  injOn_square a q hq q' hq' he := by
    obtain ⟨U, hU⟩ := P.isDiagram (time a)
    exact add_right_cancel (hU.square_injective (add_squareMiddle_mem hq)
      (add_squareMiddle_mem hq') (sub_left_injective he)).2
  injective_squareDeriv a q hq := by
    obtain ⟨U, hU⟩ := P.isDiagram (time a)
    exact hU.injective_squareDeriv (add_squareMiddle_mem hq) (P.hasFDerivAt_square c _ _)
  hasDerivAt_frame := F.hasDerivAt_frame c
  continuous_frame := F.continuous_frame c
  continuous_frameDeriv := F.continuous_frameDeriv c
  independent_frame := F.independent_frame c
  frame_one a := by rw [F.frame_one, middleFrame, zero_add]

lemma shellData_point (hτ : Continuous time) (F : P.FramePaths A time)
    (c : Fin T.graph.numCoupons) (a : A) (q : ℝ × ℝ) :
    P.square c (time a) squareMiddle + (P.shellData hτ F c).square a q =
      P.square c (time a) (q + squareMiddle) := by
  simp [shellData]

/-- The arcs leave their stops as in a family of ribbon graphs with coupons. -/
lemma startsAt (hτ : Continuous time) (F : P.FramePaths A time) (i : Fin T.graph.numEdges)
    (b : Fin 2) (f : TimedArc A)
    (hf : ∀ a, f.curve a 0 = (P.edge i).curve (time a) ((b : ℕ) : ℝ))
    (hv : ∀ a, f.velocity a 0 =
      (if b = 1 then (-1 : ℝ) else 1) • (P.edge i).velocity (time a) ((b : ℕ) : ℝ)) :
    StartsAt (K := diagramStrands T) (fun c a => P.square c (time a) squareMiddle)
      (P.shellData hτ F) (objectLevel X) (objectLevel Y) f (diagramStop T (i, b)) := by
  have h := fun a => P.leavesAt (time a) i b
  revert h
  rcases diagramStop T (i, b) with p | y <;> intro h a
  · obtain ⟨k, e, hk, he, hc, hw⟩ := h a _ (P.hasFDerivAt_square p.1 (time a) _)
    refine ⟨k, e, hk, he, ?_, ?_⟩
    · rw [hf, hc, P.shellData_point hτ F]
      show _ = (P.square p.1 (time a) _, P.squareDeriv p.1 (time a) _ (e, 0))
      rw [centredPlace_add_squareMiddle]
    · rw [hv, hw]
      show _ = P.squareDeriv p.1 (time a) _ _
      rw [centredPlace_add_squareMiddle]
      rfl
  · obtain ⟨hc, hw⟩ := h a
    refine ⟨?_, ?_⟩
    · rw [hf, hc, objectData_eq]
      rfl
    · rw [hv]
      exact hw

/-- The family of ribbon graphs with coupons of a path and paths of frames. -/
def couponGraph (hτ : Continuous time) (F : P.FramePaths A time) :
    CouponGraph A (diagramStrands T) where
  loop i a := P.loop i (time a)
  loopVelocity i a := P.loopVelocity i (time a)
  edge i := (P.edge i).comap time hτ
  centre c a := P.square c (time a) squareMiddle
  shell := P.shellData hτ F
  bottom := objectLevel X
  top := objectLevel Y
  continuous_loop i := (P.continuous_loop i).comp
    (f := fun p : A × ℝ => (time p.1, p.2)) (by fun_prop)
  continuous_loopVelocity i := (P.continuous_loopVelocity i).comp
    (f := fun p : A × ℝ => (time p.1, p.2)) (by fun_prop)
  hasDerivAt_loop i a t := P.hasDerivAt_loop i (time a) t
  periodic i a t := let ⟨_, hU⟩ := P.isDiagram (time a); hU.loop_periodic i t
  continuous_centre c := (P.continuous_square c).comp
    (f := fun a : A => (time a, squareMiddle)) (by fun_prop)
  isFlat c a := F.isFlat c a
  start_tail i := P.startsAt hτ F i 0 _ (fun a => by simp) fun a => by simp
  start_head i := P.startsAt hτ F i 1 _ (fun a => by simp) fun a => by simp
  independent_loop i a t := by
    obtain ⟨U, hU⟩ := P.isDiagram (time a)
    rw [← (P.hasDerivAt_loop i (time a) t).deriv]
    exact hU.independent_loop i t
  independent_edge i a t ht := by
    obtain ⟨U, hU⟩ := P.isDiagram (time a)
    show LinearIndependent ℝ ![(P.edge i).velocity (time a) t, ((P.edge i).curve (time a) t).2]
    rw [← (P.edge i).derivWithin_eq (time a) ht]
    exact hU.independent_edge i ht
  injOn a := let ⟨_, hU⟩ := P.isDiagram (time a); hU.injOn
  loop_notMem i a t c q hq := by
    obtain ⟨U, hU⟩ := P.isDiagram (time a)
    rw [P.shellData_point hτ F]
    exact hU.loop_ne_square i t c (add_squareMiddle_mem hq)
  edge_notMem i a t ht c q hq := by
    obtain ⟨U, hU⟩ := P.isDiagram (time a)
    rw [P.shellData_point hτ F]
    exact hU.edge_ne_square i ht c (add_squareMiddle_mem hq)
  disjoint_squares a c c' q hq q' hq' he := by
    obtain ⟨U, hU⟩ := P.isDiagram (time a)
    rw [P.shellData_point hτ F, P.shellData_point hτ F] at he
    exact (hU.square_injective (add_squareMiddle_mem hq) (add_squareMiddle_mem hq') he).1
  isLevel_bottom := isLevel_objectLevel X
  isLevel_top := isLevel_objectLevel Y
  loop_mem i a t := let ⟨_, hU⟩ := P.isDiagram (time a); hU.loop_height i t
  edge_mem i a t ht := let ⟨_, hU⟩ := P.isDiagram (time a); hU.edge_height i ht
  square_mem c a q hq := by
    obtain ⟨U, hU⟩ := P.isDiagram (time a)
    rw [P.shellData_point hτ F]
    exact hU.square_height c (add_squareMiddle_mem hq)

end DiagramPath

end Canon.Skein.RibbonLevel

end
