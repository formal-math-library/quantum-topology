import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ArcPieces
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawingBoxes
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurningFamily

/-!
# Families of curves that show drawings

At a time at which the squares of a family from a path of diagrams are flat with constant frames
and the diagram has a drawing, the curves continued by the legs show this drawing.

## Main statements

* `Canon.Skein.RibbonLevel.DiagramPath.FlatTime.curve_cases`: the points of the curves.
* `Canon.Skein.RibbonLevel.DiagramPath.shows_family`
* `Canon.Skein.RibbonLevel.TurningFamily.shows_start`,
  `Canon.Skein.RibbonLevel.TurningFamily.shows_straight`: the ends of a turning family.
-/

noncomputable section

open CategoryTheory Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonLevel

universe u v w

open RibbonTangle (Space)
open RibbonGraphCategory (cubePoint)
open CouponGraph (legArg legRateVec legSense)
open Strands.Family (couponBox flatCoupon_mem_couponBox)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane} {T : SkeinDiagram X Y}

/-- The data of a flat time of a family from a path. -/
structure DiagramPath.FlatTime (P : DiagramPath T) {A : Type w} [TopologicalSpace A] {time : A → ℝ}
    (F : P.FramePaths A time) (a : A) where
  /-- The corners. -/
  corner : Fin T.graph.numCoupons → Point
  /-- The widths. -/
  width : Fin T.graph.numCoupons → ℝ
  /-- The heights. -/
  height : Fin T.graph.numCoupons → ℝ
  isFlatSquare : ∀ c, IsFlatSquare (P.square c (time a)) (corner c) (width c) (height c)
  frame_eq : ∀ c ρ, F.frame c a ρ = flatFrame (width c) (height c)

namespace DiagramPath

variable {P : DiagramPath T} {A : Type w} [TopologicalSpace A] {time : A → ℝ}
  {hτ : Continuous time} {F : P.FramePaths A time} {a : A} (D : P.FlatTime F a)

namespace FlatTime

include D

lemma square_eq (c : Fin T.graph.numCoupons) {q : ℝ × ℝ} (hq : q ∈ centredSquare) :
    (P.shellData hτ F c).square a q = !₂[D.width c * q.1, D.height c * q.2, 0] := by
  have hm : squareMiddle ∈ Icc (0 : ℝ × ℝ) 1 := by
    simpa using add_squareMiddle_mem (CouponGraph.zero_mem_centredSquare)
  show P.square c (time a) (q + squareMiddle) - P.square c (time a) squareMiddle = _
  rw [(D.isFlatSquare c).2.2 _ (add_squareMiddle_mem hq), (D.isFlatSquare c).2.2 _ hm]
  ext i; fin_cases i <;> simp [flatCoupon, squareMiddle] <;> ring

lemma map_eq (c : Fin T.graph.numCoupons) (δ ε : ℝ) {q : ℝ × ℝ} (hq : q ∈ centredSquare) :
    (P.shellData hτ F c).map δ ε a q = (P.shellData hτ F c).square a q := by
  have hfm : ∀ ρ, frameMap ((P.shellData hτ F c).frame a ρ) q =
      !₂[D.width c * q.1, D.height c * q.2, 0] := fun ρ => by
    show frameMap (F.frame c a ρ) q = _
    rw [D.frame_eq]
    ext i; fin_cases i <;> simp [frameMap, flatFrame, mul_comm]
  rw [ShellData.map, ShellData.rest, hfm, hfm, D.square_eq c hq, sub_self, smul_zero, add_zero]

lemma mapDeriv_eq (c : Fin T.graph.numCoupons) (δ ε : ℝ) {q : ℝ × ℝ} (hq : q ∈ centredSquare)
    (v : ℝ × ℝ) : (P.shellData hτ F c).mapDeriv δ ε a q v =
      !₂[D.width c * v.1, D.height c * v.2, 0] := by
  have hfm : ∀ ρ w, frameMap ((P.shellData hτ F c).frame a ρ) w =
      !₂[D.width c * w.1, D.height c * w.2, 0] := fun ρ w => by
    show frameMap (F.frame c a ρ) w = _
    rw [D.frame_eq]
    ext i; fin_cases i <;> simp [frameMap, flatFrame, mul_comm]
  have hd : ∀ ρ, (P.shellData hτ F c).frameDeriv a ρ = 0 := fun ρ =>
    ((P.shellData hτ F c).hasDerivAt_frame a ρ).unique
      ((hasDerivAt_const ρ (flatFrame (D.width c) (D.height c))).congr_of_eventuallyEq
        (Eventually.of_forall (D.frame_eq c)))
  have hD : (P.shellData hτ F c).squareDeriv a q v = !₂[D.width c * v.1, D.height c * v.2, 0] :=
    (D.isFlatSquare c).deriv (add_squareMiddle_mem hq) (P.hasFDerivAt_square c _ _) v
  rw [ShellData.mapDeriv, ShellData.rest, hfm, hfm, hfm, hd, hD, D.square_eq c hq]
  simp [frameMap]

lemma legPoint_eq (S : (P.couponGraph hτ F).Shelling)
    (p : Σ c, (T.graph.label c).Port) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    S.legPoint p a σ = flatCoupon (D.corner p.1) (D.width p.1) (D.height p.1)
      (legArg (K := diagramStrands T) p σ + squareMiddle) := by
  have hmem : legArg (K := diagramStrands T) p σ ∈ centredSquare :=
    (CouponGraph.Shelling.legArg_mem (K := diagramStrands T) p hσ).1
  show P.square p.1 (time a) squareMiddle + (P.shellData hτ F p.1).map _ _ a
    (legArg (K := diagramStrands T) p σ) = _
  rw [D.map_eq p.1 _ _ hmem, P.shellData_point hτ F,
    (D.isFlatSquare p.1).2.2 _ (add_squareMiddle_mem hmem)]

variable {U : SkeinDiagram X Y}
  (hfit : Fits T U (P.loop · (time a)) (fun i => (P.edge i).curve (time a)) (P.square · (time a)))

include hfit

/-- The flat squares are the coupons of the picture of the diagram that fits the time. -/
lemma coupon_mem_picture (c : Fin T.graph.numCoupons) :
    ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon (D.corner c) (D.width c) (D.height c) p),
      T.graph.label c) ∈ (U.picture.map cubePoint : SpacePicture V (CouponColour V)).coupons := by
  obtain ⟨eL, eE, eC, h1, h2, h3, h4, h5, h6⟩ := id hfit
  rw [← ofGraph_cubeTangle U]
  exact ⟨eC c, Prod.ext (funext fun p => (h6 c p p.2).trans ((D.isFlatSquare c).2.2 p p.2))
    (h3 c)⟩

variable {l l' : List (TangleEnd V)} {d : SlicedTangle V (CouponColour V) l l'}
  (hd : IsDrawing (U.picture.map cubePoint) d)

include hd

/-- The boxes over the flat squares do not meet. -/
lemma eq_of_mem_couponBox {c c' : Fin T.graph.numCoupons} {z : Point}
    (hz : z ∈ couponBox (D.corner c) (D.width c) (D.height c))
    (hz' : z ∈ couponBox (D.corner c') (D.width c') (D.height c')) : c = c' := by
  have hm : squareMiddle ∈ Icc (0 : ℝ × ℝ) 1 := by
    simpa using add_squareMiddle_mem (CouponGraph.zero_mem_centredSquare)
  obtain ⟨e1, e2, e3⟩ := coupon_eq_of_mem_couponBox hd.2.1 (fun z hz => (hd.1 z hz).2.1)
    (D.isFlatSquare c).1 (D.isFlatSquare c).2.1 (D.isFlatSquare c').1 (D.isFlatSquare c').2.1
    (D.coupon_mem_picture hfit c) (D.coupon_mem_picture hfit c') hz hz'
  refine (hfit.square_injective hm hm ?_).1
  rw [(D.isFlatSquare c).2.2 _ hm, (D.isFlatSquare c').2.2 _ hm, e1, e2, e3]

omit hfit hd in
/-- The legs lie in the boxes. -/
lemma legPoint_mem_couponBox (S : (P.couponGraph hτ F).Shelling)
    (p : Σ c, (T.graph.label c).Port) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    S.legPoint p a σ ∈ couponBox (D.corner p.1) (D.width p.1) (D.height p.1) := by
  rw [D.legPoint_eq S p hσ]
  exact flatCoupon_mem_couponBox (D.isFlatSquare p.1).1 (D.isFlatSquare p.1).2.1
    (add_squareMiddle_mem (CouponGraph.Shelling.legArg_mem (K := diagramStrands T) p hσ).1)

end FlatTime

variable (hτ) in
/-- A point of a curve at a flat time is on a leg, where the framing is horizontal, or a point of
the picture outside all boxes. -/
theorem FlatTime.curve_cases (S : (P.couponGraph hτ F).Shelling) {g : ℝ → A} (hg : Continuous g)
    {s : ℝ} (D : P.FlatTime F (g s)) {U : SkeinDiagram X Y}
    (hfit : Fits T U (P.loop · (time (g s))) (fun i => (P.edge i).curve (time (g s)))
      (P.square · (time (g s))))
    {l l' : List (TangleEnd V)} {d : SlicedTangle V (CouponColour V) l l'}
    (hd : IsDrawing (U.picture.map cubePoint) d) (q : Fin T.graph.numLoops ⊕ Fin T.graph.numEdges)
    {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let Pic : SpacePicture V (CouponColour V) := U.picture.map cubePoint
    (∃ p : Σ c, (T.graph.label c).Port, ∃ σ ∈ Icc (0 : ℝ) 1,
      ((S.family g hg).curve q s t).1 = S.legPoint p (g s) σ ∧
      (((S.family g hg).curve q s t).2 1 = 0 ∧ ((S.family g hg).curve q s t).2 2 = 0) ∧
      0 < ((S.family g hg).curve q s t).2 0 * frameSign ((T.graph.label p.1).portEnd p.2) ∧
      (S.family g hg).velocity q s t 1 * frameSign ((T.graph.label p.1).portEnd p.2) < 0 ∧
      Sum.elim T.graph.loopColour T.graph.edgeColour q =
        ((T.graph.label p.1).portEnd p.2).1) ∨
    ∃ b ∈ Pic.ribbons, b.framed.proj = ((S.family g hg).curve q s t).1 ∧
      (b.framed.2 : Space) = ((S.family g hg).curve q s t).2 ∧
      b.colour = Sum.elim T.graph.loopColour T.graph.edgeColour q ∧
      (∃ k : ℝ, 0 < k ∧ ∀ j, (S.family g hg).velocity q s t j = k * coord j b.direction) ∧
      ∀ c, ((S.family g hg).curve q s t).1 ∉
        couponBox (D.corner c) (D.width c) (D.height c) := by
  classical
  intro Pic
  have hG : RibbonPicture.ofGraph (cubeTangle U) = Pic := ofGraph_cubeTangle U
  have hw : IsWordPicture Pic d.slices l (-1) 1 := hd.2.1
  have hbox : ∀ z ∈ Pic.points, |z 1| ≤ 1 := fun z hz => (hd.1 z hz).2.1
  obtain ⟨eL, eE, eC, h1, h2, h3, h4, h5, h6⟩ := id hfit
  set τ := time (g s) with hτdef
  have hcoupon := D.coupon_mem_picture hfit
  -- a point of the graph of the diagram
  have hpoint : ∀ (e : U.graph.Strand) (u : ℝ), u ∈ U.graph.domain e →
      ∃ b ∈ Pic.ribbons, b.framed.proj = (cubeTangle U).curve e u ∧
        (b.framed.2 : Space) = ((cubeTangle U).band e u).2 ∧
        b.colour = U.graph.strandColour e ∧
        ∀ j, coord j b.direction = ((cubeTangle U).velocity e u : Space) j := by
    intro e u hu
    refine ⟨((cubeTangle U).band e u, ⟨(cubeTangle U).curve e u, (cubeTangle U).velocity e u⟩,
      (cubeTangle U).strandColour e), ?_, rfl, rfl, rfl, fun j => rfl⟩
    rw [← hG]
    exact ⟨e, u, hu, 1, one_pos, by rw [one_smul (M := ℝ) (b := (cubeTangle U).velocity e u)]⟩
  have outside : ∀ (x : Point), x ∈ Pic.ribbonSet →
      (∀ (c : Fin T.graph.numCoupons) (p : (T.graph.label c).Port),
        x ≠ stopPoint T (P.square · τ) (.inl ⟨c, p⟩)) →
      ∀ c, x ∉ couponBox (D.corner c) (D.width c) (D.height c) := by
    intro x hx hne c hc
    obtain ⟨p, hp⟩ := exists_port_of_mem_couponBox hw hbox (D.isFlatSquare c).1
      (D.isFlatSquare c).2.1 (hcoupon c) hc hx
    exact hne c p (hp.trans ((D.isFlatSquare c).2.2 _ ((T.graph.label c).portPoint_mem p)).symm)
  rcases q with i | i
  · right
    obtain ⟨b, hb, hproj, hfr, hcol, hdir⟩ := hpoint (.inl (eL i)) t (mem_univ t)
    have hc : (P.loop i τ t).1 = (cubeTangle U).curve (.inl (eL i)) t :=
      (congrArg Prod.fst (h4 i t)).symm
    refine ⟨b, hb, hproj.trans hc.symm, hfr.trans (congrArg Prod.snd (h4 i t)), hcol.trans (h1 i),
      ⟨1, one_pos, fun j => ?_⟩, ?_⟩
    · rw [one_mul, hdir j, CouponGraph.Shelling.family_velocity_loop]
      refine congrArg (fun v : Space => v j) ?_
      show P.loopVelocity i τ t =
        (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => ((cubeTangle U).loop (eL i) u).proj) univ t
          (1 : ℝ) : Space)
      rw [mfderivWithin_eq_fderivWithin, fderivWithin_univ]
      refine (P.hasDerivAt_loop i τ t).deriv.symm.trans
        (Eq.trans ?_ (fderiv_apply_one_eq_deriv (𝕜 := ℝ)
          (f := fun v => ((cubeTangle U).loop (eL i) v).proj)).symm)
      exact congrArg (fun f => deriv f t)
        (funext fun u => (congrArg Prod.fst (h4 i u)).symm)
    · exact outside _ ⟨b, hb, hproj.trans hc.symm⟩ fun c p h =>
        hfit.loop_ne_square i t c ((T.graph.label c).portPoint_mem p) h
  rcases S.fullArc_pieces i (g s) ht with ⟨p, hp, σ, hσ, e, r, he, hr, hx, hv⟩ |
    ⟨u, hu, hu0, hu1, hc, k, hk, hv⟩
  · refine Or.inl ⟨p, σ, hσ, congrArg Prod.fst hx, ?_, ?_, ?_, ?_⟩
    all_goals
      have hmem : legArg (K := diagramStrands T) p σ ∈ centredSquare :=
        (CouponGraph.Shelling.legArg_mem (K := diagramStrands T) p hσ).1
    · rw [show ((S.family g hg).curve (.inr i) s t).2 = _ from congrArg Prod.snd hx]
      show (P.shellData hτ F p.1).mapDeriv _ _ _ _ _ 1 = 0 ∧
        (P.shellData hτ F p.1).mapDeriv _ _ _ _ _ 2 = 0
      rw [D.mapDeriv_eq p.1 _ _ hmem]
      simp
    · rw [show ((S.family g hg).curve (.inr i) s t).2 = _ from congrArg Prod.snd hx]
      show 0 < (P.shellData hτ F p.1).mapDeriv _ _ _ _ _ 0 * _
      rw [D.mapDeriv_eq p.1 _ _ hmem]
      simp only [Matrix.cons_val_zero]
      rw [mul_assoc]
      exact mul_pos (D.isFlatSquare p.1).1 he
    · rw [S.family_velocity_edge hg s i ht, hv]
      show (r • (P.shellData hτ F p.1).mapDeriv _ _ _ _ _ : Point) 1 * _ < 0
      rw [D.mapDeriv_eq p.1 _ _ hmem]
      have hkey := CouponGraph.legSense_eq (K := diagramStrands T) p
      have hsq := frameSign_sq ((T.graph.label p.1).portEnd p.2)
      have hls : legSense (K := diagramStrands T) p * legSense (K := diagramStrands T) p = 1 := by
        unfold CouponGraph.legSense; split_ifs <;> norm_num
      show r * (D.height p.1 * (centredPlace (T.graph.label p.1) p.2).2) *
        frameSign ((T.graph.label p.1).portEnd p.2) < 0
      have e1 : r * (D.height p.1 * (centredPlace (T.graph.label p.1) p.2).2) *
          frameSign ((T.graph.label p.1).portEnd p.2) =
          -((r * legSense (K := diagramStrands T) p) * D.height p.1 / 2) := by
        calc _ = (r * legSense (K := diagramStrands T) p) * D.height p.1 *
              (legSense (K := diagramStrands T) p * (centredPlace (T.graph.label p.1) p.2).2) *
              frameSign ((T.graph.label p.1).portEnd p.2) := by
              rw [show r * legSense (K := diagramStrands T) p * D.height p.1 *
                (legSense (K := diagramStrands T) p * (centredPlace (T.graph.label p.1) p.2).2) =
                (legSense (K := diagramStrands T) p * legSense (K := diagramStrands T) p) *
                  (r * D.height p.1 * (centredPlace (T.graph.label p.1) p.2).2) by ring, hls]
              ring
          _ = -((r * legSense (K := diagramStrands T) p) * D.height p.1 *
              (frameSign ((T.graph.label p.1).portEnd p.2) *
                frameSign ((T.graph.label p.1).portEnd p.2)) / 2) := by rw [hkey]; ring
          _ = _ := by rw [hsq, mul_one]
      rw [e1]
      linarith [mul_pos hr (D.isFlatSquare p.1).2.1]
    · rcases hp with hp | hp
      · exact ((diagramStrands T).colour_tail i).trans (by rw [← hp]; rfl)
      · exact ((diagramStrands T).colour_head i).trans (by rw [← hp]; rfl)
  · right
    obtain ⟨b, hb, hproj, hfr, hcol, hdir⟩ := hpoint (.inr (eE i)) u hu
    have hce : ((S.family g hg).curve (.inr i) s t).1 = (cubeTangle U).curve (.inr (eE i)) u :=
      (congrArg Prod.fst hc).trans (congrArg Prod.fst (h5 i u hu)).symm
    refine ⟨b, hb, hproj.trans hce.symm,
      hfr.trans ((congrArg Prod.snd (h5 i u hu)).trans (congrArg Prod.snd hc).symm),
      hcol.trans (h2 i), ⟨k, hk, fun j => ?_⟩, ?_⟩
    · rw [hdir j, S.family_velocity_edge hg s i ht, hv]
      show k * (P.edge i).velocity τ u j = _
      refine congrArg (fun v : Space => k * v j) ?_
      show (P.edge i).velocity τ u =
        (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun v => ((cubeTangle U).edge (eE i) v).proj) (Icc 0 1) u
          (1 : ℝ) : Space)
      rw [mfderivWithin_eq_fderivWithin]
      refine ((P.edge i).derivWithin_eq τ hu).symm.trans
        (Eq.trans ?_ (fderivWithin_derivWithin (𝕜 := ℝ)
          (f := fun v => ((cubeTangle U).edge (eE i) v).proj)).symm)
      exact derivWithin_congr (fun v hv => (congrArg Prod.fst (h5 i v hv)).symm)
        (congrArg Prod.fst (h5 i u hu)).symm
    · refine outside _ ⟨b, hb, hproj.trans hce.symm⟩ fun c p h => ?_
      rw [show ((S.family g hg).curve (.inr i) s t).1 = ((P.edge i).curve τ u).1 from
        congrArg Prod.fst hc] at h
      have key : ∀ bb : Fin 2, u = ((bb : ℕ) : ℝ) →
          Sum.inl ⟨c, p⟩ = diagramStop T (i, bb) := fun bb e => by
        subst e
        exact hfit.stopPoint_injective (h.symm.trans (P.curve_end_eq τ i bb))
      rcases hu.1.eq_or_lt with e | hlt
      · exact hu0 ⟨c, p⟩ (key 0 (by simp [← e])) e.symm
      rcases hu.2.eq_or_lt with e | hlt'
      · exact hu1 ⟨c, p⟩ (key 1 (by simp [e])) e
      exact hfit.edge_ne_square i ⟨hlt, hlt'⟩ c ((T.graph.label c).portPoint_mem p) h

variable (hτ) in
/-- Where the squares are flat with constant frames the family shows the drawing. -/
theorem shows_family (S : (P.couponGraph hτ F).Shelling) {g : ℝ → A} (hg : Continuous g) {s : ℝ}
    (D : P.FlatTime F (g s)) {U : SkeinDiagram X Y}
    (hfit : Fits T U (P.loop · (time (g s))) (fun i => (P.edge i).curve (time (g s)))
      (P.square · (time (g s))))
    {l l' : List (TangleEnd V)} {d : SlicedTangle V (CouponColour V) l l'}
    (hd : IsDrawing (U.picture.map cubePoint) d) :
    (S.family g hg).Shows s (U.picture.map cubePoint) := by
  classical
  set Pic : SpacePicture V (CouponColour V) := U.picture.map cubePoint with hPic
  have hG : RibbonPicture.ofGraph (cubeTangle U) = Pic := ofGraph_cubeTangle U
  have hw : IsWordPicture Pic d.slices l (-1) 1 := hd.2.1
  have hbox : ∀ z ∈ Pic.points, |z 1| ≤ 1 := fun z hz => (hd.1 z hz).2.1
  obtain ⟨eL, eE, eC, h1, h2, h3, h4, h5, h6⟩ := id hfit
  set τ := time (g s) with hτdef
  have hm : squareMiddle ∈ Icc (0 : ℝ × ℝ) 1 := by
    simpa using add_squareMiddle_mem (CouponGraph.zero_mem_centredSquare)
  have hcoupon := D.coupon_mem_picture hfit
  have hbox_inj : ∀ c c' z, z ∈ couponBox (D.corner c) (D.width c) (D.height c) →
      z ∈ couponBox (D.corner c') (D.width c') (D.height c') → c = c' := fun c c' z =>
    D.eq_of_mem_couponBox hfit hd
  have hleg_box : ∀ (p : Σ c, (T.graph.label c).Port), ∀ σ ∈ Icc (0 : ℝ) 1,
      S.legPoint p (g s) σ ∈ couponBox (D.corner p.1) (D.width p.1) (D.height p.1) :=
    fun p σ hσ => D.legPoint_mem_couponBox S p hσ
  have hcases := fun q t (ht : t ∈ Icc (0 : ℝ) 1) => FlatTime.curve_cases hτ S hg D hfit hd q ht
  have hsense : ∀ {p : Σ c, (T.graph.label c).Port} {v : ℝ},
      v * frameSign ((T.graph.label p.1).portEnd p.2) < 0 →
      bif ((T.graph.label p.1).portEnd p.2).2 then 0 < v else v < 0 := by
    intro p v hv
    unfold frameSign at hv
    cases h : ((T.graph.label p.1).portEnd p.2).2 <;> simp [h] at hv ⊢ <;> linarith
  refine ⟨fun q t ht => ?_, D.corner, D.width, D.height, ?_, fun c => ⟨(D.isFlatSquare c).1,
    (D.isFlatSquare c).2.1⟩, fun c => (D.isFlatSquare c).2.2 _ hm, fun c => ?_,
    fun q t ht hout => ?_, fun z hz hout => ?_⟩
  · rcases hcases q t ht with ⟨p, σ, -, -, ⟨hy, -⟩, hx, hv, -⟩ |
      ⟨b, hb, hproj, hfr, -, ⟨k, hk, hv⟩, -⟩
    · rw [hy, mul_zero, zero_sub, neg_pos]
      have := frameSign_sq ((T.graph.label p.1).portEnd p.2)
      calc (S.family g hg).velocity q s t 1 * ((S.family g hg).curve q s t).2 0
          = ((S.family g hg).velocity q s t 1 * frameSign ((T.graph.label p.1).portEnd p.2)) *
            (((S.family g hg).curve q s t).2 0 *
              frameSign ((T.graph.label p.1).portEnd p.2)) := by
            linear_combination (-(S.family g hg).velocity q s t 1 *
              ((S.family g hg).curve q s t).2 0) * this
        _ < 0 := mul_neg_of_neg_of_pos hv hx
    · obtain ⟨-, hfl⟩ := isFramedLeft_of_isWordPicture hw b hb
        (abs_le.1 (hbox _ (.inl ⟨b, hb, rfl⟩)))
      have e : ∀ j, coord j b.framed = ((S.family g hg).curve q s t).2 j := fun j =>
        congrArg (fun v : Space => v j) hfr
      rw [e, e] at hfl
      rw [hv, hv]
      nlinarith
  · rw [← hG]
    refine Eq.trans ?_ (eC.symm.surjective.range_comp _)
    refine congrArg range (funext fun c' => ?_)
    obtain ⟨c, rfl⟩ := eC.surjective c'
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact Prod.ext (funext fun p => (h6 c p p.2).trans ((D.isFlatSquare c).2.2 p p.2)) (h3 c)
  · -- the legs of the coupon `c`
    obtain ⟨hr, hh, -⟩ := D.isFlatSquare c
    let side : (T.graph.label c).Port → ℝ := fun p => (centredPlace (T.graph.label c) p).2
    let σf : (T.graph.label c).Port → ℝ → ℝ := fun p y =>
      ((y - D.corner c 1) / D.height c - 1 / 2) / side p
    let L : (T.graph.label c).Port → ℝ → Point := fun p y =>
      flatCoupon (D.corner c) (D.width c) (D.height c)
        (legArg (K := diagramStrands T) ⟨c, p⟩ (σf p y) + squareMiddle)
    have hside : ∀ p, side p ≠ 0 := fun p => by
      show (if p.isRight then (1 : ℝ) / 2 else -1 / 2) ≠ 0
      split_ifs <;> norm_num
    have hLy : ∀ p y, L p y 1 = y := fun p y => by
      have : σf p y * side p = (y - D.corner c 1) / D.height c - 1 / 2 :=
        div_mul_cancel₀ _ (hside p)
      show flatCoupon _ _ _ (_ + squareMiddle) 1 = y
      simp only [flatCoupon, CouponGraph.legArg, squareMiddle, Prod.mk_add_mk]
      simp
      rw [show σf p y * (centredPlace (T.graph.label c) p).2 = σf p y * side p from rfl, this]
      field_simp
      ring
    have hσmem : ∀ p, ∀ y ∈ Icc (Sum.elim (fun _ => D.corner c 1)
        (fun _ => D.corner c 1 + D.height c / 2) p)
        (Sum.elim (fun _ => D.corner c 1 + D.height c / 2)
        (fun _ => D.corner c 1 + D.height c) p), σf p y ∈ Icc (0 : ℝ) 1 := by
      rintro (j | j) y ⟨hy1, hy2⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr] at hy1 hy2 <;>
        simp only [σf, side, centredPlace, Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true,
          if_false, if_true]
      · constructor
        · rw [le_div_iff_of_neg (by norm_num), zero_mul, sub_nonpos, div_le_iff₀ hh]; linarith
        · rw [div_le_iff_of_neg (by norm_num), le_sub_iff_add_le, le_div_iff₀ hh]; linarith
      · constructor
        · refine div_nonneg ?_ (by norm_num)
          rw [sub_nonneg, le_div_iff₀ hh]; linarith
        · rw [div_le_one (by norm_num), sub_le_iff_le_add, div_le_iff₀ hh]; linarith
    have hLσ : ∀ p, ∀ y, σf p y ∈ Icc (0 : ℝ) 1 →
        L p y = S.legPoint ⟨c, p⟩ (g s) (σf p y) := fun p y hy =>
      (D.legPoint_eq S ⟨c, p⟩ hy).symm
    have hback : ∀ p, ∀ σ ∈ Icc (0 : ℝ) 1,
        ∃ y ∈ Icc (Sum.elim (fun _ => D.corner c 1)
          (fun _ => D.corner c 1 + D.height c / 2) p) (Sum.elim
          (fun _ => D.corner c 1 + D.height c / 2) (fun _ => D.corner c 1 + D.height c) p),
          σf p y = σ := by
      intro p σ hσ
      refine ⟨D.corner c 1 + D.height c * (σ * side p + 1 / 2), ?_, ?_⟩
      · rcases p with j | j <;> simp [side, centredPlace] <;> constructor <;>
          nlinarith [hσ.1, hσ.2]
      · simp only [σf]
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne', add_sub_cancel_right,
          mul_div_cancel_right₀ _ (hside p)]
    have hend : ∀ p, σf p (Sum.elim (fun _ => D.corner c 1)
        (fun _ => D.corner c 1 + D.height c) p) = 1 := by
      rintro (j | j) <;> simp [σf, side, centredPlace, hh.ne'] <;> norm_num
    have hinc : ∀ p, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ q, ∀ σ ∈ Icc (0 : ℝ) 1, σ ≠ 0 →
        ((S.family g hg).curve q s t').1 = S.legPoint ⟨c, p⟩ (g s) σ →
        Sum.elim T.graph.loopColour T.graph.edgeColour q = ((T.graph.label c).portEnd p).1 ∧
          bif ((T.graph.label c).portEnd p).2 then 0 < (S.family g hg).velocity q s t' 1
            else (S.family g hg).velocity q s t' 1 < 0 := by
      intro p t' ht' q σ hσ hσ0 he
      rcases hcases q t' ht' with ⟨p', σ', hσ', hpos, -, -, hv, hcol⟩ | ⟨b, -, -, -, -, -, hnot⟩
      · rcases S.legPoint_inj ⟨c, p⟩ p' (g s) hσ hσ' (he.symm.trans hpos) with ⟨rfl, -⟩ | ⟨-, h0, -⟩
        · exact ⟨hcol, hsense hv⟩
        · exact absurd h0 hσ0
      · exact absurd (hleg_box ⟨c, p⟩ σ hσ) (fun hb => hnot c (he ▸ hb))
    refine ⟨L, ⟨fun p => ?_, fun p y _ => hLy p y, fun q t ht hb => ?_, fun p y hy => ?_,
      fun p y hy q t ht he => ?_⟩, fun p => ?_, fun p => ?_, fun p q t ht he => ?_,
      fun i j hij y hy => ?_, fun i j hij y hy => ?_⟩
    · refine Continuous.continuousOn ?_
      simp only [L, σf, CouponGraph.legArg, flatCoupon]
      fun_prop
    · rcases hcases q t ht with ⟨p', σ, hσ, hpos, -⟩ | ⟨b, -, -, -, -, -, hnot⟩
      · obtain ⟨c', p'⟩ := p'
        obtain rfl : c' = c := hbox_inj _ _ _ (hpos ▸ hleg_box ⟨c', p'⟩ σ hσ) hb
        obtain ⟨y, hy, hy'⟩ := hback p' σ hσ
        exact ⟨p', y, hy, by rw [hLσ p' y (hy'.symm ▸ hσ), hy', hpos]⟩
      · exact absurd hb (hnot c)
    · have hσ := hσmem p y hy
      refine ⟨by rw [hLσ p y hσ]; exact hleg_box ⟨c, p⟩ _ hσ, ?_⟩
      obtain ⟨i, -, t, ht, he⟩ := S.exists_fullArc_eq_legPoint ⟨c, p⟩ (g s) hσ
      exact ⟨.inr i, t, ht, (he.trans (hLσ p y hσ).symm)⟩
    · have hσ := hσmem p y (Ioo_subset_Icc_self hy)
      refine hinc p t ht q (σf p y) hσ (fun h0 => ?_) (he.trans (hLσ p y hσ))
      have hmid : (y - D.corner c 1) / D.height c - 1 / 2 = 0 :=
        ((div_eq_zero_iff.1 h0).resolve_right (hside p))
      rw [sub_eq_zero, div_eq_iff hh.ne'] at hmid
      rcases p with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at hy <;>
        linarith [hy.1, hy.2]
    · have : σf p (D.corner c 1 + D.height c / 2) = 0 := by
        simp only [σf, add_sub_cancel_left]
        rw [show D.height c / 2 / D.height c = 1 / 2 by field_simp, sub_self, zero_div]
      simp [L, this, CouponGraph.legArg, squareMiddle]
    · simp only [L, hend]
      congr 1
      rw [← centredPlace_add_squareMiddle (T.graph.label c) p]
      congr 1
      simp [CouponGraph.legArg]
      norm_num
    · refine hinc p t ht q 1 (right_mem_Icc.2 zero_le_one) one_ne_zero (he.trans ?_)
      rw [D.legPoint_eq S ⟨c, p⟩ (right_mem_Icc.2 zero_le_one),
        ← centredPlace_add_squareMiddle (T.graph.label c) p]
      congr 2
      simp [CouponGraph.legArg]
      norm_num
    · have hσ := hσmem (.inl i) y ⟨hy.1, hy.2.le⟩
      have hσe : σf (.inl j) y = σf (.inl i) y := rfl
      have hσp : 0 < σf (.inl i) y * (2 - σf (.inl i) y) := by
        refine mul_pos (hσ.1.lt_of_ne' fun h0 => ?_) (by linarith [hσ.2])
        have hmid : (y - D.corner c 1) / D.height c - 1 / 2 = 0 :=
          ((div_eq_zero_iff.1 h0).resolve_right (hside _))
        rw [sub_eq_zero, div_eq_iff hh.ne'] at hmid
        linarith [hy.2]
      have hlt : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
      simp only [L, hσe, CouponGraph.legArg, flatCoupon, squareMiddle, Prod.mk_add_mk,
        centredPlace, CouponLabel.portPoint, Sum.elim_inl]
      simp
      gcongr
    · have hσ := hσmem (.inr i) y ⟨hy.1.le, hy.2⟩
      have hσe : σf (.inr j) y = σf (.inr i) y := rfl
      have hσp : 0 < σf (.inr i) y * (2 - σf (.inr i) y) := by
        refine mul_pos (hσ.1.lt_of_ne' fun h0 => ?_) (by linarith [hσ.2])
        have hmid : (y - D.corner c 1) / D.height c - 1 / 2 = 0 :=
          ((div_eq_zero_iff.1 h0).resolve_right (hside _))
        rw [sub_eq_zero, div_eq_iff hh.ne'] at hmid
        linarith [hy.1]
      have hlt : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
      simp only [L, hσe, CouponGraph.legArg, flatCoupon, squareMiddle, Prod.mk_add_mk,
        centredPlace, CouponLabel.portPoint, Sum.elim_inr]
      simp
      gcongr
  · rcases hcases q t ht with ⟨p, σ, hσ, hpos, -⟩ | ⟨b, hb, hproj, -, hcol, ⟨k, hk, hv⟩, -⟩
    · exact absurd (hpos ▸ hleg_box p σ hσ) (hout p.1)
    · exact ⟨b, hb, hproj, hcol, by rw [hv]; exact (mul_pos_iff_of_pos_left hk).symm,
        by rw [hv]; exact ⟨fun h => mul_neg_of_pos_of_neg hk h, fun h => by nlinarith⟩⟩
  · obtain ⟨b, hb, rfl⟩ := hz
    rw [← hG] at hb
    obtain ⟨e, u, hu, r, -, rfl⟩ := hb
    rcases e with i' | i'
    · obtain ⟨i, rfl⟩ := eL.surjective i'
      refine ⟨.inl i, Int.fract u, ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, ?_⟩
      have hper : Function.Periodic (P.loop i τ) 1 := fun t => hfit.loop_periodic i t
      have e1 : P.loop i τ (Int.fract u) = P.loop i τ u := by
        rw [← Int.self_sub_floor]
        simpa only [mul_one] using hper.sub_int_mul_eq (x := u) ⌊u⌋
      show (P.loop i τ (Int.fract u)).1 = _
      rw [e1]
      exact congrArg Prod.fst (h4 i u).symm
    · obtain ⟨i, rfl⟩ := eE.surjective i'
      obtain ⟨t, ht, he⟩ := S.exists_fullArc_eq_edge i (g s) hu
      exact ⟨.inr i, t, ht, (congrArg Prod.fst he).trans (congrArg Prod.fst (h5 i u hu)).symm⟩

end DiagramPath

namespace TurningFamily

variable {T' : SkeinDiagram X Y} (F : TurningFamily T T') (S : F.graph.Shelling)
  {g : ℝ → TurningTime} (hg : Continuous g) {s : ℝ} {l l' : List (TangleEnd V)}

/-- At its beginning a turning family shows the first drawing. -/
theorem shows_start (hs : g s = .inl 0) {d : SlicedTangle V (CouponColour V) l l'}
    (hd : IsDrawing (T.picture.map cubePoint) d) :
    (S.family g hg).Shows s (T.picture.map cubePoint) := by
  have h0 : turningPathTime (g s) = 0 := by simp [hs, turningPathTime]
  refine DiagramPath.shows_family continuous_turningPathTime S hg
    ⟨F.startCorner, F.startWidth, F.startHeight,
      fun c => by rw [h0]; exact F.isFlatSquare_start c,
      fun c ρ => by rw [hs]; exact F.frame_start c ρ⟩ ?_ hd
  rw [h0]
  exact fits_self.congr (fun i t => (F.path.loop_zero i t).symm)
    (fun i t ht => (F.path.edge_zero i t ht).symm) fun c p hp => (F.path.square_zero c p hp).symm

/-- At the separate time a turning family shows the second drawing. -/
theorem shows_straight (hs : g s = .inr ()) {d : SlicedTangle V (CouponColour V) l l'}
    (hd : IsDrawing (T'.picture.map cubePoint) d) :
    (S.family g hg).Shows s (T'.picture.map cubePoint) := by
  have h1 : turningPathTime (g s) = 1 := by simp [hs, turningPathTime]
  refine DiagramPath.shows_family continuous_turningPathTime S hg
    ⟨F.endCorner, F.endWidth, F.endHeight,
      fun c => by rw [h1]; exact F.isFlatSquare_end c,
      fun c ρ => by rw [hs]; exact F.frame_straight c ρ⟩ ?_ hd
  rw [h1]
  exact F.endsAt

end TurningFamily

end Canon.Skein.RibbonLevel

end
