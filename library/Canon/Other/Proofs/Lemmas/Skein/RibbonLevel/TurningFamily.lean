import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.FrameLoops
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.PathGraph
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SmoothFrames

/-!
# From one drawing through turns to another one

The coupons of a drawing are flat. An isotopy between diagrams with drawings gives one family of
ribbon graphs with coupons: it starts at the first drawing with flat frames, follows the isotopy,
deforms the frames and ends at the second drawing with frames that make whole turns about the
vertical; in one further member the second drawing has flat frames.

## Main definitions

* `Canon.Skein.RibbonLevel.IsFlatSquare`: flat squares.
* `Canon.Skein.RibbonLevel.TurningFamily`: such families.

## Main statements

* `Canon.Skein.RibbonLevel.exists_isFlatSquare`: coupons of drawings are flat.
* `Canon.Skein.RibbonLevel.nonempty_turningFamily`: the families exist.
-/

noncomputable section

open CategoryTheory Set Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Skein.RibbonLevel

universe u v

open RibbonGraphCategory (cubePoint)

/-- The square is on the unit square the flat one at a corner with a width and a height. -/
def IsFlatSquare (f : ℝ × ℝ → Point) (c : Point) (r h : ℝ) : Prop :=
  0 < r ∧ 0 < h ∧ ∀ q ∈ Icc (0 : ℝ × ℝ) 1, f q = flatCoupon c r h q

/-- The flat frame of a width and a height. -/
def flatFrame (r h : ℝ) : Point × Point := (!₂[r, 0, 0], !₂[0, h, 0])

lemma IsFlatSquare.deriv {f : ℝ × ℝ → Point} {c : Point} {r h : ℝ} (hf : IsFlatSquare f c r h)
    {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) {D : ℝ × ℝ →L[ℝ] Point} (hD : HasFDerivAt f D q)
    (v : ℝ × ℝ) : D v = !₂[r * v.1, h * v.2, 0] := by
  let L : ℝ × ℝ →L[ℝ] Point :=
    (r • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      (h • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have hL : HasFDerivAt (fun p : ℝ × ℝ => flatCoupon c r h p) L q := by
    refine ((L.hasFDerivAt (x := q)).const_add c).congr_of_eventuallyEq
      (Eventually.of_forall fun p => ?_)
    simp [flatCoupon, L, add_assoc]
  rw [fderiv_eq_of_eqOn hq hD hL hf.2.2]
  ext i; fin_cases i <;> simp [L]

section Pictures

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon}

/-- The coupons of a word picture are flat. -/
lemma exists_flatCoupon_of_isWordPicture :
    ∀ {w : List (SlicedTangle.Slice κ Coupon)} {s : List (TangleEnd κ)} {a b : ℝ},
      IsWordPicture P w s a b → ∀ K ∈ P.coupons, (∃ p, K.1 p 1 ∈ Icc a b) →
      ∃ c r h, 0 < r ∧ 0 < h ∧ K.1 = fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p := by
  intro w
  induction w with
  | nil =>
    intro s a b hw K hK hp
    exact (hw.1.le (show K ∈ (P.restrict {z | z 1 ∈ Icc a b}).coupons from ⟨hK, hp⟩)).elim
  | cons x w ih =>
    rintro s a b ⟨m, -, ⟨p, q, -, -, -, hwall, hl, he, hr⟩, hw⟩ K hK ⟨z, hz⟩
    rcases le_or_gt m (K.1 z 1) with h | h
    · exact ih hw K hK ⟨z, h, hz.2⟩
    have hzm : K.1 z 1 ∈ Icc a m := ⟨hz.1, h.le⟩
    obtain ⟨hp', hq'⟩ := hwall _ (.inr (mem_iUnion₂.2 ⟨K, hK, mem_range_self z⟩)) hzm
    rcases lt_or_gt_of_ne hp' with h1 | h1
    · exact (hl.1.le (show K ∈ (P.restrict {v | v 1 ∈ Icc a m ∧ v 0 < p (v 1)}).coupons from
        ⟨hK, z, hzm, h1⟩)).elim
    rcases lt_or_gt_of_ne hq' with h2 | h2
    swap
    · exact (hr.1.le (show K ∈ (P.restrict {v | v 1 ∈ Icc a m ∧ q (v 1) < v 0}).coupons from
        ⟨hK, z, hzm, h2⟩)).elim
    have hmem : K ∈ (P.restrict
        {v | v 1 ∈ Icc a m ∧ p (v 1) < v 0 ∧ v 0 < q (v 1)}).coupons := ⟨hK, z, hzm, h1, h2⟩
    obtain ⟨xl, g, xr⟩ := x
    cases g with
    | @coupon s' t' box =>
      obtain ⟨c, r, h, -, hr₀, hh, -, -, hone, -⟩ := he
      exact ⟨c, r, h, hr₀, hh, congrArg Prod.fst (hone.le hmem)⟩
    | _ => exact (he.1.le hmem).elim

end Pictures

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane} {T T' : SkeinDiagram X Y}

/-- The coupons of a diagram with a drawing are flat. -/
theorem exists_isFlatSquare {s t : List (TangleEnd V)} {d : SlicedTangle V (CouponColour V) s t}
    (hd : IsDrawing (T.picture.map cubePoint) d) (c : Fin T.graph.numCoupons) :
    ∃ x r h, IsFlatSquare ((cubeTangle T).coupon c) x r h := by
  have hmem : ((fun p : Icc (0 : ℝ × ℝ) 1 => (cubeTangle T).coupon c p), T.graph.label c) ∈
      (T.picture.map cubePoint : SpacePicture V (CouponColour V)).coupons :=
    ⟨_, ⟨c, rfl⟩, rfl⟩
  have h0 := (hd.1 _ (.inr (mem_iUnion₂.2
    ⟨_, hmem, mem_range_self (⟨0, by simp⟩ : Icc (0 : ℝ × ℝ) 1)⟩))).2.1
  obtain ⟨x, r, h, hr, hh, he⟩ :=
    exists_flatCoupon_of_isWordPicture hd.2.1 _ hmem ⟨⟨0, by simp⟩, abs_le.1 h0⟩
  exact ⟨x, r, h, hr, hh, fun q hq => congrFun he ⟨q, hq⟩⟩

/-- The times of a family from a drawing through turns to another one: the interval, and one more
time. -/
abbrev TurningTime : Type := Icc (0 : ℝ) 1 ⊕ Unit

/-- The time of the path at a time of a turning family. -/
def turningPathTime : TurningTime → ℝ :=
  Sum.elim (fun s => min 1 (3 * (s : ℝ))) fun _ => 1

lemma continuous_turningPathTime : Continuous turningPathTime :=
  Continuous.sumElim (by fun_prop) continuous_const

/-- A family of ribbon graphs from the drawing of `T`, with flat frames, through an isotopy to
that of `T'`, with frames that make whole turns, and the latter drawing with flat frames. -/
structure TurningFamily (T T' : SkeinDiagram X Y) where
  /-- The path of diagrams. -/
  path : DiagramPath T
  endsAt : path.EndsAt T'
  /-- The paths of frames. -/
  frames : path.FramePaths TurningTime turningPathTime
  /-- The numbers of turns. -/
  turns : Fin T.graph.numCoupons → ℤ
  /-- The corners of the coupons of the first drawing. -/
  startCorner : Fin T.graph.numCoupons → Point
  /-- Their widths. -/
  startWidth : Fin T.graph.numCoupons → ℝ
  /-- Their heights. -/
  startHeight : Fin T.graph.numCoupons → ℝ
  /-- The corners of the coupons of the second drawing. -/
  endCorner : Fin T.graph.numCoupons → Point
  /-- Their widths. -/
  endWidth : Fin T.graph.numCoupons → ℝ
  /-- Their heights. -/
  endHeight : Fin T.graph.numCoupons → ℝ
  isFlatSquare_start : ∀ c,
    IsFlatSquare (path.square c 0) (startCorner c) (startWidth c) (startHeight c)
  isFlatSquare_end : ∀ c, IsFlatSquare (path.square c 1) (endCorner c) (endWidth c) (endHeight c)
  frame_start : ∀ c ρ, frames.frame c (.inl 0) ρ = flatFrame (startWidth c) (startHeight c)
  frame_turned : ∀ c, frames.frame c (.inl 1) = turnFrame (turns c) (endWidth c) (endHeight c)
  frame_straight : ∀ c ρ, frames.frame c (.inr ()) ρ = flatFrame (endWidth c) (endHeight c)

/-- The family of ribbon graphs with coupons. -/
def TurningFamily.graph (F : TurningFamily T T') :
    CouponGraph TurningTime (diagramStrands T) :=
  F.path.couponGraph continuous_turningPathTime F.frames

lemma hasDerivAt_turnFrame (m : ℤ) (a b ρ : ℝ) :
    HasDerivAt (turnFrame m a b)
      (!₂[a * (-Real.sin (2 * π * m * ρ) * (2 * π * m)), 0,
        -(a * (Real.cos (2 * π * m * ρ) * (2 * π * m)))], 0) ρ := by
  have hlin : HasDerivAt (fun x : ℝ => 2 * π * m * x) (2 * π * m) ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (2 * π * m)
  refine HasDerivAt.prodMk ?_ (hasDerivAt_const ρ _)
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt ρ (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i <;> simp
  · exact (hlin.cos.const_mul a).congr_deriv (by ring)
  · exact hasDerivAt_const ρ 0
  · exact (hlin.sin.const_mul a).neg

/-- Isotopic diagrams with drawings are joined by a turning family. -/
theorem nonempty_turningFamily {s t s' t' : List (TangleEnd V)}
    {d : SlicedTangle V (CouponColour V) s t} {d' : SlicedTangle V (CouponColour V) s' t'}
    (hd : IsDrawing (T.picture.map cubePoint) d) (hd' : IsDrawing (T'.picture.map cubePoint) d')
    (h : T.IsIsotopic T') : Nonempty (TurningFamily T T') := by
  obtain ⟨P, hP⟩ := exists_diagramPath h
  obtain ⟨eL, eE, eC, -, -, -, -, -, hsq⟩ := id hP
  choose x₀ r₀ h₀ hflat₀ using exists_isFlatSquare hd
  choose x₁ r₁ h₁ hflat₁ using fun c => exists_isFlatSquare hd' (eC c)
  have hstart : ∀ c, IsFlatSquare (P.square c 0) (x₀ c) (r₀ c) (h₀ c) := fun c =>
    ⟨(hflat₀ c).1, (hflat₀ c).2.1, fun q hq => (P.square_zero c q hq).trans ((hflat₀ c).2.2 q hq)⟩
  have hend : ∀ c, IsFlatSquare (P.square c 1) (x₁ c) (r₁ c) (h₁ c) := fun c =>
    ⟨(hflat₁ c).1, (hflat₁ c).2.1, fun q hq => (hsq c q hq).symm.trans ((hflat₁ c).2.2 q hq)⟩
  have hmid : squareMiddle ∈ Icc (0 : ℝ × ℝ) 1 := by
    simpa using add_squareMiddle_mem (CouponGraph.zero_mem_centredSquare)
  have hframe : ∀ {c τ x r h}, IsFlatSquare (P.square c τ) x r h →
      P.middleFrame c τ = flatFrame r h := fun {c τ x r h} hf => by
    have hD := P.hasFDerivAt_square c τ squareMiddle
    simp [DiagramPath.middleFrame, flatFrame, hf.deriv hmid hD]
  have hmfi : ∀ c τ, LinearIndependent ℝ ![(P.middleFrame c τ).1, (P.middleFrame c τ).2] := by
    intro c τ
    obtain ⟨U, hU⟩ := P.isDiagram τ
    have hinj := hU.injective_squareDeriv hmid (P.hasFDerivAt_square c τ squareMiddle)
    refine LinearIndependent.pair_iff.2 fun u w he => ?_
    have : P.squareDeriv c τ squareMiddle (u, w) = P.squareDeriv c τ squareMiddle 0 := by
      rw [map_zero, ← he]
      simp only [DiagramPath.middleFrame, ← map_smul, ← map_add]
      simp
    simpa [Prod.ext_iff] using hinj this
  have hmfc : ∀ c, Continuous (P.middleFrame c) := fun c => by
    have := P.continuous_squareDeriv c
    unfold DiagramPath.middleFrame
    fun_prop
  let clamp : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hclamp : ∀ x, clamp x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcid : ∀ x ∈ Icc (0 : ℝ) 1, clamp x = x := fun x hx => by simp [clamp, hx.1, hx.2]
  have hloop : ∀ c, ∃ (m : ℤ) (H : ℝ × ℝ → Point × Point), Continuous H ∧
      (∀ p, LinearIndependent ℝ ![(H p).1, (H p).2]) ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, H (0, ρ) = P.middleFrame c ρ) ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, H (1, ρ) = turnFrame m (r₁ c) (h₁ c) ρ) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, IsFlatFrame (H (τ, 0)) ∧
        H (τ, 1) = flatFrame (r₁ c) (h₁ c) := fun c => by
    have h0 : IsFlatFrame (P.middleFrame c 0) :=
      ⟨r₀ c, h₀ c, (hstart c).1, (hstart c).2.1, hframe (hstart c)⟩
    obtain ⟨m, H, hc, hi, e0, e1, e2⟩ := exists_homotopy_turnFrame (R := P.middleFrame c) (hmfc c)
      (hmfi c) h0 (hend c).1 (hend c).2.1 (hframe (hend c))
    exact ⟨m, H, hc, hi, e0, e1, fun τ hτ => ⟨(e2 τ hτ).1, (e2 τ hτ).2.trans (hframe (hend c))⟩⟩
  choose m H hHc hHi hH₀ hH₁ hHe using hloop
  let R : Fin T.graph.numCoupons → TurningTime → ℝ → Point × Point := fun c =>
    Sum.elim
      (fun s ρ => if (s : ℝ) ≤ 1 / 3 then P.middleFrame c (3 * (s : ℝ) * clamp ρ)
        else H c (clamp (3 * (s : ℝ) - 1), clamp ρ))
      fun _ _ => P.middleFrame c 1
  let w : TurningTime → ℝ := Sum.elim (fun s => clamp (3 * (s : ℝ) - 2)) fun _ => 0
  have hRc : ∀ c, Continuous fun p : TurningTime × ℝ => R c p.1 p.2 := fun c => by
    have hl : Continuous fun p : Icc (0 : ℝ) 1 × ℝ => R c (.inl p.1) p.2 := by
      show Continuous fun p : Icc (0 : ℝ) 1 × ℝ => if ((p.1 : ℝ)) ≤ 1 / 3 then
        P.middleFrame c (3 * (p.1 : ℝ) * clamp p.2) else
          H c (clamp (3 * (p.1 : ℝ) - 1), clamp p.2)
      have := hmfc c
      have := hHc c
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
        fun p hp => ?_
      rw [hp]
      norm_num [clamp]
      exact (hH₀ c _ (hclamp p.2)).symm
    have hr : Continuous fun p : Unit × ℝ => R c (.inr p.1) p.2 := continuous_const
    have e : (fun p : TurningTime × ℝ => R c p.1 p.2) =
        Sum.elim (fun p : Icc (0 : ℝ) 1 × ℝ => R c (.inl p.1) p.2)
          (fun p : Unit × ℝ => R c (.inr p.1) p.2) ∘ Homeomorph.sumProdDistrib := by
      funext ⟨a, ρ⟩; rcases a with a | a <;> rfl
    rw [e]
    exact (hl.sumElim hr).comp (Homeomorph.continuous _)
  have hRi : ∀ c a, ∀ ρ ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![(R c a ρ).1, (R c a ρ).2] := by
    rintro c (s | _) ρ -
    · simp only [R, Sum.elim_inl]
      split_ifs
      · exact hmfi c _
      · exact hHi c _
    · exact hmfi c 1
  have hR₁ : ∀ c a, R c a 1 = P.middleFrame c (turningPathTime a) := by
    rintro c (s | _)
    · simp only [R, Sum.elim_inl, turningPathTime, hcid 1 (by simp), mul_one]
      split_ifs with hs
      · rw [min_eq_right (by linarith)]
      · rw [min_eq_left (by linarith), (hHe c _ (hclamp _)).2, hframe (hend c)]
    · rfl
  have hR₀ : ∀ c a, IsFlatFrame (R c a 0) := by
    rintro c (s | _)
    · simp only [R, Sum.elim_inl, hcid 0 (by simp), mul_zero]
      split_ifs
      · exact ⟨r₀ c, h₀ c, (hstart c).1, (hstart c).2.1, hframe (hstart c)⟩
      · exact (hHe c _ (hclamp _)).1
    · exact ⟨r₁ c, h₁ c, (hend c).1, (hend c).2.1, hframe (hend c)⟩
  have hw : ∀ a, w a ∈ Icc (0 : ℝ) 1 := by
    rintro (s | _)
    · exact hclamp _
    · exact ⟨le_rfl, zero_le_one⟩
  have hwf : ∀ c a, w a ≠ 0 → ∀ ρ ∈ Icc (0 : ℝ) 1,
      R c a ρ = turnFrame (m c) (r₁ c) (h₁ c) ρ := by
    rintro c (s | _) hne ρ hρ
    · have h2 : (2 : ℝ) / 3 < s := by
        by_contra hle
        exact hne (max_eq_left ((min_le_right _ _).trans (by linarith)))
      have hone : clamp (3 * (s : ℝ) - 1) = 1 := by
        simp only [clamp]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      simp only [R, Sum.elim_inl, if_neg (show ¬(s : ℝ) ≤ 1 / 3 by linarith), hone,
        hcid ρ hρ, hH₁ c ρ hρ]
    · exact absurd rfl hne
  choose F F' hFd hFc hFc' hFi hFe hFw hFk using fun c =>
    exists_smooth_frames (hRc c) (hRi c) (w := w)
      (Continuous.sumElim (by fun_prop) continuous_const) hw
      (f := turnFrame (m c) (r₁ c) (h₁ c))
      (hasDerivAt_turnFrame (m c) (r₁ c) (h₁ c)) (by fun_prop) (hwf c)
  refine ⟨{
    path := P
    endsAt := hP
    frames :=
      { frame := F
        frameDeriv := F'
        hasDerivAt_frame := hFd
        continuous_frame := hFc
        continuous_frameDeriv := hFc'
        independent_frame := hFi
        frame_one := fun c a => ((hFe c a).2).trans (hR₁ c a)
        isFlat := fun c a => (hFe c a).1 ▸ hR₀ c a }
    turns := m
    startCorner := x₀
    startWidth := r₀
    startHeight := h₀
    endCorner := x₁
    endWidth := r₁
    endHeight := h₁
    isFlatSquare_start := hstart
    isFlatSquare_end := hend
    frame_start := fun c ρ => ?_
    frame_turned := fun c => hFw c _ ?_
    frame_straight := fun c ρ => ?_ }⟩
  · show F c _ ρ = _
    rw [hFk c (.inl 0) (by norm_num [w, clamp]) fun ρ _ => by norm_num [R]]
    rw [← hframe (hstart c)]
    norm_num [R]
  · norm_num [w, clamp]
  · show F c _ ρ = _
    rw [hFk c (.inr ()) rfl fun ρ _ => rfl]
    exact hframe (hend c)

end Canon.Skein.RibbonLevel

end
