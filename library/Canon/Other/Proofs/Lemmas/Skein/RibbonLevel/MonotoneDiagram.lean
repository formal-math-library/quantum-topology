import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Assembly
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnNearWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.MonotonePolygon
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ShowsDrawing

/-!
# The class of monotone strands

A graph between rows without coupons and circles whose arcs rise or fall strictly, framed
horizontally, has as its class the word of the path of its levels.

## Main statements

* `Canon.Skein.RibbonLevel.IsMonotoneDiagram.wordIsotopic_slices`
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold

namespace Canon.Skein.RibbonLevel

open SlicedTangle RibbonGraphCategory

universe u v

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane}

/-- Seen in space, the arcs of the diagram rise or fall strictly with the directions `e`, framed
horizontally, and meet every height in the level of `Γ`; there is nothing else. -/
structure IsMonotoneDiagram (T : SkeinDiagram X Y) (e : Fin T.graph.numEdges → TangleEnd V)
    (Γ : ℝ → Level (Fin T.graph.numEdges)) : Prop where
  numLoops_eq : T.graph.numLoops = 0
  numCoupons_eq : T.graph.numCoupons = 0
  place_eq : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, planeCoords (spaceData ((cubeTangle T).edge i t)).1 =
    (Γ ((spaceData ((cubeTangle T).edge i t)).1 1) i).1
  framing_eq : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, planeCoords (spaceData ((cubeTangle T).edge i t)).2 =
    (Γ ((spaceData ((cubeTangle T).edge i t)).1 1) i).2
  horizontal : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (spaceData ((cubeTangle T).edge i t)).2 1 = 0
  velocity : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    bif (e i).2 then
      0 < derivWithin (fun u => (spaceData ((cubeTangle T).edge i u)).1) (Icc 0 1) t 1
    else derivWithin (fun u => (spaceData ((cubeTangle T).edge i u)).1) (Icc 0 1) t 1 < 0
  colour_eq : ∀ i, (e i).1 = T.graph.edgeColour i
  continuousOn : ContinuousOn Γ (Icc (-1) 1)
  isLevel : ∀ y ∈ Icc (-1 : ℝ) 1, IsLevel (Γ y)

lemma CouponGraph.Shelling.withLeg_of_isEmpty {κ : Type u}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {A : Type*} [TopologicalSpace A]
    {K : Strands κ Coupon} [IsEmpty (Fin K.numCoupons)] {G : CouponGraph A K} (S : G.Shelling)
    (f : TimedArc A) (x : Stop K.label K.numBottom K.numTop)
    (h : StartsAt G.centre G.shell G.bottom G.top f x) : S.withLeg f x h = f := by
  rcases x with p | y
  · exact isEmptyElim (α := Fin K.numCoupons) p.1
  · rfl

variable {T U : SkeinDiagram X Y}

/-- The drawings of the class of a monotone diagram have the word of the path of its levels. -/
theorem IsMonotoneDiagram.wordIsotopic_slices {e : Fin T.graph.numEdges → TangleEnd V}
    {Γ : ℝ → Level (Fin T.graph.numEdges)} (hT : IsMonotoneDiagram T e Γ)
    (hX : IsRow X) (hY : IsRow Y)
    (hnear : ∀ {S : Shape V (CouponColour V)} (L : Layout S) (η : ℝ), 0 < η →
      (∀ L', L.IsNear L' η → L'.IsAdmissible ∧ L'.IsFine) →
      ∀ L₁ L₂, L.IsNear L₁ η → L.IsNear L₂ η → L₁.IsRegular → L₂.IsRegular → SameWord L₁ L₂)
    {d : SlicedTangle V (CouponColour V) (rowEnds X) (rowEnds Y)} (h : U.IsIsotopic T)
    (hd : IsDrawing (U.picture.map cubePoint) d) :
    levelEnds e (Γ (-1)) = rowEnds X ∧ levelEnds e (Γ 1) = rowEnds Y ∧
      WordIsotopic (rowEnds X) (rowEnds Y) d.slices (levelWord e Γ (-1) 1) := by
  obtain ⟨P, hP⟩ := exists_diagramPath h
  obtain ⟨eL, eE, eC, -, hc₂, -, -, h₅, -⟩ := id hP
  have : IsEmpty (Fin U.graph.numLoops) := eL.isEmpty_congr.2 (by
    rw [hT.numLoops_eq]; infer_instance)
  have hC : IsEmpty (Fin U.graph.numCoupons) := eC.isEmpty_congr.2 (by
    rw [hT.numCoupons_eq]; infer_instance)
  let time : Icc (0 : ℝ) 1 → ℝ := Subtype.val
  let Fr : P.FramePaths (Icc (0 : ℝ) 1) time :=
    { frame := fun c => hC.elim c
      frameDeriv := fun c => hC.elim c
      hasDerivAt_frame := fun c => hC.elim c
      continuous_frame := fun c => hC.elim c
      continuous_frameDeriv := fun c => hC.elim c
      independent_frame := fun c => hC.elim c
      frame_one := fun c => hC.elim c
      isFlat := fun c => hC.elim c }
  obtain ⟨S⟩ := (P.couponGraph continuous_subtype_val Fr).nonempty_shelling
  let g : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  have hg : Continuous g := continuous_projIcc
  set F := S.family g hg
  have hR : ∀ s ∈ Icc (0 : ℝ) 1, F.IsRibbon s := fun s _ => S.isRibbon_family hg s
  have hg0 : time (g 0) = 0 := by simp [time, g, projIcc_left]
  have hg1 : time (g 1) = 1 := by simp [time, g, projIcc_right]
  have hshows : F.Shows 0 (U.picture.map cubePoint) := by
    refine DiagramPath.shows_family continuous_subtype_val S hg
      ⟨fun c => hC.elim c, fun c => hC.elim c, fun c => hC.elim c, fun c => hC.elim c,
        fun c => hC.elim c⟩ ?_ hd
    rw [show ((g 0 : Icc (0 : ℝ) 1) : ℝ) = 0 from hg0]
    exact fits_self.congr (fun i t => (P.loop_zero i t).symm)
      (fun i t ht => (P.edge_zero i t ht).symm) fun c => hC.elim c
  have : IsEmpty (Fin (diagramStrands U).numLoops) := this
  have : IsEmpty (Fin (diagramStrands U).numCoupons) := hC
  have hcurve : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      F.curve (.inr i) 1 t = spaceData ((cubeTangle T).edge (eE i) t) := fun i t ht => by
    show (S.fullArc i).curve (g 1) t = _
    simp only [CouponGraph.Shelling.fullArc, CouponGraph.Shelling.backArc,
      CouponGraph.Shelling.tailArc, CouponGraph.Shelling.withLeg_of_isEmpty]
    simpa [DiagramPath.couponGraph, show ((g 1 : Icc (0 : ℝ) 1) : ℝ) = 1 from hg1] using
        (h₅ i t ht).symm
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, F.velocity (.inr i) 1 t =
      derivWithin (fun u => (spaceData ((cubeTangle T).edge (eE i) u)).1) (Icc 0 1) t :=
    fun i t ht => derivWithin_congr (fun u hu => congrArg Prod.fst (hcurve i u hu))
      (congrArg Prod.fst (hcurve i t ht))
  have hmono : F.IsMonotoneAt 1 (fun i => e (eE i)) fun y i => Γ y (eE i) :=
    { place_eq := fun i t ht => by rw [hcurve i t ht]; exact hT.place_eq _ t ht
      framing_eq := fun i t ht => by rw [hcurve i t ht]; exact hT.framing_eq _ t ht
      horizontal := fun i t ht => by rw [hcurve i t ht]; exact hT.horizontal _ t ht
      velocity := fun i t ht => by rw [hvel i t ht]; exact hT.velocity _ t ht
      colour_eq := fun i => (hT.colour_eq _).trans (hc₂ i) }
  have hΓ : ContinuousOn (fun y i => Γ y (eE i)) (Icc (-1) 1) :=
    continuousOn_pi.2 fun i => continuousOn_pi.1 hT.continuousOn (eE i)
  have hl : ∀ y ∈ Icc (-1 : ℝ) 1, IsLevel fun i => Γ y (eE i) := fun y hy =>
    ⟨(hT.isLevel y hy).1.comp eE.injective, fun i => (hT.isLevel y hy).2 _⟩
  have hstart : ∀ᶠ N in atTop, ∀ η > 0, ∃ L, (F.polygon N 0).IsNear L η ∧ L.IsRegular ∧
      WordIsotopic (rowEnds X) (rowEnds Y) L.word d.slices := by
    have hadm := Strands.Family.eventually_isAdmissible hR
    have hn := Strands.Family.exists_isNear_word (hR 0 (left_mem_Icc.2 zero_le_one))
      (hadm.mono fun N ⟨η, hη, hA⟩ =>
        ⟨η, hη, fun L hL => (hA 0 (left_mem_Icc.2 zero_le_one) L hL).1⟩)
      hshows hd.2.1 hX.1.injective hY.1.injective
    filter_upwards [hn] with N hN η hη
    obtain ⟨L, hL, hreg, hw⟩ := hN η hη
    exact ⟨L, hL, hreg, hw.cast (levelEnds_objectLevel hX) (levelEnds_objectLevel hY)⟩
  obtain ⟨N, hchain, hN₁, hN₀⟩ := ((Strands.Family.eventually_rel_zero_one hR).and
    ((hmono.eventually_wordIsotopic (right_mem_Icc.2 zero_le_one) hR hΓ hl).and hstart)).exists
  obtain ⟨η, hη, hchain⟩ := hchain SameWord (fun _ _ _ => SameWord.trans) hnear
  obtain ⟨η', hη', hend⟩ := hN₁
  obtain ⟨L, hL, hLr, hLw⟩ := hN₀ η hη
  obtain ⟨M, hMr, hM⟩ := (F.polygon N 1).exists_isRegular_isNear (lt_min hη hη')
  obtain ⟨hb, ht, hMw⟩ := hend M (hM.mono (min_le_right _ _)) hMr
  obtain ⟨-, -, hLM⟩ := hchain L M hL (hM.mono (min_le_left _ _)) hLr hMr
  have h₀ : levelEnds ((diagramStrands U).shape N).bottom L.bottom = rowEnds X := by
    rw [hL.1]; exact levelEnds_objectLevel hX
  have h₁ : levelEnds ((diagramStrands U).shape N).top L.top = rowEnds Y := by
    rw [hL.2.1]; exact levelEnds_objectLevel hY
  have e₀ : levelEnds e (Γ (-1)) = rowEnds X := by
    rw [← levelEnds_comp e eE (hT.isLevel _ (left_mem_Icc.2 (by norm_num))), hb]
    exact levelEnds_objectLevel hX
  have e₁ : levelEnds e (Γ 1) = rowEnds Y := by
    rw [← levelEnds_comp e eE (hT.isLevel _ (right_mem_Icc.2 (by norm_num))), ht]
    exact levelEnds_objectLevel hY
  have rel := wordIsotopic_levelWord_relabel (Coupon := CouponColour V) e eE
    (show (-1 : ℝ) ≤ 1 by norm_num) hT.continuousOn hT.isLevel
  exact ⟨e₀, e₁, hLw.symm.trans ((hLM.cast h₀ h₁).trans
    ((hMw.cast (levelEnds_objectLevel hX) (levelEnds_objectLevel hY)).trans (rel.cast e₀ e₁)))⟩

end Canon.Skein.RibbonLevel

end
