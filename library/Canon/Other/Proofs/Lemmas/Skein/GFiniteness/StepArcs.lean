import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepGraph
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepStrand

/-!
# Closed graphs of step strands and flat squares in charts

Step strands and flat squares, each carried into a manifold by an embedding of space, make up a
closed ribbon graph when the lower and upper ends of the strands lie at the top and bottom places
of squares which, near those places, are flat in the coordinates of the strand. Its picture
consists of the images of their pictures.

## Main definitions

* `Canon.Skein.StepLayout`: step strands and flat squares in charts with their places.
* `Canon.Skein.StepLayout.graph`: the closed ribbon graph.

## Main statements

* `Canon.Skein.StepLayout.meets`: conditions in the coordinates under which they form a graph.
* `Canon.Skein.StepLayout.ofGraph_graph`, `Canon.Skein.StepLayout.image_graph`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {M : Type w}

namespace StepStrand

variable (S : StepStrand κ)

/-- The height of the end at the bottom or, if the flag is set, at the top. -/
def endHeight (top : Bool) : ℝ := bif top then S.hi else S.lo

/-- The strand as an arc in a chart. -/
def arc (φ : Space → M) : ChartArc κ M := ⟨φ, S.point ∘ S.height, fun _ => S.framing, S.colour⟩

/-- The height of an end of the arc. -/
lemma height_arcEnd (b : Fin 2) :
    S.height ((b : ℕ) : ℝ) = S.endHeight (decide (b = 1) == S.up) := by
  cases h : S.up <;> fin_cases b <;>
    simp [endHeight, S.height_zero_one.1, S.height_zero_one.2, h]

/-- The velocity of the arc in space. -/
lemma deriv_arc (t : ℝ) : deriv (S.point ∘ S.height) t = S.rate • S.slope (S.height t) :=
  (S.hasDerivAt_band t).deriv

/-- At its ends a strand is vertical. -/
lemma slope_endHeight (top : Bool) : S.slope (S.endHeight top) = EuclideanSpace.single 1 1 := by
  ext i
  cases top <;> fin_cases i <;> simp [slope, endHeight, S.flat_lo, S.flat_hi]

/-- The picture of the arc is that of the strand. -/
lemma picture_arc (φ : Space → M) : (S.arc φ).picture Coupon = S.picture := by
  refine Prod.ext (Set.ext fun d => ?_) rfl
  simp only [ChartArc.picture, picture, RibbonPicture.strandRibbon, mem_ofPred_eq]
  constructor <;> rintro ⟨t, ht, r, hr, rfl⟩ <;> refine ⟨t, ht, r, hr, ?_⟩
  · dsimp only [tangentMapWithin]
    rw [S.velocity_band ht]
    show (_, (⟨_, r • deriv (S.point ∘ S.height) t⟩ : TangentBundle (𝓡 3) Space), _) = _
    rw [S.deriv_arc]
    rfl
  · dsimp only [tangentMapWithin]
    rw [S.velocity_band ht]
    show _ = (_, (⟨_, r • deriv (S.point ∘ S.height) t⟩ : TangentBundle (𝓡 3) Space), _)
    rw [S.deriv_arc]
    rfl

end StepStrand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The strand is a framed arc in an embedding of space. -/
lemma StepStrand.isFramed_arc (S : StepStrand κ) [IsManifold I ∞ M] {φ : Space → M}
    (hφ : ContMDiff (𝓡 3) I ∞ φ) (hinj : Injective φ)
    (himm : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) : (S.arc φ).IsFramed I where
  smooth_chart := hφ
  injective_chart := hinj
  immersed_chart := himm
  smooth_core := S.contDiff_point.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  smooth_normal := contDiff_const
  injOn_core := fun s hs t ht h =>
    S.bijOn_height.injOn hs ht (congrArg (fun p : Space => p 1) h :)
  independent := fun t ht => by
    have h := S.independent_band ht
    rw [S.velocity_band ht] at h
    show LinearIndependent ℝ ![deriv (S.point ∘ S.height) t, S.framing]
    rw [S.deriv_arc]
    exact h

variable (κ Coupon M) in
/-- Step strands and flat squares in charts, with the places of the lower end (`false`) and the
upper end (`true`) of each strand. -/
structure StepLayout where
  /-- The number of strands. -/
  numStrands : ℕ
  /-- The number of squares. -/
  numSquares : ℕ
  /-- The chart of a strand. -/
  strandChart : Fin numStrands → Space → M
  /-- The strands. -/
  strand : Fin numStrands → StepStrand κ
  /-- The chart of a square. -/
  squareChart : Fin numSquares → Space → M
  /-- The squares. -/
  square : Fin numSquares → FlatSquare κ Coupon
  /-- The place of each end. -/
  attach : Fin numStrands × Bool ≃ Σ c, (square c).label.Port

namespace StepLayout

variable (L : StepLayout κ Coupon M)

/-- The ends of the arcs as the lower and upper ends of the strands. -/
def endSide : Fin L.numStrands × Fin 2 ≃ Fin L.numStrands × Bool where
  toFun q := (q.1, decide (q.2 = 1) == (L.strand q.1).up)
  invFun q := (q.1, if q.2 == (L.strand q.1).up then 1 else 0)
  left_inv := by
    rintro ⟨i, b⟩
    fin_cases b <;> cases h : (L.strand i).up <;> simp [h]
  right_inv := by
    rintro ⟨i, s⟩
    cases s <;> cases h : (L.strand i).up <;> simp [h]

/-- The layout as arcs and squares in charts. -/
def pieces : ChartPieces κ Coupon M where
  numArcs := L.numStrands
  numSquares := L.numSquares
  arc i := (L.strand i).arc (L.strandChart i)
  sq c := ⟨L.squareChart c, (L.square c).map, (L.square c).label⟩
  port := L.endSide.trans L.attach

/-- The conditions in the coordinates: the charts are embeddings, strands and squares are apart but
for the ends of the strands, and each end lies at its place, on the bottom side of a square exactly
if it is an upper end, the square being there flat in the chart of the strand. -/
structure IsLaidOut [IsManifold I ∞ M] : Prop where
  smooth_strandChart : ∀ i, ContMDiff (𝓡 3) I ∞ (L.strandChart i)
  injective_strandChart : ∀ i, Injective (L.strandChart i)
  immersed_strandChart : ∀ i p, Injective (mfderiv (𝓡 3) I (L.strandChart i) p)
  smooth_squareChart : ∀ c, ContMDiff (𝓡 3) I ∞ (L.squareChart c)
  injective_squareChart : ∀ c, Injective (L.squareChart c)
  immersed_squareChart : ∀ c p, Injective (mfderiv (𝓡 3) I (L.squareChart c) p)
  strand_ne_strand : ∀ i j, i ≠ j → ∀ y ∈ Icc (L.strand i).lo (L.strand i).hi,
    ∀ z ∈ Icc (L.strand j).lo (L.strand j).hi,
      L.strandChart i ((L.strand i).point y) ≠ L.strandChart j ((L.strand j).point z)
  square_ne_square : ∀ c c', c ≠ c' → ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
    L.squareChart c ((L.square c).map p) ≠ L.squareChart c' ((L.square c').map q)
  strand_ne_square : ∀ i, ∀ y ∈ Ioo (L.strand i).lo (L.strand i).hi, ∀ c,
    ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      L.strandChart i ((L.strand i).point y) ≠ L.squareChart c ((L.square c).map p)
  isLeft_attach : ∀ i s, (L.attach (i, s)).2.isLeft = s
  portEnd_attach : ∀ i s, (L.square (L.attach (i, s)).1).label.portEnd (L.attach (i, s)).2 =
    (L.strand i).tip
  flat_attach : ∀ i s, ∃ (corner : Space) (r h : ℝ), 0 < r ∧ 0 < h ∧
    (∀ᶠ x in 𝓝[Icc (0 : ℝ × ℝ) 1]
        ((L.square (L.attach (i, s)).1).label.portPoint (L.attach (i, s)).2),
      L.squareChart (L.attach (i, s)).1 ((L.square (L.attach (i, s)).1).map x) =
        L.strandChart i (flatCoupon corner r h x)) ∧
    flatCoupon corner r h
        ((L.square (L.attach (i, s)).1).label.portPoint (L.attach (i, s)).2) =
      (L.strand i).point ((L.strand i).endHeight s)

variable {L I} [IsManifold I ∞ M]

/-- An interior parameter is an interior height. -/
private lemma height_mem_Ioo (S : StepStrand κ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    S.height t ∈ Ioo S.lo S.hi := by
  have hd := sub_pos.2 S.lo_lt_hi
  obtain ⟨h0, h1⟩ := ht
  cases h : S.up <;> simp only [StepStrand.height, h, cond_true, cond_false] <;>
    constructor <;> nlinarith

/-- A layout makes up arcs and squares that meet as those of a closed graph. -/
theorem meets (hL : L.IsLaidOut I) : L.pieces.Meets I where
  isFramed i := (L.strand i).isFramed_arc I (hL.smooth_strandChart i)
    (hL.injective_strandChart i) (hL.immersed_strandChart i)
  smooth_square c := (hL.smooth_squareChart c).comp
    (RibbonExamples.contDiff_flatCoupon _ _ _).contMDiff
  immersed_square c p _ := by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (L.square c).map p :=
      (RibbonExamples.contDiff_flatCoupon _ _ _).contMDiff.mdifferentiableAt (by simp)
    show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (L.squareChart c ∘ (L.square c).map) p)
    rw [mfderiv_comp p ((hL.smooth_squareChart c).mdifferentiableAt (by simp)) hd]
    exact (hL.immersed_squareChart c _).comp (RibbonExamples.injective_differential_flatCoupon _
      (L.square c).width_pos.ne' (L.square c).height_pos.ne' p)
  injOn_square c := ((hL.injective_squareChart c).comp (RibbonExamples.flatCoupon_injective _
    (L.square c).width_pos.ne' (L.square c).height_pos.ne')).injOn
  arc_ne_arc i j hij s hs t ht := hL.strand_ne_strand i j hij _
    ((L.strand i).bijOn_height.mapsTo hs) _ ((L.strand j).bijOn_height.mapsTo ht)
  square_ne_square := hL.square_ne_square
  arc_ne_square i t ht c p hp :=
    hL.strand_ne_square i _ (height_mem_Ioo _ ht) c p hp
  end_eq i b := by
    obtain ⟨corner, r, h, -, -, hev, hpt⟩ := hL.flat_attach i (decide (b = 1) == (L.strand i).up)
    show L.strandChart i ((L.strand i).point ((L.strand i).height _)) = _
    rw [(L.strand i).height_arcEnd, ← hpt]
    exact (hev.self_of_nhdsWithin (CouponLabel.portPoint_mem _ _)).symm
  colour_eq i b := (congrArg Prod.fst
    (hL.portEnd_attach i (decide (b = 1) == (L.strand i).up))).symm
  arrives_eq i b := by
    set s := decide (b = 1) == (L.strand i).up with hs
    have h1 := congrArg Prod.snd (hL.portEnd_attach i s)
    have h2 := hL.isLeft_attach i s
    show _ = (L.square (L.attach (i, s)).1).label.arrives (L.attach (i, s)).2
    generalize L.attach (i, s) = x at h1 h2
    obtain ⟨c, p | p⟩ := x <;>
      simp only [CouponLabel.portEnd, CouponLabel.arrives, Sum.elim_inl, Sum.elim_inr,
        Sum.isLeft_inl, Sum.isLeft_inr] at h1 h2 ⊢ <;>
      rw [h1] <;> rw [hs] at h2 <;>
      cases hb : decide (b = 1) <;> cases hu : (L.strand i).up <;> simp [hb, hu] at h2 ⊢
  tangent_eq := fun (i : Fin L.numStrands) b => by
    obtain ⟨corner, r, h, hr, hh, hev, hpt⟩ :=
      hL.flat_attach i (decide (b = 1) == (L.strand i).up)
    set s := decide (b = 1) == (L.strand i).up with hs
    set p := (L.square (L.attach (i, s)).1).label.portPoint (L.attach (i, s)).2
    have hp : p ∈ Icc (0 : ℝ × ℝ) 1 := CouponLabel.portPoint_mem _ _
    have hu := EmbeddedRibbonGraph.uniqueMDiffOn_unitSquare p hp
    have hflat : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (flatCoupon corner r h) p :=
      (RibbonExamples.contDiff_flatCoupon _ _ _).contMDiff.mdifferentiableAt (by simp)
    have hmap : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (L.square (L.attach (i, s)).1).map p :=
      (RibbonExamples.contDiff_flatCoupon _ _ _).contMDiff.mdifferentiableAt (by simp)
    have hφ : MDifferentiableAt (𝓡 3) I (L.strandChart i) (flatCoupon corner r h p) :=
      (hL.smooth_strandChart i).mdifferentiableAt (by simp)
    have hd : ∀ w : ℝ × ℝ, (differential 𝓘(ℝ, ℝ × ℝ) I
        (L.squareChart (L.attach (i, s)).1 ∘ (L.square (L.attach (i, s)).1).map) p w : E) =
        mfderiv (𝓡 3) I (L.strandChart i) (flatCoupon corner r h p)
          (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (flatCoupon corner r h) p w) := fun w => by
      have h1 := mfderivWithin_eq_mfderiv hu
        (((hL.smooth_squareChart (L.attach (i, s)).1).mdifferentiableAt (by simp)).comp p hmap)
      have h2 := mfderivWithin_eq_mfderiv hu (hφ.comp p hflat)
      have h3 := Filter.EventuallyEq.mfderivWithin_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)
        (f₁ := L.squareChart (L.attach (i, s)).1 ∘ (L.square (L.attach (i, s)).1).map)
        (f := L.strandChart i ∘ flatCoupon corner r h) hev (hev.self_of_nhdsWithin hp)
      exact DFunLike.congr_fun ((h1.symm.trans h3).trans (h2.trans (mfderiv_comp p hφ hflat))) w
    have hz : (L.strand i).point ((L.strand i).height ((b : ℕ) : ℝ)) =
        flatCoupon corner r h p := by
      rw [(L.strand i).height_arcEnd, hpt]
    have hup : ((L.square (L.attach (i, s)).1).label.portEnd (L.attach (i, s)).2).2 =
        (L.strand i).up := congrArg Prod.snd (hL.portEnd_attach i s)
    refine ⟨(L.strand i).rate / h, (bif (L.strand i).up then -(L.strand i).width
      else (L.strand i).width) / r, ?_, ?_, ?_, ?_⟩
    · show 0 < if ((L.square (L.attach (i, s)).1).label.portEnd (L.attach (i, s)).2).2 then _
        else _
      rw [hup]
      have := (L.strand i).rate_pos
      cases hu' : (L.strand i).up <;> simp [hu'] at this ⊢
      · exact div_neg_of_neg_of_pos this hh
      · exact div_pos this hh
    · have := (L.strand i).rate_pos
      have hw := (L.strand i).width_pos
      cases hu' : (L.strand i).up <;> simp [hu'] at this ⊢
      · exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos this hh) (div_pos hw hr)
      · exact mul_neg_of_pos_of_neg (div_pos this hh)
          (div_neg_of_neg_of_pos (neg_neg_of_pos hw) hr)
    · show (mfderiv (𝓡 3) I (L.strandChart i) ((L.strand i).point ((L.strand i).height _))
        (deriv ((L.strand i).point ∘ (L.strand i).height) _) : E) =
          ((L.strand i).rate / h) • (differential 𝓘(ℝ, ℝ × ℝ) I
            (L.squareChart (L.attach (i, s)).1 ∘ (L.square (L.attach (i, s)).1).map) p (0, 1) : E)
      rw [hd, hz]
      refine Eq.trans (congrArg _ ?_) (map_smul _ _ _)
      show (deriv ((L.strand i).point ∘ (L.strand i).height) ((b : ℕ) : ℝ) : Space) =
        ((L.strand i).rate / h) •
          (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (flatCoupon corner r h) p (0, 1) : Space)
      rw [(L.strand i).deriv_arc, (L.strand i).height_arcEnd, (L.strand i).slope_endHeight,
        RibbonExamples.differential_flatCoupon]
      simp [smul_smul, div_mul_cancel₀ _ hh.ne']
    · show (mfderiv (𝓡 3) I (L.strandChart i) ((L.strand i).point ((L.strand i).height _))
        (L.strand i).framing : E) = _ • (differential 𝓘(ℝ, ℝ × ℝ) I
            (L.squareChart (L.attach (i, s)).1 ∘ (L.square (L.attach (i, s)).1).map) p (1, 0) : E)
      rw [hd, hz]
      refine Eq.trans (congrArg _ ?_) (map_smul _ _ _)
      show ((L.strand i).framing : Space) =
        ((bif (L.strand i).up then -(L.strand i).width else (L.strand i).width) / r) •
          (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (flatCoupon corner r h) p (1, 0) : Space)
      rw [RibbonExamples.differential_flatCoupon]
      simp [StepStrand.framing, smul_smul, div_mul_cancel₀ _ hr.ne']

/-- The closed graph of a layout. -/
def graph (hL : L.IsLaidOut I) : ClosedEmbeddedRibbonGraph κ Coupon I M :=
  L.pieces.graph (meets hL)

/-- The picture of the graph of a layout consists of the images of those of its strands and
squares. -/
theorem ofGraph_graph (hL : L.IsLaidOut I) :
    RibbonPicture.ofGraph (graph hL).1 =
      (⋃ i, (((L.strand i).picture : SpacePicture κ Coupon).map (L.strandChart i) :
          RibbonPicture κ Coupon I M).ribbons,
        range fun c => (fun p : Icc (0 : ℝ × ℝ) 1 => L.squareChart c ((L.square c).map p),
          (L.square c).label)) := by
  refine (ChartPieces.ofGraph_graph (meets hL)).trans ?_
  refine Prod.ext (iUnion_congr fun i => ?_) rfl
  exact congrArg (fun P : SpacePicture κ Coupon =>
    (P.map (L.strandChart i) : RibbonPicture κ Coupon I M).ribbons)
      ((L.strand i).picture_arc (L.strandChart i))

/-- The graph of a layout covers the strands and the squares. -/
theorem image_graph (hL : L.IsLaidOut I) :
    (graph hL).1.image =
      (⋃ i, (fun y => L.strandChart i ((L.strand i).point y)) ''
        Icc (L.strand i).lo (L.strand i).hi) ∪
        ⋃ c, (fun p => L.squareChart c ((L.square c).map p)) '' Icc (0 : ℝ × ℝ) 1 := by
  refine (ChartPieces.image_graph (meets hL)).trans (congrArg (· ∪ _) (iUnion_congr fun i => ?_))
  show (fun t => L.strandChart i ((L.strand i).point ((L.strand i).height t))) '' _ = _
  rw [← (L.strand i).bijOn_height.image_eq, image_image]

end StepLayout

end Canon.Skein

end
