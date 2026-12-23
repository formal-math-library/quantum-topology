import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Other.Proofs.Lemmas.Skein.VerticalSegment
import Canon.Other.Proofs.Skein.SkeinCategory

/-!
# Diagrams over the plane in the coordinates of drawings

The slab over the plane and the cube of drawings differ by an affine change of coordinates: left
to right stays, the height is the second coordinate and the second coordinate of the plane points
away from the viewer. Closed graphs of space that stay in the middle half of the cube become
diagrams between no points, lists of ends become points on the axis, and a coupon between two
points on one vertical line becomes a diagram with one coupon.

## Main definitions

* `Canon.Skein.SlabDiagram.slabPoint`: the coordinates in the slab of a point of space.
* `Canon.Skein.SlabDiagram.inSlab`: a closed graph of space as a diagram between no points.
* `Canon.Skein.SlabDiagram.axisPoints`: points on the axis with given colours and directions.
* `Canon.Skein.SlabDiagram.strandCoupon`: one coupon between two upward points.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff
open Canon.Skein.RibbonExamples

namespace Canon.Skein.SlabDiagram

universe u v

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The linear part of the coordinates in the slab. -/
def slabLinear : Space →L[ℝ] Plane × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (!₂[z 0, -z 2], z 1 / 2)
      map_add' := fun p q => by
        refine Prod.ext (PiLp.ext fun i => ?_) ?_
        · fin_cases i <;> simp; ring
        · simp; ring
      map_smul' := fun c p => by
        refine Prod.ext (PiLp.ext fun i => ?_) ?_
        · fin_cases i <;> simp
        · simp; ring }

/-- The linear part of the coordinates of drawings. -/
def spaceLinear : Plane × ℝ →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[w.1 0, 2 * w.2, -(w.1 1)]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp; ring }

/-- The linear part in coordinates. -/
lemma slabLinear_apply (z : Space) : slabLinear z = (!₂[z 0, -z 2], z 1 / 2) := rfl

/-- The inverse linear part in coordinates. -/
lemma spaceLinear_apply (w : Plane × ℝ) : spaceLinear w = !₂[w.1 0, 2 * w.2, -(w.1 1)] := rfl

/-- The two linear parts are inverse. -/
lemma spaceLinear_slabLinear (z : Space) : spaceLinear (slabLinear z) = z := by
  ext i
  fin_cases i <;> simp [spaceLinear_apply, slabLinear_apply]
  ring

/-- The two linear parts are inverse. -/
lemma slabLinear_spaceLinear (w : Plane × ℝ) : slabLinear (spaceLinear w) = w := by
  refine Prod.ext (PiLp.ext fun i => ?_) ?_
  · fin_cases i <;> simp [spaceLinear_apply, slabLinear_apply]
  · simp [spaceLinear_apply, slabLinear_apply]

/-- A point of space in the coordinates of the slab. -/
def slabPoint (z : Space) : Plane × ℝ := (!₂[z 0, -z 2], (z 1 + 1) / 2)

/-- The coordinates are affine. -/
lemma slabPoint_eq : slabPoint = fun z : Space => slabLinear z + ((0 : Plane), (1 / 2 : ℝ)) := by
  funext z
  refine Prod.ext ?_ ?_
  · simp [slabPoint, slabLinear_apply]
  · simp [slabPoint, slabLinear_apply]
    ring

/-- The coordinates are smooth. -/
lemma contMDiff_slabPoint : ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ slabPoint := by
  rw [slabPoint_eq, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (slabLinear.contDiff.add contDiff_const).contMDiff

/-- The coordinates separate points. -/
lemma slabPoint_injective : Function.Injective slabPoint := fun p q h => by
  rw [slabPoint_eq] at h
  rw [← spaceLinear_slabLinear p, add_right_cancel h, spaceLinear_slabLinear]

/-- The differential of the coordinates. -/
lemma mfderiv_slabPoint (z : Space) :
    mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) slabPoint z = slabLinear := by
  rw [slabPoint_eq, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
  exact (slabLinear.hasFDerivAt.add_const _).fderiv

/-- The coordinates are immersed. -/
lemma injective_mfderiv_slabPoint (z : Space) :
    Function.Injective (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) slabPoint z) := by
  rw [mfderiv_slabPoint]
  exact Function.LeftInverse.injective spaceLinear_slabLinear

/-- A map that is the inverse linear part and a translation is smooth, injective and immersed and
undoes the coordinates of vectors. -/
lemma space_map_spec {f : Plane × ℝ → Space} (hf : ∀ w, f w = spaceLinear w + !₂[0, -1, 0]) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ f ∧ Function.Injective f ∧
      (∀ w, mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) f w = spaceLinear) ∧
      (∀ w, Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) f w)) ∧
      f ∘ slabPoint = id := by
  obtain rfl : f = fun w => spaceLinear w + !₂[0, -1, 0] := funext hf
  have hinj : Function.Injective spaceLinear :=
    Function.LeftInverse.injective slabLinear_spaceLinear
  have hd : ∀ w : Plane × ℝ, mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
      (fun w => spaceLinear w + !₂[0, -1, 0]) w = spaceLinear := fun w => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact (spaceLinear.hasFDerivAt.add_const _).fderiv
  refine ⟨?_, fun p q h => hinj (add_right_cancel h), hd, fun w => ?_, funext fun z => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (spaceLinear.contDiff.add contDiff_const).contMDiff
  · rw [hd]
    exact hinj
  · ext i
    fin_cases i <;> simp [slabPoint, spaceLinear_apply]
    ring

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane}

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Over no points there are no lines. -/
lemma column_eq_empty (Coupon : List (TangleEnd V) → List (TangleEnd V) → Type v) (hX : X.size = 0)
    (J : Set ℝ) : X.column Coupon J = (∅, ∅) :=
  Prod.ext (Set.eq_empty_iff_forall_notMem.2 fun _ ⟨i, _⟩ => (Fin.cast hX i).elim0) rfl

/-- A closed graph of space in the middle half of the cube, as a diagram between no points. -/
def inSlab (hX : X.size = 0) (hY : Y.size = 0)
    (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space)
    (hT : ∀ z ∈ (RibbonPicture.ofGraph T.1).points, |z 1| ≤ 1 / 2) : SkeinDiagram X Y where
  graph := (T.map contMDiff_slabPoint slabPoint_injective injective_mfderiv_slabPoint).1
  free_end := fun _ _ e _ => (Fin.cast T.2 e).elim0
  collar := by
    refine ⟨1 / 8, by norm_num, by norm_num, ?_⟩
    have hz : ∀ z ∈ (RibbonPicture.ofGraph T.1).points,
        (slabPoint z).2 ∈ Ioo (1 / 8 : ℝ) (1 - 1 / 8) := fun z h => by
      have := abs_le.1 (hT z h)
      show (z 1 + 1) / 2 ∈ Ioo (1 / 8 : ℝ) (1 - 1 / 8)
      constructor <;> linarith
    rw [column_eq_empty _ hX, column_eq_empty _ hY]
    erw [T.1.ofGraph_map contMDiff_slabPoint slabPoint_injective injective_mfderiv_slabPoint]
    refine Prod.ext ((Set.eq_empty_iff_forall_notMem.2 ?_).trans (Set.union_empty _).symm)
      ((Set.eq_empty_iff_forall_notMem.2 ?_).trans (Set.union_empty _).symm)
    · rintro _ ⟨⟨d, hd, rfl⟩, h⟩
      exact h (hz _ (.inl ⟨d, hd, rfl⟩))
    · rintro _ ⟨⟨c, hc, rfl⟩, q, h⟩
      exact h (hz _ (.inr (mem_iUnion₂.2 ⟨c, hc, mem_range_self q⟩)))

/-- The picture of that diagram. -/
lemma inSlab_picture (hX : X.size = 0) (hY : Y.size = 0)
    (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space)
    (hT : ∀ z ∈ (RibbonPicture.ofGraph T.1).points, |z 1| ≤ 1 / 2) :
    (inSlab hX hY T hT).picture = (RibbonPicture.ofGraph T.1).map slabPoint :=
  T.1.ofGraph_map contMDiff_slabPoint slabPoint_injective injective_mfderiv_slabPoint

/-- A map that undoes the coordinates takes the picture back to that of the graph. -/
lemma map_inSlab_picture (hX : X.size = 0) (hY : Y.size = 0)
    (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space)
    (hT : ∀ z ∈ (RibbonPicture.ofGraph T.1).points, |z 1| ≤ 1 / 2) {f : Plane × ℝ → Space}
    (hf : ∀ w, f w = spaceLinear w + !₂[0, -1, 0]) :
    (inSlab hX hY T hT).picture.map f = RibbonPicture.ofGraph T.1 := by
  obtain ⟨hs, -, -, -, hid⟩ := space_map_spec hf
  rw [inSlab_picture, RibbonPicture.map_map _ (contMDiff_slabPoint.mdifferentiable (by simp))
    (hs.mdifferentiable (by simp)), hid]
  simp [RibbonPicture.map, RibbonPicture.ribbons, RibbonPicture.coupons, tangentMap_id]

variable {κ : Type u}

/-- The place of the end number `i` of `n` on the axis. -/
def axisPlace (n : ℕ) (i : Fin n) : ℝ := 2 * ((i : ℕ) + 1) / (n + 1) - 1

/-- The places increase. -/
lemma axisPlace_strictMono (n : ℕ) : StrictMono (axisPlace n) := fun i j h => by
  have : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 h
  unfold axisPlace
  gcongr

/-- The places are between the sides. -/
lemma abs_axisPlace_lt (n : ℕ) (i : Fin n) : |axisPlace n i| < 1 := by
  have h : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [abs_lt]
  unfold axisPlace
  constructor
  · have : 0 < 2 * ((i : ℕ) + 1 : ℝ) / (n + 1) := by positivity
    linarith
  · have : 2 * ((i : ℕ) + 1 : ℝ) / (n + 1) < 2 := by
      rw [div_lt_iff₀ hn]
      linarith
    linarith

/-- Points on the axis with the given colours and directions, from left to right, each framed to
the left of its direction. -/
def axisPoints (l : List (TangleEnd κ)) : SkeinObject κ (𝓡 2) Plane where
  size := l.length
  point := fun i => ⟨!₂[axisPlace l.length i, 0],
    (if (l.get i).2 then -EuclideanSpace.single 0 1 else EuclideanSpace.single 0 1 : Plane)⟩
  injective_proj := fun i j h =>
    (axisPlace_strictMono _).injective (by simpa using congrArg (fun p : Plane => p 0) h)
  framing_ne_zero := fun i => by
    have h : (EuclideanSpace.single 0 1 : Plane) ≠ 0 := fun h => by
      simpa using congrArg (fun v : Plane => v 0) h
    show (if _ then _ else _ : Plane) ≠ 0
    split_ifs
    exacts [neg_ne_zero.2 h, h]
  colour := fun i => (l.get i).1
  upward := fun i => (l.get i).2

/-- The upward framed point in the middle of the axis. -/
def middlePoint : TangentBundle (𝓡 2) Plane := ⟨!₂[0, 0], (-EuclideanSpace.single 0 1 : Plane)⟩

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- A single upward point is in the middle. -/
lemma axisPoints_single (a : κ) (i : Fin (axisPoints [(a, true)]).size) :
    (axisPoints [(a, true)]).point i = middlePoint := by
  obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
  show (⟨!₂[axisPlace 1 ⟨0, Nat.one_pos⟩, 0], (-EuclideanSpace.single 0 1 : Plane)⟩ :
    TangentBundle (𝓡 2) Plane) = middlePoint
  rw [show axisPlace 1 ⟨0, Nat.one_pos⟩ = 0 by norm_num [axisPlace]]
  rfl

/-- The square of the coupon on the middle strand. -/
def middleSquare (q : ℝ × ℝ) : Plane × ℝ :=
  slabPoint (flatCoupon !₂[-1 / 2, -1 / 2, 0] 1 1 q)

/-- The square in coordinates. -/
lemma middleSquare_apply (q : ℝ × ℝ) : middleSquare q = (!₂[q.1 - 1 / 2, 0], 1 / 4 + q.2 / 2) := by
  refine Prod.ext (PiLp.ext fun i => ?_) ?_
  · fin_cases i <;> simp [middleSquare, slabPoint, flatCoupon_apply]; ring
  · simp [middleSquare, slabPoint, flatCoupon_apply]
    ring

/-- The differential of the square. -/
lemma differential_middleSquare (q w : ℝ × ℝ) :
    differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ)) middleSquare q w =
      ((!₂[w.1, 0] : Plane), w.2 / 2) := by
  show mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ)) (slabPoint ∘ flatCoupon !₂[-1 / 2, -1 / 2, 0] 1 1)
    q w = _
  rw [mfderiv_comp q (contMDiff_slabPoint.mdifferentiable (by simp) _)
    ((contDiff_flatCoupon _ 1 1).contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) q)]
  show mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) slabPoint _
    (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (flatCoupon !₂[-1 / 2, -1 / 2, 0] 1 1) q w) = _
  rw [mfderiv_slabPoint, differential_flatCoupon, one_mul, one_mul]
  erw [slabLinear_apply]
  simp
  rfl

/-- The square lies at the middle heights. -/
lemma middleSquare_height {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    (middleSquare q).2 ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨h1, h2⟩ : 0 ≤ q.2 ∧ q.2 ≤ 1 := ⟨hq.1.2, hq.2.2⟩
  rw [middleSquare_apply]
  constructor <;> simp <;> linarith

variable {a b : V}

/-- A coupon between two upward ribbons over the middle point, coloured `a` below and `b`
above. -/
def strandGraph (f : CouponColour V [(a, true)] [(b, true)]) :
    EmbeddedRibbonGraph V (CouponColour V) ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ) where
  numLoops := 0
  numEdges := 2
  numCoupons := 1
  numEnds := 2
  loop i := i.elim0
  edge := ![VerticalSegment.segment middlePoint 0 (1 / 4),
    VerticalSegment.segment middlePoint (3 / 4) (1 / 4)]
  coupon _ := middleSquare
  loopColour i := i.elim0
  edgeColour := ![a, b]
  label _ := ⟨[(a, true)], [(b, true)], f⟩
  endpoint :=
    { toFun := fun q =>
        if q.1 = 0 then (if q.2 = 0 then .inr 0 else .inl ⟨0, .inl ⟨0, Nat.one_pos⟩⟩)
        else (if q.2 = 0 then .inl ⟨0, .inr ⟨0, Nat.one_pos⟩⟩ else .inr 1)
      invFun := Sum.elim (fun z => z.2.elim (fun _ => (0, 1)) fun _ => (1, 0))
        fun e => (e, e)
      left_inv := by rintro ⟨i, b⟩; fin_cases i <;> fin_cases b <;> rfl
      right_inv := by
        rintro (⟨c, i | i⟩ | e)
        · obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
          obtain rfl := Subsingleton.elim c 0
          rfl
        · obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
          obtain rfl := Subsingleton.elim c 0
          rfl
        · fin_cases e <;> rfl }
  isFramedLinkBand := FramedLink.isFramedLinkBand_elim0
  smooth_edge := Fin.forall_fin_two.2 ⟨(VerticalSegment.contMDiff_segment _ _ _).contMDiffOn,
    (VerticalSegment.contMDiff_segment _ _ _).contMDiffOn⟩
  independent_edge := by
    have h : ∀ lo : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
        ![(mfderivWithin 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ))
          (fun u => (VerticalSegment.segment middlePoint lo (1 / 4) u).proj) (Icc 0 1) t (1 : ℝ) :
            Plane × ℝ), (VerticalSegment.segment middlePoint lo (1 / 4) t).2] := fun lo t ht => by
      rw [VerticalSegment.segment_velocity middlePoint lo (1 / 4) ht]
      refine LinearIndependent.pair_iff.2 fun x y h => ?_
      have h1 : x • (0 : Plane) + y • (-EuclideanSpace.single 0 1 : Plane) = 0 := congrArg Prod.fst
          h
      have h2 : x * (1 / 4) + y * 0 = 0 := congrArg Prod.snd h
      simp at h1 h2
      exact ⟨h2, h1⟩
    exact Fin.forall_fin_two.2 ⟨h _, h _⟩
  smooth_coupon _ := contMDiff_slabPoint.comp (contDiff_flatCoupon _ 1 1).contMDiff
  immersed_coupon _ q _ := fun w w' e => by
    rw [differential_middleSquare, differential_middleSquare] at e
    simp [Prod.ext_iff] at e
    exact Prod.ext e.1 e.2
  injOn_edge := by
    rintro ⟨i, t⟩ ht ⟨j, s⟩ hs e
    have e' := congrArg Prod.snd e
    simp only [mem_ofPred_eq, mem_Icc] at ht hs
    fin_cases i <;> fin_cases j <;> norm_num [VerticalSegment.segment] at e' ⊢ <;>
      first
        | linarith
  injOn_coupon _ _ _ _ e := Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
    (flatCoupon_injective _ one_ne_zero one_ne_zero (slabPoint_injective e))
  loop_ne_edge i := i.elim0
  loop_notMem_coupon i := i.elim0
  edge_notMem_coupon := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    all_goals
      rintro t ⟨ht, ht'⟩ c ⟨q, hq, e⟩
      have hl := middleSquare_height hq
      rw [show (middleSquare q).2 = _ from congrArg Prod.snd e] at hl
      simp [VerticalSegment.segment] at hl
      linarith [hl.1, hl.2]
  end_notMem_coupon i e x he c := by
    rintro ⟨q, hq, e'⟩
    have hl := middleSquare_height hq
    rw [show (middleSquare q).2 = _ from congrArg Prod.snd e'] at hl
    fin_cases i <;> fin_cases e <;> (try cases he) <;>
      norm_num [VerticalSegment.segment] at hl
  attached i e c p he := by
    obtain rfl := Subsingleton.elim c (0 : Fin 1)
    fin_cases i <;> fin_cases e <;> try cases he
    · refine ⟨rfl, rfl, ?_, 1 / 2, -1, by simp [CouponLabel.portEnd], by norm_num, ?_, ?_⟩
      · simp [VerticalSegment.segment, CouponLabel.portPoint, middleSquare_apply, middlePoint]
        norm_num
      · rw [differential_middleSquare]
        refine (VerticalSegment.segment_velocity middlePoint 0 (1 / 4)
          (by simp : (((1 : Fin 2) : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1)).trans ?_
        refine Prod.ext (PiLp.ext fun j => ?_) ?_
        · fin_cases j <;> simp
        · norm_num
      · rw [differential_middleSquare]
        show ((-EuclideanSpace.single 0 1 : Plane), (0 : ℝ)) = (-1 : ℝ) • (_ : Plane × ℝ)
        refine Prod.ext (PiLp.ext fun j => ?_) ?_
        · fin_cases j <;> simp
        · simp
    · refine ⟨rfl, rfl, ?_, 1 / 2, -1, by simp [CouponLabel.portEnd], by norm_num, ?_, ?_⟩
      · simp [VerticalSegment.segment, CouponLabel.portPoint, middleSquare_apply, middlePoint]
        norm_num
      · rw [differential_middleSquare]
        refine (VerticalSegment.segment_velocity middlePoint (3 / 4) (1 / 4)
          (by simp : (((0 : Fin 2) : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1)).trans ?_
        refine Prod.ext (PiLp.ext fun j => ?_) ?_
        · fin_cases j <;> simp
        · norm_num
      · rw [differential_middleSquare]
        show ((-EuclideanSpace.single 0 1 : Plane), (0 : ℝ)) = (-1 : ℝ) • (_ : Plane × ℝ)
        refine Prod.ext (PiLp.ext fun j => ?_) ?_
        · fin_cases j <;> simp
        · simp

/-- The upward ribbons over the middle point at the heights in `J`. -/
def middleRibbons (a : κ) (J : Set ℝ) :
    Set (RibbonPoint κ ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)) :=
  {d | ∃ h ∈ J, ∃ r : ℝ, 0 < r ∧ d = (⟨(middlePoint.proj, h), (middlePoint.2, (0 : ℝ))⟩,
    ⟨(middlePoint.proj, h), ((0 : Plane), r)⟩, a)}

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The column of a single upward point. -/
lemma column_single (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v) (a : κ) (J : Set ℝ)
    :
    (axisPoints [(a, true)]).column Coupon J = (middleRibbons a J, ∅) := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) rfl
  · rintro ⟨i, h, hh, r, hr, rfl⟩
    refine ⟨h, hh, r, hr, ?_⟩
    rw [axisPoints_single]
    obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    rfl
  · rintro ⟨h, hh, r, hr, rfl⟩
    refine ⟨⟨0, Nat.one_pos⟩, h, hh, r, hr, ?_⟩
    rw [axisPoints_single]
    rfl

/-- The picture of the coupon on the strand. -/
lemma strandGraph_picture (f : CouponColour V [(a, true)] [(b, true)]) :
    RibbonPicture.ofGraph (strandGraph f) =
      (middleRibbons a (Icc 0 (1 / 4)) ∪ middleRibbons b (Icc (3 / 4) 1),
        {(fun q : Icc (0 : ℝ × ℝ) 1 => middleSquare q, ⟨[(a, true)], [(b, true)], f⟩)}) := by
  let lo : Fin 2 → ℝ := ![0, 3 / 4]
  have he : ∀ i : Fin 2,
      (strandGraph f).edge i = VerticalSegment.segment middlePoint (lo i) (1 / 4) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have hpt : ∀ (i : Fin 2) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ,
      (((strandGraph f).band (Sum.inr i) t, (⟨(strandGraph f).curve (Sum.inr i) t,
        r • (strandGraph f).velocity (Sum.inr i) t⟩ : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)),
          (strandGraph f).strandColour (Sum.inr i)) :
        RibbonPoint V ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)) =
      (⟨(middlePoint.proj, lo i + 1 / 4 * t), (middlePoint.2, (0 : ℝ))⟩,
        ⟨(middlePoint.proj, lo i + 1 / 4 * t), ((0 : Plane), r * (1 / 4))⟩, ![a, b] i) := by
    intro i t ht r
    show ((strandGraph f).edge i t, (⟨((strandGraph f).edge i t).proj, r • _⟩ :
      TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)), ![a, b] i) = _
    rw [EmbeddedRibbonGraph.velocity]
    have hv : (strandGraph f).curve (Sum.inr i) =
        fun u => (VerticalSegment.segment middlePoint (lo i) (1 / 4) u).proj :=
      funext fun u => congrArg (fun F => (F u).proj) (he i)
    rw [hv]
    erw [he]
    erw [VerticalSegment.segment_velocity middlePoint (lo i) (1 / 4) ht]
    refine Prod.ext rfl (Prod.ext (congrArg (Bundle.TotalSpace.mk (_, _)) ?_) rfl)
    exact Prod.ext (smul_zero r) rfl
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩)
    (Set.ext fun x => ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(0 : Fin 1), h.symm⟩⟩)
  · rintro ⟨i | i, t, ht, r, hr, rfl⟩
    · exact i.elim0
    rw [hpt i t ht r]
    obtain ⟨ht0, ht1⟩ : 0 ≤ t ∧ t ≤ 1 := ht
    change Fin 2 at i
    fin_cases i
    · exact .inl ⟨_,
          ⟨by simp [lo]; linarith, by simp [lo]; linarith⟩, r * (1 / 4), by linarith, rfl⟩
    · exact .inr ⟨_,
          ⟨by simp [lo]; linarith, by simp [lo]; linarith⟩, r * (1 / 4), by linarith, rfl⟩
  · rintro (⟨h, hh, r, hr, rfl⟩ | ⟨h, hh, r, hr, rfl⟩)
    · refine ⟨Sum.inr (0 : Fin 2), 4 * h, ⟨by linarith [hh.1], by linarith [hh.2]⟩, 4 * r,
        by linarith, ?_⟩
      rw [hpt (0 : Fin 2) (4 * h) ⟨by linarith [hh.1], by linarith [hh.2]⟩]
      exact VerticalSegment.point_congr _ _ _ (by simp [lo]) (by ring)
    · refine ⟨Sum.inr (1 : Fin 2), 4 * h - 3, ⟨by linarith [hh.1], by linarith [hh.2]⟩, 4 * r,
        by linarith, ?_⟩
      rw [hpt (1 : Fin 2) (4 * h - 3) ⟨by linarith [hh.1], by linarith [hh.2]⟩]
      exact VerticalSegment.point_congr _ _ _ (by simp [lo]; ring) (by ring)

/-- A coupon between two upward points. -/
def strandCoupon (f : CouponColour V [(a, true)] [(b, true)]) :
    SkeinDiagram (axisPoints [(a, true)]) (axisPoints [(b, true)]) where
  graph := strandGraph f
  free_end i e _ he := by
    fin_cases i <;> fin_cases e <;> try cases he
    · exact Or.inl (by simp [strandGraph, VerticalSegment.segment])
    · exact Or.inr (show (3 / 4 : ℝ) + 1 / 4 * ((1 : ℕ) : ℝ) = 1 by norm_num)
  collar := by
    refine ⟨1 / 8, by norm_num, by norm_num, ?_⟩
    rw [strandGraph_picture, column_single, column_single]
    refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) ?_
    · rintro ⟨⟨h, hh, r, hr, rfl⟩ | ⟨h, hh, r, hr, rfl⟩, hn⟩
      · refine .inl ⟨h, ⟨hh.1, ?_⟩, r, hr, rfl⟩
        by_contra h'
        exact hn ⟨not_le.1 h', show h < 1 - 1 / 8 by linarith [hh.2]⟩
      · refine .inr ⟨h, ⟨?_, hh.2⟩, r, hr, rfl⟩
        by_contra h'
        exact hn ⟨show 1 / 8 < h by linarith [hh.1], not_le.1 h'⟩
    · rintro (⟨h, hh, r, hr, rfl⟩ | ⟨h, hh, r, hr, rfl⟩)
      · exact ⟨.inl ⟨h, ⟨hh.1, by linarith [hh.2]⟩, r, hr, rfl⟩,
          fun h' => absurd h'.1 (not_lt.2 hh.2)⟩
      · exact ⟨.inr ⟨h, ⟨by linarith [hh.1], hh.2⟩, r, hr, rfl⟩,
          fun h' => absurd h'.2 (not_lt.2 hh.1)⟩
    · refine (Set.eq_empty_iff_forall_notMem.2 ?_).trans (Set.union_empty _).symm
      rintro _ ⟨rfl, q, h⟩
      have := middleSquare_height q.2
      exact h ⟨by linarith [this.1], by linarith [this.2]⟩

end Canon.Skein.SlabDiagram

end
