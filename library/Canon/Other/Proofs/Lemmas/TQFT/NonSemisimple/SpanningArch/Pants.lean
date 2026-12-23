import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsCobordism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SpanningArch.Balls
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelUnion

/-!
# The pants cut by the arch

Outside the two unit balls the arch cuts the round pants in three segments; with them and the
square as a bare coupon the pants are a decorated cobordism of weight zero from `Ŝ₀ ⊔ Ŝ₀` to `Ŝ₀`.

## Main definitions

* `Canon.SpanningArch.pantsPiece`, `Canon.SpanningArch.pants r`.
-/

noncomputable section

open CategoryTheory Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.SpanningArch

open RoundPants (planePoint couponPoint leftCentre rightCentre)
open DecoratedSurface (gradingSphere gradingPoint)

theorem one_le_sq_add_height_iff (x : ℝ) :
    1 ≤ (x - 2) ^ 2 + height x ^ 2 ↔ x ∉ Ioo (6 / 5 : ℝ) (14 / 5) := by
  constructor
  · intro h hx
    have := (sq_add_height_le_one_iff x).2 ⟨hx.1.le, hx.2.le⟩
    rcases sq_add_height_eq_one (le_antisymm this h) with e | e <;> linarith [hx.1, hx.2]
  · intro hx
    by_contra h
    obtain ⟨h1, h2⟩ := (sq_add_height_le_one_iff x).1 (le_of_not_ge h)
    rcases eq_or_lt_of_le h1 with e | e
    · rw [← e, height_eq_parabola ⟨by norm_num, by norm_num⟩] at h
      norm_num at h
    · rcases eq_or_lt_of_le h2 with e' | e'
      · rw [e', height_eq_parabola ⟨by norm_num, by norm_num⟩] at h
        norm_num at h
      · exact hx ⟨e, e'⟩

/-- The three segments of the arch in the pants, and the square. -/
@[reducible]
def pantsPiece : Piece RoundPants.Boundary where
  domain := RoundPants.domain
  numArcs := 3
  left := ![-16 / 5, -6 / 5, 14 / 5]
  right := ![-14 / 5, 6 / 5, 16 / 5]
  left_lt i := by fin_cases i <;> norm_num
  ordered i j h := by fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> norm_num
  mem_iff x := by
    show archPoint x ∈ RoundPants.region ↔ _
    have hl := norm_sq_archPoint_sub x (-2)
    have hr := norm_sq_archPoint_sub x 2
    have h0 : ‖archPoint x‖ ^ 2 = x ^ 2 + height x ^ 2 := RoundPants.norm_sq_planePoint _ _
    have e := one_le_sq_add_height_iff (-x)
    rw [height_neg, show (-x - 2) ^ 2 = (x - -2) ^ 2 by ring, ← hl] at e
    have e' := one_le_sq_add_height_iff x
    rw [← hr] at e'
    have e0 : ‖archPoint x‖ ≤ 4 ↔ x ∈ Icc (-16 / 5 : ℝ) (16 / 5) := by
      rw [← sq_add_height_le_sixteen_iff x, ← h0]
      constructor <;> intro <;> nlinarith [norm_nonneg (archPoint x)]
    rw [one_le_sq_iff₀ (norm_nonneg _)] at e e'
    rw [RoundPants.mem_region, e0]
    simp only [show leftCentre = planePoint (-2) 0 from rfl,
      show rightCentre = planePoint 2 0 from rfl, e, e']
    constructor
    · rintro ⟨⟨a1, a2⟩, b, c⟩
      simp only [mem_Ioo, not_and, not_lt] at b c
      rcases le_or_gt x (-14 / 5) with h1 | h1
      · exact ⟨0, a1, h1⟩
      rcases le_or_gt x (6 / 5) with h2 | h2
      · refine ⟨1, le_of_not_gt fun h3 ↦ ?_, h2⟩
        simp at h3
        linarith [b (by linarith)]
      · exact ⟨2, c h2, a2⟩
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp at hi <;> simp only [mem_Ioo, not_and, not_lt] <;>
        refine ⟨⟨?_, ?_⟩, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> linarith [hi.1, hi.2]
  numCoupons := 1
  numCoupons_le := le_rfl
  couponPoint_mem _ := RoundPants.couponPoint_mem_region

variable (r : ℕ) [r.AtLeastTwo]

/-- The incoming surface of the pants: two spheres of degree zero. -/
abbrev pantsSource : DecoratedSurface r :=
  (gradingSphere r 0).disjointUnion (gradingSphere r 0)

theorem val_inFace_left (y : UnitSphere 2) :
    pantsPiece.domain.val (RoundPants.bordism.inFace (Sum.inl y)) =
      planePoint (-2) 0 + (1 : ℝ) • (y : EuclideanSpace ℝ (Fin 3)) :=
  (RoundPants.val_inFace_inl y).trans (by rw [one_smul]; rfl)

theorem val_inFace_right (y : UnitSphere 2) :
    pantsPiece.domain.val (RoundPants.bordism.inFace (Sum.inr y)) =
      planePoint 2 0 + (1 : ℝ) • (y : EuclideanSpace ℝ (Fin 3)) :=
  (RoundPants.val_inFace_inr y).trans (by rw [one_smul]; rfl)

theorem val_outFace_large (y : UnitSphere 2) :
    pantsPiece.domain.val (RoundPants.bordism.outFace y) =
      planePoint 0 0 + (4 : ℝ) • (y : EuclideanSpace ℝ (Fin 3)) :=
  (RoundPants.val_outFace y).trans (by ext l; fin_cases l <;> simp [planePoint])

/-- The place of the marked point of each of the six ends. -/
def pantsEnd : Fin 3 × Fin 2 ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin 2 where
  toFun p := ![![.inr 0, .inl (.inl 0)], ![.inl (.inl 1), .inl (.inr 0)],
    ![.inl (.inr 1), .inr 1]] p.1 p.2
  invFun := Sum.elim (Sum.elim ![(0, 1), (1, 0)] ![(1, 1), (2, 0)]) ![(0, 0), (2, 1)]
  left_inv := by rintro ⟨i, b⟩; fin_cases i <;> fin_cases b <;> rfl
  right_inv := by rintro ((j | j) | j) <;> fin_cases j <;> rfl

/-- The free ends as the marked points of the three spheres. -/
def pantsEndEquiv : Fin (3 * 2) ≃
    Fin (pantsSource r).numPoints ⊕ Fin (gradingSphere r 0).numPoints :=
  (finProdFinEquiv.symm.trans pantsEnd).trans
    ((((BallArc.pointIndex r).sumCongr (BallArc.pointIndex r)).trans finSumFinEquiv).sumCongr
      (BallArc.pointIndex r))

theorem pantsEnd_spec (i : Fin 3) (b : Fin 2) :
    Sum.elim
      (Sum.elim
        (fun j ↦ pantsPiece.abscissa i ((b : ℕ) : ℝ) = crossingAbscissa (-2) 1 j ∧
          decide (b = 1) = decide (j = 0))
        (fun j ↦ pantsPiece.abscissa i ((b : ℕ) : ℝ) = crossingAbscissa 2 1 j ∧
          decide (b = 1) = decide (j = 0)))
      (fun j ↦ pantsPiece.abscissa i ((b : ℕ) : ℝ) = crossingAbscissa 0 4 j ∧
        decide (b = 0) = decide (j = 0))
      (pantsEnd (i, b)) := by
  fin_cases i <;> fin_cases b <;>
    simp [pantsEnd, Piece.abscissa, crossingAbscissa, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail] <;> norm_num

theorem isMarkedEnd_pants (i : Fin 3) (b : Fin 2) :
    Sum.elim
      (fun p ↦ IsMarkedEnd (X := (pantsSource r).surface.carrier) (pantsPiece.graph r)
        RoundPants.bordism.inFace ((pantsSource r).point p) ((pantsSource r).sign p)
        ((pantsSource r).colour p) i b ∧ decide (b = 1) = (pantsSource r).sign p)
      (fun p ↦ IsMarkedEnd (X := (gradingSphere r 0).surface.carrier) (pantsPiece.graph r)
        RoundPants.bordism.outFace ((gradingSphere r 0).point p) ((gradingSphere r 0).sign p)
        ((gradingSphere r 0).colour p) i b ∧ decide (b = 0) = (gradingSphere r 0).sign p)
      (pantsEndEquiv r (finProdFinEquiv (i, b))) := by
  have hs := pantsEnd_spec i b
  have he : ∀ p, pantsEndEquiv r p = Sum.map
      (fun j ↦ finSumFinEquiv ((BallArc.pointIndex r).sumCongr (BallArc.pointIndex r) j))
      (BallArc.pointIndex r) (pantsEnd (finProdFinEquiv.symm p)) := fun p ↦ by
    show Equiv.sumCongr _ _ (pantsEnd _) = _
    cases pantsEnd (finProdFinEquiv.symm p) <;> rfl
  rw [he, Equiv.symm_apply_apply]
  generalize pantsEnd (i, b) = j at hs
  rcases j with (j | j) | j <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr] at hs ⊢
  · have h1 := DecoratedSurface.disjointUnion_point_inl (S := gradingSphere r 0)
      (T := gradingSphere r 0) (BallArc.pointIndex r j)
    have h2 := DecoratedSurface.disjointUnion_sign (S := gradingSphere r 0)
      (T := gradingSphere r 0) (Sum.inl (BallArc.pointIndex r j))
    have h3 := DecoratedSurface.disjointUnion_colour (S := gradingSphere r 0)
      (T := gradingSphere r 0) (Sum.inl (BallArc.pointIndex r j))
    obtain ⟨g1, g2, g3⟩ := BallArc.gradingSphere_pointIndex r j
    have key : ∀ (p : TangentBundle (𝓡 2) (pantsSource r).surface.carrier) (pos : Bool)
        (col : UnrolledWeightModule r),
        p = (⟨Sum.inl (gradingPoint (![0, 2] j)).proj, (gradingPoint (![0, 2] j)).2⟩ :
          TangentBundle (𝓡 2) (UnitSphere 2 ⊕ UnitSphere 2)) → pos = decide (j = 0) →
        col = UnrolledWeightModule.highestWeightModule r 0 →
          IsMarkedEnd (X := (pantsSource r).surface.carrier) (pantsPiece.graph r)
            RoundPants.bordism.inFace p pos col i b := by
      rintro _ _ _ rfl rfl rfl
      exact pantsPiece.isMarkedEnd_crossing r (X := (pantsSource r).surface.carrier)
        (face := RoundPants.bordism.inFace) crossing_left j (val_inFace_left _)
        (fun v ↦ (RoundPants.differential_val_inFace_inl _ v).trans (one_smul ℝ _).symm) rfl
        hs.1 rfl rfl
    exact ⟨key _ _ _ (h1.trans (by rw [g1]; rfl)) (h2.trans g2) (h3.trans g3),
      hs.2.trans (h2.trans g2).symm⟩
  · have h1 := DecoratedSurface.disjointUnion_point_inr (S := gradingSphere r 0)
      (T := gradingSphere r 0) (BallArc.pointIndex r j)
    have h2 := DecoratedSurface.disjointUnion_sign (S := gradingSphere r 0)
      (T := gradingSphere r 0) (Sum.inr (BallArc.pointIndex r j))
    have h3 := DecoratedSurface.disjointUnion_colour (S := gradingSphere r 0)
      (T := gradingSphere r 0) (Sum.inr (BallArc.pointIndex r j))
    obtain ⟨g1, g2, g3⟩ := BallArc.gradingSphere_pointIndex r j
    have key : ∀ (p : TangentBundle (𝓡 2) (pantsSource r).surface.carrier) (pos : Bool)
        (col : UnrolledWeightModule r),
        p = (⟨Sum.inr (gradingPoint (![0, 2] j)).proj, (gradingPoint (![0, 2] j)).2⟩ :
          TangentBundle (𝓡 2) (UnitSphere 2 ⊕ UnitSphere 2)) → pos = decide (j = 0) →
        col = UnrolledWeightModule.highestWeightModule r 0 →
          IsMarkedEnd (X := (pantsSource r).surface.carrier) (pantsPiece.graph r)
            RoundPants.bordism.inFace p pos col i b := by
      rintro _ _ _ rfl rfl rfl
      exact pantsPiece.isMarkedEnd_crossing r (X := (pantsSource r).surface.carrier)
        (face := RoundPants.bordism.inFace) crossing_right j (val_inFace_right _)
        (fun v ↦ (RoundPants.differential_val_inFace_inr _ v).trans (one_smul ℝ _).symm) rfl
        hs.1 rfl rfl
    exact ⟨key _ _ _ (h1.trans (by rw [g1]; rfl)) (h2.trans g2) (h3.trans g3),
      hs.2.trans (h2.trans g2).symm⟩
  · obtain ⟨g1, g2, g3⟩ := BallArc.gradingSphere_pointIndex r j
    have key : ∀ (p : TangentBundle (𝓡 2) (gradingSphere r 0).surface.carrier) (pos : Bool)
        (col : UnrolledWeightModule r),
        p = gradingPoint (![0, 2] j) → pos = decide (j = 0) →
        col = UnrolledWeightModule.highestWeightModule r 0 →
          IsMarkedEnd (X := (gradingSphere r 0).surface.carrier) (pantsPiece.graph r)
            RoundPants.bordism.outFace p pos col i b := by
      rintro _ _ _ rfl rfl rfl
      exact pantsPiece.isMarkedEnd_crossing r crossing_outer j (val_outFace_large _)
        (RoundPants.differential_val_outFace _) rfl hs.1 rfl rfl
    exact ⟨key _ _ _ g1 g2 g3, hs.2.trans g2.symm⟩

theorem coupon_off_spheres {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    ‖couponPoint q - planePoint (-2) 0‖ ≠ 1 ∧ ‖couponPoint q - planePoint 2 0‖ ≠ 1 ∧
      ‖couponPoint q - planePoint 0 0‖ ≠ 4 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := RoundPants.couponPoint_bounds hq
  have := RoundPants.squareHalf_le
  have e : ∀ cx : ℝ, ‖couponPoint q - planePoint cx 0‖ ^ 2 =
      (couponPoint q 0 - cx) ^ 2 + couponPoint q 2 ^ 2 := fun cx ↦ by
    rw [show couponPoint q - planePoint cx 0 = planePoint (couponPoint q 0 - cx) (couponPoint q 2)
      by ext i; fin_cases i <;> simp [couponPoint, planePoint], RoundPants.norm_sq_planePoint]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := e (-2); rw [h] at this; nlinarith
  · have := e 2; rw [h] at this; nlinarith
  · have := e 0; rw [h] at this; nlinarith

theorem pants_image_inter_boundary :
    (pantsPiece.graph r).image ∩ (collarModel 2).boundary RoundPants.domain.Space =
      RoundPants.bordism.inFace '' (pantsSource r).points ∪
        RoundPants.bordism.outFace '' (gradingSphere r 0).points := by
  have kl := pantsPiece.image_inter_sphere r crossing_left
    (f := RoundPants.bordism.inFace ∘ Sum.inl) val_inFace_left
    (fun _ _ hq ↦ (coupon_off_spheres hq).1)
  have kr := pantsPiece.image_inter_sphere r crossing_right
    (f := RoundPants.bordism.inFace ∘ Sum.inr) val_inFace_right
    (fun _ _ hq ↦ (coupon_off_spheres hq).2.1)
  have ko := pantsPiece.image_inter_sphere r crossing_outer (f := RoundPants.bordism.outFace)
    val_outFace_large (fun _ _ hq ↦ (coupon_off_spheres hq).2.2)
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    rw [RoundPants.domain.boundary_eq] at hb
    obtain ⟨⟨y, a⟩, ha, rfl⟩ := hb
    obtain rfl : a = 0 := ha
    rcases y with (y | y) | y
    · exact Or.inl ⟨Sum.inl y, (DecoratedSurface.mem_range_sumPoint _ _).2 ((kl y).1 hz), rfl⟩
    · exact Or.inl ⟨Sum.inr y, (DecoratedSurface.mem_range_sumPoint _ _).2 ((kr y).1 hz), rfl⟩
    · exact Or.inr ⟨y, (ko y).1 hz, rfl⟩
  · rintro (⟨y | y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨(kl y).2 ((DecoratedSurface.mem_range_sumPoint _ _).1 hy),
        RoundPants.bordism.inFace_mem_boundary _⟩
    · exact ⟨(kr y).2 ((DecoratedSurface.mem_range_sumPoint _ _).1 hy),
        RoundPants.bordism.inFace_mem_boundary _⟩
    · exact ⟨(ko y).2 hy, RoundPants.bordism.outFace_mem_boundary _⟩

/-- The base points of the pants. -/
abbrev pantsBase : Set RoundPants.domain.Space :=
  RoundPants.bordism.inFace '' range (pantsSource r).basePoint ∪
    RoundPants.bordism.outFace '' range (gradingSphere r 0).basePoint

theorem finite_pantsBase : (pantsBase r).Finite :=
  ((finite_range _).image _).union ((finite_range _).image _)

/-- The pants with their segments and the bare coupon, of weight zero. -/
@[reducible]
def pants : DecoratedCobordism (pantsSource r) (gradingSphere r 0) where
  bordism := RoundPants.bordism
  weight := 0
  graph := pantsPiece.graph r
  endEquiv := pantsEndEquiv r
  isMarkedEnd i b e h := by
    obtain rfl : finProdFinEquiv (i, b) = e := Sum.inr.inj h
    exact isMarkedEnd_pants r i b
  image_inter_boundary := pants_image_inter_boundary r
  omega := pantsPiece.omega r (pantsBase r) (finite_pantsBase r)
  omega_inFace f h hf := by
    refine DecoratedSurface.map_eq_disjointUnion_omega _ f h (fun g hg hgf ↦ ?_)
      fun g hg hgf ↦ ?_
    · refine pantsPiece.map_omega_sphere r _ g hg crossing_left fun y ↦ ?_
      obtain ⟨hy, e⟩ := hgf y
      rw [e]
      exact (congrArg pantsPiece.domain.val (hf _)).trans (val_inFace_left _)
    · refine pantsPiece.map_omega_sphere r _ g hg crossing_right fun y ↦ ?_
      obtain ⟨hy, e⟩ := hgf y
      rw [e]
      exact (congrArg pantsPiece.domain.val (hf _)).trans (val_inFace_right _)
  omega_outFace f h hf := pantsPiece.map_omega_sphere r _ f h crossing_outer fun y ↦
    (congrArg pantsPiece.domain.val (hf y)).trans (val_outFace_large _)
  omega_meridian := pantsPiece.omega_meridian r _
  admissible x _ := by
    refine Or.inl ⟨Sum.inr 0, ?_, ?_⟩
    · have h := UnrolledWeightModule.projective_highestWeightModule_of_mul (r := r) 0
      rw [Int.cast_zero, zero_mul] at h
      exact h
    · have : PreconnectedSpace RoundPants.domain.Space :=
        Subtype.preconnectedSpace RoundPants.isPreconnected_region
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial

end Canon.SpanningArch

end
