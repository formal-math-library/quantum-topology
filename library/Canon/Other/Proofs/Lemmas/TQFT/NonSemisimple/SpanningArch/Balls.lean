import Canon.Other.Proofs.Lemmas.Manifold.Round.Ball
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SpanningArch.Faces

/-!
# Balls cut by the arch

The arch cuts the two unit balls about `(∓2, 0, 0)` and the ball of radius four in one segment
each, and with it they are decorated cobordisms of weight zero from the empty surface to `Ŝ₀`; the
large ball also holds the square as a bare coupon.

## Main definitions

* `Canon.SpanningArch.BallData`, with `leftBall`, `rightBall`, `outerBall`;
* `Canon.SpanningArch.BallData.cobordism`.
-/

noncomputable section

open CategoryTheory Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.SpanningArch

open RoundPants (planePoint couponPoint)
open SphereCurves (sphere₂)
open DecoratedSurface (gradingSphere gradingPoint)

theorem norm_sq_archPoint_sub (x cx : ℝ) :
    ‖archPoint x - planePoint cx 0‖ ^ 2 = (x - cx) ^ 2 + height x ^ 2 := by
  rw [show archPoint x - planePoint cx 0 = planePoint (x - cx) (height x) by
    ext i; fin_cases i <;> simp [archPoint, planePoint], RoundPants.norm_sq_planePoint]

/-- A round ball that the arch cuts in the segment between its two crossings, with or without
the square as a coupon in its interior. -/
structure BallData where
  /-- The abscissa of the centre. -/
  centre : ℝ
  /-- The radius. -/
  radius : ℝ
  crossing : Crossing centre radius
  le_iff : ∀ x, (x - centre) ^ 2 + height x ^ 2 ≤ radius ^ 2 ↔
    x ∈ Icc (crossingAbscissa centre radius 0) (crossingAbscissa centre radius 1)
  /-- The number of coupons. -/
  numCoupons : ℕ
  numCoupons_le : numCoupons ≤ 1
  coupon_lt : 0 < numCoupons → ∀ q, ‖couponPoint q - planePoint centre 0‖ < radius

/-- The ball about `(2, 0, 0)`. -/
def rightBall : BallData where
  centre := 2
  radius := 1
  crossing := crossing_right
  le_iff x := by
    rw [one_pow, sq_add_height_le_one_iff]
    norm_num [crossingAbscissa]
  numCoupons := 0
  numCoupons_le := zero_le_one
  coupon_lt h := absurd h (lt_irrefl 0)

/-- The ball about `(-2, 0, 0)`. -/
def leftBall : BallData where
  centre := -2
  radius := 1
  crossing := crossing_left
  le_iff x := by
    have h := sq_add_height_le_one_iff (-x)
    rw [height_neg, show (-x - 2) ^ 2 = (x - -2) ^ 2 by ring] at h
    rw [one_pow, h]
    norm_num [crossingAbscissa]
    constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]
  numCoupons := 0
  numCoupons_le := zero_le_one
  coupon_lt h := absurd h (lt_irrefl 0)

/-- The ball of radius four, with the coupon. -/
def outerBall : BallData where
  centre := 0
  radius := 4
  crossing := crossing_outer
  le_iff x := by
    rw [sub_zero, show (4 : ℝ) ^ 2 = 16 by norm_num, sq_add_height_le_sixteen_iff]
    norm_num [crossingAbscissa]
  numCoupons := 1
  numCoupons_le := le_rfl
  coupon_lt _ q := by
    obtain ⟨h1, h2⟩ := abs_le.1 (RoundPants.abs_squash_le_one (q.1 - 1 / 2))
    obtain ⟨h3, h4⟩ := abs_le.1 (RoundPants.abs_squash_le_one (q.2 - 1 / 2))
    rw [show planePoint 0 0 = 0 by ext i; fin_cases i <;> simp [planePoint], sub_zero]
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [couponPoint, RoundPants.norm_sq_planePoint]
    nlinarith

namespace BallData

variable (d : BallData)

/-- The segment of the arch in the ball. -/
@[reducible]
def piece : Piece (UnitSphere 2) where
  domain := roundBall (planePoint d.centre 0) d.crossing.pos
  numArcs := 1
  left _ := crossingAbscissa d.centre d.radius 0
  right _ := crossingAbscissa d.centre d.radius 1
  left_lt _ := by simp [crossingAbscissa]; linarith [d.crossing.pos]
  ordered i j h := absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl j)
  mem_iff x := by
    refine Iff.trans ?_ ((d.le_iff x).trans ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩)
    show archPoint x ∈ closedBall (planePoint d.centre 0) d.radius ↔ _
    rw [mem_closedBall, dist_eq_norm, ← norm_sq_archPoint_sub,
      sq_le_sq₀ (norm_nonneg _) d.crossing.pos.le]
  numCoupons := d.numCoupons
  numCoupons_le := d.numCoupons_le
  couponPoint_mem h q := by
    show couponPoint q ∈ closedBall (planePoint d.centre 0) d.radius
    rw [mem_closedBall, dist_eq_norm]
    exact (d.coupon_lt h q).le

/-- The ball as a bordism from the empty surface to the sphere. -/
abbrev bordism : Bordism (ClosedOrientedManifold.empty 2) sphere₂ :=
  roundBallBordism (planePoint d.centre 0) d.crossing.pos

theorem val_outFace (y : UnitSphere 2) :
    d.piece.domain.val (d.bordism.outFace y) =
      planePoint d.centre 0 + d.radius • (y : EuclideanSpace ℝ (Fin 3)) :=
  val_roundBall_collar_zero _ _ y

theorem mdifferentiable_outFace :
    MDifferentiable (𝓡 2) (collarModel 2) (d.bordism.outFace : UnitSphere 2 → _) :=
  (d.piece.domain.isLocalDiffeomorph_collar.contMDiff.comp
    (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)

theorem abscissa_eq (b : Fin 2) :
    d.piece.abscissa 0 ((b : ℕ) : ℝ) = crossingAbscissa d.centre d.radius b := by
  fin_cases b <;> simp [Piece.abscissa]

variable (r : ℕ) [r.AtLeastTwo]

theorem isMarkedEnd_out (b : Fin 2) {p : TangentBundle (𝓡 2) (UnitSphere 2)} {pos : Bool}
    {c : UnrolledWeightModule r} (h1 : p = gradingPoint (![0, 2] b)) (h2 : pos = decide (b = 0))
    (h3 : c = UnrolledWeightModule.highestWeightModule r 0) :
    IsMarkedEnd (d.piece.graph r) d.bordism.outFace p pos c 0 b := by
  subst h1
  exact d.piece.isMarkedEnd_crossing r d.crossing b (d.val_outFace _)
    (fun v ↦ d.piece.differential_val_round d.mdifferentiable_outFace d.val_outFace _ v) rfl
    (d.abscissa_eq b) h2 h3

/-- The ball with its segment, of weight zero. -/
@[reducible]
def cobordism : DecoratedCobordism (DecoratedSurface.empty r) (gradingSphere r 0) where
  bordism := d.bordism
  weight := 0
  graph := d.piece.graph r
  endEquiv := (finProdFinEquiv.symm.trans (Equiv.uniqueProd (Fin 2) (Fin 1))).trans
    (BallArc.endEquiv r)
  isMarkedEnd i b e h := by
    obtain rfl : finProdFinEquiv (i, b) = e := Sum.inr.inj h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨h1, h2, h3⟩ := BallArc.gradingSphere_pointIndex r b
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact ⟨d.isMarkedEnd_out r b h1 h2 h3, h2.symm⟩
  image_inter_boundary := by
    have hoff : 0 < d.piece.numCoupons → ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
        ‖couponPoint q - planePoint d.centre 0‖ ≠ d.radius := fun h q _ ↦ (d.coupon_lt h q).ne
    ext z
    constructor
    · rintro ⟨hz, hb⟩
      rw [d.piece.domain.boundary_eq] at hb
      obtain ⟨⟨y, a⟩, ha, rfl⟩ := hb
      obtain rfl : a = 0 := ha
      exact Or.inr ⟨y, (d.piece.image_inter_sphere r d.crossing (f := d.bordism.outFace)
        d.val_outFace hoff y).1 hz, rfl⟩
    · rintro (⟨x, -, -⟩ | ⟨y, hy, rfl⟩)
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
      · exact ⟨(d.piece.image_inter_sphere r d.crossing (f := d.bordism.outFace)
          d.val_outFace hoff y).2 hy, d.bordism.outFace_mem_boundary _⟩
  omega := d.piece.omega r _
    (((finite_range _).image _).union ((finite_range _).image _))
  omega_inFace f h _ := by
    have : IsEmpty (DecoratedSurface.empty r).Punctured :=
      ⟨fun x ↦ isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x.1⟩
    suffices ∀ w, RelativeCohomologyOne.map f h w = (DecoratedSurface.empty r).omega from this _
    intro w
    obtain ⟨c, rfl⟩ := RelativeCohomologyOne.mk_surjective w
    refine (congrArg RelativeCohomologyOne.mk
      (Subtype.ext (funext fun τ ↦ isEmptyElim (τ (stdSimplex.vertex 0))) :
        (⟨_, RelativeCohomologyOne.cochainPullback_mem_cocycles h c⟩ :
          relativeCocycles _ _ _) = 0)).trans (map_zero _)
  omega_outFace f h hf := d.piece.map_omega_sphere r _ f h d.crossing fun y ↦
    (congrArg d.piece.domain.val (hf y)).trans (d.val_outFace _)
  omega_meridian := d.piece.omega_meridian r _
  admissible x _ := by
    refine Or.inl ⟨Sum.inr 0, ?_, ?_⟩
    · have h := UnrolledWeightModule.projective_highestWeightModule_of_mul (r := r) 0
      rw [Int.cast_zero, zero_mul] at h
      exact h
    · have : PreconnectedSpace d.piece.domain.Space :=
        Subtype.preconnectedSpace
          (convex_closedBall (planePoint d.centre 0) d.radius).isPreconnected
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial

end BallData

end Canon.SpanningArch

end
