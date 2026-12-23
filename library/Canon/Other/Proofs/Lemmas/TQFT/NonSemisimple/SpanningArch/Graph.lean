import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SpanningArch.Profile

/-!
# The pieces of the arch in a collared domain

The part of the arch in a collared domain of space consists of segments over intervals of the
line, coloured by `V₀` and framed parallel to the vertical plane; a domain may also hold the square
of the round pants as a coupon without ends.

## Main definitions

* `Canon.SpanningArch.Piece`, `Canon.SpanningArch.Piece.graph`.
-/

noncomputable section

open Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.SpanningArch

open RoundPants (planePoint couponPoint squareHalf)

/-- The point of the arch over `x`. -/
def archPoint (x : ℝ) : EuclideanSpace ℝ (Fin 3) := planePoint x (height x)

/-- The tangent of the arch over `x`. -/
def archTangent (x : ℝ) : EuclideanSpace ℝ (Fin 3) := planePoint 1 (deriv height x)

theorem contDiff_archPoint : ContDiff ℝ ∞ archPoint :=
  RoundPants.contDiff_planePoint contDiff_id contDiff_height

theorem hasDerivAt_archPoint (x : ℝ) : HasDerivAt archPoint (archTangent x) x :=
  RoundPants.hasDerivAt_planePoint (hasDerivAt_id' x)
    (contDiff_height.differentiable (by simp) x).hasDerivAt

theorem contDiff_archFraming : ContDiff ℝ ∞ fun x ↦ planeFraming (archTangent x) := by
  simp only [archTangent, RoundPants.planeFraming_planePoint]
  exact RoundPants.contDiff_planePoint
    ((contDiff_infty_iff_deriv.1 contDiff_height).2.neg) contDiff_const

theorem linearIndependent_archFraming (x : ℝ) :
    LinearIndependent ℝ ![archTangent x, planeFraming (archTangent x)] := by
  refine LinearIndependent.pair_iff.2 fun a b h ↦ ?_
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  simp only [archTangent, RoundPants.planeFraming_planePoint] at h0 h2
  simp [planePoint] at h0 h2
  have hb : b * (1 + deriv height x ^ 2) = 0 := by linear_combination h2 - deriv height x * h0
  have : b = 0 := (mul_eq_zero.1 hb).resolve_right (by positivity)
  subst this
  exact ⟨by linarith, rfl⟩

theorem injective_archPoint : Injective archPoint := fun _ _ h ↦
  (RoundPants.planePoint_inj.1 h).1

/-- The arch avoids the square of the pants. -/
theorem archPoint_ne_couponPoint (x : ℝ) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    archPoint x ≠ couponPoint q := fun h ↦ by
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := RoundPants.couponPoint_bounds hq
  rw [← h] at h1 h2 h3
  simp only [archPoint, RoundPants.planePoint_zero, RoundPants.planePoint_two] at h1 h2 h3
  have e : height x = 1 := by
    rw [height, sideWeight_of_le (by linarith), sideWeight_of_le (x := -x) (by linarith)]
    ring
  linarith [RoundPants.squareHalf_le]

/-- The function whose zeros in the upper half plane `y = 0` are the arch. -/
def archFunction (v : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((v 2 - height (v 0) : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I

theorem contDiff_archFunction : ContDiff ℝ ∞ archFunction := by
  unfold archFunction
  have := contDiff_height
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) ↦ height (v 0) :=
    contDiff_height.comp (by fun_prop)
  have := Complex.ofRealCLM.contDiff (n := ∞)
  exact ((Complex.ofRealCLM.contDiff.comp ((by fun_prop : ContDiff ℝ ∞
    fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2).sub h))).add
      ((Complex.ofRealCLM.contDiff.comp (by fun_prop)).mul contDiff_const)

theorem archFunction_eq_zero {v : EuclideanSpace ℝ (Fin 3)} :
    archFunction v = 0 ↔ v = archPoint (v 0) := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [archFunction] at hre him
    ext i
    fin_cases i <;> simp [archPoint, planePoint] <;> linarith
  · intro h
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) h
    have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) h
    simp [archPoint, planePoint] at h1 h2
    simp [archFunction, h1, h2]

theorem archFunction_archPoint (x : ℝ) : archFunction (archPoint x) = 0 :=
  archFunction_eq_zero.2 (by simp [archPoint, planePoint])

/-- Along the vertical and the transversal direction the function runs through the plane. -/
theorem surjective_fderiv_archFunction (v : EuclideanSpace ℝ (Fin 3)) :
    Surjective (fderiv ℝ archFunction v) := by
  have hd := ((contDiff_archFunction.differentiable (by simp)) v).hasFDerivAt
  have h2 : fderiv ℝ archFunction v (EuclideanSpace.single 2 1) = 1 := by
    refine (hd.hasLineDerivAt _).unique ?_
    have e : HasDerivAt (fun t : ℝ ↦ ((v 2 + t - height (v 0) : ℝ) : ℂ) +
        ((v 1 : ℝ) : ℂ) * Complex.I) 1 0 := by
      simpa using ((((hasDerivAt_id' (0 : ℝ)).const_add (v 2)).sub_const
        (height (v 0))).ofReal_comp).add_const (((v 1 : ℝ) : ℂ) * Complex.I)
    refine e.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    simp [archFunction]
  have h1 : fderiv ℝ archFunction v (EuclideanSpace.single 1 1) = Complex.I := by
    refine (hd.hasLineDerivAt _).unique ?_
    have e : HasDerivAt (fun t : ℝ ↦ ((v 2 - height (v 0) : ℝ) : ℂ) +
        ((v 1 + t : ℝ) : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_add (v 1)).ofReal_comp.mul_const
        Complex.I).const_add ((v 2 - height (v 0) : ℝ) : ℂ)
    refine e.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    simp [archFunction]
  intro w
  refine ⟨w.re • EuclideanSpace.single 2 1 + w.im • EuclideanSpace.single 1 1, ?_⟩
  rw [map_add, map_smul, map_smul, h1, h2]
  apply Complex.ext <;> simp

variable (r : ℕ) [r.AtLeastTwo]

/-- The coupon without ends of the pants between spheres of degree zero. -/
abbrev bareLabel : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  UnrolledWeightModule.lineFusionLabel r [] [] rfl

/-- The part of the arch in a domain: segments over ordered intervals, and at most one coupon, the
square of the round pants. -/
structure Piece (B : Type) [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B] where
  /-- The domain. -/
  domain : CollaredDomain 2 B
  /-- The number of segments. -/
  numArcs : ℕ
  /-- The left ends of the intervals. -/
  left : Fin numArcs → ℝ
  /-- The right ends of the intervals. -/
  right : Fin numArcs → ℝ
  left_lt : ∀ i, left i < right i
  ordered : ∀ i j, i < j → right i < left j
  mem_iff : ∀ x, archPoint x ∈ domain.carrier ↔ ∃ i, x ∈ Icc (left i) (right i)
  /-- The number of coupons. -/
  numCoupons : ℕ
  numCoupons_le : numCoupons ≤ 1
  couponPoint_mem : 0 < numCoupons → ∀ q, couponPoint q ∈ domain.carrier

namespace Piece

variable {r} {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
  [IsManifold (𝓡 2) ∞ B] [Nonempty B] (P : Piece B)

/-- The abscissa at a parameter of a segment. -/
def abscissa (i : Fin P.numArcs) (t : ℝ) : ℝ := P.left i + t * (P.right i - P.left i)

omit [IsManifold (𝓡 2) ∞ B] [Nonempty B] in
theorem abscissa_mem (i : Fin P.numArcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.abscissa i t ∈ Icc (P.left i) (P.right i) := by
  have := P.left_lt i
  constructor <;> simp only [abscissa] <;> nlinarith [ht.1, ht.2]

omit [IsManifold (𝓡 2) ∞ B] [Nonempty B] in
theorem exists_abscissa_eq (i : Fin P.numArcs) {x : ℝ} (hx : x ∈ Icc (P.left i) (P.right i)) :
    ∃ t ∈ Icc (0 : ℝ) 1, P.abscissa i t = x := by
  have := P.left_lt i
  refine ⟨(x - P.left i) / (P.right i - P.left i),
    ⟨div_nonneg (by linarith [hx.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hx.2])⟩, ?_⟩
  rw [abscissa, div_mul_cancel₀ _ (by linarith : P.right i - P.left i ≠ 0)]
  ring

omit [IsManifold (𝓡 2) ∞ B] [Nonempty B] in
theorem archPoint_abscissa_mem (i : Fin P.numArcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    archPoint (P.abscissa i t) ∈ P.domain.carrier :=
  (P.mem_iff _).2 ⟨i, P.abscissa_mem i ht⟩

omit [IsManifold (𝓡 2) ∞ B] [Nonempty B] in
theorem abscissa_injOn : InjOn (fun p : Fin P.numArcs × ℝ ↦ P.abscissa p.1 p.2)
    {p | p.2 ∈ Icc (0 : ℝ) 1} := by
  rintro ⟨i, s⟩ hs ⟨j, t⟩ ht h
  have hi := P.abscissa_mem i hs
  have hj := P.abscissa_mem j ht
  simp only at h
  rw [h] at hi
  obtain rfl : i = j := by
    rcases lt_trichotomy i j with l | e | l
    · linarith [P.ordered i j l, hi.2, hj.1]
    · exact e
    · linarith [P.ordered j i l, hi.1, hj.2]
  have := P.left_lt i
  refine Prod.ext rfl (mul_right_cancel₀ (sub_ne_zero.2 this.ne') ?_)
  simpa [abscissa] using h

/-- A segment with its framing. -/
def band (i : Fin P.numArcs) (t : ℝ) : TangentBundle (collarModel 2) P.domain.Space :=
  P.domain.lift (archPoint (P.abscissa i t)) (planeFraming (archTangent (P.abscissa i t)))

omit [IsManifold (𝓡 2) ∞ B] in
theorem val_band {i : Fin P.numArcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.domain.val (P.band i t).proj = archPoint (P.abscissa i t) :=
  P.domain.val_lift_proj (P.archPoint_abscissa_mem i ht) _

theorem differential_val_band {i : Fin P.numArcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    differential (collarModel 2) (𝓡 3) P.domain.val (P.band i t).proj (P.band i t).2 =
      planeFraming (archTangent (P.abscissa i t)) :=
  P.domain.differential_val_lift (P.archPoint_abscissa_mem i ht) _

theorem differential_val_velocity {i : Fin P.numArcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    differential (collarModel 2) (𝓡 3) P.domain.val (P.band i t).proj
      (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (P.band i s).proj) (Icc 0 1) t (1 : ℝ)) =
        (P.right i - P.left i) • archTangent (P.abscissa i t) := by
  have hc : ContDiffOn ℝ ∞ (fun s ↦ archPoint (P.abscissa i s)) (Icc 0 1) :=
    (contDiff_archPoint.comp (by unfold abscissa; fun_prop)).contDiffOn
  refine (P.domain.differential_val_mfderivWithin hc (fun s hs ↦ P.archPoint_abscissa_mem i hs)
    (uniqueDiffOn_Icc one_pos) ht).trans ?_
  have hd : HasDerivAt (P.abscissa i) (P.right i - P.left i) t :=
    (((hasDerivAt_id' t).mul_const _).const_add (P.left i)).congr_deriv (by simp)
  exact ((hasDerivAt_archPoint _).scomp t hd).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc one_pos t ht)

theorem linearIndependent_band {i : Fin P.numArcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (P.band i s).proj)
      (Icc 0 1) t (1 : ℝ) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      (P.band i t).2] := by
  refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
  have h := congrArg (differential (collarModel 2) (𝓡 3) P.domain.val (P.band i t).proj) hab
  have key := LinearIndependent.pair_iff.1 (linearIndependent_archFraming (P.abscissa i t))
    (a * (P.right i - P.left i)) b
  have := key (by
    rw [mul_smul, ← P.differential_val_velocity ht, ← P.differential_val_band ht]
    refine Eq.trans ?_ (h.trans (map_zero _))
    erw [map_add, map_smul, map_smul])
  exact ⟨(mul_eq_zero.1 this.1).resolve_right (sub_ne_zero.2 (P.left_lt i).ne'), this.2⟩

/-- The square as a coupon. -/
def coupon (q : ℝ × ℝ) : P.domain.Space := P.domain.retract (couponPoint q)

omit [IsManifold (𝓡 2) ∞ B] in
theorem val_coupon (hc : 0 < P.numCoupons) (q : ℝ × ℝ) :
    P.domain.val (P.coupon q) = couponPoint q :=
  P.domain.val_retract (P.couponPoint_mem hc q)

theorem contMDiff_coupon (hc : 0 < P.numCoupons) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (collarModel 2) ∞ P.coupon :=
  P.domain.contMDiffOn_retract.comp_contMDiff RoundPants.contDiff_couponPoint.contMDiff
    (P.couponPoint_mem hc)

theorem injective_differential_coupon (hc : 0 < P.numCoupons) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    Injective (differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) P.coupon q) := by
  intro u v h
  refine RoundPants.injective_differential_coupon hq ?_
  have hv : ∀ p, differential (collarModel 2) (𝓡 3) P.domain.val (P.coupon q)
      (differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) P.coupon q p) = fderiv ℝ couponPoint q p := by
    intro p
    have hd := mfderiv_comp q ((P.domain.contMDiff_val _).mdifferentiableAt (by simp))
      ((P.contMDiff_coupon hc q).mdifferentiableAt (by simp))
    rw [show P.domain.val ∘ P.coupon = couponPoint from funext (P.val_coupon hc),
      mfderiv_eq_fderiv] at hd
    exact (DFunLike.congr_fun hd p).symm
  have hv' : ∀ p, differential (collarModel 2) (𝓡 3) RoundPants.domain.val (RoundPants.coupon q)
      (differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) RoundPants.coupon q p) =
        fderiv ℝ couponPoint q p := by
    intro p
    have hd := mfderiv_comp q ((RoundPants.domain.contMDiff_val _).mdifferentiableAt (by simp))
      ((RoundPants.contMDiff_coupon q).mdifferentiableAt (by simp))
    rw [show RoundPants.domain.val ∘ RoundPants.coupon = couponPoint from
      funext RoundPants.val_coupon, mfderiv_eq_fderiv] at hd
    exact (DFunLike.congr_fun hd p).symm
  refine (RoundPants.domain.bijective_differential_val (RoundPants.coupon q)).1 ?_
  rw [hv', hv', ← hv, ← hv, h]

variable (r)

/-- The ribbon graph of the piece: the segments, coloured by `V₀`, and the bare coupon. -/
@[reducible]
def graph : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (collarModel 2) P.domain.Space where
  numLoops := 0
  numEdges := P.numArcs
  numCoupons := P.numCoupons
  numEnds := P.numArcs * 2
  loop := Fin.elim0
  edge := P.band
  coupon := fun _ ↦ P.coupon
  loopColour := Fin.elim0
  edgeColour := fun _ ↦ UnrolledWeightModule.highestWeightModule r 0
  label := fun _ ↦ bareLabel r
  endpoint :=
    { toFun := fun p ↦ Sum.inr (finProdFinEquiv p)
      invFun := Sum.elim (fun p ↦ p.2.elim Fin.elim0 Fin.elim0) finProdFinEquiv.symm
      left_inv := fun p ↦ finProdFinEquiv.symm_apply_apply p
      right_inv := by
        rintro (⟨c, ⟨j, hj⟩ | ⟨j, hj⟩⟩ | e)
        · exact absurd hj (Nat.not_lt_zero j)
        · exact absurd hj (Nat.not_lt_zero j)
        · exact congrArg Sum.inr (finProdFinEquiv.apply_symm_apply e) }
  isFramedLinkBand :=
    { smooth := Fin.rec0
      periodic := Fin.rec0
      independent := Fin.rec0
      injective := fun i ↦ i.elim0 }
  smooth_edge i := P.domain.contMDiffOn_lift
    (contDiff_archPoint.comp (by unfold abscissa; fun_prop)).contDiffOn
    (contDiff_archFraming.comp (by unfold abscissa; fun_prop)).contDiffOn
    fun _ ↦ P.archPoint_abscissa_mem i
  independent_edge _ _ ht := P.linearIndependent_band ht
  smooth_coupon c := P.contMDiff_coupon c.pos
  immersed_coupon c _ hq := P.injective_differential_coupon c.pos hq
  injOn_edge := by
    rintro ⟨i, s⟩ hs ⟨j, t⟩ ht h
    exact P.abscissa_injOn hs ht (injective_archPoint
      ((P.val_band hs).symm.trans ((congrArg P.domain.val h).trans (P.val_band ht))))
  injOn_coupon := by
    rintro ⟨c, p⟩ hp ⟨c', q⟩ hq h
    refine Prod.ext (Fin.ext ?_) (RoundPants.injOn_couponPoint hp hq
      ((P.val_coupon c.pos p).symm.trans ((congrArg P.domain.val h).trans (P.val_coupon c.pos q))))
    have := P.numCoupons_le
    have := c.isLt
    have := c'.isLt
    show (c : ℕ) = c'
    omega
  loop_ne_edge i := i.elim0
  loop_notMem_coupon i := i.elim0
  edge_notMem_coupon i t ht := by
    rintro c ⟨q, hq, h⟩
    exact archPoint_ne_couponPoint _ hq ((P.val_band (Ioo_subset_Icc_self ht)).symm.trans
      ((congrArg P.domain.val h.symm).trans (P.val_coupon c.pos q)))
  end_notMem_coupon i b e _ := by
    rintro c ⟨q, hq, h⟩
    have ht : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
    exact archPoint_ne_couponPoint _ hq ((P.val_band ht).symm.trans
      ((congrArg P.domain.val h.symm).trans (P.val_coupon c.pos q)))
  attached _ _ _ _ h := absurd h Sum.inr_ne_inl

theorem mem_image {z : P.domain.Space} :
    z ∈ (P.graph r).image ↔ archFunction (P.domain.val z) = 0 ∨
      0 < P.numCoupons ∧ P.domain.val z ∈ couponPoint '' Icc (0 : ℝ × ℝ) 1 := by
  constructor
  · rintro (h | h)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
      rcases e with e | i
      · exact e.elim0
      · exact Or.inl ((congrArg archFunction (P.val_band ht)).trans (archFunction_archPoint _))
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
      exact Or.inr ⟨c.pos, q, hq, (P.val_coupon c.pos q).symm⟩
  · rintro (h | ⟨hc, q, hq, h⟩)
    · have e := archFunction_eq_zero.1 h
      obtain ⟨i, hi⟩ := (P.mem_iff _).1 (e ▸ P.domain.val_mem z)
      obtain ⟨t, ht, hx⟩ := P.exists_abscissa_eq i hi
      refine Or.inl (mem_iUnion.2 ⟨Sum.inr i, t, ht, P.domain.val_injective ?_⟩)
      exact ((P.val_band ht).trans (congrArg archPoint hx)).trans e.symm
    · exact Or.inr (mem_iUnion.2 ⟨⟨0, hc⟩, q, hq,
        P.domain.val_injective ((P.val_coupon hc q).trans h)⟩)

/-- The graph lies in the upper half of the plane of symmetry. -/
theorem val_image {z : P.domain.Space} (hz : z ∈ (P.graph r).image) :
    P.domain.val z 1 = 0 ∧ 0 < P.domain.val z 2 := by
  rcases (P.mem_image r).1 hz with h | ⟨-, q, hq, h⟩
  · rw [archFunction_eq_zero.1 h]
    simp [archPoint, planePoint, height_pos]
  · rw [← h]
    obtain ⟨-, h3, -⟩ := RoundPants.couponPoint_bounds hq
    have := RoundPants.squareHalf_le
    refine ⟨by simp [couponPoint, planePoint], by linarith⟩

/-- The bands are parallel to the plane, to the left of the segments. -/
theorem band_planar (e : (P.graph r).Strand) (t : ℝ) (ht : t ∈ (P.graph r).domain e) :
    ∃ a : ℝ, 0 < a ∧
      differential (collarModel 2) (𝓡 3) P.domain.val ((P.graph r).curve e t)
          ((P.graph r).band e t).2 =
        a • planeFraming
          (differential (collarModel 2) (𝓡 3) P.domain.val ((P.graph r).curve e t)
            ((P.graph r).velocity e t)) := by
  rcases e with e | i
  · exact e.elim0
  refine ⟨(P.right i - P.left i)⁻¹, inv_pos.2 (sub_pos.2 (P.left_lt i)), ?_⟩
  refine (P.differential_val_band ht).trans ?_
  show _ = _ • planeFraming (differential (collarModel 2) (𝓡 3) P.domain.val (P.band i t).proj
    (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (P.band i s).proj) (Icc 0 1) t (1 : ℝ)))
  rw [P.differential_val_velocity ht]
  have hne : P.right i - P.left i ≠ 0 := sub_ne_zero.2 (P.left_lt i).ne'
  simp only [archTangent, RoundPants.smul_planePoint, RoundPants.planeFraming_planePoint,
    RoundPants.planePoint_inj]
  constructor <;> field_simp

end Piece

end Canon.SpanningArch

end
