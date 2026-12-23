import Canon.AlgebraicTopology.HQFT.Cohomological
import Canon.AlgebraicTopology.HQFT.Cohomological.Sanity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.ZMod.QuotientGroup

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.HQFT.Cohomological

open Topology

/-- The fibre of `z ↦ z²` over `y ∈ S¹` is finite: it embeds in the square roots of `y` in `ℂ`. -/
theorem sq_fiber_finite (y : Circle) : ((fun z : Circle => z ^ 2) ⁻¹' {y}).Finite := by
  refine ((Polynomial.nthRoots 2 (y : ℂ)).finite_toSet.preimage
    Subtype.val_injective.injOn).subset fun z hz => ?_
  have hz' : z ^ 2 = y := hz
  show (z : ℂ) ∈ Polynomial.nthRoots 2 (y : ℂ)
  rw [Polynomial.mem_nthRoots two_pos]
  exact congrArg Subtype.val hz'

/-- Every element of `S¹` is a square. -/
theorem sq_surjective : Function.Surjective fun z : Circle => z ^ 2 := fun z =>
  ⟨Circle.exp (Complex.arg z / 2), by
    show Circle.exp (Complex.arg z / 2) ^ 2 = z
    rw [sq, ← Circle.exp_add, add_halves, Circle.exp_arg]⟩

/-- `z ↦ z²` is a quotient map `S¹ → S¹` (continuous surjection of a compact Hausdorff space). -/
theorem isQuotientMap_sq : IsQuotientMap (⇑(powMonoidHom 2 : Circle →* Circle)) :=
  (continuous_pow 2).isClosedMap.isQuotientMap (continuous_pow 2) sq_surjective

/-- The kernel `{±1}` of `z ↦ z²` is discrete. -/
theorem isDiscrete_ker_sq : IsDiscrete ((powMonoidHom 2 : Circle →* Circle).ker : Set Circle) :=
  ((sq_fiber_finite 1).subset fun _ hz =>
    (MonoidHom.mem_ker.mp (hz : _ ∈ (powMonoidHom 2 : Circle →* Circle).ker) :
      (powMonoidHom 2 : Circle →* Circle) _ = 1)).isDiscrete

/-- `z ↦ z²` is a covering map `S¹ → S¹`. -/
theorem isCoveringMap_sq : IsCoveringMap fun z : Circle => z ^ 2 :=
  (isQuotientMap_sq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    isDiscrete_ker_sq).isCoveringMap

/-- Turaev's map `q`: rotate `z` by the angle `arccos(Re z) ∈ [0, π]`, so that `1 ↦ 1` and
`-1 ↦ (-1) · e^{iπ} = 1`. -/
def collapse : C(Circle, Circle) :=
  ⟨fun z => z * Circle.exp (Real.arccos (z : ℂ).re),
    continuous_id.mul (Circle.exp.continuous.comp (Real.continuous_arccos.comp
      (Complex.continuous_re.comp continuous_subtype_val)))⟩

theorem collapse_apply (z : Circle) : collapse z = z * Circle.exp (Real.arccos (z : ℂ).re) := rfl

/-- `e^{iπ} = -1` on the circle. -/
theorem exp_pi : Circle.exp Real.pi = -1 := by
  rw [Circle.ext_iff, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]

/-- `q` sends the fibre `{z | z² = 1} = {±1}` to `1`. -/
theorem collapse_eq_one {y : Circle} (hy : y ^ 2 = 1) : collapse y = 1 := by
  have h : (y : ℂ) ^ 2 = 1 := congrArg Subtype.val hy
  rcases sq_eq_one_iff.mp h with h | h
  · obtain rfl : y = 1 := Circle.coe_eq_one.mp h
    rw [collapse_apply, Circle.coe_one, Complex.one_re, Real.arccos_one, Circle.exp_zero, mul_one]
  · obtain rfl : y = -1 := Circle.ext_iff.mpr (by rw [h, Circle.coe_neg, Circle.coe_one])
    rw [collapse_apply, Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re,
      Real.arccos_neg_one, exp_pi, neg_one_mul, neg_neg]

/-- The homotopy from `q` to the identity: shrink the rotation angle `(1 - t) · arccos(Re z)`. -/
def collapseHomotopy : collapse.Homotopy (ContinuousMap.id Circle) where
  toFun p := p.2 * Circle.exp ((1 - (p.1 : ℝ)) * Real.arccos (p.2 : ℂ).re)
  continuous_toFun := continuous_snd.mul (Circle.exp.continuous.comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (Real.continuous_arccos.comp (Complex.continuous_re.comp
        (continuous_subtype_val.comp continuous_snd)))))
  map_zero_left z := by simp [collapse_apply]
  map_one_left z := by simp

/-- The connected two-sheeted covering `S¹ → S¹`, `z ↦ z²`, with base points `1`, fibre `{±1}`
over `1`, and Turaev's fibre-collapsing map `q = collapse` homotopic to the identity.
Model: Turaev, HQFTs in dimension 2 and group algebras, §1.5 (pdf p. 8); the source names no
specific covering, this is the smallest connected covering with more than one sheet. -/
def squareCovering : _root_.HQFT.FiniteCovering Circle 1 Circle where
  p := ⟨fun z => z ^ 2, continuous_pow 2⟩
  isCoveringMap := isCoveringMap_sq
  finite_fiber := sq_fiber_finite
  connectedSpace := inferInstance
  e := 1
  p_e := one_pow 2
  q := collapse
  homotopic_q := ⟨collapseHomotopy⟩
  q_fiber _ hy := collapse_eq_one hy

/-- The covering is genuinely two-sheeted: `-1 ≠ 1` lies in the fibre over the base point. -/
theorem squareCovering_two_sheets :
    squareCovering.p (-1) = 1 ∧ (-1 : Circle) ≠ squareCovering.e :=
  ⟨neg_one_sq, fun h => Circle.exp_pi_ne_one (exp_pi.trans h)⟩

/-- The covering is not one-sheeted: `p` is not injective. -/
theorem squareCovering_p_not_injective : ¬ Function.Injective squareCovering.p := fun h =>
  squareCovering_two_sheets.2 (h (squareCovering_two_sheets.1.trans (one_pow 2).symm))

/-- The deck group `2πℤ` of `Circle.exp : ℝ → S¹` is infinite cyclic. -/
def zmultiplesTwoPiEquivInt : AddSubgroup.zmultiples (2 * Real.pi) ≃+ ℤ :=
  ((AddMonoidHom.ofInjective (f := zmultiplesHom ℝ (2 * Real.pi)) fun m n h => by
      simpa [zmultiplesHom_apply, Real.pi_ne_zero] using h).trans
    (AddEquiv.addSubgroupCongr (AddSubgroup.range_zmultiplesHom (2 * Real.pi)))).symm

/-- `π₁(S¹, x) ≅ ℤ` at every base point, by the monodromy of the universal cover
`Circle.exp : ℝ → S¹` (deck group `2πℤ`). -/
def fundamentalGroupCircleEquiv (x : Circle) :
    FundamentalGroup Circle x ≃* Multiplicative ℤ :=
  let e : Circle.exp ⁻¹' {x} :=
    ⟨(Circle.exp_surjective x).choose, (Circle.exp_surjective x).choose_spec⟩
  (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e).trans
    (MulOpposite.opMulEquiv.symm.trans (AddEquiv.toMultiplicative zmultiplesTwoPiEquivInt))

/-- The circle is a `K(ℤ, 1)`: path-connected, `π₁ ≅ ℤ`, contractible universal cover `ℝ`. -/
theorem isEilenbergMacLaneOne_circle : IsEilenbergMacLaneOne (Multiplicative ℤ) Circle where
  pathConnectedSpace := inferInstance
  nonempty_mulEquiv x := ⟨fundamentalGroupCircleEquiv x⟩
  exists_contractible_cover :=
    ⟨ℝ, inferInstance, Circle.exp, Circle.isCoveringMap_exp, inferInstance⟩

/-- `z ↦ z²` is the quotient covering of `S¹` by its kernel `{±1}`. -/
theorem isQuotientCoveringMap_sq :
    IsQuotientCoveringMap (⇑(powMonoidHom 2 : Circle →* Circle))
      (powMonoidHom 2 : Circle →* Circle).ker :=
  isQuotientMap_sq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom isDiscrete_ker_sq

/-- The kernel `{±1}` of `z ↦ z²` has two elements. -/
theorem card_ker_sq : Nat.card (powMonoidHom 2 : Circle →* Circle).ker = 2 := by
  have h1 : (1 : Circle) ∈ (powMonoidHom 2 : Circle →* Circle).ker := one_mem _
  have h2 : (-1 : Circle) ∈ (powMonoidHom 2 : Circle →* Circle).ker :=
    MonoidHom.mem_ker.mpr neg_one_sq
  refine Nat.card_eq_two_iff.mpr ⟨⟨1, h1⟩, ⟨-1, h2⟩, fun h => ?_, ?_⟩
  · exact Circle.exp_pi_ne_one (exp_pi.trans (congrArg Subtype.val h).symm)
  · refine Set.eq_univ_of_forall fun z => ?_
    have hz : (z : Circle) ^ 2 = 1 := MonoidHom.mem_ker.mp z.2
    have h : ((z : Circle) : ℂ) ^ 2 = 1 := congrArg Subtype.val hz
    rcases sq_eq_one_iff.mp h with h | h
    · exact Or.inl (Subtype.ext (Circle.coe_eq_one.mp h))
    · refine Or.inr (Subtype.ext (Circle.ext_iff.mpr ?_))
      rw [h, Circle.coe_neg, Circle.coe_one]

/-- The base point `1` of the fibre of `z ↦ z²` over `1 = 1²`. -/
def sqFiberOne :
    (⇑(powMonoidHom 2 : Circle →* Circle)) ⁻¹' {squareCovering.p squareCovering.e} :=
  ⟨1, rfl⟩

/-- `mapOfEq` at the identity `f x = f x` is `map`. -/
theorem mapOfEq_self {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    (y : Y) (h : f y = f y) (γ : FundamentalGroup Y y) :
    FundamentalGroup.mapOfEq f h γ = FundamentalGroup.map f y γ := by
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

/-- The image of `π₁(S¹, 1) → π₁(S¹, 1)` under `z ↦ z²` is a subgroup of index two: it is the
kernel of the monodromy action on the two-point fibre `{±1}`, which is transitive. -/
theorem index_range_map_sq :
    (FundamentalGroup.map squareCovering.p squareCovering.e).range.index = 2 := by
  have hr : (FundamentalGroup.map squareCovering.p squareCovering.e).range =
      (isQuotientCoveringMap_sq.fundamentalGroupToMulOpposite sqFiberOne).ker := by
    rw [isQuotientCoveringMap_sq.ker_fundamentalGroupToMulOpposite sqFiberOne,
      isQuotientCoveringMap_sq.ker_monodromyPerm sqFiberOne]
    congr 1
    ext γ
    exact (mapOfEq_self _ _ _ γ).symm
  rw [hr, Subgroup.index_ker, MonoidHom.range_eq_top.mpr
    (isQuotientCoveringMap_sq.fundamentalGroupToMulOpposite_surjective sqFiberOne),
    Subgroup.card_top, Nat.card_congr MulOpposite.opEquiv.symm, card_ker_sq]

/-- The subgroup `2ℤ ⊂ ℤ` has index two. -/
theorem index_zpowers_two : (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))).index = 2 := by
  have h : Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) =
      AddSubgroup.toSubgroup (AddSubgroup.zmultiples (2 : ℤ)) := by
    refine SetLike.coe_injective ?_
    rw [← ofAdd_image_zmultiples_eq_zpowers_ofAdd]
    ext z
    exact ⟨fun ⟨a, ha, hz⟩ => hz ▸ ha, fun h => ⟨Multiplicative.toAdd z, h, rfl⟩⟩
  rw [h, AddSubgroup.index_toSubgroup, Int.index_zmultiples]
  rfl

/-- The only subgroup of index two of `ℤ` is `2ℤ`. -/
theorem eq_zpowers_two_of_index_eq_two {K : Subgroup (Multiplicative ℤ)} (hK : K.index = 2) :
    K = Subgroup.zpowers (Multiplicative.ofAdd 2) := by
  have hle : Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) ≤ K := by
    rw [Subgroup.zpowers_le]
    have h2 : Multiplicative.ofAdd (2 : ℤ) = Multiplicative.ofAdd 1 ^ 2 := by
      rw [← ofAdd_nsmul]; rfl
    rw [h2]
    exact Subgroup.sq_mem_of_index_two hK _
  have h := Subgroup.relIndex_mul_index hle
  rw [hK, index_zpowers_two] at h
  exact le_antisymm (Subgroup.relIndex_eq_one.mp (by omega)) hle

/-- The connected two-sheeted covering `z ↦ z²` of `K(ℤ, 1) = S¹` is the covering of the
index-two subgroup `2ℤ ⊂ ℤ ≅ π₁(S¹, 1)`: the image of `π₁` of the covering space is `2ℤ`. -/
def squareSubgroupCovering :
    _root_.HQFT.SubgroupCovering Circle 1 (Multiplicative ℤ)
      (Subgroup.zpowers (Multiplicative.ofAdd 2)) Circle where
  toFiniteCovering := squareCovering
  isEilenbergMacLaneOne := isEilenbergMacLaneOne_circle
  iso := fundamentalGroupCircleEquiv _
  map_range := by
    apply eq_zpowers_two_of_index_eq_two
    rw [← index_range_map_sq]
    exact Subgroup.index_map_equiv _ (fundamentalGroupCircleEquiv _)

end QT.Witnesses.AlgebraicTopology.HQFT.Cohomological

end

