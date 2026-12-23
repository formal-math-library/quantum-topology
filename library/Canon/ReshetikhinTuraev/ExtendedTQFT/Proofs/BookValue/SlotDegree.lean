/-
The cup values of the directions from the slots of a page.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.BubbleDegree
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SideLifts

/-!
# The cup values at a slot

Let the second surface of a composite between empty ends be mapped to the plane by an injective map
`e` which keeps a distance from the point `c`.  The map with lifts that end at `χ` and at `1 - χ`
over the middle is made a height near `c`, constant far from it.  So the cup product of its class
with the class of the direction from `c` takes the value `1`, and with that of the direction from
another point the value `0`.

## Main definitions

* `FurtherProofs.BookValue.slotHeight`: the height.
* `FurtherProofs.BookValue.slotAngle`: the coordinate of a direction.

## Main results

* `FurtherProofs.BookValue.cupValue_slot`, `FurtherProofs.BookValue.cupValue_other_slot`.
-/

open Set Function Manifold AlgebraicTopology BordismB BordismB.CSig
open scoped Manifold ContDiff Topology
open BordismPresentation.Signature BordismPresentation.SignatureLayer
open BordismPresentation.Model (unitDir coe_unitDir)

noncomputable section

namespace FurtherProofs.BookValue

section Miss

open Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]

/-- **Two classes whose maps miss a pair of values** have the value zero on a cycle. -/
theorem cupValue_eq_zero {σ : singularChain X 2} (hc : singularChainBoundary X 2 σ = 0)
    {B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ X ℝ 1)}
    (hB : ∀ φ ψ : singularCocyclesB ℝ X ℝ 1,
      B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ)
    (a q : C(X, UnitAddCircle)) (s t : UnitAddCircle) (hst : ∀ x, a x = s → q x ≠ t) :
    B (circleClass a) (circleClass q) = 0 := by
  let f : C(X, FlatTorus 2) := FlatTorus.ofProd.comp (a.prodMk q)
  have hmiss : ∀ x, f x ∈ ({FlatTorus.ofProd (s, t)} : Set (FlatTorus 2))ᶜ := fun x h => by
    have h' : FlatTorus.toProd (f x) = FlatTorus.toProd (FlatTorus.ofProd (s, t)) :=
      congrArg _ h
    exact hst x (congrArg Prod.fst h') (congrArg Prod.snd h')
  have hcf : singularChainBoundary (FlatTorus 2) 2 (singularChainPush 2 f σ) = 0 := by
    rw [singularChainBoundary_singularChainPush, hc, map_zero]
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  obtain ⟨k, w, hw⟩ :=
    FlatTorus.isFundamentalCycle_fundamentalCycle.exists_boundary_eq_sub_zsmul (d := 1) hcf
  have hk : k = 0 := by
    by_contra hk
    refine IsLocalCycleAt.zsmul_not_homologousRel_zero (d := 1) finrank_euclideanSpace_fin
      (isInteriorPoint_flatTorus (FlatTorus.ofProd (s, t)))
      ((isFundamentalCycle_iff.1 FlatTorus.isFundamentalCycle_fundamentalCycle).2.2 _
        (isInteriorPoint_flatTorus _)) hk
      ⟨w, -singularChainPush 2 f σ, Submodule.neg_mem _
        (singularChainPush_mem_singularChainsIn_of_forall 2 f hmiss σ), ?_⟩
    rw [hw]
    abel
  subst hk
  have key : ∀ v v', B (singularCohomologyB.map ℝ ℝ 1 f v)
      (singularCohomologyB.map ℝ ℝ 1 f v') = 0 := by
    intro v v'
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ v'
    rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, hB, coe_singularCocycleMap,
      coe_singularCocycleMap, cochainCup_eq_cochainCupAux, ← singularCochainMap_cochainCupAux,
      linearCombination_singularCochainMap_eq]
    have h0 := linearCombination_cochainCupAux_boundary (R := ℝ) (LinearMap.mul ℝ ℝ)
      (p := 1) (q := 1) (N := 3) rfl φ.1 ψ.1 w
    rw [show singularCoboundary ℝ (FlatTorus 2) ℝ 1 φ.1 = 0 from LinearMap.mem_ker.1 φ.2,
      show singularCoboundary ℝ (FlatTorus 2) ℝ 1 ψ.1 = 0 from LinearMap.mem_ker.1 ψ.2, hw] at h0
    simpa using h0
  have h₁ : circleClass a = singularCohomologyB.map ℝ ℝ 1 f (FlatTorus.windingClassOne ℝ) := by
    rw [show a = fstMap.comp (a.prodMk q) from rfl, circleClass_comp, circleClass_fst,
      show a.prodMk q = FlatTorus.toProd.comp f from rfl, singularCohomologyB.map_comp]
    rfl
  have h₂ : circleClass q = singularCohomologyB.map ℝ ℝ 1 f (FlatTorus.windingClassTwo ℝ) := by
    rw [show q = sndMap.comp (a.prodMk q) from rfl, circleClass_comp, circleClass_snd,
      show a.prodMk q = FlatTorus.toProd.comp f from rfl, singularCohomologyB.map_comp]
    rfl
  rw [h₁, h₂, key]

end Miss

variable {A A₂ : Obj} {R : Hom A A₂} {P : Hom A₂ A} {S : Hom A A}
  {a₁ : R.bordism.carrier → S.bordism.carrier} {a₂ : P.bordism.carrier → S.bordism.carrier}
  {k₁ : R.bounding.carrier → S.bounding.carrier} {k₂ : P.bounding.carrier → S.bounding.carrier}

/-- The height of a point of the page at the distance `r` from a slot: `1` at the hole and constant
from the distance `1 / 2` on. -/
def slotHeight (r : ℝ) : ℝ :=
  1 - Real.log (20 * max (1 / 20) (min r (1 / 2))) / (2 * Real.pi)

theorem continuous_slotHeight : Continuous slotHeight := by
  unfold slotHeight
  refine continuous_const.sub (Continuous.div_const (Real.continuousOn_log.comp_continuous
    (by fun_prop) fun r => ?_) _)
  have := le_max_left (1 / 20 : ℝ) (min r (1 / 2))
  exact mem_compl_singleton_iff.2 (by linarith : 0 < 20 * max (1 / 20 : ℝ) (min r (1 / 2))).ne'

theorem slotHeight_of_mem {r : ℝ} (h : 1 / 20 ≤ r) (h' : r ≤ 1 / 2) :
    slotHeight r = 1 - Real.log (20 * r) / (2 * Real.pi) := by
  rw [slotHeight, min_eq_left h', max_eq_right h]

theorem slotHeight_hole : slotHeight (1 / 20) = 1 := by
  rw [slotHeight_of_mem le_rfl (by norm_num)]
  norm_num

theorem slotHeight_of_ge {r : ℝ} (h : 1 / 2 ≤ r) : slotHeight r = slotHeight (1 / 2) := by
  rw [slotHeight, slotHeight, min_eq_right h, min_self]

theorem slotHeight_lt {r s : ℝ} (h : 1 / 20 ≤ r) (hrs : r < s) (hs : s ≤ 1 / 2) :
    slotHeight s < slotHeight r := by
  rw [slotHeight_of_mem h (by linarith), slotHeight_of_mem (by linarith) hs]
  have := Real.log_lt_log (show 0 < 20 * r by linarith) (show 20 * r < 20 * s by linarith)
  have := div_lt_div_of_pos_right this (show 0 < 2 * Real.pi by positivity)
  linarith

theorem slotHeight_half_pos : 0 < slotHeight (1 / 2) := by
  rw [slotHeight_of_mem (by norm_num) le_rfl, sub_pos, div_lt_one (by positivity)]
  have h1 : Real.log (20 * (1 / 2)) ≤ Real.log (2 ^ 4) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  push_cast at h1
  linarith [Real.pi_gt_three]

theorem slotHeight_mem {r : ℝ} (h : 1 / 20 ≤ r) : slotHeight r ∈ Icc (slotHeight (1 / 2)) 1 := by
  rcases le_total r (1 / 2) with h' | h'
  · constructor
    · rcases h'.eq_or_lt with rfl | h''
      exacts [le_rfl, (slotHeight_lt h h'' le_rfl).le]
    · rcases h.eq_or_lt with rfl | h''
      exacts [slotHeight_hole.le, ((slotHeight_lt le_rfl h'' h').trans_eq slotHeight_hole).le]
  · rw [slotHeight_of_ge h']
    exact ⟨le_rfl, ((slotHeight_lt le_rfl (by norm_num) le_rfl).trans_eq slotHeight_hole).le⟩

/-- The height determines a distance less than `1 / 2`. -/
theorem eq_of_slotHeight_eq {r s : ℝ} (hr : 1 / 20 ≤ r) (hs : 1 / 20 ≤ s) (hs' : s < 1 / 2)
    (h : slotHeight r = slotHeight s) : r = s := by
  rcases lt_trichotomy r s with hlt | heq | hgt
  · exact absurd h (slotHeight_lt hr hlt hs'.le).ne'
  · exact heq
  · rcases le_total r (1 / 2) with hr' | hr'
    · exact absurd h (slotHeight_lt hs hgt hr').ne
    · rw [slotHeight_of_ge hr'] at h
      exact absurd h (slotHeight_lt hs hs' le_rfl).ne

/-- Numbers less than `1` apart are equal as soon as they are on the circle. -/
theorem eq_of_coe_eq {x y : ℝ} (h : |x - y| < 1) (e : (x : UnitAddCircle) = y) : x = y := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at e
  obtain ⟨n, hn⟩ := e
  rw [zsmul_eq_mul, mul_one] at hn
  rw [← hn, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h
  rw [h, Int.cast_zero] at hn
  linarith

/-- A level of the height near a slot is met on the second surface alone, at one distance. -/
theorem eq_of_slotMap_eq {b : C(S.closed.carrier, UnitAddCircle)} {e : P.bordism.carrier → ℂ}
    {c : ℂ}
    (bR : ∀ p, ∃ s ∈ Icc 0 (slotHeight (1 / 2)), b (S.inclBordism (a₁ p)) = (s : UnitAddCircle))
    (bP : ∀ p, b (S.inclBordism (a₂ p)) = slotHeight ‖e p - c‖) (hc : ∀ p, 1 / 20 ≤ ‖e p - c‖)
    {r : ℝ} (hr : 1 / 20 < r) (hr' : r < 1 / 2) :
    (∀ p, b (S.inclBordism (a₁ p)) ≠ slotHeight r) ∧
      ∀ p, b (S.inclBordism (a₂ p)) = slotHeight r → ‖e p - c‖ = r := by
  have h1 := slotHeight_lt hr.le hr' le_rfl
  have h2 := (slotHeight_lt le_rfl hr hr'.le).trans_eq slotHeight_hole
  have h3 := slotHeight_half_pos
  refine ⟨fun p h => ?_, fun p h => ?_⟩
  · obtain ⟨s, hs, e⟩ := bR p
    have := eq_of_coe_eq (x := s) (y := slotHeight r)
      (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) (e.symm.trans h)
    linarith [hs.2]
  · have h4 := slotHeight_mem (hc p)
    exact eq_of_slotHeight_eq (hc p) hr.le hr' (eq_of_coe_eq
      (abs_lt.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩) ((bP p).symm.trans h))

section Slot

variable [IsEmpty A.bounding.carrier]

/-- **The map of the height near a slot.** -/
theorem exists_slotMap (hS : R.IsGluing P S a₁ a₂ k₁ k₂) {χ : C(A₂.bounding.carrier, ℝ)}
    (hχ : ∀ p, χ p = 0 ∨ χ p = 1 / 2) {a : C(S.closed.carrier, UnitAddCircle)}
    {u : C(R.bordism.carrier, ℝ)} {v : C(P.bordism.carrier, ℝ)} (ha : HasLifts S a₁ a₂ χ a u v)
    {e : P.bordism.carrier → ℂ} (he : Continuous e) {c : ℂ}
    (h0 : ∀ y, χ (A₂.bounding.outEnd y) = 0 → ‖e (P.bordism.inEnd y) - c‖ = 1 / 20)
    (h1 : ∀ y, χ (A₂.bounding.outEnd y) = 1 / 2 → 1 / 2 ≤ ‖e (P.bordism.inEnd y) - c‖) :
    ∃ b : C(S.closed.carrier, UnitAddCircle), circleClass b = circleClass a ∧
      (∀ p, ∃ s ∈ Icc 0 (slotHeight (1 / 2)), b (S.inclBordism (a₁ p)) = (s : UnitAddCircle)) ∧
      ∀ p, b (S.inclBordism (a₂ p)) = slotHeight ‖e p - c‖ := by
  set δ := slotHeight (1 / 2) with hδ
  let cl : ℝ → ℝ := fun r => 2 * δ * max 0 (min (1 / 2) r)
  have hcl : ∀ r, cl r ∈ Icc 0 δ := fun r => by
    have h := slotHeight_half_pos
    have h2 : max 0 (min (1 / 2) r) ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
    exact ⟨by positivity, by nlinarith [hδ]⟩
  have hcl0 : cl 0 = 0 := by norm_num [cl]
  have hclh : cl (1 / 2) = δ := by
    simp only [cl, min_self, max_eq_right (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    ring
  have hH : Continuous fun p => slotHeight ‖e p - c‖ := continuous_slotHeight.comp (by fun_prop)
  obtain ⟨b, bR, bP⟩ := exists_closedComposite hS (vR := fun p => (cl (u p) : UnitAddCircle))
    (vP := fun p => (slotHeight ‖e p - c‖ : UnitAddCircle))
    ((AddCircle.continuous_mk' 1).comp (by fun_prop)) ((AddCircle.continuous_mk' 1).comp hH)
    fun y => by
      rcases hχ (A₂.bounding.outEnd y) with h | h
      · rw [h0 y h, slotHeight_hole, ha.left_out, h, AddCircle.coe_period, hcl0, AddCircle.coe_zero]
      · rw [slotHeight_of_ge (h1 y h), ha.left_out, h, hclh]
  obtain ⟨L, LR, LP⟩ := exists_closedComposite hS (vR := fun p => u p - cl (u p))
    (vP := fun p => v p - slotHeight ‖e p - c‖) (by fun_prop) (v.continuous.sub hH) fun y => by
      rcases hχ (A₂.bounding.outEnd y) with h | h
      · rw [h0 y h, slotHeight_hole, ha.left_out, ha.right_in, h, hcl0]
        norm_num
      · rw [slotHeight_of_ge (h1 y h), ha.left_out, ha.right_in, h, hclh, hδ]
        norm_num
  refine ⟨b, circleClass_eq_of_lift L fun x => ?_, fun p => ⟨_, hcl (u p), bR p⟩, bP⟩
  refine forall_closedComposite (p := fun x => a x = b x + ((L x : ℝ) : UnitAddCircle)) hS ?_ ?_ x
    <;> intro p
  · rw [ha.left, bR, LR, ← AddCircle.coe_add, add_sub_cancel]
  · rw [ha.right, bP, LP, ← AddCircle.coe_add, add_sub_cancel]

/-- The coordinate of the direction of `z`, turned back. -/
def slotAngle (z : ℂ) : UnitAddCircle :=
  -circleCoord (unitDir z)

/-- The coordinate determines the direction. -/
theorem unitDir_eq_of_slotAngle_eq {z z' : ℂ} (h : slotAngle z = slotAngle z') :
    unitDir z = unitDir z' :=
  (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.injective (neg_injective h)

/-- A complex number in terms of its direction. -/
theorem norm_mul_unitDir {z : ℂ} (hz : z ≠ 0) : (‖z‖ : ℂ) * unitDir z = z := by
  rw [coe_unitDir hz, mul_div_cancel₀ _ (by simpa using hz)]

/-- **The value on the direction from another slot** is zero. -/
theorem cupValue_other_slot (hS : R.IsGluing P S a₁ a₂ k₁ k₂) {χ : C(A₂.bounding.carrier, ℝ)}
    (hχ : ∀ p, χ p = 0 ∨ χ p = 1 / 2) {a : C(S.closed.carrier, UnitAddCircle)}
    {u : C(R.bordism.carrier, ℝ)} {v : C(P.bordism.carrier, ℝ)} (ha : HasLifts S a₁ a₂ χ a u v)
    {e : P.bordism.carrier → ℂ} (he : Continuous e) {c c' : ℂ} (hcc : 1 ≤ ‖c' - c‖)
    (hc : ∀ p, 1 / 20 ≤ ‖e p - c‖) (hc' : ∀ p, e p ≠ c')
    (h0 : ∀ y, χ (A₂.bounding.outEnd y) = 0 → ‖e (P.bordism.inEnd y) - c‖ = 1 / 20)
    (h1 : ∀ y, χ (A₂.bounding.outEnd y) = 1 / 2 → 1 / 2 ≤ ‖e (P.bordism.inEnd y) - c‖)
    {q : C(S.closed.carrier, UnitAddCircle)}
    (hq : ∀ p, q (S.inclBordism (a₂ p)) = slotAngle (e p - c'))
    {σ : singularChain S.closed.carrier 2}
    (hσ : singularChainBoundary S.closed.carrier 2 σ = 0)
    {B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.closed.carrier ℝ 1)}
    (hB : ∀ φ ψ : singularCocyclesB ℝ S.closed.carrier ℝ 1,
      B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ) :
    B (circleClass a) (circleClass q) = 0 := by
  obtain ⟨b, hb, bR, bP⟩ := exists_slotMap hS hχ ha he h0 h1
  rw [← hb]
  obtain ⟨hR, hP⟩ := eq_of_slotMap_eq bR bP hc (r := 1 / 4) (by norm_num) (by norm_num)
  refine cupValue_eq_zero hσ hB b q (slotHeight (1 / 4)) (slotAngle (c' - c)) fun x => ?_
  refine forall_closedComposite (p := fun x => b x = slotHeight (1 / 4) → q x ≠ slotAngle (c' - c))
    hS (fun p h => absurd h (hR p)) (fun p h h' => ?_) x
  have hd := unitDir_eq_of_slotAngle_eq ((hq p).symm.trans h')
  have hn : c' - c ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hcc)
  have hs : e p - c = ((‖e p - c'‖ + ‖c' - c‖ : ℝ) : ℂ) * unitDir (c' - c) := by
    push_cast
    rw [add_mul, norm_mul_unitDir hn, ← hd, norm_mul_unitDir (sub_ne_zero.2 (hc' p))]
    ring
  have h4 := hP p h
  rw [hs, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at h4
  linarith [norm_nonneg (e p - c')]

/-- The direction of a product. -/
theorem unitDir_mul {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0) :
    unitDir (z * z') = unitDir z * unitDir z' := by
  refine Subtype.ext ?_
  rw [Circle.coe_mul, coe_unitDir (mul_ne_zero hz hz'), coe_unitDir hz, coe_unitDir hz', norm_mul]
  push_cast
  rw [mul_div_mul_comm]

/-- The angle and the height near a slot, as one complex coordinate centred at `z₀`. -/
def slotChart (c z₀ z : ℂ) : ℂ :=
  (1 - Real.log (20 * ‖z₀ - c‖) / (2 * Real.pi) : ℝ) -
    (Complex.arg (z₀ - c) / (2 * Real.pi) : ℝ) * Complex.I -
      Complex.log ((z - c) / (z₀ - c)) / (2 * Real.pi)

theorem hasDerivAt_slotChart {c z₀ : ℂ} (h : z₀ ≠ c) :
    HasDerivAt (slotChart c z₀) (-((1 / (z₀ - c)) / (2 * Real.pi))) z₀ := by
  have h0 := sub_ne_zero.2 h
  have h1 : (z₀ - c) / (z₀ - c) ∈ Complex.slitPlane := by
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  have h2 := ((((hasDerivAt_id z₀).sub_const c).div_const (z₀ - c)).clog h1).div_const
    (2 * (Real.pi : ℂ))
  simp only [id, div_self h0, div_one] at h2
  exact h2.const_sub _

theorem slotChart_re {c z₀ z : ℂ} (h₀ : z₀ ≠ c) (h : z ≠ c) :
    (slotChart c z₀ z).re = 1 - Real.log (20 * ‖z - c‖) / (2 * Real.pi) := by
  have n₀ := norm_pos_iff.2 (sub_ne_zero.2 h₀)
  have n := norm_pos_iff.2 (sub_ne_zero.2 h)
  rw [slotChart, show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
    mul_zero, Complex.div_ofReal_re, Complex.log_re, norm_div, Real.log_div n.ne' n₀.ne',
    Real.log_mul (by norm_num) n.ne', Real.log_mul (by norm_num) n₀.ne']
  ring

theorem slotChart_im {c z₀ z : ℂ} (h₀ : z₀ ≠ c) (h : z ≠ c) :
    ((slotChart c z₀ z).im : UnitAddCircle) = slotAngle (z - c) := by
  have h₀' := sub_ne_zero.2 h₀
  have h' := sub_ne_zero.2 h
  have e : unitDir (z - c) = Circle.exp (2 * Real.pi *
      ((Complex.arg (z₀ - c) + Complex.arg ((z - c) / (z₀ - c))) / (2 * Real.pi))) := by
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_add]
    conv_lhs => rw [← mul_div_cancel₀ (z - c) h₀', unitDir_mul h₀' (div_ne_zero h' h₀')]
    rfl
  rw [slotAngle, e, circleCoord_exp, ← AddCircle.coe_neg, slotChart,
    show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.sub_im, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    Complex.div_ofReal_im, Complex.log_im]
  congr 1
  ring

/-- **The value on the direction from the slot** is one. -/
theorem cupValue_slot (hS : R.IsGluing P S a₁ a₂ k₁ k₂) {χ : C(A₂.bounding.carrier, ℝ)}
    (hχ : ∀ p, χ p = 0 ∨ χ p = 1 / 2) {a : C(S.closed.carrier, UnitAddCircle)}
    {u : C(R.bordism.carrier, ℝ)} {v : C(P.bordism.carrier, ℝ)} (ha : HasLifts S a₁ a₂ χ a u v)
    {e : P.bordism.carrier → ℂ} (he : Continuous e) (hinj : Injective e) {c : ℂ}
    (hc : ∀ p, 1 / 20 ≤ ‖e p - c‖)
    (h0 : ∀ y, χ (A₂.bounding.outEnd y) = 0 → ‖e (P.bordism.inEnd y) - c‖ = 1 / 20)
    (h1 : ∀ y, χ (A₂.bounding.outEnd y) = 1 / 2 → 1 / 2 ≤ ‖e (P.bordism.inEnd y) - c‖)
    {p₀ : P.bordism.carrier} (hp₀ : ‖e p₀ - c‖ ∈ Ioo (1 / 20) (1 / 2))
    (hed : MDifferentiableAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) e p₀)
    (heo : P.bordism.orientation.PreservesAt PlanarDomain.planeOrientation e p₀)
    {q : C(S.closed.carrier, UnitAddCircle)}
    (hq : ∀ p, q (S.inclBordism (a₂ p)) = slotAngle (e p - c))
    {σ : singularChain S.closed.carrier 2} (hσ : IsFundamentalCycle S.closed.orientation σ)
    (hσ0 : singularChainBoundary S.closed.carrier 2 σ = 0)
    {B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.closed.carrier ℝ 1)}
    (hB : ∀ φ ψ : singularCocyclesB ℝ S.closed.carrier ℝ 1,
      B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ) :
    B (circleClass a) (circleClass q) = 1 := by
  obtain ⟨b, hb, bR, bP⟩ := exists_slotMap hS hχ ha he h0 h1
  rw [← hb]
  obtain ⟨hR, hP⟩ := eq_of_slotMap_eq bR bP hc hp₀.1 hp₀.2
  have hne : ∀ p, e p ≠ c := fun p h => by
    have := hc p
    rw [h, sub_self, norm_zero] at this
    norm_num at this
  obtain ⟨hi, hio⟩ := isLocalDiffeomorphAt_inclBordism hS (p := p₀)
    (fun y h => by
      rcases hχ (A₂.bounding.outEnd y) with h' | h'
      · exact hp₀.1.ne' (h ▸ h0 y h')
      · exact hp₀.2.not_ge (h ▸ h1 y h'))
    fun y => isEmptyElim (A.bounding.outEnd y)
  let χ₀ : ℂ → EuclideanSpace ℝ (Fin 2) := fun z =>
    Complex.orthonormalBasisOneI.repr (slotChart c (e p₀) z)
  have hloc : (FlatTorus.ofProd.comp (b.prodMk q) : S.closed.carrier → FlatTorus 2) ∘
      (fun x => S.inclBordism (a₂ x)) =ᶠ[𝓝 p₀] FlatTorus.proj ∘ χ₀ ∘ e := by
    have hr : ∀ᶠ p in 𝓝 p₀, ‖e p - c‖ ∈ Ioo (1 / 20 : ℝ) (1 / 2) :=
      (show Continuous fun p => ‖e p - c‖ by fun_prop).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds hp₀.1 hp₀.2)
    filter_upwards [hr] with p hp
    change FlatTorus.ofProd (b (S.inclBordism (a₂ p)), q (S.inclBordism (a₂ p))) =
      FlatTorus.proj (χ₀ (e p))
    rw [bP, hq, slotHeight_of_mem hp.1.le hp.2.le, ← slotChart_re (hne p₀) (hne p),
      ← slotChart_im (hne p₀) (hne p)]
    refine funext fun i => ?_
    fin_cases i
    · exact congrArg (fun s : ℝ => (s : UnitAddCircle)) (by
        simp [χ₀, Complex.orthonormalBasisOneI_repr_apply])
    · exact congrArg (fun s : ℝ => (s : UnitAddCircle)) (by
        simp [χ₀, Complex.orthonormalBasisOneI_repr_apply])
  have hd := hasDerivAt_slotChart (hne p₀)
  have hd0 : -((1 / (e p₀ - c)) / (2 * (Real.pi : ℂ))) ≠ 0 := neg_ne_zero.2
    (div_ne_zero (one_div_ne_zero (sub_ne_zero.2 (hne p₀))) (by simp [Real.pi_ne_zero]))
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (slotChart c (e p₀)) (e p₀) :=
    mdifferentiableAt_iff_differentiableAt.2 (hd.differentiableAt.restrictScalars ℝ)
  have hr : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2)
      (Complex.orthonormalBasisOneI.repr : ℂ → EuclideanSpace ℝ (Fin 2))
      (slotChart c (e p₀) (e p₀)) := mdifferentiableAt_iff_differentiableAt.2
    (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.differentiableAt)
  have hχd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) χ₀ (e p₀) := hr.comp _ hf
  have hχo : PlanarDomain.planeOrientation.PreservesAt (Orientation.euclidean 2) χ₀ (e p₀) :=
    (preserves_complexToEuclidean _).comp (preservesAt_of_hasDerivAt_complex hd hd0 _) hr hf
  have hkd : MDifferentiableAt (𝓡∂ (1 + 1)) (𝓡 2) (χ₀ ∘ e) p₀ := hχd.comp p₀ hed
  obtain ⟨hfd, hfo⟩ := mdifferentiableAt_and_preservesAt_of_comp hi hio hloc
    (((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero).comp p₀ hkd)
    ((FlatTorus.preserves_proj 2 _).comp (hχo.comp heo hχd hed)
      ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero) hkd)
  have hint : (𝓡∂ (1 + 1)).IsInteriorPoint (S.inclBordism (a₂ p₀)) := by
    refine ((𝓡∂ (1 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    have hb' : S.inclBordism (a₂ p₀) ∈ (𝓡∂ (1 + 1)).boundary S.closed.carrier := hb
    rw [S.closed.boundary_eq] at hb'
    rcases hb' with ⟨⟨-, e⟩, -, -⟩ | ⟨⟨-, e⟩, -, -⟩ <;> exact isEmptyElim e
  refine cupValue_eq_one hσ hσ0 hB b q _ hint hfd hfo fun x => ?_
  rw [bP]
  refine forall_closedComposite (p := fun x => b x = slotHeight ‖e p₀ - c‖ →
    q x = q (S.inclBordism (a₂ p₀)) → x = S.inclBordism (a₂ p₀)) hS (fun p h => absurd h (hR p))
    (fun p h h' => ?_) x
  have hdir := unitDir_eq_of_slotAngle_eq ((hq p).symm.trans (h'.trans (hq p₀)))
  have hp := norm_mul_unitDir (sub_ne_zero.2 (hne p))
  rw [hP p h, hdir, norm_mul_unitDir (sub_ne_zero.2 (hne p₀)), sub_left_inj] at hp
  rw [hinj hp.symm]

end Slot

end FurtherProofs.BookValue

end
