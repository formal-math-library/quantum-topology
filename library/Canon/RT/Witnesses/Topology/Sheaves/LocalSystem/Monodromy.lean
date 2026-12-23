import Canon.Topology.Sheaves.LocalSystem.Monodromy
import Canon.Topology.Sheaves.LocalSystem.Monodromy.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting


noncomputable section

namespace RT.Witnesses.Topology.Sheaves.LocalSystem.Monodromy

open Complex

def puncturedPlane : TopCat.{0} := TopCat.of ({0}ᶜ : Set ℂ)

def basePoint : puncturedPlane := ⟨2, by norm_num⟩

def circlePoint : puncturedPlane := ⟨1, by norm_num⟩

def realArc : Path basePoint circlePoint where
  toFun t := ⟨2 - (t : ℝ), by
    have := t.2.2
    intro h
    have h' : (2 : ℂ) - ((t : ℝ) : ℂ) = 0 := h
    have : (2 : ℝ) - t = 0 := by exact_mod_cast h'
    linarith⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [basePoint])
  target' := Subtype.ext (by simp [circlePoint]; norm_num)

def unitCircleLoop : Path circlePoint circlePoint where
  toFun t := ⟨Circle.exp (2 * Real.pi * t), Circle.coe_ne_zero _⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [circlePoint])
  target' := Subtype.ext (by simp [circlePoint])

/-- The only puncture of the plane, the origin. -/
def arcPuncture : Unit → ℂ := fun _ => 0

theorem mem_compl_arcPuncture {z : ℂ} (hz : z ≠ 0) : z ∈ (Set.range arcPuncture)ᶜ := by
  rintro ⟨_, h⟩
  exact hz h.symm

def arcBase : ↥(Set.range arcPuncture)ᶜ := ⟨2, mem_compl_arcPuncture two_ne_zero⟩

def arcEnd : ↥(Set.range arcPuncture)ᶜ := ⟨1, mem_compl_arcPuncture one_ne_zero⟩

/-- The arc `realArc`, in the complement of the puncture. -/
def arcPath : Path arcBase arcEnd where
  toFun t := ⟨2 - (t : ℝ), mem_compl_arcPuncture (by
    have := t.2.2
    intro h
    have : (2 : ℝ) - t = 0 := by exact_mod_cast h
    linarith)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [arcBase])
  target' := Subtype.ext (by norm_num [arcEnd])

/-- The loop `unitCircleLoop`, in the complement of the puncture. -/
def arcLoop : Path arcEnd arcEnd where
  toFun t := ⟨Circle.exp (2 * Real.pi * t), mem_compl_arcPuncture (Circle.coe_ne_zero _)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [arcEnd])
  target' := Subtype.ext (by simp [arcEnd])

def arcSys : @TopCat.ArcSystem ℂ _ _
    (by first | infer_instance | exact {} | (constructor <;> infer_instance))
    Unit _ arcPuncture arcBase where
  point _ := arcEnd
  arc _ := arcPath
  loop _ := arcLoop
  coord _ := OpenPartialHomeomorph.refl ℂ
  coord_mem_maximalAtlas _ := IsManifold.chart_mem_maximalAtlas (0 : ℂ)
  closedBall_subset_target _ := Set.subset_univ _
  coord_symm_zero _ := rfl
  coe_loop _ _ := rfl
  disjoint_disc i j h := (h (Subsingleton.elim i j)).elim
  injective_arc := by
    intro _ s t h
    have h₁ := congrArg Subtype.val h
    have h₂ : (2 : ℂ) - ((s : ℝ) : ℂ) = 2 - ((t : ℝ) : ℂ) := h₁
    exact Subtype.ext (Complex.ofReal_injective (sub_right_inj.1 h₂))
  eq_zero_of_arc_eq_arc i j _ _ h := (h (Subsingleton.elim i j)).elim
  eq_one_of_arc_mem_disc := by
    rintro i j t ⟨z, hz, h⟩
    have h₁ : z = (2 : ℂ) - ((t : ℝ) : ℂ) := h
    rw [h₁, mem_closedBall_zero_iff] at hz
    have h₂ := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hz)
    have h₃ : (2 : ℝ) - t ≤ 1 := by simpa using h₂
    have h₄ : (1 : ℝ) ≤ t := by linarith
    exact ⟨Subsingleton.elim i j, Subtype.ext (show (t : ℝ) = 1 from le_antisymm t.2.2 h₄)⟩

section KleinBottle

open Real

def kleinSet : Set (Circle × ℝ × ℂ) :=
  {e | e.2.1 ^ 2 + normSq e.2.2 = 1 ∧ e.2.2 * e.2.2 = (normSq e.2.2 : ℂ) * (e.1 : ℂ)}

abbrev kleinBottle : TopCat.{0} := TopCat.of kleinSet

def kleinProj : kleinBottle ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨fun e => (e : Circle × ℝ × ℂ).1, by fun_prop⟩

abbrev KleinFiber : Type := {e : kleinBottle // kleinProj e = (1 : Circle)}

def kleinPoint : KleinFiber := ⟨⟨((1 : Circle), 1, 0), by simp [kleinSet]⟩, rfl⟩

theorem fiber_base (e : KleinFiber) : (e.1 : Circle × ℝ × ℂ).1 = 1 := e.2

def kleinReflect : C(KleinFiber, KleinFiber) where
  toFun e := ⟨⟨((e.1 : Circle × ℝ × ℂ).1, (e.1 : Circle × ℝ × ℂ).2.1,
    -(e.1 : Circle × ℝ × ℂ).2.2), by
      obtain ⟨h1, h2⟩ := e.1.2
      exact ⟨by simpa using h1, by simpa using h2⟩⟩, e.2⟩
  continuous_toFun := by fun_prop

theorem kleinReflect_point : kleinReflect kleinPoint = kleinPoint := by
  apply Subtype.ext; apply Subtype.ext
  simp [kleinReflect, kleinPoint]

def angleLift (γ : Path (1 : Circle) 1) : C(unitInterval, ℝ) :=
  Circle.isCoveringMap_exp.liftPath γ.toContinuousMap 0 (by simp [Circle.exp_zero])

theorem exp_angleLift (γ : Path (1 : Circle) 1) (s : unitInterval) :
    Circle.exp (angleLift γ s) = γ s :=
  congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ _ _) s

theorem angleLift_zero (γ : Path (1 : Circle) 1) : angleLift γ 0 = 0 :=
  Circle.isCoveringMap_exp.liftPath_zero _ _ _

def kleinLift (γ : Path (1 : Circle) 1) : C(unitInterval × KleinFiber, kleinBottle) where
  toFun p := ⟨(γ p.1, (p.2.1 : Circle × ℝ × ℂ).2.1,
    (p.2.1 : Circle × ℝ × ℂ).2.2 * (Circle.exp (angleLift γ p.1 / 2) : ℂ)), by
      obtain ⟨h1, h2⟩ := p.2.1.2
      have hb := fiber_base p.2
      refine ⟨by rw [map_mul, Circle.normSq_coe, mul_one]; exact h1, ?_⟩
      have hw : (Circle.exp (angleLift γ p.1 / 2) : ℂ) * Circle.exp (angleLift γ p.1 / 2) =
          γ p.1 := by
        rw [← Circle.coe_mul, ← Circle.exp_add, add_halves, exp_angleLift]
      simp only [map_mul, Circle.normSq_coe, mul_one]
      rw [hb] at h2
      calc _ = ((p.2.1 : Circle × ℝ × ℂ).2.2 * (p.2.1 : Circle × ℝ × ℂ).2.2) *
            ((Circle.exp (angleLift γ p.1 / 2) : ℂ) * Circle.exp (angleLift γ p.1 / 2)) := by ring
        _ = _ := by rw [h2, hw]; simp⟩
  continuous_toFun := by fun_prop


def zmultToInt : AddSubgroup.zmultiples (2 * π) →+ ℤ where
  toFun r := round ((r : ℝ) / (2 * π))
  map_zero' := by simp
  map_add' r s := by
    obtain ⟨m, hm⟩ := r.2
    obtain ⟨n, hn⟩ := s.2
    simp only [AddSubgroup.coe_add, ← hm, ← hn, zsmul_eq_mul, ← add_mul,
      mul_div_cancel_right₀ _ (by positivity : (2 * π) ≠ 0)]
    simp [round_intCast]

theorem zmultToInt_spec (r : AddSubgroup.zmultiples (2 * π)) :
    (zmultToInt r : ℝ) * (2 * π) = r := by
  obtain ⟨m, hm⟩ := r.2
  simp only [zmultToInt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← hm, zsmul_eq_mul,
    mul_div_cancel_right₀ _ (by positivity : (2 * π) ≠ 0), round_intCast]

def expFiberZero : Circle.exp ⁻¹' {(1 : Circle)} := ⟨0, by simp [Circle.exp_zero]⟩

def circleDegree : FundamentalGroup Circle 1 →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (zmultToInt
    (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite expFiberZero g).unop.toAdd)
  map_one' := by
    rw [map_one, MulOpposite.unop_one, toAdd_one, map_zero, ofAdd_zero]
  map_mul' a b := by
    simp only [map_mul, MulOpposite.unop_mul, toAdd_mul, map_add, ofAdd_add]
    exact mul_comm _ _

theorem circleDegree_spec (γ : Path (1 : Circle) 1) :
    ((Multiplicative.toAdd (circleDegree (FundamentalGroup.fromPath (.mk γ))) : ℤ) : ℝ) * (2 * π) =
      angleLift γ 1 := by
  have h := Circle.isAddQuotientCoveringMap_exp.unop_fundamentalGroupToMulOpposite_smul
    (e := expFiberZero) (γ := FundamentalGroup.fromPath (.mk γ))
  simp only [circleDegree, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zmultToInt_spec]
  refine Eq.trans ?_ (h.trans rfl)
  change _ = _ + (0 : ℝ)
  rw [add_zero]


theorem circleDegree_eq (γ : Path (1 : Circle) 1) (Θ : C(unitInterval, ℝ))
    (hΘ : ∀ s, Circle.exp (Θ s) = γ s) (h0 : Θ 0 = 0) (n : ℤ) (hn : Θ 1 = n * (2 * π)) :
    circleDegree (FundamentalGroup.fromPath (.mk γ)) = Multiplicative.ofAdd n := by
  have hΘ' : Θ = angleLift γ :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' ..).2 ⟨funext hΘ, h0⟩
  have h := circleDegree_spec γ
  rw [← hΘ', hn] at h
  have h' := mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) h
  apply Multiplicative.toAdd.injective
  exact_mod_cast h'

theorem circleExp_pi : Circle.exp π = -1 :=
  Circle.ext (by rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one, exp_pi_mul_I])

theorem circleExp_half_even (r : ℝ) (k : ℤ) (h : r = ((2 * k : ℤ) : ℝ) * (2 * π)) :
    Circle.exp (r / 2) = 1 := by
  rw [show r / 2 = k * (2 * π) by rw [h]; push_cast; ring, Circle.exp_int_mul_two_pi]

theorem circleExp_half_odd (r : ℝ) (k : ℤ) (h : r = ((2 * k + 1 : ℤ) : ℝ) * (2 * π)) :
    Circle.exp (r / 2) = -1 := by
  rw [show r / 2 = k * (2 * π) + π by rw [h]; push_cast; ring, Circle.exp_add,
    Circle.exp_int_mul_two_pi, circleExp_pi, one_mul]

theorem mapOfEq_mk {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (h : C(Y, Z)) {x : Y}
    {y : Z} (hx : h x = y) (p : Path x x) :
    FundamentalGroup.mapOfEq h hx (FundamentalGroup.fromPath (.mk p)) =
      FundamentalGroup.fromPath (.mk ((p.map h.continuous).cast hx.symm hx.symm)) := by
  rw [FundamentalGroup.mapOfEq_apply]; rfl

theorem conj_cast_refl {Y : Type} [TopologicalSpace Y] {x y : Y} (hy : y = x)
    (δ : FundamentalGroup Y y) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl x).cast rfl hy).symm δ =
      (CategoryTheory.eqToIso (congrArg FundamentalGroupoid.mk hy)).conj δ := by
  subst hy
  have h1 : (CategoryTheory.Groupoid.isoEquivHom (FundamentalGroupoid.mk y)
      (FundamentalGroupoid.mk y)).symm ⟦((Path.refl y).cast rfl rfl).symm⟧ =
        CategoryTheory.Iso.refl _ := by
    ext; simp [Path.refl_symm]; rfl
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath, h1]; rfl

theorem kleinReflect_invol (δ : FundamentalGroup KleinFiber kleinPoint) :
    FundamentalGroup.mapOfEq kleinReflect kleinReflect_point
      (FundamentalGroup.mapOfEq kleinReflect kleinReflect_point δ) = δ := by
  induction δ using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [mapOfEq_mk, mapOfEq_mk]
    refine congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
      (Path.ext (funext fun s => ?_))
    apply Subtype.ext; apply Subtype.ext
    show ((kleinReflect (kleinReflect (p s))).1 : Circle × ℝ × ℂ) = (p s).1
    simp [kleinReflect]

def reflAut : MulAut (FundamentalGroup KleinFiber kleinPoint) where
  toFun := FundamentalGroup.mapOfEq kleinReflect kleinReflect_point
  invFun := FundamentalGroup.mapOfEq kleinReflect kleinReflect_point
  left_inv := kleinReflect_invol
  right_inv := kleinReflect_invol
  map_mul' := map_mul _

def reflOut : OuterAut (FundamentalGroup KleinFiber kleinPoint) := QuotientGroup.mk reflAut

theorem reflOut_sq : reflOut ^ 2 = 1 := by
  rw [reflOut, ← QuotientGroup.mk_pow]
  have : reflAut ^ 2 = 1 := MulEquiv.ext fun δ => kleinReflect_invol δ
  rw [this, QuotientGroup.mk_one]

def kleinFiberMonodromy : TopCat.FiberMonodromy kleinProj (1 : Circle) kleinPoint where
  toHom := (zpowersHom _ reflOut).comp circleDegree
  isTransport γ := by
    have hn := circleDegree_spec γ
    set n := Multiplicative.toAdd (circleDegree (FundamentalGroup.fromPath (.mk γ))) with hn_def
    have h0 : ∀ z : KleinFiber, kleinLift γ (0, z) = z.1 := fun z => by
      apply Subtype.ext
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · simp [kleinLift, fiber_base z]
      · simp [kleinLift, angleLift_zero]
    have htoHom : ((zpowersHom _ reflOut).comp circleDegree)
        (FundamentalGroup.fromPath (.mk γ)) = reflOut ^ n := by
      simp [hn_def]
    rcases Int.even_or_odd' n with ⟨k, hk | hk⟩
    · have hw := circleExp_half_even (angleLift γ 1) k (by rw [← hn, hk])
      refine ⟨kleinLift γ, ContinuousMap.id _, Path.refl _, 1, fun _ _ => rfl, h0,
        fun z => ?_, fun δ => (TopCat.conj_refl_map_id _ δ).symm, ?_⟩
      · apply Subtype.ext
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · simp [kleinLift, fiber_base z]
        · change (z.1 : Circle × ℝ × ℂ).2.2 =
            (z.1 : Circle × ℝ × ℂ).2.2 * (Circle.exp (angleLift γ 1 / 2) : ℂ)
          rw [hw, Circle.coe_one, mul_one]
      · rw [htoHom, hk, zpow_mul, zpow_two, ← sq, reflOut_sq, one_zpow, QuotientGroup.mk_one]
    · have hw := circleExp_half_odd (angleLift γ 1) k (by rw [← hn, hk])
      refine ⟨kleinLift γ, kleinReflect, (Path.refl _).cast rfl kleinReflect_point, reflAut,
        fun _ _ => rfl, h0, fun z => ?_, fun δ => ?_, ?_⟩
      · apply Subtype.ext
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · simp [kleinLift, kleinReflect, fiber_base z]
        · change -(z.1 : Circle × ℝ × ℂ).2.2 =
            (z.1 : Circle × ℝ × ℂ).2.2 * (Circle.exp (angleLift γ 1 / 2) : ℂ)
          rw [hw, Circle.coe_neg, Circle.coe_one, mul_neg_one]
      · rw [conj_cast_refl]; rfl
      · rw [htoHom, hk, zpow_add_one, zpow_mul, zpow_two, ← sq, reflOut_sq, one_zpow, one_mul]
        rfl


theorem fiber_norm (e : KleinFiber) :
    ‖((e.1 : Circle × ℝ × ℂ).2.1 : ℂ) + ((e.1 : Circle × ℝ × ℂ).2.2.re : ℂ) * Complex.I‖ = 1 := by
  obtain ⟨h1, h2⟩ := e.1.2
  have hb := fiber_base e
  set a := (e.1 : Circle × ℝ × ℂ).2.1
  set z := (e.1 : Circle × ℝ × ℂ).2.2
  rw [hb, Circle.coe_one, mul_one] at h2
  have him : z.im * z.im = 0 := by
    have := congrArg Complex.re h2
    simp [Complex.normSq_apply] at this
    linarith
  have him0 : z.im = 0 := mul_self_eq_zero.mp him
  have hn : normSq ((a : ℂ) + (z.re : ℂ) * Complex.I) = 1 := by
    rw [Complex.normSq_add_mul_I, ← h1, Complex.normSq_apply, him0]; ring
  have h3 : ‖(a : ℂ) + (z.re : ℂ) * Complex.I‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hn]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3

def fiberToCircle : C(KleinFiber, Circle) where
  toFun e := ⟨((e.1 : Circle × ℝ × ℂ).2.1 : ℂ) + ((e.1 : Circle × ℝ × ℂ).2.2.re : ℂ) * Complex.I,
    mem_sphere_zero_iff_norm.2 (fiber_norm e)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

theorem fiberToCircle_point : fiberToCircle kleinPoint = 1 :=
  Circle.ext (by
    change ((1 : ℝ) : ℂ) + (((0 : ℂ).re : ℝ) : ℂ) * Complex.I = ((1 : Circle) : ℂ)
    simp)

def baseLoop : Path (1 : Circle) 1 where
  toFun s := Circle.exp (2 * π * s)
  continuous_toFun := by fun_prop
  source' := by simp [Circle.exp_zero]
  target' := by simp

def fiberLoop : Path kleinPoint kleinPoint where
  toFun s := ⟨⟨((1 : Circle), Real.cos (2 * π * s), (Real.sin (2 * π * s) : ℂ)), by
    refine ⟨?_, ?_⟩
    · simp only [Complex.normSq_ofReal]; nlinarith [Real.sin_sq_add_cos_sq (2 * π * s)]
    · simp only [Complex.normSq_ofReal, Circle.coe_one, mul_one]; push_cast; ring⟩, rfl⟩
  continuous_toFun := by fun_prop
  source' := by
    apply Subtype.ext; apply Subtype.ext
    simp [kleinPoint]
  target' := by
    apply Subtype.ext; apply Subtype.ext
    simp [kleinPoint]

theorem circleDegree_baseLoop :
    circleDegree (FundamentalGroup.fromPath (.mk baseLoop)) = Multiplicative.ofAdd 1 :=
  circleDegree_eq _ ⟨fun s => 2 * π * s, by fun_prop⟩ (fun _ => rfl) (by simp) 1 (by simp)

def fiberDegree : FundamentalGroup KleinFiber kleinPoint →* Multiplicative ℤ :=
  circleDegree.comp (FundamentalGroup.mapOfEq fiberToCircle fiberToCircle_point)

theorem fiberDegree_fiberLoop :
    fiberDegree (FundamentalGroup.fromPath (.mk fiberLoop)) = Multiplicative.ofAdd 1 := by
  rw [fiberDegree, MonoidHom.comp_apply, mapOfEq_mk]
  refine circleDegree_eq _ ⟨fun s => 2 * π * s, by fun_prop⟩ (fun s => ?_) (by simp) 1 (by simp)
  apply Circle.ext
  change Complex.exp (((2 * π * (s : ℝ) : ℝ) : ℂ) * Complex.I) =
    ((Real.cos (2 * π * s) : ℝ) : ℂ) + (((Real.sin (2 * π * s) : ℂ).re : ℝ) : ℂ) * Complex.I
  rw [Complex.exp_mul_I, Complex.ofReal_re, Complex.ofReal_cos, Complex.ofReal_sin]

theorem fiberDegree_reflAut_fiberLoop :
    fiberDegree (reflAut (FundamentalGroup.fromPath (.mk fiberLoop))) =
      Multiplicative.ofAdd (-1) := by
  change fiberDegree (FundamentalGroup.mapOfEq kleinReflect kleinReflect_point _) = _
  rw [mapOfEq_mk, fiberDegree, MonoidHom.comp_apply, mapOfEq_mk]
  refine circleDegree_eq _ ⟨fun s => -(2 * π * s), by fun_prop⟩ (fun s => ?_) (by simp) (-1)
    (by simp)
  apply Circle.ext
  change Complex.exp (((-(2 * π * (s : ℝ)) : ℝ) : ℂ) * Complex.I) =
    ((Real.cos (2 * π * s) : ℝ) : ℂ) + (((-(Real.sin (2 * π * s) : ℂ)).re : ℝ) : ℂ) * Complex.I
  rw [Complex.exp_mul_I, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_neg,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]


theorem conj_range_normal {G : Type*} [Group G] :
    (MulAut.conj : G →* MulAut G).range.Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ φ
    refine ⟨φ g, MulEquiv.ext fun δ => ?_⟩
    simp [MulAut.conj_apply, MulAut.mul_apply]

theorem reflOut_ne_one : reflOut ≠ 1 := by
  intro h
  rw [reflOut, QuotientGroup.eq_one_iff] at h
  have := conj_range_normal (G := FundamentalGroup KleinFiber kleinPoint)
  obtain ⟨g, hg⟩ := Subgroup.normalClosure_le_normal
    (N := (MulAut.conj : FundamentalGroup KleinFiber kleinPoint →* _).range)
    (fun x hx => hx) h
  have e := congrArg fiberDegree (MulEquiv.congr_fun hg (FundamentalGroup.fromPath (.mk fiberLoop)))
  rw [fiberDegree_reflAut_fiberLoop, MulAut.conj_apply, map_mul, map_mul, map_inv,
    fiberDegree_fiberLoop, mul_comm (fiberDegree g), mul_inv_cancel_right] at e
  exact absurd (Multiplicative.ofAdd.injective e) (by decide)

theorem kleinFiberMonodromy_toHom_baseLoop :
    kleinFiberMonodromy.toHom (FundamentalGroup.fromPath (.mk baseLoop)) = reflOut := by
  simp [kleinFiberMonodromy, circleDegree_baseLoop]

theorem kleinFiberMonodromy_toHom_ne_one : kleinFiberMonodromy.toHom ≠ 1 := fun h =>
  reflOut_ne_one (by rw [← kleinFiberMonodromy_toHom_baseLoop, h, MonoidHom.one_apply])

end KleinBottle

end RT.Witnesses.Topology.Sheaves.LocalSystem.Monodromy
