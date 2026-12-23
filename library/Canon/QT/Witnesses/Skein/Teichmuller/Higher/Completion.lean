import Canon.Skein.Teichmuller.Higher.Completion
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.Order.Circular.ZMod
import Mathlib.Topology.Category.TopCat.Basic

noncomputable section

open CategoryTheory HigherTeichmuller
open scoped Manifold NNReal

namespace QT.Witnesses.Skein.Teichmuller.Higher.Completion

/-- The circle `ℝ/ℤ`. -/
abbrev Circ : Type := AddCircle (1 : ℝ)

theorem isAddQuotientCoveringMap_circ :
    IsAddQuotientCoveringMap ((↑) : ℝ → Circ) (AddSubgroup.zmultiples (1 : ℝ)) :=
  AddCircle.isAddQuotientCoveringMap_coe 1

theorem isCoveringMap_circ : IsCoveringMap ((↑) : ℝ → Circ) :=
  isAddQuotientCoveringMap_circ.isCoveringMap

/-- A chosen lift `θ̃ ∈ ℝ` of each angle `θ ∈ ℝ/ℤ`. -/
def angleLift (x : Circ) : ℝ := (QuotientAddGroup.mk_surjective x).choose

theorem coe_angleLift (x : Circ) : ((angleLift x : ℝ) : Circ) = x :=
  (QuotientAddGroup.mk_surjective x).choose_spec

/-- The chosen lift as a point of the fibre. -/
def angleFib (x : Circ) : ((↑) : ℝ → Circ) ⁻¹' {x} := ⟨angleLift x, coe_angleLift x⟩

/-- The winding number (in turns) of a homotopy class of paths, relative to the chosen lifts. -/
def windNum {x y : Circ} (γ : Path.Homotopic.Quotient x y) : ℝ :=
  (isCoveringMap_circ.monodromy γ (angleFib x) : ℝ) - angleLift y

theorem windNum_refl (x : Circ) : windNum (.refl x) = 0 := by
  simp [windNum, IsCoveringMap.monodromy_refl, angleFib]

theorem windNum_trans {x y z : Circ} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) : windNum (γ.trans δ) = windNum γ + windNum δ := by
  have hp := isAddQuotientCoveringMap_circ
  obtain ⟨g, hg⟩ := hp.toMultiplicative.exists_toPermFiber_eq (angleFib y)
    (isCoveringMap_circ.monodromy γ (angleFib x))
  have key := hp.toMultiplicative.monodromy_toPermFiber (γ := δ) (e := angleFib y) (g := g)
  simp only [windNum, IsCoveringMap.monodromy_trans_apply, ← hg]
  rw [key]
  have hs : ∀ r : ℝ, g • r = (g.toAdd : ℝ) + r := fun _ => rfl
  simp only [IsQuotientCoveringMap.toPermFiber_apply_apply_coe, hs, angleFib]
  ring

/-- The monodromy of the covering, read off from an explicit lift of a path. -/
theorem monodromy_coe_eq {x y : Circ} (γ : Path x y) (Γ : C(unitInterval, ℝ))
    (hΓ : ∀ t, ((Γ t : ℝ) : Circ) = γ t) (h0 : Γ 0 = angleLift x) :
    (isCoveringMap_circ.monodromy (.mk γ) (angleFib x) : ℝ) = Γ 1 := by
  have : Γ = isCoveringMap_circ.liftPath γ (angleLift x) (γ.source.trans (coe_angleLift x).symm) :=
    (isCoveringMap_circ.eq_liftPath_iff' _).2 ⟨funext hΓ, h0⟩
  rw [this]
  rfl

/-- The winding number of a loop, read off from any lift of it. -/
theorem windNum_of_lift {x : Circ} (γ : Path x x) (Γ : C(unitInterval, ℝ))
    (hΓ : ∀ t, ((Γ t : ℝ) : Circ) = γ t) : windNum (.mk γ) = Γ 1 - Γ 0 := by
  unfold windNum
  rw [monodromy_coe_eq γ ⟨fun t => Γ t + (angleLift x - Γ 0), by fun_prop⟩ (fun t => ?_) (by simp)]
  · simp only [ContinuousMap.coe_mk]
    ring
  · change ((Γ t + (angleLift x - Γ 0) : ℝ) : Circ) = γ t
    rw [AddCircle.coe_add, AddCircle.coe_sub, coe_angleLift, hΓ, hΓ, γ.source, sub_self, add_zero]

theorem windNum_of_const {x c : Circ} (γ : Path x x) (h : ∀ t, γ t = c) :
    windNum (.mk γ) = 0 := by
  rw [windNum_of_lift γ (ContinuousMap.const _ (angleLift c))
    (fun t => (coe_angleLift c).trans (h t).symm)]
  simp

theorem exists_lift {x y : Circ} (γ : Path x y) :
    ∃ Γ : C(unitInterval, ℝ), ∀ t, ((Γ t : ℝ) : Circ) = γ t := by
  have h := (isCoveringMap_circ.eq_liftPath_iff' _).1
    (rfl : isCoveringMap_circ.liftPath γ (angleLift x) (γ.source.trans (coe_angleLift x).symm) =
      isCoveringMap_circ.liftPath γ (angleLift x) (γ.source.trans (coe_angleLift x).symm))
  exact ⟨isCoveringMap_circ.liftPath γ (angleLift x) (γ.source.trans (coe_angleLift x).symm),
    fun t => congrFun h.1 t⟩

/-- A loop whose second half is antipodal to its first half has odd winding number. -/
theorem windNum_odd {x : Circ} (γ : Path x x)
    (h : ∀ s t : unitInterval, (t : ℝ) = s + 1 / 2 → γ t = γ s + ((1 / 2 : ℝ) : Circ)) :
    ∃ k : ℤ, windNum (.mk γ) = 1 + 2 * (k : ℝ) := by
  obtain ⟨Γ, hΓ⟩ := exists_lift γ
  have memLo : ∀ t : unitInterval, (t : ℝ) / 2 ∈ unitInterval := fun t => by
    constructor <;> linarith [t.2.1, t.2.2]
  have memHi : ∀ t : unitInterval, ((t : ℝ) + 1) / 2 ∈ unitInterval := fun t => by
    constructor <;> linarith [t.2.1, t.2.2]
  have contLo : Continuous fun t : unitInterval => (t : ℝ) / 2 := by fun_prop
  have contHi : Continuous fun t : unitInterval => ((t : ℝ) + 1) / 2 := by fun_prop
  obtain ⟨lo, hlo⟩ : ∃ f : C(unitInterval, unitInterval), ∀ t, (f t : ℝ) = (t : ℝ) / 2 :=
    ⟨⟨fun t => ⟨(t : ℝ) / 2, memLo t⟩, contLo.subtype_mk memLo⟩, fun _ => rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ f : C(unitInterval, unitInterval), ∀ t, (f t : ℝ) = ((t : ℝ) + 1) / 2 :=
    ⟨⟨fun t => ⟨((t : ℝ) + 1) / 2, memHi t⟩, contHi.subtype_mk memHi⟩, fun _ => rfl⟩
  have hh : ∀ t, γ (hi t) = γ (lo t) + ((1 / 2 : ℝ) : Circ) := fun t =>
    h _ _ (by rw [hlo, hhi]; ring)
  have key : (fun t => Γ (hi t)) = fun t => Γ (lo t) + (Γ (hi 0) - Γ (lo 0)) := by
    refine isCoveringMap_circ.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t => ?_) 0
      (by ring)
    change ((Γ (hi t) : ℝ) : Circ) = ((Γ (lo t) + (Γ (hi 0) - Γ (lo 0)) : ℝ) : Circ)
    rw [AddCircle.coe_add, AddCircle.coe_sub]
    simp only [hΓ, hh]
    abel
  have e1 : hi 1 = 1 := Subtype.ext (by rw [hhi, Set.Icc.coe_one]; norm_num)
  have e2 : lo 1 = hi 0 :=
    Subtype.ext (by rw [hlo, hhi, Set.Icc.coe_one, Set.Icc.coe_zero]; norm_num)
  have e3 : lo 0 = 0 := Subtype.ext (by rw [hlo, Set.Icc.coe_zero]; norm_num)
  have h1 := congrFun key 1
  simp only [e1, e2, e3] at h1
  have h2 : ((Γ (hi 0) - Γ 0 - 1 / 2 : ℝ) : Circ) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, hΓ, hΓ, hh, e3]
    abel
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h2)
  have hk' : (k : ℝ) = Γ (hi 0) - Γ 0 - 1 / 2 := (zsmul_one k).symm.trans hk
  refine ⟨k, ?_⟩
  rw [windNum_of_lift γ Γ hΓ]
  linarith

/-- The loop `t ↦ x + k t`, winding `k` times around `ℝ/ℤ`. -/
def circleLoop (x : Circ) (k : ℤ) : Path x x where
  toFun t := x + (((k : ℝ) * t : ℝ) : Circ)
  continuous_toFun := continuous_const.add ((AddCircle.continuous_mk' 1).comp (by fun_prop))
  source' := by simp
  target' := by
    simp only [Set.Icc.coe_one, mul_one, add_eq_left]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨k, by simp⟩

theorem windNum_circleLoop (x : Circ) (k : ℤ) : windNum (.mk (circleLoop x k)) = k := by
  unfold windNum
  rw [monodromy_coe_eq _ ⟨fun t => angleLift x + k * t, by fun_prop⟩ (fun t => ?_) (by simp)]
  · simp
  · simp [circleLoop, coe_angleLift]

/-- The winding number along `ℝ/ℤ`, as a functor `Π₁(ℝ/ℤ) ⥤ ℝ` (written multiplicatively). -/
def windBase : FundamentalGroupoid Circ ⥤ SingleObj (Multiplicative ℝ) where
  obj _ := SingleObj.star _
  map γ := .ofAdd (windNum γ)
  map_id x := by
    change Multiplicative.ofAdd (windNum (.refl x.as)) = 1
    rw [windNum_refl]; rfl
  map_comp γ δ := by
    change Multiplicative.ofAdd (windNum (γ.trans δ)) = .ofAdd (windNum δ) * .ofAdd (windNum γ)
    rw [windNum_trans, add_comm]; rfl

/-- The winding number of `f ∘ γ`, as a functor `Π₁(X) ⥤ ℝ`. -/
def windFunctor {X : Type*} [TopologicalSpace X] (f : C(X, Circ)) :
    FundamentalGroupoid X ⥤ SingleObj (Multiplicative ℝ) :=
  FundamentalGroupoid.map f ⋙ windBase

/-- The pair of winding numbers of `f ∘ γ` and `g ∘ γ`, as a functor `Π₁(X) ⥤ ℝ²`. -/
def windPairFunctor {X : Type*} [TopologicalSpace X] (f g : C(X, Circ)) :
    FundamentalGroupoid X ⥤ SingleObj (Multiplicative ℝ × Multiplicative ℝ) where
  obj _ := SingleObj.star _
  map γ := ((windFunctor f).map γ, (windFunctor g).map γ)
  map_id x := Prod.ext ((windFunctor f).map_id x) ((windFunctor g).map_id x)
  map_comp γ δ := Prod.ext ((windFunctor f).map_comp γ δ) ((windFunctor g).map_comp γ δ)

/-- `exp(π i b) [[1, a], [0, 1]]`. -/
def upperMat (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (Real.pi * Complex.I * b) • !![1, (a : ℂ); 0, 1]

theorem upperMat_mul (a b a' b' : ℝ) :
    upperMat a b * upperMat a' b' = upperMat (a + a') (b + b') := by
  simp only [upperMat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
  congr 1
  · congr 1; push_cast; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem upperMat_zero_zero : upperMat 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperMat]

/-- `(a, b) ↦ exp(π i b) [[1, a], [0, 1]]`, a homomorphism `ℝ² → GL₂(ℂ)`. -/
def upperHom : Multiplicative ℝ × Multiplicative ℝ →* GL (Fin 2) ℂ where
  toFun w := ⟨upperMat w.1.toAdd w.2.toAdd, upperMat (-w.1.toAdd) (-w.2.toAdd),
    by rw [upperMat_mul, add_neg_cancel, add_neg_cancel, upperMat_zero_zero],
    by rw [upperMat_mul, neg_add_cancel, neg_add_cancel, upperMat_zero_zero]⟩
  map_one' := Units.ext upperMat_zero_zero
  map_mul' w w' := Units.ext (by simp [upperMat_mul])

/-- The group `GL₂(ℂ)`, as a subgroup of itself. -/
abbrev G2 : Subgroup (GL (Fin 2) ℂ) := ⊤

/-- `upperHom` with values in `G2`. -/
def upperHom' : Multiplicative ℝ × Multiplicative ℝ →* G2 :=
  upperHom.codRestrict G2 fun _ => Subgroup.mem_top _

/-- The matrix of an element of `G2`. -/
abbrev mat (g : G2) : Matrix (Fin 2) (Fin 2) ℂ := ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)

theorem inv_entries {g : GL (Fin 2) ℂ} (h : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) :
    ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
      ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
        = 1 ∧
      ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
        = 1 := by
  have e00 := congrFun (congrFun (Units.inv_mul g) 0) 0
  have e10 := congrFun (congrFun (Units.inv_mul g) 1) 0
  have e11 := congrFun (congrFun (Units.inv_mul g) 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h, mul_zero, add_zero, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e00 e10 e11
  have hg : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := right_ne_zero_of_mul_eq_one e00
  have h10 : ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
    (mul_eq_zero.1 e10).resolve_right hg
  exact ⟨h10, e00, by simpa [h10] using e11⟩

/-- The Borel subgroup of `G2`: the matrices whose lower-left entry vanishes, i.e. the
stabiliser of the flag `⟨e₁⟩`. -/
def borel : Subgroup G2 where
  carrier := {g | mat g 1 0 = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [mat, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  one_mem' := by simp [mat]
  inv_mem' {g} h := (inv_entries (g := (g : GL (Fin 2) ℂ)) h).1

/-- The unipotent radical `U` of `borel`: upper unitriangular matrices. -/
def unipotentRadical : Subgroup G2 where
  carrier := {g | mat g 1 0 = 0 ∧ mat g 0 0 = 1 ∧ mat g 1 1 = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [mat, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  one_mem' := by simp [mat]
  inv_mem' {g} h := by
    obtain ⟨h1, h2, h3⟩ := inv_entries (g := (g : GL (Fin 2) ℂ)) h.1
    simp only [h.2.1, h.2.2, mul_one] at h2 h3
    exact ⟨h1, h2, h3⟩

theorem upperHom'_mem_borel (w : Multiplicative ℝ × Multiplicative ℝ) : upperHom' w ∈ borel := by
  change (upperMat _ _) 1 0 = 0
  simp [upperMat]

theorem upperHom'_mem_unipotentRadical (a : Multiplicative ℝ) :
    upperHom' (a, 1) ∈ unipotentRadical := by
  refine ⟨upperHom'_mem_borel _, ?_, ?_⟩ <;> change (upperMat _ _) _ _ = 1 <;> simp [upperMat]

theorem isUnipotent_upperHom (a : Multiplicative ℝ) : (upperHom (a, 1)).IsUnipotent :=
  ⟨2, by
    change (upperMat _ _ - 1) ^ 2 = 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperMat, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `s_G = −1 ∈ GL₂(ℂ)`. -/
def sG : G2 := ⟨-1, Subgroup.mem_top _⟩

theorem upperHom'_fibre : upperHom' (1, .ofAdd 1) = sG := by
  refine Subtype.ext (Units.ext ?_)
  change upperMat _ _ = -1
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperMat, Complex.exp_pi_mul_I]

theorem upperHom'_odd (k : ℤ) :
    upperHom' (Multiplicative.ofAdd 0, Multiplicative.ofAdd (1 + 2 * (k : ℝ))) = sG := by
  refine Subtype.ext (Units.ext ?_)
  change upperMat 0 (1 + 2 * (k : ℝ)) = -1
  have h : Complex.exp (Real.pi * Complex.I * ((1 + 2 * (k : ℝ) : ℝ) : ℂ)) = -1 := by
    rw [show (Real.pi * Complex.I * ((1 + 2 * (k : ℝ) : ℝ) : ℂ) : ℂ) =
      Real.pi * Complex.I + k * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [upperMat, h]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem smul_mk_one {H : Type*} [Group H] {K : Subgroup H} {g : H} (hg : g ∈ K) :
    g • (QuotientGroup.mk 1 : H ⧸ K) = QuotientGroup.mk 1 := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
  simpa using K.inv_mem hg

/-- The direction (in turns, in the frame `∂_θ, ∂_r` of the annulus) of the tangential lift of the
peripheral loop at end `b`: `∂_θ` at one end, `−∂_θ` at the other. -/
def endDir (b : Bool) : Circ := if b then 0 else ((1 / 2 : ℝ) : Circ)

/-- The sense (`±1`) in which the peripheral loop at end `b` runs around the core. -/
def endSign (b : Bool) : ℤ := if b then 1 else -1

theorem endSign_ne_zero (b : Bool) : endSign b ≠ 0 := by cases b <;> simp [endSign]

theorem zpow_endSign (b : Bool) (y : ℂˣ) : (y ^ endSign b) ^ endSign b = y := by
  cases b <;> simp [endSign]

/-- The argument of a complex number, in turns. -/
def turn (z : ℂ) : Circ := ((z.arg / (2 * Real.pi) : ℝ) : Circ)

theorem turn_exp (w : ℂ) : turn (Complex.exp w) = ((w.im / (2 * Real.pi) : ℝ) : Circ) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log (Complex.exp_ne_zero w))
  have h : (Complex.exp w).arg = w.im + n * (2 * Real.pi) := by
    have h' := congrArg Complex.im hn
    rw [Complex.log_im, Complex.add_im] at h'
    rw [h']
    simp
  have hn0 : (((n : ℝ)) : Circ) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨n, by simp⟩
  rw [turn, h, add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne', AddCircle.coe_add, hn0,
    add_zero]

theorem turn_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : turn (z * w) = turn z + turn w := by
  obtain ⟨a, rfl⟩ : ∃ a, Complex.exp a = z := ⟨_, Complex.exp_log hz⟩
  obtain ⟨b, rfl⟩ : ∃ b, Complex.exp b = w := ⟨_, Complex.exp_log hw⟩
  rw [← Complex.exp_add]
  simp only [turn_exp]
  rw [Complex.add_im, add_div, AddCircle.coe_add]

theorem turn_neg_one : turn (-1) = ((1 / 2 : ℝ) : Circ) := by
  have h : Real.pi / (2 * Real.pi) = 1 / 2 := by
    rw [div_eq_div_iff Real.two_pi_pos.ne' two_ne_zero]; ring
  rw [turn, Complex.arg_neg_one, h]

theorem turn_I : turn Complex.I = ((1 / 4 : ℝ) : Circ) := by
  have h : Real.pi / 2 / (2 * Real.pi) = 1 / 4 := by
    rw [div_div, div_eq_div_iff (mul_ne_zero two_ne_zero Real.two_pi_pos.ne') four_ne_zero]; ring
  rw [turn, Complex.arg_I, h]

/-- The angle around the core of the annulus `ℂ − 0`, in turns. -/
def turnMap : C(ℂˣ, Circ) where
  toFun z := turn z
  continuous_toFun := continuous_iff_continuousAt.2 fun z₀ => by
    have h : (fun z : ℂˣ => turn (z : ℂ)) =
        fun z : ℂˣ => turn ((z : ℂ) / (z₀ : ℂ)) + turn (z₀ : ℂ) := by
      funext z
      rw [← turn_mul (div_ne_zero z.ne_zero z₀.ne_zero) z₀.ne_zero, div_mul_cancel₀ _ z₀.ne_zero]
    rw [h]
    have hs : (z₀ : ℂ) / (z₀ : ℂ) ∈ Complex.slitPlane := by
      rw [div_self z₀.ne_zero]; exact Complex.one_mem_slitPlane
    have h1 : ContinuousAt (fun z : ℂˣ => ((z : ℂ) / (z₀ : ℂ)).arg) z₀ :=
      ContinuousAt.comp (g := Complex.arg) (f := fun z : ℂˣ => (z : ℂ) / (z₀ : ℂ))
        (Complex.continuousAt_arg hs) (Units.continuous_val.div_const _).continuousAt
    have h2 : ContinuousAt (fun z : ℂˣ => turn ((z : ℂ) / (z₀ : ℂ))) z₀ :=
      (AddCircle.continuous_mk' 1).continuousAt.comp (h1.div_const _)
    exact h2.add continuousAt_const

theorem t2Space_units : T2Space ℂˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space

/-- The point `(2 + r) z` of `ℂ − 0`. -/
def outerCollar (z : Circle) (r : ℝ≥0) : ℂˣ :=
  Units.mk0 (((2 + (r : ℝ) : ℝ) : ℂ) * (z : ℂ))
    (mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Circle.coe_ne_zero z))

theorem norm_outerCollar (z : Circle) (r : ℝ≥0) : ‖(outerCollar z r : ℂ)‖ = 2 + (r : ℝ) := by
  rw [outerCollar, Units.val_mk0, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg zero_le_two r.coe_nonneg)]

theorem arg_outerCollar (z : Circle) (r : ℝ≥0) : (outerCollar z r : ℂ).arg = (z : ℂ).arg :=
  Complex.arg_real_mul _ (by positivity)

theorem outerCollar_polar {w : ℂˣ} (h : 2 ≤ ‖(w : ℂ)‖) :
    outerCollar (Circle.exp (w : ℂ).arg) (‖(w : ℂ)‖ - 2).toNNReal = w :=
  Units.ext (by
    rw [outerCollar, Units.val_mk0, Real.coe_toNNReal _ (sub_nonneg.2 h),
      show (2 : ℝ) + (‖(w : ℂ)‖ - 2) = ‖(w : ℂ)‖ by ring, Circle.coe_exp,
      Complex.norm_mul_exp_arg_mul_I])

theorem continuous_outerCollar :
    Continuous fun x : Circle × ℝ≥0 => outerCollar x.1 x.2 := by
  have hc : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have h : Continuous fun x : Circle × ℝ≥0 => ((2 + (x.2 : ℝ) : ℝ) : ℂ) * (x.1 : ℂ) :=
    (Complex.continuous_ofReal.comp
      (continuous_const.add (NNReal.continuous_coe.comp continuous_snd))).mul
      (hc.comp continuous_fst)
  exact Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2 h

/-- The cylinder at end `b` of the annulus `ℂ − 0`: `|z| ≥ 2` at one end, `|z| ≤ 1/2` at the
other. -/
def annulusCollar (b : Bool) (x : Circle × ℝ≥0) : ℂˣ := outerCollar x.1 x.2 ^ endSign b

theorem isClosedEmbedding_annulusCollar_end (b : Bool) :
    Topology.IsClosedEmbedding (annulusCollar b) := by
  haveI := t2Space_units
  have hk : Continuous fun w : ℂˣ =>
      ((AddCircle.toCircle (turnMap w), (‖(w : ℂ)‖ - 2).toNNReal) : Circle × ℝ≥0) :=
    (AddCircle.continuous_toCircle.comp turnMap.continuous).prodMk
      (continuous_real_toNNReal.comp
        ((continuous_norm.comp Units.continuous_val).sub continuous_const))
  refine Function.LeftInverse.isClosedEmbedding
    (f := fun y : ℂˣ => ((AddCircle.toCircle (turnMap (y ^ endSign b)),
      (‖((y ^ endSign b : ℂˣ) : ℂ)‖ - 2).toNNReal) : Circle × ℝ≥0))
    ?_ (hk.comp (continuous_zpow (endSign b)))
    ((continuous_zpow (endSign b)).comp continuous_outerCollar)
  rintro ⟨z, r⟩
  have e : annulusCollar b (z, r) ^ endSign b = outerCollar z r := zpow_endSign b _
  refine Prod.ext ?_ ?_
  · change AddCircle.toCircle (turnMap (annulusCollar b (z, r) ^ endSign b)) = z
    rw [e]
    change AddCircle.toCircle
      (((outerCollar z r : ℂ).arg / (2 * Real.pi) : ℝ) : Circ) = z
    rw [AddCircle.toCircle_apply_mk, arg_outerCollar, div_one, ← mul_div_assoc,
      mul_div_cancel_left₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  · change (‖((annulusCollar b (z, r) ^ endSign b : ℂˣ) : ℂ)‖ - 2).toNNReal = r
    rw [e, norm_outerCollar, add_sub_cancel_left, Real.toNNReal_coe]

theorem annulusCollar_false_ne_true (x x' : Circle × ℝ≥0) :
    annulusCollar false x ≠ annulusCollar true x' := fun h => by
  have h1 : (outerCollar x.1 x.2)⁻¹ = outerCollar x'.1 x'.2 :=
    (zpow_neg_one _).symm.trans (h.trans (zpow_one _))
  have h2 : outerCollar x'.1 x'.2 * outerCollar x.1 x.2 = 1 := by rw [← h1, inv_mul_cancel]
  have h3 := congrArg (fun y : ℂˣ => ‖(y : ℂ)‖) h2
  simp only [Units.val_mul, norm_mul, norm_outerCollar, Units.val_one, norm_one] at h3
  nlinarith [x.2.coe_nonneg, x'.2.coe_nonneg, mul_nonneg x'.2.coe_nonneg x.2.coe_nonneg]

theorem isClosedEmbedding_annulusCollar :
    Topology.IsClosedEmbedding fun x : Σ _ : Bool, Circle × ℝ≥0 => annulusCollar x.1 x.2 := by
  have hc := isClosedEmbedding_annulusCollar_end
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_sigma fun b => (hc b).continuous) ?_ ?_
  · rintro ⟨b, x⟩ ⟨b', x'⟩ h
    cases b <;> cases b'
    · exact congrArg (Sigma.mk (β := fun _ : Bool => Circle × ℝ≥0) false) ((hc false).injective h)
    · exact (annulusCollar_false_ne_true x x' h).elim
    · exact (annulusCollar_false_ne_true x' x h.symm).elim
    · exact congrArg (Sigma.mk (β := fun _ : Bool => Circle × ℝ≥0) true) ((hc true).injective h)
  · intro S hS
    have : (fun x : Σ _ : Bool, Circle × ℝ≥0 => annulusCollar x.1 x.2) '' S =
        ⋃ b, annulusCollar b '' (Sigma.mk (β := fun _ : Bool => Circle × ℝ≥0) b ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨⟨b, x⟩, hx, rfl⟩
        exact Set.mem_iUnion.2 ⟨b, x, hx, rfl⟩
      · intro hy
        obtain ⟨b, x, hx, rfl⟩ := Set.mem_iUnion.1 hy
        exact ⟨⟨b, x⟩, hx, rfl⟩
    rw [this]
    exact isClosed_iUnion_of_finite fun b =>
      (hc b).isClosedMap _
        (hS.preimage (continuous_sigmaMk (σ := fun _ : Bool => Circle × ℝ≥0) (i := b)))

theorem mem_image_annulusCollar {b : Bool} {y : ℂˣ} :
    y ∈ annulusCollar b '' {x | 0 < x.2} ↔ 2 < ‖((y ^ endSign b : ℂˣ) : ℂ)‖ := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [annulusCollar, zpow_endSign, norm_outerCollar]
    exact lt_add_of_pos_right _ (NNReal.coe_pos.2 hx)
  · intro h
    obtain ⟨w, rfl⟩ : ∃ w : ℂˣ, w ^ endSign b = y := ⟨y ^ endSign b, zpow_endSign b y⟩
    rw [zpow_endSign] at h
    exact ⟨(Circle.exp (w : ℂ).arg, (‖(w : ℂ)‖ - 2).toNNReal), Real.toNNReal_pos.2 (sub_pos.2 h),
      congrArg (fun u : ℂˣ => u ^ endSign b) (outerCollar_polar h.le)⟩

theorem mem_annulusCore {y : ℂˣ} :
    y ∈ (⋃ b, annulusCollar b '' {x | 0 < x.2})ᶜ ↔ 2⁻¹ ≤ ‖(y : ℂ)‖ ∧ ‖(y : ℂ)‖ ≤ 2 := by
  have hF : 2 < ‖((y ^ endSign false : ℂˣ) : ℂ)‖ ↔ ‖(y : ℂ)‖ < 2⁻¹ := by
    rw [show endSign false = -1 from rfl, zpow_neg_one, Units.val_inv_eq_inv_val, norm_inv,
      lt_inv_comm₀ two_pos (norm_pos_iff.2 y.ne_zero)]
  have hT : 2 < ‖((y ^ endSign true : ℂˣ) : ℂ)‖ ↔ 2 < ‖(y : ℂ)‖ := by
    rw [show endSign true = 1 from rfl, zpow_one]
  rw [Set.mem_compl_iff, Set.mem_iUnion, Bool.exists_bool, mem_image_annulusCollar,
    mem_image_annulusCollar, hF, hT, not_or, not_lt, not_lt]

theorem isCompact_annulusCore : IsCompact (⋃ b, annulusCollar b '' {x | 0 < x.2})ᶜ := by
  rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
  have : (Units.val : ℂˣ → ℂ) '' (⋃ b, annulusCollar b '' {x | 0 < x.2})ᶜ =
      Metric.closedBall 0 2 \ Metric.ball 0 2⁻¹ := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' := mem_annulusCore.1 hy
      exact ⟨mem_closedBall_zero_iff.2 hy'.2, fun h => not_lt.2 hy'.1 (mem_ball_zero_iff.1 h)⟩
    · intro hz
      have h1 : ‖z‖ ≤ 2 := mem_closedBall_zero_iff.1 hz.1
      have h2 : 2⁻¹ ≤ ‖z‖ := not_lt.1 fun h => hz.2 (mem_ball_zero_iff.2 h)
      have h0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h2)
      exact ⟨Units.mk0 z h0, mem_annulusCore.2 ⟨h2, h1⟩, rfl⟩
  rw [this]
  exact (isCompact_closedBall 0 2).diff Metric.isOpen_ball

/-- The circle `r = 0` of the cylinder at end `b`. -/
def endCircle (b : Bool) (t : ℝ) : ℂˣ := annulusCollar b (Circle.exp t, 0)

theorem endCircle_coe (b : Bool) (t : ℝ) : (endCircle b t : ℂ) =
    Complex.exp ((endSign b : ℂ) * (((Real.log 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
  rw [Complex.exp_int_mul, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log two_pos]
  simp [endCircle, annulusCollar, outerCollar]

theorem contMDiff_endCircle {n : WithTop ℕ∞} (b : Bool) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) n (endCircle b) := by
  have hf : (Units.val ∘ endCircle b) = fun t : ℝ =>
      Complex.exp ((endSign b : ℂ) * (((Real.log 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    funext (endCircle_coe b)
  have hd : ContDiff ℝ n fun t : ℝ =>
      Complex.exp ((endSign b : ℂ) * (((Real.log 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    (contDiff_const.mul (contDiff_const.add
      (Complex.ofRealCLM.contDiff.mul contDiff_const))).cexp
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) n (Units.val ∘ endCircle b) := by
    rw [hf]; exact hd.contMDiff
  exact ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val h

theorem hasDerivAt_endCircle (b : Bool) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (endCircle b s : ℂ))
      ((endCircle b t : ℂ) * ((endSign b : ℂ) * Complex.I)) t := by
  have hf : (fun s : ℝ => (endCircle b s : ℂ)) = fun s : ℝ =>
      Complex.exp ((endSign b : ℂ) * (((Real.log 2 : ℝ) : ℂ) + (s : ℂ) * Complex.I)) :=
    funext (endCircle_coe b)
  rw [hf, endCircle_coe]
  have h := ((((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add
    ((Real.log 2 : ℝ) : ℂ)).const_mul (endSign b : ℂ)).cexp
  exact h.congr_deriv (by simp)

/-- The derivative of the inclusion `ℂ − 0 → ℂ`. -/
def velCLM (p : ℂˣ) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Units.val : ℂˣ → ℂ) p

theorem contMDiff_units_val : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Units.val : ℂˣ → ℂ) :=
  Units.contMDiff_val

theorem velCLM_ne_zero {p : ℂˣ} {v : ℂ} (hv : v ≠ 0) : velCLM p v ≠ 0 := by
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, ℂ))
    (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) p)
  intro h0
  have h1 : L v = 0 := (DFunLike.congr_fun hL v).trans h0
  exact hv (L.injective (h1.trans (map_zero L).symm))

theorem velCLM_endCircle (b : Bool) (t : ℝ) :
    velCLM (endCircle b t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (endCircle b) t (1 : ℝ)) =
      (endCircle b t : ℂ) * ((endSign b : ℂ) * Complex.I) := by
  have h1 := mfderiv_comp t
    ((contMDiff_units_val.contMDiffAt (x := endCircle b t)).mdifferentiableAt (by simp))
    (((contMDiff_endCircle (n := 1) b).contMDiffAt (x := t)).mdifferentiableAt (by simp))
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (Units.val ∘ endCircle b) t =
      fderiv ℝ (Units.val ∘ endCircle b) t := mfderiv_eq_fderiv
  have h3 : velCLM (endCircle b t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (endCircle b) t (1 : ℝ)) =
      fderiv ℝ (Units.val ∘ endCircle b) t (1 : ℝ) :=
    (DFunLike.congr_fun (h2.symm.trans h1) (1 : ℝ)).symm
  exact h3.trans (hasDerivAt_endCircle b t).deriv

theorem endSign_mul_I_ne_zero (b : Bool) : (endSign b : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (Int.cast_ne_zero.2 (endSign_ne_zero b)) Complex.I_ne_zero

theorem mfderiv_endCircle_ne_zero (b : Bool) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (endCircle b) t ≠ 0 := fun h0 => by
  have h1 : @Eq ℂ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (endCircle b) t (1 : ℝ)) 0 :=
    DFunLike.congr_fun h0 (1 : ℝ)
  have h2 := (congrArg (velCLM (endCircle b t)) h1).trans (map_zero _)
  exact mul_ne_zero (endCircle b t).ne_zero (endSign_mul_I_ne_zero b)
    ((velCLM_endCircle b t).symm.trans h2)

/-- The open annulus `S¹ × ℝ`, as `ℂ − 0`, and its two ends, with `P` selecting the `l`-boundary
ones. -/
def annulusCut (P : Bool → Prop) : CutSurface.{0} where
  carrier := ℂˣ
  t2Space := t2Space_units
  Hole := Bool
  IsLBoundary := P
  collar := annulusCollar
  isClosedEmbedding_collar := isClosedEmbedding_annulusCollar
  isCompact_core := isCompact_annulusCore
  contMDiff_collar b := contMDiff_endCircle b
  mfderiv_collar_ne_zero b t := mfderiv_endCircle_ne_zero b t

/-- `T² − l`, the torus cut along a simple closed curve `l`: the open annulus, both ends
`l`-boundary components. -/
def torusCut : CutSurface.{0} := annulusCut fun _ => True

/-- The angle around the core of the annulus. -/
def annulusTurn (P : Bool → Prop) : C((annulusCut P).carrier, Circ) := turnMap

/-- The local system `γ ↦ [[1, w(γ)], [0, 1]]`, `w` the winding number around the core. -/
def annulusLocalSystem (P : Bool → Prop) :
    FundamentalGroupoid (annulusCut P).carrier ⥤ SingleObj G2 :=
  windFunctor (annulusTurn P) ⋙ SingleObj.mapHom _ _ (upperHom'.comp (MonoidHom.inl _ _))

/-- The framed unipotent local system with monodromy `[[1, ±1], [0, 1]]` around the two ends and
the flag `⟨e₁⟩` at both. -/
def annulusFramed (P : Bool → Prop) :
    UnipotentFramedLocalSystem (annulusCut P) G2 (G2 ⧸ borel) where
  ρ := annulusLocalSystem P
  framing _ := QuotientGroup.mk 1
  framing_fixed _ := smul_mk_one (upperHom'_mem_borel _)
  isUnipotent _ _ := isUnipotent_upperHom _

/-- Model of `X^un_{GL₂, T² − l}`: on `T² − l`, the `GL₂(ℂ)`-local system with monodromy
`[[1, 1], [0, 1]]` around the core, unipotent around both `l`-boundary components, framed by the
flag `⟨e₁⟩ ∈ GL₂/B`. -/
def torusCutFramed : UnipotentFramedLocalSystem torusCut G2 (G2 ⧸ borel) :=
  annulusFramed fun _ => True

theorem turnMap_endCircle_true (t : ℝ) :
    turnMap (endCircle true (2 * Real.pi * t)) = ((t : ℝ) : Circ) := by
  refine (congrArg turn (endCircle_coe _ _)).trans ((turn_exp _).trans
    (congrArg (fun r : ℝ => (r : Circ)) ?_))
  rw [show endSign true = 1 from rfl]
  simp only [Int.cast_one, one_mul, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  exact mul_div_cancel_left₀ _ Real.two_pi_pos.ne'

/-- The monodromy of `annulusFramed` around the core is the parabolic `[[1, 1], [0, 1]]`. -/
theorem monodromy_annulusFramed_core (P : Bool → Prop) :
    monodromy (annulusFramed P).ρ ((annulusCut P).peripheral true) = upperHom' (.ofAdd 1, 1) := by
  have hp : ∀ t : unitInterval, @Eq ℂˣ ((annulusCut P).peripheral true t)
      (endCircle true (2 * Real.pi * t)) := fun t => by
    first
      | rfl
      | (unfold CutSurface.peripheral; rfl)
  have h : windNum (.mk (((annulusCut P).peripheral true).map (annulusTurn P).continuous)) = 1 :=
    (windNum_of_lift _ ⟨fun t : unitInterval => (t : ℝ), continuous_subtype_val⟩ fun t =>
      ((congrArg turnMap (hp t)).trans (turnMap_endCircle_true t)).symm).trans (by simp)
  exact congrArg (fun a : ℝ => upperHom' (Multiplicative.ofAdd a, 1)) h

theorem upperHom'_ne_one : upperHom' (.ofAdd 1, 1) ≠ 1 := fun h => by
  have := congrArg (fun g : G2 => mat g 0 1) h
  simp [mat, upperHom', upperHom, upperMat] at this

/-- A tangent vector of `ℂ − 0`, as a complex number. -/
def vel (v : TangentBundle 𝓘(ℝ, ℂ) ℂˣ) : ℂ := velCLM v.proj v.snd

theorem continuous_vel : Continuous vel := by
  have h1 : Continuous (tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Units.val : ℂˣ → ℂ)) :=
    contMDiff_units_val.continuous_tangentMap (by simp)
  exact (continuous_snd (X := ℂ) (Y := ℂ)).comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous.comp h1)

/-- A nonzero tangent vector of `ℂ − 0`, as a nonzero complex number. -/
def velUnit : C(Manifold.PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ, ℂˣ) where
  toFun v := Units.mk0 (vel v.1) (velCLM_ne_zero v.2)
  continuous_toFun := Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
    (continuous_vel.comp continuous_subtype_val)

/-- The foot point of a nonzero tangent vector of `ℂ − 0`. -/
def tangentFoot : C(Manifold.PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ, ℂˣ) where
  toFun v := v.1.proj
  continuous_toFun :=
    (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂˣ → Type _)).comp
      continuous_subtype_val

/-- The direction of a nonzero tangent vector of `ℂ − 0`, in turns, in the frame `∂_θ, ∂_r`. -/
def tangentTurn : C(Manifold.PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ, Circ) where
  toFun v := turnMap (velUnit v) - turnMap (tangentFoot v) - ((1 / 4 : ℝ) : Circ)
  continuous_toFun := ((turnMap.continuous.comp velUnit.continuous).sub
    (turnMap.continuous.comp tangentFoot.continuous)).sub continuous_const

theorem tangentTurn_neg {p q : Manifold.PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ}
    (h0 : q.1.proj = p.1.proj) (hv : vel q.1 = -vel p.1) :
    tangentTurn q = tangentTurn p + ((1 / 2 : ℝ) : Circ) := by
  have hp : vel p.1 ≠ 0 := velCLM_ne_zero p.2
  change turn (vel q.1) - turn (q.1.proj : ℂˣ) - ((1 / 4 : ℝ) : Circ) =
    turn (vel p.1) - turn (p.1.proj : ℂˣ) - ((1 / 4 : ℝ) : Circ) + ((1 / 2 : ℝ) : Circ)
  rw [h0, hv, neg_eq_neg_one_mul, turn_mul (neg_ne_zero.2 one_ne_zero) hp, turn_neg_one]
  abel

theorem turn_endSign (b : Bool) :
    turn ((endSign b : ℂ) * Complex.I) - ((1 / 4 : ℝ) : Circ) = endDir b := by
  cases b
  · change turn (((-1 : ℤ) : ℂ) * Complex.I) - ((1 / 4 : ℝ) : Circ) = ((1 / 2 : ℝ) : Circ)
    rw [Int.cast_neg, Int.cast_one, turn_mul (neg_ne_zero.2 one_ne_zero) Complex.I_ne_zero,
      turn_neg_one, turn_I, add_sub_cancel_right]
  · change turn (((1 : ℤ) : ℂ) * Complex.I) - ((1 / 4 : ℝ) : Circ) = 0
    rw [Int.cast_one, one_mul, turn_I, sub_self]

/-- The velocity of the peripheral circle at end `b` has the constant direction `endDir b`. -/
theorem tangentTurn_velocity (b : Bool) (t : ℝ)
    (p : Manifold.PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ)
    (hp : p.1 = ⟨endCircle b t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (endCircle b) t (1 : ℝ)⟩) :
    tangentTurn p = endDir b := by
  have h1 : vel p.1 = (endCircle b t : ℂ) * ((endSign b : ℂ) * Complex.I) :=
    (congrArg vel hp).trans (velCLM_endCircle b t)
  have h2 : p.1.proj = endCircle b t := congrArg Bundle.TotalSpace.proj hp
  change turn (vel p.1) - turn (p.1.proj : ℂˣ) - ((1 / 4 : ℝ) : Circ) = endDir b
  rw [h1, h2, turn_mul (endCircle b t).ne_zero (endSign_mul_I_ne_zero b), add_sub_cancel_left,
    turn_endSign]

/-- The point `Re z · x + Im z · y` of an ellipse in the tangent plane at `p`. -/
def ellipse (p : ℂˣ) (x y z : ℂ) : ℂ := velCLM p (z.re • x + z.im • y)

theorem ellipse_neg (p : ℂˣ) (x y z : ℂ) : ellipse p x y (-z) = -ellipse p x y z := by
  unfold ellipse
  rw [Complex.neg_re, Complex.neg_im, neg_smul, neg_smul, ← neg_add, map_neg]

theorem coe_exp_half {s t : ℝ} (h : t = s + 1 / 2) :
    ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ) =
      -((Circle.exp (2 * Real.pi * s) : Circle) : ℂ) := by
  rw [Circle.coe_exp, Circle.coe_exp, h,
    show ((2 * Real.pi * (s + 1 / 2) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- The tangent direction winds an odd number of times along a circle around the fibre. -/
theorem windNum_fibre (v : Manifold.PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ)
    (e : TangentSpace 𝓘(ℝ, ℂ) v.1.proj) (h : LinearIndependent ℝ ![v.1.snd, e]) :
    ∃ k : ℤ, windNum (.mk ((FundamentalGroup.circleLoop (Surface.fibreCircle v e h)).map
      tangentTurn.continuous)) = 1 + 2 * (k : ℝ) := by
  have hγ : ∀ t : unitInterval,
      vel (FundamentalGroup.circleLoop (Surface.fibreCircle v e h) t).1 =
        ellipse v.1.proj v.1.snd e ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ) := fun t => by
    first
      | rfl
      | (unfold FundamentalGroup.circleLoop Surface.fibreCircle; rfl)
  refine windNum_odd _ fun s t hst => ?_
  exact tangentTurn_neg (p := FundamentalGroup.circleLoop (Surface.fibreCircle v e h) s)
    (q := FundamentalGroup.circleLoop (Surface.fibreCircle v e h) t) rfl
    ((hγ t).trans ((congrArg (ellipse v.1.proj v.1.snd e) (coe_exp_half hst)).trans
      ((ellipse_neg _ _ _ _).trans (congrArg Neg.neg (hγ s).symm))))

/-- The angle of the foot point around the core of the annulus. -/
def annulusFootTurn (P : Bool → Prop) : C((annulusCut P).tangent, Circ) :=
  turnMap.comp tangentFoot

/-- The direction of a tangent vector of the annulus. -/
def annulusTangentTurn (P : Bool → Prop) : C((annulusCut P).tangent, Circ) := tangentTurn

/-- The twisted local system on the punctured tangent bundle: `γ ↦ exp(π i w₂) [[1, w₁], [0, 1]]`,
`w₁` the winding around the core, `w₂` the winding of the tangent direction. -/
def annulusTwisted (P : Bool → Prop) :
    FundamentalGroupoid (annulusCut P).tangent ⥤ SingleObj G2 :=
  windPairFunctor (annulusFootTurn P) (annulusTangentTurn P) ⋙
    SingleObj.mapHom _ _ upperHom'

theorem monodromy_annulusTwisted {P : Bool → Prop} {x y : (annulusCut P).tangent}
    (γ : Path x y) : monodromy (annulusTwisted P) γ =
      upperHom' (.ofAdd (windNum (.mk (γ.map (annulusFootTurn P).continuous))),
        .ofAdd (windNum (.mk (γ.map (annulusTangentTurn P).continuous)))) :=
  rfl

/-- The translation of the line that takes `u` to `s`. -/
def realShift (s u r : ℝ) : ℝ := s + (r - u)

theorem realShift_self (s u : ℝ) : realShift s u u = s := by
  rw [realShift, sub_self, add_zero]

theorem hasMFDerivAt_realShift (s u : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (realShift s u) u (ContinuousLinearMap.id ℝ ℝ) := by
  have h0 := ((hasFDerivAt_id (𝕜 := ℝ) u).sub_const u).const_add s
  have h1 : HasFDerivAt (realShift s u) (ContinuousLinearMap.id ℝ ℝ) u := h0
  exact h1.hasMFDerivAt

/-- The velocity of a curve does not change when its parameter is translated. -/
theorem velocity_realShift {f g : ℝ → ℂˣ} {p : ℂˣ} {s u : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f s) (hp : p = f s)
    (h : ∀ r, g r = f (realShift s u r)) :
    (⟨p, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g u (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂˣ) =
      ⟨f s, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f s (1 : ℝ)⟩ := by
  obtain rfl : g = f ∘ realShift s u := funext h
  have hf' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f (realShift s u u) := by
    rw [realShift_self]
    exact hf
  have h1 := DFunLike.congr_fun
    (hf'.hasMFDerivAt.comp u (hasMFDerivAt_realShift s u)).mfderiv (1 : ℝ)
  have h2 : @Eq ℂ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f (realShift s u u) (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f s (1 : ℝ)) :=
    @congrArg ℝ ℂ _ _ (fun r => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f r (1 : ℝ)) (realShift_self s u)
  have h3 : @Eq ℂ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (f ∘ realShift s u) u (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f s (1 : ℝ)) := @Eq.trans ℂ _ _ _ h1 h2
  exact congrArg₂ (fun (q : ℂˣ) (v : ℂ) => (⟨q, v⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂˣ)) hp h3

/-- The velocity of an end circle, from any translated parameter. -/
theorem velocity_endCircle (b : Bool) {s u : ℝ} {p : ℂˣ} {c : ℝ → Circle}
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (endCircle b) s) (hp : p = endCircle b s)
    (h : ∀ r, c r = Circle.exp (realShift s u r)) :
    (⟨p, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun r : ℝ => annulusCollar b (c r, 0)) u (1 : ℝ)⟩ :
      TangentBundle 𝓘(ℝ, ℂ) ℂˣ) =
      ⟨endCircle b s, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (endCircle b) s (1 : ℝ)⟩ :=
  velocity_realShift hd hp fun r =>
    congrArg (fun z : Circle => annulusCollar b (z, 0)) (h r)

theorem exp_mul_exp_realShift (s r : ℝ) :
    Circle.exp s * Circle.exp r = Circle.exp (realShift s 0 r) := by
  rw [realShift, sub_zero, Circle.exp_add]

theorem exp_mul_exp_realShift' (s r : ℝ) :
    Circle.exp r * Circle.exp s = Circle.exp (realShift s 0 r) :=
  (mul_comm _ _).trans (exp_mul_exp_realShift s r)

theorem exp_realShift_arg (s r : ℝ) :
    Circle.exp r = Circle.exp (realShift s (Circle.exp s : ℂ).arg r) := by
  rw [realShift, Circle.exp_add, Circle.exp_sub, Circle.exp_arg]
  first
    | rw [mul_comm, div_mul_cancel]
    | simp

theorem monodromy_annulusTwisted_loop (P : Bool → Prop) (b : (annulusCut P).Hole) :
    ∃ a : Multiplicative ℝ,
      monodromy (annulusTwisted P) ((annulusCut P).loop b) = upperHom' (a, 1) := by
  have h : windNum (.mk (((annulusCut P).loop b).map (annulusTangentTurn P).continuous)) = 0 :=
    windNum_of_const (c := endDir b) _ fun t => by
      have hm := ((annulusCut P).contMDiff_collar b).mdifferentiable (by simp)
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (endCircle b) (2 * Real.pi * (t : ℝ)) :=
        hm (2 * Real.pi * (t : ℝ))
      refine tangentTurn_velocity b (2 * Real.pi * t) ((annulusCut P).loop b t) ?_
      delta CutSurface.loop FundamentalGroup.circleLoop ComplementaryLemmas.peripheralLift
      delta Manifold.PuncturedTangentBundle.tangentLift
      delta Manifold.PuncturedTangentBundle.circleVelocity
      first
        | exact velocity_endCircle b (u := 0)
            (c := fun r => Circle.exp (2 * Real.pi * (t : ℝ)) * Circle.exp r) hd rfl
            (exp_mul_exp_realShift _)
        | exact velocity_endCircle b (u := 0)
            (c := fun r => Circle.exp (2 * Real.pi * (t : ℝ)) * Circle.exp r) hd
            (congrArg (fun z : Circle => annulusCollar b (z, 0))
              ((exp_mul_exp_realShift (2 * Real.pi * (t : ℝ)) 0).trans
                (congrArg Circle.exp (realShift_self _ _))))
            (exp_mul_exp_realShift _)
        | exact velocity_endCircle b (u := 0)
            (c := fun r => Circle.exp r * Circle.exp (2 * Real.pi * (t : ℝ))) hd rfl
            (exp_mul_exp_realShift' _)
        | exact velocity_endCircle b (u := 0)
            (c := fun r => Circle.exp r * Circle.exp (2 * Real.pi * (t : ℝ))) hd
            (congrArg (fun z : Circle => annulusCollar b (z, 0))
              ((exp_mul_exp_realShift' (2 * Real.pi * (t : ℝ)) 0).trans
                (congrArg Circle.exp (realShift_self _ _))))
            (exp_mul_exp_realShift' _)
        | exact velocity_endCircle b (u := (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ).arg)
            (c := fun r => Circle.exp r) hd rfl (exp_realShift_arg _)
        | exact velocity_endCircle b (u := (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ).arg)
            (c := fun r => Circle.exp r) hd
            (congrArg (fun z : Circle => annulusCollar b (z, 0)) (Circle.exp_arg _))
            (exp_realShift_arg _)
        | exact Manifold.PuncturedTangentBundle.circleVelocity_exp ..
        | rfl
  exact ⟨_, (monodromy_annulusTwisted _).trans
    (congrArg (fun a : ℝ => upperHom' (Multiplicative.ofAdd (windNum
      (.mk (((annulusCut P).loop b).map (annulusFootTurn P).continuous))),
      Multiplicative.ofAdd a)) h)⟩

/-- The decorated twisted unipotent local system: monodromy `s = −1` around each fibre,
`[[1, ±1], [0, 1]]` along the tangential lifts of the ends, decoration `[1] ∈ GL₂/U` at each end
inherited from the surface. -/
def annulusDecorated (P : Bool → Prop) :
    UnipotentDecoratedLocalSystem (annulusCut P) G2 (G2 ⧸ unipotentRadical) sG where
  ρ := annulusTwisted P
  twisted v e h := by
    have h1 : windNum (.mk ((FundamentalGroup.circleLoop (Surface.fibreCircle v e h)).map
        (annulusFootTurn P).continuous)) = 0 :=
      windNum_of_const (c := annulusFootTurn P v) _ fun _ => rfl
    obtain ⟨k, hk⟩ := windNum_fibre v e h
    exact (monodromy_annulusTwisted _).trans
      ((congrArg₂ (fun a b : ℝ => upperHom' (Multiplicative.ofAdd a, Multiplicative.ofAdd b))
        h1 hk).trans (upperHom'_odd k))
  decoration _ := QuotientGroup.mk 1
  decoration_fixed j := by
    refine smul_mk_one ?_
    obtain ⟨a, ha⟩ := monodromy_annulusTwisted_loop P j.1
    rw [ha]
    exact upperHom'_mem_unipotentRadical _
  isUnipotent j _ := by
    obtain ⟨a, ha⟩ := monodromy_annulusTwisted_loop P j
    rw [ha]
    exact isUnipotent_upperHom _

/-- Model of `A^un_{GL₂, T² − l}`: on the punctured tangent bundle of `T² − l`, the twisted
`GL₂(ℂ)`-local system with monodromy `s_G = −1` around each fibre and `[[1, ±1], [0, 1]]` along the
tangential lifts of the two `l`-boundary components. -/
def torusCutDecorated : UnipotentDecoratedLocalSystem torusCut G2 (G2 ⧸ unipotentRadical) sG :=
  annulusDecorated fun _ => True

/-- Collapse the diagonal `{0, 2}` (`true`) or `{1, 3}` (`false`) of the square to a point. -/
def diagCollapse : Bool → Fin 4 → Fin 4
  | true, x => if x = 2 then 0 else x
  | false, x => if x = 3 then 1 else x

instance (a b c : Fin 4) : Decidable (sbtw a b c) :=
  decidable_of_iff _ Fin.sbtw_iff.symm

/-- A diagonal glues at most two points, and does not cross itself. -/
theorem diagCollapse_laws (d : Bool) :
    (∀ a b c : Fin 4, diagCollapse d a = diagCollapse d b → diagCollapse d a = diagCollapse d c →
      a = b ∨ a = c ∨ b = c) ∧
    ∀ a b c e : Fin 4, diagCollapse d a = diagCollapse d b → diagCollapse d c = diagCollapse d e →
      ¬(sbtw a c b ∧ sbtw b e a) := by
  cases d <;> decide

/-- A diagonal glues something. -/
theorem ker_diagCollapse_ne_bot (d : Bool) : Setoid.ker (diagCollapse d) ≠ ⊥ := fun h => by
  have h1 : ∀ x y : Fin 4, diagCollapse d x = diagCollapse d y → x = y := fun x y hxy => by
    have h2 : (Setoid.ker (diagCollapse d)).r x y := hxy
    rw [h] at h2
    exact h2
  clear h
  revert h1
  cases d <;> decide

/-- The two diagonals glue different points. -/
theorem ker_diagCollapse_injective {d d' : Bool}
    (h : Setoid.ker (diagCollapse d) = Setoid.ker (diagCollapse d')) : d = d' := by
  have h1 : ∀ x y : Fin 4, diagCollapse d x = diagCollapse d y →
      diagCollapse d' x = diagCollapse d' y := fun x y hxy => by
    have h2 : (Setoid.ker (diagCollapse d)).r x y := hxy
    rw [h] at h2
    exact h2
  clear h
  revert h1
  cases d <;> cases d' <;> decide

/-- The trivial group of permutations fixes every point. -/
theorem trivialPerm_smul (g : (⊥ : Subgroup (Equiv.Perm (Fin 4)))) (x : Fin 4) : g • x = x := by
  rw [Subsingleton.elim g 1, one_smul]

/-- The square, i.e. the disc with four marked boundary points, `G∞ = Fin 4` in its cyclic order,
with the trivial group acting and with its simple laminations: `none`, the empty one, and the two
diagonals `some true = {0, 2}`, `some false = {1, 3}` (the two diagonals cross, so there is no
other); a diagonal glues its endpoints. -/
def squareLaminated : LaminatedCyclicSet (Fin 4) (⊥ : Subgroup (Equiv.Perm (Fin 4))) where
  Lamination := Option Bool
  empty := none
  glue
    | none => ⊥
    | some b => Setoid.ker (diagCollapse b)
  glue_empty := rfl
  glue_pair l a b c hab hac := by
    cases l with
    | none => exact Or.inl hab
    | some d => exact (diagCollapse_laws d).1 a b c hab hac
  glue_nonCrossing l a b c e hab hce := by
    cases l with
    | none =>
      obtain rfl : a = b := hab
      exact fun h => sbtw_irrefl_left_right h.1
    | some d => exact (diagCollapse_laws d).2 a b c e hab hce
  sbtw_smul := by simp [trivialPerm_smul]
  glue_injective l l' h := by
    cases l with
    | none =>
      cases l' with
      | none => rfl
      | some d' => exact (ker_diagCollapse_ne_bot d' h.symm).elim
    | some d =>
      cases l' with
      | none => exact (ker_diagCollapse_ne_bot d h).elim
      | some d' => exact congrArg some (ker_diagCollapse_injective h)
  glue_smul := by simp [trivialPerm_smul]

/-- The diagonal `{0, 2}` glues its endpoints and nothing else. -/
theorem squareLaminated_glue_diag (x y : Fin 4) :
    (squareLaminated.glue (some true)).r x y ↔ x = y ∨ ({x, y} : Finset (Fin 4)) = {0, 2} := by
  change diagCollapse true x = diagCollapse true y ↔ _
  revert x y; decide

/-- The projective line `ℙ¹(ℂ)`. -/
abbrev P1 : Type := Projectivization ℂ (Fin 2 → ℂ)

/-- The topology of `ℙ¹(ℂ)`: the quotient topology from `ℂ² − 0`. -/
instance topP1 : TopologicalSpace P1 :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance

/-- Configurations of distinct points of `ℙ¹(ℂ)` indexed by `X`. -/
abbrev Conf (X : Type) : Type := {f : X → P1 // Function.Injective f}

instance (X : Type) : MulAction (Matrix.ProjGenLinGroup (Fin 2) ℂ) (Conf X) where
  smul g f := ⟨fun x => g • f.1 x, (MulAction.injective g).comp f.2⟩
  one_smul _ := Subtype.ext (funext fun _ => one_smul _ _)
  mul_smul g h _ := Subtype.ext (funext fun _ => mul_smul g h _)

/-- `M_{0,X}`: configurations of `|X|` distinct points on `ℙ¹(ℂ)` modulo `PGL₂(ℂ)`, with the
quotient topology. -/
def M0 (X : Type) : Type := MulAction.orbitRel.Quotient (Matrix.ProjGenLinGroup (Fin 2) ℂ) (Conf X)

instance (X : Type) : TopologicalSpace (M0 X) := inferInstanceAs (TopologicalSpace (Quotient _))

/-- Restriction of configurations along an injection `X → X'`. -/
def restrictConf {X X' : Type} (i : X → X') (hi : Function.Injective i) (f : Conf X') : Conf X :=
  ⟨f.1 ∘ i, f.2.comp hi⟩

theorem continuous_restrictConf {X X' : Type} (i : X → X') (hi : Function.Injective i) :
    Continuous (restrictConf i hi) :=
  ((continuous_pi fun x => (continuous_apply (i x)).comp continuous_subtype_val).subtype_mk
    (fun f : Conf X' => f.2.comp hi) :)

/-- The forgetful map `M_{0,X'} → M_{0,X}` along an injection `X → X'`. -/
def forget {X X' : Type} (i : X → X') (hi : Function.Injective i) : C(M0 X', M0 X) where
  toFun := Quotient.map' (restrictConf i hi) fun _ _ ⟨g, hg⟩ => ⟨g, by subst hg; rfl⟩
  continuous_toFun := Continuous.quotient_map' (continuous_restrictConf i hi) _

/-- The inverse system `X ↦ M_{0,X}` over the finite subsets of `C`, with the forgetful maps, as a
functor `(Finset C)ᵒᵖ ⥤ TopCat`. -/
def m0System (C : Type) : (Finset C)ᵒᵖ ⥤ TopCat.{0} where
  obj s := TopCat.of (M0 s.unop)
  map {s t} h := TopCat.ofHom (forget (fun x : t.unop => (⟨x.1, leOfHom h.unop x.2⟩ : s.unop)) (by
    intro a b e; have e1 := congrArg Subtype.val e; exact Subtype.ext e1))
  map_id _ := by ext x; induction x using Quotient.ind; rfl
  map_comp _ _ := by ext x; induction x using Quotient.ind; rfl

/-- Model of `M_{0,C}` for the infinite countable set `C = ℕ`: the system `X ↦ M_{0,X}` over the
finite subsets of `ℕ` with the forgetful maps, whose limit is `M_{0,ℕ}`. -/
def m0SystemNat : (Finset ℕ)ᵒᵖ ⥤ TopCat.{0} := m0System ℕ

end QT.Witnesses.Skein.Teichmuller.Higher.Completion
