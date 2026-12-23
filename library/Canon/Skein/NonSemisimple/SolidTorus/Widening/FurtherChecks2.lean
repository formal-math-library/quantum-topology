import Canon.Skein.NonSemisimple.SolidTorus
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

noncomputable section

local notation "ℂ₂" => ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)
local notation "𝕋" => AddCircle (1 : ℝ)

namespace AddCircleWinding

open Set Topology unitInterval

/-- The quotient map `ℝ → ℝ/ℤ` is a covering map. -/
theorem isCoveringMap : IsCoveringMap ((↑) : ℝ → 𝕋) := AddCircle.isCoveringMap_coe 1

/-- Two reals with the same image in `ℝ/ℤ` differ by an integer. -/
theorem exists_int_of_coe_eq {e e' : ℝ} (h : (e : 𝕋) = e') : ∃ n : ℤ, e' = e + n := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1
    (show ((e' - e : ℝ) : 𝕋) = 0 by rw [AddCircle.coe_sub, h, sub_self])
  exact ⟨n, by simp at hn; linarith⟩

/-- Adding an integer does not move a point of `ℝ/ℤ`. -/
theorem coe_add_int (a : ℝ) (n : ℤ) : ((a + n : ℝ) : 𝕋) = a := by
  rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

/-- The drift of a path from a lift `e` of its start: the end of its lift to `ℝ` minus `e`. -/
def drift {x y : 𝕋} (γ : Path x y) (e : ℝ) (h : x = e) : ℝ :=
  isCoveringMap.liftPath γ e (γ.source.trans h) 1 - e

/-- The drift does not change when the lift of the start moves by an integer. -/
theorem drift_add_int {x y : 𝕋} (γ : Path x y) (e : ℝ) (h : x = e) (n : ℤ)
    (h' : x = ((e + n : ℝ) : 𝕋)) : drift γ (e + n) h' = drift γ e h := by
  have key : (fun t => isCoveringMap.liftPath γ e (γ.source.trans h) t + n) =
      isCoveringMap.liftPath γ (e + n) (γ.source.trans h') := by
    refine (isCoveringMap.eq_liftPath_iff _).2 ⟨by fun_prop, funext fun t => ?_, ?_⟩
    · simp only [Function.comp_apply, coe_add_int]
      exact congr_fun (isCoveringMap.liftPath_lifts γ e (γ.source.trans h)) t
    · simp only [isCoveringMap.liftPath_zero]
  unfold drift
  rw [← key]
  ring

/-- The winding of a path in `ℝ/ℤ`: its drift from a chosen lift of its start. -/
def wind {x y : 𝕋} (γ : Path x y) : ℝ :=
  drift γ (QuotientAddGroup.mk_surjective x).choose
    (QuotientAddGroup.mk_surjective x).choose_spec.symm

/-- The drift from any lift of the start is the winding. -/
theorem drift_eq_wind {x y : 𝕋} (γ : Path x y) (e : ℝ) (h : x = e) : drift γ e h = wind γ := by
  have hc := (QuotientAddGroup.mk_surjective x).choose_spec
  obtain ⟨n, rfl⟩ := exists_int_of_coe_eq (hc.trans h)
  exact drift_add_int γ _ _ n h

/-- The lift of a path ends over the end of the path. -/
theorem coe_liftPath_one {x y : 𝕋} (γ : Path x y) (e : ℝ) (h : x = e) :
    y = ((isCoveringMap.liftPath γ e (γ.source.trans h) 1 : ℝ) : 𝕋) := by
  have := congr_fun (isCoveringMap.liftPath_lifts γ e (γ.source.trans h)) 1
  simpa using this.symm

/-- The winding adds on concatenations. -/
theorem wind_trans {x y z : 𝕋} (γ : Path x y) (γ' : Path y z) :
    wind (γ.trans γ') = wind γ + wind γ' := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← drift_eq_wind γ e rfl, ← drift_eq_wind (γ.trans γ') e rfl,
    ← drift_eq_wind γ' _ (coe_liftPath_one γ e rfl)]
  unfold drift
  have h1 := DFunLike.congr_fun (isCoveringMap.liftPath_trans rfl γ γ') 1
  rw [h1]
  simp only [ContinuousMap.coe_coe, Path.trans_apply]
  norm_num

/-- Homotopic paths have the same winding. -/
theorem wind_homotopic {x y : 𝕋} {γ γ' : Path x y} (hγ : γ.Homotopic γ') :
    wind γ = wind γ' := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← drift_eq_wind γ e rfl, ← drift_eq_wind γ' e rfl]
  unfold drift
  exact congrArg (· - e) (isCoveringMap.liftPath_apply_one_eq_of_homotopicRel hγ _ _ _)

/-- A constant path has winding `0`. -/
theorem wind_refl (x : 𝕋) : wind (Path.refl x) = 0 := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← drift_eq_wind _ e rfl]
  unfold drift
  have key : (fun _ => e) = isCoveringMap.liftPath (Path.refl (e : 𝕋)) e rfl :=
    (isCoveringMap.eq_liftPath_iff _).2 ⟨continuous_const, rfl, rfl⟩
  rw [← key, sub_self]

/-- The reversed path has the opposite winding. -/
theorem wind_symm {x y : 𝕋} (γ : Path x y) : wind γ.symm = -wind γ := by
  have h := wind_homotopic (Path.Homotopic.trans_symm γ)
  rw [wind_trans, wind_refl] at h
  linarith

/-- The winding of a loop is an integer. -/
theorem exists_int_wind {x : 𝕋} (γ : Path x x) : ∃ n : ℤ, wind γ = n := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨n, hn⟩ := exists_int_of_coe_eq (coe_liftPath_one γ e rfl).symm
  refine ⟨-n, ?_⟩
  rw [← drift_eq_wind γ e rfl, drift]
  push_cast
  linarith

/-- A loop of winding `0` is trivial in the fundamental group. -/
theorem fromPath_eq_one_of_wind_eq_zero {x : 𝕋} (γ : Path x x) (h : wind γ = 0) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = 1 := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← drift_eq_wind γ e rfl, drift, sub_eq_zero] at h
  let P : Path e e :=
    ⟨isCoveringMap.liftPath γ e (γ.source.trans rfl), isCoveringMap.liftPath_zero _ _ _, h⟩
  have hP : P.Homotopic (Path.refl e) := SimplyConnectedSpace.paths_homotopic _ _
  have hmap := hP.map ⟨((↑) : ℝ → 𝕋), isCoveringMap.continuous⟩
  have hγ : P.map isCoveringMap.continuous = γ := by
    ext t
    exact congr_fun (isCoveringMap.liftPath_lifts γ e (γ.source.trans rfl)) t
  rw [hγ] at hmap
  have hmap' : γ.Homotopic (Path.refl (e : 𝕋)) := hmap
  exact Quotient.sound hmap'

/-- The standard loop `t ↦ t` of `ℝ/ℤ` at `0`. -/
def stdLoop : Path (0 : 𝕋) 0 where
  toFun t := ((t : ℝ) : 𝕋)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [AddCircle.coe_period]

/-- The standard loop has winding `1`. -/
theorem wind_stdLoop : wind stdLoop = 1 := by
  have h0 : (0 : 𝕋) = ((0 : ℝ) : 𝕋) := by simp
  rw [← drift_eq_wind stdLoop 0 h0]
  unfold drift
  have key : (fun t : I => (t : ℝ)) = isCoveringMap.liftPath stdLoop 0 (stdLoop.source.trans h0) :=
    (isCoveringMap.eq_liftPath_iff _).2 ⟨continuous_subtype_val, rfl, rfl⟩
  rw [← key]
  simp

end AddCircleWinding

namespace FirstCohomologyClass

open Set Topology unitInterval AddCircleWinding

/-- The class `γ ↦ √−1 · (winding of γ)` in `H¹(ℝ/ℤ; ℂ/2ℤ)`. -/
def circleIrrationalClass : FirstCohomologyClass 𝕋 ℂ₂ where
  toFun γ := ((Complex.I * (wind γ : ℂ) : ℂ) : ℂ₂)
  homotopic hγ := by rw [wind_homotopic hγ]
  trans γ γ' := by
    rw [wind_trans, ← QuotientAddGroup.mk_add]
    push_cast
    ring_nf
  conj p γ := by
    rw [wind_trans, wind_trans, wind_symm, show -wind p + wind γ + wind p = wind γ by ring]

/-- `IsIrrational` is not the condition that is left when its integrality clause is dropped: on
the circle `ℝ/ℤ` the class `γ ↦ √−1 · (winding of γ)` is irrational, while not every loop is `0`
in `π₁^{ab}`. The printed condition `ω(x) ∉ ℤ/2ℤ` for `x ≠ 0` in `H₁(X; ℤ)` holds here and is not
empty. Catalogue: qt-def-irrational-cohomology-class. -/
theorem isIrrational_circleIrrationalClass_and_not_forall :
    circleIrrationalClass.IsIrrational ∧
      ¬ ∀ (x : 𝕋) (γ : Path x x),
        Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  refine ⟨fun x γ ⟨m, hm⟩ => ?_, fun hall => ?_⟩
  · obtain ⟨n, hn⟩ := exists_int_wind γ
    have h0 : wind γ = 0 := by
      change ((m : ℂ) : ℂ₂) = ((Complex.I * (wind γ : ℂ) : ℂ) : ℂ₂) at hm
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hm
      obtain ⟨k, hk⟩ := hm
      have := congrArg Complex.im hk
      rw [hn] at this
      simp at this
      rw [hn]
      exact_mod_cast this.symm
    rw [fromPath_eq_one_of_wind_eq_zero γ h0, map_one]
  · let φ : FundamentalGroup 𝕋 0 →* Multiplicative ℝ :=
      MonoidHom.mk' (fun g => Multiplicative.ofAdd (Quotient.lift (s := Path.Homotopic.setoid _ _)
        (fun γ => wind γ) (fun _ _ h => wind_homotopic h) g)) fun g h => by
        obtain ⟨p, rfl⟩ := Quotient.exists_rep (s := Path.Homotopic.setoid (0 : 𝕋) 0) g
        obtain ⟨q, rfl⟩ := Quotient.exists_rep (s := Path.Homotopic.setoid (0 : 𝕋) 0) h
        show Multiplicative.ofAdd (wind (q.trans p)) =
          Multiplicative.ofAdd (wind p) * Multiplicative.ofAdd (wind q)
        rw [wind_trans, add_comm, ofAdd_add]
    have h := congrArg (Abelianization.lift φ) (hall 0 stdLoop)
    rw [Abelianization.lift_apply_of, map_one] at h
    change Multiplicative.ofAdd (wind stdLoop) = 1 at h
    rw [wind_stdLoop] at h
    exact one_ne_zero (ofAdd_eq_one.1 h)

section PathConnected

variable {X : Type*} [TopologicalSpace X]

/-- The values of a class `ω` on loops at `x`, as a homomorphism `π₁(X, x) → A`. -/
def loopValueHom {A : Type*} [AddCommGroup A] (ω : FirstCohomologyClass X A) (x : X) :
    FundamentalGroup X x →* Multiplicative A :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (Quotient.lift (s := Path.Homotopic.setoid x x)
    (fun γ => ω.toFun γ) (fun _ _ h => ω.homotopic h) g)) fun g h => by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep (s := Path.Homotopic.setoid x x) g
    obtain ⟨q, rfl⟩ := Quotient.exists_rep (s := Path.Homotopic.setoid x x) h
    show Multiplicative.ofAdd (ω.toFun (q.trans p)) =
      Multiplicative.ofAdd (ω.toFun p) * Multiplicative.ofAdd (ω.toFun q)
    rw [ω.trans, add_comm, ofAdd_add]

/-- On a path-connected `X`, `IsIrrational ω` is the printed condition, in its contrapositive
form: an `x ∈ H₁(X; ℤ)` on which `ω` takes a value in `ℤ/2ℤ` is `0`; here `H₁(X; ℤ)` is read as
`π₁(X, x₀)^{ab}` at any base point `x₀` (Hurewicz) and `ω` as a homomorphism out of it.
Catalogue: qt-def-irrational-cohomology-class. -/
theorem isIrrational_iff [PathConnectedSpace X] (x₀ : X) (ω : FirstCohomologyClass X ℂ₂) :
    ω.IsIrrational ↔ ∀ h : Abelianization (FundamentalGroup X x₀),
      Multiplicative.toAdd (Abelianization.lift (loopValueHom ω x₀) h) ∈
        range (fun n : ℤ => ((n : ℂ) : ℂ₂)) → h = 1 := by
  refine ⟨fun hω h hh => ?_, fun H x γ hγ => ?_⟩
  · induction h using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨γ, rfl⟩ := Quotient.exists_rep (s := Path.Homotopic.setoid x₀ x₀) g
      exact hω x₀ γ hh
  · let q : Path x x₀ := PathConnectedSpace.somePath x x₀
    let γ' : Path x₀ x₀ := (q.symm.trans γ).trans q
    have h' : Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) = 1 :=
      H _ (by
        rw [Abelianization.lift_apply_of]
        change ω.toFun γ' ∈ _
        rw [ω.conj]
        exact hγ)
    let e := FundamentalGroup.fundamentalGroupMulEquivOfPath q
    have he : e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') :=
      Quotient.sound (Path.Homotopic.trans_assoc _ _ _).symm
    rw [← e.symm_apply_apply (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)), he,
      ← MulEquiv.coe_toMonoidHom, ← Abelianization.map_of, h', map_one]

end PathConnected

end FirstCohomologyClass
