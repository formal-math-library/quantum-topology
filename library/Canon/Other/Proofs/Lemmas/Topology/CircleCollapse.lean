import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedHomology
import Canon.Other.Proofs.Lemmas.Topology.CircleLiftLoops
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Degrees of loops under maps to the circle, and a collapse of an arc

The degree of a loop under a map to the circle is read from any lift, adds under products, and
vanishes exactly when the map has a real lift. A map of the circle which sends the whole arc of
angles at most `2` to `1` has a lift of its quotient by the identity, so following it keeps all
degrees.

## Main results

* `Canon.windingHom_mul`, `Canon.windingHom_map`
* `Canon.exists_circleLift_of_windingHom_eq_one`
* `Canon.windingHom_eq_of_homotopy`
* `Canon.windingHom_collapse`
-/

noncomputable section

open Set Topology Real
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every loop has a lift under a map to the circle, increasing by an integral number of turns. -/
theorem exists_lift_loop (f : C(X, Circle)) {x : X} (l : Path x x) :
    ∃ (k : ℤ) (L : C(I, ℝ)), (∀ s, Circle.exp (L s) = f (l s)) ∧ L 1 - L 0 = 2 * π * k := by
  obtain ⟨b, hb⟩ := Circle.exp_surjective (f x)
  obtain ⟨L, hL, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts (f.comp l.toContinuousMap) b
    (by simp [hb])
  have hL' : ∀ s, Circle.exp (L s) = f (l s) := fun s => congrFun hL s
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hL' 1).trans
    ((congrArg f (l.target.trans l.source.symm)).trans
    (hL' 0).symm))
  exact ⟨k, L, hL', by rw [hk]; ring⟩

/-- The degree of a loop is the increase of any lift, in turns. -/
theorem windingHom_of_lift (f : C(X, Circle)) {x : X} (l : Path x x) {k : ℤ} (L : C(I, ℝ))
    (hL : ∀ s, Circle.exp (L s) = f (l s)) (hd : L 1 - L 0 = 2 * π * k) :
    windingHom f x (FundamentalGroup.fromPath (mk l)) = Multiplicative.ofAdd k := by
  rw [← windingHom_conj f (Path.refl x) l L hL hd]
  refine congrArg (windingHom f x ∘ FundamentalGroup.fromPath) ?_
  simp [Path.Homotopic.Quotient.mk_trans]

/-- Multiplying maps to the circle adds degrees. -/
theorem windingHom_mul (f g : C(X, Circle)) (x : X) :
    windingHom (f * g) x = windingHom f x * windingHom g x := by
  refine MonoidHom.ext fun γ => ?_
  induction γ using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨k, L, hL, hd⟩ := exists_lift_loop f l
  obtain ⟨j, M, hM, hd'⟩ := exists_lift_loop g l
  show windingHom (f * g) x (FundamentalGroup.fromPath (mk l)) =
    windingHom f x (FundamentalGroup.fromPath (mk l)) *
      windingHom g x (FundamentalGroup.fromPath (mk l))
  rw [windingHom_of_lift f l L hL hd, windingHom_of_lift g l M hM hd', ← ofAdd_add]
  refine windingHom_of_lift _ l (L + M) (fun s => ?_) ?_
  · simp [Circle.exp_add, hL, hM]
  · simp only [ContinuousMap.add_apply, Int.cast_add]
    linarith

/-- The degree under a composite is the degree of the image loop. -/
theorem windingHom_map (f : C(Y, Circle)) (i : C(X, Y)) (x : X) (γ : FundamentalGroup X x) :
    windingHom (f.comp i) x γ = windingHom f (i x) (FundamentalGroup.map i x γ) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨k, L, hL, hd⟩ := exists_lift_loop (f.comp i) l
  show windingHom (f.comp i) x (FundamentalGroup.fromPath (mk l)) =
    windingHom f (i x) (FundamentalGroup.fromPath (mk (l.map i.continuous)))
  rw [windingHom_of_lift _ l L hL hd, windingHom_of_lift f (l.map i.continuous) L hL hd]

/-- A map with a real lift has degree zero on every loop. -/
theorem windingHom_eq_one_of_lift (f : C(X, Circle)) (θ : C(X, ℝ))
    (h : ∀ y, Circle.exp (θ y) = f y) (x : X) : windingHom f x = 1 := by
  refine MonoidHom.ext fun γ => ?_
  induction γ using Path.Homotopic.Quotient.ind with | mk l => ?_
  exact windingHom_of_lift f l (θ.comp l.toContinuousMap) (fun s => h _) (by simp)

/-- The inverse map has the opposite degrees. -/
theorem windingHom_inv (f : C(X, Circle)) (x : X) : windingHom f⁻¹ x = (windingHom f x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← windingHom_mul, inv_mul_cancel]
  exact windingHom_eq_one_of_lift _ 0 (fun _ => by simp) x

/-- The degree of a product of powers is the combination of the degrees. -/
theorem windingHom_prod_zpow {ι : Type*} [Fintype ι] (f : ι → C(X, Circle)) (c : ι → ℤ) (x : X)
    (γ : FundamentalGroup X x) :
    (windingHom (∏ i, f i ^ c i) x γ).toAdd = ∑ i, c i * (windingHom (f i) x γ).toAdd := by
  let φ : C(X, Circle) →* Multiplicative ℤ :=
    MonoidHom.mk' (fun h => windingHom h x γ) fun a b => by
      rw [windingHom_mul, MonoidHom.mul_apply]
  show (φ (∏ i, f i ^ c i)).toAdd = _
  simp only [map_prod, map_zpow, toAdd_prod, toAdd_zpow, smul_eq_mul]
  rfl

/-- The degree of a loop does not change when the map moves continuously. -/
theorem windingHom_eq_of_homotopy (H : C(I × X, Circle)) {x : X} (l : Path x x) :
    windingHom (H.comp ⟨fun y => (0, y), by fun_prop⟩) x (FundamentalGroup.fromPath (mk l)) =
      windingHom (H.comp ⟨fun y => (1, y), by fun_prop⟩) x (FundamentalGroup.fromPath (mk l)) := by
  obtain ⟨k, L, hL, hd⟩ := exists_lift_loop (H.comp ⟨fun y => ((0 : I), y), by fun_prop⟩) l
  let G : C(I × I, Circle) := H.comp ((ContinuousMap.id I).prodMap l.toContinuousMap)
  have h0 : ∀ t, G (0, t) = Circle.exp (L t) := fun t => (hL t).symm
  set Γ := Circle.isCoveringMap_exp.liftHomotopy G L h0
  have hΓ : ∀ q, Circle.exp (Γ q) = G q := fun q =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G L h0) q
  have hΓ0 : ∀ t, Γ (0, t) = L t := Circle.isCoveringMap_exp.liftHomotopy_zero G L h0
  -- the number of turns is a continuous lift of a constant map
  have hconst := Circle.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun s : I => Γ (s, 1) - Γ (s, 0)) (g₂ := fun _ : I => L 1 - L 0) (by fun_prop)
    continuous_const (funext fun s => by
      show Circle.exp (Γ (s, 1) - Γ (s, 0)) = Circle.exp (L 1 - L 0)
      rw [Circle.exp_sub, Circle.exp_sub, hΓ, hΓ, hL, hL]
      simp [G])
    0 (by simp [hΓ0])
  rw [windingHom_of_lift _ l L hL hd, windingHom_of_lift _ l ⟨fun t => Γ (1, t), by fun_prop⟩
    (fun t => hΓ (1, t)) ((congrFun hconst 1).trans hd)]

/-- On a path connected, locally path connected space a map of degree zero on all loops at one
point has a real lift. -/
theorem exists_circleLift_of_windingHom_eq_one [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, Circle)) (x : X) (h : windingHom f x = 1) :
    ∃ θ : C(X, ℝ), ∀ y, Circle.exp (θ y) = f y := by
  refine exists_circleLift_of_loops f fun a q => ?_
  obtain ⟨k, L, hL, hd⟩ := exists_lift_loop f q
  have hk := windingHom_conj f (PathConnectedSpace.somePath x a) q L hL hd
  rw [h, MonoidHom.one_apply, ← ofAdd_zero] at hk
  have h01 : L 1 = L 0 := by
    rw [← Multiplicative.ofAdd.injective hk, Int.cast_zero, mul_zero] at hd
    linarith
  have he : Circle.exp (L 0) = f a := by rw [hL, q.source]
  let P : Path (L 0) (L 0) := ⟨L, rfl, h01⟩
  have hP : (P.map Circle.exp.continuous).cast he.symm he.symm = q.map f.continuous :=
    Path.ext (funext hL)
  show mk (q.map f.continuous) = mk (Path.refl (f a))
  rw [← hP, Path.Homotopic.Quotient.eq]
  have hnull := (SimplyConnectedSpace.paths_homotopic P (Path.refl (L 0))).map
    ⟨Circle.exp, Circle.exp.continuous⟩
  have gen : ∀ {c : Circle} (e : f a = c) (p : Path c c), p.Homotopic (Path.refl c) →
      (p.cast e e).Homotopic (Path.refl (f a)) := by
    rintro c rfl p hp
    exact hp
  refine gen he.symm _ ?_
  exact hnull

/-- The number `(cos 2 - 1) / 2`, between `-1` and `cos 2`. -/
def circleCollapseCentre : ℝ := (Real.cos 2 - 1) / 2

/-- The complex number whose direction is the collapse at `z`. -/
def collapseVector (z : Circle) : ℂ :=
  ⟨(z : ℂ).re - circleCollapseCentre, (z : ℂ).im * max 0 (Real.cos 2 - (z : ℂ).re)⟩

theorem circleCollapseCentre_mem :
    -1 < circleCollapseCentre ∧ circleCollapseCentre < Real.cos 2 := by
  have h : Real.cos π < Real.cos 2 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) le_rfl (by linarith [Real.pi_gt_d2])
  rw [Real.cos_pi] at h
  constructor <;> unfold circleCollapseCentre <;> linarith

theorem re_collapseVector_of_le {z : Circle} (h : Real.cos 2 ≤ (z : ℂ).re) :
    0 < (collapseVector z).re ∧ (collapseVector z).im = 0 := by
  refine ⟨?_, ?_⟩
  · show 0 < (z : ℂ).re - circleCollapseCentre
    linarith [circleCollapseCentre_mem.2]
  · show (z : ℂ).im * max 0 _ = 0
    rw [max_eq_left (by linarith), mul_zero]

theorem collapseVector_mul_conj_mem_slitPlane (z : Circle) :
    collapseVector z * starRingEnd ℂ (z : ℂ) ∈ Complex.slitPlane := by
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  have hxy : x * x + y * y = 1 := by
    have := Circle.normSq_coe z
    rwa [Complex.normSq_apply] at this
  have hd := circleCollapseCentre_mem
  have hc := Real.cos_le_one 2
  rw [Complex.mem_slitPlane_iff]
  have hre : (collapseVector z * starRingEnd ℂ (z : ℂ)).re =
      (x - circleCollapseCentre) * x + y * y * max 0 (Real.cos 2 - x) := by
    simp [collapseVector, x, y]; ring
  have him : (collapseVector z * starRingEnd ℂ (z : ℂ)).im =
      y * (x * max 0 (Real.cos 2 - x) - (x - circleCollapseCentre)) := by
    simp [collapseVector, x, y]; ring
  rw [hre, him]
  rcases eq_or_ne y 0 with hy | hy
  · left
    rcases mul_self_eq_one_iff.1 (by simpa [hy] using hxy : x * x = 1) with hx | hx <;>
      rw [hy, hx] <;> nlinarith
  · by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.1 hcon
    rw [not_not, mul_eq_zero, or_iff_right hy, sub_eq_zero] at h2
    rw [not_lt, ← h2] at h1
    rcases eq_or_lt_of_le (le_max_left 0 (Real.cos 2 - x)) with hm | hm
    · rw [← hm, mul_zero] at h2
      have : max 0 (Real.cos 2 - x) = 0 := hm.symm
      linarith [max_eq_left_iff.1 this]
    · nlinarith

/-- The angle from `z` to its collapse. -/
def collapseAngle : C(Circle, ℝ) :=
  ⟨fun z => Complex.arg (collapseVector z * starRingEnd ℂ (z : ℂ)),
    ContinuousOn.comp_continuous (s := Complex.slitPlane)
      (fun w hw => (Complex.continuousAt_arg hw).continuousWithinAt)
      (by
        have h : Continuous collapseVector :=
          Complex.equivRealProdCLM.symm.continuous.comp
            (f := fun z : Circle => ((z : ℂ).re - circleCollapseCentre,
              (z : ℂ).im * max 0 (Real.cos 2 - (z : ℂ).re))) (by fun_prop)
        exact h.mul (Complex.continuous_conj.comp continuous_subtype_val))
      collapseVector_mul_conj_mem_slitPlane⟩

/-- A map of the circle of degree one which sends the arc of angles at most `2` to `1`. -/
def collapse : C(Circle, Circle) :=
  ⟨fun z => z * Circle.exp (collapseAngle z), by fun_prop⟩

theorem collapse_eq_one {z : Circle} (h : Real.cos 2 ≤ (z : ℂ).re) : collapse z = 1 := by
  obtain ⟨hre, him⟩ := re_collapseVector_of_le h
  set r := (collapseVector z).re
  have hv : collapseVector z = (r : ℂ) := Complex.ext rfl (by simp [him])
  refine Circle.ext ?_
  show (z : ℂ) * (Circle.exp (collapseAngle z) : ℂ) = 1
  have hn : ‖(r : ℂ) * starRingEnd ℂ (z : ℂ)‖ = r := by
    rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hre.le]
  have key := Complex.norm_mul_exp_arg_mul_I ((r : ℂ) * starRingEnd ℂ (z : ℂ))
  rw [hn] at key
  have hexp : (Circle.exp (collapseAngle z) : ℂ) = starRingEnd ℂ (z : ℂ) := by
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hre.ne' : (r : ℂ) ≠ 0) ?_
    rw [Circle.coe_exp, show collapseAngle z = Complex.arg ((r : ℂ) * starRingEnd ℂ (z : ℂ)) from
      congrArg (fun w => Complex.arg (w * starRingEnd ℂ (z : ℂ))) hv]
    exact key
  rw [hexp, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]

/-- The angles at most `2` are collapsed. -/
theorem collapse_exp_eq_one {t : ℝ} (h : |t| ≤ 2) : collapse (Circle.exp t) = 1 := by
  refine collapse_eq_one ?_
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs t]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) Real.two_le_pi h

/-- Following the collapse keeps all degrees. -/
theorem windingHom_collapse (f : C(X, Circle)) (x : X) :
    windingHom (collapse.comp f) x = windingHom f x := by
  rw [show collapse.comp f = f * ⟨fun y => Circle.exp (collapseAngle (f y)), by fun_prop⟩ from
    ContinuousMap.ext fun y => rfl, windingHom_mul,
    windingHom_eq_one_of_lift ⟨fun y => Circle.exp (collapseAngle (f y)), by fun_prop⟩
      (collapseAngle.comp f) (fun y => rfl) x, mul_one]

end Canon

end
