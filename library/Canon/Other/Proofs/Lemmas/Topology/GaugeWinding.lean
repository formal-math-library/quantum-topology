import Canon.Other.Proofs.Lemmas.Topology.GaugePotential
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The monodromy of gauges in a commutative group along a periodic path

Local gauges with values in `ℤ` are the integral one-cocycles of a space. Along a path of period
`2π` their potentials grow by one constant a period, their monodromy, which is additive in the
gauges and does not change under homotopy through such paths.

## Main definitions

* `Canon.LocalGauges.mul`, `Canon.LocalGauges.pow`: products and powers of gauges;
* `Canon.LocalGauges.monodromy`: the growth of a potential over a period.

## Main results

* `Canon.LocalGauges.monodromy_congr_homotopy`
* `Canon.LocalGauges.monodromy_eq_zpow`
* `Canon.LocalGauges.exists_potential_circle`
-/

noncomputable section

open Topology Filter Set

namespace Canon.LocalGauges

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G : Type*} [CommGroup G]
  {ι κ : Type*} (L : LocalGauges X G ι) (L' : LocalGauges X G κ)

/-- The product of two families of gauges in a commutative group. -/
protected def mul : LocalGauges X G (ι × κ) where
  baseSet i := L.baseSet i.1 ∩ L'.baseSet i.2
  isOpen_baseSet i := (L.isOpen_baseSet i.1).inter (L'.isOpen_baseSet i.2)
  exists_mem x :=
    let ⟨i, hi⟩ := L.exists_mem x
    let ⟨k, hk⟩ := L'.exists_mem x
    ⟨(i, k), hi, hk⟩
  gauge i x := L.gauge i.1 x * L'.gauge i.2 x
  eventually_eq i j x hx := by
    filter_upwards [L.eventually_eq i.1 j.1 x ⟨hx.1.1, hx.2.1⟩,
      L'.eventually_eq i.2 j.2 x ⟨hx.1.2, hx.2.2⟩] with y h₁ h₂
    rw [mul_inv, mul_mul_mul_comm, h₁, h₂, mul_inv, mul_mul_mul_comm]

/-- A power of gauges in a commutative group. -/
protected def pow (n : ℤ) : LocalGauges X G ι where
  baseSet := L.baseSet
  isOpen_baseSet := L.isOpen_baseSet
  exists_mem := L.exists_mem
  gauge i x := L.gauge i x ^ n
  eventually_eq i j x hx := by
    filter_upwards [L.eventually_eq i j x hx] with y h
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_zpow, ← div_zpow, div_eq_mul_inv, h,
      div_eq_mul_inv]

variable {L L'}

/-- The product of potentials. -/
theorem IsPotential.mul {s t : X → G} (hs : L.IsPotential s) (ht : L'.IsPotential t) :
    (L.mul L').IsPotential (s * t) := fun i x hx => by
  filter_upwards [hs i.1 x hx.1, ht i.2 x hx.2] with y h₁ h₂
  simp only [Pi.mul_apply, LocalGauges.mul]
  rw [mul_inv, mul_mul_mul_comm, h₁, h₂, mul_inv, mul_mul_mul_comm]

/-- A power of a potential. -/
theorem IsPotential.pow {s : X → G} (hs : L.IsPotential s) (n : ℤ) :
    (L.pow n).IsPotential (s ^ n) := fun i x hx => by
  filter_upwards [hs i x hx] with y h
  simp only [Pi.pow_apply, LocalGauges.pow]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_zpow, ← div_zpow, div_eq_mul_inv, h,
    div_eq_mul_inv]

/-- Gauges that contain those of a subspace have the same potentials along maps into it. -/
theorem isPotential_comap_iff {κ : Type*} {Z : Type*} [TopologicalSpace Z]
    {M : LocalGauges Z G κ} {j : C(X, Z)} (e : ι → κ)
    (hb : ∀ i x, x ∈ L.baseSet i → j x ∈ M.baseSet (e i))
    (hg : ∀ i x, M.gauge (e i) (j x) = L.gauge i x) {f : C(Y, X)} {h : Y → G} :
    (M.comap (j.comp f)).IsPotential h ↔ (L.comap f).IsPotential h := by
  refine ⟨fun hh i y hy => ?_, fun hh => .of_exists fun y => ?_⟩
  · have := hh (e i) y (hb i _ hy)
    simpa [comap, hg] using this
  · obtain ⟨i, hi⟩ := L.exists_mem (f y)
    refine ⟨e i, hb i _ hi, ?_⟩
    have := hh i y hi
    simpa [comap, hg] using this

/-- A product with gauges that have a potential has one exactly when the first factor has. -/
theorem IsPotential.div {s t : X → G} (hs : (L.mul L').IsPotential s) (ht : L'.IsPotential t) :
    L.IsPotential (s / t) := fun i x hx => by
  obtain ⟨k, hk⟩ := L'.exists_mem x
  filter_upwards [hs (i, k) x ⟨hx, hk⟩, ht k x hk] with y h₁ h₂
  simp only [LocalGauges.mul] at h₁
  simp only [Pi.div_apply]
  calc s y / t y * (L.gauge i y)⁻¹
      = s y * (L.gauge i y * L'.gauge k y)⁻¹ * (t y * (L'.gauge k y)⁻¹)⁻¹ := by
        simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    _ = s x * (L.gauge i x * L'.gauge k x)⁻¹ * (t x * (L'.gauge k x)⁻¹)⁻¹ := by rw [h₁, h₂]
    _ = s x / t x * (L.gauge i x)⁻¹ := by
        simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- Any gauges to the power zero have the potential one. -/
theorem isPotential_pow_zero (L : LocalGauges X G ι) : (L.pow 0).IsPotential 1 :=
  fun i x _ => Eventually.of_forall fun y => by simp [LocalGauges.pow]

/-- On a preconnected set inside a member of the cover a potential is a constant times the
gauge. -/
theorem IsPotential.eq_of_isPreconnected {s : X → G} (hs : L.IsPotential s) {S : Set X}
    (hS : IsPreconnected S) {i : ι} (hi : S ⊆ L.baseSet i) {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    s a * (L.gauge i a)⁻¹ = s b * (L.gauge i b)⁻¹ := by
  have : PreconnectedSpace ↥S := Subtype.preconnectedSpace hS
  have hl : IsLocallyConstant fun z : ↥S => s z * (L.gauge i z)⁻¹ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
      continuous_subtype_val.continuousAt.eventually (hs i z (hi z.2))
  exact hl.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

variable (L) in
/-- The growth over a period of a potential along a path. -/
def monodromy (γ : C(ℝ, X)) : G :=
  (L.comap γ).exists_global.choose (2 * Real.pi) * ((L.comap γ).exists_global.choose 0)⁻¹

/-- Any potential along the path shows the monodromy. -/
theorem monodromy_eq {γ : C(ℝ, X)} {H : ℝ → G} (h : (L.comap γ).IsPotential H) :
    L.monodromy γ = H (2 * Real.pi) * (H 0)⁻¹ := by
  have hc : (L.comap γ).IsPotential (L.comap γ).exists_global.choose :=
    (L.comap γ).exists_global.choose_spec
  rw [monodromy, h.eq_mul hc 0 (2 * Real.pi)]
  simp [mul_comm, mul_left_comm, mul_assoc]

/-- A chosen potential along a path. -/
theorem exists_potential_path (γ : C(ℝ, X)) : ∃ H, (L.comap γ).IsPotential H :=
  (L.comap γ).exists_global

theorem monodromy_mul (γ : C(ℝ, X)) :
    (L.mul L').monodromy γ = L.monodromy γ * L'.monodromy γ := by
  obtain ⟨H, h⟩ := exists_potential_path (L := L) γ
  obtain ⟨H', h'⟩ := exists_potential_path (L := L') γ
  rw [monodromy_eq h, monodromy_eq h', monodromy_eq (L := L.mul L') (H := H * H') (h.mul h')]
  simp [mul_comm, mul_left_comm, mul_assoc]

theorem monodromy_pow (γ : C(ℝ, X)) (n : ℤ) : (L.pow n).monodromy γ = L.monodromy γ ^ n := by
  obtain ⟨H, h⟩ := exists_potential_path (L := L) γ
  rw [monodromy_eq h, monodromy_eq (L := L.pow n) (H := H ^ n) (h.pow n)]
  simp [mul_zpow]

/-- Along a periodic path in a space with a potential the monodromy is trivial. -/
theorem monodromy_eq_one {s : X → G} (hs : L.IsPotential s) {γ : C(ℝ, X)}
    (hγ : γ (2 * Real.pi) = γ 0) : L.monodromy γ = 1 := by
  rw [monodromy_eq (hs.comap γ), hγ, mul_inv_cancel]

theorem monodromy_comap {f : C(Y, X)} (γ : C(ℝ, Y)) :
    (L.comap f).monodromy γ = L.monodromy (f.comp γ) := by
  obtain ⟨H, h⟩ := exists_potential_path (L := L.comap f) γ
  rw [monodromy_eq h, monodromy_eq (L := L) (γ := f.comp γ) h]

/-- Monodromies agree along maps into a subspace with gauges that are contained in the others. -/
theorem monodromy_congr {κ : Type*} {Z : Type*} [TopologicalSpace Z]
    {M : LocalGauges Z G κ} {j : C(X, Z)} (e : ι → κ)
    (hb : ∀ i x, x ∈ L.baseSet i → j x ∈ M.baseSet (e i))
    (hg : ∀ i x, M.gauge (e i) (j x) = L.gauge i x) (γ : C(ℝ, X)) :
    M.monodromy (j.comp γ) = L.monodromy γ := by
  obtain ⟨H, h⟩ := exists_potential_path (L := L) γ
  rw [monodromy_eq h, monodromy_eq ((isPotential_comap_iff e hb hg).2 h)]

/-- A translation that fixes a map changes its potentials by a constant. -/
theorem IsPotential.translate {W : Type*} [TopologicalSpace W] [PreconnectedSpace W]
    {P : C(W, X)} {H : W → G} (hH : (L.comap P).IsPotential H) (T : C(W, W))
    (hT : P.comp T = P) (w w' : W) : H (T w) * (H w)⁻¹ = H (T w') * (H w')⁻¹ := by
  have h := hH.comp T
  rw [hT] at h
  rw [hH.eq_mul h w' w, mul_inv_cancel_right]

/-- Homotopic periodic paths have the same monodromy. -/
theorem monodromy_congr_homotopy (F : C(ℝ × ℝ, X))
    (hF : ∀ t r, F (t + 2 * Real.pi, r) = F (t, r)) {γ γ' : C(ℝ, X)} {a b : ℝ}
    (hγ : ∀ t, γ t = F (t, a)) (hγ' : ∀ t, γ' t = F (t, b)) :
    L.monodromy γ = L.monodromy γ' := by
  obtain ⟨H, hH⟩ := (L.comap F).exists_global
  have key : ∀ {δ : C(ℝ, X)} {r : ℝ}, (∀ t, δ t = F (t, r)) →
      L.monodromy δ = H (2 * Real.pi, r) * (H (0, r))⁻¹ := fun {δ r} hδ => by
    let i : C(ℝ, ℝ × ℝ) := ⟨fun t => (t, r), by fun_prop⟩
    have h := IsPotential.comp hH i
    rw [show F.comp i = δ from ContinuousMap.ext fun t => (hδ t).symm] at h
    exact monodromy_eq h
  let T : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun p => (p.1 + 2 * Real.pi, p.2), by fun_prop⟩
  rw [key hγ, key hγ']
  simpa [T] using IsPotential.translate hH T (ContinuousMap.ext fun p => hF p.1 p.2) (0, a) (0, b)

/-- A loop which winds `n` times in an image of a cylinder has the `n`th power of the monodromy
round it. -/
theorem monodromy_eq_zpow (P : C(ℝ × ℝ × ℝ, X))
    (hP : ∀ y, P (y + (2 * Real.pi, 0, 0)) = P y) {γ δ : C(ℝ, X)} (l : C(ℝ, ℝ × ℝ × ℝ))
    (hl : ∀ t, γ t = P (l t)) {n : ℤ} (hn : l (2 * Real.pi) = l 0 + (n * (2 * Real.pi), 0, 0))
    {b : ℝ × ℝ} (hδ : ∀ t, δ t = P (t, b)) : L.monodromy γ = L.monodromy δ ^ n := by
  obtain ⟨H, hH⟩ := (L.comap P).exists_global
  let T : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) := ⟨(· + (2 * Real.pi, 0, 0)), by fun_prop⟩
  set c := H (0 + (2 * Real.pi, 0, 0)) * (H 0)⁻¹
  have hc : ∀ y, H (y + (2 * Real.pi, 0, 0)) = c * H y := fun y => by
    have := IsPotential.translate hH T (ContinuousMap.ext hP) y 0
    exact mul_inv_eq_iff_eq_mul.1 this
  have hpow : ∀ (m : ℤ) y, H (y + (m * (2 * Real.pi), 0, 0)) = c ^ m * H y := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      intro y
      rw [show y + (((m : ℤ) + 1 : ℤ) * (2 * Real.pi), (0 : ℝ), (0 : ℝ)) =
          y + ((m : ℤ) * (2 * Real.pi), 0, 0) + (2 * Real.pi, 0, 0) by
        ext <;> simp [add_mul, add_assoc], hc, ih, ← mul_assoc, mul_comm c, zpow_add_one]
    | pred m ih =>
      intro y
      have := hc (y + (((-m : ℤ) - 1 : ℤ) * (2 * Real.pi), 0, 0))
      rw [show y + (((-m : ℤ) - 1 : ℤ) * (2 * Real.pi), (0 : ℝ), (0 : ℝ)) + (2 * Real.pi, 0, 0) =
          y + ((-m : ℤ) * (2 * Real.pi), 0, 0) by ext <;> simp; ring, ih] at this
      rw [zpow_sub_one, eq_inv_mul_of_mul_eq this.symm, mul_comm _ c⁻¹, mul_assoc]
  have hl' : (L.comap γ).IsPotential fun t => H (l t) := by
    have h := IsPotential.comp hH l
    rwa [show P.comp l = γ from ContinuousMap.ext fun t => (hl t).symm] at h
  let i : C(ℝ, ℝ × ℝ × ℝ) := ⟨fun t => (t, b), by fun_prop⟩
  have hδ' : (L.comap δ).IsPotential fun t => H (t, b) := by
    have h := IsPotential.comp hH i
    rwa [show P.comp i = δ from ContinuousMap.ext fun t => (hδ t).symm] at h
  rw [monodromy_eq hl', monodromy_eq hδ', hn, hpow, mul_inv_cancel_right]
  congr 1
  rw [show (2 * Real.pi, b) = ((0 : ℝ), b) + (2 * Real.pi, 0, 0) by simp, hc, mul_inv_cancel_right]

/-- If the circle round the axis of a punctured cylinder has trivial monodromy, so has every
loop in the cylinder. -/
theorem monodromy_punctured_cylinder {ρ : ℝ}
    (c : C({y : ℂ × ℝ // y.1 ≠ 0 ∧ ‖y.1‖ < ρ ∧ |y.2| < ρ}, X))
    {δ : C(ℝ, {y : ℂ × ℝ // y.1 ≠ 0 ∧ ‖y.1‖ < ρ ∧ |y.2| < ρ})} {a : ℝ} (ha : 0 < a) (haρ : a < ρ)
    (hδ : ∀ t, (δ t).1 = ((a : ℂ) * Circle.exp t, 0)) (h₁ : L.monodromy (c.comp δ) = 1)
    (γ : C(ℝ, {y : ℂ × ℝ // y.1 ≠ 0 ∧ ‖y.1‖ < ρ ∧ |y.2| < ρ}))
    (hγ : γ (2 * Real.pi) = γ 0) : L.monodromy (c.comp γ) = 1 := by
  have hρ : 0 < ρ := ha.trans haρ
  -- the cylinder has coordinates angle, radius and height
  let rad : ℝ → ℝ := fun u => ρ * (Real.exp u / (Real.exp u + 1))
  have hrad : ∀ u, 0 < rad u ∧ rad u < ρ := fun u =>
    ⟨by positivity, mul_lt_of_lt_one_right hρ
      ((div_lt_one (by positivity)).2 (lt_add_one _))⟩
  let hgt : ℝ → ℝ := fun h => ρ * (h / (1 + |h|))
  have hhgt : ∀ h, |hgt h| < ρ := fun h => by
    rw [abs_mul, abs_of_pos hρ, abs_div, abs_of_pos (show 0 < 1 + |h| by positivity)]
    exact mul_lt_of_lt_one_right hρ ((div_lt_one (by positivity)).2 (lt_one_add _))
  let P : C(ℝ × ℝ × ℝ, {y : ℂ × ℝ // y.1 ≠ 0 ∧ ‖y.1‖ < ρ ∧ |y.2| < ρ}) :=
    ⟨fun y => ⟨((rad y.2.1 : ℂ) * Circle.exp y.1, hgt y.2.2),
      mul_ne_zero (Complex.ofReal_ne_zero.2 (hrad _).1.ne') (Circle.coe_ne_zero _), by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hrad _).1]
        exact (hrad _).2, hhgt _⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _ <;>
        simp only [rad, hgt] <;> fun_prop (disch := (intro _; positivity))⟩
  let u : ℝ → ℝ := fun r => Real.log (r / (ρ - r))
  have hu : ∀ r, 0 < r → r < ρ → rad (u r) = r := fun r h h' => by
    have hd : ρ - r ≠ 0 := (sub_pos.2 h').ne'
    simp only [rad, u, Real.exp_log (div_pos h (sub_pos.2 h')), div_add_one hd, add_sub_cancel,
      div_div_div_cancel_right₀ hd, mul_div_cancel₀ _ hρ.ne']
  let v : ℝ → ℝ := fun h => h / (ρ - |h|)
  have hv : ∀ h, |h| < ρ → hgt (v h) = h := fun h h' => by
    have hd : ρ - |h| ≠ 0 := (sub_pos.2 h').ne'
    simp only [hgt, v, abs_div, abs_of_pos (sub_pos.2 h'), one_add_div hd, sub_add_cancel,
      div_div_div_cancel_right₀ hd, mul_div_cancel₀ _ hρ.ne']
  -- an angle along the loop
  let dir : C(ℝ, Circle) := ⟨fun t => ⟨(γ t).1.1 / (‖(γ t).1.1‖ : ℂ), mem_sphere_zero_iff_norm.2
    (by simp [(γ t).2.1])⟩, by
    refine Continuous.subtype_mk ((continuous_fst.comp
      (continuous_subtype_val.comp γ.continuous)).div ?_ fun t => by simp [(γ t).2.1]) _
    fun_prop⟩
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts dir 0
    (Complex.arg (dir 0)) (Circle.exp_arg _)
  replace hθ : ∀ t, Circle.exp (θ t) = dir t := congrFun hθ
  have hdir : dir (2 * Real.pi) = dir 0 := Subtype.ext (by
    show (γ (2 * Real.pi)).1.1 / _ = (γ 0).1.1 / _
    rw [hγ])
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hθ _).trans (hdir.trans (hθ 0).symm))
  let l : C(ℝ, ℝ × ℝ × ℝ) := ⟨fun t => (θ t, u ‖(γ t).1.1‖, v (γ t).1.2), by
    have h1 : ∀ t, ρ - ‖(γ t).1.1‖ ≠ 0 := fun t => (sub_pos.2 (γ t).2.2.1).ne'
    have h2 : ∀ t, ρ - |(γ t).1.2| ≠ 0 := fun t => (sub_pos.2 (γ t).2.2.2).ne'
    have h3 : ∀ t, ‖(γ t).1.1‖ / (ρ - ‖(γ t).1.1‖) ≠ 0 := fun t =>
      div_ne_zero (norm_ne_zero_iff.2 (γ t).2.1) (h1 t)
    simp only [u, v]
    fun_prop (disch := assumption)⟩
  have hP : ∀ y, P (y + (2 * Real.pi, 0, 0)) = P y := fun y => Subtype.ext (by
    simp [P, Circle.exp_add, -Circle.coe_exp])
  have hl : ∀ t, (c.comp γ) t = (c.comp P) (l t) := fun t => congrArg c (Subtype.ext (by
    simp only [P, l, ContinuousMap.coe_mk, hθ, hu _ (norm_pos_iff.2 (γ t).2.1) (γ t).2.2.1,
      hv _ (γ t).2.2.2]
    refine Prod.ext ?_ rfl
    show (γ t).1.1 = (‖(γ t).1.1‖ : ℂ) * ((γ t).1.1 / (‖(γ t).1.1‖ : ℂ))
    rw [mul_div_cancel₀ _ (show (‖(γ t).1.1‖ : ℂ) ≠ 0 by simp [(γ t).2.1])]))
  have hn' : l (2 * Real.pi) = l 0 + ((n : ℝ) * (2 * Real.pi), 0, 0) := by
    simp [l, hn, hγ]
  rw [monodromy_eq_zpow (L := L) (c.comp P) (fun y => congrArg c (hP y)) l hl hn'
    (δ := c.comp δ) (b := (u a, v 0)) fun t => congrArg c (Subtype.ext (by
      simp only [P, ContinuousMap.coe_mk, hδ, hu a ha haρ, hv 0 (by simpa using hρ)])), h₁,
    one_zpow]

/-- A loop with trivial monodromy has a potential. -/
theorem exists_potential_circle {f : C(Circle, X)}
    (hf : L.monodromy (f.comp Circle.exp) = 1) : ∃ h, (L.comap f).IsPotential h := by
  obtain ⟨H, hH⟩ := exists_potential_path (L := L) (f.comp Circle.exp)
  let T : C(ℝ, ℝ) := ⟨(· + 2 * Real.pi), by fun_prop⟩
  have hper : Function.Periodic H (2 * Real.pi) := fun t => by
    have := IsPotential.translate hH T (ContinuousMap.ext fun t => congrArg f
      (show Circle.exp (t + 2 * Real.pi) = Circle.exp t by simp [Circle.exp_add])) t 0
    rw [monodromy_eq hH] at hf
    simp only [T, ContinuousMap.coe_mk, zero_add, hf] at this
    exact mul_inv_eq_one.1 this
  refine ⟨fun z => H (Complex.arg z), fun i z hz => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
  have hval : ∀ t, H (Complex.arg (Circle.exp t)) = H t := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    rw [hm]
    exact hper.int_mul m t
  rw [← Circle.isCoveringMap_exp.isOpenMap.map_nhds_eq Circle.exp.continuous.continuousAt,
    eventually_map]
  filter_upwards [hH i a hz] with t ht
  show H _ * _ = H _ * _
  rwa [hval, hval]

end Canon.LocalGauges
