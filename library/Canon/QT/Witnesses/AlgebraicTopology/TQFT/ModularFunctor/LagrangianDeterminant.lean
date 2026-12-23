import Canon.AlgebraicTopology.TQFT.ModularFunctor.LagrangianDeterminant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open ModularFunctor.LabelSet

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.ModularFunctor.LagrangianDeterminant

/-- The label set `ℤ/2 = {1, ε}` with both labels self-dual (labels of the `ℤ/2` theory). -/
instance boolLabelSet : ModularFunctor.LabelSet Bool where
  dual a := a
  dual_dual _ := rfl
  one := false
  dual_one := rfl

variable {L : Type} [ModularFunctor.LabelSet L]

open scoped Classical in
/-- Labelings of an annulus whose two circles `i₀ ≠ i₁` are glued to each other correspond to
single labels `m i₀`. -/
def annulusGluingLabelingsEquiv (S : LHSurface L) (S' : LHSurface L)
    (q : S.carrier → S'.carrier) (i₀ i₁ : S.boundaryIndex) (h : i₀ ≠ i₁)
    (hall : ∀ j, j = i₀ ∨ j = i₁) :
    S.GluingLabelings (Equiv.swap i₀ i₁) S' q ≃ L where
  toFun m := m.1 i₀
  invFun a := ⟨fun i => if i = i₀ then a else dual a, by
    refine ⟨fun i _ => ?_, fun j i hi _ => ?_⟩
    · rcases hall i with rfl | rfl
      · simp [Equiv.swap_apply_left, h.symm]
      · simp [Equiv.swap_apply_right, h.symm, dual_dual]
    · exfalso
      rcases hall i with rfl | rfl
      · exact h (by simpa [Equiv.swap_apply_left] using hi.symm)
      · exact h (by simpa [Equiv.swap_apply_right] using hi)⟩
  left_inv m := by
    refine Subtype.ext (funext fun i => ?_)
    rcases hall i with rfl | rfl
    · simp
    · have := m.2.1 i₀ (by simp [Equiv.swap_apply_left, h.symm])
      simp only [Equiv.swap_apply_left] at this
      simp [h.symm, this]
  right_inv a := by simp

variable [Finite L] (E : HolomorphicModularFunctor L)

open scoped Classical in
/-- Gluing the two circles of an annulus to each other (a torus) gives `dim E = |L|`: a
genuine `HolomorphicModularFunctor` with more than one label cannot be constant. -/
theorem finrank_space_of_annulus_gluing (S S' : LHSurface L) (q : S.carrier → S'.carrier)
    (i₀ i₁ : S.boundaryIndex) (h : i₀ ≠ i₁) (hall : ∀ j, j = i₀ ∨ j = i₁)
    (hS : S.IsAnnulus) (hq : S.IsGluingVia (Equiv.swap i₀ i₁) S' q) :
    Module.finrank ℂ (E.space S') = Nat.card L := by
  classical
  have e := annulusGluingLabelingsEquiv S S' q i₀ i₁ h hall
  have : Finite (S.GluingLabelings (Equiv.swap i₀ i₁) S' q) := .of_equiv _ e.symm
  let _ := Fintype.ofFinite (S.GluingLabelings (Equiv.swap i₀ i₁) S' q)
  have _ := fun m : S.GluingLabelings (Equiv.swap i₀ i₁) S' q =>
    E.finiteDimensional (S.relabel m.1)
  rw [(E.gluing q hq).finrank_eq, Module.finrank_directSum]
  have hone : ∀ m : S.GluingLabelings (Equiv.swap i₀ i₁) S' q,
      Module.finrank ℂ (E.space (S.relabel m.1)) = 1 := by
    intro m
    refine (E.annulus (S.relabel m.1) hS i₀ i₁ h).1 ?_
    have := m.2.1 i₁ (by simp [Equiv.swap_apply_right, h])
    simpa [Equiv.swap_apply_right, LHSurface.relabel] using this
  simp only [hone, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e]

section Disk

open Set Topology
open scoped Manifold ContDiff

/-- The closed unit disk `D = {|z| ≤ 1}` of `ℂ`. -/
abbrev Disk : Type := Metric.closedBall (0 : ℂ) 1

/-- `ℂ ≅ ℝ²`, `z ↦ (re z, im z)`. -/
def eE : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The first coordinate of `eE z` is `re z`. -/
theorem eE_zero (z : ℂ) : eE z 0 = z.re := rfl

/-- The second coordinate of `eE z` is `im z`. -/
theorem eE_one (z : ℂ) : eE z 1 = z.im := rfl

/-- The coordinates of `ℝ²` are smooth. -/
theorem contDiff_coord (i : Fin 2) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff

/-- `eE⁻¹ x = x₀ + x₁ i`. -/
theorem eE_symm_apply (x : EuclideanSpace ℝ (Fin 2)) : eE.symm x = x 0 + x 1 * Complex.I := rfl

/-- A point of the disk has norm at most `1`. -/
theorem norm_le_one (p : Disk) : ‖(p : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2

/-- The radial retraction `ℂ → D`, `w ↦ w / max 1 |w|`. -/
noncomputable def retr (w : ℂ) : Disk :=
  ⟨(max 1 ‖w‖)⁻¹ • w, by
    have h : (0 : ℝ) < max 1 ‖w‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _⟩

/-- The retraction is the identity on the disk. -/
theorem retr_of_le {w : ℂ} (h : ‖w‖ ≤ 1) : (retr w : ℂ) = w := by
  simp [retr, max_eq_left h]

/-- The retraction is continuous. -/
theorem continuous_retr : Continuous retr :=
  Continuous.subtype_mk ((continuous_const.max continuous_norm).inv₀
    (fun _ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne') |>.smul continuous_id) _

/-- `|r e^{iφ}| = r` for `r ≥ 0`. -/
theorem norm_real_mul_exp {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    ‖(r : ℂ) * Complex.exp (φ * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- `arg (r e^{iφ}) = φ` for `r > 0` and `-π < φ < π`. -/
theorem arg_real_mul_exp {r : ℝ} (hr : 0 < r) {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    Complex.arg ((r : ℂ) * Complex.exp (φ * Complex.I)) = φ := by
  rw [Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hφ.1, hφ.2.le⟩

/-- `r e^{iφ}` lies in the slit plane for `r > 0` and `-π < φ < π`. -/
theorem real_mul_exp_mem_slitPlane {r : ℝ} (hr : 0 < r) {φ : ℝ}
    (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    (r : ℂ) * Complex.exp (φ * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg, arg_real_mul_exp hr hφ]
  refine ⟨hφ.2.ne, mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)⟩

/-- The coordinates read by a chart (`none`: the interior chart `z ↦ z + 1`; `some θ`:
the polar chart `z ↦ (1 - |z|, arg (z e^{-iθ}))` at the boundary). -/
noncomputable def rawFwd : Option ℝ → ℂ → EuclideanSpace ℝ (Fin 2)
  | none, w => eE (w + 1)
  | some θ, w => eE ((1 - ‖w‖ : ℝ) + (Complex.arg (w * Complex.exp (-(θ * Complex.I))) : ℝ) *
      Complex.I)

/-- The inverse formulas of the charts. -/
noncomputable def rawInv : Option ℝ → EuclideanSpace ℝ (Fin 2) → ℂ
  | none, x => eE.symm x - 1
  | some θ, x => ((1 - x 0 : ℝ) : ℂ) * Complex.exp ((θ + x 1 : ℝ) * Complex.I)

/-- Where the chart formulas are smooth. -/
def goodSet : Option ℝ → Set ℂ
  | none => univ
  | some θ => {w | w * Complex.exp (-(θ * Complex.I)) ∈ Complex.slitPlane}

/-- The good sets are open. -/
theorem isOpen_goodSet (c : Option ℝ) : IsOpen (goodSet c) := by
  cases c with
  | none => exact isOpen_univ
  | some θ => exact Complex.isOpen_slitPlane.preimage (continuous_id.mul continuous_const)

/-- `arg` is smooth on the slit plane. -/
theorem contDiffAt_arg {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg w := by
  have h : Complex.arg = fun z => Complex.imCLM (Complex.log z) := by
    funext z; simp [Complex.log_im]
  rw [h]
  exact Complex.imCLM.contDiff.contDiffAt.comp w
    ((Complex.contDiffAt_log hw (n := ∞)).restrict_scalars ℝ)

/-- The chart formulas are smooth on their good sets. -/
theorem contDiffAt_rawFwd (c : Option ℝ) {w : ℂ} (hw : w ∈ goodSet c) :
    ContDiffAt ℝ ∞ (rawFwd c) w := by
  cases c with
  | none => exact (eE.contDiff.comp (contDiff_id.add contDiff_const)).contDiffAt
  | some θ =>
    have hw0 : w ≠ 0 := by
      rintro rfl; exact Complex.slitPlane_ne_zero hw (zero_mul _)
    refine eE.contDiff.contDiffAt.comp w (ContDiffAt.add ?_ (ContDiffAt.mul ?_ contDiffAt_const))
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp w
        (contDiffAt_const.sub (contDiffAt_norm (𝕜 := ℝ) hw0))
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp w
        ((contDiffAt_arg hw).comp w (contDiffAt_id.mul contDiffAt_const))

/-- The inverse formulas are smooth. -/
theorem contDiff_rawInv (c : Option ℝ) : ContDiff ℝ ∞ (rawInv c) := by
  cases c with
  | none => exact eE.symm.contDiff.sub contDiff_const
  | some θ =>
    refine ContDiff.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub (contDiff_coord 0))) ?_
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_coord 1))).mul contDiff_const)

/-- The inverse formula inverts the chart formula on the good set. -/
theorem rawInv_rawFwd (c : Option ℝ) {w : ℂ} (hw : w ∈ goodSet c) :
    rawInv c (rawFwd c w) = w := by
  cases c with
  | none => simp [rawInv, rawFwd]
  | some θ =>
    have h0 : rawFwd (some θ) w 0 = 1 - ‖w‖ := by simp [rawFwd, eE_zero]
    have h1 : rawFwd (some θ) w 1 = Complex.arg (w * Complex.exp (-(θ * Complex.I))) := by
      simp [rawFwd, eE_one]
    simp only [rawInv, h0, h1, sub_sub_cancel]
    have hu : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    have key := Complex.norm_mul_exp_arg_mul_I (w * Complex.exp (-(θ * Complex.I)))
    rw [norm_mul, hu, mul_one] at key
    calc ((‖w‖ : ℝ) : ℂ) * Complex.exp
          ((θ + Complex.arg (w * Complex.exp (-(θ * Complex.I))) : ℝ) * Complex.I)
        = ((‖w‖ : ℝ) : ℂ) * Complex.exp
          (Complex.arg (w * Complex.exp (-(θ * Complex.I))) * Complex.I) *
            Complex.exp (θ * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add]; push_cast; ring_nf
      _ = w := by
          rw [key, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- The first boundary coordinate is `1 - |w|`. -/
theorem rawFwd_some_zero (θ : ℝ) (w : ℂ) : rawFwd (some θ) w 0 = 1 - ‖w‖ := by
  simp [rawFwd, eE_zero]

/-- The second boundary coordinate is `arg (w e^{-iθ})`. -/
theorem rawFwd_some_one (θ : ℝ) (w : ℂ) :
    rawFwd (some θ) w 1 = Complex.arg (w * Complex.exp (-(θ * Complex.I))) := by
  simp [rawFwd, eE_one]

/-- `-1 ≤ re p` on the disk. -/
theorem neg_one_le_re (p : Disk) : -1 ≤ (p : ℂ).re := by
  have h1 := Complex.abs_re_le_norm (p : ℂ)
  have h2 := norm_le_one p
  linarith [neg_abs_le (p : ℂ).re]

/-- The chart formulas land in the half-plane `x₀ ≥ 0`. -/
theorem rawFwd_nonneg (c : Option ℝ) (p : Disk) : 0 ≤ rawFwd c p 0 := by
  cases c with
  | none =>
    rw [rawFwd, eE_zero, Complex.add_re, Complex.one_re]; linarith [neg_one_le_re p]
  | some θ => rw [rawFwd_some_zero]; linarith [norm_le_one p]

/-- `|r e^{i(θ + x₁)}| = 1 - x₀`. -/
theorem norm_rawInv_some (θ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (h1 : x 0 ≤ 1) :
    ‖rawInv (some θ) x‖ = 1 - x 0 :=
  norm_real_mul_exp (by linarith) _

/-- `rawInv (some θ) x e^{-iθ} = (1 - x₀) e^{i x₁}`. -/
theorem rawInv_some_mul (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rawInv (some θ) x * Complex.exp (-(θ * Complex.I)) =
      ((1 - x 0 : ℝ) : ℂ) * Complex.exp ((x 1 : ℝ) * Complex.I) := by
  simp only [rawInv]
  rw [mul_assoc, ← Complex.exp_add]; push_cast; ring_nf

/-- The interior chart `z ↦ z + 1` of the disk. -/
noncomputable def chart₀ : OpenPartialHomeomorph Disk (EuclideanHalfSpace 2) where
  toFun p := ⟨rawFwd none p, rawFwd_nonneg none p⟩
  invFun x := retr (rawInv none x.1)
  source := {p | ‖(p : ℂ)‖ < 1}
  target := {x | ‖rawInv none x.1‖ < 1}
  map_source' p hp := by
    show ‖rawInv none (rawFwd none p)‖ < 1
    rw [rawInv_rawFwd none (mem_univ _)]; exact hp
  map_target' x hx := by
    show ‖(retr _ : ℂ)‖ < 1
    rw [retr_of_le (le_of_lt hx)]; exact hx
  left_inv' p _ := by
    apply Subtype.ext
    show (retr (rawInv none (rawFwd none p)) : ℂ) = p
    rw [rawInv_rawFwd none (mem_univ _), retr_of_le (norm_le_one p)]
  right_inv' x hx := by
    apply Subtype.ext
    show rawFwd none (retr (rawInv none x.1)) = x.1
    rw [retr_of_le (le_of_lt hx)]
    simp [rawFwd, rawInv]
  open_source := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  open_target := isOpen_lt (continuous_norm.comp
    ((contDiff_rawInv none).continuous.comp continuous_subtype_val)) continuous_const
  continuousOn_toFun := (Continuous.subtype_mk ((eE.continuous.comp
    (continuous_subtype_val.add continuous_const))) (rawFwd_nonneg none)).continuousOn
  continuousOn_invFun :=
    (continuous_retr.comp
      ((contDiff_rawInv none).continuous.comp continuous_subtype_val)).continuousOn

/-- The polar chart `z ↦ (1 - |z|, arg (z e^{-iθ}))` at the boundary of the disk. -/
noncomputable def chartB (θ : ℝ) : OpenPartialHomeomorph Disk (EuclideanHalfSpace 2) where
  toFun p := ⟨rawFwd (some θ) p, rawFwd_nonneg _ p⟩
  invFun x := retr (rawInv (some θ) x.1)
  source := {p | (p : ℂ) ∈ goodSet (some θ)}
  target := {x | x.1 0 < 1 ∧ x.1 1 ∈ Ioo (-Real.pi) Real.pi}
  map_source' p hp := by
    have hp0 : (p : ℂ) ≠ 0 := by
      intro h; apply Complex.slitPlane_ne_zero hp; simp only [h, zero_mul]
    refine ⟨?_, ?_, ?_⟩
    · show rawFwd (some θ) p 0 < 1
      rw [rawFwd_some_zero]; linarith [norm_pos_iff.2 hp0]
    · show -Real.pi < rawFwd (some θ) p 1
      rw [rawFwd_some_one]; exact Complex.neg_pi_lt_arg _
    · show rawFwd (some θ) p 1 < Real.pi
      rw [rawFwd_some_one]
      exact lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hp)
  map_target' x hx := by
    show (retr _ : ℂ) ∈ goodSet (some θ)
    rw [retr_of_le (norm_rawInv_some θ hx.1.le ▸ by linarith [x.2])]
    show rawInv (some θ) x.1 * Complex.exp (-(θ * Complex.I)) ∈ Complex.slitPlane
    rw [rawInv_some_mul]
    exact real_mul_exp_mem_slitPlane (by linarith [hx.1]) hx.2
  left_inv' p hp := by
    apply Subtype.ext
    show (retr (rawInv (some θ) (rawFwd (some θ) p)) : ℂ) = p
    rw [rawInv_rawFwd (some θ) hp, retr_of_le (norm_le_one p)]
  right_inv' x hx := by
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    apply Subtype.ext
    show rawFwd (some θ) (retr (rawInv (some θ) x.1)) = x.1
    rw [retr_of_le (norm_rawInv_some θ hx.1.le ▸ by linarith)]
    ext i
    fin_cases i
    · change rawFwd (some θ) _ 0 = x.1 0
      rw [rawFwd_some_zero, norm_rawInv_some θ hx.1.le]; ring
    · change rawFwd (some θ) _ 1 = x.1 1
      rw [rawFwd_some_one, rawInv_some_mul]
      exact arg_real_mul_exp (by linarith [hx.1]) hx.2
  open_source := (isOpen_goodSet _).preimage continuous_subtype_val
  open_target :=
    (isOpen_lt ((contDiff_coord 0).continuous.comp continuous_subtype_val) continuous_const).inter
      (isOpen_Ioo.preimage ((contDiff_coord 1).continuous.comp continuous_subtype_val))
  continuousOn_toFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 fun p hp => ?_
    exact ((contDiffAt_rawFwd (some θ) hp).continuousAt.comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun := (continuous_retr.comp
    ((contDiff_rawInv (some θ)).continuous.comp continuous_subtype_val)).continuousOn

/-- The charts of the disk. -/
noncomputable def chart : Option ℝ → OpenPartialHomeomorph Disk (EuclideanHalfSpace 2)
  | none => chart₀
  | some θ => chartB θ

/-- The charts read the chart formulas. -/
theorem chart_apply (c : Option ℝ) (p : Disk) :
    (chart c p).1 = rawFwd c p := by
  cases c <;> rfl

/-- The inverse charts read the inverse formulas. -/
theorem chart_symm_apply (c : Option ℝ) {x : EuclideanHalfSpace 2} (hx : x ∈ (chart c).target) :
    (((chart c).symm x : Disk) : ℂ) = rawInv c x.1 := by
  cases c with
  | none => exact retr_of_le (le_of_lt hx)
  | some θ =>
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    exact retr_of_le (norm_rawInv_some θ hx.1.le ▸ by linarith)

/-- Chart sources lie in the good sets. -/
theorem mem_goodSet_of_mem_source (c : Option ℝ) {p : Disk} (hp : p ∈ (chart c).source) :
    (p : ℂ) ∈ goodSet c := by
  cases c with
  | none => exact mem_univ _
  | some θ => exact hp

/-- The chart used at a point: interior chart inside, polar chart on the circle. -/
noncomputable def pick (p : Disk) : Option ℝ :=
  if ‖(p : ℂ)‖ < 1 then none else some (Complex.arg p)

/-- A point lies in the source of its chart. -/
theorem mem_chart_pick (p : Disk) : p ∈ (chart (pick p)).source := by
  unfold pick
  split_ifs with h
  · exact h
  · show (p : ℂ) * Complex.exp (-(Complex.arg p * Complex.I)) ∈ Complex.slitPlane
    have hp : (p : ℂ) ≠ 0 := fun h0 => h (by simp [h0])
    have hpn := Complex.norm_mul_exp_arg_mul_I (p : ℂ)
    have e : (p : ℂ) * Complex.exp (-(Complex.arg p * Complex.I)) = ((‖(p : ℂ)‖ : ℝ) : ℂ) := by
      calc (p : ℂ) * Complex.exp (-(Complex.arg p * Complex.I))
          = (‖(p : ℂ)‖ * Complex.exp (Complex.arg p * Complex.I)) *
              Complex.exp (-(Complex.arg p * Complex.I)) := by rw [hpn]
        _ = ((‖(p : ℂ)‖ : ℝ) : ℂ) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [e, Complex.ofReal_mem_slitPlane]; exact norm_pos_iff.2 hp

/-- The disk as a surface charted on the half-plane. -/
noncomputable instance : ChartedSpace (EuclideanHalfSpace 2) Disk where
  atlas := range chart
  chartAt p := chart (pick p)
  mem_chart_source := mem_chart_pick
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- The extended charts of the disk read the chart formulas. -/
theorem extChartAt_disk (p q : Disk) : extChartAt (𝓡∂ 2) p q = rawFwd (pick p) q :=
  chart_apply _ _

/-- The transition maps of the disk are smooth. -/
theorem transition_contDiffOn (c c' : Option ℝ) :
    ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ ((chart c).symm ≫ₕ chart c') ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' ((chart c).symm ≫ₕ chart c').source ∩ range (𝓡∂ 2)) := by
  have key : ∀ y ∈ (𝓡∂ 2).symm ⁻¹' ((chart c).symm ≫ₕ chart c').source ∩ range (𝓡∂ 2),
      ((𝓡∂ 2) ∘ ((chart c).symm ≫ₕ chart c') ∘ (𝓡∂ 2).symm) y = (rawFwd c' ∘ rawInv c) y := by
    rintro y ⟨⟨hyt, -⟩, hyr⟩
    have hy : ((𝓡∂ 2).symm y).1 = y := (𝓡∂ 2).right_inv hyr
    simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans,
      modelWithCornersEuclideanHalfSpace_toFun]
    rw [chart_apply, chart_symm_apply c hyt, hy]
  intro x hx
  have hg : rawInv c x ∈ goodSet c' := by
    have h1 : (((chart c).symm ((𝓡∂ 2).symm x) : Disk) : ℂ) ∈ goodSet c' :=
      mem_goodSet_of_mem_source c' hx.1.2
    have h2 : ((𝓡∂ 2).symm x).1 = x := (𝓡∂ 2).right_inv hx.2
    rwa [chart_symm_apply c hx.1.1, h2] at h1
  exact ((contDiffAt_rawFwd c' hg).comp x (contDiff_rawInv c).contDiffAt).contDiffWithinAt.congr
    key (key x hx)

/-- The disk is a smooth surface with boundary. -/
instance : IsManifold (𝓡∂ 2) ∞ Disk :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨c, rfl⟩ := he
    obtain ⟨c', rfl⟩ := he'
    exact transition_contDiffOn c c'

/-- The interior of the disk is the open disk `|z| < 1`. -/
theorem mem_interior_disk (p : Disk) : p ∈ (𝓡∂ 2).interior Disk ↔ ‖(p : ℂ)‖ < 1 := by
  change extChartAt (𝓡∂ 2) p p ∈ interior (range (𝓡∂ 2)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace, extChartAt_disk]
  change 0 < rawFwd (pick p) p 0 ↔ _
  unfold pick
  split_ifs with h
  · simp only [h, iff_true]
    rw [rawFwd, eE_zero, Complex.add_re, Complex.one_re]
    linarith [neg_abs_le (p : ℂ).re, Complex.abs_re_le_norm (p : ℂ)]
  · simp only [h, iff_false, not_lt]
    rw [rawFwd_some_zero]; linarith

/-- The interior `D°` of the disk. -/
abbrev DiskInt : Type := (𝓡∂ 2).interior Disk

/-- `D° → ℂ` is an open embedding (onto `|z| < 1`). -/
theorem isOpenEmbedding_diskInt : IsOpenEmbedding fun t : DiskInt => ((t : Disk) : ℂ) := by
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
  have e : range (fun t : DiskInt => ((t : Disk) : ℂ)) = Metric.ball 0 1 := by
    ext w
    constructor
    · rintro ⟨t, rfl⟩; exact mem_ball_zero_iff.2 ((mem_interior_disk _).1 t.2)
    · intro hw
      have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      exact ⟨⟨⟨w, mem_closedBall_zero_iff.2 hw'.le⟩, (mem_interior_disk _).2 hw'⟩, rfl⟩
  rw [e]; exact Metric.isOpen_ball

/-- `D°` contains `0`. -/
instance : Nonempty DiskInt := ⟨⟨⟨0, by simp⟩, (mem_interior_disk _).2 (by simp)⟩⟩

/-- The holomorphic atlas of `D°`: the single chart `z ↦ z`. -/
noncomputable instance : ChartedSpace ℂ DiskInt := isOpenEmbedding_diskInt.singletonChartedSpace

/-- `D°` is a complex manifold. -/
instance : IsManifold 𝓘(ℂ) ω DiskInt := by
  exact isOpenEmbedding_diskInt.isManifold_singleton (I := 𝓘(ℂ, ℂ)) (n := ω)

/-- The chart of `D°` is `z ↦ z`. -/
theorem extChartAt_diskInt_apply {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
    (t s : DiskInt) : extChartAt 𝓘(𝕜, ℂ) t s = ((s : Disk) : ℂ) := by
  rw [extChartAt_coe]
  simp only [Function.comp_apply, modelWithCornersSelf_coe, id]
  exact congrFun (IsOpenEmbedding.singletonChartedSpace_chartAt_eq isOpenEmbedding_diskInt) s

/-- The inverse chart of `D°` is `z ↦ z`. -/
theorem extChartAt_diskInt_symm (t : DiskInt) {w : ℂ} (hw : ‖w‖ < 1) :
    (((extChartAt 𝓘(ℝ, ℂ) t).symm w : DiskInt) : Disk) =
      ⟨w, mem_closedBall_zero_iff.2 hw.le⟩ := by
  have h : extChartAt 𝓘(ℝ, ℂ) t
      (⟨⟨w, mem_closedBall_zero_iff.2 hw.le⟩, (mem_interior_disk _).2 hw⟩ : DiskInt) = w :=
    extChartAt_diskInt_apply _ _
  have h2 := (extChartAt 𝓘(ℝ, ℂ) t).left_inv
    (x := (⟨⟨w, mem_closedBall_zero_iff.2 hw.le⟩, (mem_interior_disk _).2 hw⟩ : DiskInt))
    (by simp)
  rw [h] at h2
  rw [h2]

/-- In charts, `D° → D` is `z ↦ z + 1` near every point. -/
theorem written_diskIntVal (t : DiskInt) :
    writtenInExtChartAt 𝓘(ℝ, ℂ) (𝓡∂ 2) t (Subtype.val : DiskInt → Disk)
      =ᶠ[𝓝 ((t : Disk) : ℂ)] rawFwd none := by
  have ht : ‖((t : Disk) : ℂ)‖ < 1 := (mem_interior_disk _).1 t.2
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ht)] with w hw
  show extChartAt (𝓡∂ 2) (t : Disk) ((extChartAt 𝓘(ℝ, ℂ) t).symm w : Disk) = _
  rw [extChartAt_diskInt_symm t (mem_ball_zero_iff.1 hw), extChartAt_disk, pick, if_pos ht]

/-- The derivative of `z ↦ z + 1` is `eE`. -/
theorem hasFDerivAt_rawFwd_none (w : ℂ) :
    HasFDerivAt (rawFwd none) (eE : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) w := by
  have h : rawFwd none = fun w => eE w + eE 1 := funext fun w => map_add eE w 1
  rw [h]; exact eE.hasFDerivAt.add_const _

/-- The inclusion `D° → D` is smooth. -/
theorem contMDiff_diskIntVal : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (Subtype.val : DiskInt → Disk) := by
  intro t
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  rw [extChartAt_diskInt_apply]
  exact ((contDiffAt_rawFwd none (mem_univ _)).congr_of_eventuallyEq
    (written_diskIntVal t)).contDiffWithinAt

/-- The derivative of `D° → D` is bijective. -/
theorem bijective_mfderiv_diskIntVal (t : DiskInt) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (Subtype.val : DiskInt → Disk) t) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) (Subtype.val : DiskInt → Disk) t :=
    (contMDiff_diskIntVal t).mdifferentiableAt (by simp)
  rw [hmd.mfderiv, extChartAt_diskInt_apply]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [(written_diskIntVal t).fderiv_eq, (hasFDerivAt_rawFwd_none _).fderiv]
  exact eE.bijective

/-- The boundary circle `S¹ → D`. -/
def diskParam (z : Circle) : Disk := ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩

/-- The boundary circle is continuous. -/
theorem continuous_diskParam : Continuous diskParam :=
  Continuous.subtype_mk continuous_subtype_val _

/-- `t ↦ e^{it}` is smooth. -/
theorem contDiff_expI : ContDiff ℝ ∞ fun s : ℝ => Complex.exp (s * Complex.I) :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

/-- The boundary circle is smooth. -/
theorem contMDiff_diskParam :
    ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ fun t : ℝ => diskParam (Circle.exp t) := by
  intro t
  rw [contMDiffAt_iff_target, contMDiffAt_iff_contDiffAt]
  refine ⟨(continuous_diskParam.comp Circle.exp.continuous).continuousAt, ?_⟩
  have e : extChartAt (𝓡∂ 2) (diskParam (Circle.exp t)) ∘ (fun t : ℝ => diskParam (Circle.exp t))
      = fun s : ℝ => rawFwd (pick (diskParam (Circle.exp t))) (Complex.exp (s * Complex.I)) :=
    funext fun s => extChartAt_disk _ _
  rw [e]
  have hg : (Circle.exp t : ℂ) ∈ goodSet (pick (diskParam (Circle.exp t))) :=
    mem_goodSet_of_mem_source _ (mem_chart_pick _)
  exact (contDiffAt_rawFwd _ hg).comp t contDiff_expI.contDiffAt

/-- A map with a differentiable left inverse has injective derivative. -/
theorem injective_fderiv_of_leftInverse {F : ℝ → EuclideanSpace ℝ (Fin 2)}
    {G : EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ F t)
    (hG : DifferentiableAt ℝ G (F t)) (h : ∀ᶠ s in 𝓝 t, G (F s) = s) :
    Function.Injective (fderiv ℝ F t) := by
  have h1 : fderiv ℝ (G ∘ F) t = ContinuousLinearMap.id ℝ ℝ := by
    rw [Filter.EventuallyEq.fderiv_eq (show G ∘ F =ᶠ[𝓝 t] id from h), fderiv_id]
  rw [fderiv_comp t hG hF] at h1
  intro a b hab
  have ha : ((fderiv ℝ G (F t)).comp (fderiv ℝ F t)) a = a := by rw [h1]; rfl
  have hb : ((fderiv ℝ G (F t)).comp (fderiv ℝ F t)) b = b := by rw [h1]; rfl
  rw [← ha, ← hb, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]

/-- The derivative of the boundary circle is injective. -/
theorem injective_mfderiv_diskParam (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun t : ℝ => diskParam (Circle.exp t)) t) := by
  have hmd := (contMDiff_diskParam t).mdifferentiableAt (by simp)
  set c := pick (diskParam (Circle.exp t))
  have hg : Complex.exp (t * Complex.I) ∈ goodSet c :=
    mem_goodSet_of_mem_source _ (mem_chart_pick _)
  have hw : writtenInExtChartAt 𝓘(ℝ) (𝓡∂ 2) t (fun t : ℝ => diskParam (Circle.exp t)) =
      fun s : ℝ => rawFwd c (Complex.exp (s * Complex.I)) := by
    funext s
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_apply, id]
    exact extChartAt_disk _ _
  rw [hmd.mfderiv, hw]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id, modelWithCornersSelf_coe,
    range_id, fderivWithin_univ]
  have hinv : rawInv c (rawFwd c (Complex.exp (t * Complex.I))) = Complex.exp (t * Complex.I) :=
    rawInv_rawFwd c hg
  have hone : Complex.exp (t * Complex.I) * Complex.exp (-(t * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  refine injective_fderiv_of_leftInverse
    (G := fun x => t + Complex.arg (rawInv c x * Complex.exp (-(t * Complex.I))))
    (DifferentiableAt.comp (g := rawFwd c) t ((contDiffAt_rawFwd c hg).differentiableAt (by simp))
      (contDiff_expI.differentiable (by simp) t)) ?_ ?_
  · refine (differentiableAt_const _).add ?_
    have hs : rawInv c (rawFwd c (Complex.exp (t * Complex.I))) *
        Complex.exp (-(t * Complex.I)) ∈ Complex.slitPlane := by
      rw [hinv, hone]; exact Complex.one_mem_slitPlane
    have h1 : DifferentiableAt ℝ (fun x => rawInv c x * Complex.exp (-(t * Complex.I)))
        (rawFwd c (Complex.exp (t * Complex.I))) :=
      (((contDiff_rawInv c).differentiable (by simp)) _).mul_const _
    exact DifferentiableAt.comp (g := Complex.arg) _
      ((contDiffAt_arg hs).differentiableAt (by simp)) h1
  · have hc : ContinuousAt (fun s : ℝ => Complex.exp (s * Complex.I)) t :=
      contDiff_expI.continuous.continuousAt
    filter_upwards [hc.preimage_mem_nhds ((isOpen_goodSet c).mem_nhds hg),
      Metric.ball_mem_nhds t Real.pi_pos] with s hs hst
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hst
    show t + Complex.arg (rawInv c (rawFwd c (Complex.exp (s * Complex.I))) *
      Complex.exp (-(t * Complex.I))) = s
    rw [rawInv_rawFwd c hs, ← Complex.exp_add,
      show (s : ℂ) * Complex.I + -(t * Complex.I) = ((s - t : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    have := arg_real_mul_exp one_pos (φ := s - t) ⟨by linarith, by linarith⟩
    rw [Complex.ofReal_one, one_mul] at this
    rw [this]; ring

/-- `H₁` of the disk vanishes (the disk is contractible). -/
theorem realH1_disk_eq_zero (x : realH1 Disk) : x = 0 := by
  have : ContractibleSpace Disk :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨y, hy⟩ := id_nullhomotopic Disk
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj (ModuleCat.of ℝ ℝ)
  have e : H.map (CategoryTheory.CategoryStruct.id (TopCat.of Disk)) =
      H.map (TopCat.ofHom (ContinuousMap.const Disk y)) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor hy.some _ 1
  have hz : CategoryTheory.Limits.IsZero (H.obj (TopCat.of PUnit.{1})) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℝ) 1 (ModuleCat.of ℝ ℝ) (TopCat.of PUnit.{1}) one_ne_zero
  have e2 : TopCat.ofHom (ContinuousMap.const Disk y) =
      CategoryTheory.CategoryStruct.comp (TopCat.ofHom (ContinuousMap.const Disk PUnit.unit))
        (TopCat.ofHom (ContinuousMap.const PUnit.{1} y)) := rfl
  have e3 : CategoryTheory.Limits.IsZero (H.obj (TopCat.of Disk)) := by
    rw [e2, H.map_comp, H.map_id, hz.eq_of_tgt (H.map _) 0,
      CategoryTheory.Limits.zero_comp] at e
    exact (CategoryTheory.Limits.IsZero.iff_id_eq_zero _).2 e
  exact (ModuleCat.subsingleton_of_isZero e3).elim x 0

/- `LHSurface` asks for a `BorderedRiemannSurface` structure on the carrier. The polar charts
`z ↦ (1 - |z|, arg (z e^{-iθ}))` above are smooth but not conformal. -/

end Disk

end QT.Witnesses.AlgebraicTopology.TQFT.ModularFunctor.LagrangianDeterminant
