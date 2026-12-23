import Canon.RepresentationTheory.Smooth.ShalikaGerm
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section

open MeasureTheory Topology Filter Polynomial Module

attribute [local instance 100] LieRing.ofAssociativeRing

instance isHaarMeasure_dirac_one {H : Type*} [Group H] [Subsingleton H] [TopologicalSpace H]
    [MeasurableSpace H] : (Measure.dirac (1 : H)).IsHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  map_mul_left_eq_self g := by
    rw [Subsingleton.elim g 1]; simp only [one_mul]; exact Measure.map_id'
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    rw [Subsingleton.elim x 1] at hx
    rw [Measure.dirac_apply_of_mem hx]; exact one_ne_zero

/-- Integration against a Dirac mass on a subsingleton. -/
theorem integral_dirac_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α] (a : α)
    (φ : α → ℂ) : ∫ x, φ x ∂(Measure.dirac a) = φ a := by
  rw [show φ = fun _ => φ a from funext fun x => by rw [Subsingleton.elim x a], integral_const]
  simp

/-- Quotient Haar data on the trivial group `Unit`: Dirac masses. -/
def unitHaar (S : Subgroup Unit) : QuotientHaarData Unit S where
  dh := Measure.dirac 1
  isHaarMeasure_dh := inferInstance
  dt := Measure.dirac 1
  isHaarMeasure_dt := inferInstance
  quot := Measure.dirac (Quotient.mk _ 1)
  weil φ _ _ := by
    simp only [integral_dirac_of_subsingleton]

/-- Over the trivial group, `O_X(f) = f(X)`. -/
theorem orbitalIntegral_unitHaar {V : Type*} {S : Subgroup Unit} (X : V) (f : V → ℂ) :
    (unitHaar S).orbitalIntegral X f = f X := by
  show ∫ q, f (q.out⁻¹ • X) ∂(Measure.dirac _) = f X
  rw [integral_dirac_of_subsingleton]
  rfl

/-- The tori `𝒯 = {G}` of the trivial group. -/
abbrev tori : Set (Subgroup Unit) := {⊤}

/-- Their Haar data. -/
abbrev toriHaar : ∀ T : tori, QuotientHaarData Unit (T : Subgroup Unit) := fun _ => unitHaar _

/-- Over the trivial group, `O_X(f) = f(X)` on `𝔤_rs`. -/
theorem rsOrbitalIntegral_unit {V : Type*} (X : V) (f : V → ℂ) :
    MulAction.regularSemisimpleOrbitalIntegral tori toriHaar X f = f X := by
  rw [MulAction.regularSemisimpleOrbitalIntegral,
    dif_pos ⟨⟨⊤, rfl⟩, 1, (Subgroup.eq_top_iff' _).2 fun _ => MulAction.mem_stabilizer_iff.2 rfl⟩,
    orbitalIntegral_unitHaar]
  rfl

/-- `ℚ₂`. -/
abbrev Q2 := ℚ_[2]

instance : Infinite Q2 := Infinite.of_injective Nat.cast Nat.cast_injective

theorem ad_Q2 (x : Q2) : LieAlgebra.ad Q2 Q2 x = 0 :=
  LinearMap.ext fun y => by
    rw [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket, mul_comm, sub_self]; rfl

theorem charpoly_ad_Q2 (x : Q2) : (LieAlgebra.ad Q2 Q2 x).charpoly = X := by
  rw [ad_Q2, LinearMap.charpoly_zero, Module.finrank_self, pow_one]

theorem rank_Q2 : LieAlgebra.rank Q2 Q2 = 1 := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular Q2 Q2
  rw [LieAlgebra.isRegular_def, charpoly_ad_Q2] at hx
  by_contra h
  exact hx (coeff_X_of_ne_one h)

theorem isRegular_Q2 (x : Q2) : LieAlgebra.IsRegular Q2 x := by
  rw [LieAlgebra.isRegular_def, charpoly_ad_Q2, rank_Q2, coeff_X_one]
  exact one_ne_zero

/-- Every orbit of `𝔤𝔩₁` is a point: `d = dim 𝔤 − dim 𝔤_x = 0`. -/
theorem orbitDim_Q2 (x : Q2) :
    finrank Q2 Q2 - finrank Q2 (LinearMap.ker (LieAlgebra.ad Q2 Q2 x)) = 0 := by
  rw [ad_Q2, LinearMap.ker_zero, finrank_top, Nat.sub_self]

/-- The nilpotent orbit `{0}` of `𝔤𝔩₁`. -/
abbrev zeroOrbit : Unit → Q2 := fun _ => 0

/-- Haar data for `μ_0`. -/
abbrev zeroHaar : ∀ i, QuotientHaarData Unit (MulAction.stabilizer Unit (zeroOrbit i)) :=
  fun _ => unitHaar _

/-- Test (existence, Theorem 17.1 and Lemma 17.3 for `GL₁(ℚ₂)`): `Γ_0 ≡ 1` is a canonical
Shalika germ of `𝔤𝔩₁(ℚ₂)`, since `O_X(f) = f(X) = f(0) = μ_0(f)` for `X` near `0`. -/
theorem exists_shalikaGerms_gl1 :
    ∃ Γ : LieAlgebra.ShalikaGerms Q2 Unit tori toriHaar zeroOrbit zeroHaar,
      ∀ X, Γ.germ () X = 1 :=
  ⟨{ germ := fun _ _ => 1
     germ_eq_zero := fun _ X h => absurd (isRegular_Q2 X) h
     expansion := fun f hf => by
       filter_upwards [(hf.1.isOpen_fiber (f 0)).mem_nhds rfl] with X hX _
       simp only [rsOrbitalIntegral_unit, Fintype.sum_unique, orbitalIntegral_unitHaar, mul_one]
       exact hX
     homogeneous := fun i α X _ _ => by
       rw [orbitDim_Q2, pow_zero]
       simp },
   fun _ => rfl⟩

/-- Test (uniqueness, Lemma 17.3 for `GL₁(ℚ₂)`): every canonical Shalika germ of `𝔤𝔩₁(ℚ₂)` is
`Γ_0 ≡ 1` on all of `𝔤_rs = ℚ₂`. The expansion at `f = 1_{ℤ₂}` gives `1` near `0`, and the
homogeneity `Γ(X) = Γ(4^n X)` carries it everywhere. -/
theorem shalikaGerm_gl1_eq_one
    (Γ : LieAlgebra.ShalikaGerms Q2 Unit tori toriHaar zeroOrbit zeroHaar) (X : Q2) :
    Γ.germ () X = 1 := by
  classical
  set f : Q2 → ℂ := (Metric.closedBall (0 : Q2) 1).indicator fun _ => 1 with hf_def
  have hclopen : IsClopen (Metric.closedBall (0 : Q2) 1) :=
    IsUltrametricDist.isClopen_closedBall 0 one_ne_zero
  have hloc : IsLocallyConstant f :=
    (LocallyConstant.indicator (LocallyConstant.const Q2 (1 : ℂ)) hclopen).isLocallyConstant
  have hcpt : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Q2) 1) fun x hx =>
      Set.indicator_of_notMem hx _
  have hU : ∀ᶠ Y in 𝓝 (0 : Q2), Γ.germ () Y = 1 := by
    filter_upwards [Γ.expansion f ⟨hloc, hcpt⟩, Metric.closedBall_mem_nhds (0 : Q2) one_pos]
      with Y hY hY1
    have h := hY (isRegular_Q2 Y)
    simp only [rsOrbitalIntegral_unit, Fintype.sum_unique, orbitalIntegral_unitHaar] at h
    have h0 : f 0 = 1 := Set.indicator_of_mem (Metric.mem_closedBall_self zero_le_one) _
    have hY' : f Y = 1 := Set.indicator_of_mem hY1 _
    change f Y = f 0 * Γ.germ () Y at h
    rw [hY', h0, one_mul] at h
    exact h.symm
  have h2 : ‖(2 : Q2)‖ < 1 := by
    have h := Padic.norm_p (p := 2)
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at h
    rw [h]
    norm_num
  have ht : Tendsto (fun n : ℕ => ((2 : Q2) ^ n) ^ 2 • X) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h2).pow 2).smul_const X
    rwa [zero_pow two_ne_zero, zero_smul] at this
  obtain ⟨n, hn⟩ := (ht.eventually hU).exists
  rw [Γ.homogeneous () ((2 : Q2) ^ n) X (pow_ne_zero _ two_ne_zero) (isRegular_Q2 X),
    orbitDim_Q2, pow_zero, hn]
  simp

/-- Degenerate case (abelian `𝔤 = 𝔤𝔩₁(ℚ₂)`, `D ≡ 1`, `d = 0`): the normalized germ is the germ,
`Γ̄_0 = |D|^{1/2} Γ_0 ≡ 1`, for every family of Shalika germs. -/
theorem normalizedGerm_gl1_eq_one
    (Γ : LieAlgebra.ShalikaGerms Q2 Unit tori toriHaar zeroOrbit zeroHaar) (X : Q2) :
    Γ.normalizedGerm () X = 1 := by
  rw [LieAlgebra.ShalikaGerms.normalizedGerm, shalikaGerm_gl1_eq_one, LieAlgebra.weylDiscriminant,
    charpoly_ad_Q2, rank_Q2, coeff_X_one, norm_one, Real.sqrt_one, Complex.ofReal_one, one_mul]

/-- The `2`-dimensional non-abelian Lie algebra `Aff2 = ℝ²` with `[x, y] = y`. -/
def Aff2 := ℝ × ℝ

instance : AddCommGroup Aff2 := inferInstanceAs (AddCommGroup (ℝ × ℝ))
instance : Module ℝ Aff2 := inferInstanceAs (Module ℝ (ℝ × ℝ))
instance : Module.Finite ℝ Aff2 := inferInstanceAs (Module.Finite ℝ (ℝ × ℝ))
instance : Module.Free ℝ Aff2 := inferInstanceAs (Module.Free ℝ (ℝ × ℝ))
instance : TopologicalSpace Aff2 := inferInstanceAs (TopologicalSpace (ℝ × ℝ))
instance : PreconnectedSpace Aff2 := inferInstanceAs (PreconnectedSpace (ℝ × ℝ))
instance : NoncompactSpace Aff2 := inferInstanceAs (NoncompactSpace (ℝ × ℝ))

/-- `Aff2` as `ℝ × ℝ`. -/
def Aff2.mk (a b : ℝ) : Aff2 := (a, b)

instance : Bracket Aff2 Aff2 :=
  ⟨fun u v => ((0 : ℝ), (u : ℝ × ℝ).1 * (v : ℝ × ℝ).2 - (v : ℝ × ℝ).1 * (u : ℝ × ℝ).2)⟩

theorem Aff2.lie_def (u v : Aff2) : ⁅u, v⁆ =
    ((0 : ℝ), (u : ℝ × ℝ).1 * (v : ℝ × ℝ).2 - (v : ℝ × ℝ).1 * (u : ℝ × ℝ).2) := rfl

theorem Aff2.ext {u v : Aff2} (h1 : (u : ℝ × ℝ).1 = (v : ℝ × ℝ).1)
    (h2 : (u : ℝ × ℝ).2 = (v : ℝ × ℝ).2) : u = v := Prod.ext h1 h2

instance : LieRing Aff2 where
  add_lie x y z := Aff2.ext (add_zero 0).symm <| by
    change _ = (_ : ℝ) + _; simp only [Aff2.lie_def]; change (x.1 + y.1) * _ - _ * (x.2 + y.2) = _
    ring
  lie_add x y z := Aff2.ext (add_zero 0).symm <| by
    change _ = (_ : ℝ) + _; simp only [Aff2.lie_def]; change _ * (y.2 + z.2) - (y.1 + z.1) * _ = _
    ring
  lie_self x := Aff2.ext rfl <| by simp only [Aff2.lie_def]; exact sub_self _
  leibniz_lie x y z := Aff2.ext (add_zero 0).symm <| by
    show (x.1 * (y.1 * z.2 - z.1 * y.2) - 0 * x.2 : ℝ) =
      (0 * z.2 - z.1 * (x.1 * y.2 - y.1 * x.2)) + (y.1 * (x.1 * z.2 - z.1 * x.2) - 0 * y.2)
    ring

instance : LieAlgebra ℝ Aff2 where
  lie_smul t x y := Aff2.ext (mul_zero t).symm <| by
    simp only [Aff2.lie_def]; change _ * (t * y.2) - (t * y.1) * _ = t * _; ring

/-- The basis `x = (1, 0)`, `y = (0, 1)` of `Aff2`. -/
def Aff2.basis : Module.Basis (Fin 2) ℝ Aff2 := Module.Basis.finTwoProd ℝ

theorem Aff2.basis_zero : Aff2.basis 0 = Aff2.mk 1 0 := Module.Basis.finTwoProd_zero ℝ
theorem Aff2.basis_one : Aff2.basis 1 = Aff2.mk 0 1 := Module.Basis.finTwoProd_one ℝ
theorem Aff2.basis_repr (u : Aff2) : ⇑(Aff2.basis.repr u) = ![(u : ℝ × ℝ).1, (u : ℝ × ℝ).2] :=
  rfl

theorem Aff2.ad_mk (a b : ℝ) :
    LinearMap.toMatrix Aff2.basis Aff2.basis (LieAlgebra.ad ℝ Aff2 (Aff2.mk a b)) =
      !![0, 0; -b, a] := by
  ext i j
  rw [LinearMap.toMatrix_apply, Aff2.basis_repr, LieAlgebra.ad_apply]
  fin_cases i <;> fin_cases j
  · show ((⁅Aff2.mk a b, Aff2.basis 0⁆ : Aff2) : ℝ × ℝ).1 = 0
    rfl
  · show ((⁅Aff2.mk a b, Aff2.basis 1⁆ : Aff2) : ℝ × ℝ).1 = 0
    rfl
  · show ((⁅Aff2.mk a b, Aff2.basis 0⁆ : Aff2) : ℝ × ℝ).2 = -b
    rw [Aff2.basis_zero, Aff2.lie_def]
    show a * 0 - 1 * b = -b
    ring
  · show ((⁅Aff2.mk a b, Aff2.basis 1⁆ : Aff2) : ℝ × ℝ).2 = a
    rw [Aff2.basis_one, Aff2.lie_def]
    show a * 1 - 0 * b = a
    ring

theorem Aff2.charpoly_ad (a b : ℝ) :
    (LieAlgebra.ad ℝ Aff2 (Aff2.mk a b)).charpoly = X ^ 2 - C a * X := by
  rw [← LinearMap.charpoly_toMatrix _ Aff2.basis, Aff2.ad_mk, Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]

theorem Aff2.rank : LieAlgebra.rank ℝ Aff2 = 1 := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular ℝ Aff2
  have h1 := LieAlgebra.rank_le_natTrailingDegree_charpoly_ad ℝ (x := Aff2.mk 1 0)
  rw [Aff2.charpoly_ad] at h1
  have h2 : (X ^ 2 - C (1 : ℝ) * X).natTrailingDegree ≤ 1 :=
    natTrailingDegree_le_of_ne_zero (by simp [coeff_X])
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = Aff2.mk a b := ⟨x.1, x.2, rfl⟩
  rw [LieAlgebra.isRegular_def, Aff2.charpoly_ad] at hx
  have h3 : LieAlgebra.rank ℝ Aff2 ≤ 1 := h1.trans h2
  interval_cases h : LieAlgebra.rank ℝ Aff2
  · simp at hx
  · rfl

/-- `D(a x + b y) = -a`. -/
theorem Aff2.weylDiscriminant (u : Aff2) :
    LieAlgebra.weylDiscriminant ℝ u = -(u : ℝ × ℝ).1 := by
  show LieAlgebra.weylDiscriminant ℝ (Aff2.mk u.1 u.2) = _
  rw [LieAlgebra.weylDiscriminant, Aff2.charpoly_ad, Aff2.rank]
  simp

/-- `a x + b y` is regular iff `a ≠ 0`. -/
theorem Aff2.isRegular_iff (u : Aff2) : LieAlgebra.IsRegular ℝ u ↔ (u : ℝ × ℝ).1 ≠ 0 := by
  rw [LieAlgebra.isRegular_def, ← LieAlgebra.weylDiscriminant, Aff2.weylDiscriminant, neg_ne_zero]

/-- Every `f ∈ C_c^∞(ℝ²)` vanishes (`ℝ²` is connected and not compact). -/
theorem smoothCompactSupport_Aff2_eq_zero {f : Aff2 → ℂ} (hf : f ∈ smoothCompactSupport Aff2)
    (x : Aff2) : f x = 0 := by
  by_contra hx
  have hfc : f = fun _ => f x := funext fun y => hf.1.apply_eq_of_preconnectedSpace y x
  have h := hf.2
  rw [hfc] at h
  exact noncompact_univ Aff2 (by
    simpa [HasCompactSupport, tsupport, Function.support_const hx, closure_univ] using h)

instance : MulAction Unit Aff2 where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The nilpotent orbit representatives `0` and `y`. -/
def affOrbit : Fin 2 → Aff2 := ![0, Aff2.mk 0 1]

/-- Haar data for `μ_0`, `μ_y`. -/
abbrev affHaar : ∀ i, QuotientHaarData Unit (MulAction.stabilizer Unit (affOrbit i)) :=
  fun _ => unitHaar _

theorem affOrbitDim_zero :
    finrank ℝ Aff2 - finrank ℝ (LinearMap.ker (LieAlgebra.ad ℝ Aff2 (affOrbit 0))) = 0 := by
  rw [show affOrbit 0 = 0 from rfl, map_zero, LinearMap.ker_zero, finrank_top, Nat.sub_self]

theorem Aff2.ker_ad_y :
    LinearMap.ker (LieAlgebra.ad ℝ Aff2 (Aff2.mk 0 1)) = ℝ ∙ Aff2.mk 0 1 := by
  ext x
  rw [LinearMap.mem_ker, LieAlgebra.ad_apply, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h2 : (0 : ℝ) * (x : ℝ × ℝ).2 - (x : ℝ × ℝ).1 * 1 = 0 :=
      congrArg (fun w : Aff2 => (w : ℝ × ℝ).2) h
    refine ⟨(x : ℝ × ℝ).2, Aff2.ext ?_ ?_⟩
    · show (x : ℝ × ℝ).2 * 0 = (x : ℝ × ℝ).1
      linarith
    · show (x : ℝ × ℝ).2 * 1 = (x : ℝ × ℝ).2
      ring
  · rintro ⟨t, rfl⟩
    rw [lie_smul, lie_self, smul_zero]

theorem affOrbitDim_one :
    finrank ℝ Aff2 - finrank ℝ (LinearMap.ker (LieAlgebra.ad ℝ Aff2 (affOrbit 1))) = 1 := by
  have hy : Aff2.mk 0 1 ≠ 0 := fun h => one_ne_zero (congrArg (fun w : Aff2 => (w : ℝ × ℝ).2) h)
  rw [show affOrbit 1 = Aff2.mk 0 1 from rfl, Aff2.ker_ad_y, finrank_span_singleton hy,
    Module.finrank_eq_card_basis Aff2.basis, Fintype.card_fin]

theorem sqrt_abs_sq_mul (α x : ℝ) : √|α ^ 2 * x| = |α| * √|x| := by
  rw [abs_mul, abs_pow, Real.sqrt_mul (pow_nonneg (abs_nonneg α) 2), Real.sqrt_sq (abs_nonneg α)]

/-- The germs `Γ_0 = 1`, `Γ_y = |a|^{-1/2}` on `𝔤_rs = {a ≠ 0}`, and `0` off it. -/
def affGerm (i : Fin 2) (u : Aff2) : ℂ :=
  if (u : ℝ × ℝ).1 = 0 then 0 else if i = 0 then 1 else (((√|(u : ℝ × ℝ).1|)⁻¹ : ℝ) : ℂ)

/-- Instance: on `Aff2`, `Γ_0 = 1` (`d = 0`) and `Γ_y = |a|^{-1/2}` (`d = dim 𝔤 − dim 𝔤_y = 1`)
satisfy the homogeneity `Γ_i(X) = |α|^{d_i} Γ_i(α²X)`, so they are Shalika germs. -/
theorem exists_shalikaGerms_aff :
    ∃ Γ : LieAlgebra.ShalikaGerms ℝ Unit tori toriHaar affOrbit affHaar, Γ.germ = affGerm :=
  ⟨{ germ := affGerm
     germ_eq_zero := fun i u hu => by
       have h : (u : ℝ × ℝ).1 = 0 := not_not.1 fun h => hu ((Aff2.isRegular_iff u).2 h)
       simp only [affGerm, h, if_true]
     expansion := fun f hf => Eventually.of_forall fun u _ => by
       simp only [rsOrbitalIntegral_unit, affHaar, orbitalIntegral_unitHaar,
         smoothCompactSupport_Aff2_eq_zero hf, zero_mul, Finset.sum_const_zero]
     homogeneous := Fin.forall_fin_two.2 ⟨fun α u hα hu => by
         have ha : (u : ℝ × ℝ).1 ≠ 0 := (Aff2.isRegular_iff u).1 hu
         have hsm : ((α ^ 2 • u : Aff2) : ℝ × ℝ).1 = α ^ 2 * (u : ℝ × ℝ).1 := rfl
         rw [affOrbitDim_zero, pow_zero]
         simp only [affGerm, hsm, if_neg ha, if_neg (mul_ne_zero (pow_ne_zero 2 hα) ha), if_true]
         simp,
       fun α u hα hu => by
         have ha : (u : ℝ × ℝ).1 ≠ 0 := (Aff2.isRegular_iff u).1 hu
         have hsm : ((α ^ 2 • u : Aff2) : ℝ × ℝ).1 = α ^ 2 * (u : ℝ × ℝ).1 := rfl
         have hs : √|(u : ℝ × ℝ).1| ≠ 0 := Real.sqrt_ne_zero'.2 (abs_pos.2 ha)
         rw [affOrbitDim_one, pow_one]
         simp only [affGerm, hsm, if_neg ha, if_neg (mul_ne_zero (pow_ne_zero 2 hα) ha),
           if_neg (show (1 : Fin 2) ≠ 0 by decide)]
         rw [← Complex.ofReal_mul, sqrt_abs_sq_mul, Real.norm_eq_abs, mul_inv, ← mul_assoc,
           mul_inv_cancel₀ (abs_ne_zero.2 hα), one_mul]⟩ },
   rfl⟩

/-- Non-instance: the constant germ `1` on `𝔤_rs` (the right shape for `Γ̄_y`, the wrong one
for `Γ_y`) is not the Shalika germ of the regular orbit `Ad(G) y`, which has `d = 1`. -/
theorem germ_aff_one_ne_const
    (Γ : LieAlgebra.ShalikaGerms ℝ Unit tori toriHaar affOrbit affHaar) :
    Γ.germ 1 ≠ fun u => if (u : ℝ × ℝ).1 = 0 then 0 else 1 := by
  intro h
  have := Γ.homogeneous 1 2 (Aff2.mk 1 0) two_ne_zero ((Aff2.isRegular_iff _).2 one_ne_zero)
  rw [affOrbitDim_one, h] at this
  have h0 : ((Aff2.mk 1 0 : Aff2) : ℝ × ℝ).1 = 1 := rfl
  have h1 : (((2 : ℝ) ^ 2 • Aff2.mk 1 0 : Aff2) : ℝ × ℝ).1 = 4 := by
    show (2 : ℝ) ^ 2 * 1 = 4
    norm_num
  simp only [h0, h1, one_ne_zero, four_ne_zero, if_false, pow_one, Real.norm_eq_abs] at this
  norm_num at this

/-- The normalized germ of the regular orbit is constant, `Γ̄_y = |D|^{1/2} |a|^{-1/2} = 1`
on `𝔤_rs`, since `D(a x + b y) = -a`. -/
theorem normalizedGerm_aff_one
    (Γ : LieAlgebra.ShalikaGerms ℝ Unit tori toriHaar affOrbit affHaar) (hΓ : Γ.germ = affGerm)
    (u : Aff2) (hu : (u : ℝ × ℝ).1 ≠ 0) : Γ.normalizedGerm 1 u = 1 := by
  rw [LieAlgebra.ShalikaGerms.normalizedGerm, hΓ, Aff2.weylDiscriminant, affGerm, if_neg hu,
    if_neg (show (1 : Fin 2) ≠ 0 by decide), Real.norm_eq_abs, abs_neg, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (abs_pos.2 hu)), Complex.ofReal_one]

/-- Characterisation (homogeneity of normalized germs, §17.11) on `Aff2`, for every family of
Shalika germs: `Γ̄_i(α²X) = |α|^{dim 𝔤_{N_i} − rank} Γ̄_i(X)`, i.e. exponent `2 − 1 = 1` for the
zero orbit and `1 − 1 = 0` for the regular orbit. -/
theorem normalizedGerm_aff_homogeneous
    (Γ : LieAlgebra.ShalikaGerms ℝ Unit tori toriHaar affOrbit affHaar) (α : ℝ) (hα : α ≠ 0)
    (u : Aff2) (hu : (u : ℝ × ℝ).1 ≠ 0) :
    Γ.normalizedGerm 0 (α ^ 2 • u) = ((|α| : ℝ) : ℂ) * Γ.normalizedGerm 0 u ∧
      Γ.normalizedGerm 1 (α ^ 2 • u) = Γ.normalizedGerm 1 u := by
  have hreg := (Aff2.isRegular_iff u).2 hu
  have h0 := Γ.homogeneous 0 α u hα hreg
  have h1 := Γ.homogeneous 1 α u hα hreg
  rw [affOrbitDim_zero, pow_zero, Complex.ofReal_one, one_mul] at h0
  rw [affOrbitDim_one, pow_one, Real.norm_eq_abs] at h1
  have hD : ∀ v : Aff2, ‖LieAlgebra.weylDiscriminant ℝ v‖ = |(v : ℝ × ℝ).1| := fun v => by
    rw [Aff2.weylDiscriminant, Real.norm_eq_abs, abs_neg]
  have hs : √|((α ^ 2 • u : Aff2) : ℝ × ℝ).1| = |α| * √|(u : ℝ × ℝ).1| :=
    sqrt_abs_sq_mul α _
  simp only [LieAlgebra.ShalikaGerms.normalizedGerm, hD, hs]
  constructor
  · rw [← h0, Complex.ofReal_mul]
    ring
  · rw [h1, Complex.ofReal_mul]
    ring

/-- `ρ(X) = X · id` on `ℚ₂`. -/
def rhoQ2 : Q2 →ₗ⁅Q2⁆ Module.End Q2 Q2 := (Algebra.lmul Q2 Q2).toLieHom

theorem rhoQ2_isNilpotent_iff (z : Q2) : IsNilpotent (rhoQ2 z) ↔ z = 0 := by
  rw [rhoQ2, AlgHom.toLieHom_apply, IsNilpotent.map_iff (Algebra.lmul_injective (R := Q2)),
    isNilpotent_iff_eq_zero]

/-- Degenerate case (`S` central, §17.10 with `H = G`, `𝔥 = 𝔤`): descent about `S = 0` in
`𝔤𝔩₁(ℚ₂)` exists, with `φ = id`, `j = id`, the orbit `{0}` and the germ `Γ_0 ≡ 1`. -/
theorem nonempty_germDescentData_central :
    Nonempty (LieAlgebra.GermDescentData Q2 Unit rhoQ2 0 (MonoidHom.id Unit)
      (LieHom.id : Q2 →ₗ⁅Q2⁆ Q2) tori toriHaar zeroOrbit zeroHaar) := by
  obtain ⟨Γ, -⟩ := exists_shalikaGerms_gl1
  exact ⟨{
    isSemisimple := by rw [map_zero]; exact Module.End.isSemisimple_zero
    injective_φ := Function.injective_id
    isEmbedding_φ := Topology.IsEmbedding.id
    range_φ := SetLike.ext fun g =>
      ⟨fun _ => MulAction.mem_stabilizer_iff.2 rfl, fun _ => ⟨g, rfl⟩⟩
    injective_j := Function.injective_id
    isEmbedding_j := Topology.IsEmbedding.id
    range_j := by
      rw [map_zero, LinearMap.ker_zero]
      exact LinearMap.range_eq_top.2 fun x => ⟨x, rfl⟩
    map_smul := fun _ _ => rfl
    isNilpotent := fun _ => (rhoQ2_isNilpotent_iff _).2 rfl
    existsUnique := fun Z hZ =>
      ⟨(), ⟨(), ((rhoQ2_isNilpotent_iff Z).1 hZ).symm⟩, fun _ _ => rfl⟩
    germs := Γ }⟩

/-- Non-instance: a list of nilpotent representatives naming the orbit `{0}` twice is not
descent data (each nilpotent `H`-orbit must be represented exactly once). -/
theorem isEmpty_germDescentData_repeated :
    IsEmpty (LieAlgebra.GermDescentData Q2 Unit rhoQ2 0 (MonoidHom.id Unit)
      (LieHom.id : Q2 →ₗ⁅Q2⁆ Q2) tori toriHaar (fun _ : Bool => (0 : Q2)) fun _ => unitHaar _) :=
  ⟨fun D => by
    obtain ⟨i, -, hi⟩ := D.existsUnique 0 ((rhoQ2_isNilpotent_iff 0).2 rfl)
    exact absurd ((hi true ⟨(), rfl⟩).trans (hi false ⟨(), rfl⟩).symm) (by decide)⟩

namespace ShalikaGermSanity

open Matrix

/-- The Lie algebra `𝔱 = ℚ₂²` of the diagonal torus (componentwise product, abelian). -/
abbrev Lt := Fin 2 → Q2

/-- The diagonal split torus `T = (ℚ₂²)ˣ ≅ GL₁(ℚ₂)²` (a synonym carrying the `Ad`-action). -/
def Torus := (Fin 2 → Q2)ˣ

instance : CommGroup Torus := inferInstanceAs (CommGroup (Fin 2 → Q2)ˣ)
instance : TopologicalSpace Torus := inferInstanceAs (TopologicalSpace (Fin 2 → Q2)ˣ)
instance : IsTopologicalGroup Torus := inferInstanceAs (IsTopologicalGroup (Fin 2 → Q2)ˣ)
instance : LocallyCompactSpace Torus :=
  (Units.isOpenEmbedding_val (R := Fin 2 → Q2)).locallyCompactSpace
instance : MeasurableSpace Torus := borel Torus
instance : BorelSpace Torus := ⟨rfl⟩

/-- The underlying element of `ℚ₂²`. -/
def Torus.val (t : Torus) : Lt := Units.val (α := Fin 2 → Q2) t

/-- `Ad(t) Z = t Z t⁻¹` on `𝔱`. -/
instance : MulAction Torus Lt where
  smul t Z := t.val * Z * t⁻¹.val
  one_smul Z := show (1 : Lt) * Z * 1 = Z by rw [one_mul, mul_one]
  mul_smul s t Z := show (s.val * t.val) * Z * (t⁻¹.val * s⁻¹.val) =
      s.val * (t.val * Z * t⁻¹.val) * s⁻¹.val by
    simp only [mul_assoc]

theorem Torus.smul_def (t : Torus) (Z : Lt) : t • Z = t.val * Z * t⁻¹.val := rfl

/-- `Ad` is trivial on the (commutative) torus. -/
theorem Torus.smul_eq (t : Torus) (Z : Lt) : t • Z = Z := by
  rw [Torus.smul_def, mul_comm, ← mul_assoc]
  exact (congrArg (· * Z) (Units.inv_mul (α := Fin 2 → Q2) t)).trans (one_mul Z)

/-- A Haar measure `dt` on `T`. -/
def dhT : Measure Torus := Measure.haarMeasure (Classical.arbitrary _)

instance : dhT.IsHaarMeasure := by unfold dhT; infer_instance

/-- `T ≅ S` for a subgroup `S = ⊤`. -/
def toTop (S : Subgroup Torus) (hS : S = ⊤) : Torus ≃* S where
  toFun t := ⟨t, hS ▸ Subgroup.mem_top t⟩
  invFun t := t
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem continuous_toTop (S : Subgroup Torus) (hS : S = ⊤) : Continuous (toTop S hS) :=
  continuous_id.subtype_mk _

theorem subsingleton_quotient (S : Subgroup Torus) (hS : S = ⊤) :
    Subsingleton (Quotient (QuotientGroup.rightRel S)) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ =>
    Quotient.sound (QuotientGroup.rightRel_apply.2 (hS ▸ Subgroup.mem_top _))⟩

theorem integral_dirac_quotient (S : Subgroup Torus) (hS : S = ⊤)
    (a : Quotient (QuotientGroup.rightRel S)) (g : Quotient (QuotientGroup.rightRel S) → ℂ) :
    ∫ q, g q ∂(Measure.dirac a) = g a :=
  haveI := subsingleton_quotient S hS
  integral_dirac_of_subsingleton a g

/-- The Haar data of `S = ⊤ ≤ T`: `dt` on `T` and on `S`, and the point mass on
`S \ T = pt` (Weil's formula is the right invariance of `dt`). -/
def topHaar (S : Subgroup Torus) (hS : S = ⊤) : QuotientHaarData Torus S where
  dh := dhT
  isHaarMeasure_dh := inferInstance
  dt := dhT.map (toTop S hS)
  isHaarMeasure_dt := (toTop S hS).isHaarMeasure_map dhT (continuous_toTop S hS)
    continuous_subtype_val
  quot := Measure.dirac (Quotient.mk _ 1)
  weil φ hφ _ := by
    rw [integral_dirac_quotient S hS]
    have hc : Continuous fun t : S =>
        φ (↑t * (Quotient.mk _ 1 : Quotient (QuotientGroup.rightRel S)).out) :=
      hφ.comp (continuous_subtype_val.mul continuous_const)
    rw [integral_map (continuous_toTop S hS).aemeasurable hc.aestronglyMeasurable]
    exact (integral_mul_right_eq_self (μ := dhT) φ _).symm

theorem orbitalIntegral_topHaar (S : Subgroup Torus) (hS : S = ⊤) (X : Lt) (f : Lt → ℂ) :
    (topHaar S hS).orbitalIntegral X f = f X := by
  rw [QuotientHaarData.orbitalIntegral]
  change ∫ q : Quotient (QuotientGroup.rightRel S), f (q.out⁻¹ • X) ∂(Measure.dirac _) = f X
  rw [integral_dirac_quotient S hS, Torus.smul_eq]

theorem stabilizer_eq_top (X : Lt) : MulAction.stabilizer Torus X = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun t => MulAction.mem_stabilizer_iff.2 (Torus.smul_eq t X)

/-- The maximal tori of `T` up to conjugacy: `𝒯 = {T}`. -/
abbrev toriT : Set (Subgroup Torus) := {⊤}

/-- Their Haar data. -/
abbrev toriTHaar : ∀ T : toriT, QuotientHaarData Torus (T : Subgroup Torus) :=
  fun T => topHaar T T.2

/-- The nilpotent orbit `{0}` of `𝔱`. -/
abbrev zeroT : Unit → Lt := fun _ => 0

/-- Haar data for `μ_0`. -/
abbrev zeroTHaar : ∀ i, QuotientHaarData Torus (MulAction.stabilizer Torus (zeroT i)) :=
  fun i => topHaar _ (stabilizer_eq_top (zeroT i))

theorem rsOrbitalIntegral_torus (X : Lt) (f : Lt → ℂ) :
    MulAction.regularSemisimpleOrbitalIntegral toriT toriTHaar X f = f X := by
  rw [MulAction.regularSemisimpleOrbitalIntegral,
    dif_pos ⟨⟨⊤, Set.mem_singleton _⟩, 1, stabilizer_eq_top _⟩]
  exact (orbitalIntegral_topHaar _ _ _ f).trans (congrArg f (Torus.smul_eq _ X))

theorem ad_Lt (x : Lt) : LieAlgebra.ad Q2 Lt x = 0 :=
  LinearMap.ext fun y => by
    rw [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket, mul_comm, sub_self]; rfl

theorem charpoly_ad_Lt (x : Lt) : (LieAlgebra.ad Q2 Lt x).charpoly = X ^ 2 := by
  rw [ad_Lt, LinearMap.charpoly_zero, Module.finrank_fin_fun]

theorem rank_Lt : LieAlgebra.rank Q2 Lt = 2 := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular Q2 Lt
  rw [LieAlgebra.isRegular_def, charpoly_ad_Lt, coeff_X_pow] at hx
  by_contra h
  exact hx (if_neg h)

theorem isRegular_Lt (x : Lt) : LieAlgebra.IsRegular Q2 x := by
  rw [LieAlgebra.isRegular_def, charpoly_ad_Lt, rank_Lt, coeff_X_pow, if_pos rfl]
  exact one_ne_zero

theorem orbitDim_Lt (x : Lt) :
    finrank Q2 Lt - finrank Q2 (LinearMap.ker (LieAlgebra.ad Q2 Lt x)) = 0 := by
  rw [ad_Lt, LinearMap.ker_zero, finrank_top, Nat.sub_self]

/-- Instance: the canonical Shalika germ of the split torus `T = GL₁(ℚ₂)²` on `𝔱 = ℚ₂²` (`Ad`
trivial, Haar measure on `T`, maximal torus `T` itself): the only nilpotent orbit is `{0}`, with
`d = 0`, and `Γ_0 ≡ 1`, since `O_X(f) = f(X) = f(0) = μ_0(f)` for `X` near `0`. -/
def shalikaGermsTorus : LieAlgebra.ShalikaGerms Q2 Torus toriT toriTHaar zeroT zeroTHaar where
  germ _ _ := 1
  germ_eq_zero _ X h := absurd (isRegular_Lt X) h
  expansion f hf := by
    filter_upwards [(hf.1.isOpen_fiber (f 0)).mem_nhds rfl] with X hX _
    simp only [rsOrbitalIntegral_torus, Fintype.sum_unique, orbitalIntegral_topHaar, mul_one]
    exact hX
  homogeneous i α X _ _ := by
    rw [orbitDim_Lt, pow_zero]
    simp

/-- `𝔤 = 𝔤𝔩₂(ℚ₂)`. -/
abbrev Gl2 := Matrix (Fin 2) (Fin 2) Q2

/-- `G = GL₂(ℚ₂)` (a synonym carrying the `Ad`-action on `𝔤𝔩₂`). -/
def GL2 := GL (Fin 2) Q2

instance : Group GL2 := inferInstanceAs (Group (GL (Fin 2) Q2))
instance : TopologicalSpace GL2 := inferInstanceAs (TopologicalSpace (GL (Fin 2) Q2))
instance : MeasurableSpace GL2 := borel GL2
instance : BorelSpace GL2 := ⟨rfl⟩

/-- The underlying matrix. -/
def GL2.val (g : GL2) : Gl2 := Units.val (α := Gl2) g

/-- `Ad(g) X = g X g⁻¹` on `𝔤𝔩₂`. -/
instance : MulAction GL2 Gl2 where
  smul g X := g.val * X * g⁻¹.val
  one_smul X := show (1 : Gl2) * X * 1 = X by rw [one_mul, mul_one]
  mul_smul g h X := show (g.val * h.val) * X * (h⁻¹.val * g⁻¹.val) =
      g.val * (h.val * X * h⁻¹.val) * g⁻¹.val by
    simp only [Matrix.mul_assoc]

theorem GL2.smul_def (g : GL2) (X : Gl2) : g • X = g.val * X * g⁻¹.val := rfl

theorem GL2.val_mul_val_inv (g : GL2) : g.val * g⁻¹.val = 1 := Units.mul_inv (α := Gl2) g
theorem GL2.val_inv_mul_val (g : GL2) : g⁻¹.val * g.val = 1 := Units.inv_mul (α := Gl2) g

/-- The regular semisimple element `S = diag(1, -1)`. -/
def sDiag : Gl2 := diagonal ![1, -1]

theorem two_ne_zero_Q2 : (2 : Q2) ≠ 0 := two_ne_zero

/-- The centraliser of `S` in `𝔤𝔩₂` is the diagonal: `M S = S M ↔ M = diag(M₀₀, M₁₁)`. -/
theorem commute_sDiag_iff (M : Gl2) :
    M * sDiag = sDiag * M ↔ M = diagonal fun i => M i i := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp only [sDiag, mul_diagonal, diagonal_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h01 h10
    have e01 : M 0 1 = 0 := by
      have : (2 : Q2) * M 0 1 = 0 := by linear_combination -h01
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero_Q2
    have e10 : M 1 0 = 0 := by
      have : (2 : Q2) * M 1 0 = 0 := by linear_combination h10
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero_Q2
    ext i k
    fin_cases i <;> fin_cases k <;> simp [e01, e10]
  · intro h
    rw [h, sDiag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _

/-- `H = G_S`: the embedding `T → GL₂(ℚ₂)`, `t ↦ diag(t)`. -/
def phiT : Torus →* GL2 := Units.map (diagonalRingHom (Fin 2) Q2).toMonoidHom

theorem phiT_val (t : Torus) : (phiT t).val = diagonal t.val := rfl
theorem phiT_inv_val (t : Torus) : (phiT t)⁻¹.val = diagonal t⁻¹.val := rfl

/-- `𝔥 = 𝔤_S`: the embedding `𝔱 → 𝔤𝔩₂`, `Z ↦ diag(Z)`. -/
def jT : Lt →ₗ⁅Q2⁆ Gl2 := (diagonalAlgHom Q2 : Lt →ₐ[Q2] Gl2).toLieHom

theorem jT_apply (Z : Lt) : jT Z = diagonal Z := rfl

/-- The standard representation `ρ` of `𝔤𝔩₂(ℚ₂)` on `ℚ₂²`. -/
def rhoStd : Gl2 →ₗ⁅Q2⁆ Module.End Q2 (Fin 2 → Q2) :=
  (Matrix.toLinAlgEquiv' : Gl2 ≃ₐ[Q2] Module.End Q2 (Fin 2 → Q2)).toAlgHom.toLieHom

theorem rhoStd_apply (M : Gl2) : rhoStd M = Matrix.toLinAlgEquiv' M := rfl

theorem sDiag_sq : sDiag ^ 2 = 1 := by
  rw [sDiag, diagonal_pow, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem isSemisimple_rhoStd_sDiag : (rhoStd sDiag).IsSemisimple := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (separable_X_pow_sub_C (n := 2) (1 : Q2) (by exact_mod_cast two_ne_zero_Q2)
      one_ne_zero).squarefree ?_
  rw [map_sub, map_pow, aeval_X, aeval_C, map_one, rhoStd_apply, ← map_pow, sDiag_sq, map_one,
    sub_self]

theorem injective_phiT : Function.Injective phiT := fun _ _ h =>
  Units.ext (α := Fin 2 → Q2) (diagonal_injective (congrArg GL2.val h))

theorem isEmbedding_phiT : IsEmbedding phiT := by
  have he : IsEmbedding (Units.embedProduct Gl2) := Units.isEmbedding_embedProduct
  refine (he.of_comp_iff).1 ?_
  have hc : (Units.embedProduct Gl2 ∘ phiT) =
      (fun p : (Fin 2 → Q2) × (Fin 2 → Q2)ᵐᵒᵖ =>
        ((diagonal p.1 : Gl2), MulOpposite.op (diagonal (MulOpposite.unop p.2) : Gl2))) ∘
        Units.embedProduct (Fin 2 → Q2) := rfl
  rw [hc]
  refine IsEmbedding.comp ?_ (Units.isEmbedding_embedProduct (M := Fin 2 → Q2))
  refine Function.LeftInverse.isEmbedding
    (f := fun q : Gl2 × Gl2ᵐᵒᵖ => (diag q.1, MulOpposite.op (diag (MulOpposite.unop q.2))))
    (fun p => ?_) ?_ ?_
  · simp
  · fun_prop
  · fun_prop

theorem range_phiT : phiT.range = MulAction.stabilizer GL2 sDiag := by
  ext g
  rw [MonoidHom.mem_range, MulAction.mem_stabilizer_iff, GL2.smul_def]
  constructor
  · rintro ⟨t, rfl⟩
    rw [phiT_val, phiT_inv_val, sDiag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_comm (t.val i), mul_assoc]
    have := congrFun (Units.mul_inv (α := Fin 2 → Q2) t) i
    simp only [Pi.mul_apply, Pi.one_apply] at this
    rw [show t.val i * t⁻¹.val i = 1 from this, mul_one]
  · intro h
    have hc : ∀ k : GL2, k.val * sDiag * k⁻¹.val = sDiag → k.val * sDiag = sDiag * k.val := by
      intro k hk
      calc k.val * sDiag = k.val * sDiag * (k⁻¹.val * k.val) := by
            rw [GL2.val_inv_mul_val, Matrix.mul_one]
        _ = sDiag * k.val := by rw [← Matrix.mul_assoc, hk]
    have hinv : g⁻¹.val * sDiag * g⁻¹⁻¹.val = sDiag := by
      rw [inv_inv]
      calc g⁻¹.val * sDiag * g.val = g⁻¹.val * (g.val * sDiag * g⁻¹.val) * g.val := by rw [h]
        _ = sDiag := by
          simp only [← Matrix.mul_assoc, GL2.val_inv_mul_val, Matrix.one_mul]
          rw [Matrix.mul_assoc, GL2.val_inv_mul_val, Matrix.mul_one]
    have hg := (commute_sDiag_iff _).1 (hc g h)
    have hg' := (commute_sDiag_iff _).1 (hc g⁻¹ hinv)
    have hmul : ∀ d e : Fin 2 → Q2, (diagonal d : Gl2) * diagonal e = 1 → d * e = 1 := by
      intro d e hde
      rw [diagonal_mul_diagonal, ← diagonal_one] at hde
      exact diagonal_injective hde
    refine ⟨⟨fun i => g.val i i, fun i => g⁻¹.val i i, hmul _ _ ?_, hmul _ _ ?_⟩, ?_⟩
    · rw [← hg, ← hg', GL2.val_mul_val_inv]
    · rw [← hg, ← hg', GL2.val_inv_mul_val]
    · exact Units.ext (α := Gl2) hg.symm

theorem range_jT :
    LinearMap.range (jT : Lt →ₗ[Q2] Gl2) = LinearMap.ker (LieAlgebra.ad Q2 Gl2 sDiag) := by
  ext M
  rw [LinearMap.mem_range, LinearMap.mem_ker, LieAlgebra.ad_apply,
    LieRing.of_associative_ring_bracket, sub_eq_zero]
  constructor
  · rintro ⟨Z, rfl⟩
    exact ((commute_sDiag_iff (diagonal Z)).2 (by simp)).symm
  · intro h
    exact ⟨fun i => M i i, ((commute_sDiag_iff M).1 h.symm).symm⟩

theorem map_smul_jT (t : Torus) (Z : Lt) : jT (t • Z) = phiT t • jT Z := by
  rw [Torus.smul_def, GL2.smul_def, jT_apply, jT_apply, phiT_val, phiT_inv_val,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  rfl

theorem eq_zero_of_isNilpotent (Z : Lt) (hZ : IsNilpotent (rhoStd (jT Z))) : Z = 0 := by
  rw [rhoStd_apply, jT_apply, IsNilpotent.map_iff (Matrix.toLinAlgEquiv' (R := Q2)).injective,
    ← diagonalRingHom_apply, IsNilpotent.map_iff (diagonal_injective (α := Q2))] at hZ
  obtain ⟨n, hn⟩ := hZ
  funext i
  exact eq_zero_of_pow_eq_zero (n := n) (by simpa using congrFun hn i)

/-- Instance: descent data for the germ expansion of `GL₂(ℚ₂)` about the regular semisimple
`S = diag(1, -1)` (§17.10): `H = G_S` is the diagonal torus `T` (`φ = diag`), `𝔥 = 𝔤_S` the
diagonal matrices (`j = diag`), `ρ` the standard representation; the only nilpotent `H`-orbit of
`𝔥` is `{0}`, and `Γ^H_0 ≡ 1` is the canonical Shalika germ of `T`. -/
def germDescentDataGL2 :
    LieAlgebra.GermDescentData Q2 GL2 rhoStd sDiag phiT jT toriT toriTHaar zeroT zeroTHaar where
  isSemisimple := isSemisimple_rhoStd_sDiag
  injective_φ := injective_phiT
  isEmbedding_φ := isEmbedding_phiT
  range_φ := range_phiT
  injective_j := diagonal_injective
  isEmbedding_j := Function.LeftInverse.isEmbedding (f := fun M : Gl2 => diag M)
    (fun Z => diag_diagonal Z) (by fun_prop) (show Continuous fun Z : Lt => (diagonal Z : Gl2) by
      fun_prop)
  range_j := range_jT
  map_smul := map_smul_jT
  isNilpotent _ := by rw [map_zero, map_zero]; exact IsNilpotent.zero
  existsUnique Z hZ := by
    obtain rfl := eq_zero_of_isNilpotent Z hZ
    exact ⟨(), ⟨1, one_smul _ _⟩, fun _ _ => rfl⟩
  germs := shalikaGermsTorus

end ShalikaGermSanity

