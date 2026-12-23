import Canon.Topology.Knot.FiniteType.FreeGroup
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section

open Complex MeasureTheory PuncturedPlane
open scoped Real

variable {m : ℕ}

namespace PuncturedPlane

/-- For `m = 0` the punctured plane is `ℂ`, whose fundamental group is trivial (`F_0 = 1`). -/
theorem subsingleton_fundamentalGroup_zero :
    Subsingleton
      (FundamentalGroup.Concat (PuncturedPlane (standardPunctures 0)) (basepoint 0)) := by
  have hs : Convex ℝ {w : ℂ | w ∉ Set.range (standardPunctures 0)} := by
    convert convex_univ (𝕜 := ℝ) (E := ℂ)
    exact Set.eq_univ_of_forall fun w => by simp
  have : ContractibleSpace (PuncturedPlane (standardPunctures 0)) :=
    hs.contractibleSpace ⟨0, by simp⟩
  exact ⟨fun a b => MulOpposite.unop_injective (Subsingleton.elim _ _)⟩

/-- A quarter of the way round, `x_k` is at `k + 3/4 - k²/2 - (k²/2 + k + 1/4) i`: it runs
counterclockwise around the circle through `-i` centred at `k - (k²/2 + 1/4) i`. -/
theorem generatorLoop_quarter (k : Fin m) :
    ((generatorLoop m k ⟨1 / 4, by norm_num, by norm_num⟩ : PuncturedPlane _) : ℂ) =
      (((k : ℕ) + 3 / 4 - ((k : ℕ) : ℝ) * (k : ℕ) / 2 : ℝ) : ℂ) -
        ((((k : ℕ) : ℝ) * (k : ℕ) / 2 + (k : ℕ) + 1 / 4 : ℝ) : ℂ) * I := by
  have he : exp (((2 * π * (1 / 4 : ℝ) : ℝ) : ℂ) * I) = I := by
    rw [show ((2 * π * (1 / 4 : ℝ) : ℝ) : ℂ) = π / 2 by push_cast; ring]
    exact exp_pi_div_two_mul_I
  rw [show ((generatorLoop m k ⟨1 / 4, by norm_num, by norm_num⟩ : PuncturedPlane _) : ℂ) =
      (((k : ℕ) : ℂ) - ((((k : ℕ) : ℝ) * (k : ℕ) / 2 + 1 / 4 : ℝ) : ℂ) * I) +
        (-I - (((k : ℕ) : ℂ) - ((((k : ℕ) : ℝ) * (k : ℕ) / 2 + 1 / 4 : ℝ) : ℂ) * I)) *
          exp (((2 * π * (1 / 4 : ℝ) : ℝ) : ℂ) * I) from rfl, he]
  apply Complex.ext <;> simp <;> ring

namespace SingularPath

variable {z : Fin m ↪ ℂ} {b : PuncturedPlane z}

/-- Every loop in the punctured plane is a singular path without double points. -/
theorem exists_of_loop (δ : Path b b) :
    ∃ γ : SingularPath z b, γ.doublePoints = ∅ ∧ ∀ s, γ.toPath s = δ s :=
  ⟨⟨δ.map continuous_subtype_val, ∅, fun t => ⟨fun h => absurd h (Finset.notMem_empty t),
    fun h => absurd h (δ t).2⟩, 0, fun t h => absurd h (Finset.notMem_empty t),
    fun t h => absurd h (Finset.notMem_empty t)⟩, rfl, fun _ => rfl⟩

/-- A singular path without double points avoids the punctures. -/
theorem toPath_notMem_of_doublePoints_eq_empty (γ : SingularPath z b)
    (h : γ.doublePoints = ∅) (s : unitInterval) : γ.toPath s ∉ Set.range z := fun hs => by
  have := (γ.mem_doublePoints s).2 hs
  rw [h] at this
  exact Finset.notMem_empty s this

/-- The point `1/4` of `ℂ ∖ {0}`. -/
def quarterPoint : PuncturedPlane (standardPunctures 1) :=
  ⟨1 / 4, fun ⟨j, hj⟩ => by norm_num [Subsingleton.elim j 0] at hj⟩

/-- A loop touching the puncture `0` tangentially, `s ↦ (s - 1/2)²`, is not a singular path. -/
theorem not_exists_tangential :
    ¬ ∃ γ : SingularPath (standardPunctures 1) quarterPoint,
      ∀ s : unitInterval, γ.toPath s = (((s : ℝ) : ℂ) - 1 / 2) ^ 2 := by
  rintro ⟨γ, hγ⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t : unitInterval, (t : ℝ) = 1 / 2 := ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩
  have hmem : t₀ ∈ γ.doublePoints :=
    (γ.mem_doublePoints t₀).2 ⟨0, by rw [hγ, ht₀]; norm_num⟩
  have hd : HasDerivAt γ.toPath.extend (γ.velocity t₀) (1 / 2 : ℝ) := by
    rw [← ht₀]; exact γ.hasDerivAt t₀ hmem
  have heq : γ.toPath.extend =ᶠ[nhds (1 / 2 : ℝ)]
      fun s : ℝ => ((s : ℂ) - 1 / 2) * ((s : ℂ) - 1 / 2) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with s hs
    rw [Path.extend_apply _ hs, hγ, sq]
  have h1 := ((hasDerivAt_id (1 / 2 : ℝ)).ofReal_comp).sub_const (1 / 2 : ℂ)
  have h2 := (h1.mul h1).congr_of_eventuallyEq heq
  refine γ.velocity_ne_zero t₀ hmem ?_
  rw [hd.unique h2]
  norm_num

/-- The cubic loop `s ↦ s(1-s)(2s-1) + (4s(1-s) - 1) i` at `-i`; its imaginary part
vanishes only at `s = 1/2`, where it meets `0` with velocity `1/2`. -/
def crossingFun (s : ℝ) : ℂ :=
  ((s * (1 - s) * (2 * s - 1) : ℝ) : ℂ) + ((4 * s * (1 - s) - 1 : ℝ) : ℂ) * I

/-- `crossingFun` vanishes exactly at `s = 1/2`. -/
theorem crossingFun_eq_zero_iff (s : ℝ) : crossingFun s = 0 ↔ s = 1 / 2 := by
  constructor
  · intro h
    have him := congrArg Complex.im h
    simp [crossingFun] at him
    nlinarith [sq_nonneg (2 * s - 1)]
  · rintro rfl
    apply Complex.ext <;> norm_num [crossingFun]

/-- The velocity of `crossingFun` at `s = 1/2` is `1/2`. -/
theorem hasDerivAt_crossingFun : HasDerivAt crossingFun (1 / 2) (1 / 2 : ℝ) := by
  have hp : HasDerivAt (fun s : ℝ => s * (1 - s) * (2 * s - 1)) (1 / 2) (1 / 2 : ℝ) :=
    (((hasDerivAt_id' (1 / 2 : ℝ)).mul ((hasDerivAt_id' _).const_sub 1)).mul
      (((hasDerivAt_id' _).const_mul 2).sub_const 1)).congr_deriv (by norm_num)
  have hq : HasDerivAt (fun s : ℝ => 4 * s * (1 - s) - 1) 0 (1 / 2 : ℝ) :=
    ((((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 4).mul
      ((hasDerivAt_id' _).const_sub 1)).sub_const 1).congr_deriv (by norm_num)
  exact (hp.ofReal_comp.add (hq.ofReal_comp.mul_const I)).congr_deriv (by simp)

/-- The time `1/2`. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- A singular path with one double point in `ℂ ∖ {0}` (`m = 1`, standard puncture, basepoint
`-i`): the cubic loop `crossingFun`, passing through the puncture `0` once, at `s = 1/2`,
transversally with velocity `1/2` — a braid on two strands with one double point. -/
def throughPuncture : SingularPath (standardPunctures 1) (basepoint 1) where
  toPath :=
    { toFun := fun s => crossingFun s
      continuous_toFun := by unfold crossingFun; fun_prop
      source' := by apply Complex.ext <;> simp [crossingFun, basepoint]
      target' := by apply Complex.ext <;> simp [crossingFun, basepoint] }
  doublePoints := {half}
  mem_doublePoints t := by
    have hz : Set.range (standardPunctures 1) = {0} := by
      ext w; simp [Subsingleton.elim _ (0 : Fin 1), eq_comm]
    rw [Finset.mem_singleton]
    change t = half ↔ crossingFun t ∈ Set.range (standardPunctures 1)
    rw [hz, Set.mem_singleton_iff, crossingFun_eq_zero_iff, half, Subtype.ext_iff]
  velocity _ := 1 / 2
  hasDerivAt t ht := by
    rw [Finset.mem_singleton.1 ht]
    refine hasDerivAt_crossingFun.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with s hs
    rw [Path.extend_apply _ hs]
    rfl
  velocity_ne_zero _ _ := by norm_num

/-- `throughPuncture` has exactly one double point. -/
theorem throughPuncture_card : throughPuncture.doublePoints.card = 1 := rfl

end SingularPath

variable {z : Fin m ↪ ℂ} {b : PuncturedPlane z}

/-- The `0`th term of the singular path filtration is all of `ℤF_m`. -/
theorem singularPathFiltration_zero : singularPathFiltration z b 0 = ⊤ := by
  refine eq_top_iff.2 fun x _ => MonoidAlgebra.induction_on x (fun g => ?_)
    (fun _ _ hx hy => add_mem hx hy) (fun r _ hx => Submodule.smul_mem _ r hx)
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (g.unop : Path.Homotopic.Quotient b b)
  obtain rfl : g = FundamentalGroup.Concat.mk p := MulOpposite.unop_injective hp.symm
  refine Submodule.subset_span ⟨⟨p.map continuous_subtype_val, ∅,
    fun t => ⟨fun h => absurd h (Finset.notMem_empty t), fun h => absurd h (p t).2⟩, 0,
    fun t h => absurd h (Finset.notMem_empty t), fun t h => absurd h (Finset.notMem_empty t)⟩,
    fun _ => p, Nat.zero_le _, fun ε => ⟨0, fun _ => by simp,
      fun t => absurd t.2 (Finset.notMem_empty _), fun l _ _ s => by simpa using (p s).2⟩, ?_⟩
  rw [Fintype.sum_eq_single (fun _ => true)
    fun ε h => absurd (funext fun t => absurd t.2 (Finset.notMem_empty _)) h]
  simp

/-- Singular paths with at least one double point resolve into the augmentation ideal. -/
theorem singularPathFiltration_succ_le_augmentationIdeal (k : ℕ) {x}
    (hx : x ∈ singularPathFiltration z b (k + 1)) :
    x ∈ MonoidAlgebra.augmentationIdeal ℤ (FundamentalGroup.Concat (PuncturedPlane z) b) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, δ, hk, -, rfl⟩ := hx
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.1 (by omega : 0 < γ.doublePoints.card)
    rw [MonoidAlgebra.augmentationIdeal, RingHom.mem_ker]
    simp only [map_sum, map_zsmul, MonoidAlgebra.lift_of, MonoidHom.one_apply, smul_eq_mul,
      mul_one]
    have key := Fintype.prod_sum fun (_ : γ.doublePoints) (j : Bool) => if j then (1 : ℤ) else -1
    rw [← key]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨t₀, ht₀⟩) (by simp)
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    rw [MonoidAlgebra.augmentationIdeal, RingHom.mem_ker] at hx ⊢
    simp [hx]

/-- The augmentation is a Vassiliev invariant of order `0`. -/
theorem isVassilievInvariant_augmentation :
    IsVassilievInvariant
      (MonoidAlgebra.lift ℤ ℤ
        (FundamentalGroup.Concat (PuncturedPlane z) b) 1).toRingHom.toAddMonoidHom 0 :=
  fun x hx => by
    have := singularPathFiltration_succ_le_augmentationIdeal 0 hx
    rw [MonoidAlgebra.augmentationIdeal, RingHom.mem_ker] at this
    exact this

/-- A Vassiliev invariant of order `k` has order `k + 1`. -/
theorem IsVassilievInvariant.succ {A : Type*} [AddCommGroup A]
    {f : MonoidAlgebra ℤ (FundamentalGroup.Concat (PuncturedPlane z) b) →+ A} {k : ℕ}
    (h : IsVassilievInvariant f k) : IsVassilievInvariant f (k + 1) :=
  fun x hx => h x (Submodule.span_mono (by
    rintro _ ⟨γ, δ, hk, hδ, hy⟩
    exact ⟨γ, δ, by omega, hδ, hy⟩) hx)

/-- The unit circle `s ↦ -i e^{2πis}` around the puncture `0` of `ℂ ∖ {0}`. -/
def unitLoop : Path (basepoint 1) (basepoint 1) where
  toFun s := ⟨-I * exp (((2 * π * (s : ℝ) : ℝ) : ℂ) * I), fun ⟨j, hj⟩ => by
    rw [Subsingleton.elim j 0] at hj
    simp [exp_ne_zero, I_ne_zero] at hj⟩
  continuous_toFun := (by fun_prop : Continuous fun s : unitInterval =>
    -I * exp (((2 * π * (s : ℝ) : ℝ) : ℂ) * I)).subtype_mk _
  source' := Subtype.ext (by simp [basepoint])
  target' := Subtype.ext (by simp [basepoint, Complex.exp_two_pi_mul_I])

/-- The Chen expansion of the constant loop has constant term `1`. -/
theorem chenExpansion_refl_one (b : PuncturedPlane z) : chenExpansion (Path.refl b) 1 = 1 := by
  unfold chenExpansion
  show ∫ t in {t : Fin 0 → ℝ | StrictMono t ∧ ∀ r, t r ∈ Set.Ioo 0 1}, ∏ r : Fin 0, _ = _
  rw [show {t : Fin 0 → ℝ | StrictMono t ∧ ∀ r, t r ∈ Set.Ioo 0 1} = Set.univ from
    Set.eq_univ_of_forall fun t => ⟨fun a => a.elim0, fun r => r.elim0⟩]
  simp [MeasureTheory.volume_pi]
  rw [MeasureTheory.Measure.pi_of_empty]
  simp

/-- The Chen expansion of the constant loop has no terms of positive degree. -/
theorem chenExpansion_refl_of_ne_one (b : PuncturedPlane z) {w : FreeMonoid (Fin m)}
    (hw : w ≠ 1) : chenExpansion (Path.refl b) w = 0 := by
  have hn : 0 < w.toList.length := List.length_pos_iff.2 fun h =>
    hw (FreeMonoid.toList.injective (h.trans FreeMonoid.toList_one.symm))
  unfold chenExpansion
  rw [integral_congr_ae (g := fun _ => (0 : ℂ)) (Filter.Eventually.of_forall fun t => ?_),
    integral_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp)

/-- The coefficient of `X_0` in the Chen expansion of the counterclockwise unit circle around the
puncture `0` is its winding number `1`. -/
theorem chenExpansion_unitLoop : chenExpansion unitLoop (FreeMonoid.of 0) = 1 := by
  unfold chenExpansion
  show ∫ t in {t : Fin 1 → ℝ | StrictMono t ∧ ∀ r, t r ∈ Set.Ioo 0 1}, ∏ r : Fin 1, _ = _
  have hS : {t : Fin 1 → ℝ | StrictMono t ∧ ∀ r, t r ∈ Set.Ioo 0 1} =
      Set.univ.pi fun _ => Set.Ioo 0 1 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h => h.2, fun h => ⟨fun a b hab => absurd hab (by simp [Subsingleton.elim a b]), h⟩⟩
  rw [hS, setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
    (g := fun _ => (1 : ℂ)) ?_]
  · simp [Measure.real, MeasureTheory.volume_pi_pi, Real.volume_Ioo]
  intro t ht
  simp only [Fin.prod_univ_one]
  have hs : t 0 ∈ Set.Ioo (0 : ℝ) 1 := ht 0 (Set.mem_univ _)
  have h1 : HasDerivAt (fun x : ℝ => ((2 * π * x : ℝ) : ℂ) * I) (2 * π * I) (t 0) := by
    simpa using (((hasDerivAt_id (t 0)).const_mul (2 * π)).ofReal_comp).mul_const I
  have hg := h1.cexp.const_mul (-I)
  have heq : (fun x : ℝ => ((unitLoop.extend x : PuncturedPlane _) : ℂ)) =ᶠ[nhds (t 0)]
      fun x : ℝ => -I * exp (((2 * π * x : ℝ) : ℂ) * I) := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with x hx
    rw [Path.extend_apply _ hx]
    rfl
  have hd : deriv (fun x : ℝ => ((unitLoop.extend x : PuncturedPlane _) : ℂ)) (t 0) =
      -I * (exp (((2 * π * t 0 : ℝ) : ℂ) * I) * (2 * π * I)) :=
    (hg.congr_of_eventuallyEq heq).deriv
  have hv : ((unitLoop.extend (t 0) : PuncturedPlane _) : ℂ) =
      -I * exp (((2 * π * t 0 : ℝ) : ℂ) * I) := heq.eq_of_nhds
  have hz : ∀ j : Fin 1, standardPunctures 1 j = 0 := fun j => by simp [Subsingleton.elim j 0]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [hd, hv, hz, sub_zero]
  field_simp

/-- The signed sum of resolutions, read with the opposite side convention, is the signed
sum times `(-1)^n`, `n` the number of double points. -/
theorem signedSum_not (γ : SingularPath z b)
    (δ : (γ.doublePoints → Bool) → Path b b) :
    ∑ ε : γ.doublePoints → Bool, (∏ t, if ε t then 1 else -1 : ℤ) •
        MonoidAlgebra.of ℤ (FundamentalGroup.Concat (PuncturedPlane z) b)
          (FundamentalGroup.Concat.mk (δ fun t => !ε t)) =
      (-1 : ℤ) ^ Fintype.card γ.doublePoints • ∑ ε : γ.doublePoints → Bool,
        (∏ t, if ε t then 1 else -1 : ℤ) •
          MonoidAlgebra.of ℤ (FundamentalGroup.Concat (PuncturedPlane z) b)
            (FundamentalGroup.Concat.mk (δ ε)) := by
  have hinv : Function.Involutive fun (ε : γ.doublePoints → Bool) t => !ε t :=
    fun ε => funext fun t => Bool.not_not (ε t)
  rw [Finset.smul_sum]
  refine Fintype.sum_bijective _ hinv.bijective _ _ fun ε => ?_
  rw [smul_smul]
  congr 1
  rw [← Finset.card_univ, ← Finset.prod_neg]
  refine Finset.prod_congr rfl fun t _ => ?_
  cases h : ε t <;> simp [h]

/-- The singular path filtration does not depend on which side `true` names: resolving with
`true` on the right of the velocity (the puncture on the left) spans the same submodule. -/
theorem singularPathFiltration_eq_span_not (k : ℕ) :
    singularPathFiltration z b k = Submodule.span ℤ {x | ∃ (γ : SingularPath z b)
      (δ : (γ.doublePoints → Bool) → Path b b), k ≤ γ.doublePoints.card ∧
      (∀ ε, γ.IsResolution (fun t => !ε t) (δ ε)) ∧
      x = ∑ ε, (∏ t, if ε t then 1 else -1 : ℤ) •
        MonoidAlgebra.of ℤ _ (FundamentalGroup.Concat.mk (δ ε))} := by
  have hnn : ∀ (γ : SingularPath z b)
      (x : MonoidAlgebra ℤ (FundamentalGroup.Concat (PuncturedPlane z) b)),
      x = (-1 : ℤ) ^ Fintype.card γ.doublePoints •
        ((-1 : ℤ) ^ Fintype.card γ.doublePoints • x) := fun γ x => by
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨γ, δ, hk, hδ, rfl⟩
    rw [hnn γ (∑ ε, _), ← signedSum_not]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, fun ε => δ fun t => !ε t, hk,
      fun ε => hδ _, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨γ, δ, hk, hδ, rfl⟩
    have hδ' : ∀ ε : γ.doublePoints → Bool, γ.IsResolution ε (δ fun t => !ε t) := fun ε => by
      simpa using hδ fun t => !ε t
    have e : ∑ ε : γ.doublePoints → Bool, (∏ t, if ε t then 1 else -1 : ℤ) •
        MonoidAlgebra.of ℤ (FundamentalGroup.Concat (PuncturedPlane z) b)
          (FundamentalGroup.Concat.mk (δ ε)) =
        (-1 : ℤ) ^ Fintype.card γ.doublePoints • ∑ ε : γ.doublePoints → Bool,
          (∏ t, if ε t then 1 else -1 : ℤ) •
            MonoidAlgebra.of ℤ (FundamentalGroup.Concat (PuncturedPlane z) b)
              (FundamentalGroup.Concat.mk (δ fun t => !ε t)) := by
      simpa only [Bool.not_not] using signedSum_not γ fun ε => δ fun t => !ε t
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, _, hk, hδ', rfl⟩)

/-- `fromFreeGroup` sends the word `x_j x_k` to the loop that runs `x_j` first, then `x_k`. -/
theorem fromFreeGroup_of_mul_of (j k : Fin m) :
    fromFreeGroup m (FreeGroup.of j * FreeGroup.of k) =
      FundamentalGroup.Concat.mk ((generatorLoop m j).trans (generatorLoop m k)) := by
  show FreeGroup.lift (fun k => FundamentalGroup.Concat.mk (generatorLoop m k))
    (FreeGroup.of j * FreeGroup.of k) = _
  rw [map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  rfl

/-- `|j - c|² - |-i - c|² = (j - k)² - 1/2` for the centre `c` of `generatorLoop m k`. -/
theorem generatorLoop_normSq_sub (j k : Fin m) :
    Complex.normSq (((j : ℕ) : ℂ) -
        (((k : ℕ) : ℂ) - ((((k : ℕ) : ℝ) * (k : ℕ) / 2 + 1 / 4 : ℝ) : ℂ) * I)) =
      Complex.normSq (-I - (((k : ℕ) : ℂ) - ((((k : ℕ) : ℝ) * (k : ℕ) / 2 + 1 / 4 : ℝ) : ℂ) * I)) +
        ((((j : ℕ) : ℝ) - (k : ℕ)) ^ 2 - 1 / 2) := by
  simp only [Complex.normSq_apply, sub_re, sub_im, natCast_re, natCast_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im]
  ring

/-- The degree-one Chen coefficient of `generatorLoop m k` on `X_j` is
`(2πi)⁻¹ ∮_{|z|=1} dz / (z - w)`, `w = (j - c) / (-i - c)`, `c` the centre of the circle. -/
theorem chenExpansion_generatorLoop_of_eq_circleIntegral (j k : Fin m) :
    chenExpansion (generatorLoop m k) (FreeMonoid.of j) =
      (2 * π * I)⁻¹ * ∮ z in C(0, 1), (z - (((j : ℕ) : ℂ) - (((k : ℕ) : ℂ) -
        ((((k : ℕ) : ℝ) * (k : ℕ) / 2 + 1 / 4 : ℝ) : ℂ) * I)) / (-I - (((k : ℕ) : ℂ) -
        ((((k : ℕ) : ℝ) * (k : ℕ) / 2 + 1 / 4 : ℝ) : ℂ) * I)))⁻¹ := by
  set c : ℂ := ((k : ℕ) : ℂ) - ((((k : ℕ) : ℝ) * (k : ℕ) / 2 + 1 / 4 : ℝ) : ℂ) * I with hc
  set a : ℂ := -I - c with ha
  set w : ℂ := (((j : ℕ) : ℂ) - c) / a with hw
  have hn := generatorLoop_normSq_sub j k
  rw [← hc, ← ha] at hn
  have ha0 : a ≠ 0 := by
    intro h0
    have := Complex.normSq_nonneg (((j : ℕ) : ℂ) - c)
    have h2 := generatorLoop_normSq_sub k k
    rw [← hc, ← ha, h0, map_zero, sub_self] at h2
    norm_num at h2
    linarith [Complex.normSq_nonneg (((k : ℕ) : ℂ) - c)]
  unfold chenExpansion
  show ∫ t in {t : Fin 1 → ℝ | StrictMono t ∧ ∀ r, t r ∈ Set.Ioo 0 1}, ∏ r : Fin 1, _ = _
  have hS : {t : Fin 1 → ℝ | StrictMono t ∧ ∀ r, t r ∈ Set.Ioo 0 1} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo 0 1 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.funUnique_apply]
    refine ⟨fun h => h.2 default, fun h => ⟨fun a b hab => absurd hab (by
      simp [Subsingleton.elim a b]), fun r => by rwa [Subsingleton.elim r default]⟩⟩
  have hpt : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (2 * π * I)⁻¹ * (deriv (fun s => ((generatorLoop m k).extend s : ℂ)) x /
        (((generatorLoop m k).extend x : ℂ) - standardPunctures m j)) =
      (2 * π * I)⁻¹ * (((2 * π : ℝ) : ℂ) *
        (deriv (circleMap 0 1) (2 * π * x) • (circleMap 0 1 (2 * π * x) - w)⁻¹)) := by
    intro x hx
    have hne : ((generatorLoop m k).extend x : ℂ) - standardPunctures m j ≠ 0 := fun h =>
      ((generatorLoop m k).extend x).2 ⟨j, (sub_eq_zero.1 h).symm⟩
    have h1 : HasDerivAt (fun y : ℝ => ((2 * π * y : ℝ) : ℂ) * I) (2 * π * I) x := by
      simpa using (((hasDerivAt_id x).const_mul (2 * π)).ofReal_comp).mul_const I
    have hg := (h1.cexp.const_mul a).const_add c
    have heq : (fun y : ℝ => ((generatorLoop m k).extend y : ℂ)) =ᶠ[nhds x]
        fun y : ℝ => c + a * exp (((2 * π * y : ℝ) : ℂ) * I) := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
      rw [Path.extend_apply _ hy]
      rfl
    rw [heq.eq_of_nhds] at hne
    rw [(hg.congr_of_eventuallyEq heq).deriv, heq.eq_of_nhds, deriv_circleMap]
    simp only [circleMap, ofReal_one, one_mul, zero_add, smul_eq_mul,
      standardPunctures_apply] at hne ⊢
    have he : exp (((2 * π * x : ℝ) : ℂ) * I) - w ≠ 0 := by
      rw [hw, sub_div' ha0]
      refine div_ne_zero ?_ ha0
      intro h0
      exact hne (by linear_combination h0)
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [hw] at he ⊢
    field_simp
    push_cast
    ring
  have hmeas : MeasurableSet ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo (0 : ℝ) 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurable measurableSet_Ioo
  rw [hS, setIntegral_congr_fun hmeas (g := fun t => (fun x : ℝ => (2 * π * I)⁻¹ *
      (((2 * π : ℝ) : ℂ) * (deriv (circleMap 0 1) (2 * π * x) • (circleMap 0 1 (2 * π * x) - w)⁻¹)))
      (MeasurableEquiv.funUnique (Fin 1) ℝ t)) fun t ht => by
    simp only [Fin.prod_univ_one]
    exact hpt (t 0) ht]
  refine ((volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (fun x : ℝ => (2 * π * I)⁻¹ *
      (((2 * π : ℝ) : ℂ) * (deriv (circleMap 0 1) (2 * π * x) • (circleMap 0 1 (2 * π * x) - w)⁻¹)))
    (Set.Ioo 0 1)).trans ?_
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun θ => deriv (circleMap 0 1) θ •
      (circleMap 0 1 θ - w)⁻¹) (mul_ne_zero two_ne_zero Real.pi_ne_zero), mul_zero, mul_one]
  have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [circleIntegral, Complex.real_smul, ofReal_inv, mul_assoc, ← mul_assoc (((2 * π : ℝ) : ℂ)),
    mul_inv_cancel₀ h2π, one_mul]

/-- The winding number of `x_k` (the counterclockwise `generatorLoop m k`) about the puncture `j`,
read as the coefficient of the one-letter word `X_j` in its Chen expansion, is `1` for `j = k`
and `0` for `j ≠ k`: the Chen expansion sends `x_k` to `1 + X_k + ⋯`. -/
theorem chenExpansion_generatorLoop_letter (j k : Fin m) :
    chenExpansion (generatorLoop m k) (FreeMonoid.of j) = if j = k then 1 else 0 := by
  rw [chenExpansion_generatorLoop_of_eq_circleIntegral]
  set c : ℂ := ((k : ℕ) : ℂ) - ((((k : ℕ) : ℝ) * (k : ℕ) / 2 + 1 / 4 : ℝ) : ℂ) * I with hc
  set w : ℂ := (((j : ℕ) : ℂ) - c) / (-I - c) with hw
  have hn := generatorLoop_normSq_sub j k
  have hkk := generatorLoop_normSq_sub k k
  rw [← hc] at hn hkk
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub] at hkk
  have ha : 0 < Complex.normSq (-I - c) := by
    linarith [Complex.normSq_nonneg (((k : ℕ) : ℂ) - c)]
  have hwn : Complex.normSq w = Complex.normSq (((j : ℕ) : ℂ) - c) / Complex.normSq (-I - c) := by
    rw [hw, Complex.normSq_div]
  have hπI : (2 * π * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  split_ifs with hjk
  · subst hjk
    have hlt : ‖w‖ < 1 := by
      rw [← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hwn, div_lt_one ha]
      linarith
    rw [circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hlt), inv_mul_cancel₀ hπI]
  · have h1 : (1 : ℝ) ≤ (((j : ℕ) : ℝ) - (k : ℕ)) ^ 2 := by
      have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hjk (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
        nlinarith
      · have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        nlinarith
    have hgt : 1 < ‖w‖ := by
      rw [← one_lt_sq_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hwn, one_lt_div ha]
      linarith
    have hz : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z - w ≠ 0 := fun z hz h => by
      rw [mem_closedBall_zero_iff] at hz
      rw [sub_eq_zero.1 h] at hz
      linarith
    rw [circleIntegral_eq_zero_of_differentiable_on_off_countable (f := fun z : ℂ => (z - w)⁻¹)
      zero_le_one Set.countable_empty
      (ContinuousOn.inv₀ (f := fun z : ℂ => z - w) (continuousOn_id.sub continuousOn_const) hz)
      fun z hz' =>
        (differentiableAt_id.sub_const w).inv (hz z (Metric.ball_subset_closedBall hz'.1)),
      mul_zero]

/-- An iterated integral over increasing times of a product read along a list is the
integral over decreasing times of the product read along the reversed list. -/
theorem setIntegral_strictMono_eq_strictAnti {α : Type*} (L : List α) (F : α → ℝ → ℂ) :
    ∫ t in {t : Fin L.length → ℝ | StrictMono t ∧ ∀ r, t r ∈ Set.Ioo 0 1},
      ∏ r, F (L.get r) (t r) =
    ∫ t in {t : Fin L.reverse.length → ℝ | StrictAnti t ∧ ∀ r, t r ∈ Set.Ioo 0 1},
      ∏ r, F (L.reverse.get r) (t r) := by
  set e : Fin L.reverse.length ≃ Fin L.length := (finCongr List.length_reverse).trans Fin.revPerm
  set Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin L.length => ℝ) e
  have hΦ : ∀ s r, Φ s r = s (e.symm r) := fun s r => by
    conv_lhs => rw [← e.apply_symm_apply r]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e s (e.symm r)
  have he : ∀ a b, e a < e b ↔ b < a := fun a b => by
    simp only [e, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev, finCongr_apply,
      Fin.cast_lt_cast]
  have hS : Φ ⁻¹' {t : Fin L.length → ℝ | StrictMono t ∧ ∀ r, t r ∈ Set.Ioo 0 1} =
      {t : Fin L.reverse.length → ℝ | StrictAnti t ∧ ∀ r, t r ∈ Set.Ioo 0 1} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hΦ]
    refine and_congr ⟨fun h a b hab => ?_, fun h a b hab => ?_⟩
      ⟨fun h r => by simpa using h (e r), fun h r => h _⟩
    · simpa [hΦ] using h ((he b a).2 hab)
    · rw [hΦ, hΦ]
      exact h ((he (e.symm a) (e.symm b)).1 (by simpa using hab))
  have hget : ∀ r, L.reverse.get r = L.get (e r) := fun r => by
    simp only [List.get_eq_getElem, List.getElem_reverse, e, Equiv.trans_apply, finCongr_apply,
      Fin.revPerm_apply, Fin.val_rev, Fin.val_cast]
    congr 1
    omega
  have hint : ∀ s : Fin L.reverse.length → ℝ,
      ∏ r, F (L.reverse.get r) (s r) = ∏ r, F (L.get r) (Φ s r) := fun s =>
    Fintype.prod_equiv e _ _ fun r => by
      rw [hget, MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e s r]
  simp_rw [hint, ← hS]
  exact ((volume_measurePreserving_piCongrLeft (fun _ : Fin L.length => ℝ)
    e).setIntegral_preimage_emb Φ.measurableEmbedding (fun t => ∏ r, F (L.get r) (t r)) _).symm

/-- The Chen coefficient on `w` in p. 357's reading: the integral over decreasing times
`0 < t_k < ⋯ < t_1 < 1` of the product read along `w.reverse`, the latest time leftmost. -/
theorem chenExpansion_eq_integral_strictAnti (γ : Path b b) (w : FreeMonoid (Fin m)) :
    chenExpansion γ w =
      ∫ t in {t : Fin w.reverse.toList.length → ℝ | StrictAnti t ∧ ∀ r, t r ∈ Set.Ioo 0 1},
        ∏ r, (2 * π * I)⁻¹ * (deriv (fun s => (γ.extend s : ℂ)) (t r) /
          ((γ.extend (t r) : ℂ) - z (w.reverse.toList.get r))) :=
  setIntegral_strictMono_eq_strictAnti w.toList fun a x =>
    (2 * π * I)⁻¹ * (deriv (fun s => (γ.extend s : ℂ)) x / ((γ.extend x : ℂ) - z a))

end PuncturedPlane

namespace FreeGroup

/-- The unit is `n`-trivial for every `n`. -/
theorem isVassilievTrivial_one (n : ℕ) : IsVassilievTrivial (m := m) n 1 := by
  intro A _ f _
  rw [_root_.map_one, _root_.map_one]

/-- `g` is `n`-trivial exactly when `g - 1` lies in the `(n+1)`st singular path filtration term:
the quotient by that term is the universal invariant of order `n`, and it lives in `Type`. -/
theorem isVassilievTrivial_iff (n : ℕ) (g : FreeGroup (Fin m)) :
    IsVassilievTrivial n g ↔ MonoidAlgebra.of ℤ _ (fromFreeGroup m g) - 1 ∈
      singularPathFiltration (standardPunctures m) (basepoint m) (n + 1) := by
  constructor
  · intro h
    set N := singularPathFiltration (standardPunctures m) (basepoint m) (n + 1)
    have := h (_ ⧸ N) N.mkQ.toAddMonoidHom fun x hx => (Submodule.Quotient.mk_eq_zero N).2 hx
    rw [← sub_eq_zero, ← map_sub] at this
    exact (Submodule.Quotient.mk_eq_zero N).1 this
  · intro h A _ f hf
    rw [← sub_eq_zero, ← map_sub]
    exact hf _ h

/-- An `(n+1)`-trivial element is `n`-trivial. -/
theorem IsVassilievTrivial.of_succ {n : ℕ} {g : FreeGroup (Fin m)}
    (h : IsVassilievTrivial (n + 1) g) : IsVassilievTrivial n g := by
  intro A _ f hf
  exact h A f hf.succ

end FreeGroup

end
