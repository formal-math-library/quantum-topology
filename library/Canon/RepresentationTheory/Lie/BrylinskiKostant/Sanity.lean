import Canon.RepresentationTheory.Lie.BrylinskiKostant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Instances.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section

open LieModule MeasureTheory RootPairing TopologicalSpace
open scoped ENNReal

namespace BrylinskiKostantSanity

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The raising operator `E = e₁₂`, `E (x, y) = (y, 0)`. -/
def raise : Module.End ℚ (Fin 2 → ℚ) where
  toFun v := ![v 1, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- `h = diag(1, -1)`. -/
def cartanH : Module.End ℚ (Fin 2 → ℚ) where
  toFun v := ![v 0, -v 1]
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- The torus `ℚ h` of `𝔤𝔩₂(ℚ)`. -/
def torus : LieSubalgebra ℚ (Module.End ℚ (Fin 2 → ℚ)) where
  carrier := {x | ∃ c : ℚ, x = c • cartanH}
  add_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, (add_smul c d cartanH).symm⟩
  zero_mem' := ⟨0, (zero_smul ℚ cartanH).symm⟩
  smul_mem' := by
    rintro a _ ⟨c, rfl⟩
    exact ⟨a * c, smul_smul a c cartanH⟩
  lie_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨0, by rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm d c, sub_self,
      zero_smul]⟩

/-- The weight `ϖ` of `torus`, `c h ↦ c`, read off as `x ↦ (x e₀)₀`. -/
def weightOne (x : torus) : ℚ := (x : Module.End ℚ (Fin 2 → ℚ)) ![1, 0] 0

/-- The highest weight vector `e₀` of the standard representation of `sl₂` lies in the
bottom piece `N_0 V(ϖ) = V(ϖ) ∩ ker E` (Zhu, Theorem 5.6.7: `a^ϖ_ϖ(x) = 1 = x^0`).
Catalogue: rt-con-brylinski-kostant-filtration,
rt-con-filtration-weight-space-powers-principal-nilpotent. -/
theorem highestWeight_mem_brylinskiKostantWeightFiltration_zero :
    ![1, 0] ∈ brylinskiKostantWeightFiltration ℚ (Module.End ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ)
      torus weightOne raise 0 := by
  rw [mem_brylinskiKostantWeightFiltration, LieSubmodule.mem_toSubmodule, mem_weightSpace,
    mem_brylinskiKostantFiltration]
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := x.2
    rw [LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply, weightOne, hc]
    ext i; fin_cases i <;> simp [cartanH]
  · rw [zero_add, pow_one, toEnd_apply_apply, Module.End.lie_apply]
    ext i; fin_cases i <;> simp [raise]

/-- Index convention: `e₁ ∉ N_0 = ker E` but `e₁ ∈ N_1 = ker E²` (the filtration is
`N_i = ker N^{i+1}`, starting at `i = 0`).
Catalogue: rt-con-brylinski-kostant-filtration. -/
theorem lowestWeight_brylinskiKostantFiltration :
    ![0, 1] ∉ brylinskiKostantFiltration ℚ (Module.End ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ) raise 0 ∧
      ![0, 1] ∈ brylinskiKostantFiltration ℚ (Module.End ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ) raise 1 := by
  rw [mem_brylinskiKostantFiltration, mem_brylinskiKostantFiltration]
  refine ⟨fun h => ?_, ?_⟩
  · rw [zero_add, pow_one, toEnd_apply_apply, Module.End.lie_apply] at h
    have h0 := congrFun h 0
    simp [raise] at h0
  · rw [pow_two, Module.End.mul_apply, toEnd_apply_apply, toEnd_apply_apply,
      Module.End.lie_apply, Module.End.lie_apply]
    ext i; fin_cases i <;> simp [raise]

/-- Degenerate case `N = 0`: every piece, including `N_0`, is the whole module.
Catalogue: rt-con-brylinski-kostant-filtration. -/
theorem brylinskiKostantFiltration_zero (i : ℕ) :
    brylinskiKostantFiltration ℚ (Module.End ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ) 0 i = ⊤ := by
  refine eq_top_iff.2 fun m _ => ?_
  rw [mem_brylinskiKostantFiltration, map_zero, zero_pow (Nat.succ_ne_zero i),
    LinearMap.zero_apply]

/-- Non-instance: `e₁ ∈ N_1 V` but `e₁ ∉ N_1 V(ϖ)`, since `e₁` has weight `-ϖ ≠ ϖ`; the
weight-space filtration is cut down to `V(λ)`.
Catalogue: rt-con-filtration-weight-space-powers-principal-nilpotent. -/
theorem lowestWeight_not_mem_brylinskiKostantWeightFiltration :
    ![0, 1] ∈ brylinskiKostantFiltration ℚ (Module.End ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ) raise 1 ∧
      ![0, 1] ∉ brylinskiKostantWeightFiltration ℚ (Module.End ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ)
        torus weightOne raise 1 := by
  refine ⟨lowestWeight_brylinskiKostantFiltration.2, fun h => ?_⟩
  have hw := ((mem_brylinskiKostantWeightFiltration _ _ _ _ _).1 h).1
  rw [LieSubmodule.mem_toSubmodule, mem_weightSpace] at hw
  have h1 := hw ⟨cartanH, 1, (one_smul ℚ cartanH).symm⟩
  rw [LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply] at h1
  have h2 := congrFun h1 1
  norm_num [cartanH, weightOne] at h2

/-- Agreement with Mathlib: `N_i M = ker N^{i+1}` is the generalised `0`-eigenspace of
`toEnd N` of exponent `i + 1`.
Catalogue: rt-con-brylinski-kostant-filtration. -/
theorem brylinskiKostantFiltration_eq_genEigenspace {K L M : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (N : L) (i : ℕ) :
    brylinskiKostantFiltration K L M N i = (toEnd K L M N).genEigenspace 0 (i + 1 : ℕ) :=
  (Module.End.genEigenspace_zero_nat _ _).symm

/-- `ℚ` with `γ ∈ ℚˣ` acting by `γ^j`, the degree-`j` piece `ℚ x^j` of `ℚ[x]`. -/
def powRep (j : ℕ) : Representation ℚ ℚˣ ℚ where
  toFun g := ((g : ℚ) ^ j) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_pow, mul_comm]

/-- The graded pieces of `ℚ[x] = Sym(ℚ_χ)`, `χ(γ) = γ`. -/
abbrev symPieces (j : ℕ) : FDRep ℚ ℚˣ := FDRep.of (powRep j)

/-- `Tr(γ, ℚ x^j) = γ^j`. -/
lemma symPieces_character (j : ℕ) (γ : ℚˣ) : (symPieces j).character γ = (γ : ℚ) ^ j := by
  show LinearMap.trace ℚ ℚ (((γ : ℚ) ^ j) • LinearMap.id) = _
  simp

/-- Test, FGKV (6.22) in rank one: `Ch(γ, Sym ℚ_χ) = (1 − q⁻¹ γ)⁻¹`, i.e.
`(1 − γ t) · Ch(γ, ℚ[x]) = 1` with `t = q⁻¹`.
Catalogue: rt-not-graded-character. -/
theorem gradedCharacter_sym (γ : ℚˣ) :
    (1 - PowerSeries.C (γ : ℚ) * PowerSeries.X) * FDRep.gradedCharacter symPieces γ = 1 := by
  have hc : FDRep.gradedCharacter symPieces γ = PowerSeries.mk fun j => (γ : ℚ) ^ j := by
    ext j
    rw [FDRep.gradedCharacter, PowerSeries.coeff_mk, PowerSeries.coeff_mk, symPieces_character]
  rw [hc]
  ext n
  rcases n with _ | n
  · simp [sub_mul, mul_assoc]
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, if_neg n.succ_ne_zero, pow_succ, mul_comm, sub_self]

/-- Degenerate case `γ = 1`: the graded character is the Hilbert series `Σ dim V_j t^j`.
Catalogue: rt-not-graded-character. -/
theorem gradedCharacter_one {G : Type} [Monoid G] (V : ℕ → FDRep ℚ G) :
    FDRep.gradedCharacter V 1 = PowerSeries.mk fun j => (Module.finrank ℚ (V j) : ℚ) := by
  ext j
  rw [FDRep.gradedCharacter, PowerSeries.coeff_mk, PowerSeries.coeff_mk, FDRep.char_one]

/-- `ℤˣ = {1, -1}`. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- `-1 ≠ 1` in `ℤˣ`. -/
lemma units_neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by decide

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
lemma isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The root datum of the rank-one torus: `M = N = ℤ`, no roots. -/
def torusPairing : RootPairing Empty ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of `torusPairing`. -/
def torusBase : torusPairing.Base where
  support := ∅
  linearIndepOn_root := by rw [Finset.coe_empty]; exact linearIndepOn_empty ℤ _
  linearIndepOn_coroot := by rw [Finset.coe_empty]; exact linearIndepOn_empty ℤ _
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- `u ↦ c u`, `ℤˣ ↪ ℤ`, for `c ≠ 0`. -/
def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

/-- `unitsScale_apply` for the `SL₂` root datum. -/
@[simp] lemma unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

/-- The root datum of `SL₂`: `X = Y = ℤ`, roots `±2`, coroots `±1`, indexed by `ℤˣ`. -/
def sl2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp only [unitsScale_apply,
      Units.val_one, mul_one, LinearMap.mul_apply_apply, Units.val_neg, Int.reduceNeg, mul_neg,
      map_neg, LinearMap.neg_apply, neg_neg]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceMul, Int.reduceSub, Equiv.neg_apply, Units.val_neg,
        Int.reduceNeg, mul_neg, map_neg, LinearMap.neg_apply, neg_mul, sub_neg_eq_add,
        Int.reduceAdd, neg_neg]
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceSub, Equiv.neg_apply, Units.val_neg, Int.reduceNeg, mul_neg,
        sub_neg_eq_add, Int.reduceAdd, neg_neg, map_neg, LinearMap.neg_apply]

/-- `sl2_root` for the `SL₂` root datum. -/
lemma sl2_root (u : ℤˣ) : sl2.root u = 2 * u := by simp only [sl2, unitsScale_apply]

/-- `⟨x, α̌_u⟩ = x u`. -/
lemma sl2_coroot' (u : ℤˣ) (x : ℤ) : sl2.coroot' u x = x * u := by simp only [sl2,
    LinearMap.flip_apply, unitsScale_apply, one_mul, LinearMap.mul_apply_apply]

/-- The base `{α}`, `α = 2`, of `sl2`. -/
def sl2Base : sl2.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true])
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, one_ne_zero, not_false_eq_true])
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)

/-- The simple root is positive. -/
lemma sl2Base_isPos_one : sl2Base.IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

/-- Its negative is not. -/
lemma sl2Base_not_isPos_neg_one : ¬ sl2Base.IsPos (-1) := by
  rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base) (f := fun _ => -1) ?_] <;>
    simp only [sl2, sl2Base, Int.reduceNeg, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_singleton, Int.nsmul_eq_mul, Nat.cast_one, mul_one, Int.neg_pos, Int.reduceLT,
        not_false_eq_true, unitsScale_apply, Units.val_neg, Units.val_one, mul_neg,
        Int.zsmul_eq_mul, neg_mul, one_mul, Finset.sum_singleton]

/-- The positive roots of `sl2Base` are `{α}`. -/
lemma sl2Base_filter_isPos {d : DecidablePred sl2Base.IsPos} :
    @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
  ext u
  rw [Finset.mem_filter, Finset.mem_singleton]
  rcases units_int_cases u with rfl | rfl
  · exact iff_of_true ⟨Finset.mem_univ _, sl2Base_isPos_one⟩ rfl
  · exact iff_of_false (fun h => sl2Base_not_isPos_neg_one h.2) units_neg_one_ne_one

/-- The reflection `s = s_α` in the Weyl group. -/
def sl2S : sl2.weylGroup := weylGroup.ofIdx sl2 1

/-- The pairing `ℤ × ℤ → ℤ` of `sl2` is multiplication. -/
lemma sl2_toLinearMap_apply (x y : ℤ) : sl2.toLinearMap x y = x * y := rfl

/-- `α̌_u = u`. -/
lemma sl2_coroot_apply (u : ℤˣ) : sl2.coroot u = u := by
  show 1 * (u : ℤ) = u
  rw [one_mul]

/-- `⟨α_u, y⟩ = 2 u y`. -/
lemma sl2_root'_apply (u : ℤˣ) (y : ℤ) : sl2.root' u y = 2 * u * y := rfl

/-- `s_{-α} = s_α` as automorphisms. -/
lemma sl2_reflection_neg_one : Equiv.reflection sl2 (-1) = Equiv.reflection sl2 1 := by
  refine RootPairing.Equiv.ext ?_ ?_ ?_
  · exact LinearMap.ext fun x => by
      simp [← Equiv.weightEquiv_apply, reflection_apply, sl2_toLinearMap_apply, sl2_coroot_apply,
        sl2_root]
  · exact LinearMap.ext fun y => by
      simp [← Equiv.coweightEquiv_apply, coreflection_apply, sl2_root'_apply,
        sl2_coroot_apply]
  · exact _root_.Equiv.ext fun j => rfl

/-- `W = {1, s}`. -/
lemma sl2_weylGroup_cases (w : sl2.weylGroup) : w = 1 ∨ w = sl2S := by
  obtain ⟨g, hg⟩ := w
  have key : g = 1 ∨ g = Equiv.reflection sl2 1 := by
    refine weylGroup.induction (P := sl2)
      (pred := fun g _ => g = 1 ∨ g = Equiv.reflection sl2 1) ?_ ?_ ?_ hg
    · intro i
      rcases units_int_cases i with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inr sl2_reflection_neg_one
    · exact Or.inl rfl
    · intro x y _ _ hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Or.inl (one_mul 1)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · exact Or.inl (mul_eq_one_iff_inv_eq.mpr (Equiv.reflection_inv sl2 1))
  rcases key with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `s x = -x`. -/
lemma sl2S_smul (x : ℤ) : ((sl2S : sl2.weylGroup) : sl2.Aut) • x = -x := by
  show Equiv.reflection sl2 1 • x = -x
  rw [Equiv.reflection_smul, reflection_apply, sl2_coroot', sl2_root]
  simp only [Units.val_one, mul_one, smul_eq_mul]
  ring

/-- `s ≠ 1`. -/
lemma sl2S_ne_one : sl2S ≠ 1 := by
  intro h
  have h1 := congrArg (fun w : sl2.weylGroup => (w : sl2.Aut) • (1 : ℤ)) h
  simp only [sl2S_smul, OneMemClass.coe_one, one_smul] at h1
  omega

/-- `|W(SL₂)| = 2`. -/
lemma sl2_card_weylGroup : Nat.card sl2.weylGroup = 2 :=
  Nat.card_eq_two_iff.2 ⟨1, sl2S, sl2S_ne_one.symm, by
    ext w; rcases sl2_weylGroup_cases w with rfl | rfl <;> simp⟩

/-- The Borel σ-algebra on `Hom(ℤ, U(1))`. -/
instance : MeasurableSpace (PontryaginDual (Multiplicative ℤ)) := borel _

/-- It is Borel. -/
instance : BorelSpace (PontryaginDual (Multiplicative ℤ)) := ⟨rfl⟩

/-- The Haar measure normalised on `⊤` is a probability measure. -/
instance : IsProbabilityMeasure
    (Measure.haarMeasure (⊤ : PositiveCompacts (PontryaginDual (Multiplicative ℤ)))) := by
  constructor
  have h := Measure.haarMeasure_self
    (K₀ := (⊤ : PositiveCompacts (PontryaginDual (Multiplicative ℤ))))
  rwa [PositiveCompacts.coe_top] at h

/-- `t ↦ t(m)` is continuous on `Hom(ℤ, U(1))`. -/
lemma continuous_eval_ofAdd (m : ℤ) :
    Continuous fun t : PontryaginDual (Multiplicative ℤ) => (t (Multiplicative.ofAdd m) : ℂ) :=
  continuous_subtype_val.comp
    (continuous_eval_const (F := Multiplicative ℤ →ₜ* Circle) (Multiplicative.ofAdd m))

/-- `∫ |1 − zⁿ|² dz = 2` for `n ≠ 0` and the Haar probability measure `dz` on
`Hom(ℤ, U(1))` (`z = e^ϖ`): `|1 − w|² = 2 − 2 Re w` on the circle, and `∫ zⁿ dz = 0` by
invariance under a translation with `s(ϖ) = e^{iπ/n}`. -/
lemma lintegral_norm_one_sub_zpow (n : ℤ) (hn : n ≠ 0) :
    ∫⁻ t, ‖(1 : ℂ) - (t (Multiplicative.ofAdd n) : ℂ)‖ₑ ^ 2
      ∂(Measure.haarMeasure (⊤ : PositiveCompacts (PontryaginDual (Multiplicative ℤ)))) = 2 := by
  set μ := Measure.haarMeasure (⊤ : PositiveCompacts (PontryaginDual (Multiplicative ℤ)))
  set χ : PontryaginDual (Multiplicative ℤ) → ℂ := fun t => (t (Multiplicative.ofAdd n) : ℂ)
    with hχ
  have hχint : Integrable χ μ := Integrable.of_bound (continuous_eval_ofAdd n).aestronglyMeasurable
    1 (ae_of_all _ fun t => (Circle.norm_coe _).le)
  let s0 : Multiplicative ℤ →ₜ* Circle :=
    ⟨zpowersHom Circle (Circle.exp (Real.pi / n)), continuous_of_discreteTopology⟩
  let s : PontryaginDual (Multiplicative ℤ) := s0
  have hs : χ s = -1 := by
    show ((zpowersHom Circle (Circle.exp (Real.pi / n)) (Multiplicative.ofAdd n) : Circle) :
      ℂ) = -1
    rw [zpowersHom_apply, toAdd_ofAdd, ← Circle.exp_zsmul, zsmul_eq_mul,
      mul_div_cancel₀ _ (Int.cast_ne_zero.2 hn), Circle.coe_exp, Complex.exp_pi_mul_I]
  have hmul : ∀ t, χ (s * t) = χ s * χ t := fun t =>
    Circle.coe_mul (s (Multiplicative.ofAdd n)) (t (Multiplicative.ofAdd n))
  have hzero : ∫ t, χ t ∂μ = 0 := by
    have h := integral_mul_left_eq_self (μ := μ) χ s
    simp_rw [hmul, integral_const_mul, hs] at h
    linear_combination -h / 2
  have hreint : Integrable (fun t => (χ t).re) μ := hχint.re
  have hre : ∫ t, (χ t).re ∂μ = 0 := by
    have h := integral_re hχint
    simp only [RCLike.re_to_complex] at h
    rw [h, hzero, Complex.zero_re]
  have hpt : ∀ t, ‖(1 : ℂ) - χ t‖ₑ ^ 2 = ENNReal.ofReal (2 - 2 * (χ t).re) := fun t => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.sq_norm, Complex.normSq_sub]
    simp only [map_one, one_mul, Complex.conj_re, hχ, Circle.normSq_coe]
    ring_nf
  have hint : Integrable (fun t => 2 - 2 * (χ t).re) μ :=
    (integrable_const 2).sub (hreint.const_mul 2)
  have hnn : 0 ≤ᵐ[μ] fun t => 2 - 2 * (χ t).re := ae_of_all _ fun t => by
    have := (Complex.re_le_norm (χ t)).trans (Circle.norm_coe _).le
    simp only [Pi.zero_apply]
    linarith
  show ∫⁻ t, ‖(1 : ℂ) - χ t‖ₑ ^ 2 ∂μ = 2
  rw [lintegral_congr hpt, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_sub (integrable_const 2) (hreint.const_mul 2), integral_const_mul, hre]
  simp

/-- `∫ |1 − z²|² dz = 2` for the Haar probability measure `dz` on `Hom(ℤ, U(1))`
(`z = e^ϖ`). -/
lemma lintegral_norm_one_sub_sq :
    ∫⁻ t, ‖(1 : ℂ) - (t (Multiplicative.ofAdd (2 : ℤ)) : ℂ)‖ₑ ^ 2
      ∂(Measure.haarMeasure (⊤ : PositiveCompacts (PontryaginDual (Multiplicative ℤ)))) = 2 :=
  lintegral_norm_one_sub_zpow 2 two_ne_zero

/-- `|1 − z²|² |z + z⁻¹|² = |1 − z⁴|²` for `z = t(ϖ)` on the circle, since
`(1 − z²)(z + z⁻¹) = z⁻¹ (1 − z⁴)`. -/
lemma norm_one_sub_sq_mul_norm_add_inv (t : PontryaginDual (Multiplicative ℤ)) :
    ‖(1 : ℂ) - (t (Multiplicative.ofAdd (2 : ℤ)) : ℂ)‖ₑ ^ 2 *
        ‖(t (Multiplicative.ofAdd (1 : ℤ)) : ℂ) + t (Multiplicative.ofAdd (-1 : ℤ))‖ₑ ^ 2 =
      ‖(1 : ℂ) - (t (Multiplicative.ofAdd (4 : ℤ)) : ℂ)‖ₑ ^ 2 := by
  have hz : ∀ m : ℤ, (t (Multiplicative.ofAdd m) : ℂ) = (t (Multiplicative.ofAdd 1) : ℂ) ^ m :=
    fun m => by
      rw [← Circle.coe_zpow, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  set w := (t (Multiplicative.ofAdd (1 : ℤ)) : ℂ)
  have hw : w ≠ 0 := Circle.coe_ne_zero _
  have hw1 : ‖w‖ₑ = 1 := by rw [← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one]
  rw [hz 2, hz (-1), hz 4, ← mul_pow, ← enorm_mul]
  have : (1 - w ^ (2 : ℤ)) * (w + w ^ (-1 : ℤ)) = w⁻¹ * (1 - w ^ (4 : ℤ)) := by
    field_simp
    ring
  rw [this, enorm_mul, enorm_inv hw, hw1, inv_one, one_mul]

/-- Degenerate case, a torus (no roots, `W = 1`): `μ̃` is the Haar probability measure, of total
mass `1 = ∫ |Tr(γ, V(0))|² dμ̃`.
Catalogue: rt-con-measure-d-orthogonalizing-characters-irreducibles. -/
theorem weylIntegrationMeasure_torus_univ : torusBase.weylIntegrationMeasure Set.univ = 1 := by
  have hW : torusPairing.weylGroup = ⊥ := by
    rw [RootPairing.weylGroup, Set.range_eq_empty, Subgroup.closure_empty]
  have hcard : Nat.card torusPairing.weylGroup = 1 := by rw [hW, Subgroup.card_bot]
  rw [Base.weylIntegrationMeasure, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    hcard]
  simp [Finset.univ_eq_empty]

/-- Test, FGKV (6.7) for `SL₂` at `λ = ν = 0`: `∫ Tr(γ, V(0)) Tr(γ, V(0)) dμ̃ = μ̃(^LT^u) = 1`;
here `|W| = 2` and `∫ |1 − z²|² dz = 2`.
Catalogue: rt-con-measure-d-orthogonalizing-characters-irreducibles. -/
theorem weylIntegrationMeasure_sl2_univ : sl2Base.weylIntegrationMeasure Set.univ = 1 := by
  rw [Base.weylIntegrationMeasure, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, sl2_card_weylGroup, sl2Base_filter_isPos]
  simp only [Finset.prod_singleton, sl2_root, Units.val_one, mul_one]
  rw [lintegral_norm_one_sub_sq, smul_eq_mul, Nat.cast_ofNat,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Test, FGKV (6.7) for `SL₂` at the nonzero weight `λ = ν = ϖ`:
`∫ Tr(γ, V(ϖ)) conj Tr(γ, V(ϖ)) dμ̃ = ∫ |z + z⁻¹|² dμ̃ = 1`, with `Tr(γ, V(ϖ)) = z + z⁻¹`,
`z = e^ϖ(γ)`. The density matters: `|1 − z²|² |z + z⁻¹|² = |1 − z⁴|²`, of Haar integral `2`,
halved by `|W|⁻¹`; the Haar probability measure alone gives `∫ |z + z⁻¹|² dz = 2`.
Catalogue: rt-con-measure-d-orthogonalizing-characters-irreducibles. -/
theorem lintegral_norm_sq_character_weylIntegrationMeasure_sl2 :
    ∫⁻ t, ‖(t (Multiplicative.ofAdd (1 : ℤ)) : ℂ) + t (Multiplicative.ofAdd (-1 : ℤ))‖ₑ ^ 2
      ∂sl2Base.weylIntegrationMeasure = 1 := by
  rw [Base.weylIntegrationMeasure, lintegral_smul_measure, sl2_card_weylGroup,
    sl2Base_filter_isPos]
  simp only [Finset.prod_singleton, sl2_root, Units.val_one, mul_one]
  have hf : Measurable fun t : PontryaginDual (Multiplicative ℤ) =>
      ‖(1 : ℂ) - (t (Multiplicative.ofAdd (2 : ℤ)) : ℂ)‖ₑ ^ 2 :=
    (continuous_const.sub (continuous_eval_ofAdd 2)).enorm.measurable.pow_const 2
  have hg : Measurable fun t : PontryaginDual (Multiplicative ℤ) =>
      ‖(t (Multiplicative.ofAdd (1 : ℤ)) : ℂ) + t (Multiplicative.ofAdd (-1 : ℤ))‖ₑ ^ 2 :=
    ((continuous_eval_ofAdd 1).add (continuous_eval_ofAdd (-1))).enorm.measurable.pow_const 2
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hg]
  simp only [Pi.mul_apply, norm_one_sub_sq_mul_norm_add_inv]
  rw [lintegral_norm_one_sub_zpow 4 (by norm_num), smul_eq_mul, Nat.cast_ofNat,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

end BrylinskiKostantSanity
