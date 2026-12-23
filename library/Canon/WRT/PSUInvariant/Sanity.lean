/-
Tests for the quantum PSU(n) invariant.
-/
import Canon.WRT.PSUInvariant
import Canon.Bordism.Basic
import Canon.Lemmas.Kirby.SurgeryClosed
import Canon.Lemmas.QuantumInvariant.ColourModule
import Canon.Lemmas.QuantumInvariant.TrivialColour
import Canon.QuantumInvariant.ClosureSurgery.Sanity
import Canon.QuantumInvariant.WRT.Level.Sanity
import Canon.Lemmas.RootSystem.QuantumRatio
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Tests for `IsPSUValue` and its lattice of colours

* The lattice is that of the even weights for `n = 2` and that of the weights with
  `x₀ + 2 x₁ ≡ 0 (mod 3)` for `n = 3`; it contains the roots and is proper.
* At `r = 3` the sphere has the value `1` and `S¹ × S²` has the value `1` of `SO(3)`, where
  `SU(2)` has `2`; at `n = 3`, `r = 4` the sphere has the value `1`.
* The variable is `exp (2 π i / r)`: at `r = 5` a manifold given by surgery on the unknot with
  framing `3` has the value `-q - q²`, which is not real.
* No value for `r = 4`, `n = 2` (not prime to `n`), for `r ≤ n`, for `n < 2`, on the empty
  manifold; values pass along oriented diffeomorphisms.
-/

namespace WRT.PSUInvariantSanity

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue CartanDatum
open _root_.WRT.Lie (ratParam quantumDim_typeA_one laurentEval_ratParam_zpow)

/-- For `n = 2` the colours are the even weights, the representations of odd dimension. -/
theorem rootWeights_two :
    IsPSUValue.rootWeights 2 = AddSubgroup.zmultiples (fun _ : Fin 1 => (2 : ℤ)) := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact Lie.toWeight_mem_evenWeights i
  · rw [AddSubgroup.zmultiples_le]
    refine AddSubgroup.subset_closure ⟨(0 : Fin 1), funext fun j => ?_⟩
    change (typeA 1).toWeight (Pi.single (0 : Fin 1) 1) j = 2
    rw [Subsingleton.elim (α := Fin 1) j 0, toWeight_eq_mulVec]
    simp [typeA, ofSymm, CartanMatrix.A]

/-- For `n = 3` the colours are the weights with `x₀ + 2 x₁` divisible by `3`. -/
theorem mem_rootWeights_three (x : Fin 2 → ℤ) :
    x ∈ IsPSUValue.rootWeights 3 ↔ (3 : ℤ) ∣ x 0 + 2 * x 1 := by
  have h : ∀ β : Fin 2 → ℤ, (typeA 2).toWeight β = ![2 * β 0 - β 1, -β 0 + 2 * β 1] := by
    intro β
    rw [toWeight_eq_mulVec]
    funext j
    fin_cases j <;> simp [typeA, ofSymm, CartanMatrix.A, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      change Fin 2 at i
      change (3 : ℤ) ∣ (typeA 2).toWeight (Pi.single i 1) 0 +
        2 * (typeA 2).toWeight (Pi.single i 1) 1
      rw [h]
      fin_cases i <;> simp
    | zero => simp
    | add y z _ _ hy hz =>
      have := dvd_add hy hz
      simpa [mul_add, add_add_add_comm] using this
    | neg y _ hy =>
      have := hy.neg_right
      simpa [add_comm] using this
  · rintro ⟨m, hm⟩
    have hy : x = (2 * m - x 1) • (typeA 2).toWeight (Pi.single 0 1) +
        m • (typeA 2).toWeight (Pi.single 1 1) := by
      rw [h, h]
      funext j
      fin_cases j <;> simp <;> omega
    rw [hy]
    have hmem : ∀ i : Fin 2, (typeA 2).toWeight (Pi.single i 1) ∈ IsPSUValue.rootWeights 3 :=
      fun i => AddSubgroup.subset_closure ⟨i, rfl⟩
    exact add_mem (zsmul_mem (hmem 0) _) (zsmul_mem (hmem 1) _)

/-- The fundamental weight of `sl₂` is no colour of `PSU(2)`. -/
theorem one_notMem_rootWeights_two : (fun _ => 1 : Fin 1 → ℤ) ∉ IsPSUValue.rootWeights 2 := by
  rw [rootWeights_two]
  intro h
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  have := congrFun hm 0
  simp at this
  omega

/-- At `n = 2`, `r = 3` the sphere has the value `1`. -/
theorem isPSUValue_sphere :
    IsPSUValue 2 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 := by
  obtain ⟨N, ρ, col, w₀, hρ⟩ :=
    Lie.exists_isLevelModule (C := typeA 1) isSimple_typeA1 1
  refine ⟨le_rfl, by norm_num, ?_⟩
  rw [rootWeights_two]
  exact ⟨isSimple_typeA1, Nat.one_pos, Lie.toWeight_mem_evenWeights, N, ρ, col, w₀, 0,
    [], hρ, Or.inr (Lie.isModular_evenWeights_one _),
    Braid.isClosureSurgery_nil_sphere, (Lie.levelFormula_nil_zero _).symm⟩

/-- At `n = 2`, `r = 3` the product `S¹ × S²` has the value `1`; that of `SU(2)` is `2`. -/
theorem isPSUValue_circleSphere
    (o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere)) :
    IsPSUValue 2 3 (Manifold.OverEuclidean 3 Manifold3.CircleSphere) o 1 := by
  refine ⟨le_rfl, by norm_num, ?_⟩
  rw [rootWeights_two]
  exact Lie.isLevelValue_so3_one_circleSphere o

/-- At `n = 3`, `r = 4` the sphere has the value `1`. -/
theorem isPSUValue_three_sphere :
    IsPSUValue 3 4 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 := by
  obtain ⟨N, ρ, col, w₀, hρ⟩ :=
    Lie.exists_isLevelModule (C := typeA 2) isSimple_typeA2 1
  refine ⟨by norm_num, by norm_num, isSimple_typeA2, Nat.one_pos,
    fun i => AddSubgroup.subset_closure ⟨i, rfl⟩, N, ρ, col, w₀, 0, [], hρ,
    Or.inr fun μ hμ hL hne => ?_, Braid.isClosureSurgery_nil_sphere,
    (Lie.levelFormula_nil_zero _).symm⟩
  refine absurd (funext fun j => ?_) hne
  obtain ⟨h0, h1, h2⟩ := (LevelWeightsSanity.mem_levelWeights_typeA2 1 μ).1 hμ
  obtain ⟨m, hm⟩ := (mem_rootWeights_three μ).1 hL
  fin_cases j <;> simp at h2 ⊢ <;> omega

/-- For `n = 2` the fourth power of the variable is `q = exp (2 π i / r)`. -/
theorem param_two (r : ℕ) (hr : 2 < r) :
    Lie.IsLevelValue.param (typeA 1) (r - 2) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r) := by
  rw [Lie.param_typeA_one, ← Complex.exp_nat_mul, Nat.cast_sub hr.le]
  have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [mul_inv_cancel₀ this]

/-- For `n = 3` the sixth power of the variable is `q = exp (2 π i / r)`. -/
theorem param_three (r : ℕ) (hr : 3 < r) :
    Lie.IsLevelValue.param (typeA 2) (r - 3) ^ 6 = Complex.exp (2 * Real.pi * Complex.I / r) := by
  rw [Lie.param_typeA_two, ← Complex.exp_nat_mul, Nat.cast_sub hr.le]
  have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [mul_inv_cancel₀ this]

/-! ### The value at `r = 5` of a manifold given by surgery on the unknot with framing `2` -/

section RFive

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- The variable at level `3` has the order `20`. -/
theorem isPrimitiveRoot_param_five :
    IsPrimitiveRoot (Lie.IsLevelValue.param (typeA 1) 3) 20 := by
  rw [Lie.param_typeA_one,
    show (2 * Real.pi * Complex.I / (4 * (((3 : ℕ) : ℂ) + 2)) : ℂ) =
      2 * Real.pi * Complex.I / ((20 : ℕ) : ℂ) by push_cast; ring]
  exact Complex.isPrimitiveRoot_exp 20 (by norm_num)

/-- The quantum integer `[3]` at level `3`, with `[3] ^ 2 = [3] + 1`. -/
theorem quantumThree_sq :
    (Lie.IsLevelValue.param (typeA 1) 3 ^ (4 : ℤ) + 1 +
        Lie.IsLevelValue.param (typeA 1) 3 ^ (-4 : ℤ)) ^ 2 =
      Lie.IsLevelValue.param (typeA 1) 3 ^ (4 : ℤ) + 1 +
        Lie.IsLevelValue.param (typeA 1) 3 ^ (-4 : ℤ) + 1 := by
  have hp := isPrimitiveRoot_param_five
  set ζ := Lie.IsLevelValue.param (typeA 1) 3 with hζ
  have h5 : IsPrimitiveRoot (ζ ^ 4) 5 :=
    hp.pow (by norm_num) (by norm_num)
  have hsum := h5.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  have h4 : ζ ^ (4 : ℤ) = ζ ^ 4 := zpow_natCast ζ 4
  have hne : ζ ^ 4 ≠ 0 := pow_ne_zero _ (hp.ne_zero (by norm_num))
  have h1 : ζ ^ (-4 : ℤ) = (ζ ^ 4) ^ 4 := by
    rw [zpow_neg, h4]
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← pow_succ, h5.pow_eq_one]
  rw [h4, h1]
  have h6 := h5.pow_eq_one
  linear_combination hsum + ((ζ ^ 4) ^ 3 + 2) * h6

open Classical in
/-- The value of a framed unknot at `r = 5`: the colours are `0` and `2`, of the dimensions `1`
and `[3]`. -/
theorem linkValue_unknot_five (h : Lie.IsLevelValue.IsModule (typeA 1) 3 ρ col w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    Lie.IsLevelValue.linkValue (typeA 1) 3 (AddSubgroup.zmultiples fun _ => 2) ρ col
        (braiding (typeA 1) ratParam ρ ρ w₀) w =
      1 + Lie.IsLevelValue.param (typeA 1) 3 ^ (8 * f) *
        (Lie.IsLevelValue.param (typeA 1) 3 ^ (4 : ℤ) + 1 +
          Lie.IsLevelValue.param (typeA 1) 3 ^ (-4 : ℤ)) ^ 2 := by
  set ζ := Lie.IsLevelValue.param (typeA 1) 3 with hζdef
  have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
  have hs : ¬ IsOfFinOrder (ratParam : (RatFunc ℂ)ˣ) := not_isOfFinOrder_ratFuncX
  have hinj : Function.Injective fun a : ℕ => (fun _ => (a : ℤ) : Fin 1 → ℤ) := fun a b hab =>
    Int.ofNat_injective (congrFun hab 0)
  have hmem : ∀ a ∈ ({0, 2} : Finset ℕ),
      (fun _ => (a : ℤ) : Fin 1 → ℤ) ∈ (typeA 1).levelWeights 3 := fun a ha =>
    (LevelWeightsSanity.mem_levelWeights_typeA1 3 _).2 ⟨Int.natCast_nonneg a, by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> norm_num⟩
  have hmemL : ∀ a ∈ ({0, 2} : Finset ℕ),
      (fun _ => (a : ℤ) : Fin 1 → ℤ) ∈ AddSubgroup.zmultiples (fun _ : Fin 1 => (2 : ℤ)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, by funext; simp⟩
    · exact ⟨1, by funext; simp⟩
  have hS : ∀ μ : Fin 1 → ℤ,
      μ ∉ (({0, 2} : Finset ℕ)).image (fun a : ℕ => (fun _ => (a : ℤ) : Fin 1 → ℤ)) →
        Lie.IsLevelValue.colour (typeA 1) 3 (AddSubgroup.zmultiples fun _ => 2) ρ col μ = 0 := by
    intro μ hμ
    rw [Lie.IsLevelValue.colour, if_neg]
    intro hb
    obtain ⟨h0, h1⟩ := (LevelWeightsSanity.mem_levelWeights_typeA1 3 μ).1 hb.1
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hb.2
    have hm0 : 2 * m = μ 0 := by
      have := congrFun hm 0
      simp at this
      omega
    refine hμ (Finset.mem_image.2 ⟨(μ 0).toNat, ?_, ?_⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      push_cast at h1
      omega
    · funext i
      rw [Subsingleton.elim i 0]
      exact Int.toNat_of_nonneg h0
  unfold Lie.IsLevelValue.linkValue
  rw [braidValue_const_eq_sum (typeA 1) ratParam ρ col _ w (e 0) hw.component_eq_of_one _ _ hS,
    Finset.sum_image fun a _ b _ hab => hinj hab]
  have hterm : ∀ a ∈ ({0, 2} : Finset ℕ),
      Lie.IsLevelValue.colour (typeA 1) 3 (AddSubgroup.zmultiples fun _ => 2) ρ col (fun _ => (a : ℤ)) *
        braidValue (typeA 1) ratParam ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w
          (fun _ ν => if (fun _ => (a : ℤ)) = ν then 1 else 0) =
      (∑ j ∈ Finset.range (a + 1),
          ((ratParam ^ (2 * (2 * (j : ℤ) - a)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)) *
        (((ratParam ^ (f * ((a : ℤ) * (a + 2))) : (RatFunc ℂ)ˣ) : RatFunc ℂ) *
          ∑ j ∈ Finset.range (a + 1),
            ((ratParam ^ (2 * (2 * (j : ℤ) - a)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)) := by
    intro a ha
    have ha' := h.2.2 (hmem a ha)
    rw [Lie.IsLevelValue.colour, if_pos (And.intro (hmem a ha) (hmemL a ha)), quantumDim_typeA_one ratParam hs h.1 a ha',
      braidValue_unknot_typeA_one ratParam hs h.1 h.2.1 hw a ha']
  rw [Finset.sum_congr rfl hterm]
  have hzmem : ∀ n : ℤ, ((ratParam ^ n : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈ laurentRing ℂ := fun n => by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_mem_laurentRing n
  have hE : (∑ a ∈ ({0, 2} : Finset ℕ),
      (∑ j ∈ Finset.range (a + 1),
          ((ratParam ^ (2 * (2 * (j : ℤ) - a)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)) *
        (((ratParam ^ (f * ((a : ℤ) * (a + 2))) : (RatFunc ℂ)ˣ) : RatFunc ℂ) *
          ∑ j ∈ Finset.range (a + 1),
            ((ratParam ^ (2 * (2 * (j : ℤ) - a)) : (RatFunc ℂ)ˣ) : RatFunc ℂ))) =
      ((∑ a ∈ ({0, 2} : Finset ℕ),
        (∑ j ∈ Finset.range (a + 1), (⟨_, hzmem (2 * (2 * (j : ℤ) - a))⟩ : ↥(laurentRing ℂ))) *
          ((⟨_, hzmem (f * ((a : ℤ) * (a + 2)))⟩ : ↥(laurentRing ℂ)) *
            ∑ j ∈ Finset.range (a + 1), (⟨_, hzmem (2 * (2 * (j : ℤ) - a))⟩ : ↥(laurentRing ℂ))) :
          ↥(laurentRing ℂ)) : RatFunc ℂ) := by
    push_cast
    rfl
  rw [hE, ← laurentEval_apply ζ hζ, map_sum]
  simp only [Finset.sum_pair (show (0 : ℕ) ≠ 2 by norm_num), Finset.sum_range_succ,
    Finset.sum_range_zero, map_add, map_mul, map_zero, laurentEval_ratParam_zpow hζ]
  push_cast
  norm_num
  ring_nf

open Classical in
/-- The level `3` of `SO(3)`, with `r = 5`, is modular: the Hopf link of the label `2` with itself
has the value `-1`, and `[3] ^ 2` is not `-1`. -/
theorem isModular_five (h : Lie.IsLevelValue.IsModule (typeA 1) 3 ρ col w₀) :
    Lie.IsLevelValue.IsModular (typeA 1) 3 (AddSubgroup.zmultiples fun _ => 2) ρ col
      (braiding (typeA 1) ratParam ρ ρ w₀) := by
  intro μ hμ hL hμ0
  obtain rfl : μ = fun _ => ((2 : ℕ) : ℤ) := by
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hL
    obtain ⟨ha, hb⟩ := (LevelWeightsSanity.mem_levelWeights_typeA1 3 _).1 hμ
    have hm : m = 1 := by
      have : m ≠ 0 := fun hm0 => hμ0 (by simp [hm0])
      simp at ha hb
      omega
    funext
    simp [hm]
  refine ⟨_, hμ, hL, hμ0, ?_⟩
  have hs : ¬ IsOfFinOrder (ratParam : (RatFunc ℂ)ˣ) := not_isOfFinOrder_ratFuncX
  have hq : ∀ n : ℕ, n ≠ 0 → (ratParam ^ (typeA 1).index : (RatFunc ℂ)ˣ) ^ n ≠ 1 := fun n hn =>
    pow_index_pow_ne_one (typeA 1) ratParam (CartanDatum.IsLongestWord.isFiniteType _ h.2.1)
      not_isOfFinOrder_ratFuncX n hn
  have hs4 : ((ratParam : (RatFunc ℂ)ˣ) : RatFunc ℂ) ^ 4 ≠ 1 := fun h4 =>
    hs (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Units.ext h4⟩)
  have hV := isHighestWeightSum_weylRep ratParam hs4 hs 2
  rw [quantumDim_typeA_one ratParam hs h.1 2 (h.2.2 hμ),
    braidValue_eq_of_isHighestWeightSum (typeA 1) ratParam ρ (weylRep ratParam 2 hs4) hq h.1 hV
      h.2.1 CartanDatum.isLongestWord_typeA_one _ _ fun j x hx => ?_]
  · rw [show (fun _ _ => ((2 : ℕ) : ℤ) : Fin (2 + 1) → Fin 1 → ℤ) = fun _ _ => 2 by norm_num,
      braidValue_weylRep_two_sq ratParam hs4 hq _ (by simp) (by simp),
      Lie.eval_sum_ratParam_zpow
        (show Lie.IsLevelValue.param (typeA 1) 3 ≠ 0 from Complex.exp_ne_zero _),
      Lie.eval_sum_ratParam_zpow
        (show Lie.IsLevelValue.param (typeA 1) 3 ≠ 0 from Complex.exp_ne_zero _)]
    have hD := quantumThree_sq
    have hp := isPrimitiveRoot_param_five
    set ζ := Lie.IsLevelValue.param (typeA 1) 3 with hζdef
    have h5 : IsPrimitiveRoot (ζ ^ 4) 5 := hp.pow (by norm_num) (by norm_num)
    have hsum := h5.geom_sum_eq_zero (by norm_num)
    have h6 := h5.pow_eq_one
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum ⊢
    intro hcon
    have hi : ∀ k : ℕ, k ≤ 5 → ζ ^ (-4 * (k : ℤ)) = (ζ ^ 4) ^ (5 - k) := by
      intro k hk
      rw [show (-4 * (k : ℤ)) = ((4 : ℕ) : ℤ) * (-(k : ℤ)) by push_cast; ring, zpow_mul,
        zpow_natCast, zpow_neg, zpow_natCast]
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_add, Nat.sub_add_cancel hk, h6]
    norm_num at hcon
    have e4 := hi 1 (by norm_num)
    have e8 := hi 2 (by norm_num)
    have e12 := hi 3 (by norm_num)
    have e16 := hi 4 (by norm_num)
    norm_num at e4 e8 e12 e16
    have f4 : ζ ^ (4 : ℤ) = ζ ^ 4 := zpow_natCast ζ 4
    norm_num [zpow_neg] at e4 e8 e12 e16 hD hcon
    rw [e4] at hD
    simp only [e4, e8, e12, e16] at hcon
    have h3 : ζ ^ 4 + 1 + (ζ ^ 4) ^ 4 + 2 = 0 := by
      linear_combination (-1 : ℂ) * hcon + (-1 : ℂ) * hD + 2 * hsum
    have h9 : (5 : ℂ) = 0 := by linear_combination hD - (ζ ^ 4 + 1 + (ζ ^ 4) ^ 4 - 3) * h3
    norm_num at h9
  · simp only [ite_self] at hx
    obtain rfl : x = fun _ => ((2 : ℕ) : ℤ) := by_contra fun hx' => hx (Pi.single_eq_of_ne hx' 1)
    exact ⟨h.2.2 hμ, ⟨0, rfl⟩⟩

/-- The value at `r = 5` of a manifold given by surgery on the unknot with framing `3` is
`-q - q²`. -/
theorem isPSUValue_five_of_isSurgery {M : BordismB.ClosedOrientedManifold 3}
    (hM : Kirby.IsSurgery (⟨Knot.unknot.toSphere, fun _ => 3⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      M.carrier M.orientation) :
    IsPSUValue 2 5 M.carrier M.orientation
      (-Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) -
        Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) ^ 2) := by
  obtain ⟨n, w, e, hw⟩ := Braid.exists_isFramedClosure_of_link
    (⟨Knot.unknot.toSphere, fun _ => 3⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  have hv : IsPSUValue 2 5 M.carrier M.orientation
        ((1 + (Lie.IsLevelValue.param (typeA 1) 3 ^ (4 : ℤ) + 1 +
              Lie.IsLevelValue.param (typeA 1) 3 ^ (-4 : ℤ)) ^ 2 *
            Lie.IsLevelValue.param (typeA 1) 3 ^ 4) /
          (1 + (Lie.IsLevelValue.param (typeA 1) 3 ^ (4 : ℤ) + 1 +
              Lie.IsLevelValue.param (typeA 1) 3 ^ (-4 : ℤ)) ^ 2 *
            (Lie.IsLevelValue.param (typeA 1) 3 ^ 4) ^ 2)) := by
    refine ⟨le_rfl, by norm_num, ?_⟩
    rw [rootWeights_two]
    have hC : (typeA 1).IsSimple := isSimple_typeA1
    obtain ⟨N, ρ, col, w₀, hρ⟩ := Lie.exists_isLevelModule hC 3
    refine ⟨hC, by norm_num, Lie.toWeight_mem_evenWeights, N, ρ, col, w₀, n, w, hρ,
      Or.inr (isModular_five hρ), ⟨1, _, e, hw, hM⟩, ?_⟩
    have : Subsingleton (ReshetikhinTuraev.Component w) :=
      ⟨fun a b => by
        obtain ⟨i, rfl⟩ := hw.bijective_naming.2 a
        obtain ⟨j, rfl⟩ := hw.bijective_naming.2 b
        rw [Subsingleton.elim i j]⟩
    have he : ReshetikhinTuraev.linkingMatrix w (e 0) (e 0) = 3 := by
      obtain ⟨f, L₀, -, -, -, hfr⟩ := hw
      exact (hfr 0).symm
    rw [Lie.IsLevelValue.formula, Matrix.posInertia_of_subsingleton _ (e 0),
      Matrix.negInertia_of_subsingleton _ (e 0), linkValue_unknot_five hρ hw,
      linkValue_unknot_five hρ Braid.isFramedClosure_pos_kink]
    simp only [Matrix.map_apply, he]
    norm_num
    have h20 := isPrimitiveRoot_param_five.pow_eq_one
    have h24 : Lie.IsLevelValue.param (typeA 1) 3 ^ 24 =
        Lie.IsLevelValue.param (typeA 1) 3 ^ 4 := by
      rw [show (24 : ℕ) = 20 + 4 from rfl, pow_add, h20, one_mul]
    rw [h24]
    ring
  have h5 : IsPrimitiveRoot (Lie.IsLevelValue.param (typeA 1) 3 ^ 4) 5 :=
    isPrimitiveRoot_param_five.pow (by norm_num) (by norm_num)
  have hq : Lie.IsLevelValue.param (typeA 1) 3 ^ 4 =
      Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) :=
    param_two 5 (by norm_num)
  rw [← hq]
  convert hv using 1
  have hsum := h5.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  have h6 := h5.pow_eq_one
  have hne := h5.ne_zero (by norm_num)
  set ζ := Lie.IsLevelValue.param (typeA 1) 3
  have h4 : ζ ^ (4 : ℤ) = ζ ^ 4 := zpow_natCast ζ 4
  have hm4 : ζ ^ (-4 : ℤ) = (ζ ^ 4) ^ 4 := by
    rw [zpow_neg, h4]
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← pow_succ, h6]
  rw [h4, hm4]
  generalize ζ ^ 4 = x at hsum h6 hne h5 ⊢
  have hD : (x + 1 + x ^ 4) ^ 2 = 1 - x ^ 2 - x ^ 3 := by
    linear_combination 2 * hsum + (x ^ 3 + 2) * h6
  rw [hD, eq_div_iff]
  · linear_combination (1 + 2 * x + x ^ 2) * h6
  · intro h
    have h' : x ^ 2 * (1 - x ^ 2) = 0 := by linear_combination h + h6
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact pow_ne_zero 2 hne h0
    · exact h5.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num : 2 < 5)
        (by linear_combination -h0)

/-- Some manifold has at `r = 5` that value. -/
theorem exists_isPSUValue_five_lens :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      IsPSUValue 2 5 M.carrier M.orientation
        (-Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) -
          Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) ^ 2) := by
  obtain ⟨M, hM⟩ := Kirby.exists_closedOrientedManifold_isSurgery
    (⟨Knot.unknot, fun _ => 3⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
  exact ⟨M, isPSUValue_five_of_isSurgery hM⟩

/-- That value is not real: at the conjugate root it is another one. -/
theorem conj_ne_value_five_lens :
    (starRingEnd ℂ) (-Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) -
        Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) ^ 2) ≠
      -Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) -
        Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) ^ 2 := by
  have hx := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  set x := Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))
  have h6 := hx.pow_eq_one
  have hsum := hx.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  have hc : (starRingEnd ℂ) x = x ^ 4 := by
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h6 (by norm_num))]
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← pow_succ, h6]
  intro h
  simp only [map_sub, map_neg, map_pow, hc] at h
  have h1 : 1 + 2 * x + 2 * x ^ 2 = 0 := by linear_combination hsum + h + x ^ 3 * h6
  have : (5 : ℂ) = 0 := by
    linear_combination ((8 * x - 24) / 5) * h6 +
      ((-4 * x ^ 4 + 16 * x ^ 3 - 14 * x ^ 2 + 6 * x + 1) / 5) * h1
  norm_num at this

end RFive

open Classical in
/-- At `n = 3`, `r = 4` the only colour is the trivial one, so `1` is the only value of a
manifold. -/
theorem eq_one_of_isPSUValue_three_four {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {z : ℂ} (h : IsPSUValue 3 4 M o z) : z = 1 := by
  obtain ⟨-, -, -, -, -, N, ρ, col, w₀, n, w, hρ, -, -, rfl⟩ := h
  have hq : ∀ n : ℕ, n ≠ 0 → (ratParam ^ (typeA 2).index : (RatFunc ℂ)ˣ) ^ n ≠ 1 := fun n hn =>
    pow_index_pow_ne_one (typeA 2) ratParam
      (CartanDatum.IsLongestWord.isFiniteType _ hρ.2.1) not_isOfFinOrder_ratFuncX n hn
  have h0 : (0 : Fin 2 → ℤ) ∈ (typeA 2).levelWeights 1 :=
    (LevelWeightsSanity.mem_levelWeights_typeA2 1 0).2 ⟨le_rfl, le_rfl, by norm_num⟩
  have hcol : Lie.IsLevelValue.colour (typeA 2) 1 (IsPSUValue.rootWeights 3) ρ col =
      Pi.single 0 1 := by
    funext μ
    rw [Lie.IsLevelValue.colour]
    split_ifs with hμ
    · obtain ⟨a0, a1, a2⟩ := (LevelWeightsSanity.mem_levelWeights_typeA2 1 μ).1 hμ.1
      obtain ⟨m, hm⟩ := (mem_rootWeights_three μ).1 hμ.2
      obtain rfl : μ = 0 := funext fun j => by fin_cases j <;> simp at a2 ⊢ <;> omega
      rw [Pi.single_eq_same, WRT.Lie.quantumDim_eq_braidValue_nil (typeA 2) ratParam ρ
        (braiding (typeA 2) ratParam ρ ρ w₀)]
      convert braidValue_single_zero (typeA 2) ratParam hq hρ.1 hρ.2.1 (hρ.2.2 h0) _ using 3
      funext ν
      simp [Pi.single_apply, eq_comm]
    · rw [Pi.single_eq_of_ne]
      rintro rfl
      exact hμ ⟨h0, zero_mem _⟩
  have hv : ∀ {m : ℕ} (v : List (Fin (m - 1) × Bool)),
      Lie.IsLevelValue.linkValue (typeA 2) 1 (IsPSUValue.rootWeights 3) ρ col
        (braiding (typeA 2) ratParam ρ ρ w₀) v = 1 := by
    intro m v
    rw [Lie.IsLevelValue.linkValue, hcol,
      braidValue_single_zero (typeA 2) ratParam hq hρ.1 hρ.2.1 (hρ.2.2 h0) v]
    simp
  show Lie.IsLevelValue.formula (typeA 2) 1 _ ρ col _ w = 1
  rw [Lie.IsLevelValue.formula, hv, hv, hv]
  simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {z : ℂ}

/-- For `n = 2` and `r = 4`, not prime to `2`, there is no value. -/
theorem not_isPSUValue_two_four : ¬ IsPSUValue 2 4 M o z := by
  rintro ⟨-, -, h⟩
  rw [rootWeights_two] at h
  exact Lie.not_isLevelValue_so3_two h

/-- There is no value for `r ≤ n`, nor for `n < 2`. -/
theorem not_isPSUValue_of_le {n r : ℕ} (h : r ≤ n ∨ n < 2) : ¬ IsPSUValue n r M o z := by
  rintro ⟨h1, h2, -⟩
  omega

/-- The empty manifold has no value. -/
theorem not_isPSUValue_of_isEmpty [IsEmpty M] (n r : ℕ) : ¬ IsPSUValue n r M o z :=
  fun h => Lie.not_isLevelValue_of_isEmpty h.2.2

/-- The values pass along diffeomorphisms that keep the orientation. -/
theorem isPSUValue_of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {n r : ℕ} (h : IsPSUValue n r M o z)
    (hd : o.Diffeomorphic o') : IsPSUValue n r M' o' z :=
  ⟨h.1, h.2.1, Lie.IsLevelValue.of_diffeomorphic h.2.2 hd⟩

end WRT.PSUInvariantSanity
