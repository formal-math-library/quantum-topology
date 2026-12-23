import Canon.CombinatorialMap.Witnesses.SquareTorus
import Canon.Lemmas.ToricCode.Operators
import Canon.Published.ToricCode.LogicalState
import Canon.Published.ToricCode.SquareLattice.Sanity
import Canon.ToricCode.Sanity

/-!
# Tests for the basis states of the code space of the toric code

* The coefficient of a labelling of the edges is `2 ^ (-(L² - 1) / 2)` if the labelling is a cocycle
  with the given topological numbers, and zero otherwise.
* The four states are orthonormal and span the code space of the toric code.
* The product of the `σᶻ` along a straight loop multiplies a basis state by the sign of the
  topological number of the loop, and the product of the `σˣ` along a straight cut changes the
  topological number of the loop that it crosses.
-/

namespace Published.ToricCode

namespace LogicalStateSanity

open CombinatorialMapB Quantum ChainSanity SquareLatticeSanity

variable (L : ℕ) [NeZero L]

open scoped Classical in
/-- Value. The coefficient of a labelling of the edges in a basis state. -/
theorem logicalState_apply (v₁ v₂ : ZMod 2) (z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    (logicalState L v₁ v₂).ofLp z =
      if z ∈ cocycles (squareTorus L) ∧ straightLoop 0 0 ⬝ᵥ z = v₁ ∧ straightLoop 1 0 ⬝ᵥ z = v₂
        then (√2 ^ (L ^ 2 - 1) : ℂ)⁻¹ else 0 := by
  simp only [logicalState, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply,
    Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

/-- Value. On the `2 × 2` torus the zero labelling has the coefficient `2 ^ (-3 / 2)` in the state
with vanishing topological numbers. -/
theorem logicalState_two_apply_zero : (logicalState 2 0 0).ofLp 0 = (√2 ^ 3 : ℂ)⁻¹ := by
  classical
  simp [logicalState_apply]

/-- Value. A labelling with a single `1` does not occur in the basis states. -/
theorem logicalState_two_apply_single (v₁ v₂ : ZMod 2) :
    (logicalState 2 v₁ v₂).ofLp (Pi.single (1, 1, 0) 1) = 0 := by
  classical
  rw [logicalState_apply, if_neg]
  rintro ⟨h, -⟩
  rw [mem_cocycles_squareTorus] at h
  exact absurd (h 1 1) (by decide)

/-- Property. The basis states lie in the code space of the toric code. -/
theorem logicalState_mem_codeSpace (v₁ v₂ : ZMod 2) :
    logicalState L v₁ v₂ ∈ ToricCode.codeSpace L := by
  classical
  refine ⟨fun s => ?_, fun p => ?_⟩
  · have h1 : (squareTorus L).star s ∈ cocycles (squareTorus L) :=
      coboundary_single (squareTorus L) s ▸ coboundary_mem_cocycles (squareTorus L) _
    have h2 (i : Fin 2) : straightLoop i 0 ⬝ᵥ (squareTorus L).star s = 0 :=
      (dotProduct_comm _ _).trans (congrFun (boundary_straightLoop i 0) s)
    rw [ToricCode.vertexOp_eq_pauliXString, ← squareTorus_star]
    ext z
    rw [pauliXString_apply, logicalState_apply, logicalState_apply]
    simp only [Submodule.add_mem_iff_left _ h1, dotProduct_add, h2, add_zero]
  · rw [ToricCode.plaquetteOp_eq_pauliZString, ← squareTorus_dual_star]
    ext z
    rw [pauliZString_apply, logicalState_apply]
    split_ifs with h h' h'
    · rw [one_mul]
    · rw [mul_zero]
    · exact absurd (congrFun (LinearMap.mem_ker.1 h'.1) p) h
    · rw [mul_zero]

/-- The number of cocycles with given topological numbers is `2 ^ (L² - 1)`. -/
theorem card_cocycles (v₁ v₂ : ZMod 2) [DecidablePred (· ∈ cocycles (squareTorus L))] :
    (Finset.univ.filter fun z => z ∈ cocycles (squareTorus L) ∧ straightLoop 0 0 ⬝ᵥ z = v₁ ∧
      straightLoop 1 0 ⬝ᵥ z = v₂).card = 2 ^ (L ^ 2 - 1) := by
  classical
  obtain ⟨_, hconn, -⟩ := squareTorus_hasGenus L
  have hC : Module.finrank (ZMod 2) (cocycles (squareTorus L)) = L ^ 2 + 1 := by
    have h1 := (squareTorus L).dual.finrank_cycleSpace_add
    have h2 := (squareTorus L).dual.finrank_starSpan_add_one ((squareTorus L).dual_transitive hconn)
    have h3 : (squareTorus L).dual.cycleSpace = cocycles (squareTorus L) := by
      ext z
      rw [mem_cycleSpace, cocycles, LinearMap.mem_ker, funext_iff]
      rfl
    rw [h3] at h1
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin] at h1 h2
    have h4 : L * (L * 2) = 2 * (L * L) := by ring
    rw [sq]
    omega
  let T : cocycles (squareTorus L) →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    ((dotProductBilin (ZMod 2) (ZMod 2) (straightLoop 0 0)).prod
      (dotProductBilin (ZMod 2) (ZMod 2) (straightLoop 1 0))).comp (Submodule.subtype _)
  let cut (v : ZMod 2 × ZMod 2) : cocycles (squareTorus L) :=
    v.1 • ⟨straightCut 0 0, straightCut_mem_cocycles 0 0⟩ +
      v.2 • ⟨straightCut 1 0, straightCut_mem_cocycles 1 0⟩
  have hT (v : ZMod 2 × ZMod 2) : T (cut v) = v := by
    refine Prod.ext ?_ ?_
    · change straightLoop 0 0 ⬝ᵥ (v.1 • straightCut 0 0 + v.2 • straightCut 1 0) = v.1
      simp [straightLoop_dotProduct_straightCut]
    · change straightLoop 1 0 ⬝ᵥ (v.1 • straightCut 0 0 + v.2 • straightCut 1 0) = v.2
      simp [straightLoop_dotProduct_straightCut]
  have hker : Module.finrank (ZMod 2) (LinearMap.ker T) = L ^ 2 - 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    rw [LinearMap.range_eq_top.2 fun v => ⟨cut v, hT v⟩, finrank_top, hC, Module.finrank_prod,
      Module.finrank_self] at h1
    omega
  have hcard : Fintype.card (LinearMap.ker T) = 2 ^ (L ^ 2 - 1) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hker]
  rw [← hcard, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun k _ => (k + cut (v₁, v₂) : cocycles (squareTorus L)).1) (fun k _ => ?_)
    (fun k _ k' _ h => Subtype.ext (add_right_cancel (b := cut (v₁, v₂)) (Subtype.ext h)))
    fun z hz => ?_
  · have h : T (k + cut (v₁, v₂)) = (v₁, v₂) := by
      rw [map_add, LinearMap.mem_ker.1 k.2, hT, zero_add]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.property _, congrArg Prod.fst h,
      congrArg Prod.snd h⟩
  · obtain ⟨-, hz, h1, h2⟩ := Finset.mem_filter.1 hz
    refine ⟨⟨⟨z, hz⟩ - cut (v₁, v₂), ?_⟩, Finset.mem_univ _,
      congrArg Subtype.val (sub_add_cancel (⟨z, hz⟩ : cocycles (squareTorus L)) (cut (v₁, v₂)))⟩
    rw [LinearMap.mem_ker, map_sub, hT, sub_eq_zero]
    exact Prod.ext h1 h2

/-- Property. The basis states are unit vectors. -/
theorem norm_logicalState (v₁ v₂ : ZMod 2) : ‖logicalState L v₁ v₂‖ = 1 := by
  classical
  have h (z : ZMod L × ZMod L × Fin 2 → ZMod 2) : ‖(logicalState L v₁ v₂).ofLp z‖ ^ 2 =
      if z ∈ cocycles (squareTorus L) ∧ straightLoop 0 0 ⬝ᵥ z = v₁ ∧ straightLoop 1 0 ⬝ᵥ z = v₂
        then (2 ^ (L ^ 2 - 1) : ℝ)⁻¹ else 0 := by
    rw [logicalState_apply]
    split_ifs
    · rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        pow_right_comm, Real.sq_sqrt zero_le_two]
    · simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [h]
  rw [← Finset.sum_filter, Finset.sum_const, card_cocycles, nsmul_eq_mul]
  simp

/-- Property. Basis states with different topological numbers are orthogonal. -/
theorem inner_logicalState (v₁ v₂ w₁ w₂ : ZMod 2) (h : (v₁, v₂) ≠ (w₁, w₂)) :
    inner ℂ (logicalState L v₁ v₂) (logicalState L w₁ w₂) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [logicalState_apply, logicalState_apply]
  split_ifs with h1 h2
  · exact absurd (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2)) h
  all_goals simp

/-- Property. The four basis states span the code space of the toric code. -/
theorem span_logicalState :
    Submodule.span ℂ (Set.range fun v : ZMod 2 × ZMod 2 => logicalState L v.1 v.2) =
      ToricCode.codeSpace L := by
  have h : Orthonormal ℂ fun v : ZMod 2 × ZMod 2 => logicalState L v.1 v.2 :=
    ⟨fun v => norm_logicalState L v.1 v.2, fun v w h => inner_logicalState L _ _ _ _ h⟩
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨v, rfl⟩
    exact logicalState_mem_codeSpace L v.1 v.2
  · rw [finrank_span_eq_card h.linearIndependent, ToricCode.finrank_codeSpace]
    rfl

/-- Property. The product of the `σᶻ` along a straight loop multiplies a basis state by the sign of
the topological number of the loop. -/
theorem pauliZString_straightLoop (v : Fin 2 → ZMod 2) (i : Fin 2) :
    pauliZString (straightLoop i 0) (logicalState L (v 0) (v 1)) =
      (if v i = 0 then 1 else -1 : ℂ) • logicalState L (v 0) (v 1) := by
  ext z
  rw [pauliZString_apply, PiLp.smul_apply, logicalState_apply, smul_eq_mul]
  by_cases h : z ∈ cocycles (squareTorus L) ∧ straightLoop 0 0 ⬝ᵥ z = v 0 ∧
    straightLoop 1 0 ⬝ᵥ z = v 1
  · have hi : straightLoop i 0 ⬝ᵥ z = v i := by
      fin_cases i
      exacts [h.2.1, h.2.2]
    rw [hi]
  · rw [if_neg h, mul_zero, mul_zero]

/-- Property. The product of the `σˣ` along a straight cut changes the topological number of the loop
that it crosses. -/
theorem pauliXString_straightCut (v₁ v₂ : ZMod 2) (c : ZMod L) :
    pauliXString (straightCut 0 c) (logicalState L v₁ v₂) = logicalState L (v₁ + 1) v₂ ∧
      pauliXString (straightCut 1 c) (logicalState L v₁ v₂) = logicalState L v₁ (v₂ + 1) := by
  classical
  have h (a b : ZMod 2) : a + 1 = b ↔ a = b + 1 := by
    revert a b
    decide
  constructor <;> ext z
  · rw [pauliXString_apply, logicalState_apply, logicalState_apply]
    simp [h, straightLoop_dotProduct_straightCut,
      Submodule.add_mem_iff_left _ (straightCut_mem_cocycles 0 c)]
  · rw [pauliXString_apply, logicalState_apply, logicalState_apply]
    simp [h, straightLoop_dotProduct_straightCut,
      Submodule.add_mem_iff_left _ (straightCut_mem_cocycles 1 c)]

end LogicalStateSanity

end Published.ToricCode
