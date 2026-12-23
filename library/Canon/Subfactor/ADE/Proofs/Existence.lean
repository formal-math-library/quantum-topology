import Canon.Lemmas.Subfactor.ADE.CriticalCount
import Canon.Lemmas.Subfactor.ADE.ExceptionalFields
import Canon.Lemmas.Subfactor.ADE.ForkField
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.Subfactor.Transport.PrincipalGraph
import Canon.Subfactor.ADE.Proofs.ConnectionSubfactor
import Canon.Subfactor.ADE.Proofs.GraphIndex

/-!
# Existence of subfactors with principal graphs `Aₙ`, `D₂ₙ`, `E₆` and `E₈`

A tree with three arms and fitting angle `x < π / 3` carries the connection of the scalar
`i e ^ (i x / 2)`. When the flat fields into the powers of the connection are as many as the
closed walks at the first end, up to one step beyond the first arm, the subfactor of the
connection has the tree as principal graph. For the path this holds as the height from the end is
injective, and for the fork with an odd first arm, for `E₆` and for `E₈` as a cap-free
eigenfunction of the rotation separates the two vertices one step beyond the branch.

## Main results

* `Subfactor.exists_isPrincipalGraph_dynkinTypeA`,
  `Subfactor.exists_isPrincipalGraph_dynkinTypeD`: a subfactor in every hyperfinite factor of
  type II₁.
* `Subfactor.exists_isPrincipalGraph_dynkinTypeE`: a subfactor of a hyperfinite factor of type II₁.
-/

open scoped Real ENNReal
open PointedGraph

universe u v

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- A pointed graph isomorphic to a principal graph is a principal graph. -/
theorem isPrincipalGraph_of_isomorphic {V : Type v} {W : Type*} {Γ : PointedGraph V}
    {Δ : PointedGraph W} (h : VonNeumannAlgebra.IsPrincipalGraph N M Γ)
    (hiso : Γ.Isomorphic Δ) : VonNeumannAlgebra.IsPrincipalGraph N M Δ := by
  obtain ⟨hN, hM, hNM, hidx, hg⟩ := h
  obtain ⟨e, he, hadj⟩ := hiso
  have hg' := isPrincipalGraph_relabel hg e.symm
  have hΔ : (⟨fun a b => Γ.adj (e.symm a) (e.symm b), fun _ _ => Γ.adj_comm _ _,
      e.symm.symm Γ.base⟩ : PointedGraph W) = Δ := by
    obtain ⟨adj, hcomm, base⟩ := Δ
    have h1 : (fun a b => Γ.adj (e.symm a) (e.symm b)) = adj := funext fun a => funext fun b => by
      simp [← hadj]
    subst h1
    simpa using he
  exact ⟨hN, hM, hNM, hidx, hΔ ▸ hg'⟩

namespace ArmAngle

variable {p q r : ℕ} (A : ArmAngle p q r)

/-- The powers of the adjacency matrix count the closed walks of the tree. -/
theorem adjMatrix_pow_eq_walkCount (j : ℕ) :
    (A.graph.adjMatrix ^ j) ⟨0, by omega⟩ ⟨0, by omega⟩ =
      (threeArmTree p q r).walkCount j (threeArmTree p q r).base := by
  have h : (A.graph.adjMatrix : Matrix (Fin (p + q + r + 1)) (Fin (p + q + r + 1)) ℕ) =
      Matrix.of (threeArmTree p q r).adj := by
    ext a b
    rw [StringGraph.adjMatrix, Matrix.of_apply, Matrix.of_apply, threeArmTree_adj]
  rw [walkCount_eq_pow]
  exact congrFun (congrFun (congrArg (· ^ j) h) _) _

/-- The subfactor of the connection of a tree whose flat fields are as many as the closed walks,
with the norm and the numbers of closed walks of its principal graph. -/
theorem exists_subfactor (hp : 1 ≤ p) (hx : A.x < π / 3)
    (hflat : ∀ j, 1 ≤ j → j ≤ p + 1 →
      Module.finrank ℂ (Connection.Flat (Connection.one A.graph) (A.epsilon.power j)) =
        (A.graph.adjMatrix ^ (2 * j)) ⟨0, by omega⟩ ⟨0, by omega⟩) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (V : Type) (Γ : PointedGraph V),
      M.IsHyperfiniteB ∧ VonNeumannAlgebra.IsPrincipalGraph N M Γ ∧
        SmallNormGraph.Finite Γ.adj ∧ Γ.graphNorm = (threeArmTree p q r).graphNorm ∧
        ∀ j, 1 ≤ j → j ≤ p + 1 → Γ.walkCount (2 * j) Γ.base =
          (threeArmTree p q r).walkCount (2 * j) (threeArmTree p q r).base := by
  have := A.nonempty_start
  have hβ : 1 < 2 * Real.cos A.x := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two A.pos.le (by linarith [Real.pi_pos]) hx
    rw [Real.cos_pi_div_three] at this
    linarith
  have hβ2 : 2 * Real.cos A.x < 2 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith [A.lt_pi_div_two, Real.pi_pos]) A.pos
    rw [Real.cos_zero] at this
    linarith
  have ho : (A.graph.adjMatrix ^ 2) (⟨0, by omega⟩ : A.graph.V) ⟨0, by omega⟩ ≤ 1 := by
    rw [A.adjMatrix_pow_eq_walkCount, show (2 : ℕ) = 2 * 1 from rfl,
      walkCount_threeArm_two_mul hp]
    decide
  obtain ⟨H, _, _, _, N, M, hNM, hN, hM, hyp, hidx, hwalk⟩ :=
    A.epsilon.exists_subfactor_walkCount.{u} A.isConnected hβ ho
  have htop : VonNeumannAlgebra.jonesIndex N M ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.ofReal_ne_top
  obtain ⟨V, Γ, hΓ⟩ := exists_isPrincipalGraph_of_jonesIndex_ne_top hN hM hNM htop
  have hfin : SmallNormGraph.Finite Γ.adj := by
    refine isDynkin_of_jonesIndex_lt_four hΓ ?_
    rw [hidx, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    show 2 * Real.cos A.x * (2 * Real.cos A.x) < 4
    nlinarith
  have := finite_of_isDynkin hfin
  refine ⟨H, _, _, _, N, M, V, Γ, hyp, hΓ, hfin, ?_, fun j hj hjp => ?_⟩
  · refine (show StrictMono fun a : ℝ≥0∞ => a ^ 2 from
      fun _ _ h => (ENNReal.pow_lt_pow_left_iff two_ne_zero).2 h).injective ?_
    show Γ.graphNorm ^ 2 = (threeArmTree p q r).graphNorm ^ 2
    rw [((sq_graphNorm_le_jonesIndex_of_isPrincipalGraph hN hM hNM htop hΓ.2.2.2.2).2
      (isFiniteDepth_of_finite hΓ.2.2.2.2)).1, hidx, A.graphNorm_threeArmTree,
      ← ENNReal.ofReal_pow A.two_cos_pos.le, sq]
  · rw [hwalk V Γ hΓ.2.2.2.2 j hj, hflat j hj hjp, A.adjMatrix_pow_eq_walkCount]

/-- The flat fields of a path are as many as the closed walks at its end, as the height is
injective. -/
theorem finrank_flat_power_path {p : ℕ} (A : ArmAngle p 0 0) (j : ℕ) :
    Module.finrank ℂ (Connection.Flat (Connection.one A.graph) (A.epsilon.power j)) =
      (A.graph.adjMatrix ^ (2 * j)) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  refine A.epsilon.finrank_flat_power A.isConnected (A.height (j + p + 1) (.inl rfl)) (by omega)
    fun a b hab hprof => absurd ?_ hab
  have hfun : (fun i => armHeight p 0 (A.epsilon.vertices j a.1 i).val) =
      fun i => armHeight p 0 (A.epsilon.vertices j b.1 i).val :=
    List.ofFn_injective (by
      simpa [StringGraph.EpsilonData.profile, ArmAngle.height, List.map_ofFn,
        Function.comp_def] using hprof)
  refine Subtype.ext (A.epsilon.vertices_injective j (funext fun i => Fin.ext ?_))
  have h := congrFun hfun i
  have := (A.epsilon.vertices j a.1 i).isLt
  have := (A.epsilon.vertices j b.1 i).isLt
  simp only [armHeight] at h
  split_ifs at h <;> omega

/-- The flat fields of the fork with an odd first arm are as many as the closed walks at its
far end up to one step beyond the branch. -/
theorem finrank_flat_power_fork (m : ℕ) {j : ℕ} (hj : j ≤ 2 * m + 1 + 1) :
    Module.finrank ℂ (Connection.Flat (Connection.one (typeD (2 * m)).graph)
        ((typeD (2 * m)).epsilon.power j)) =
      ((typeD (2 * m)).graph.adjMatrix ^ (2 * j)) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have h4 : 4 ∣ 2 * (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
  have : NeZero (2 * (2 * m + 1 + 1)) := ⟨by omega⟩
  obtain ⟨hne, hneg⟩ := Fork.field_climbTo h4
  refine (typeD (2 * m)).epsilon.finrank_flat_power_of_capFree (typeD (2 * m)).isConnected
    ((typeD (2 * m)).height (2 * m + 1 + 1) (.inr (.inr le_rfl)))
    (u := Fork.low (2 * m + 1)) (fun i hi => Fork.ht_low (by omega))
    (x := Fork.tip (2 * m + 1) false) (y := Fork.tip (2 * m + 1) true)
    (fun v hv => Fork.eq_tip hv) (g := Fork.field h4) (Fork.isCapFree_field h4) ?_ ?_ hne hneg hj
  · rw [pow_mul, neg_sq, Complex.I_sq, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]
    norm_num
  · have hx : (((2 * m + 1 + 1 + 1 : ℕ) : ℝ)) * (typeD (2 * m)).x = π / 2 := by
      simp only [typeD]
      push_cast
      field_simp
      ring
    rw [epsilon_pow, Odd.neg_one_pow ⟨m + 1, by ring⟩,
      show (((2 * m + 1 + 1 + 1 : ℕ) : ℂ)) * (((typeD (2 * m)).x : ℂ) * Complex.I) =
        ((π / 2 : ℝ) : ℂ) * Complex.I by rw [← hx]; push_cast; ring]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
    linear_combination Complex.I_mul_I

/-- The flat fields of `E₆` are as many as the closed walks at its end up to the height `3`. -/
theorem finrank_flat_power_typeE6 {j : ℕ} (hj : j ≤ 3) :
    Module.finrank ℂ (Connection.Flat (Connection.one typeE6.graph) (typeE6.epsilon.power j)) =
      (typeE6.graph.adjMatrix ^ (2 * j)) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have : NeZero (2 * 3) := ⟨by omega⟩
  set η : ℂ := Complex.exp (2 * π * Complex.I / ((3 : ℕ) : ℂ)) with hη
  have hprim : IsPrimitiveRoot η 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hsum : η ^ 2 + η + 1 = 0 := by
    have := hprim.geom_sum_eq_zero (by norm_num)
    simp [Finset.sum_range_succ] at this
    linear_combination this
  have hclimb : ∀ z : Fin (2 + 2 + 1 + 1),
      StringGraph.climb (K := typeE6.graph) 3
        (fun i => ⟨min i (2 + 2 + 1), by omega⟩) z = ![0, 1, 2, z, 2, 1] := by
    intro z
    funext i
    fin_cases i <;> rfl
  obtain ⟨h1, h2⟩ := WalkTable.fieldE6_climb η
  refine typeE6.epsilon.finrank_flat_power_of_capFree typeE6.isConnected
    (typeE6.height 3 (.inr (.inr le_rfl))) (u := fun i => ⟨min i (2 + 2 + 1), by omega⟩) ?_
    (x := (3 : Fin (2 + 2 + 1 + 1))) (y := (5 : Fin (2 + 2 + 1 + 1))) ?_
    (g := WalkTable.fieldE6 η) (WalkTable.isCapFree_fieldE6 hsum) ?_ ?_ ?_ ?_ hj
  · intro i hi
    show armHeight 2 2 (min i (2 + 2 + 1)) = i
    unfold armHeight
    split_ifs <;> omega
  · intro v hv
    exact ((by decide : ∀ v : Fin (2 + 2 + 1 + 1),
      armHeight 2 2 v.val = 3 → v.val = 3 ∨ v.val = 5) v hv).imp Fin.ext Fin.ext
  · rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  · rw [epsilon_pow, show ((-1 : ℂ) ^ (3 + 1)) = 1 by norm_num, one_mul, hη, ← Complex.exp_add,
      show 2 * π * Complex.I / ((3 : ℕ) : ℂ) + ((3 + 1 : ℕ) : ℂ) * ((typeE6.x : ℂ) * Complex.I) =
        π * Complex.I by simp only [typeE6]; push_cast; ring, Complex.exp_pi_mul_I]
  · rw [hclimb]
    exact h1.trans_ne one_ne_zero
  · rw [hclimb, hclimb]
    exact h2.trans (congrArg Neg.neg h1).symm

/-- The flat fields of `E₈` are as many as the closed walks at its end up to the height `5`. -/
theorem finrank_flat_power_typeE8 {j : ℕ} (hj : j ≤ 5) :
    Module.finrank ℂ (Connection.Flat (Connection.one typeE8.graph) (typeE8.epsilon.power j)) =
      (typeE8.graph.adjMatrix ^ (2 * j)) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have : NeZero (2 * 5) := ⟨by omega⟩
  set η : ℂ := Complex.exp (2 * π * Complex.I / ((5 : ℕ) : ℂ)) ^ 2 with hη
  have hprim : IsPrimitiveRoot η 5 :=
    (Complex.isPrimitiveRoot_exp 5 (by norm_num)).pow_of_coprime 2 (by norm_num)
  have hsum : η ^ 4 + η ^ 3 + η ^ 2 + η + 1 = 0 := by
    have := hprim.geom_sum_eq_zero (by norm_num)
    simp [Finset.sum_range_succ] at this
    linear_combination this
  have hclimb : ∀ z : Fin (4 + 2 + 1 + 1),
      StringGraph.climb (K := typeE8.graph) 5
        (fun i => ⟨min i (4 + 2 + 1), by omega⟩) z = ![0, 1, 2, 3, 4, z, 4, 3, 2, 1] := by
    intro z
    funext i
    fin_cases i <;> rfl
  obtain ⟨h1, h2⟩ := WalkTable.fieldE8_climb η
  refine typeE8.epsilon.finrank_flat_power_of_capFree typeE8.isConnected
    (typeE8.height 5 (.inr (.inr le_rfl))) (u := fun i => ⟨min i (4 + 2 + 1), by omega⟩) ?_
    (x := (5 : Fin (4 + 2 + 1 + 1))) (y := (7 : Fin (4 + 2 + 1 + 1))) ?_
    (g := WalkTable.fieldE8 η) (WalkTable.isCapFree_fieldE8 hsum) ?_ ?_ ?_ ?_ hj
  · intro i hi
    show armHeight 4 2 (min i (4 + 2 + 1)) = i
    unfold armHeight
    split_ifs <;> omega
  · intro v hv
    exact ((by decide : ∀ v : Fin (4 + 2 + 1 + 1),
      armHeight 4 2 v.val = 5 → v.val = 5 ∨ v.val = 7) v hv).imp Fin.ext Fin.ext
  · rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  · rw [epsilon_pow, show ((-1 : ℂ) ^ (5 + 1)) = 1 by norm_num, one_mul, hη, ← Complex.exp_nat_mul,
      ← Complex.exp_add,
      show ((2 : ℕ) : ℂ) * (2 * π * Complex.I / ((5 : ℕ) : ℂ)) +
          ((5 + 1 : ℕ) : ℂ) * ((typeE8.x : ℂ) * Complex.I) =
        π * Complex.I by simp only [typeE8]; push_cast; ring, Complex.exp_pi_mul_I]
  · rw [hclimb]
    exact h1.trans_ne one_ne_zero
  · rw [hclimb, hclimb]
    exact h2.trans (congrArg Neg.neg h1).symm

end ArmAngle

/-- The principal graph of a factor in itself is `A₂`. -/
theorem isPrincipalGraph_self_dynkinTypeA_two (hM : M.IsIIOneFactor) :
    VonNeumannAlgebra.IsPrincipalGraph M M (dynkinTypeA 2) := by
  have hidx : VonNeumannAlgebra.jonesIndex M M = 1 := jonesIndex_self hM.2.2
  obtain ⟨V, Γ, hΓ⟩ := exists_isPrincipalGraph_of_jonesIndex_ne_top hM hM le_rfl
    (by rw [hidx]; exact ENNReal.one_ne_top)
  have hfin : SmallNormGraph.Finite Γ.adj :=
    isDynkin_of_jonesIndex_lt_four hΓ (by rw [hidx]; norm_num)
  have := finite_of_isDynkin hfin
  have hnorm : Γ.graphNorm = (threeArmTree 1 0 0).graphNorm := by
    refine (show StrictMono fun a : ℝ≥0∞ => a ^ 2 from
      fun _ _ h => (ENNReal.pow_lt_pow_left_iff two_ne_zero).2 h).injective ?_
    show Γ.graphNorm ^ 2 = (threeArmTree 1 0 0).graphNorm ^ 2
    rw [((sq_graphNorm_le_jonesIndex_of_isPrincipalGraph hM hM le_rfl hΓ.2.2.2.1
      hΓ.2.2.2.2).2 (isFiniteDepth_of_finite hΓ.2.2.2.2)).1, hidx,
      (ArmAngle.typeA 0).graphNorm_threeArmTree]
    simp [ArmAngle.typeA]
  have hangle : ∀ {p q r : ℕ} (A : ArmAngle p q r),
      Γ.UnderlyingIsomorphic (threeArmTree p q r) → A.x = π / 3 := fun A h => by
    have := (graphNorm_eq_of_underlyingIsomorphic h).symm.trans hnorm
    rw [A.eq_of_graphNorm_eq (ArmAngle.typeA 0) this]
    simp [ArmAngle.typeA]
  refine isPrincipalGraph_of_isomorphic hΓ ?_
  rcases SmallNormGraph.Finite.underlyingIsomorphic hfin with
    ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | h | h | h
  · obtain ⟨e, he⟩ := h
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
    · obtain ⟨v, hv⟩ := exists_ne_base hΓ
      exact absurd (e.injective (Fin.ext (by
        have := (e v).isLt
        have := (e Γ.base).isLt
        omega))) hv
    · have hswap : ∀ a b : Fin (2 - 1 + 1), (dynkinTypeA 2).adj (Equiv.swap 0 1 a)
          (Equiv.swap 0 1 b) = (dynkinTypeA 2).adj a b := by decide
      have hbase : e Γ.base = 0 ∨ e Γ.base = 1 := by
        generalize e Γ.base = b
        revert b
        decide
      rcases hbase with h0 | h0
      · exact ⟨e, h0, he⟩
      · exact ⟨e.trans (Equiv.swap 0 1), by simp [h0]; rfl,
          fun v w => (hswap _ _).trans (he v w)⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      obtain ⟨d, -, hd⟩ := dynkinTypeA_isomorphic_threeArm (m + 3)
      have := hangle (ArmAngle.typeA (m + 1)) ⟨e.trans d, fun v w => (hd _ _).trans (he v w)⟩
      simp only [ArmAngle.typeA] at this
      field_simp at this
      push_cast at this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have := hangle (ArmAngle.typeD m) h
    simp only [ArmAngle.typeD] at this
    field_simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · have := hangle ArmAngle.typeE6 h
    simp only [ArmAngle.typeE6] at this
    linarith [Real.pi_pos]
  · have := hangle ArmAngle.typeE7 h
    simp only [ArmAngle.typeE7] at this
    linarith [Real.pi_pos]
  · have := hangle ArmAngle.typeE8 h
    simp only [ArmAngle.typeE8] at this
    linarith [Real.pi_pos]

/-- **Existence for `Aₙ`.** Every hyperfinite factor of type II₁ has, for `n ≥ 2`, a subfactor
with principal graph `Aₙ` pointed at an end. -/
theorem exists_isPrincipalGraph_dynkinTypeA (R : VonNeumannAlgebra H) (hR : R.IsIIOneFactor)
    (hyp : R.IsHyperfiniteB) {n : ℕ} (hn : 2 ≤ n) :
    ∃ N, VonNeumannAlgebra.IsPrincipalGraph N R (dynkinTypeA n) := by
  obtain rfl | ⟨m, rfl⟩ : n = 2 ∨ ∃ m, n = m + 3 := by
    rcases Nat.lt_or_ge n 3 with h | h
    exacts [.inl (by omega), .inr ⟨n - 3, by omega⟩]
  · exact ⟨R, isPrincipalGraph_self_dynkinTypeA_two hR⟩
  have hx : (ArmAngle.typeA (m + 1)).x < π / 3 := by
    simp only [ArmAngle.typeA]
    gcongr
    push_cast
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨H', _, _, _, N, M, V, Γ, hypM, hΓ, hfin, -, hwalk⟩ :=
    (ArmAngle.typeA (m + 1)).exists_subfactor.{0} (by omega) hx
      fun j _ _ => (ArmAngle.typeA (m + 1)).finrank_flat_power_path j
  have hiso : Γ.Isomorphic (dynkinTypeA (m + 3)) :=
    isomorphic_dynkinTypeA_of_walkCount hfin hn fun j h1 h2 => by
      obtain ⟨e, he, hadj⟩ := dynkinTypeA_isomorphic_threeArm (m + 3)
      rw [hwalk j h1 (by omega)]
      show (threeArmTree (m + 3 - 1) 0 0).walkCount (2 * j)
        (threeArmTree (m + 3 - 1) 0 0).base = _
      rw [← he]
      exact (dynkinTypeA (m + 3)).walkCount_congr _ e he hadj _ _
  obtain ⟨P, -, hP⟩ :=
    (isPrincipalGraph_of_isomorphic hΓ hiso).exists_of_isHyperfiniteB hypM R hR hyp
  exact ⟨P, hP⟩

/-- **Existence for `D₂ₙ`.** Every hyperfinite factor of type II₁ has, for `n ≥ 2`, a subfactor
with principal graph `D₂ₙ` pointed at the far end of the path. -/
theorem exists_isPrincipalGraph_dynkinTypeD (R : VonNeumannAlgebra H) (hR : R.IsIIOneFactor)
    (hyp : R.IsHyperfiniteB) {n : ℕ} (hn : 2 ≤ n) :
    ∃ N, VonNeumannAlgebra.IsPrincipalGraph N R (dynkinTypeD (2 * n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hp : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
  have hx : (ArmAngle.typeD (2 * m)).x < π / 3 := by
    simp only [ArmAngle.typeD]
    gcongr
    linarith [(Nat.cast_nonneg (2 * m) : (0 : ℝ) ≤ (2 * m : ℕ))]
  obtain ⟨H', _, _, _, N, M, V, Γ, hypM, hΓ, hfin, hnorm, hwalk⟩ :=
    (ArmAngle.typeD (2 * m)).exists_subfactor.{0} (by omega) hx
      fun j _ hj => ArmAngle.finrank_flat_power_fork m hj
  have hiso : Γ.Isomorphic (dynkinTypeD (2 * (m + 2))) := by
    refine isomorphic_dynkinTypeD_of_walkCount hfin hn ?_ fun j h1 h2 => ?_
    · show Γ.graphNorm = (threeArmTree (2 * (m + 2) - 3) 1 1).graphNorm
      rw [hp]
      exact hnorm
    · show _ = (threeArmTree (2 * (m + 2) - 3) 1 1).walkCount (2 * j)
        (threeArmTree (2 * (m + 2) - 3) 1 1).base
      rw [hp]
      exact hwalk j h1 (by omega)
  obtain ⟨P, -, hP⟩ :=
    (isPrincipalGraph_of_isomorphic hΓ hiso).exists_of_isHyperfiniteB hypM R hR hyp
  exact ⟨P, hP⟩

/-- **Existence for `E₆` and `E₈`.** For `n = 6, 8` some subfactor of a hyperfinite factor of type
II₁ has principal graph `Eₙ` pointed at the end of a longest arm. -/
theorem exists_isPrincipalGraph_dynkinTypeE {n : ℕ} (hn : n = 6 ∨ n = 8) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H),
      M.IsHyperfiniteB ∧ VonNeumannAlgebra.IsPrincipalGraph N M (dynkinTypeE n) := by
  rcases hn with rfl | rfl
  · obtain ⟨H, _, _, _, N, M, V, Γ, hyp, hΓ, hfin, hnorm, hwalk⟩ :=
      ArmAngle.typeE6.exists_subfactor.{u} (by omega)
        (by simp only [ArmAngle.typeE6]; linarith [Real.pi_pos])
        fun j _ hj => ArmAngle.finrank_flat_power_typeE6 hj
    exact ⟨H, _, _, _, N, M, hyp, isPrincipalGraph_of_isomorphic hΓ
      (isomorphic_dynkinTypeE_six_of_walkCount hfin hnorm hwalk)⟩
  · obtain ⟨H, _, _, _, N, M, V, Γ, hyp, hΓ, hfin, hnorm, hwalk⟩ :=
      ArmAngle.typeE8.exists_subfactor.{u} (by omega)
        (by simp only [ArmAngle.typeE8]; linarith [Real.pi_pos])
        fun j _ hj => ArmAngle.finrank_flat_power_typeE8 hj
    exact ⟨H, _, _, _, N, M, hyp, isPrincipalGraph_of_isomorphic hΓ
      (isomorphic_dynkinTypeE_eight_of_walkCount hfin hnorm hwalk)⟩

end Subfactor
