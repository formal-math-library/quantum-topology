import Canon.Skein.Teichmuller.Higher.Snake
import Mathlib.Tactic.Linarith

noncomputable section

namespace HigherTeichmuller.SnakeNonGenericWidening

open HigherTeichmuller

/-- `u₀ = (1, 0, 0)`. -/
def u₀ : Fin 3 → ℚ := ![1, 0, 0]
/-- `u₁ = (0, 1, 0)`. -/
def u₁ : Fin 3 → ℚ := ![0, 1, 0]
/-- `u₂ = (0, 0, 1)`. -/
def u₂ : Fin 3 → ℚ := ![0, 0, 1]

/-- Three flags of `ℚ³` on frames: `A` on `(u₀, u₁, u₂)`, `B` on `(u₂, u₁, u₀)`, `C` on
`(u₀ + u₂, u₀ + u₁, u₀)`. -/
def flagsNG : Fin 3 → Fin 3 → Fin 3 → ℚ :=
  ![![u₀, u₁, u₂], ![u₂, u₁, u₀], ![u₀ + u₂, u₀ + u₁, u₀]]

/-- The snake from `A` going twice towards `B`, `m = 3`. -/
def sBB : Snake 2 where
  corner := 0
  vertex := ![Pi.single 0 2, Pi.single 0 1 + Pi.single 1 1, Pi.single 1 2]
  turn := ![1, 1]
  vertex_zero := rfl
  turn_ne := by decide
  vertex_succ := by decide

/-- `u₀` lies on the line `V_{2,0,0} = A_1`. -/
theorem u₀_mem : u₀ ∈ snakeLine ℚ flagsNG ![2, 0, 0] := by
  rw [snakeLine, Submodule.mem_iInf]
  intro i
  fin_cases i
  · exact Submodule.subset_span ⟨0, by simp, rfl⟩
  · exact Submodule.subset_span ⟨2, by simp, rfl⟩
  · exact Submodule.subset_span ⟨2, by simp, rfl⟩

/-- `V_{1,1,0} = A_2 ∩ B_2 = ⟨u₁⟩`. -/
theorem snakeLine_one_one_zero : snakeLine ℚ flagsNG ![1, 1, 0] = Submodule.span ℚ {u₁} := by
  unfold snakeLine
  apply le_antisymm
  · intro v hv
    rw [Submodule.mem_iInf] at hv
    have hA : v 2 = 0 := by
      have hle : Submodule.span ℚ (flagsNG 0 '' {j | (j : ℕ) + (![1, 1, 0] : Fin 3 → ℕ) 0 ≤ 2}) ≤
          LinearMap.ker (LinearMap.proj 2 : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        fin_cases j
        · simp [flagsNG, u₀]
        · simp [flagsNG, u₁]
        · simp at hj
      simpa using hle (hv 0)
    have hB : v 0 = 0 := by
      have hle : Submodule.span ℚ (flagsNG 1 '' {j | (j : ℕ) + (![1, 1, 0] : Fin 3 → ℕ) 1 ≤ 2}) ≤
          LinearMap.ker (LinearMap.proj 0 : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        fin_cases j
        · simp [flagsNG, u₂]
        · simp [flagsNG, u₁]
        · simp at hj
      simpa using hle (hv 1)
    rw [Submodule.mem_span_singleton]
    refine ⟨v 1, funext fun k => ?_⟩
    fin_cases k <;> simp [u₁, hA, hB]
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_iInf]
    intro i
    fin_cases i
    · exact Submodule.subset_span ⟨1, by simp, rfl⟩
    · exact Submodule.subset_span ⟨1, by simp, rfl⟩
    · have e : u₁ = flagsNG 2 1 - flagsNG 2 2 := by
        funext t; fin_cases t <;> simp [flagsNG, u₀, u₁]
      rw [e]
      exact sub_mem (Submodule.subset_span ⟨1, by simp, rfl⟩)
        (Submodule.subset_span ⟨2, by simp, rfl⟩)

/-- `V_{1,0,1} = A_2 ∩ C_2 = ⟨u₀ + u₁⟩`. -/
theorem snakeLine_one_zero_one :
    snakeLine ℚ flagsNG ![1, 0, 1] = Submodule.span ℚ {u₀ + u₁} := by
  unfold snakeLine
  apply le_antisymm
  · intro v hv
    rw [Submodule.mem_iInf] at hv
    have hA : v 2 = 0 := by
      have hle : Submodule.span ℚ (flagsNG 0 '' {j | (j : ℕ) + (![1, 0, 1] : Fin 3 → ℕ) 0 ≤ 2}) ≤
          LinearMap.ker (LinearMap.proj 2 : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        fin_cases j
        · simp [flagsNG, u₀]
        · simp [flagsNG, u₁]
        · simp at hj
      simpa using hle (hv 0)
    have hC : v 0 - v 1 - v 2 = 0 := by
      have hle : Submodule.span ℚ (flagsNG 2 '' {j | (j : ℕ) + (![1, 0, 1] : Fin 3 → ℕ) 2 ≤ 2}) ≤
          LinearMap.ker ((LinearMap.proj 0 : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) - LinearMap.proj 1 -
            LinearMap.proj 2) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        fin_cases j
        · simp [flagsNG, u₀, u₂]
        · simp [flagsNG, u₀, u₁]
        · simp at hj
      simpa using hle (hv 2)
    rw [Submodule.mem_span_singleton]
    refine ⟨v 0, funext fun k => ?_⟩
    fin_cases k
    · simp [u₀, u₁]
    · simp [u₀, u₁]; linarith
    · simp [u₀, u₁, hA]
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_iInf]
    intro i
    fin_cases i
    · exact add_mem (Submodule.subset_span ⟨0, by simp, rfl⟩)
        (Submodule.subset_span ⟨1, by simp, rfl⟩)
    · exact add_mem (Submodule.subset_span ⟨2, by simp, rfl⟩)
        (Submodule.subset_span ⟨1, by simp, rfl⟩)
    · exact Submodule.subset_span ⟨1, by simp, rfl⟩

/-- `V_{0,2,0} = B_1 = ⟨u₂⟩`. -/
theorem snakeLine_zero_two_zero : snakeLine ℚ flagsNG ![0, 2, 0] = Submodule.span ℚ {u₂} := by
  unfold snakeLine
  apply le_antisymm
  · refine (iInf_le _ 1).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    fin_cases j
    · exact Submodule.subset_span rfl
    · simp at hj
    · simp at hj
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_iInf]
    intro i
    fin_cases i
    · exact Submodule.subset_span ⟨2, by simp, rfl⟩
    · exact Submodule.subset_span ⟨0, by simp, rfl⟩
    · have e : u₂ = flagsNG 2 0 - flagsNG 2 2 := by
        funext t; fin_cases t <;> simp [flagsNG, u₀, u₂]
      rw [e]
      exact sub_mem (Submodule.subset_span ⟨0, by simp, rfl⟩)
        (Submodule.subset_span ⟨2, by simp, rfl⟩)

/-- `V_{0,1,1} = B_2 ∩ C_2 = ⟨u₂ − u₁⟩`. -/
theorem snakeLine_zero_one_one :
    snakeLine ℚ flagsNG ![0, 1, 1] = Submodule.span ℚ {u₂ - u₁} := by
  unfold snakeLine
  apply le_antisymm
  · intro v hv
    rw [Submodule.mem_iInf] at hv
    have hB : v 0 = 0 := by
      have hle : Submodule.span ℚ (flagsNG 1 '' {j | (j : ℕ) + (![0, 1, 1] : Fin 3 → ℕ) 1 ≤ 2}) ≤
          LinearMap.ker (LinearMap.proj 0 : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        fin_cases j
        · simp [flagsNG, u₂]
        · simp [flagsNG, u₁]
        · simp at hj
      simpa using hle (hv 1)
    have hC : v 0 - v 1 - v 2 = 0 := by
      have hle : Submodule.span ℚ (flagsNG 2 '' {j | (j : ℕ) + (![0, 1, 1] : Fin 3 → ℕ) 2 ≤ 2}) ≤
          LinearMap.ker ((LinearMap.proj 0 : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) - LinearMap.proj 1 -
            LinearMap.proj 2) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        fin_cases j
        · simp [flagsNG, u₀, u₂]
        · simp [flagsNG, u₀, u₁]
        · simp at hj
      simpa using hle (hv 2)
    rw [Submodule.mem_span_singleton]
    refine ⟨v 2, funext fun k => ?_⟩
    fin_cases k
    · simp [u₁, u₂, hB]
    · simp [u₁, u₂]; linarith
    · simp [u₁, u₂]
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_iInf]
    intro i
    fin_cases i
    · exact sub_mem (Submodule.subset_span ⟨2, by simp, rfl⟩)
        (Submodule.subset_span ⟨1, by simp, rfl⟩)
    · exact sub_mem (Submodule.subset_span ⟨0, by simp, rfl⟩)
        (Submodule.subset_span ⟨1, by simp, rfl⟩)
    · have e : u₂ - u₁ = flagsNG 2 0 - flagsNG 2 1 := by
        funext t; fin_cases t <;> simp [flagsNG, u₀, u₁, u₂]
      rw [e]
      exact sub_mem (Submodule.subset_span ⟨0, by simp, rfl⟩)
        (Submodule.subset_span ⟨1, by simp, rfl⟩)

/-- The first step of the snake, the side `(2, 0, 0) → (1, 1, 0)` of the grey triangle
`(1, 0, 0)`: from `u₀` the unique `w ∈ V_{1,1,0}` with `u₀ + w ∈ V_{1,0,1}` is `u₁`. -/
theorem greySideFrame_first : greySideFrame ℚ ![1, 0, 0] flagsNG 0 1 u₀ 1 = u₁ := by
  unfold greySideFrame
  dsimp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hv : (![1, 0, 0] : Fin 3 → ℕ) + Pi.single (1 : Fin 3) 1 = ![1, 1, 0] := by decide
  have hu : (![1, 0, 0] : Fin 3 → ℕ) + Pi.single (-((0 : Fin 3) + 1)) 1 = ![1, 0, 1] := by
    decide
  have hσ : ¬ ((1 : Fin 3) = 0 + 2) := by decide
  refine (dif_pos ?c).trans ?_
  · refine ⟨u₁, ?_, ?_⟩
    · rw [hv, snakeLine_one_one_zero]; exact Submodule.mem_span_singleton_self _
    · rw [hu, if_neg hσ, one_smul, snakeLine_one_zero_one]
      exact Submodule.mem_span_singleton_self _
  generalize_proofs _ hp
  obtain ⟨h1, h2⟩ := hp.choose_spec
  generalize hp.choose = w at h1 h2 ⊢
  rw [hv, snakeLine_one_one_zero] at h1
  rw [hu, if_neg hσ, one_smul, snakeLine_one_zero_one] at h2
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
  have h0 := congrFun hd 0
  have h1 := congrFun hd 1
  simp [u₀, u₁] at h0 h1
  funext t
  fin_cases t
  · simp [u₁]
  · simp [u₁]; linarith
  · simp [u₁]

/-- The second step, the side `(1, 1, 0) → (0, 2, 0)` of the grey triangle `(0, 1, 0)`: from
`u₁` the unique `w ∈ V_{0,2,0}` with `u₁ + w ∈ V_{0,1,1}` is `−u₂`. -/
theorem greySideFrame_second : greySideFrame ℚ ![0, 1, 0] flagsNG 0 1 u₁ 1 = -u₂ := by
  unfold greySideFrame
  dsimp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hv : (![0, 1, 0] : Fin 3 → ℕ) + Pi.single (1 : Fin 3) 1 = ![0, 2, 0] := by decide
  have hu : (![0, 1, 0] : Fin 3 → ℕ) + Pi.single (-((0 : Fin 3) + 1)) 1 = ![0, 1, 1] := by
    decide
  have hσ : ¬ ((1 : Fin 3) = 0 + 2) := by decide
  refine (dif_pos ?c).trans ?_
  · refine ⟨-u₂, ?_, ?_⟩
    · rw [hv, snakeLine_zero_two_zero]; exact neg_mem (Submodule.mem_span_singleton_self _)
    · rw [hu, if_neg hσ, one_smul, snakeLine_zero_one_one, ← sub_eq_add_neg,
        show u₁ - u₂ = -(u₂ - u₁) by abel]
      exact neg_mem (Submodule.mem_span_singleton_self _)
  generalize_proofs _ hp
  obtain ⟨h1, h2⟩ := hp.choose_spec
  generalize hp.choose = w at h1 h2 ⊢
  rw [hv, snakeLine_zero_two_zero] at h1
  rw [hu, if_neg hσ, one_smul, snakeLine_zero_one_one] at h2
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
  have h1 := congrFun hd 1
  have h2 := congrFun hd 2
  simp [u₁, u₂] at h1 h2
  funext t
  fin_cases t
  · simp [u₂]
  · simp [u₂]
  · simp [u₂]; linarith

/-- The vectors of the snake from `u₀` are `(u₀, u₁, −u₂)`. -/
theorem frame_sBB : sBB.frame ℚ flagsNG u₀ = ![u₀, u₁, -u₂] := by
  have e1 : sBB.frame ℚ flagsNG u₀ 1 = u₁ := by
    show greySideFrame ℚ (sBB.vertex (Fin.castSucc 0) - Pi.single sBB.corner 1) flagsNG
      sBB.corner (sBB.turn 0) u₀ 1 = u₁
    have e : sBB.vertex (Fin.castSucc 0) - Pi.single sBB.corner 1 = ![1, 0, 0] := by decide
    rw [e]
    exact greySideFrame_first
  funext i
  fin_cases i
  · rfl
  · exact e1
  · show greySideFrame ℚ (sBB.vertex (Fin.castSucc 1) - Pi.single sBB.corner 1) flagsNG
      sBB.corner (sBB.turn 1) (sBB.frame ℚ flagsNG u₀ (Fin.castSucc 1)) 1 = -u₂
    have e : sBB.vertex (Fin.castSucc 1) - Pi.single sBB.corner 1 = ![0, 1, 0] := by decide
    have e' : sBB.frame ℚ flagsNG u₀ (Fin.castSucc 1) = u₁ := e1
    rw [e, e']
    exact greySideFrame_second

/-- The start `u₀` lies on the line at the snake's first vertex. -/
theorem u₀_mem_start : u₀ ∈ snakeLine ℚ flagsNG (sBB.vertex 0) := by
  rw [show sBB.vertex 0 = ![2, 0, 0] by decide]
  exact u₀_mem

/-- The vectors of the snake are linearly independent. -/
theorem frame_linearIndependent : LinearIndependent ℚ (sBB.frame ℚ flagsNG u₀) := by
  rw [frame_sBB, Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp [Fin.sum_univ_three, u₀, u₁, u₂] at h0 h1 h2
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The vectors of the snake span `ℚ³`. -/
theorem frame_span : ⊤ ≤ Submodule.span ℚ (Set.range (sBB.frame ℚ flagsNG u₀)) := by
  rw [frame_sBB]
  intro v _
  have e : v = v 0 • u₀ + v 1 • u₁ + (-v 2) • (-u₂) := by
    funext t; fin_cases t <;> simp [u₀, u₁, u₂]
  rw [e]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

/-- The declaration at the instance: the projective basis of the snake is the class of a basis
whose vectors are `(u₀, u₁, −u₂)`. -/
theorem projectiveBasis_nonGeneric : ∃ b : Module.Basis (Fin 3) ℚ (Fin 3 → ℚ),
    ⇑b = ![u₀, u₁, -u₂] ∧
      sBB.projectiveBasis flagsNG u₀ u₀_mem_start frame_linearIndependent frame_span =
        Quotient.mk'' b :=
  ⟨Module.Basis.mk frame_linearIndependent frame_span, by
    rw [Module.Basis.coe_mk, frame_sBB], rfl⟩

/-- The source's assumption fails at the instance: the first vectors of the three frames, which
span the lines `A_1, B_1, C_1`, are linearly dependent (`u₀ + u₂ − (u₀ + u₂) = 0`), so the
three lines do not span `ℚ³` and the triple of flags is not generic. -/
theorem not_generic : ¬ LinearIndependent ℚ ![flagsNG 0 0, flagsNG 1 0, flagsNG 2 0] := by
  intro h
  rw [Fintype.linearIndependent_iff] at h
  have := h ![1, 1, -1] (by
    funext t; fin_cases t <;> simp [Fin.sum_univ_three, flagsNG, u₀, u₂]) 0
  simp at this

/-- Each of the three frames is a basis: the flags are flags. Linear independence is shown for `C`,
the one that
breaks genericity. -/
theorem linearIndependent_frameC : LinearIndependent ℚ (flagsNG 2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp [Fin.sum_univ_three, flagsNG, u₀, u₁, u₂] at h0 h1 h2
  intro i
  fin_cases i
  · simpa using h2
  · simpa using h1
  · simp; linarith

end HigherTeichmuller.SnakeNonGenericWidening
