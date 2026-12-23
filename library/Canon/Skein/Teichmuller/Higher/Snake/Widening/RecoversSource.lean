import Canon.Skein.Teichmuller.Higher.Snake.Sanity

noncomputable section
open Matrix HigherTeichmuller TrivalentRibbonGraph

namespace HigherTeichmuller.SnakeSanity

/-- The second vector of `greySideFrame` satisfies the condition of its side (`w ∈ V_{t+eⱼ}`, and
`v − w` or `v + w ∈ V₃` according to the side's orientation)
exactly when some vector does. So the fallback `0` is taken only where no such vector exists.
See more: fock-goncharov-moduli-local-systems, §9, unnumbered (Figure 9.10).
Catalogue: qt-con-projective-basis-of-v-associated-to-a-snake. -/
theorem greySideFrame_spec_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (t : Fin 3 → ℕ) (x : Fin 3 → Fin (n + 1) → V) (i j : Fin 3) (v : V) :
    (greySideFrame K t x i j v 1 ∈ snakeLine K x (t + Pi.single j 1) ∧
        v + (if j = i + 2 then (-1 : K) else 1) • greySideFrame K t x i j v 1 ∈
          snakeLine K x (t + Pi.single (-(i + j)) 1)) ↔
      ∃ w ∈ snakeLine K x (t + Pi.single j 1),
        v + (if j = i + 2 then (-1 : K) else 1) • w ∈
          snakeLine K x (t + Pi.single (-(i + j)) 1) := by
  refine ⟨fun h => ⟨_, h⟩, fun h => ?_⟩
  have e : greySideFrame K t x i j v 1 = h.choose := by
    unfold greySideFrame
    dsimp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact dif_pos h
  rw [e]
  exact h.choose_spec

/-- Where the printed choice exists and is unique, `greySideFrame` is the printed pair `(v, w₀)`.
The source's regime (generic flags, `v ≠ 0` on the line
`V_{t+eᵢ}`, `i ≠ j`) gives existence and uniqueness.
See more: fock-goncharov-moduli-local-systems, §9, unnumbered (Figure 9.10).
Catalogue: qt-con-projective-basis-of-v-associated-to-a-snake. -/
theorem greySideFrame_eq_of_unique {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (t : Fin 3 → ℕ) (x : Fin 3 → Fin (n + 1) → V) (i j : Fin 3) (v w₀ : V)
    (h₀ : w₀ ∈ snakeLine K x (t + Pi.single j 1) ∧
      v + (if j = i + 2 then (-1 : K) else 1) • w₀ ∈ snakeLine K x (t + Pi.single (-(i + j)) 1))
    (hu : ∀ w, w ∈ snakeLine K x (t + Pi.single j 1) ∧
      v + (if j = i + 2 then (-1 : K) else 1) • w ∈ snakeLine K x (t + Pi.single (-(i + j)) 1) →
        w = w₀) :
    greySideFrame K t x i j v = ![v, w₀] := by
  funext k
  fin_cases k
  · rfl
  · show greySideFrame K t x i j v 1 = w₀
    exact hu _ ((greySideFrame_spec_iff t x i j v).2 ⟨w₀, h₀⟩)

/-- Each step of `Snake.frame` meets the printed clause of its edge (`v_{k+1}` on the line of the
next vertex of the snake, `v_k ∓ v_{k+1}` on the third vertex of the grey triangle) exactly when
some vector does.
See more: fock-goncharov-moduli-local-systems, §9, unnumbered (Figure 9.10).
Catalogue: qt-con-projective-basis-of-v-associated-to-a-snake. -/
theorem frame_succ_spec_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (s : Snake n) (x : Fin 3 → Fin (n + 1) → V) (v₁ : V) (k : Fin n) :
    (s.frame K x v₁ k.succ ∈ snakeLine K x (s.vertex k.succ) ∧
        s.frame K x v₁ k.castSucc +
            (if s.turn k = s.corner + 2 then (-1 : K) else 1) • s.frame K x v₁ k.succ ∈
          snakeLine K x (s.vertex k.castSucc - Pi.single s.corner 1 +
            Pi.single (-(s.corner + s.turn k)) 1)) ↔
      ∃ w ∈ snakeLine K x (s.vertex k.succ),
        s.frame K x v₁ k.castSucc + (if s.turn k = s.corner + 2 then (-1 : K) else 1) • w ∈
          snakeLine K x (s.vertex k.castSucc - Pi.single s.corner 1 +
            Pi.single (-(s.corner + s.turn k)) 1) := by
  have hv : s.vertex k.castSucc - Pi.single s.corner 1 + Pi.single (s.turn k) 1 =
      s.vertex k.succ := by
    funext c
    have h := congrFun (s.vertex_succ k) c
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] at h ⊢
    by_cases hc : c = s.corner
    · subst hc
      have hd : ¬ s.corner = s.turn k := fun e => s.turn_ne k e.symm
      simp only [hd, if_true, if_false] at h ⊢
      omega
    · by_cases hd : c = s.turn k
      · subst hd
        simp only [hc, if_true, if_false] at h ⊢
        omega
      · simp only [hc, hd, if_false] at h ⊢
        omega
  have hf : s.frame K x v₁ k.succ = greySideFrame K (s.vertex k.castSucc - Pi.single s.corner 1)
      x s.corner (s.turn k) (s.frame K x v₁ k.castSucc) 1 := rfl
  rw [hf, ← hv]
  exact greySideFrame_spec_iff _ _ _ _ _

/-- The binders of `Snake.projectiveBasis` force `v₁ ≠ 0`: a
linearly independent frame has a nonzero first vector, and the first vector of `Snake.frame`
is `v₁`.
See more: fock-goncharov-moduli-local-systems, §9, unnumbered (Figure 9.10).
Catalogue: qt-con-projective-basis-of-v-associated-to-a-snake. -/
theorem frame_first_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (s : Snake n) (x : Fin 3 → Fin (n + 1) → V) (v₁ : V)
    (hli : LinearIndependent K (s.frame K x v₁)) : v₁ ≠ 0 :=
  hli.ne_zero 0

/-- At the printed generic triple `A = ⟨e₀⟩`, `B = ⟨e₁⟩`, `C = ⟨e₀ + e₁⟩` of `ℚ²`
(FG §9.8, `m = 2`): for every `v₁ = c • e₀`, `c ≠ 0` (all the nonzero vectors of `V_{w₀} = A¹`, not
proved here), the binders of
`Snake.projectiveBasis` are met and the snake `AB` gives the class of the standard basis.
See more: fock-goncharov-moduli-local-systems, §9, unnumbered (Figure 9.10).
Catalogue: qt-con-projective-basis-of-v-associated-to-a-snake. -/
theorem projectiveBasis_AB_eq (c : ℚ) (hc : c ≠ 0) :
    sAB.projectiveBasis flagsABC (c • e₀) (smul_e₀_mem c) (frame_AB_linearIndependent c hc)
      (frame_AB_span c hc) = Quotient.mk'' b₀ := by
  unfold Snake.projectiveBasis
  refine Quotient.sound' ⟨Units.mk0 c hc, Module.Basis.eq_of_apply_eq fun i => ?_⟩
  rw [Module.Basis.smul_apply, Module.Basis.mk_apply, frame_AB_smul]
  fin_cases i <;> funext k <;> fin_cases k <;> simp [e₀, e₁, Units.smul_def]

/-- Probe outside the source's input: from `v₁ = e₁`, off the line `V_{w₀} = ⟨e₀⟩`, the snake
`AB` (flags `A = ⟨e₀⟩`, `B = ⟨e₁⟩`, `C = ⟨e₀ + e₁⟩`) has the vectors `(e₁, −e₁)`, which
are linearly dependent: no projective basis comes of it.
See more: fock-goncharov-moduli-local-systems, §9, unnumbered (Figure 9.10).
Catalogue: qt-con-projective-basis-of-v-associated-to-a-snake. -/
theorem frame_AB_off_line :
    sAB.frame ℚ flagsABC e₁ = ![e₁, -e₁] ∧ ¬ LinearIndependent ℚ (sAB.frame ℚ flagsABC e₁) := by
  have hf : sAB.frame ℚ flagsABC e₁ = ![e₁, -e₁] := by
    funext i
    fin_cases i
    · rfl
    · show greySideFrame ℚ (sAB.vertex (Fin.castSucc 0) - Pi.single sAB.corner 1) flagsABC
        sAB.corner (sAB.turn 0) e₁ 1 = -e₁
      have e : sAB.vertex (Fin.castSucc 0) - Pi.single sAB.corner 1 = 0 := by decide
      rw [e]
      have hv : (0 : Fin 3 → ℕ) + Pi.single (1 : Fin 3) 1 = ![0, 1, 0] := by decide
      have hu : (0 : Fin 3 → ℕ) + Pi.single (-((0 : Fin 3) + 1)) 1 = ![0, 0, 1] := by decide
      have hσ : ¬ ((1 : Fin 3) = 0 + 2) := by decide
      refine congrFun (greySideFrame_eq_of_unique (K := ℚ) 0 flagsABC 0 1 e₁ (-e₁) ?_ ?_) 1
      · rw [hv, hu, if_neg hσ, one_smul, snakeLine_B, snakeLine_C, add_neg_cancel]
        exact ⟨neg_mem (Submodule.mem_span_singleton_self _), zero_mem _⟩
      · rintro w ⟨h1, h2⟩
        rw [hv, snakeLine_B] at h1
        rw [hu, if_neg hσ, one_smul, snakeLine_C] at h2
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
        obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
        have h0 := congrFun hd 0
        have h1 := congrFun hd 1
        simp [e₀, e₁] at h0 h1
        funext t
        fin_cases t
        · simp [e₁]
        · simp [e₁]; linarith
  refine ⟨hf, fun h => ?_⟩
  rw [hf, LinearIndependent.pair_iff] at h
  exact one_ne_zero (h 1 1 (by simp)).1

/-- Flags of `ℚ²` off generic position: `A = B = ⟨e₀⟩`, `C = ⟨e₀ + e₁⟩`, on frames.

See more: fock-goncharov-moduli-local-systems, §9, unnumbered (Figure 9.10).
Catalogue: qt-con-projective-basis-of-v-associated-to-a-snake. -/
def flagsAeqB : Fin 3 → Fin 2 → Fin 2 → ℚ := ![![e₀, e₁], ![e₀, e₁], ![e₀ + e₁, e₀]]

/-- Probe outside the source's regime (`A = B`, not generic): the snake `AB` from `v₁ = e₀`, which
lies on `V_{w₀}`, has the vectors `(e₀, −e₀)`, which are linearly dependent, so the binder
`hli` of `Snake.projectiveBasis` cannot be met and no class is formed there.
See more: fock-goncharov-moduli-local-systems, §9, unnumbered (Figure 9.10).
Catalogue: qt-con-projective-basis-of-v-associated-to-a-snake. -/
theorem frame_AB_not_generic :
    sAB.frame ℚ flagsAeqB e₀ = ![e₀, -e₀] ∧ ¬ LinearIndependent ℚ (sAB.frame ℚ flagsAeqB e₀) := by
  have hB : snakeLine ℚ flagsAeqB ![0, 1, 0] ≤ Submodule.span ℚ {e₀} := by
    unfold snakeLine
    refine (iInf_le _ 1).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    fin_cases j
    · exact Submodule.subset_span rfl
    · simp at hj
  have hC : snakeLine ℚ flagsAeqB ![0, 0, 1] ≤ Submodule.span ℚ {e₀ + e₁} := by
    unfold snakeLine
    refine (iInf_le _ 2).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    fin_cases j
    · exact Submodule.subset_span rfl
    · simp at hj
  have hB' : e₀ ∈ snakeLine ℚ flagsAeqB ![0, 1, 0] := by
    unfold snakeLine
    rw [Submodule.mem_iInf]
    intro i
    fin_cases i
    · exact Submodule.subset_span ⟨0, by simp, rfl⟩
    · exact Submodule.subset_span ⟨0, by simp, rfl⟩
    · exact Submodule.subset_span ⟨1, by simp, rfl⟩
  have hf : sAB.frame ℚ flagsAeqB e₀ = ![e₀, -e₀] := by
    funext i
    fin_cases i
    · rfl
    · show greySideFrame ℚ (sAB.vertex (Fin.castSucc 0) - Pi.single sAB.corner 1) flagsAeqB
        sAB.corner (sAB.turn 0) e₀ 1 = -e₀
      have e : sAB.vertex (Fin.castSucc 0) - Pi.single sAB.corner 1 = 0 := by decide
      rw [e]
      have hv : (0 : Fin 3 → ℕ) + Pi.single (1 : Fin 3) 1 = ![0, 1, 0] := by decide
      have hu : (0 : Fin 3 → ℕ) + Pi.single (-((0 : Fin 3) + 1)) 1 = ![0, 0, 1] := by decide
      have hσ : ¬ ((1 : Fin 3) = 0 + 2) := by decide
      refine congrFun (greySideFrame_eq_of_unique (K := ℚ) 0 flagsAeqB 0 1 e₀ (-e₀) ?_ ?_) 1
      · rw [hv, hu, if_neg hσ, one_smul, add_neg_cancel]
        exact ⟨neg_mem hB', zero_mem _⟩
      · rintro w ⟨h1, h2⟩
        rw [hv] at h1
        rw [hu, if_neg hσ, one_smul] at h2
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hB h1)
        obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (hC h2)
        have h0 := congrFun hd 0
        have h1 := congrFun hd 1
        simp [e₀, e₁] at h0 h1
        funext t
        fin_cases t
        · simp [e₀]; linarith
        · simp [e₀]
  refine ⟨hf, fun h => ?_⟩
  rw [hf, LinearIndependent.pair_iff] at h
  exact one_ne_zero (h 1 1 (by simp)).1

/-- The `b`-step of `Δ` from `(v, (i, j))` coincides with the `a`-step (the fallback, a return to
the same hexagon) exactly when the half-edge `(v, if j = i + 1 then i else j)` that it crosses is a
leg (`pair` fixes it), off the source's regime: along every inner half-edge it differs from the
`a`-step.
See more: fock-goncharov-moduli-local-systems, §9.10, unnumbered, p. 145.
Catalogue: qt-con-the-graph-and-the-path-holonomy-m-p-on-it. -/
theorem deltaStep_b_eq_a_iff (Γ : TrivalentRibbonGraph) (v : Γ.Vertex) (i j : Fin 3)
    (h : i ≠ j) :
    Γ.deltaStep (v, ⟨(i, j), h⟩) .b = Γ.deltaStep (v, ⟨(i, j), h⟩) .a ↔
      Γ.pair (v, if j = i + 1 then i else j) = (v, if j = i + 1 then i else j) := by
  have key : ∀ i j l : Fin 3, i ≠ j →
      ((if j = i + 1 then i else j) + l + 1 - i = j ∧
          (if j = i + 1 then i else j) + l + 1 - j = i ↔
        l = if j = i + 1 then i else j) := by decide
  simp only [deltaStep, Prod.mk.injEq, Subtype.mk.injEq]
  generalize Γ.pair (v, if j = i + 1 then i else j) = p
  obtain ⟨w, l⟩ := p
  simp only [Prod.mk.injEq]
  exact and_congr_right fun _ => key i j l h

/-- At the leg `((), 0)` of the tripod the `b`-step from `((), (0, 1))` equals the `a`-step; at the
inner half-edge `(0, 0)` of the theta graph the `b`-step from `(0, (0, 1))` differs from the
`a`-step.
See more: fock-goncharov-moduli-local-systems, §9.10, unnumbered, p. 145.
Catalogue: qt-con-the-graph-and-the-path-holonomy-m-p-on-it. -/
theorem deltaStep_b_leg_tripod_theta :
    tripod.deltaStep ((), ⟨(0, 1), by decide⟩) .b = tripod.deltaStep ((), ⟨(0, 1), by decide⟩) .a ∧
      theta.deltaStep ((0 : Fin 2), ⟨(0, 1), by decide⟩) .b ≠
        theta.deltaStep ((0 : Fin 2), ⟨(0, 1), by decide⟩) .a := by
  refine ⟨(deltaStep_b_eq_a_iff tripod () 0 1 (by decide)).2 rfl, fun e => ?_⟩
  have := (deltaStep_b_eq_a_iff theta (0 : Fin 2) 0 1 (by decide)).1 e
  revert this
  decide

end HigherTeichmuller.SnakeSanity

end
