import Canon.Skein.Teichmuller.Higher.Coordinates

noncomputable section
namespace WideningProbe.EdgeTwist
open HigherTeichmuller TrivalentRibbonGraph Matrix

/-- Every element of `U⁺ ⊂ SL_{n+1}(ℚ)` fixes the first basis vector `e₁`. -/
theorem unipotentUpper_fixes_first {n : ℕ} (u : SpecialLinearGroup (Fin (n + 1)) ℚ)
    (hu : u ∈ unipotentUpper (n + 1) ℚ) :
    (u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  induction hu using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, j, hij, c, hg⟩ := hg
    have hj : j ≠ 0 := by rintro rfl; simp at hij
    rw [hg, mulVec_single, MulOpposite.op_one, one_smul]
    ext r
    simp [transvection, Matrix.single, Matrix.one_apply, Pi.single_apply, hj]
  | one => rw [SpecialLinearGroup.coe_one, one_mulVec]
  | mul g h _ _ hg hh => rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hh, hg]
  | inv g _ hg =>
    conv_lhs => rw [← hg]
    rw [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
      one_mulVec]

/-- The first column of the chosen representative of the affine flag `g U⁺` is `g e₁`. -/
theorem firstColumn_out_mk {n : ℕ} (g : SpecialLinearGroup (Fin (n + 1)) ℚ) :
    (((QuotientGroup.mk g : SpecialLinearGroup (Fin (n + 1)) ℚ ⧸ unipotentUpper (n + 1) ℚ).out :
      SpecialLinearGroup (Fin (n + 1)) ℚ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)ᵀ 0 =
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) *ᵥ Pi.single 0 1 := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (unipotentUpper (n + 1) ℚ) g
  have h1 := unipotentUpper_fixes_first (u : SpecialLinearGroup (Fin (n + 1)) ℚ) u.2
  rw [hu]
  calc ((g * u : SpecialLinearGroup (Fin (n + 1)) ℚ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)ᵀ 0
      = ((g * u : SpecialLinearGroup (Fin (n + 1)) ℚ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) *ᵥ
          Pi.single 0 1 := by rw [mulVec_single, MulOpposite.op_one, one_smul]; rfl
    _ = _ := by rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, h1]

/-- On `SL₂(ℚ)`, `Δ_{1,1}(g₀ U⁺, g₁ U⁺) = Δ_ω(g₀ e₁, g₁ e₁)` for every choice of the frames `gᵢ`. -/
theorem affineFlagMinor_one_one_of_rep
    (X : Fin 2 → SpecialLinearGroup (Fin 2) ℚ ⧸ unipotentUpper 2 ℚ)
    (g : Fin 2 → SpecialLinearGroup (Fin 2) ℚ) (hg : ∀ i, X i = QuotientGroup.mk (g i)) :
    affineFlagMinor X ![1, 1] =
      (Matrix.of fun i => (g i : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ Pi.single 0 1).det := by
  have h2 : ∑ i, (![1, 1] : Fin 2 → ℕ) i = 2 := by simp [Fin.sum_univ_succ]
  calc affineFlagMinor X ![1, 1]
      = (Matrix.of ![((Quotient.out (X 0) : SpecialLinearGroup (Fin 2) ℚ) :
          Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0, ((Quotient.out (X 1) : SpecialLinearGroup (Fin 2) ℚ) :
          Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0]).det := by
        unfold affineFlagMinor wedgeMinor; rw [dif_pos h2]; congr 1; ext j c; fin_cases j <;> rfl
    _ = _ := by
        rw [hg 0, hg 1, firstColumn_out_mk (n := 1), firstColumn_out_mk (n := 1)]
        congr 1; ext j c; fin_cases j <;> rfl

/-- For every two-gon monodromy `s` (the source's `s = s_G = -1` among them: this gives the
printed `Δ^e_{1,1}(X, Y) = Δ_ω(x₁, y₁)` back) and every representative `L` of a gauge class, the
edge function of the class at `h` is `Δ_ω(g₀ e₁, g₁ e₁)` for any frames `gᵢ` of the edge flags. -/
theorem edgeFunction_one_one_of_rep {Γ : TrivalentRibbonGraph}
    {s : Subgroup.center (SpecialLinearGroup (Fin 2) ℚ)}
    (L : FlaggedLocalSystem (SpecialLinearGroup (Fin 2) ℚ) Γ (unipotentUpper 2 ℚ) s)
    (h : Γ.Vertex × Fin 3) (g : Fin 2 → SpecialLinearGroup (Fin 2) ℚ)
    (hg : ∀ i, L.edgeFlags h i = QuotientGroup.mk (g i)) :
    edgeFunction (Quotient.mk _ L :
      Γ.DecoratedModuli (SpecialLinearGroup (Fin 2) ℚ) (unipotentUpper 2 ℚ) s) h 1 1 =
      (Matrix.of fun i => (g i : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ Pi.single 0 1).det := by
  have det_of_mulVec : ∀ (A : Matrix (Fin 2) (Fin 2) ℚ) (w : Fin 2 → Fin 2 → ℚ),
      (Matrix.of fun i => A *ᵥ w i).det = A.det * (Matrix.of w).det := by
    intro A w
    have h : (Matrix.of fun i => A *ᵥ w i) = Matrix.of w * Aᵀ := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h, det_mul, det_transpose, mul_comm]
  obtain ⟨φ, hφ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
    (Quotient.mk_out (s := MulAction.orbitRel (Γ.Vertex → SpecialLinearGroup (Fin 2) ℚ) _) L))
  have hE : ∀ i, (Quotient.out (Quotient.mk _ L :
      Γ.DecoratedModuli (SpecialLinearGroup (Fin 2) ℚ) (unipotentUpper 2 ℚ) s)).edgeFlags h i =
      QuotientGroup.mk (φ h.1 * g i) := by
    intro i
    rw [← hφ, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, ← hg i]
    fin_cases i <;> rfl
  have hd := det_of_mulVec (φ h.1 : Matrix (Fin 2) (Fin 2) ℚ)
    (fun i => (g i : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ Pi.single 0 1)
  rw [SpecialLinearGroup.det_coe, one_mul] at hd
  unfold edgeFunction
  rw [affineFlagMinor_one_one_of_rep _ _ hE, ← hd]
  congr 1; ext i j
  simp only [Matrix.of_apply, SpecialLinearGroup.coe_mul, mulVec_mulVec]

/-- The matrix `!![0, -1; 1, 0] ∈ SL₂(ℚ)`, whose first column is `e₂`. -/
def rotSL : SpecialLinearGroup (Fin 2) ℚ := ⟨!![0, -1; 1, 0], by norm_num [det_fin_two]⟩

/-- The quadrilateral graph (a disc with four marked points): two vertices joined by the inner
edge `(0, 0) ↔ (1, 0)`, the other four half-edges legs. -/
abbrev quadGraph : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair p := if p.2 = 0 then (1 - p.1, p.2) else p
  pair_involutive := by unfold Function.Involutive; decide

/-- An ordinary (`s = 1`) decorated `SL₂(ℚ)`-system on the quadrilateral graph: trivial transport
(so the two sides of the inner edge compose to `1`), the affine flag `w U⁺`,
`w = !![0, -1; 1, 0]`, at the corners `(0, 0)` and `(1, 2)`, and `U⁺` at the other four corners;
the flags are flat across the inner edge. -/
def quadSystem :
    FlaggedLocalSystem (SpecialLinearGroup (Fin 2) ℚ) quadGraph (unipotentUpper 2 ℚ) 1 :=
  ⟨⟨fun _ => 1, fun _ _ => mul_one 1, fun _ _ => rfl⟩,
    fun c => QuotientGroup.mk (![![rotSL, 1, 1], ![1, 1, rotSL]] c.1 c.2), fun c hc => by
      rw [one_smul]
      obtain ⟨v, i⟩ := c
      fin_cases v <;> fin_cases i <;> first | rfl | exact absurd (by decide) hc⟩

/-- The instance: the edge function of the class of `quadSystem` (a point of `A_{SL₂,Γ}` with
`s = 1`) at the half-edge `(0, 0)` is `Δ_ω(e₁, e₂) = 1`, not the fallback `0`. -/
theorem quadSystem_edgeFunction :
    edgeFunction (Quotient.mk _ quadSystem :
      quadGraph.DecoratedModuli (SpecialLinearGroup (Fin 2) ℚ) (unipotentUpper 2 ℚ) 1)
      ((0 : Fin 2), (0 : Fin 3)) 1 1 = 1 := by
  rw [edgeFunction_one_one_of_rep quadSystem ((0 : Fin 2), (0 : Fin 3)) ![1, rotSL]
    (fun i => by fin_cases i <;> rfl)]
  simp [det_fin_two, rotSL]

/-- The dropped assumption fails at that instance: its two-gon monodromy `s = 1` is not the
source's `s_G = (-1)^{m-1} = -1` for `m = 2`. -/
theorem quadSystem_twist_ne :
    (((1 : Subgroup.center (SpecialLinearGroup (Fin 2) ℚ)) : SpecialLinearGroup (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ) ≠ (-1) ^ (2 - 1) := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num at h00

/-- At the same instance, a point off the source's range `a, b > 0`: `(a, b) = (2, 0)` gives the
determinant of the representative frame, `1`; and `b = 0` fails `0 < b`. -/
theorem quadSystem_edgeFunction_two_zero :
    edgeFunction (Quotient.mk _ quadSystem :
      quadGraph.DecoratedModuli (SpecialLinearGroup (Fin 2) ℚ) (unipotentUpper 2 ℚ) 1)
      ((0 : Fin 2), (0 : Fin 3)) 2 0 = 1 ∧ ¬(0 : ℕ) < 0 := by
  refine ⟨?_, lt_irrefl 0⟩
  have hs : ∑ i, (![2, 0] : Fin 2 → ℕ) i = 2 := by simp [Fin.sum_univ_succ]
  unfold edgeFunction affineFlagMinor wedgeMinor
  rw [dif_pos hs]
  set g : SpecialLinearGroup (Fin 2) ℚ := Quotient.out ((Quotient.out (Quotient.mk _ quadSystem :
    quadGraph.DecoratedModuli (SpecialLinearGroup (Fin 2) ℚ) (unipotentUpper 2 ℚ) 1)).edgeFlags
      ((0 : Fin 2), (0 : Fin 3)) 0)
  calc _ = ((g : Matrix (Fin 2) (Fin 2) ℚ)ᵀ).det := by
        congr 1; ext j c; fin_cases j <;> rfl
    _ = 1 := by rw [det_transpose, SpecialLinearGroup.det_coe]

end WideningProbe.EdgeTwist
