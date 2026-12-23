import Canon.Skein.Teichmuller.Higher.Coordinates

noncomputable section
namespace WideningProbe.FiveFlags
open HigherTeichmuller Matrix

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

/-- The transvection `1 + c E_{ij}` (`i ≠ j`) as an element of `SL₅(ℚ)`. -/
def tr5 (i j : Fin 5) (h : i ≠ j) (c : ℚ) : SpecialLinearGroup (Fin 5) ℚ :=
  ⟨transvection i j c, det_transvection_of_ne i j h c⟩

/-- An element of `SL₅(ℚ)` whose first column is `eᵢ`: `1` for `i = 0`, else the rotation
`e₀ ↦ eᵢ ↦ -e₀` of the plane `⟨e₀, eᵢ⟩`, the product of three transvections. -/
def rotTo : Fin 5 → SpecialLinearGroup (Fin 5) ℚ := fun i =>
  match i with
  | ⟨0, _⟩ => 1
  | ⟨k + 1, hk⟩ =>
    tr5 0 ⟨k + 1, hk⟩ (fun h => Nat.succ_ne_zero k (congrArg Fin.val h).symm) (-1) *
      tr5 ⟨k + 1, hk⟩ 0 (fun h => Nat.succ_ne_zero k (congrArg Fin.val h)) 1 *
      tr5 0 ⟨k + 1, hk⟩ (fun h => Nat.succ_ne_zero k (congrArg Fin.val h).symm) (-1)

/-- The instance, on frames: five frames of `ℚ⁵` (`k = 5`), the `i`-th made of the basis vector
`eᵢ`, with `a = (1, 1, 1, 1, 1)`; the minor is `Δ_ω(e₁, …, e₅) = 1`, not the fallback `0`. -/
theorem wedgeMinor_five_frames :
    wedgeMinor (fun i : Fin 5 => fun _ : Fin 5 => (Pi.single i 1 : Fin 5 → ℚ))
      (fun _ => 1) = 1 := by
  have hs : ∑ i : Fin 5, (fun _ => 1 : Fin 5 → ℕ) i = 5 := by simp
  rw [wedgeMinor, dif_pos hs]
  have hM : (Matrix.of fun j : Fin 5 => (Pi.single j 1 : Fin 5 → ℚ)) = 1 := by
    ext i j
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  calc _ = (Matrix.of fun j : Fin 5 => (Pi.single j 1 : Fin 5 → ℚ)).det := by
        congr 1; ext j c; fin_cases j <;> rfl
    _ = 1 := by rw [hM, det_one]

/-- The instance, on affine flags: five affine flags `gᵢ U⁺` of `SL₅(ℚ)` (`k = 5`), `gᵢ = rotTo i`
with first column `eᵢ`, and `a = (1, 1, 1, 1, 1)`: every flag contributes its first vector, and the
minor is `Δ_ω(e₁, …, e₅) = 1`, read on whatever representatives are chosen. -/
theorem affineFlagMinor_five_flags :
    affineFlagMinor (fun i : Fin 5 =>
      (QuotientGroup.mk (rotTo i) : SpecialLinearGroup (Fin 5) ℚ ⧸ unipotentUpper 5 ℚ))
      (fun _ => 1) = 1 := by
  have hs : ∑ i : Fin 5, (fun _ => 1 : Fin 5 → ℕ) i = 5 := by simp
  have hcol : (Matrix.of fun i : Fin 5 =>
      (rotTo i : Matrix (Fin 5) (Fin 5) ℚ) *ᵥ Pi.single 0 1) = 1 := by
    decide +kernel
  calc _ = (Matrix.of fun i : Fin 5 => (((QuotientGroup.mk (rotTo i) :
          SpecialLinearGroup (Fin 5) ℚ ⧸ unipotentUpper 5 ℚ).out : SpecialLinearGroup (Fin 5) ℚ) :
          Matrix (Fin 5) (Fin 5) ℚ)ᵀ 0).det := by
        unfold affineFlagMinor wedgeMinor; rw [dif_pos hs]; congr 1; ext j c; fin_cases j <;> rfl
    _ = (Matrix.of fun i : Fin 5 =>
          (rotTo i : Matrix (Fin 5) (Fin 5) ℚ) *ᵥ Pi.single 0 1).det := by
        congr 1
        ext i c
        simp only [Matrix.of_apply]
        rw [firstColumn_out_mk (n := 4)]
    _ = 1 := by rw [hcol, det_one]

/-- The dropped assumption fails at that instance: there are five flags, not the source's four. -/
theorem five_ne_four : Fintype.card (Fin 5) ≠ 4 := by simp

/-- Off the simplex (a degenerate instance, the value is the fallback): four frames of `ℚ³` with
`a = (1, 1, 1, 1)` give `0`, and the source's `a + b + c + d = m` fails, `4 ≠ 3`. -/
theorem wedgeMinor_four_off_simplex (x : Fin 4 → Fin 3 → Fin 3 → ℚ) :
    wedgeMinor x ![1, 1, 1, 1] = 0 ∧ ∑ i, (![1, 1, 1, 1] : Fin 4 → ℕ) i ≠ 3 := by
  have hs : ¬∑ i, (![1, 1, 1, 1] : Fin 4 → ℕ) i = 3 := by simp [Fin.sum_univ_succ]
  exact ⟨by rw [wedgeMinor, dif_neg hs], hs⟩

/-- The printed case back: four frames of `ℚ⁴` made of `e₁, …, e₄`, `a = (1, 1, 1, 1)`, give
`Δ_{1,1,1,1} = Δ_ω(e₁, e₂, e₃, e₄) = 1`. -/
theorem wedgeMinor_four_frames :
    wedgeMinor (fun i : Fin 4 => fun _ : Fin 4 => (Pi.single i 1 : Fin 4 → ℚ))
      (fun _ => 1) = 1 := by
  have hs : ∑ i : Fin 4, (fun _ => 1 : Fin 4 → ℕ) i = 4 := by simp
  rw [wedgeMinor, dif_pos hs]
  have hM : (Matrix.of fun j : Fin 4 => (Pi.single j 1 : Fin 4 → ℚ)) = 1 := by
    ext i j
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  calc _ = (Matrix.of fun j : Fin 4 => (Pi.single j 1 : Fin 4 → ℚ)).det := by
        congr 1; ext j c; fin_cases j <;> rfl
    _ = 1 := by rw [hM, det_one]

end WideningProbe.FiveFlags
