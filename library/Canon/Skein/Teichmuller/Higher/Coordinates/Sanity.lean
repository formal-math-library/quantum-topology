import Canon.Lemmas.FockGoncharov.FlagSymmetry
import Canon.Lemmas.Links2.AffineFlags.Minors
import Canon.Skein.Teichmuller.Higher.Coordinates

noncomputable section
namespace HigherTeichmuller.Sanity
open HigherTeichmuller TrivalentRibbonGraph Matrix

/-- Every element of `U⁺` fixes the first basis vector `e₁`. -/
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

/-- The upper transvection `1 + E₁₂` lies in `U⁺ ⊂ SL₂(ℚ)`. -/
theorem upperTransvection_mem_unipotentUpper :
    (⟨transvection (0 : Fin 2) 1 (1 : ℚ), det_transvection_of_ne 0 1 (by decide) 1⟩ :
      SpecialLinearGroup (Fin 2) ℚ) ∈ unipotentUpper 2 ℚ :=
  Subgroup.subset_closure ⟨0, 1, by decide, 1, rfl⟩

/-- The lower transvection `1 + E₂₁` does not lie in `U⁺ ⊂ SL₂(ℚ)`. -/
theorem lowerTransvection_not_mem_unipotentUpper :
    (⟨transvection (1 : Fin 2) 0 (1 : ℚ), det_transvection_of_ne 1 0 (by decide) 1⟩ :
      SpecialLinearGroup (Fin 2) ℚ) ∉ unipotentUpper 2 ℚ := by
  intro h
  have := congrFun (unipotentUpper_fixes_first (n := 1) _ h) 1
  rw [mulVec_single, MulOpposite.op_one, one_smul] at this
  simp [transvection, Matrix.single] at this

/-- Invertible diagonal matrices lie in `B⁺`. -/
theorem diagonal_mem_borelUpper {m : ℕ} (g : GeneralLinearGroup (Fin m) ℚ) (d : Fin m → ℚ)
    (hg : (g : Matrix (Fin m) (Fin m) ℚ) = diagonal d) : g ∈ borelUpper m ℚ := by
  show (g : Matrix (Fin m) (Fin m) ℚ).IsUpperTriangular
  rw [hg]; exact blockTriangular_diagonal d

/-- An element of `GL₂(ℚ)` with nonzero lower-left entry is not in `B⁺`. -/
theorem not_mem_borelUpper_of_lower (g : GeneralLinearGroup (Fin 2) ℚ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 ≠ 0) : g ∉ borelUpper 2 ℚ := fun h =>
  hg ((show (g : Matrix (Fin 2) (Fin 2) ℚ).IsUpperTriangular from h)
    (show id (0 : Fin 2) < id 1 by decide))

/-- `PGL₁(ℚ)` (Mathlib's `Matrix.ProjGenLinGroup`) is the trivial group. -/
theorem projGL_one_subsingleton : Subsingleton (ProjGenLinGroup (Fin 1) ℚ) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := ProjGenLinGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := ProjGenLinGroup.mk_surjective y
  rw [ProjGenLinGroup.mk_eq_mk_iff']
  refine ⟨a⁻¹ * b, Subgroup.mem_center_iff.mpr fun g => ?_, mul_inv_cancel_left a b⟩
  apply Units.ext
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
  ring

/-- Test (vertex node, `m = 3`): `Δ_{1,1,1}(X,Y,Z) = Δ_ω(x₁, y₁, z₁)`. -/
theorem wedgeMinor_one_one_one (x : Fin 3 → Fin 3 → Fin 3 → ℚ) :
    wedgeMinor x ![1, 1, 1] = (Matrix.of ![x 0 0, x 1 0, x 2 0]).det := by
  have hs : ∑ i, (![1, 1, 1] : Fin 3 → ℕ) i = 3 := by simp [Fin.sum_univ_succ]
  rw [wedgeMinor, dif_pos hs]
  congr 1; ext j c; fin_cases j <;> rfl

/-- `Δ_{2,1}(X,Y) = Δ_ω(x₁, x₂, y₁)` for `m = 3`: a flag contributes its first vectors, in order. -/
theorem wedgeMinor_two_one (x : Fin 2 → Fin 3 → Fin 3 → ℚ) :
    wedgeMinor x ![2, 1] = (Matrix.of ![x 0 0, x 0 1, x 1 0]).det := by
  have hs : ∑ i, (![2, 1] : Fin 2 → ℕ) i = 3 := by simp [Fin.sum_univ_succ]
  rw [wedgeMinor, dif_pos hs]
  congr 1; ext j c; fin_cases j <;> rfl

/-- Off the simplex (`∑ a ≠ m`) the minor is `0`. -/
theorem wedgeMinor_off_simplex (x : Fin 2 → Fin 3 → Fin 3 → ℚ) : wedgeMinor x ![1, 1] = 0 := by
  have hs : ¬∑ i, (![1, 1] : Fin 2 → ℕ) i = 3 := by simp [Fin.sum_univ_succ]
  rw [wedgeMinor, dif_neg hs]

/-- The matrix `!![0, -1; 1, 0] ∈ SL₂(ℚ)`. -/
def rotSL : SpecialLinearGroup (Fin 2) ℚ := ⟨!![0, -1; 1, 0], by norm_num [det_fin_two]⟩

/-- The columns of `g u`, `u ∈ U⁺`, begin with `g e₁` (helper for representatives). -/
theorem firstColumn_mul_unipotent (g : SpecialLinearGroup (Fin 2) ℚ) (u : unipotentUpper 2 ℚ) :
    ((g * u : SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0 =
      (g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ Pi.single 0 1 := by
  have hu := unipotentUpper_fixes_first (n := 1) (u : SpecialLinearGroup (Fin 2) ℚ) u.2
  calc ((g * u : SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0
      = ((g * u : SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ Pi.single 0 1 := by
        rw [mulVec_single, MulOpposite.op_one, one_smul]; rfl
    _ = (g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ Pi.single 0 1 := by
        rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hu]

/-- `Δ_{1,1}(U⁺, w U⁺) = Δ_ω(e₁, e₂) = 1` for `w = !![0, -1; 1, 0]`: the minor of affine flags reads
the first column of any representative. -/
theorem affineFlagMinor_standard_pair :
    affineFlagMinor ![(QuotientGroup.mk 1 : SpecialLinearGroup (Fin 2) ℚ ⧸ unipotentUpper 2 ℚ),
      QuotientGroup.mk rotSL] ![1, 1] = 1 := by
  have hs : ∑ i, (![1, 1] : Fin 2 → ℕ) i = 2 := by simp [Fin.sum_univ_succ]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (unipotentUpper 2 ℚ)
    (1 : SpecialLinearGroup (Fin 2) ℚ)
  obtain ⟨u', hu'⟩ := QuotientGroup.mk_out_eq_mul (unipotentUpper 2 ℚ) rotSL
  calc _ = (Matrix.of ![(((QuotientGroup.mk 1 : SpecialLinearGroup (Fin 2) ℚ ⧸
          unipotentUpper 2 ℚ).out : SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0,
        (((QuotientGroup.mk rotSL : SpecialLinearGroup (Fin 2) ℚ ⧸ unipotentUpper 2 ℚ).out :
          SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0]).det := by
        unfold affineFlagMinor wedgeMinor; rw [dif_pos hs]; congr 1; ext j c; fin_cases j <;> rfl
    _ = (Matrix.of ![((1 : SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ
          Pi.single 0 1, (rotSL : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ Pi.single 0 1]).det := by
        rw [hu, hu', firstColumn_mul_unipotent, firstColumn_mul_unipotent]
    _ = 1 := by
        simp [rotSL, det_fin_two]

/-- Affine-flag minors vanish off the simplex. -/
theorem affineFlagMinor_off_simplex
    (X : Fin 2 → SpecialLinearGroup (Fin 3) ℚ ⧸ unipotentUpper 3 ℚ) :
    affineFlagMinor X ![1, 1] = 0 := by
  have hs : ¬∑ i, (![1, 1] : Fin 2 → ℕ) i = 3 := by simp [Fin.sum_univ_succ]
  unfold affineFlagMinor wedgeMinor; rw [dif_neg hs]

/-- `X^v_{1,1,1} = Δ_{0,2,1}Δ_{1,0,2}Δ_{2,1,0} / (Δ_{2,0,1}Δ_{1,2,0}Δ_{0,1,2})`
(`m = 3`). -/
theorem vertexXRatio_one_one_one (x : Fin 3 → Fin 3 → Fin 3 → ℚ) :
    vertexXRatio x ![1, 1, 1] =
      wedgeMinor x ![0, 2, 1] * wedgeMinor x ![1, 0, 2] * wedgeMinor x ![2, 1, 0] /
        (wedgeMinor x ![2, 0, 1] * wedgeMinor x ![1, 2, 0] * wedgeMinor x ![0, 1, 2]) := by
  simp only [vertexXRatio]
  congr <;> decide

/-- At an edge-type triple (a zero entry) the vertex ratio is `0` (`Δ` off the simplex). -/
theorem vertexXRatio_edge_triple (x : Fin 3 → Fin 3 → Fin 3 → ℚ) :
    vertexXRatio x ![0, 1, 2] = 0 := by
  have h0 : wedgeMinor x ![0, 2, 2] = 0 := by
    have hs : ¬∑ i, (![0, 2, 2] : Fin 3 → ℕ) i = 3 := by simp [Fin.sum_univ_succ]
    rw [wedgeMinor, dif_neg hs]
  simp only [vertexXRatio]
  rw [show (![0, 1, 2] - Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℕ) = ![0, 2, 2] by decide, h0]
  simp

/-- `X^e_{1,1}(X,Y,Z,T) = Δ(x,t)Δ(y,z) / (Δ(z,t)Δ(x,y))` for `m = 2`. -/
theorem edgeXRatio_one_one (x : Fin 4 → Fin 2 → Fin 2 → ℚ) :
    edgeXRatio x 1 1 = (Matrix.of ![x 0 0, x 3 0]).det * (Matrix.of ![x 1 0, x 2 0]).det /
      ((Matrix.of ![x 2 0, x 3 0]).det * (Matrix.of ![x 0 0, x 1 0]).det) := by
  have w : ∀ (a : Fin 4 → ℕ) (i j : Fin 4) (hs : ∑ k, a k = 2),
      (Matrix.of fun r : Fin 2 => let p := finSigmaFinEquiv.symm (Fin.cast hs.symm r)
        x p.1 (Fin.castLE ((Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
          (Finset.mem_univ p.1)).trans hs.le) p.2)) = Matrix.of ![x i 0, x j 0] →
      wedgeMinor x a = (Matrix.of ![x i 0, x j 0]).det := fun a i j hs hM => by
    rw [wedgeMinor, dif_pos hs, hM]
  have s4 : ∀ a : Fin 4 → ℕ, ∑ k, a k = a 0 + (a 1 + (a 2 + a 3)) := fun a => by
    simp [Fin.sum_univ_succ]
  simp only [edgeXRatio, Nat.sub_self]
  rw [w ![1, 0, 0, 1] 0 3 (by rw [s4]; rfl) (by ext r c; fin_cases r <;> rfl),
    w ![0, 1, 1, 0] 1 2 (by rw [s4]; rfl) (by ext r c; fin_cases r <;> rfl),
    w ![0, 0, 1, 1] 2 3 (by rw [s4]; rfl) (by ext r c; fin_cases r <;> rfl),
    w ![1, 1, 0, 0] 0 1 (by rw [s4]; rfl) (by ext r c; fin_cases r <;> rfl)]

/-- `X^e_{a,0} = 0`: the edge ratio vanishes at the corner `b = 0`. -/
theorem edgeXRatio_corner (x : Fin 4 → Fin 2 → Fin 2 → ℚ) : edgeXRatio x 2 0 = 0 := by
  have hs : ¬∑ i, (![2, 0, 0 - 1, 1] : Fin 4 → ℕ) i = 2 := by simp [Fin.sum_univ_succ]
  have h0 : wedgeMinor x ![2, 0, 0 - 1, 1] = 0 := by rw [wedgeMinor, dif_neg hs]
  simp only [edgeXRatio, h0, zero_mul, zero_div]

/-- `R_{0,0,0,0} = r⁺(x₁, y₁, z₁, t₁)` for `m = 2`, the cross-ratio of the four lines. -/
theorem octahedronCrossRatio_zero (x : Fin 4 → Fin 2 → Fin 2 → ℚ) :
    octahedronCrossRatio x 0 = (Matrix.of ![x 0 0, x 1 0]).det * (Matrix.of ![x 2 0, x 3 0]).det /
      ((Matrix.of ![x 0 0, x 3 0]).det * (Matrix.of ![x 1 0, x 2 0]).det) := by
  have h : ∀ u w : Fin 2 → ℚ, wedgeMinor ![x 0, x 1, x 2, x 3, fun _ => u, fun _ => w]
      ![0, 0, 0, 0, 1, 1] = (Matrix.of ![u, w]).det := by
    intro u w
    have hs : ∑ i, (![0, 0, 0, 0, 1, 1] : Fin 6 → ℕ) i = 2 := by simp [Fin.sum_univ_succ]
    rw [wedgeMinor, dif_pos hs]
    congr 1; ext j c; fin_cases j <;> rfl
  simp only [octahedronCrossRatio, Pi.zero_apply, h]
  rfl

/-- `R_{1,0,0,0}` for `m = 3` is the cross-ratio of `x₂, y₁, z₁, t₁` in `V ⧸ ⟨x₁⟩`. -/
theorem octahedronCrossRatio_one (x : Fin 4 → Fin 3 → Fin 3 → ℚ) :
    octahedronCrossRatio x ![1, 0, 0, 0] =
      (Matrix.of ![x 0 0, x 0 1, x 1 0]).det * (Matrix.of ![x 0 0, x 2 0, x 3 0]).det /
        ((Matrix.of ![x 0 0, x 0 1, x 3 0]).det * (Matrix.of ![x 0 0, x 1 0, x 2 0]).det) := by
  have h : ∀ u w : Fin 3 → ℚ, wedgeMinor ![x 0, x 1, x 2, x 3, fun _ => u, fun _ => w]
      ![1, 0, 0, 0, 1, 1] = (Matrix.of ![x 0 0, u, w]).det := by
    intro u w
    have hs : ∑ i, (![1, 0, 0, 0, 1, 1] : Fin 6 → ℕ) i = 3 := by simp [Fin.sum_univ_succ]
    rw [wedgeMinor, dif_pos hs]
    congr 1; ext j c; fin_cases j <;> rfl
  rw [show octahedronCrossRatio x ![1, 0, 0, 0] =
      wedgeMinor ![x 0, x 1, x 2, x 3, fun _ => x 0 1, fun _ => x 1 0] ![1, 0, 0, 0, 1, 1] *
        wedgeMinor ![x 0, x 1, x 2, x 3, fun _ => x 2 0, fun _ => x 3 0] ![1, 0, 0, 0, 1, 1] /
      (wedgeMinor ![x 0, x 1, x 2, x 3, fun _ => x 0 1, fun _ => x 3 0] ![1, 0, 0, 0, 1, 1] *
        wedgeMinor ![x 0, x 1, x 2, x 3, fun _ => x 1 0, fun _ => x 2 0] ![1, 0, 0, 0, 1, 1])
      from rfl, h, h, h, h]

/-- At a point `(a, b, 0)` on side `0` of the triangle at `v`, the vertex function is the edge
function of the half-edge `(v, 0)` (`m = 2`, `a = b = 1`). -/
theorem vertexFunction_side_zero {Γ : TrivalentRibbonGraph}
    {s : Subgroup.center (SpecialLinearGroup (Fin 2) ℚ)}
    (L : Γ.DecoratedModuli (SpecialLinearGroup (Fin 2) ℚ) (unipotentUpper 2 ℚ) s)
    (v : Γ.Vertex) : vertexFunction L v ![1, 1, 0] = edgeFunction L (v, 0) 1 1 := by
  have h3 : ∑ i, (![1, 1, 0] : Fin 3 → ℕ) i = 2 := by simp [Fin.sum_univ_succ]
  have h2 : ∑ i, (![1, 1] : Fin 2 → ℕ) i = 2 := by simp [Fin.sum_univ_succ]
  have gen3 : ∀ x : Fin 3 → Fin 2 → Fin 2 → ℚ,
      wedgeMinor x ![1, 1, 0] = (Matrix.of ![x 0 0, x 1 0]).det := fun x => by
    rw [wedgeMinor, dif_pos h3]; congr 1; ext j c; fin_cases j <;> rfl
  have gen2 : ∀ x : Fin 2 → Fin 2 → Fin 2 → ℚ,
      wedgeMinor x ![1, 1] = (Matrix.of ![x 0 0, x 1 0]).det := fun x => by
    rw [wedgeMinor, dif_pos h2]; congr 1; ext j c; fin_cases j <;> rfl
  calc vertexFunction L v ![1, 1, 0]
      = wedgeMinor (fun i => ((Quotient.out ((Quotient.out L).flag (v, i - 1)) :
          SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ) ![1, 1, 0] := one_mul _
    _ = (Matrix.of ![((Quotient.out ((Quotient.out L).flag (v, 0 - 1)) :
          SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0,
          ((Quotient.out ((Quotient.out L).flag (v, 1 - 1)) : SpecialLinearGroup (Fin 2) ℚ) :
          Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0]).det := gen3 _
    _ = (Matrix.of ![((Quotient.out ((Quotient.out L).flag (v, 0 - 1)) :
          SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0,
          ((Quotient.out ((Quotient.out L).flag (v, 0)) : SpecialLinearGroup (Fin 2) ℚ) :
          Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0]).det := by rw [show (1 : Fin 3) - 1 = 0 by decide]
    _ = wedgeMinor (fun i => ((Quotient.out ((Quotient.out L).edgeFlags (v, 0) i) :
          SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ) ![1, 1] :=
        (gen2 fun i => ((Quotient.out ((Quotient.out L).edgeFlags (v, 0) i) :
          SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ).symm
    _ = edgeFunction L (v, 0) 1 1 := rfl

/-- At a point `(0, a, b)` on side `1`, the vertex function is the edge function of `(v, 1)`. -/
theorem vertexFunction_side_one {Γ : TrivalentRibbonGraph}
    {s : Subgroup.center (SpecialLinearGroup (Fin 2) ℚ)}
    (L : Γ.DecoratedModuli (SpecialLinearGroup (Fin 2) ℚ) (unipotentUpper 2 ℚ) s)
    (v : Γ.Vertex) : vertexFunction L v ![0, 1, 1] = edgeFunction L (v, 1) 1 1 := by
  have h3 : ∑ i, (![0, 1, 1] : Fin 3 → ℕ) i = 2 := by simp [Fin.sum_univ_succ]
  have h2 : ∑ i, (![1, 1] : Fin 2 → ℕ) i = 2 := by simp [Fin.sum_univ_succ]
  have gen3 : ∀ x : Fin 3 → Fin 2 → Fin 2 → ℚ,
      wedgeMinor x ![0, 1, 1] = (Matrix.of ![x 1 0, x 2 0]).det := fun x => by
    rw [wedgeMinor, dif_pos h3]; congr 1; ext j c; fin_cases j <;> rfl
  have gen2 : ∀ x : Fin 2 → Fin 2 → Fin 2 → ℚ,
      wedgeMinor x ![1, 1] = (Matrix.of ![x 0 0, x 1 0]).det := fun x => by
    rw [wedgeMinor, dif_pos h2]; congr 1; ext j c; fin_cases j <;> rfl
  calc vertexFunction L v ![0, 1, 1]
      = wedgeMinor (fun i => ((Quotient.out ((Quotient.out L).flag (v, i - 1)) :
          SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ) ![0, 1, 1] := one_mul _
    _ = (Matrix.of ![((Quotient.out ((Quotient.out L).flag (v, 1 - 1)) :
          SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0,
          ((Quotient.out ((Quotient.out L).flag (v, 2 - 1)) : SpecialLinearGroup (Fin 2) ℚ) :
          Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0]).det := gen3 _
    _ = (Matrix.of ![((Quotient.out ((Quotient.out L).flag (v, 1 - 1)) :
          SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0,
          ((Quotient.out ((Quotient.out L).flag (v, 1)) : SpecialLinearGroup (Fin 2) ℚ) :
          Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0]).det := by rw [show (2 : Fin 3) - 1 = 1 by decide]
    _ = wedgeMinor (fun i => ((Quotient.out ((Quotient.out L).edgeFlags (v, 1) i) :
          SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ) ![1, 1] :=
        (gen2 fun i => ((Quotient.out ((Quotient.out L).edgeFlags (v, 1) i) :
          SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ).symm
    _ = edgeFunction L (v, 1) 1 1 := rfl

/-- The edge function vanishes when `a + b ≠ m`. -/
theorem edgeFunction_off_simplex {Γ : TrivalentRibbonGraph}
    {s : Subgroup.center (SpecialLinearGroup (Fin 3) ℚ)}
    (L : Γ.DecoratedModuli (SpecialLinearGroup (Fin 3) ℚ) (unipotentUpper 3 ℚ) s)
    (h : Γ.Vertex × Fin 3) : edgeFunction L h 1 1 = 0 := by
  have hs : ¬∑ i, (![1, 1] : Fin 2 → ℕ) i = 3 := by simp [Fin.sum_univ_succ]
  unfold edgeFunction affineFlagMinor wedgeMinor; rw [dif_neg hs]

/-- Test (edge node, `m = 2`): `Δ^e_{1,1}(X, Y) = Δ_ω(x₁, y₁)`, `X, Y` the affine flags at the
corners `(v, k - 1)` and `(v, k)` of `h = (v, k)`, read on the first columns of representatives. -/
theorem edgeFunction_one_one {Γ : TrivalentRibbonGraph}
    {s : Subgroup.center (SpecialLinearGroup (Fin 2) ℚ)}
    (L : Γ.DecoratedModuli (SpecialLinearGroup (Fin 2) ℚ) (unipotentUpper 2 ℚ) s)
    (h : Γ.Vertex × Fin 3) :
    edgeFunction L h 1 1 =
      (Matrix.of ![((Quotient.out ((Quotient.out L).flag (h.1, h.2 - 1)) :
          SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0,
        ((Quotient.out ((Quotient.out L).flag h) : SpecialLinearGroup (Fin 2) ℚ) :
          Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0]).det := by
  have hs : ∑ i, (![1, 1] : Fin 2 → ℕ) i = 2 := by simp [Fin.sum_univ_succ]
  unfold edgeFunction affineFlagMinor wedgeMinor; rw [dif_pos hs]
  congr 1; ext j c; fin_cases j <;> rfl

/-- Gauge equivariance: a gauge transformation `φ` moves all four flags of `Q_E` by `φ(v)`. -/
theorem quadFlags_smul {G : Type*} [Group G] {Γ : TrivalentRibbonGraph} {P : Subgroup G}
    {s : Subgroup.center G} (φ : Γ.Vertex → G) (L : FlaggedLocalSystem G Γ P s)
    (h : Γ.Vertex × Fin 3) : (φ • L).quadFlags h = fun i => φ h.1 • L.quadFlags h i := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · show (φ • L.conn).transport (Γ.pair h) •
        (φ (Γ.pair h).1 • L.flag ((Γ.pair h).1, (Γ.pair h).2 + 1)) =
      φ h.1 • (L.conn.transport (Γ.pair h) • L.flag ((Γ.pair h).1, (Γ.pair h).2 + 1))
    rw [Connection.smul_transport, Γ.pair_involutive h, smul_smul, smul_smul, inv_mul_cancel_right]

/-- The diagonal `XZ` of `Q_E` is `E`: `X`, `Z` are the edge flags of `h`. -/
theorem quadFlags_diagonal {G : Type*} [Group G] {Γ : TrivalentRibbonGraph} {P : Subgroup G}
    {s : Subgroup.center G} (L : FlaggedLocalSystem G Γ P s) (h : Γ.Vertex × Fin 3) :
    L.quadFlags h 0 = L.edgeFlags h 1 ∧ L.quadFlags h 2 = L.edgeFlags h 0 := ⟨rfl, rfl⟩

/-- The theta graph: two vertices, `(v, i) ↔ (1 - v, -i)`, the thrice-punctured sphere. -/
abbrev thetaGraph : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair p := (1 - p.1, -p.2)
  pair_involutive _ := Prod.ext (sub_sub_cancel _ _) (neg_neg _)

/-- A graph with one vertex and three legs. -/
abbrev legGraph : TrivalentRibbonGraph where
  Vertex := Unit
  pair := id
  pair_involutive _ := rfl

/-- In the thrice-punctured sphere the two vertices of `Q_E` opposite `E` are the third puncture. -/
theorem thetaGraph_oppositeCornersGlued :
    thetaGraph.OppositeCornersGlued ((0 : Fin 2), (0 : Fin 3)) :=
  ⟨by decide, _, _, Or.inl ⟨rfl, rfl⟩, 1, by decide, fun k hk => by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    decide⟩

/-- A leg is not an inner edge, so it has no rectangle with glued corners. -/
theorem legGraph_not_oppositeCornersGlued :
    ¬legGraph.OppositeCornersGlued ((), (0 : Fin 3)) := fun h => h.1 rfl

/-- The tetrahedral graph `K₄` with its planar rotation system: the four-punctured sphere,
four faces of three corners each. -/
abbrev tetraGraph : TrivalentRibbonGraph where
  Vertex := Fin 4
  pair p := ![![(1, 1), (2, 1), (3, 1)], ![(2, 2), (0, 0), (3, 0)], ![(3, 2), (0, 1), (1, 0)],
    ![(1, 2), (0, 2), (2, 0)]] p.1 p.2
  pair_involutive := by unfold Function.Involutive; decide

/-- In the four-punctured sphere the two vertices of `Q_E` opposite an inner edge are distinct
punctures: the corners `(0, 1)` and `(1, 2)` lie on different face paths. -/
theorem tetraGraph_not_oppositeCornersGlued :
    ¬tetraGraph.OppositeCornersGlued ((0 : Fin 4), (0 : Fin 3)) := by
  rintro ⟨-, c, c', hcc, n, hn, -⟩
  rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change tetraGraph.faceSucc^[n] ((0 : Fin 4), (1 : Fin 3)) = ((1 : Fin 4), (2 : Fin 3)) at hn
    have hp : tetraGraph.faceSucc^[3] ((0 : Fin 4), (1 : Fin 3)) = ((0 : Fin 4), (1 : Fin 3)) := by
      decide
    rw [← Function.IsPeriodicPt.iterate_mod_apply hp n] at hn
    have hr : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize n % 3 = r at hn hr
    interval_cases r <;> revert hn <;> decide
  · change tetraGraph.faceSucc^[n] ((1 : Fin 4), (2 : Fin 3)) = ((0 : Fin 4), (1 : Fin 3)) at hn
    have hp : tetraGraph.faceSucc^[3] ((1 : Fin 4), (2 : Fin 3)) = ((1 : Fin 4), (2 : Fin 3)) := by
      decide
    rw [← Function.IsPeriodicPt.iterate_mod_apply hp n] at hn
    have hr : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize n % 3 = r at hn hr
    interval_cases r <;> revert hn <;> decide

/-- The quadrilateral (a disc with four marked points): two vertices joined at `(0, 0) ↔ (1, 0)`,
the other four half-edges legs. The two vertices of `Q_E` opposite the inner edge are distinct
marked points: the face path from either corner `(0, 1)`, `(1, 1)` to the other steps across a
leg, so they are not glued. -/
theorem quadrilateral_not_oppositeCornersGlued :
    ¬({ Vertex := Fin 2,
        pair := fun p => if p.2 = 0 then (1 - p.1, p.2) else p,
        pair_involutive := by unfold Function.Involutive; decide } :
      TrivalentRibbonGraph).OppositeCornersGlued ((0 : Fin 2), (0 : Fin 3)) := by
  rintro ⟨-, c, c', hcc, n, hn, hk⟩
  rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases n with
  | zero => exact absurd hn (by decide)
  | succ n => exact hk 0 (Nat.succ_pos n) (by decide)

/-- The once-punctured digon: two vertices joined at `(0, 0) ↔ (1, 0)` and `(0, 1) ↔ (1, 2)`,
legs at `(0, 2)`, `(1, 1)`. At the inner edge `(0, 0)` both vertices opposite `E` are the
boundary marked point of the corners `(1, 1)`, `(0, 1)`: the face path from `(1, 1)` reaches
`(0, 1)` across an inner edge, while the path from `(0, 1)` first steps across a leg. -/
theorem puncturedDigon_oppositeCornersGlued :
    ({ Vertex := Fin 2,
        pair := fun p => if p.2 = 0 then (1 - p.1, 0)
          else if p = (0, 1) then (1, 2) else if p = (1, 2) then (0, 1) else p,
        pair_involutive := by unfold Function.Involutive; decide } :
      TrivalentRibbonGraph).OppositeCornersGlued ((0 : Fin 2), (0 : Fin 3)) :=
  ⟨by decide, _, _, Or.inr ⟨rfl, rfl⟩, 1, by decide, fun k hk => by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    decide⟩

/-- At a vertex-type index `X_j` is the vertex ratio of the flags at the corners `(v, i - 1)`. -/
theorem xCoordinate_vertexType {m : ℕ} {Γ : TrivalentRibbonGraph}
    (L : Γ.FramedModuli (ProjGenLinGroup (Fin m) ℚ) ((borelUpper m ℚ).map ProjGenLinGroup.mk))
    (j : Γ.indexSetJ m) (hv : ∀ k, (Quot.out j.1).2.1 k ≠ 0) :
    xCoordinate L j = vertexXRatio (fun i => ((Quotient.out (Quotient.out
      ((Quotient.out L).flag ((Quot.out j.1).1, i - 1))) : GeneralLinearGroup (Fin m) ℚ) :
        Matrix (Fin m) (Fin m) ℚ)ᵀ) (Quot.out j.1).2.1 := by
  have h' : ¬∃ k : Fin 3, (Quot.out j.1).2.1 (k + 2) = 0 := fun ⟨k, hk⟩ => hv _ hk
  simp only [xCoordinate, dif_neg h']

/-- At an edge-type index with `a (k + 2) = 0`, `X_j = X^e_{a (k+1), a k}` on `Q_E`,
`E ↔ (v, k)`. -/
theorem xCoordinate_edgeType {m : ℕ} {Γ : TrivalentRibbonGraph}
    (L : Γ.FramedModuli (ProjGenLinGroup (Fin m) ℚ) ((borelUpper m ℚ).map ProjGenLinGroup.mk))
    (j : Γ.indexSetJ m) (k : Fin 3) (hz : (Quot.out j.1).2.1 (k + 2) = 0) :
    xCoordinate L j = edgeXRatio (fun i => ((Quotient.out (Quotient.out
      ((Quotient.out L).quadFlags ((Quot.out j.1).1, k) i)) : GeneralLinearGroup (Fin m) ℚ) :
        Matrix (Fin m) (Fin m) ℚ)ᵀ) ((Quot.out j.1).2.1 (k + 1)) ((Quot.out j.1).2.1 k) := by
  have hex : ∃ k' : Fin 3, (Quot.out j.1).2.1 (k' + 2) = 0 := ⟨k, hz⟩
  have hk : hex.choose = k := by
    by_contra hne
    have hmem := (Finset.mem_filter.mp (Quot.out j.1).2.2).2
    rcases hmem (hex.choose + 2) (k + 2) (by simpa using hne) with h | h
    · exact h hex.choose_spec
    · exact h hz
  simp only [xCoordinate, dif_pos hex, hk]

/-- Value of `X_j` for `m = 2` at an edge-type index (`a (k + 2) = 0`, so `a = (1, 1)` on the
edge): `X_j = Δ(x,t)Δ(y,z) / (Δ(z,t)Δ(x,y))` on the first columns `x, y, z, t` of the
representatives of the four flags of `Q_E`, `E ↔ (v, k)`. -/
theorem xCoordinate_edge_one_one {Γ : TrivalentRibbonGraph}
    (L : Γ.FramedModuli (ProjGenLinGroup (Fin 2) ℚ) ((borelUpper 2 ℚ).map ProjGenLinGroup.mk))
    (j : Γ.indexSetJ 2) (k : Fin 3) (hz : (Quot.out j.1).2.1 (k + 2) = 0) :
    let x : Fin 4 → Fin 2 → Fin 2 → ℚ := fun i => ((Quotient.out (Quotient.out
      ((Quotient.out L).quadFlags ((Quot.out j.1).1, k) i)) : GeneralLinearGroup (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ)ᵀ
    xCoordinate L j = (Matrix.of ![x 0 0, x 3 0]).det * (Matrix.of ![x 1 0, x 2 0]).det /
      ((Matrix.of ![x 2 0, x 3 0]).det * (Matrix.of ![x 0 0, x 1 0]).det) := by
  intro x
  have hmem := Finset.mem_filter.mp (Quot.out j.1).2.2
  have hsum := Finset.Nat.mem_antidiagonalTuple.mp hmem.1
  have h0 := (hmem.2 (k + 2) k (by fin_cases k <;> decide)).resolve_left (not_not.mpr hz)
  have h1 := (hmem.2 (k + 2) (k + 1) (by fin_cases k <;> decide)).resolve_left (not_not.mpr hz)
  have ha : (Quot.out j.1).2.1 (k + 1) = 1 ∧ (Quot.out j.1).2.1 k = 1 := by
    generalize (Quot.out j.1).2.1 = a at hsum hz h0 h1 ⊢
    rw [Fin.sum_univ_three] at hsum
    fin_cases k <;> simp at hz h0 h1 ⊢ <;> omega
  rw [xCoordinate_edgeType L j k hz, ha.1, ha.2]
  exact edgeXRatio_one_one x

end HigherTeichmuller.Sanity

namespace HigherTeichmuller.Sanity
open HigherTeichmuller TrivalentRibbonGraph Matrix

/-- The determinant of the frame `A w₁, …, A wₙ` is `det A` times that of `w₁, …, wₙ`. -/
theorem det_of_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → Fin n → ℚ) :
    (Matrix.of fun i => A *ᵥ w i).det = A.det * (Matrix.of w).det := by
  have h : (Matrix.of fun i => A *ᵥ w i) = Matrix.of w * Aᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h, det_mul, det_transpose, mul_comm]

/-- The first column of every representative of the affine flag `g U⁺` is `g e₁`. -/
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

/-- On `SL₂`, `Δ_{1,1}(g₀ U⁺, g₁ U⁺) = Δ_ω(g₀ e₁, g₁ e₁)` for every choice of frames `gᵢ` of the two
affine flags: the value read on the chosen representatives does not depend on the choice.
Catalogue: qt-def-the-functions-a-b-c-d-on-configurations-of-four-affine-flags. -/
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

/-- Independence of representatives for `Δ^e_{1,1}` on `A_{SL₂,Γ}` (`m = 2`): for EVERY
representative `L` of the gauge class and every choice of frames `gᵢ` of its two edge flags at `h`,
the edge function of the class is `Δ_ω(g₀ e₁, g₁ e₁)` (the gauge moves both flags by one element of
`SL₂`, `det = 1`; `U⁺` fixes `e₁`), so the `Quotient.out` choices in the definition do not matter.
Catalogue: qt-def-edge-function-e-a-b. -/
theorem edgeFunction_one_one_of_rep {Γ : TrivalentRibbonGraph}
    {s : Subgroup.center (SpecialLinearGroup (Fin 2) ℚ)}
    (L : FlaggedLocalSystem (SpecialLinearGroup (Fin 2) ℚ) Γ (unipotentUpper 2 ℚ) s)
    (h : Γ.Vertex × Fin 3) (g : Fin 2 → SpecialLinearGroup (Fin 2) ℚ)
    (hg : ∀ i, L.edgeFlags h i = QuotientGroup.mk (g i)) :
    edgeFunction (Quotient.mk _ L :
      Γ.DecoratedModuli (SpecialLinearGroup (Fin 2) ℚ) (unipotentUpper 2 ℚ) s) h 1 1 =
      (Matrix.of fun i => (g i : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ Pi.single 0 1).det := by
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

/-- Independence of representatives for `Δ^v_{1,1,1}` on `A_{SL₃,Γ}` (`m = 3`): for EVERY representative `L` of the gauge class and every choice of frames `gᵢ` of the
flags at the corners `(v, i - 1)`, the vertex function of the class is `Δ_ω(g₀ e₁, g₁ e₁, g₂ e₁)`,
so the `Quotient.out` choices in the definition do not matter.
Catalogue: qt-def-vertex-function-v-a-b-c. -/
theorem vertexFunction_one_one_one_of_rep {Γ : TrivalentRibbonGraph}
    {s : Subgroup.center (SpecialLinearGroup (Fin 3) ℚ)}
    (L : FlaggedLocalSystem (SpecialLinearGroup (Fin 3) ℚ) Γ (unipotentUpper 3 ℚ) s)
    (v : Γ.Vertex) (g : Fin 3 → SpecialLinearGroup (Fin 3) ℚ)
    (hg : ∀ i, L.flag (v, i - 1) = QuotientGroup.mk (g i)) :
    vertexFunction (Quotient.mk _ L :
      Γ.DecoratedModuli (SpecialLinearGroup (Fin 3) ℚ) (unipotentUpper 3 ℚ) s) v ![1, 1, 1] =
      (Matrix.of fun i => (g i : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ Pi.single 0 1).det := by
  obtain ⟨φ, hφ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
    (Quotient.mk_out (s := MulAction.orbitRel (Γ.Vertex → SpecialLinearGroup (Fin 3) ℚ) _) L))
  have hx : ∀ i : Fin 3, ((Quotient.out ((Quotient.out (Quotient.mk _ L :
      Γ.DecoratedModuli (SpecialLinearGroup (Fin 3) ℚ) (unipotentUpper 3 ℚ) s)).flag (v, i - 1)) :
      SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0 =
      (φ v : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ ((g i : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ Pi.single 0 1) := by
    intro i
    rw [← hφ]
    show ((Quotient.out (φ v • L.flag (v, i - 1)) : SpecialLinearGroup (Fin 3) ℚ) :
      Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0 = _
    rw [hg i, MulAction.Quotient.smul_mk, smul_eq_mul, firstColumn_out_mk (n := 2),
      SpecialLinearGroup.coe_mul, ← mulVec_mulVec]
  have hd := det_of_mulVec (φ v : Matrix (Fin 3) (Fin 3) ℚ)
    (fun i => (g i : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ Pi.single 0 1)
  rw [SpecialLinearGroup.det_coe, one_mul] at hd
  have h1 : (-1 : ℚ) ^ ((3 - 1) * (![1, 1, 1] 0 * ![1, 1, 1] 2)) = 1 := by norm_num
  rw [vertexFunction, h1, one_mul]
  refine (wedgeMinor_one_one_one fun i => ((Quotient.out ((Quotient.out (Quotient.mk _ L :
      Γ.DecoratedModuli (SpecialLinearGroup (Fin 3) ℚ) (unipotentUpper 3 ℚ) s)).flag (v, i - 1)) :
      SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)ᵀ).trans ?_
  rw [hx 0, hx 1, hx 2, ← hd]
  congr 1; ext i j; fin_cases i <;> rfl

/-- An explicit decorated `SL₂`-system on the leg graph: trivial transport, the standard
affine flag `U⁺` at the corner `((), 2)` and `rotSL · U⁺` at the corners `((), 0)`, `((), 1)`. -/
def legSL2System :
    FlaggedLocalSystem (SpecialLinearGroup (Fin 2) ℚ) legGraph (unipotentUpper 2 ℚ) 1 :=
  ⟨⟨fun _ => 1, fun _ hh => (hh rfl).elim, fun _ _ => rfl⟩,
    fun c => QuotientGroup.mk (![rotSL, rotSL, 1] c.2), fun _ hc => (hc rfl).elim⟩

/-- `Δ^e_{1,1} = Δ_ω(e₁, rotSL e₁) = 1` at the corner `((), 0)` of the explicit system: a value,
not the fallback `0`. -/
theorem legSL2System_edgeFunction :
    edgeFunction (Quotient.mk _ legSL2System :
      legGraph.DecoratedModuli (SpecialLinearGroup (Fin 2) ℚ) (unipotentUpper 2 ℚ) 1)
      ((), 0) 1 1 = 1 := by
  rw [edgeFunction_one_one_of_rep legSL2System ((), 0) ![1, rotSL]
    (fun i => by fin_cases i <;> rfl)]
  simp [det_fin_two, rotSL]

end HigherTeichmuller.Sanity

namespace AdditionalLemmas.VertexFunction

open FockGoncharov HigherTeichmuller Matrix Published2.AffineFlags TrivalentRibbonGraph
open scoped MatrixGroups

variable {K : Type*} [Field K] {m : ℕ} {Γ Γ' : TrivalentRibbonGraph}
  {s s' : Subgroup.center (SpecialLinearGroup (Fin m) K)}

/-- The matrices of `U⁺` are upper triangular with diagonal entries `1`. -/
theorem unipotentUpper_triangular {u : SpecialLinearGroup (Fin m) K}
    (hu : u ∈ unipotentUpper m K) : (u : Matrix (Fin m) (Fin m) K).IsUpperTriangular ∧
      ∀ i, (u : Matrix (Fin m) (Fin m) K) i i = 1 := by
  have ht : ∀ i j : Fin m, i < j → ∀ c : K, (transvection i j c).IsUpperTriangular ∧
      ∀ r, transvection i j c r r = 1 := fun i j hij c =>
    ⟨blockTriangular_transvection hij.le c, fun r => by
      have h : ¬(i = r ∧ j = r) := fun h => hij.ne (h.1.trans h.2.symm)
      simp [transvection, Matrix.single, h]⟩
  induction hu using Subgroup.closure_induction'' with
  | mem g hg =>
    obtain ⟨i, j, hij, c, hg⟩ := hg
    exact hg ▸ ht i j hij c
  | inv_mem g hg =>
    obtain ⟨i, j, hij, c, hg⟩ := hg
    have h1 : ((g⁻¹ : SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) =
        transvection i j (-c) := by
      refine left_inv_eq_right_inv (a := (g : Matrix (Fin m) (Fin m) K)) ?_ ?_
      · rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
      · rw [hg, transvection_mul_transvection_same _ _ hij.ne, add_neg_cancel, transvection_zero]
    exact h1 ▸ ht i j hij (-c)
  | one => exact ⟨blockTriangular_one, fun i => one_apply_eq i⟩
  | mul g h _ _ hg hh =>
    rw [SpecialLinearGroup.coe_mul]
    refine ⟨hg.1.mul hh.1, fun i => ?_⟩
    rw [mul_apply, Finset.sum_eq_single i, hg.2, hh.2, one_mul]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h1 | h1
      · rw [hg.1 h1, zero_mul]
      · rw [hh.1 h1, mul_zero]
    · simp

/-- The minors of affine flags, read on any frames that represent them. -/
theorem affineFlagMinor_mk {k : ℕ} (g : Fin k → SpecialLinearGroup (Fin m) K) (a : Fin k → ℕ) :
    affineFlagMinor (fun i => (g i : SpecialLinearGroup (Fin m) K ⧸ unipotentUpper m K)) a =
      wedgeMinor (fun i => (g i : Matrix (Fin m) (Fin m) K)ᵀ) a := by
  choose u hu using fun i => QuotientGroup.mk_out_eq_mul (unipotentUpper m K) (g i)
  have ht := fun i => unipotentUpper_triangular (u i).2
  have h := wedgeMinor_mul_borel (fun i => (g i : GL (Fin m) K))
    (fun i => ((u i : SpecialLinearGroup (Fin m) K) : GL (Fin m) K)) (fun i => (ht i).1) a
  rw [Finset.prod_eq_one fun i _ => by
    refine Finset.prod_eq_one fun r _ => ?_
    split_ifs
    exacts [(ht i).2 r, rfl], one_mul] at h
  refine Eq.trans ?_ h
  exact congrArg (wedgeMinor · a) (funext fun i => congrArg
    (fun x : SpecialLinearGroup (Fin m) K => (x : Matrix (Fin m) (Fin m) K)ᵀ) (hu i))

/-- The minors of affine flags are invariant under `SL_m`. -/
theorem affineFlagMinor_smul {k : ℕ} (A : SpecialLinearGroup (Fin m) K)
    (X : Fin k → SpecialLinearGroup (Fin m) K ⧸ unipotentUpper m K) (a : Fin k → ℕ) :
    affineFlagMinor (fun i => A • X i) a = affineFlagMinor X a := by
  obtain ⟨g, rfl⟩ : ∃ g : Fin k → SpecialLinearGroup (Fin m) K, (fun i => (g i :
      SpecialLinearGroup (Fin m) K ⧸ unipotentUpper m K)) = X :=
    ⟨fun i => (X i).out, funext fun i => Quotient.out_eq' (X i)⟩
  have h := wedgeMinor_mul_left (A : GL (Fin m) K) (fun i => (g i : GL (Fin m) K)) a
  have hA : ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det = 1 := A.2
  rw [hA, one_mul] at h
  exact (affineFlagMinor_mk (fun i => A * g i) a).trans (h.trans (affineFlagMinor_mk g a).symm)

/-- The vertex function, read on any local system of its class. -/
theorem vertexFunction_mk
    (L : FlaggedLocalSystem (SpecialLinearGroup (Fin m) K) Γ (unipotentUpper m K) s)
    (v : Γ.Vertex) (a : Fin 3 → ℕ) :
    vertexFunction (Quotient.mk _ L :
        Γ.DecoratedModuli (SpecialLinearGroup (Fin m) K) (unipotentUpper m K) s) v a =
      (-1) ^ ((m - 1) * (a 0 * a 2)) * affineFlagMinor (fun i => L.flag (v, i - 1)) a := by
  obtain ⟨φ, hφ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
    (Quotient.mk_out (s := MulAction.orbitRel (Γ.Vertex → SpecialLinearGroup (Fin m) K) _) L))
  rw [vertexFunction, ← hφ]
  exact congrArg _ (affineFlagMinor_smul (φ v) (fun i => L.flag (v, i - 1)) a)

/-- The edge function, read on any local system of its class. -/
theorem edgeFunction_mk
    (L : FlaggedLocalSystem (SpecialLinearGroup (Fin m) K) Γ (unipotentUpper m K) s)
    (h : Γ.Vertex × Fin 3) (a b : ℕ) :
    edgeFunction (Quotient.mk _ L :
        Γ.DecoratedModuli (SpecialLinearGroup (Fin m) K) (unipotentUpper m K) s) h a b =
      affineFlagMinor (L.edgeFlags h) ![a, b] := by
  obtain ⟨φ, hφ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
    (Quotient.mk_out (s := MulAction.orbitRel (Γ.Vertex → SpecialLinearGroup (Fin m) K) _) L))
  rw [edgeFunction, ← hφ, ← affineFlagMinor_smul (φ h.1) (L.edgeFlags h)]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A minor of affine flags whose first flag is moved to the end. -/
theorem affineFlagMinor_shift {k : ℕ}
    (X : Fin (k + 1) → SpecialLinearGroup (Fin m) K ⧸ unipotentUpper m K) (a : Fin (k + 1) → ℕ) :
    affineFlagMinor (fun i => X (i + 1)) (fun i => a (i + 1)) =
      (-1) ^ ((m - 1) * a 0) * affineFlagMinor X a := by
  refine (wedgeMinor_shift (fun i => ((X i).out : Matrix (Fin m) (Fin m) K)ᵀ) a).trans ?_
  congr 1
  cases m with
  | zero => simp [Subsingleton.elim (finRotate 0) 1]
  | succ n => rw [map_pow, sign_finRotate, ← pow_mul]; simp

/-- The flags `X_k, X_{k+1}, X_{k+2}` with the sign of the vertex function give the same value for
each `k`. -/
theorem sign_mul_affineFlagMinor_add (X : Fin 3 → SpecialLinearGroup (Fin m) K ⧸ unipotentUpper m K)
    (a : Fin 3 → ℕ) (k : Fin 3) :
    (-1) ^ ((m - 1) * (a (0 + k) * a (2 + k))) *
        affineFlagMinor (fun i => X (i + k)) (fun i => a (i + k)) =
      (-1) ^ ((m - 1) * (a 0 * a 2)) * affineFlagMinor X a := by
  have step : ∀ (Y : Fin 3 → SpecialLinearGroup (Fin m) K ⧸ unipotentUpper m K) (b : Fin 3 → ℕ),
      (-1) ^ ((m - 1) * (b 1 * b 0)) * affineFlagMinor (fun i => Y (i + 1)) (fun i => b (i + 1)) =
        (-1) ^ ((m - 1) * (b 0 * b 2)) * affineFlagMinor Y b := by
    intro Y b
    by_cases hb : ∑ i, b i = m
    · rw [affineFlagMinor_shift, ← mul_assoc, ← pow_add]
      congr 1
      rw [Fin.sum_univ_three] at hb
      refine neg_one_pow_congr ?_
      have h : m - 1 = 0 ∨ Even (m - 1) ∨ Even m := by
        rcases Nat.even_or_odd m with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl (Nat.Odd.sub_odd h odd_one))
      rcases h with h | h | h
      · simp [h]
      · simp [h, Nat.even_add]
      · rw [← hb] at h
        simp only [Nat.even_add, Nat.even_mul] at h ⊢
        tauto
    · have h0 : ∑ i, b (i + 1) ≠ m := fun h =>
        hb ((Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) b).symm.trans h)
      simp [affineFlagMinor, wedgeMinor, hb, h0]
  fin_cases k
  · simp
  · exact step X a
  · refine Eq.trans ?_ (step X a)
    have h := step (fun i => X (i + 1)) (fun i => a (i + 1))
    simpa [add_assoc] using h

/-- **The numbering of the triangle.** The vertex function does not depend on the vertex of the
triangle that comes first: two local systems whose flags at `v` and `v'` are the same up to a
cyclic renumbering have the same vertex function there. -/
theorem vertexFunction_renumber
    (L : FlaggedLocalSystem (SpecialLinearGroup (Fin m) K) Γ (unipotentUpper m K) s)
    (L' : FlaggedLocalSystem (SpecialLinearGroup (Fin m) K) Γ' (unipotentUpper m K) s')
    (v : Γ.Vertex) (v' : Γ'.Vertex) (h : ∀ i, L'.flag (v', i) = L.flag (v, i + 1))
    (a : Fin 3 → ℕ) :
    vertexFunction (Quotient.mk _ L' :
        Γ'.DecoratedModuli (SpecialLinearGroup (Fin m) K) (unipotentUpper m K) s') v'
        (fun i => a (i + 1)) =
      vertexFunction (Quotient.mk _ L :
        Γ.DecoratedModuli (SpecialLinearGroup (Fin m) K) (unipotentUpper m K) s) v a := by
  rw [vertexFunction_mk, vertexFunction_mk, ← sign_mul_affineFlagMinor_add _ a 1]
  congr 2
  funext i
  rw [h, sub_add_cancel, add_sub_cancel_right]

/-- When the last of three weights is `0`, the minor is that of the first two frames. -/
theorem wedgeMinor_zero (x : Fin 3 → Fin m → Fin m → K) (a b : ℕ) :
    wedgeMinor x ![a, b, 0] = wedgeMinor ![x 0, x 1] ![a, b] := by
  by_cases h : a + b = m
  · rw [wedgeMinor_eq_rowsDet _ _ (by simpa [Fin.sum_univ_three] using h),
      wedgeMinor_eq_rowsDet _ _ (by simpa [Fin.sum_univ_two] using h)]
    simp [List.ofFn_succ]
  · rw [wedgeMinor, dif_neg (by simpa [Fin.sum_univ_three] using h), wedgeMinor,
      dif_neg (by simpa [Fin.sum_univ_two] using h)]

/-- **The sides of the triangle.** At a point of the side dual to `(v, k)`, where the weight of the
opposite vertex is `0`, the vertex function is the edge function of that side. -/
theorem vertexFunction_side
    (L : Γ.DecoratedModuli (SpecialLinearGroup (Fin m) K) (unipotentUpper m K) s) (v : Γ.Vertex)
    (k : Fin 3) (a : Fin 3 → ℕ) (ha : a (k + 2) = 0) :
    vertexFunction L v a = edgeFunction L (v, k) (a k) (a (k + 1)) := by
  rw [vertexFunction, ← sign_mul_affineFlagMinor_add _ a k, add_comm 2 k, ha, mul_zero, mul_zero,
    pow_zero, one_mul, edgeFunction]
  have h1 : (fun i => a (i + k)) = ![a k, a (k + 1), 0] := by
    funext i
    fin_cases i
    exacts [congrArg a (zero_add k), congrArg a (add_comm 1 k), (congrArg a (add_comm 2 k)).trans ha]
  have h2 : (Quotient.out L).edgeFlags (v, k) =
      ![(Quotient.out L).flag (v, 0 + k - 1), (Quotient.out L).flag (v, 1 + k - 1)] := by
    rw [zero_add, add_sub_cancel_left]
    rfl
  rw [h1, h2]
  refine (wedgeMinor_zero _ _ _).trans (congrArg (wedgeMinor · _) (funext fun i => ?_))
  fin_cases i <;> rfl

/-- Central elements `c_i · 1` multiply a minor of affine flags by the powers of the `c_i`. -/
theorem affineFlagMinor_central {k : ℕ} (z : Fin k → SpecialLinearGroup (Fin m) K) (c : Fin k → K)
    (hz : ∀ i, (z i : Matrix (Fin m) (Fin m) K) = c i • 1)
    (X : Fin k → SpecialLinearGroup (Fin m) K ⧸ unipotentUpper m K) (a : Fin k → ℕ) :
    affineFlagMinor (fun i => z i • X i) a = (∏ i, c i ^ a i) * affineFlagMinor X a := by
  have hw : ∀ x : Fin k → Fin m → Fin m → K,
      wedgeMinor (fun i => c i • x i) a = (∏ i, c i ^ a i) * wedgeMinor x a := fun x => by
    unfold wedgeMinor
    split_ifs with h
    · have h1 : ∏ j : Fin m, c (finSigmaFinEquiv.symm (Fin.cast h.symm j)).1 = ∏ i, c i ^ a i := by
        rw [← Equiv.prod_comp (finSigmaFinEquiv.trans (finCongr h)), Fintype.prod_sigma]
        simp
      rw [← h1, ← Matrix.det_mul_column]
      rfl
    · simp
  obtain ⟨g, rfl⟩ : ∃ g : Fin k → SpecialLinearGroup (Fin m) K, (fun i => (g i :
      SpecialLinearGroup (Fin m) K ⧸ unipotentUpper m K)) = X :=
    ⟨fun i => (X i).out, funext fun i => Quotient.out_eq' (X i)⟩
  refine (affineFlagMinor_mk (fun i => z i * g i) a).trans (Eq.trans ?_ ((hw _).trans
    (congrArg _ (affineFlagMinor_mk g a).symm)))
  congr 1
  funext i
  rw [SpecialLinearGroup.coe_mul, hz, smul_mul_assoc, one_mul]
  rfl

/-- The edge flags seen from the other end of an inner edge: up to the transport `T` across the
edge, the pair `(X, Y)` becomes `(s⁻¹ Y, X)`. -/
theorem edgeFlags_pair {G : Type*} [Group G] {P : Subgroup G} {s : Subgroup.center G}
    (L : FlaggedLocalSystem G Γ P s) {h : Γ.Vertex × Fin 3} (hh : Γ.pair h ≠ h) :
    L.edgeFlags (Γ.pair h) = fun i => L.conn.transport h •
      (![((s : G)⁻¹ • L.flag h), L.flag (h.1, h.2 - 1)] : Fin 2 → G ⧸ P) i := by
  have hp := Γ.pair_involutive h
  have h1 := L.flag_flat (h.1, h.2 - 1) (by simpa using hh)
  have h2 := L.flag_flat ((Γ.pair h).1, (Γ.pair h).2 - 1) (by simpa [hp] using hh.symm)
  simp only [faceSucc, sub_add_cancel, Prod.mk.eta, hp] at h1 h2
  have h3 := L.conn.transport_pair h hh
  funext i
  fin_cases i
  · refine (inv_smul_eq_iff.2 h2).symm.trans ?_
    show _ = L.conn.transport h • (s : G)⁻¹ • L.flag h
    rw [smul_smul, eq_mul_inv_of_mul_eq h3, _root_.mul_inv_rev, inv_inv]
  · exact h1

/-- **The two ends of an edge.** For FG's `s = s_G = (-1)^(m-1)` the edge functions of an inner edge
are the same from both triangles. -/
theorem edgeFunction_pair
    (hs : ((s : SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) = (-1 : K) ^ (m - 1) • 1)
    (L : Γ.DecoratedModuli (SpecialLinearGroup (Fin m) K) (unipotentUpper m K) s)
    {h : Γ.Vertex × Fin 3} (hh : Γ.pair h ≠ h) (a b : ℕ) :
    edgeFunction L (Γ.pair h) b a = edgeFunction L h a b := by
  induction L using Quotient.inductionOn with | _ L
  have hinv : (s : SpecialLinearGroup (Fin m) K)⁻¹ = s := by
    refine inv_eq_of_mul_eq_one_left (Subtype.ext ?_)
    rw [SpecialLinearGroup.coe_mul, hs, smul_mul_smul_comm, ← pow_add, ← two_mul, pow_mul]
    simp
  have h1 := affineFlagMinor_central ![(s : SpecialLinearGroup (Fin m) K), 1]
    ![(-1 : K) ^ (m - 1), 1] (fun i => by fin_cases i; exacts [hs, by simp])
    ![L.flag h, L.flag (h.1, h.2 - 1)] ![b, a]
  have h2 := affineFlagMinor_shift (L.edgeFlags h) ![a, b]
  have h3 : (fun i => L.edgeFlags h (i + 1)) = ![L.flag h, L.flag (h.1, h.2 - 1)] := by
    funext i; fin_cases i <;> rfl
  have h4 : (fun i => (![a, b] : Fin 2 → ℕ) (i + 1)) = ![b, a] := by
    funext i; fin_cases i <;> rfl
  have h5 : (fun i => (![(s : SpecialLinearGroup (Fin m) K), 1] : Fin 2 → _) i •
      (![L.flag h, L.flag (h.1, h.2 - 1)] : Fin 2 → _) i) =
        ![(s : SpecialLinearGroup (Fin m) K) • L.flag h, L.flag (h.1, h.2 - 1)] := by
    funext i; fin_cases i; exacts [rfl, one_smul _ _]
  rw [h3, h4] at h2
  rw [edgeFunction_mk, edgeFunction_mk, edgeFlags_pair L hh, affineFlagMinor_smul, hinv, ← h5, h1,
    h2]
  by_cases hab : a + b = m
  · rw [← mul_assoc, Fin.prod_univ_two]
    convert one_mul (affineFlagMinor (L.edgeFlags h) ![a, b]) using 2
    simp only [cons_val_zero, cons_val_one, one_pow, mul_one, ← pow_mul, ← pow_add, ← mul_add]
    rw [add_comm b a, hab, mul_comm]
    exact (Nat.even_mul_pred_self m).neg_one_pow
  · have h0 : affineFlagMinor (L.edgeFlags h) ![a, b] = 0 :=
      dif_neg (by simpa [Fin.sum_univ_two] using hab)
    rw [h0, mul_zero, mul_zero]

/-- The vertex function at `v`, with the weights `x, y, z` at the corners `(v, k - 1)`, `(v, k)` and
`(v, k + 1)`. -/
theorem vertexFunction_from
    (L : FlaggedLocalSystem (SpecialLinearGroup (Fin m) K) Γ (unipotentUpper m K) s)
    (c : Γ.Vertex × Fin 3) (w : Fin 3 → ℕ) :
    vertexFunction (Quotient.mk _ L :
        Γ.DecoratedModuli (SpecialLinearGroup (Fin m) K) (unipotentUpper m K) s) c.1
        (fun i => w (i - c.2)) =
      (-1) ^ ((m - 1) * (w 0 * w 2)) *
        affineFlagMinor ![L.flag (c.1, c.2 - 1), L.flag c, L.flag (c.1, c.2 + 1)] w := by
  refine (vertexFunction_mk L c.1 _).trans ((sign_mul_affineFlagMinor_add
    (fun i => L.flag (c.1, i - 1)) (fun i => w (i - c.2)) c.2).symm.trans ?_)
  simp only [add_sub_cancel_right]
  congr 2
  funext i
  fin_cases i
  · exact congrArg (fun j => L.flag (c.1, j - 1)) (zero_add c.2)
  · exact congrArg (fun j => L.flag (c.1, j)) (add_sub_cancel_left 1 c.2)
  · refine congrArg (fun j => L.flag (c.1, j)) ?_
    show 2 + c.2 - 1 = c.2 + 1
    generalize c.2 = k
    fin_cases k <;> rfl

/-- **Proposition 9.1 of the source inside a triangle.** The function `X^v` of the flags at `v` is the
product of the vertex functions around it. -/
theorem vertexXRatio_eq_vertexFunction
    (L : FlaggedLocalSystem (SpecialLinearGroup (Fin m) K) Γ (unipotentUpper m K) s)
    (v : Γ.Vertex) (g : Fin 3 → SpecialLinearGroup (Fin m) K) (hg : ∀ i, L.flag (v, i - 1) = g i)
    (V : ℕ → ℕ → ℕ → K) (hV : ∀ a b c, V a b c = vertexFunction (Quotient.mk _ L :
      Γ.DecoratedModuli (SpecialLinearGroup (Fin m) K) (unipotentUpper m K) s) v ![a, b, c])
    (a b c : ℕ) :
    vertexXRatio (fun i => (g i : Matrix (Fin m) (Fin m) K)ᵀ) ![a + 1, b + 1, c + 1] =
      V a (b + 2) (c + 1) * V (a + 1) b (c + 2) * V (a + 2) (b + 1) c /
        (V (a + 2) b (c + 1) * V (a + 1) (b + 2) c * V a (b + 1) (c + 2)) := by
  have hV' : ∀ x y z, V x y z = (-1) ^ ((m - 1) * (x * z)) *
      wedgeMinor (fun i => (g i : Matrix (Fin m) (Fin m) K)ᵀ) ![x, y, z] := fun x y z => by
    rw [hV, vertexFunction_mk, ← affineFlagMinor_mk]
    simp only [hg]
    rfl
  have e : ∀ w w' : Fin 3 → ℕ, w 0 = w' 0 → w 1 = w' 1 → w 2 = w' 2 → w = w' := fun w w' h0 h1 h2 =>
    funext fun i => by fin_cases i; exacts [h0, h1, h2]
  simp only [vertexXRatio, hV']
  rw [e (_ - Pi.single 0 1 + Pi.single 1 1) ![a, b + 2, c + 1] rfl rfl rfl,
    e (_ - Pi.single 1 1 + Pi.single 2 1) ![a + 1, b, c + 2] rfl rfl rfl,
    e (_ - Pi.single 2 1 + Pi.single 0 1) ![a + 2, b + 1, c] rfl rfl rfl,
    e (_ + Pi.single 0 1 - Pi.single 1 1) ![a + 2, b, c + 1] rfl rfl rfl,
    e (_ + Pi.single 1 1 - Pi.single 2 1) ![a + 1, b + 2, c] rfl rfl rfl,
    e (_ + Pi.single 2 1 - Pi.single 0 1) ![a, b + 1, c + 2] rfl rfl rfl]
  have h0 : ∀ n, (-1 : K) ^ n ≠ 0 := fun n => pow_ne_zero n (neg_ne_zero.2 one_ne_zero)
  have h1 : ∀ p q r p' q' r' : ℕ, p + q + r = p' + q' + r' → ∀ x y z x' y' z' : K,
      x * y * z / (x' * y' * z') = (-1) ^ ((m - 1) * p) * x * ((-1) ^ ((m - 1) * q) * y) *
        ((-1) ^ ((m - 1) * r) * z) / ((-1) ^ ((m - 1) * p') * x' * ((-1) ^ ((m - 1) * q') * y') *
        ((-1) ^ ((m - 1) * r') * z')) := fun p q r p' q' r' h x y z x' y' z' => by
    have h2 : (-1 : K) ^ ((m - 1) * p) * (-1) ^ ((m - 1) * q) * (-1) ^ ((m - 1) * r) =
        (-1) ^ ((m - 1) * p') * (-1) ^ ((m - 1) * q') * (-1) ^ ((m - 1) * r') := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add, h]
    rw [show ∀ u v w x y z : K, u * x * (v * y) * (w * z) = u * v * w * (x * y * z) by intros; ring,
      show ∀ u v w x y z : K, u * x * (v * y) * (w * z) = u * v * w * (x * y * z) by intros; ring,
      h2, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (h0 _) (h0 _)) (h0 _))]
  exact h1 _ _ _ _ _ _ (by ring) _ _ _ _ _ _

/-- The minor of four frames, one of which has the weight `0`, is that of the other three. -/
theorem wedgeMinor_four_zero (x : Fin 4 → Fin m → Fin m → K) (a b c : ℕ) :
    wedgeMinor x ![a, b, c, 0] = wedgeMinor ![x 0, x 1, x 2] ![a, b, c] ∧
      wedgeMinor x ![a, 0, b, c] = wedgeMinor ![x 0, x 2, x 3] ![a, b, c] := by
  by_cases h : a + b + c = m
  · rw [wedgeMinor_eq_rowsDet _ _ (by simpa [Fin.sum_univ_four] using h),
      wedgeMinor_eq_rowsDet _ _ (by simpa [Fin.sum_univ_three] using h),
      wedgeMinor_eq_rowsDet _ _ (by simpa [Fin.sum_univ_four] using h),
      wedgeMinor_eq_rowsDet _ _ (by simpa [Fin.sum_univ_three] using h)]
    simp [List.ofFn_succ, Fin.succ]
  · rw [wedgeMinor, dif_neg (by simpa [Fin.sum_univ_four] using h), wedgeMinor,
      dif_neg (by simpa [Fin.sum_univ_three] using h), wedgeMinor,
      dif_neg (by simpa [Fin.sum_univ_four] using h), wedgeMinor,
      dif_neg (by simpa [Fin.sum_univ_three] using h)]
    exact ⟨rfl, rfl⟩

/-- **Proposition 9.1 of the source at an edge.** For FG's `s = s_G = (-1)^(m-1)` the function `X^e` of
the four flags at an inner edge is the product of the vertex functions around it in the two
triangles.  `V c x y z` is the vertex function at `c.1` with the weights `x`, `y` at the two ends of
the edge and `z` at the opposite corner. -/
theorem edgeXRatio_eq_vertexFunction
    (hs : ((s : SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) = (-1 : K) ^ (m - 1) • 1)
    (L : FlaggedLocalSystem (SpecialLinearGroup (Fin m) K) Γ (unipotentUpper m K) s)
    {h : Γ.Vertex × Fin 3} (hh : Γ.pair h ≠ h) (g : Fin 4 → SpecialLinearGroup (Fin m) K)
    (hg : ∀ i, L.quadFlags h i = g i) (V : Γ.Vertex × Fin 3 → ℕ → ℕ → ℕ → K)
    (hV : ∀ c x y z, V c x y z = vertexFunction (Quotient.mk _ L :
      Γ.DecoratedModuli (SpecialLinearGroup (Fin m) K) (unipotentUpper m K) s) c.1
        fun i => (![x, y, z] : Fin 3 → ℕ) (i - c.2))
    {a b : ℕ} (hab : a + b + 2 = m) :
    edgeXRatio (fun i => (g i : Matrix (Fin m) (Fin m) K)ᵀ) (a + 1) (b + 1) =
      V (Γ.pair h) (a + 1) b 1 * V h (b + 1) a 1 / (V (Γ.pair h) a (b + 1) 1 * V h b (a + 1) 1) := by
  have hp := Γ.pair_involutive h
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → Fin m → Fin m → K, ∀ i, x i = (g i : Matrix (Fin m) (Fin m) K)ᵀ :=
    ⟨_, fun _ => rfl⟩
  have hmk : ∀ (i j k : Fin 4) (w : Fin 3 → ℕ), affineFlagMinor
      ![L.quadFlags h i, L.quadFlags h j, L.quadFlags h k] w = wedgeMinor ![x i, x j, x k] w := by
    intro i j k w
    rw [hg, hg, hg, hx, hx, hx]
    refine Eq.trans (congrArg (affineFlagMinor · w) ?_) ((affineFlagMinor_mk ![g i, g j, g k] w).trans
      (congrArg (wedgeMinor · w) ?_)) <;> funext l <;> fin_cases l <;> rfl
  have h1 : ∀ p q, V h p q 1 = wedgeMinor x ![q, 1, p, 0] := fun p q => by
    have e := affineFlagMinor_shift ![L.quadFlags h 2, L.quadFlags h 0, L.quadFlags h 1] ![p, q, 1]
    have e1 : (fun i => (![L.quadFlags h 2, L.quadFlags h 0, L.quadFlags h 1] : Fin 3 → _) (i + 1)) =
        ![L.quadFlags h 0, L.quadFlags h 1, L.quadFlags h 2] := by
      funext i; fin_cases i <;> rfl
    have e2 : (fun i => (![p, q, 1] : Fin 3 → ℕ) (i + 1)) = ![q, 1, p] := by
      funext i; fin_cases i <;> rfl
    rw [e1, e2, hmk, ← (wedgeMinor_four_zero x q 1 p).1] at e
    rw [hV, vertexFunction_from L h ![p, q, 1], e]
    simp only [cons_val_zero, cons_val, mul_one]
    rfl
  have h2 : ∀ p q, p + q + 1 = m → V (Γ.pair h) p q 1 =
      (-1) ^ (m - 1) * wedgeMinor x ![p, 0, q, 1] := fun p q hpq => by
    have f1 := L.flag_flat (h.1, h.2 - 1) (by simpa using hh)
    have f2 := L.flag_flat ((Γ.pair h).1, (Γ.pair h).2 - 1) (by simpa [hp] using hh.symm)
    simp only [faceSucc, sub_add_cancel, Prod.mk.eta, hp] at f1 f2
    have e := affineFlagMinor_central ![1, (s : SpecialLinearGroup (Fin m) K), 1]
      ![1, (-1 : K) ^ (m - 1), 1] (fun i => by fin_cases i; exacts [by simp, hs, by simp])
      ![L.quadFlags h 0, L.quadFlags h 2, L.quadFlags h 3] ![p, q, 1]
    have e2 : (fun i => L.conn.transport (Γ.pair h) • (![L.flag ((Γ.pair h).1, (Γ.pair h).2 - 1),
        L.flag (Γ.pair h), L.flag ((Γ.pair h).1, (Γ.pair h).2 + 1)] : Fin 3 → _) i) =
        fun i => (![1, (s : SpecialLinearGroup (Fin m) K), 1] : Fin 3 → _) i •
          (![L.quadFlags h 0, L.quadFlags h 2, L.quadFlags h 3] : Fin 3 → _) i := by
      funext i
      fin_cases i
      · exact f2.symm.trans (one_smul _ _).symm
      · show L.conn.transport (Γ.pair h) • L.flag (Γ.pair h) = (s : SpecialLinearGroup (Fin m) K) •
          L.flag (h.1, h.2 - 1)
        rw [f1, smul_smul, L.conn.transport_pair h hh]
      · exact (one_smul _ _).symm
    rw [hV, vertexFunction_from L (Γ.pair h) ![p, q, 1],
      ← affineFlagMinor_smul (L.conn.transport (Γ.pair h)), e2, e, hmk,
      ← (wedgeMinor_four_zero x p q 1).2, ← mul_assoc, Fin.prod_univ_three]
    congr 1
    simp only [cons_val_zero, cons_val_one, cons_val, one_pow, mul_one, one_mul, ← pow_mul,
      ← pow_add, ← mul_add]
    rw [show p + q = m - 1 by omega, pow_mul]
    rcases neg_one_pow_eq_or K (m - 1) with h | h <;> rw [h] <;> simp [h]
  rw [h1, h1, h2 _ _ (by omega), h2 _ _ (by omega), mul_assoc, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)), ← funext hx]
  rfl

end AdditionalLemmas.VertexFunction
