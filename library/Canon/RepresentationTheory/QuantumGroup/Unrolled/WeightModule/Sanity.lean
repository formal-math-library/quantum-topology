import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Canon.QuantumGroup.UnrolledSimple
import Canon.CGP.Scalars
import Canon.Models.QuantumSl2Intertwiner
import Canon.Lemmas.QuantumSl2.Unrolled.Normalization
import Canon.Lemmas.QuantumSl2.Unrolled.SimpleShift
import Canon.Lemmas.QuantumSl2.Unrolled.TensorUnitAssoc
import Canon.Lemmas.QuantumSl2Unrolled.RestrictedHopf
import Canon.Lemmas.QuantumSl2Unrolled.RestrictedHopfAtThree
import Canon.RingTheory.HopfAlgebra.Spherical.HopfLaws
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

universe u

open Complex TensorProduct

namespace QuantumSl2

open WeightModule

/-- The generators act on `ofHighestWeight` by `highestWeightAction`. -/
theorem ofHighestWeight_ρ_gen (r : ℕ) [r.AtLeastTwo] (μ : ℂ) (n : ℕ) (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r) (g : GeneratorH) :
    (ofHighestWeight r μ n hn h).ρ (Restricted.gen g) = highestWeightAction r μ n g := by
  show highestWeightRep r μ n hn h (Restricted.gen g) = highestWeightAction r μ n g
  simp only [highestWeightRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- The weights of `ofHighestWeight r μ n` are `μ − 2j`, `0 ≤ j < n`. -/
theorem weights_ofHighestWeight (r : ℕ) [r.AtLeastTwo] (μ : ℂ) (n : ℕ) (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r) :
    (ofHighestWeight r μ n hn h).weights = Set.range fun j : Fin n => μ - 2 * ((j : ℕ) : ℂ) := by
  ext ν
  simp only [weights, Set.mem_ofPred_eq, Set.mem_range, ofHighestWeight_ρ_gen]
  constructor
  · intro hν
    obtain ⟨v, hv, hv0⟩ := hν.exists_hasEigenvector
    have hv' := Module.End.mem_eigenspace_iff.mp hv
    obtain ⟨l, hl⟩ : ∃ l, v l ≠ 0 := by
      by_contra hc
      exact hv0 (funext fun l => by by_contra hl; exact hc ⟨l, hl⟩)
    have := congr_fun hv' l
    change (μ - 2 * ((l : ℕ) : ℂ)) * v l = ν * v l at this
    exact ⟨l, mul_right_cancel₀ hl this⟩
  · rintro ⟨j, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (Pi.single j (1 : ℂ) : Fin n → ℂ))
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 => by
        have h1 := congr_fun h0 j
        simp only [Pi.single_eq_same] at h1
        exact one_ne_zero h1⟩
    funext l
    show (μ - 2 * ((l : ℕ) : ℂ)) * (Pi.single j (1 : ℂ) : Fin n → ℂ) l =
      (μ - 2 * ((j : ℕ) : ℂ)) * (Pi.single j (1 : ℂ) : Fin n → ℂ) l
    by_cases hjl : l = j
    · rw [hjl]
    · simp [hjl]

/-- Real part of `μ − 2m`. -/
theorem re_sub_two_mul (μ : ℂ) (m : ℕ) : (μ - 2 * (m : ℂ)).re = μ.re - 2 * m := by simp

/-- The highest weight of `ofHighestWeight r μ n` (`n ≥ 1`) is `μ`. -/
theorem highestWeight_ofHighestWeight (r : ℕ) [r.AtLeastTwo] (μ : ℂ) (n : ℕ) (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r) (hn1 : 0 < n) :
    (ofHighestWeight r μ n hn h).highestWeight = μ := by
  have hw := weights_ofHighestWeight r μ n hn h
  have key : ∀ ν ∈ (ofHighestWeight r μ n hn h).weights, ν.re ≤ μ.re ∧ (μ.re ≤ ν.re → ν = μ) := by
    intro ν hν
    rw [hw] at hν
    obtain ⟨j, rfl⟩ := hν
    rw [re_sub_two_mul]
    have hj : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    refine ⟨by linarith, fun hle => ?_⟩
    have hj0 : (j : ℕ) = 0 := by
      have : ((j : ℕ) : ℝ) = 0 := by linarith
      exact_mod_cast this
    simp [hj0]
  have hμ : μ ∈ (ofHighestWeight r μ n hn h).weights := by
    rw [hw]; exact ⟨⟨0, hn1⟩, by simp⟩
  have hex : ∃ μ' ∈ (ofHighestWeight r μ n hn h).weights,
      ∀ ν ∈ (ofHighestWeight r μ n hn h).weights, ν.re ≤ μ'.re :=
    ⟨μ, hμ, fun ν hν => (key ν hν).1⟩
  unfold highestWeight
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  exact (key _ h1).2 (h2 μ hμ)

/-- The lowest weight of `ofHighestWeight r μ n` (`n ≥ 1`) is `μ − 2(n − 1)`. -/
theorem lowestWeight_ofHighestWeight (r : ℕ) [r.AtLeastTwo] (μ : ℂ) (n : ℕ) (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r) (hn1 : 0 < n) :
    (ofHighestWeight r μ n hn h).lowestWeight = μ - 2 * ((n - 1 : ℕ) : ℂ) := by
  have hw := weights_ofHighestWeight r μ n hn h
  have key : ∀ ν ∈ (ofHighestWeight r μ n hn h).weights,
      (μ - 2 * ((n - 1 : ℕ) : ℂ)).re ≤ ν.re ∧
        (ν.re ≤ (μ - 2 * ((n - 1 : ℕ) : ℂ)).re → ν = μ - 2 * ((n - 1 : ℕ) : ℂ)) := by
    intro ν hν
    rw [hw] at hν
    obtain ⟨j, rfl⟩ := hν
    rw [re_sub_two_mul, re_sub_two_mul]
    have hj : ((j : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt j.isLt
    refine ⟨by linarith, fun hle => ?_⟩
    have hj' : (j : ℕ) = n - 1 := by
      have : ((j : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    simp only [hj']
  have hlow : μ - 2 * ((n - 1 : ℕ) : ℂ) ∈ (ofHighestWeight r μ n hn h).weights := by
    rw [hw]; exact ⟨⟨n - 1, by omega⟩, rfl⟩
  have hex : ∃ μ' ∈ (ofHighestWeight r μ n hn h).weights,
      ∀ ν ∈ (ofHighestWeight r μ n hn h).weights, μ'.re ≤ ν.re :=
    ⟨_, hlow, fun ν hν => (key ν hν).1⟩
  unfold lowestWeight
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  exact (key _ h1).2 (h2 _ hlow)

/-- `ofHighestWeight r μ n` is homogeneous of degree `μ mod 2ℤ`. -/
theorem isHomogeneous_ofHighestWeight (r : ℕ) [r.AtLeastTwo] (μ : ℂ) (n : ℕ) (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r) :
    (ofHighestWeight r μ n hn h).IsHomogeneous (μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  intro ν hν
  rw [weights_ofHighestWeight] at hν
  obtain ⟨j, rfl⟩ := hν
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-(j : ℤ), by rw [zsmul_eq_mul]; push_cast; ring⟩

/-- The zero weight module. -/
noncomputable def zeroModule (r : ℕ) [r.AtLeastTwo] : WeightModule.{0} r :=
  ofHighestWeight r 0 0 (Nat.zero_le r) ⟨0, Or.inl (by simp)⟩

/-- The power `q ^ x` is that of the scalars of the non-semisimple invariants. -/
theorem qPow_eq_cgp_qPow (r : ℕ) (x : ℂ) : qPow r x = CGP.qPow r x :=
  rfl

/-- `q^r = e^{π√−1} = −1` (`r ≥ 1`): `q = e^{π√−1/r}` is a primitive `2r`-th root of unity. -/
theorem qPow_self (r : ℕ) (hr : r ≠ 0) : qPow r r = -1 := by
  rw [qPow, mul_div_assoc, div_self (Nat.cast_ne_zero.mpr hr), mul_one, Complex.exp_pi_mul_I]

/-- At `r = 2`, `q = i` and `{1} = q − q⁻¹ = 2i`. -/
theorem qBracket_two_one : qBracket 2 1 = 2 * I := by
  have h1 : qPow 2 1 = I := by
    rw [qPow, show (Real.pi : ℂ) * I * 1 / ((2 : ℕ) : ℂ) = (Real.pi / 2 : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  have h2 : qPow 2 (-1) = -I := by
    rw [qPow, show (Real.pi : ℂ) * I * (-1) / ((2 : ℕ) : ℂ) = (-(Real.pi / 2) : ℂ) * I by
      push_cast; ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two]
    ring
  rw [qBracket, h1, h2]
  ring

/-- Outside the print's range (`r ≥ 2`), a convention of this library: at `r = 0` the division
by zero makes `q^x = 1` for every `x`. -/
theorem qPow_zero_left (x : ℂ) : qPow 0 x = 1 := by
  simp only [qPow, Nat.cast_zero, div_zero, exp_zero]

/-- In a weight module, `K` has eigenvalue `q^λ` for every weight `λ` (`K = q^H`). -/
theorem hasEigenvalue_K_of_mem_weights {r : ℕ} (M : WeightModule.{u} r) {μ : ℂ}
    (hμ : μ ∈ M.weights) : (M.ρ (Restricted.gen .K)).HasEigenvalue (qPow r μ) := by
  obtain ⟨v, hv, hv0⟩ :=
    (show (M.ρ (Restricted.gen .H)).HasEigenvalue μ from hμ).exists_hasEigenvector
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (M.k_eq_qPow μ v hv), hv0⟩

/-- The zero module has no weights. -/
theorem weights_zeroModule (r : ℕ) [r.AtLeastTwo] : (zeroModule r).weights = ∅ := by
  rw [zeroModule, weights_ofHighestWeight]
  exact Set.range_eq_empty _

/-- `S_1` at `r = 3` has exactly the weights `1` and `−1`. -/
theorem weights_standardSimple_three_one :
    (standardSimple 3 ⟨1, by norm_num⟩).weights = {1, -1} := by
  rw [standardSimple, weights_ofHighestWeight]
  ext ν
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    rcases j with ⟨j, hj⟩
    interval_cases j <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨1, by norm_num⟩, by norm_num⟩

/-- The zero module lies in every graded piece `C_α`. -/
theorem isHomogeneous_zeroModule (r : ℕ) [r.AtLeastTwo]
    (α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (zeroModule r).IsHomogeneous α := by
  intro μ hμ
  rw [weights_zeroModule] at hμ
  simp at hμ

/-- `S_i` is homogeneous of degree `i mod 2`. -/
theorem isHomogeneous_standardSimple (r : ℕ) [r.AtLeastTwo] (i : Fin r) :
    (standardSimple r i).IsHomogeneous (((i : ℕ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
  isHomogeneous_ofHighestWeight _ _ _ _ _

/-- `S_1` (at `r = 3`) is not homogeneous of degree `0`: `1 ∉ 2ℤ`. -/
theorem not_isHomogeneous_standardSimple_three_one_zero :
    ¬ (standardSimple 3 ⟨1, by norm_num⟩).IsHomogeneous 0 := by
  intro hh
  have h1 : (1 : ℂ) ∈ (standardSimple 3 ⟨1, by norm_num⟩).weights := by
    rw [weights_standardSimple_three_one]; simp
  have h0 := hh 1 h1
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
  obtain ⟨k, hk⟩ := h0
  rw [zsmul_eq_mul] at hk
  have h2 : ((k * 2 : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; exact hk
  have := Int.cast_injective h2
  omega

/-- `H` acts on `v ⊗ w` by `H v ⊗ w + v ⊗ H w`. -/
theorem tensorObj_ρ_H_tmul {r : ℕ} (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{u} r) (v : M) (w : N) :
    (tensorObj Δ M N).ρ (Restricted.gen .H) (v ⊗ₜ w : M ⊗[ℂ] N) =
      M.ρ (Restricted.gen .H) v ⊗ₜ w + v ⊗ₜ N.ρ (Restricted.gen .H) w := by
  show (Module.endTensorEndAlgHom.comp ((Algebra.TensorProduct.map M.ρ N.ρ).comp Δ.comul))
      (Restricted.gen .H) (v ⊗ₜ w) = _
  simp only [AlgHom.comp_apply, Δ.comul_H, map_add, Algebra.TensorProduct.map_tmul, map_one,
    Module.endTensorEndAlgHom_apply, LinearMap.add_apply, AlgebraTensorModule.map_tmul,
    Module.End.one_apply]
  rfl

/-- Every weight of `M ⊗ N` is a sum `μ + ν` of a weight of `M` and a weight of `N`. -/
theorem weights_tensorObj_subset {r : ℕ} (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{u} r) :
    (tensorObj Δ M N).weights ⊆ {l | ∃ μ ∈ M.weights, ∃ ν ∈ N.weights, l = μ + ν} := by
  intro l hl
  by_contra hc
  set T := (tensorObj Δ M N).ρ (Restricted.gen .H)
  have htop : ⊤ ≤ ⨆ (j) (_ : j ≠ l), T.eigenspace j := by
    rintro x -
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul v w =>
      have hv : v ∈ ⨆ μ, (M.ρ (Restricted.gen .H)).eigenspace μ :=
        M.iSup_eigenspace ▸ Submodule.mem_top
      have hw : w ∈ ⨆ ν, (N.ρ (Restricted.gen .H)).eigenspace ν :=
        N.iSup_eigenspace ▸ Submodule.mem_top
      refine Submodule.iSup_induction _
        (motive := fun v => v ⊗ₜ w ∈ ⨆ (j) (_ : j ≠ l), T.eigenspace j) hv (fun μ v hv => ?_)
        (by rw [zero_tmul]; exact zero_mem _) fun v v' h h' => by rw [add_tmul]; exact add_mem h h'
      refine Submodule.iSup_induction _
        (motive := fun w => v ⊗ₜ w ∈ ⨆ (j) (_ : j ≠ l), T.eigenspace j) hw (fun ν w hw => ?_)
        (by rw [tmul_zero]; exact zero_mem _) fun w w' h h' => by rw [tmul_add]; exact add_mem h h'
      by_cases hv0 : v = 0
      · rw [hv0, zero_tmul]; exact zero_mem _
      by_cases hw0 : w = 0
      · rw [hw0, tmul_zero]; exact zero_mem _
      have hμ : μ ∈ M.weights := Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv0⟩
      have hν : ν ∈ N.weights := Module.End.hasEigenvalue_of_hasEigenvector ⟨hw, hw0⟩
      have hne : μ + ν ≠ l := fun h => hc ⟨μ, hμ, ν, hν, h.symm⟩
      have hmem : (show tensorObj Δ M N from v ⊗ₜ w) ∈ T.eigenspace (μ + ν) := by
        rw [Module.End.mem_eigenspace_iff] at hv hw
        refine Module.End.mem_eigenspace_iff.mpr ((tensorObj_ρ_H_tmul Δ M N v w).trans ?_)
        rw [hv, hw]
        exact (by rw [tmul_smul, ← smul_tmul', add_smul] :
          (μ • v) ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] (ν • w) = (μ + ν) • (v ⊗ₜ[ℂ] w))
      exact Submodule.mem_iSup_of_mem (M := (tensorObj Δ M N).carrier) (μ + ν)
        (Submodule.mem_iSup_of_mem (M := (tensorObj Δ M N).carrier) hne hmem)
  have hind := (Module.End.eigenspaces_iSupIndep T) l
  rw [top_unique htop, disjoint_top] at hind
  exact Module.End.hasEigenvalue_iff.mp hl hind

/-- The grading is multiplicative: `C_α ⊗ C_β ⊆ C_{α+β}`. -/
theorem isHomogeneous_tensorObj {r : ℕ} (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    {M N : WeightModule.{u} r} {α β : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hM : M.IsHomogeneous α) (hN : N.IsHomogeneous β) :
    (tensorObj Δ M N).IsHomogeneous (α + β) := by
  intro l hl
  obtain ⟨μ, hμ, ν, hν, rfl⟩ := weights_tensorObj_subset Δ M N hl
  rw [QuotientAddGroup.mk_add, hM μ hμ, hN ν hν]

open CategoryTheory in
/-- The tensor product of identities is the identity: `𝟙 M ⊗ 𝟙 N = 𝟙 (M ⊗ N)`. -/
theorem tensorHom_id {r : ℕ} (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{u} r) :
    tensorHom Δ (𝟙 M) (𝟙 N) = 𝟙 (tensorObj Δ M N) :=
  Hom.ext TensorProduct.map_id

/-- A morphism between homogeneous modules of different degrees is the zero morphism. -/
theorem eq_zero_of_isHomogeneous_of_ne {r : ℕ} {M N : WeightModule.{u} r}
    {α β : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hM : M.IsHomogeneous α) (hN : N.IsHomogeneous β)
    (hαβ : α ≠ β) (f : M ⟶ N) : f = 0 := by
  refine Hom.ext (LinearMap.ext fun x => ?_)
  have hx : x ∈ ⨆ μ, (M.ρ (Restricted.gen .H)).eigenspace μ :=
    M.iSup_eigenspace ▸ Submodule.mem_top
  refine Submodule.iSup_induction _
    (motive := fun x => f.toLinearMap x = (0 : M ⟶ N).toLinearMap x) hx (fun μ v hv => ?_)
    (by rw [map_zero, map_zero]) fun x y h h' => by rw [map_add, map_add, h, h']
  show f.toLinearMap v = 0
  by_contra hf
  have hv0 : v ≠ 0 := fun h => hf (by rw [h, map_zero])
  have hfv : f.toLinearMap v ∈ (N.ρ (Restricted.gen .H)).eigenspace μ := by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [← LinearMap.comp_apply (N.ρ _), ← f.comm, LinearMap.comp_apply, hv, map_smul]
  exact hαβ ((hM μ (Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv0⟩)).symm.trans
    (hN μ (Module.End.hasEigenvalue_of_hasEigenvector ⟨hfv, hf⟩)))

/-- `S_i` has highest weight `i`. -/
theorem highestWeight_standardSimple (r : ℕ) [r.AtLeastTwo] (i : Fin r) :
    (standardSimple r i).highestWeight = (i : ℕ) :=
  highestWeight_ofHighestWeight _ _ _ _ _ (Nat.succ_pos _)

/-- The decided degenerate convention: the zero module, which has no weight, has highest and
lowest weight `0`. -/
theorem highestWeight_lowestWeight_zeroModule (r : ℕ) [r.AtLeastTwo] :
    (zeroModule r).highestWeight = 0 ∧ (zeroModule r).lowestWeight = 0 := by
  have h : ∀ μ, μ ∉ (zeroModule r).weights := fun μ => by
    rw [weights_zeroModule]; exact Set.notMem_empty μ
  unfold highestWeight lowestWeight
  refine ⟨dif_neg ?_, dif_neg ?_⟩ <;> rintro ⟨μ, hμ, -⟩ <;> exact h μ hμ

/-- `S_i` has lowest weight `−i`. -/
theorem lowestWeight_standardSimple (r : ℕ) [r.AtLeastTwo] (i : Fin r) :
    (standardSimple r i).lowestWeight = -((i : ℕ) : ℂ) := by
  rw [standardSimple, lowestWeight_ofHighestWeight _ _ _ _ _ (Nat.succ_pos _), Nat.succ_sub_one]
  ring

/-- `S_i` has dimension `i + 1`. -/
theorem finrank_standardSimple (r : ℕ) [r.AtLeastTwo] (i : Fin r) :
    Module.finrank ℂ (standardSimple r i) = (i : ℕ) + 1 := by
  show Module.finrank ℂ (Fin ((i : ℕ) + 1) → ℂ) = _
  simp

/-- `C^H_{3}` at `r = 3` (`k = 1`) has highest weight `kr = 3`. -/
theorem highestWeight_oneDim_three_one : (oneDim 3 1).highestWeight = 3 := by
  rw [oneDim, highestWeight_ofHighestWeight _ _ _ _ _ Nat.one_pos]
  norm_num

/-- `C^H_{kr}` is one-dimensional. -/
theorem finrank_oneDim (r : ℕ) [r.AtLeastTwo] (k : ℤ) : Module.finrank ℂ (oneDim r k) = 1 := by
  show Module.finrank ℂ (Fin 1 → ℂ) = _
  simp

/-- `S_1 ⊗ C^H_3` at `r = 3` has highest weight `1 + 3 = 4` and lowest weight `4 − 2 = 2`. -/
theorem weights_standardSimpleShift_three :
    (standardSimpleShift 3 ⟨1, by norm_num⟩ 1).highestWeight = 4 ∧
      (standardSimpleShift 3 ⟨1, by norm_num⟩ 1).lowestWeight = 2 := by
  constructor
  · rw [standardSimpleShift, highestWeight_ofHighestWeight _ _ _ _ _ (Nat.succ_pos _)]; norm_num
  · rw [standardSimpleShift, lowestWeight_ofHighestWeight _ _ _ _ _ (Nat.succ_pos _)]; norm_num

/-- The decided degenerate case `k = 0`: `S_i ⊗ C^H_0` is `S_i` itself. -/
theorem standardSimpleShift_zero (r : ℕ) [r.AtLeastTwo] (i : Fin r) :
    standardSimpleShift r i 0 = standardSimple r i := by
  unfold standardSimpleShift standardSimple
  congr 1
  simp only [Int.cast_zero, zero_mul, add_zero]

/-- `V_α` has highest weight `α + r − 1`. -/
theorem highestWeight_typical (r : ℕ) [r.AtLeastTwo] (α : ℂ) (hα : α ∈ typicalColours r) :
    (typical r α hα).highestWeight = α + r - 1 :=
  highestWeight_ofHighestWeight _ _ _ _ _ (Nat.pos_of_ne_zero (NeZero.ne r))

/-- `V_α` has lowest weight `α − r + 1`. -/
theorem lowestWeight_typical (r : ℕ) [r.AtLeastTwo] (α : ℂ) (hα : α ∈ typicalColours r) :
    (typical r α hα).lowestWeight = α - r + 1 := by
  rw [typical, lowestWeight_ofHighestWeight _ _ _ _ _ (Nat.pos_of_ne_zero (NeZero.ne r)),
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r))]
  push_cast
  ring

/-- `V_α` has dimension `r`. -/
theorem finrank_typical (r : ℕ) [r.AtLeastTwo] (α : ℂ) (hα : α ∈ typicalColours r) :
    Module.finrank ℂ (typical r α hα) = r := by
  show Module.finrank ℂ (Fin r → ℂ) = _
  simp

/-- `H_3 = {−2, 0, 2}`. -/
theorem weightSetH_three : weightSetH 3 = {-2, 0, 2} := by decide

/-- Outside the print's range (`r ≥ 2`), a convention of this library: at `r = 1`, `H_1 = {0}`. -/
theorem weightSetH_one : weightSetH 1 = {0} := by decide

/-- At even `r` the set consists of odd integers: `H_2 = {−1, 1}` and
`H_6 = {−5, −3, −1, 1, 3, 5}`; the even integers between `−(r − 1)` and `r − 1` would be wrong
here. -/
theorem weightSetH_two_six : weightSetH 2 = {-1, 1} ∧ weightSetH 6 = {-5, -3, -1, 1, 3, 5} := by
  constructor <;> decide

/-- `H_r` is a set of `r` integers, for every `r`. -/
theorem card_weightSetH (r : ℕ) : (weightSetH r).card = r := by
  have hinj : Function.Injective fun j : ℕ => 2 * (j : ℤ) - ((r : ℤ) - 1) := fun a b h => by
    have h' : 2 * (a : ℤ) - ((r : ℤ) - 1) = 2 * (b : ℤ) - ((r : ℤ) - 1) := h
    omega
  rw [weightSetH, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- The source's identity `S_0 = C^H_0`, as an equality of the explicit models. -/
theorem standardSimple_zero_eq_oneDim_zero (r : ℕ) [r.AtLeastTwo] :
    standardSimple r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ = oneDim r 0 := by
  unfold standardSimple oneDim
  congr 1
  simp only [Nat.cast_zero, Int.cast_zero, zero_mul]

/-- The source's identity `S_{r−1} = V_0`, as an equality of the explicit models. -/
theorem standardSimple_sub_one_eq_typical_zero (r : ℕ) [r.AtLeastTwo] :
    standardSimple r ⟨r - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne r)) one_pos⟩ =
      typical r 0 (Or.inr ⟨0, by simp⟩) := by
  unfold standardSimple typical
  congr 1
  · push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r))]; ring
  · exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r))

/-- The source's identity `S_{r−1} ⊗ C^H_{kr} = V_{kr}`, as an equality of the explicit
models (the degenerate colour `α = 0` is the case `k = 0`). -/
theorem standardSimpleShift_sub_one_eq_typical (r : ℕ) [r.AtLeastTwo] (k : ℤ) :
    standardSimpleShift r ⟨r - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne r)) one_pos⟩ k =
      typical r (k * r) (Or.inr ⟨k, rfl⟩) := by
  unfold standardSimpleShift typical
  congr 1
  · push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r))]; ring
  · exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r))

/-- `r' = 3` for `r = 3` and for `r = 6`. -/
theorem rPrime_three_six : rPrime 3 = 3 ∧ rPrime 6 = 3 := by decide

/-- `σ = C^H_{2r'}`: at `r = 3` its weight is `6`, at `r = 2` it is `2`. -/
theorem highestWeight_sigmaPow_one :
    (sigmaPow 3 1).highestWeight = 6 ∧ (sigmaPow 2 1).highestWeight = 2 := by
  constructor
  · rw [sigmaPow, highestWeight_ofHighestWeight _ _ _ _ _ Nat.one_pos]
    norm_num [rPrime]
  · rw [sigmaPow, highestWeight_ofHighestWeight _ _ _ _ _ Nat.one_pos]
    norm_num [rPrime]

/-- The trivial case `σ⁰ = C^H_0`: its weight is `0`. -/
theorem highestWeight_sigmaPow_zero (r : ℕ) [r.AtLeastTwo] : (sigmaPow r 0).highestWeight = 0 := by
  rw [sigmaPow, highestWeight_ofHighestWeight _ _ _ _ _ Nat.one_pos]
  simp only [Int.cast_zero, mul_zero, zero_mul]

/-- The link of `σ^k` with the one-dimensional modules, for odd `r`: there `r' = r`, and
`σ^k = C^H_{2kr'}` is the module `C^H_{(2k)r}`. -/
theorem sigmaPow_eq_oneDim_of_odd (r : ℕ) [r.AtLeastTwo] (hr : r % 2 = 1) (k : ℤ) :
    sigmaPow r k = oneDim r (2 * k) := by
  unfold sigmaPow oneDim
  congr 1
  rw [rPrime, if_pos hr]
  push_cast
  ring

/-- The link of `σ^k` with the one-dimensional modules, for even `r`: there `r' = r / 2`, and
`σ^k = C^H_{2kr'}` is the module `C^H_{kr}`. -/
theorem sigmaPow_eq_oneDim_of_even (r : ℕ) [r.AtLeastTwo] (hr : r % 2 = 0) (k : ℤ) :
    sigmaPow r k = oneDim r k := by
  unfold sigmaPow oneDim
  congr 1
  have e : ((r / 2 : ℕ) : ℂ) * 2 = r := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hr)
  rw [rPrime, if_neg (by omega)]
  linear_combination (k : ℂ) * e

/-- `σ^k` is one-dimensional, and its only weight is `2kr'`. -/
theorem finrank_weights_sigmaPow (r : ℕ) [r.AtLeastTwo] (k : ℤ) :
    Module.finrank ℂ (sigmaPow r k) = 1 ∧ (sigmaPow r k).weights = {2 * (k : ℂ) * rPrime r} := by
  refine ⟨Module.finrank_fin_fun ℂ, ?_⟩
  rw [sigmaPow, weights_ofHighestWeight]
  ext ν
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    rw [Fin.val_eq_zero j, Nat.cast_zero, mul_zero, sub_zero]
  · rintro rfl
    exact ⟨0, by rw [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]⟩

/-- `r ∈ C̈` (at `r = 3`): multiples of `r` are typical. -/
theorem three_mem_typicalColours : (3 : ℂ) ∈ typicalColours 3 :=
  Or.inr ⟨1, by norm_num⟩

/-- `1 ∉ C̈` at `r = 3`: an integer not divisible by `r` is not typical. -/
theorem one_not_mem_typicalColours : (1 : ℂ) ∉ typicalColours 3 := by
  rintro (h | ⟨k, hk⟩)
  · exact h ⟨1, by simp⟩
  · have h2 : ((1 : ℤ) : ℂ) = ((k * 3 : ℤ) : ℂ) := by push_cast; exact hk
    have := Int.cast_injective h2
    omega

/-- `1/2 ∈ C̈`: non-integers are typical. -/
theorem half_mem_typicalColours (r : ℕ) : (1 / 2 : ℂ) ∈ typicalColours r := by
  refine Or.inl fun ⟨n, hn⟩ => ?_
  have h2 : ((2 * n : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; rw [hn]; norm_num
  have := Int.cast_injective h2
  omega

/-- `d(0) = (−1)^{r−1} = −1` at `r = 2`. -/
theorem normalization_two_zero : normalization 2 0 = -1 := by
  norm_num [normalization, qBracket_two_one]

/-- Outside the print's range (`r ≥ 2`), a convention of this library: at `r = 1` the product is
empty and `d ≡ (−1)⁰ = 1`. -/
theorem normalization_one (β : ℂ) : normalization 1 β = 1 := by
  simp [normalization]

/-- Teeth of the hypothesis `r ≥ 2`: at `r = 1`, `q = −1` and the denominator `{1} = q − q⁻¹` of
`[E, F] = (K − K⁻¹)/(q − q⁻¹)` and of `eCoeff` is `0`; for `r ≥ 2` it is not
(`qBracket_one_ne_zero`). -/
theorem qBracket_one_one : qBracket 1 1 = 0 := by
  simp only [qBracket, qPow, Nat.cast_one, div_one, mul_one, mul_neg, exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- At `r = 2` the general fact `qBracket_one_ne_zero` gives `{1} ≠ 0` (its value is `2√−1`). -/
theorem qBracket_two_one_ne_zero : qBracket 2 1 ≠ 0 := qBracket_one_ne_zero 2

/-- The standard simple module `S_1` at `r = 3`: `ℂ²` with `H = diag(1, −1)`, `K = diag(q, q⁻¹)`,
`F v₀ = v₁`, `E v₁ = [1][1] v₀`; highest weight `1`, dimension `2`.
See more: bcgp-non-semisimple-tqft, §2.1, unnumbered (the list of simple modules), p. 6, where the
simple modules `S_i` are listed; this is the case `i = 1`, `r = 3`.
Catalogue: qt-def-weight-module. -/
noncomputable def s1Three : WeightModule.{0} 3 := standardSimple 3 ⟨1, by norm_num⟩

/-- The one-dimensional module `C^H_3` at `r = 3` (`k = 1`): `E = F = 0`, `H = 3`, `K = q³ = −1`.
See more: bcgp-non-semisimple-tqft, §2.1, unnumbered (the list of simple modules), p. 6.
Catalogue: qt-def-weight-module. -/
noncomputable def cHThree : WeightModule.{0} 3 := oneDim 3 1

/-- `S_1` at `r = 3` is two-dimensional (in particular it is not the zero module). -/
theorem finrank_s1Three : Module.finrank ℂ s1Three = 2 :=
  finrank_standardSimple 3 ⟨1, by norm_num⟩

/-- The source's first statement about `S_1`: its highest weight is `1`. -/
theorem highestWeight_s1Three : s1Three.highestWeight = 1 := by
  rw [s1Three, highestWeight_standardSimple]; simp

/-- The weights of `S_1` at `r = 3` are exactly `1` and `−1`. -/
theorem weights_s1Three : s1Three.weights = {1, -1} := weights_standardSimple_three_one

/-- The source's statement about `C^H_3`: `H` acts on the one-dimensional module by `kr`, which is
`3` here (`k = 1`, `r = 3`) (bcgp-non-semisimple-tqft, §2.1, p. 6). -/
theorem highestWeight_cHThree : cHThree.highestWeight = 3 := highestWeight_oneDim_three_one

/-- `C^H_3` is one-dimensional. -/
theorem finrank_cHThree : Module.finrank ℂ cHThree = 1 := finrank_oneDim 3 1

/-- The identity of `S_1` (at `r = 3`) as a morphism of weight modules: the identity of `ℂ²`,
which intertwines every `ρ(a)`.
See more: bcgp-non-semisimple-tqft, §2.1, unnumbered, p. 6 (morphisms of `C` are the linear maps
commuting with the action).
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
noncomputable def idS1Three : Hom s1Three s1Three :=
  ⟨LinearMap.id, fun _ => by rw [LinearMap.id_comp, LinearMap.comp_id]⟩

/-- Twice the identity of `S_1`: a non-identity, non-zero endomorphism of `S_1` in `C`. It is a degenerate example: a scalar, whose `comm` holds for any `ρ`.
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
noncomputable def twoS1Three : Hom s1Three s1Three :=
  ⟨(2 : ℂ) • LinearMap.id, fun _ => LinearMap.ext fun _ => by simp⟩

/-- `idS1Three` is the identity morphism of the category `C`. -/
theorem idS1Three_eq_id : idS1Three = CategoryTheory.CategoryStruct.id s1Three := rfl

/-- `idS1Three` is not the zero map: it sends the constant vector `1` to itself. -/
theorem idS1Three_ne_zero : idS1Three.toLinearMap ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h (fun _ => (1 : ℂ))
  change (fun _ : Fin 2 => (1 : ℂ)) = fun _ : Fin 2 => (0 : ℂ) at h1
  exact one_ne_zero (congr_fun h1 0)

/-- `twoS1Three` is not the identity: it sends the constant vector `1` to `2`. -/
theorem twoS1Three_ne_id : twoS1Three ≠ idS1Three := by
  intro h
  have h1 := LinearMap.congr_fun (congrArg Hom.toLinearMap h) (fun _ => (1 : ℂ))
  change (fun _ : Fin 2 => (2 : ℂ) * 1) = fun _ : Fin 2 => (1 : ℂ) at h1
  have h2 := congr_fun h1 0
  norm_num at h2

/-- The highest-weight module `M(1)` at `r = 3` (our name; the formula of `typical` at the atypical
colour `α = −1`): `ℂ³` with `H = diag(1, −1, −3)`, `K = diag(q, q⁻¹, q⁻³)`, `F vⱼ = vⱼ₊₁`,
`E v₁ = [1][1] v₀`, `E v₂ = [2][0] v₁ = 0`. Its highest weight is `α + r − 1` at `α = −1`, which
is not in `typicalColours 3` (`neg_one_not_mem_typicalColours_three`). -/
noncomputable def hwOneThree : WeightModule.{0} 3 :=
  ofHighestWeight 3 1 3 le_rfl ⟨1, Or.inl (by norm_num)⟩

/-- The generators act on `M(1)` by `highestWeightAction 3 1 3`. -/
theorem hwOneThree_ρ_gen (g : GeneratorH) :
    hwOneThree.ρ (Restricted.gen g) = highestWeightAction 3 1 3 g :=
  ofHighestWeight_ρ_gen 3 1 3 le_rfl _ g

/-- The generators act on `S_1` (at `r = 3`) by `highestWeightAction 3 1 2`. -/
theorem s1Three_ρ_gen (g : GeneratorH) :
    s1Three.ρ (Restricted.gen g) = highestWeightAction 3 ((1 : ℕ) : ℂ) 2 g :=
  ofHighestWeight_ρ_gen 3 _ _ _ _ g

/-- The coefficient `[2][0]` of `E v₂ = [2][0] v₁` in `M(1)` vanishes, as `{0} = 0`. -/
theorem eCoeff_three_one_two : eCoeff 3 1 2 = 0 := by
  have h : (1 : ℂ) - ((2 : ℕ) : ℂ) + 1 = 0 := by norm_num
  simp only [eCoeff, h, qBracket, neg_zero, sub_self, mul_zero, zero_div]

/-- The underlying linear map of the quotient: `(x₀, x₁, x₂) ↦ (x₀, x₁)`. -/
noncomputable def quotS1ThreeLin : hwOneThree →ₗ[ℂ] s1Three :=
  LinearMap.funLeft ℂ ℂ (Fin.castSucc : Fin 2 → Fin 3)

/-- In coordinates, `(x₀, x₁, x₂) ↦ (x₀, x₁)` commutes with each generator `E, F, K, K⁻¹, H`
acting on `ℂ³` as on `M(1)` and on `ℂ²` as on `S_1`; at `E` this uses `[2][0] = 0`. -/
theorem funLeft_castSucc_comm_gen (g : GeneratorH) :
    LinearMap.funLeft ℂ ℂ (Fin.castSucc : Fin 2 → Fin 3) ∘ₗ highestWeightAction 3 1 3 g =
      highestWeightAction 3 ((1 : ℕ) : ℂ) 2 g ∘ₗ LinearMap.funLeft ℂ ℂ Fin.castSucc := by
  refine LinearMap.ext fun v => funext fun i => ?_
  fin_cases i <;> cases g <;>
    simp [highestWeightAction, LinearMap.comp_apply, LinearMap.funLeft_apply,
      eCoeff_three_one_two]

/-- The quotient map commutes with each generator `E, F, K, K⁻¹, H`. -/
theorem quotS1ThreeLin_comm_gen (g : GeneratorH) :
    quotS1ThreeLin ∘ₗ hwOneThree.ρ (Restricted.gen g) =
      s1Three.ρ (Restricted.gen g) ∘ₗ quotS1ThreeLin := by
  rw [hwOneThree_ρ_gen, s1Three_ρ_gen]
  exact funLeft_castSucc_comm_gen g

/-- The quotient map `M(1) → S_1` at `r = 3`: `(x₀, x₁, x₂) ↦ (x₀, x₁)`, a `U_q sl(2)`-linear
surjection onto the simple module `S_1` that kills the weight `−3` vector `v₂`.
The source names neither `M(1)` nor this map: it speaks of the maps from `P_j` onto its simple
quotient `S_j` (proof of Corollary 6.2), and lists the simple target `S_1` in §2.1.
See more: bcgp-non-semisimple-tqft, §2.1 (the list of simple modules) and §6.1 (proof of
Corollary 6.2), pp. 6 and 41.
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
noncomputable def quotS1Three : Hom hwOneThree s1Three :=
  ⟨quotS1ThreeLin, QuantumSl2Intertwiner.comm_of_gen _ _ _ quotS1ThreeLin_comm_gen⟩

/-- Identification: `quotS1Three` keeps the first two coordinates. -/
theorem quotS1Three_apply (v : hwOneThree) (i : Fin 2) :
    quotS1Three.toLinearMap v i = v (Fin.castSucc i) := rfl

/-- Identification: `quotS1Three` kills the weight `−3` vector `v₂`. -/
theorem quotS1Three_v₂ : quotS1Three.toLinearMap (Pi.single 2 1 : Fin 3 → ℂ) = 0 := by
  funext i; fin_cases i <;> rfl

/-- The quotient map is surjective (`S_1` is a quotient of `M(1)`). -/
theorem quotS1Three_surjective : Function.Surjective quotS1Three.toLinearMap := by
  intro w
  refine ⟨fun j => if h : (j : ℕ) < 2 then w ⟨j, h⟩ else 0, funext fun i => ?_⟩
  fin_cases i <;> rfl

/-- `H` acts on the basis vector `vⱼ` of `ℂⁿ` by the weight `μ − 2j`. -/
theorem highestWeightAction_H_single (r : ℕ) (μ : ℂ) (n : ℕ) (j : Fin n) (x : ℂ) :
    highestWeightAction r μ n .H (Pi.single j x) = (μ - 2 * ((j : ℕ) : ℂ)) • Pi.single j x := by
  funext i
  by_cases h : i = j
  · subst h; simp [highestWeightAction]
  · simp [highestWeightAction, h]

/-- `H` acts on `ℂⁿ` coordinatewise by the weights `μ − 2i`. -/
theorem highestWeightAction_H_apply (r : ℕ) (μ : ℂ) (n : ℕ) (w : Fin n → ℂ) (i : Fin n) :
    highestWeightAction r μ n .H w i = (μ - 2 * ((i : ℕ) : ℂ)) * w i := rfl

/-- In coordinates: a linear map `ℂ³ → ℂ²` that commutes with `H` and `F`, acting as on `M(1)`
and on `S_1`, is a multiple of `(x₀, x₁, x₂) ↦ (x₀, x₁)`. -/
theorem eq_smul_funLeft_of_comm (A : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    (hH : A ∘ₗ highestWeightAction 3 1 3 .H = highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .H ∘ₗ A)
    (hF : A ∘ₗ highestWeightAction 3 1 3 .F = highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .F ∘ₗ A) :
    A = A (Pi.single 0 1) 0 • LinearMap.funLeft ℂ ℂ (Fin.castSucc : Fin 2 → Fin 3) := by
  have hF0 : highestWeightAction 3 1 3 .F (Pi.single 0 1) = Pi.single 1 1 := by
    funext i; fin_cases i <;> simp [highestWeightAction]
  have e0 := LinearMap.congr_fun hH (Pi.single 0 1)
  have e2 := LinearMap.congr_fun hH (Pi.single 2 1)
  have e1 := LinearMap.congr_fun hF (Pi.single 0 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, highestWeightAction_H_single, map_smul] at e0 e2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hF0] at e1
  have a0 := congr_fun e0 1
  have a20 := congr_fun e2 0
  have a21 := congr_fun e2 1
  simp only [Pi.smul_apply, smul_eq_mul, highestWeightAction_H_apply] at a0 a20 a21
  norm_num at a0 a20 a21
  have b0 : A (Pi.single 0 1) 1 = 0 := by linear_combination a0 / 2
  have b20 : A (Pi.single 2 1) 0 = 0 := by linear_combination (-1 / 4 : ℂ) * a20
  have b21 : A (Pi.single 2 1) 1 = 0 := by linear_combination a21 / 2
  have c10 : A (Pi.single 1 1) 0 = 0 := by rw [e1]; rfl
  have c11 : A (Pi.single 1 1) 1 = A (Pi.single 0 1) 0 := by rw [e1]; rfl
  refine (Pi.basisFun ℂ (Fin 3)).ext fun j => ?_
  simp only [Pi.basisFun_apply]
  fin_cases j <;> funext i <;> fin_cases i
  all_goals simp [b0, b20, b21, c10, c11]

/-- In coordinates (Schur's lemma for `S_1`): a linear map of `ℂ²` that commutes with `H` and
`F`, acting as on `S_1`, is a scalar. -/
theorem eq_smul_id_of_comm (A : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    (hH : A ∘ₗ highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .H =
      highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .H ∘ₗ A)
    (hF : A ∘ₗ highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .F =
      highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .F ∘ₗ A) :
    A = A (Pi.single 0 1) 0 • LinearMap.id := by
  have hF0 : highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .F (Pi.single 0 1) = Pi.single 1 1 := by
    funext i; fin_cases i <;> simp [highestWeightAction]
  have e0 := LinearMap.congr_fun hH (Pi.single 0 1)
  have e1 := LinearMap.congr_fun hF (Pi.single 0 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, highestWeightAction_H_single, map_smul] at e0
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hF0] at e1
  have a0 := congr_fun e0 1
  simp only [Pi.smul_apply, smul_eq_mul, highestWeightAction_H_apply] at a0
  norm_num at a0
  have b0 : A (Pi.single 0 1) 1 = 0 := by linear_combination a0 / 2
  have c10 : A (Pi.single 1 1) 0 = 0 := by rw [e1]; rfl
  have c11 : A (Pi.single 1 1) 1 = A (Pi.single 0 1) 0 := by rw [e1]; rfl
  refine (Pi.basisFun ℂ (Fin 2)).ext fun j => ?_
  simp only [Pi.basisFun_apply]
  fin_cases j <;> funext i <;> fin_cases i
  all_goals simp [b0, c10, c11]

/-- Every morphism `M(1) → S_1` is a scalar multiple of `quotS1Three`, so `Hom(M(1), S_1)` has
dimension at most one. The source treats `Hom(P_j, S_i ⊗ σ^n)` (§6.1, p. 41); the lines quoted
do not name `M(1)`. That no other simple module is a quotient of `M(1)` is not proved here. -/
theorem hom_hwOneThree_s1Three_eq_smul (f : Hom hwOneThree s1Three) :
    ∃ c : ℂ, f.toLinearMap = c • quotS1Three.toLinearMap := by
  have hH := f.comm (Restricted.gen .H)
  have hF := f.comm (Restricted.gen .F)
  rw [hwOneThree_ρ_gen, s1Three_ρ_gen] at hH hF
  exact ⟨_, eq_smul_funLeft_of_comm f.toLinearMap hH hF⟩

/-- Schur's lemma for `S_1` at `r = 3`: every endomorphism of `S_1` is a scalar. -/
theorem end_s1Three_eq_smul (f : Hom s1Three s1Three) :
    ∃ c : ℂ, f.toLinearMap = c • LinearMap.id := by
  have hH := f.comm (Restricted.gen .H)
  have hF := f.comm (Restricted.gen .F)
  rw [s1Three_ρ_gen] at hH hF
  exact ⟨_, eq_smul_id_of_comm f.toLinearMap hH hF⟩

/-- Contrast with the degenerate term: `twoS1Three` is injective, `quotS1Three` is not. The second
half holds of every linear map `ℂ³ → ℂ²`, the zero morphism included; `quotS1Three_surjective` is
what separates the term from zero. -/
theorem twoS1Three_injective_quotS1Three_not :
    Function.Injective twoS1Three.toLinearMap ∧
      ¬ Function.Injective quotS1Three.toLinearMap := by
  refine ⟨fun v w h => ?_, fun h => ?_⟩
  · funext i
    have := congr_fun h i
    change (2 : ℂ) * v i = 2 * w i at this
    exact mul_left_cancel₀ two_ne_zero this
  · have h2 := congr_fun (h (quotS1Three_v₂.trans (map_zero _).symm)) 2
    simp only [Pi.single_eq_same] at h2
    exact one_ne_zero h2

/-- In coordinates: `diag(1, 2)` on `ℂ²` does not commute with `F` acting as on `S_1`. -/
theorem diag_comp_F_ne :
    (LinearMap.pi fun i : Fin 2 => (((i : ℕ) : ℂ) + 1) • LinearMap.proj i) ∘ₗ
        highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .F ≠
      highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .F ∘ₗ
        LinearMap.pi fun i : Fin 2 => (((i : ℕ) : ℂ) + 1) • LinearMap.proj i := by
  intro h
  have h1 := congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) 1
  simp [highestWeightAction] at h1

/-- The diagonal map `diag(1, 2)` of `S_1`: a linear map that is not a morphism. -/
noncomputable def diagS1Three : s1Three →ₗ[ℂ] s1Three :=
  LinearMap.pi fun i : Fin 2 => (((i : ℕ) : ℂ) + 1) • LinearMap.proj i

/-- Separation: `diag(1, 2)` does not commute with `F` on `S_1` (`F v₀ = v₁`), so it is not a
morphism, although it is diagonal in the weight basis. -/
theorem diagS1Three_not_comm :
    ¬ ∀ a, diagS1Three ∘ₗ s1Three.ρ a = s1Three.ρ a ∘ₗ diagS1Three := by
  intro h
  have h1 := h (Restricted.gen .F)
  rw [s1Three_ρ_gen] at h1
  exact diag_comp_F_ne h1

/-- The generators act on `C^H_{−3}` (at `r = 3`) by `highestWeightAction 3 (−3) 1`. -/
theorem oneDimNegThree_ρ_gen (g : GeneratorH) :
    (oneDim 3 (-1)).ρ (Restricted.gen g) =
      highestWeightAction 3 (((-1 : ℤ) : ℂ) * ((3 : ℕ) : ℂ)) 1 g :=
  ofHighestWeight_ρ_gen 3 _ _ _ _ g

/-- In coordinates, `x ↦ (0, 0, x)` commutes with each generator acting on `ℂ` as on `C^H_{−3}`
and on `ℂ³` as on `M(1)`; at `E` this uses `[2][0] = 0`. -/
theorem single_two_comm_gen (g : GeneratorH) :
    (LinearMap.single ℂ (fun _ : Fin 3 => ℂ) 2 ∘ₗ LinearMap.proj (0 : Fin 1)) ∘ₗ
        highestWeightAction 3 (((-1 : ℤ) : ℂ) * ((3 : ℕ) : ℂ)) 1 g =
      highestWeightAction 3 1 3 g ∘ₗ
        (LinearMap.single ℂ (fun _ : Fin 3 => ℂ) 2 ∘ₗ LinearMap.proj (0 : Fin 1)) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  fin_cases i <;> cases g <;>
    simp [highestWeightAction, LinearMap.comp_apply, eCoeff_three_one_two] <;> norm_num

/-- The inclusion `C^H_{−3} → M(1)` at `r = 3` of the submodule spanned by `v₂`,
`x ↦ (0, 0, x)`: the weight `−3` vector `v₂` of `M(1)` spans a submodule isomorphic to
`C^H_{−3}`. -/
noncomputable def socleHwOneThree : Hom (oneDim 3 (-1)) hwOneThree :=
  ⟨LinearMap.single ℂ (fun _ : Fin 3 => ℂ) 2 ∘ₗ LinearMap.proj (0 : Fin 1),
    QuantumSl2Intertwiner.comm_of_gen _ _ _ fun g => by
      rw [hwOneThree_ρ_gen, oneDimNegThree_ρ_gen]
      exact single_two_comm_gen g⟩

/-- The inclusion of `ℂ v₂` followed by the quotient map is zero: `C^H_{−3} → M(1) → S_1` is a
complex. This holds of every pair of morphisms of these types, since `−3` is not a weight of
`S_1`. -/
theorem quotS1Three_comp_socle :
    quotS1Three.toLinearMap ∘ₗ socleHwOneThree.toLinearMap = 0 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  fin_cases i <;> rfl

/-- The kernel of the quotient map is exactly the line `ℂ v₂`: the image of `C^H_{−3} → M(1)` is
the kernel of `M(1) → S_1`. -/
theorem range_socleHwOneThree_eq_ker_quotS1Three :
    LinearMap.range socleHwOneThree.toLinearMap = LinearMap.ker quotS1Three.toLinearMap := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact LinearMap.congr_fun quotS1Three_comp_socle x
  · intro hv
    have h0 : quotS1Three.toLinearMap v 0 = 0 := by rw [LinearMap.mem_ker.mp hv]; rfl
    have h1 : quotS1Three.toLinearMap v 1 = 0 := by rw [LinearMap.mem_ker.mp hv]; rfl
    refine ⟨fun _ => v 2, funext fun i => ?_⟩
    fin_cases i
    · exact h0.symm
    · exact h1.symm
    · rfl

/-- In coordinates: a linear map `ℂ² → ℂ³` that commutes with `H` and `F`, acting as on `S_1`
and on `M(1)`, is zero. -/
theorem eq_zero_of_comm_s1_hw (A : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (hH : A ∘ₗ highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .H = highestWeightAction 3 1 3 .H ∘ₗ A)
    (hF : A ∘ₗ highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .F = highestWeightAction 3 1 3 .F ∘ₗ A) :
    A = 0 := by
  have hF0 : highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .F (Pi.single 0 1) = Pi.single 1 1 := by
    funext i; fin_cases i <;> simp [highestWeightAction]
  have hF1 : highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .F (Pi.single 1 1) = 0 := by
    funext i; fin_cases i <;> simp [highestWeightAction]
  have e0 := LinearMap.congr_fun hH (Pi.single 0 1)
  have e1 := LinearMap.congr_fun hH (Pi.single 1 1)
  have f0 := LinearMap.congr_fun hF (Pi.single 0 1)
  have f1 := LinearMap.congr_fun hF (Pi.single 1 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, highestWeightAction_H_single, map_smul] at e0 e1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hF0] at f0
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hF1, map_zero] at f1
  have a01 := congr_fun e0 1
  have a02 := congr_fun e0 2
  have a10 := congr_fun e1 0
  have a12 := congr_fun e1 2
  simp only [Pi.smul_apply, smul_eq_mul, highestWeightAction_H_apply] at a01 a02 a10 a12
  norm_num at a01 a02 a10 a12
  have b11 : A (Pi.single 1 1) 1 = 0 := (congr_fun f1 2).symm
  have b00 : A (Pi.single 0 1) 0 = 0 := (congr_fun f0 1).symm.trans b11
  have b01 : A (Pi.single 0 1) 1 = 0 := by linear_combination a01 / 2
  have b02 : A (Pi.single 0 1) 2 = 0 := by linear_combination a02 / 4
  have b10 : A (Pi.single 1 1) 0 = 0 := by linear_combination (-1 / 2 : ℂ) * a10
  have b12 : A (Pi.single 1 1) 2 = 0 := by linear_combination (-1 / 2 : ℂ) * a12
  refine (Pi.basisFun ℂ (Fin 2)).ext fun j => ?_
  simp only [Pi.basisFun_apply, LinearMap.zero_apply]
  fin_cases j <;> funext i <;> fin_cases i
  all_goals simp [b00, b01, b02, b10, b11, b12]

/-- There is no nonzero morphism `S_1 → M(1)` at `r = 3`: every `g : Hom s1Three hwOneThree` has
zero underlying map. -/
theorem hom_s1Three_hwOneThree_eq_zero (g : Hom s1Three hwOneThree) : g.toLinearMap = 0 := by
  have hH := g.comm (Restricted.gen .H)
  have hF := g.comm (Restricted.gen .F)
  rw [hwOneThree_ρ_gen, s1Three_ρ_gen] at hH hF
  exact eq_zero_of_comm_s1_hw g.toLinearMap hH hF

/-- The quotient map `M(1) → S_1` has no section in `C`: no morphism `g : S_1 → M(1)` satisfies
`quotS1Three ∘ g = id`, so the sequence `C^H_{−3} → M(1) → S_1` does not split. The statement
holds of every morphism `M(1) → S_1`, zero included, since `Hom(S_1, M(1)) = 0`; it separates only
together with `quotS1Three_surjective`. -/
theorem quotS1Three_not_split :
    ¬ ∃ g : Hom s1Three hwOneThree, quotS1Three.toLinearMap ∘ₗ g.toLinearMap = LinearMap.id := by
  rintro ⟨g, hg⟩
  rw [hom_s1Three_hwOneThree_eq_zero g, LinearMap.comp_zero] at hg
  have h1 := LinearMap.congr_fun hg (fun _ => (1 : ℂ))
  change (fun _ : Fin 2 => (0 : ℂ)) = fun _ : Fin 2 => (1 : ℂ) at h1
  exact zero_ne_one (congr_fun h1 0)

/-- The colour `α = −1` is not typical at `r = 3`: it is an integer and not a multiple of `3`. -/
theorem neg_one_not_mem_typicalColours_three : (-1 : ℂ) ∉ typicalColours 3 := by
  rintro (h | ⟨k, hk⟩)
  · exact h ⟨-1, by push_cast; ring⟩
  · have hk' : ((-1 : ℤ) : ℂ) = ((k * 3 : ℤ) : ℂ) := by push_cast; exact hk
    have := Int.cast_injective hk'
    omega

/-- The generators acting on `ℂ` by scalars: `E = F = 0`, `H = h`, `K = K⁻¹ = ε`. -/
noncomputable def scalarAction (h ε : ℂ) : GeneratorH → Module.End ℂ ℂ
  | .E => 0
  | .F => 0
  | .K => ε • LinearMap.id
  | .Kinv => ε • LinearMap.id
  | .H => h • LinearMap.id

/-- The scalar action is a representation of `U_q sl(2)` when `r ≠ 0` and `ε² = 1`. -/
noncomputable def scalarRep (q : ℂˣ) (r : ℕ) (hr : r ≠ 0) (h ε : ℂ) (hε : ε * ε = 1) :
    Restricted ℂ q r →ₐ[ℂ] Module.End ℂ ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (scalarAction h ε), by
    intro x y hxy
    cases hxy <;> simp only [map_mul, map_sub, map_smul, map_neg, map_pow, map_one, map_zero,
      FreeAlgebra.lift_ι_apply] <;> refine LinearMap.ext fun v => ?_ <;>
      simp only [scalarAction, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.sub_apply, LinearMap.zero_apply, Module.End.one_apply, smul_eq_mul, sub_self,
        smul_zero, mul_zero, neg_zero, zero_pow hr]
    all_goals first | ring1 | linear_combination v * hε⟩

/-- The generators act on `ℂ` through `scalarRep` by `scalarAction`. -/
theorem scalarRep_gen (q : ℂˣ) (r : ℕ) (hr : r ≠ 0) (h ε : ℂ) (hε : ε * ε = 1) (g : GeneratorH) :
    scalarRep q r hr h ε hε (Restricted.gen g) = scalarAction h ε g := by
  simp only [scalarRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- The clause `iSup_eigenspace` holds for the scalar action: `ℂ` is the eigenspace of `H = h`. -/
theorem iSup_eigenspace_scalarRep (q : ℂˣ) (r : ℕ) (hr : r ≠ 0) (h ε : ℂ) (hε : ε * ε = 1) :
    ⨆ μ : ℂ, (scalarRep q r hr h ε hε (Restricted.gen .H)).eigenspace μ = ⊤ := by
  rw [scalarRep_gen]
  refine eq_top_iff.mpr fun v _ => Submodule.mem_iSup_of_mem h ?_
  rw [Module.End.mem_eigenspace_iff]
  rfl

/-- Non-instance of `WeightModule` at `r = 3`: `H = 0`, `K = K⁻¹ = −1`, `E = F = 0` on `ℂ` is a
representation with `H` diagonalisable that fails `K = q^H` at the weight `0`, as `−1 ≠ q⁰`. -/
theorem not_k_eq_qPow_scalarRep_zero_neg_one :
    ¬ ∀ μ : ℂ, ∀ v ∈ (scalarRep (qRootUnit 3) 3 (by norm_num) 0 (-1) (by norm_num)
        (Restricted.gen .H)).eigenspace μ,
      scalarRep (qRootUnit 3) 3 (by norm_num) 0 (-1) (by norm_num) (Restricted.gen .K) v =
        qPow 3 μ • v := by
  intro hk
  have h1 := hk 0 1 (by
    rw [scalarRep_gen, Module.End.mem_eigenspace_iff]
    exact (smul_eq_mul (0 : ℂ) 1).trans (by rw [zero_mul, zero_smul]))
  rw [scalarRep_gen] at h1
  change (-1 : ℂ) * 1 = qPow 3 0 * 1 at h1
  rw [qPow, mul_zero, zero_div, exp_zero] at h1
  norm_num at h1

/-- Non-instance of `WeightModule` at `r = 3`: `H = 3`, `K = K⁻¹ = 1`, `E = F = 0` on `ℂ` is a
representation with `H` diagonalisable that fails `K = q^H` at the weight `3`, as `1 ≠ q³ = −1`. -/
theorem not_k_eq_qPow_scalarRep_three_one :
    ¬ ∀ μ : ℂ, ∀ v ∈ (scalarRep (qRootUnit 3) 3 (by norm_num) 3 1 (by norm_num)
        (Restricted.gen .H)).eigenspace μ,
      scalarRep (qRootUnit 3) 3 (by norm_num) 3 1 (by norm_num) (Restricted.gen .K) v =
        qPow 3 μ • v := by
  intro hk
  have h1 := hk 3 1 (by
    rw [scalarRep_gen, Module.End.mem_eigenspace_iff]
    rfl)
  rw [scalarRep_gen] at h1
  change (1 : ℂ) * 1 = qPow 3 3 * 1 at h1
  have h3 := qPow_self 3 (by norm_num)
  rw [show ((3 : ℕ) : ℂ) = 3 by norm_num] at h3
  rw [h3] at h1
  norm_num at h1

/-- Non-instance of `WeightModule` at `r = 3`, by the second clause alone: `H = 3`, `K = 1` and
`E = F = 0` on `ℂ` is a representation with `H` diagonalisable (`iSup_eigenspace_scalarRep`), and
no weight module is isomorphic to it, because `K` is not `q^H` at the weight `3`, where
`q³ = −1`. -/
theorem not_exists_weightModule_scalarRep_three_one :
    ¬ ∃ M : WeightModule.{0} 3, ∃ e : M ≃ₗ[ℂ] ℂ,
      ∀ a, e.toLinearMap ∘ₗ M.ρ a =
        scalarRep (qRootUnit 3) 3 (by norm_num) 3 1 (by norm_num) a ∘ₗ e.toLinearMap := by
  rintro ⟨M, e, he⟩
  have hH := LinearMap.congr_fun (he (Restricted.gen .H)) (e.symm 1)
  have hK := LinearMap.congr_fun (he (Restricted.gen .K)) (e.symm 1)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    scalarRep_gen] at hH hK
  have hH' : M.ρ (Restricted.gen .H) (e.symm 1) = (3 : ℂ) • e.symm 1 := by
    apply e.injective
    rw [hH, map_smul, LinearEquiv.apply_symm_apply]
    rfl
  have hK' : M.ρ (Restricted.gen .K) (e.symm 1) = e.symm 1 := by
    apply e.injective
    rw [hK, LinearEquiv.apply_symm_apply]
    exact one_smul ℂ (1 : ℂ)
  have hq := M.k_eq_qPow 3 (e.symm 1) (Module.End.mem_eigenspace_iff.mpr hH')
  have h3 := qPow_self 3 (by norm_num)
  rw [show ((3 : ℕ) : ℂ) = 3 by norm_num] at h3
  rw [hK', h3] at hq
  have h0 : e.symm (1 : ℂ) = 0 := by
    have h2 : (2 : ℂ) • e.symm (1 : ℂ) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [hq]
      rw [neg_smul, one_smul, neg_add_cancel]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  exact one_ne_zero (e.symm.injective (h0.trans (map_zero e.symm).symm))

/-- The nilpotent Jordan block on `ℂ²`: `e₁ ↦ e₀`, `e₀ ↦ 0`. -/
noncomputable def jordanBlock : Module.End ℂ (Fin 2 → ℂ) :=
  (LinearMap.proj 1).smulRight (Pi.single 0 1)

/-- The Jordan block sends `v` to `(v 1, 0)`. -/
theorem jordanBlock_apply (v : Fin 2 → ℂ) : jordanBlock v = ![v 1, 0] := by
  ext i
  fin_cases i <;> simp [jordanBlock]

/-- The generators acting on `ℂ²` with `E = F = 0`, `K = K⁻¹ = 1` and `H` the nilpotent Jordan
block. -/
noncomputable def jordanAction : GeneratorH → Module.End ℂ (Fin 2 → ℂ)
  | .E => 0
  | .F => 0
  | .K => 1
  | .Kinv => 1
  | .H => jordanBlock

/-- The Jordan action is a representation of `U_q sl(2)` when `r ≠ 0`. -/
noncomputable def jordanRep (q : ℂˣ) (r : ℕ) (hr : r ≠ 0) :
    Restricted ℂ q r →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ jordanAction, by
    intro x y hxy
    cases hxy <;> simp only [map_mul, map_sub, map_smul, map_neg, map_pow, map_one, map_zero,
      FreeAlgebra.lift_ι_apply, jordanAction, mul_one, one_mul, mul_zero, zero_mul, sub_self,
      smul_zero, neg_zero, zero_pow hr]⟩

/-- The generators act on `ℂ²` through `jordanRep` by `jordanAction`. -/
theorem jordanRep_gen (q : ℂˣ) (r : ℕ) (hr : r ≠ 0) (g : GeneratorH) :
    jordanRep q r hr (Restricted.gen g) = jordanAction g := by
  simp only [jordanRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- Every eigenvector of the Jordan block lies on the line `ℂ e₀`, whatever the eigenvalue. -/
theorem apply_one_eq_zero_of_mem_eigenspace_jordanBlock (μ : ℂ) (v : Fin 2 → ℂ)
    (hv : v ∈ jordanBlock.eigenspace μ) : v 1 = 0 := by
  rw [Module.End.mem_eigenspace_iff, jordanBlock_apply] at hv
  have h0 := congr_fun hv 0
  have h1 := congr_fun hv 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0 h1
  rcases mul_eq_zero.mp h1.symm with hμ | h
  · rw [hμ, zero_mul] at h0
    exact h0
  · exact h

/-- The clause `iSup_eigenspace` fails for the Jordan action at `r = 3`: `H` is not
diagonalisable, its eigenvectors all lie on the line `ℂ e₀` and do not span `ℂ²`. -/
theorem not_iSup_eigenspace_jordanRep :
    ¬ ⨆ μ : ℂ, (jordanRep (qRootUnit 3) 3 (by norm_num) (Restricted.gen .H)).eigenspace μ = ⊤ := by
  intro h
  rw [jordanRep_gen] at h
  have hle : ⨆ μ : ℂ, (jordanAction .H).eigenspace μ ≤ LinearMap.ker (LinearMap.proj 1) :=
    iSup_le fun μ v hv => by
      rw [LinearMap.mem_ker]
      exact apply_one_eq_zero_of_mem_eigenspace_jordanBlock μ v hv
  have hmem : (Pi.single 1 1 : Fin 2 → ℂ) ∈ LinearMap.ker (LinearMap.proj (R := ℂ) 1) :=
    hle (h ▸ Submodule.mem_top)
  rw [LinearMap.mem_ker] at hmem
  simp at hmem

/-- The clause `k_eq_qPow` holds for the Jordan action at `r = 3`: the only eigenvalue of `H` is
`0`, and `K = 1 = q⁰`. -/
theorem k_eq_qPow_jordanRep (μ : ℂ) (v : Fin 2 → ℂ)
    (hv : v ∈ (jordanRep (qRootUnit 3) 3 (by norm_num) (Restricted.gen .H)).eigenspace μ) :
    jordanRep (qRootUnit 3) 3 (by norm_num) (Restricted.gen .K) v = qPow 3 μ • v := by
  rw [jordanRep_gen] at hv ⊢
  have hv1 := apply_one_eq_zero_of_mem_eigenspace_jordanBlock μ v hv
  change v ∈ jordanBlock.eigenspace μ at hv
  rw [Module.End.mem_eigenspace_iff, jordanBlock_apply] at hv
  have h0 := congr_fun hv 0
  simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h0
  rw [hv1] at h0
  rcases mul_eq_zero.mp h0.symm with hμ | hv0
  · rw [hμ, qPow, mul_zero, zero_div, exp_zero, one_smul]
    rfl
  · have hv : v = 0 := by
      ext i
      fin_cases i
      · exact hv0
      · exact hv1
    rw [hv, map_zero, smul_zero]

/-- Non-instance of `WeightModule` at `r = 3`, by the first clause alone: `E = F = 0`, `K = 1` and
`H` the nilpotent Jordan block on `ℂ²` is a representation that satisfies `K = q^H` on every
eigenvector of `H` (`k_eq_qPow_jordanRep`), and no weight module is isomorphic to it, because `H`
is not diagonalisable. -/
theorem not_exists_weightModule_jordanRep :
    ¬ ∃ M : WeightModule.{0} 3, ∃ e : M ≃ₗ[ℂ] (Fin 2 → ℂ),
      ∀ a, e.toLinearMap ∘ₗ M.ρ a = jordanRep (qRootUnit 3) 3 (by norm_num) a ∘ₗ e.toLinearMap := by
  rintro ⟨M, e, he⟩
  refine not_iSup_eigenspace_jordanRep (eq_top_iff.mpr fun w _ => ?_)
  have hw : e.symm w ∈ ⨆ μ : ℂ, (M.ρ (Restricted.gen .H)).eigenspace μ :=
    M.iSup_eigenspace ▸ Submodule.mem_top
  have hmap : (⨆ μ : ℂ, (M.ρ (Restricted.gen .H)).eigenspace μ).map e.toLinearMap ≤
      ⨆ μ : ℂ, (jordanRep (qRootUnit 3) 3 (by norm_num) (Restricted.gen .H)).eigenspace μ := by
    rw [Submodule.map_iSup]
    refine iSup_mono fun μ => ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hx
    rw [Module.End.mem_eigenspace_iff]
    have := LinearMap.congr_fun (he (Restricted.gen .H)) x
    simp only [LinearMap.comp_apply] at this
    rw [← this, hx, map_smul]
  have := hmap (Submodule.mem_map_of_mem hw)
  simpa using this

/-- At `r = 2`, `q^2 = −1`. -/
theorem qPow_two_two : qPow 2 2 = -1 := by
  have h := qPow_self 2 (by norm_num)
  rwa [show ((2 : ℕ) : ℂ) = 2 by norm_num] at h

/-- At `r = 2`, `q^{−2} = −1`. -/
theorem qPow_two_neg_two : qPow 2 (-2) = -1 := by
  rw [qPow, show (Real.pi : ℂ) * I * (-2) / ((2 : ℕ) : ℂ) = -(Real.pi * I) by push_cast; ring,
    exp_neg, exp_pi_mul_I]
  norm_num

/-- `q⁰ = 1`. -/
theorem qPow_zero_right (r : ℕ) : qPow r 0 = 1 := by
  rw [qPow, mul_zero, zero_div, exp_zero]

/-- At `r = 2` the unit `q` squares to `−1`. -/
theorem qRootUnit_two_sq : ((qRootUnit 2 : ℂˣ) : ℂ) ^ 2 = -1 := by
  rw [qRootUnit, Units.val_mk0, qPow, ← exp_nat_mul,
    show ((2 : ℕ) : ℂ) * ((Real.pi : ℂ) * I * 1 / ((2 : ℕ) : ℂ)) = Real.pi * I by push_cast; ring,
    exp_pi_mul_I]

/-- At `r = 2` the unit `q⁻¹` squares to `−1`. -/
theorem qRootUnit_two_inv_sq : (((qRootUnit 2)⁻¹ : ℂˣ) : ℂ) ^ 2 = -1 := by
  rw [Units.val_inv_eq_inv_val, inv_pow, qRootUnit_two_sq]
  norm_num

/-- The weights of the basis `v0L, v2U, v−2D, v0R` of `P_0` at `r = 2`. -/
def pZeroWeight : Fin 4 → ℂ := ![0, 2, -2, 0]

/-- The generators on `ℂ⁴` as on `P_0` at `r = 2`, in the basis `v0L, v2U, v−2D, v0R`:
`E v0L = v2U`, `E v−2D = v0R`, `F v0L = v−2D`, `F v2U = v0R`, `H` and `K^{±1} = q^{±H}` diagonal. -/
noncomputable def pZeroAction : GeneratorH → Module.End ℂ (Fin 4 → ℂ)
  | .E => LinearMap.pi ![0, LinearMap.proj 0, 0, LinearMap.proj 2]
  | .F => LinearMap.pi ![0, 0, LinearMap.proj 0, LinearMap.proj 1]
  | .K => LinearMap.pi fun i => qPow 2 (pZeroWeight i) • LinearMap.proj i
  | .Kinv => LinearMap.pi fun i => qPow 2 (-pZeroWeight i) • LinearMap.proj i
  | .H => LinearMap.pi fun i => pZeroWeight i • LinearMap.proj i

/-- The action of `U_q sl(2)` at `r = 2` on `ℂ⁴` as on `P_0`. -/
noncomputable def pZeroRep : Restricted ℂ (qRootUnit 2) 2 →ₐ[ℂ] Module.End ℂ (Fin 4 → ℂ) :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ pZeroAction, by
    intro x y hxy
    cases hxy <;> simp only [map_mul, map_sub, map_smul, map_neg, map_pow, map_one, map_zero,
      FreeAlgebra.lift_ι_apply, qRootUnit_two_sq, qRootUnit_two_inv_sq] <;>
      refine LinearMap.ext fun v => funext fun i => ?_ <;>
      fin_cases i <;>
      simp [pZeroAction, pZeroWeight, pow_two, qPow_two_two, qPow_two_neg_two, qPow_zero_right]⟩

/-- The generators act through `pZeroRep` by `pZeroAction`. -/
theorem pZeroRep_gen (g : GeneratorH) : pZeroRep (Restricted.gen g) = pZeroAction g := by
  simp only [pZeroRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- The module `P_0` at `r = 2`: `ℂ⁴` with basis `v0L, v2U, v−2D, v0R` of weights
`0, 2, −2, 0`, `E v0L = v2U`, `F v0L = v−2D`, `E v−2D = v0R`, `F v2U = v0R`.
See more: bcgp-non-semisimple-tqft, §6.8, unnumbered, printed p. 55, pdf p. 55, where the module
`P_0` at `r = 2` is described by its basis and the action of the generators.
Catalogue: qt-def-weight-module. -/
noncomputable def pZeroTwo : WeightModule.{0} 2 where
  carrier := Fin 4 → ℂ
  ρ := pZeroRep
  iSup_eigenspace := by
    refine eq_top_iff.mpr fun v _ => ?_
    rw [pi_eq_sum_univ v]
    refine sum_mem fun j _ => Submodule.smul_mem _ _ ?_
    refine Submodule.mem_iSup_of_mem (pZeroWeight j) (Module.End.mem_eigenspace_iff.mpr ?_)
    rw [pZeroRep_gen]
    funext l
    by_cases hjl : j = l
    · subst hjl
      simp [pZeroAction]
    · simp [pZeroAction, hjl]
  k_eq_qPow := by
    intro ν v hv
    rw [Module.End.mem_eigenspace_iff, pZeroRep_gen] at hv
    rw [pZeroRep_gen]
    funext l
    have hl := congr_fun hv l
    change pZeroWeight l * v l = ν * v l at hl
    change qPow 2 (pZeroWeight l) * v l = qPow 2 ν * v l
    rcases eq_or_ne (v l) 0 with h0 | h0
    · rw [h0, mul_zero, mul_zero]
    · rw [mul_right_cancel₀ h0 hl]

/-- The standard simple module `S_0` at `r = 2`: `ℂ` with `E = F = H = 0`, `K = 1`. -/
noncomputable def sZeroTwo : WeightModule.{0} 2 := standardSimple 2 ⟨0, by norm_num⟩

/-- The generators act on `S_0` (at `r = 2`) by `highestWeightAction 2 0 1`. -/
theorem sZeroTwo_ρ_gen (g : GeneratorH) :
    sZeroTwo.ρ (Restricted.gen g) = highestWeightAction 2 ((0 : ℕ) : ℂ) 1 g :=
  ofHighestWeight_ρ_gen 2 _ _ _ _ g

/-- In coordinates, `v ↦ v₀` commutes with each generator acting on `ℂ⁴` as on `P_0` and on `ℂ`
as on `S_0`. -/
theorem funLeft_zero_comm_gen (g : GeneratorH) :
    LinearMap.funLeft ℂ ℂ (fun _ : Fin 1 => (0 : Fin 4)) ∘ₗ pZeroAction g =
      highestWeightAction 2 ((0 : ℕ) : ℂ) 1 g ∘ₗ LinearMap.funLeft ℂ ℂ (fun _ => 0) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  fin_cases i
  cases g <;> simp [pZeroAction, pZeroWeight, highestWeightAction, LinearMap.funLeft_apply]

/-- The quotient map `P_0 → S_0` at `r = 2`: `v ↦ v0L`-coordinate, a `U_q sl(2)`-linear
surjection onto the simple module `S_0`; its `comm` uses `E v−2D = v0R` and `F v2U = v0R`. The
target `S_0` is the trivial module, so `comm` at `E`, `F`, `H` reads `f ∘ ρ a = 0`.
See more: bcgp-non-semisimple-tqft, §6.1 (proof of Corollary 6.2), printed p. 41, pdf p. 41, where
the projective module `P_j` is mapped onto the simple module `S_j`.
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
noncomputable def quotPZeroTwo : Hom pZeroTwo sZeroTwo :=
  ⟨LinearMap.funLeft ℂ ℂ (fun _ : Fin 1 => (0 : Fin 4)),
    QuantumSl2Intertwiner.comm_of_gen _ _ _ fun g => by
      rw [sZeroTwo_ρ_gen]
      exact (congrArg _ (pZeroRep_gen g)).trans (funLeft_zero_comm_gen g)⟩

/-- The quotient map `P_0 → S_0` is surjective. -/
theorem quotPZeroTwo_surjective : Function.Surjective quotPZeroTwo.toLinearMap := by
  intro w
  refine ⟨fun _ => w 0, funext fun i => ?_⟩
  fin_cases i
  rfl

/-- The generators act on `P_0` (at `r = 2`) by `pZeroAction`. -/
theorem pZeroTwo_ρ_gen (g : GeneratorH) : pZeroTwo.ρ (Restricted.gen g) = pZeroAction g :=
  pZeroRep_gen g

/-- In coordinates: a linear map `ℂ⁴ → ℂ` that commutes with `H` and `E`, acting as on `P_0` and
on `S_0`, is a multiple of `v ↦ v₀`. -/
theorem eq_smul_funLeft_zero_of_comm (A : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ))
    (hH : A ∘ₗ pZeroAction .H = highestWeightAction 2 ((0 : ℕ) : ℂ) 1 .H ∘ₗ A)
    (hE : A ∘ₗ pZeroAction .E = highestWeightAction 2 ((0 : ℕ) : ℂ) 1 .E ∘ₗ A) :
    A = A (Pi.single 0 1) 0 • LinearMap.funLeft ℂ ℂ (fun _ : Fin 1 => (0 : Fin 4)) := by
  have eH1 : pZeroAction .H (Pi.single 1 1) = (2 : ℂ) • Pi.single 1 1 := by
    funext i; fin_cases i <;> simp [pZeroAction, pZeroWeight]
  have eH2 : pZeroAction .H (Pi.single 2 1) = (-2 : ℂ) • Pi.single 2 1 := by
    funext i; fin_cases i <;> simp [pZeroAction, pZeroWeight]
  have eE2 : pZeroAction .E (Pi.single 2 1) = Pi.single 3 1 := by
    funext i; fin_cases i <;> simp [pZeroAction]
  have a1 := congr_fun (LinearMap.congr_fun hH (Pi.single 1 1)) 0
  have a2 := congr_fun (LinearMap.congr_fun hH (Pi.single 2 1)) 0
  have a3 := congr_fun (LinearMap.congr_fun hE (Pi.single 2 1)) 0
  rw [LinearMap.comp_apply, LinearMap.comp_apply, eH1, map_smul] at a1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, eH2, map_smul] at a2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, eE2] at a3
  simp only [Pi.smul_apply, smul_eq_mul, highestWeightAction_H_apply] at a1 a2
  norm_num at a1 a2
  have b3 : A (Pi.single 3 1) 0 = 0 := a3.trans rfl
  refine (Pi.basisFun ℂ (Fin 4)).ext fun j => ?_
  simp only [Pi.basisFun_apply]
  fin_cases j <;> funext i <;> fin_cases i
  all_goals simp [a1, a2, b3]

/-- Every morphism `P_0 → S_0` at `r = 2` is a scalar multiple of `quotPZeroTwo`: `Hom(P_0, S_0)`
has dimension at most one. Not the source's sentence; that no other simple module is a quotient
of `P_0` is not proved here. -/
theorem hom_pZeroTwo_sZeroTwo_eq_smul (f : Hom pZeroTwo sZeroTwo) :
    ∃ c : ℂ, f.toLinearMap = c • quotPZeroTwo.toLinearMap := by
  have hH := f.comm (Restricted.gen .H)
  have hE := f.comm (Restricted.gen .E)
  rw [pZeroTwo_ρ_gen, sZeroTwo_ρ_gen] at hH hE
  exact ⟨_, eq_smul_funLeft_zero_of_comm f.toLinearMap hH hE⟩

/-- The functional `v ↦ (v0L-coordinate) + (v0R-coordinate)` from `P_0` to `S_0` at `r = 2`. -/
noncomputable def sumZeroTwo : pZeroTwo →ₗ[ℂ] sZeroTwo :=
  LinearMap.funLeft ℂ ℂ (fun _ : Fin 1 => (0 : Fin 4)) +
    LinearMap.funLeft ℂ ℂ (fun _ : Fin 1 => (3 : Fin 4))

/-- Separation: `v ↦ v0L + v0R` (coordinates) is not a morphism `P_0 → S_0`: it fails to commute
with `E` at `v−2D`, since `E v−2D = v0R` while `E = 0` on `S_0`. -/
theorem sumZeroTwo_not_comm :
    ¬ ∀ a, sumZeroTwo ∘ₗ pZeroTwo.ρ a = sZeroTwo.ρ a ∘ₗ sumZeroTwo := by
  intro h
  have h1 := congr_fun (LinearMap.congr_fun (h (Restricted.gen .E)) (Pi.single 2 1)) 0
  rw [pZeroTwo_ρ_gen, sZeroTwo_ρ_gen] at h1
  change (0 : ℂ) + 1 = 0 at h1
  norm_num at h1

/-- The weights of `P_0` at `r = 2` are those of the basis: `0`, `2`, `−2`. -/
theorem weights_pZeroTwo : pZeroTwo.weights = Set.range pZeroWeight := by
  ext ν
  simp only [weights, Set.mem_ofPred_eq, Set.mem_range, pZeroTwo_ρ_gen]
  constructor
  · intro hν
    obtain ⟨v, hv, hv0⟩ := hν.exists_hasEigenvector
    have hv' := Module.End.mem_eigenspace_iff.mp hv
    obtain ⟨l, hl⟩ : ∃ l, v l ≠ 0 := by
      by_contra hc
      exact hv0 (funext fun l => by by_contra hl; exact hc ⟨l, hl⟩)
    have := congr_fun hv' l
    change pZeroWeight l * v l = ν * v l at this
    exact ⟨l, mul_right_cancel₀ hl this⟩
  · rintro ⟨j, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (Pi.single j (1 : ℂ) : Fin 4 → ℂ))
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 => by
        have h1 := congr_fun h0 j
        simp only [Pi.single_eq_same] at h1
        exact one_ne_zero h1⟩
    funext l
    show pZeroWeight l * (Pi.single j (1 : ℂ) : Fin 4 → ℂ) l =
      pZeroWeight j * (Pi.single j (1 : ℂ) : Fin 4 → ℂ) l
    by_cases hjl : l = j
    · rw [hjl]
    · simp [hjl]

/-- The source's statement about `P_i` at `i = 0`, `r = 2`: the highest weight is `2r − i − 2 = 2`
(Appendix A, Proposition A.1, printed p. 58, pdf p. 58, which gives the highest weight of `P_i`
as `2r − i − 2`). -/
theorem highestWeight_pZeroTwo : pZeroTwo.highestWeight = 2 := by
  have key : ∀ ν ∈ pZeroTwo.weights, ν.re ≤ (2 : ℂ).re ∧ ((2 : ℂ).re ≤ ν.re → ν = 2) := by
    intro ν hν
    rw [weights_pZeroTwo] at hν
    obtain ⟨j, rfl⟩ := hν
    fin_cases j <;> norm_num [pZeroWeight]
  have h2 : (2 : ℂ) ∈ pZeroTwo.weights := by
    rw [weights_pZeroTwo]
    exact ⟨1, by simp [pZeroWeight]⟩
  have hex : ∃ μ' ∈ pZeroTwo.weights, ∀ ν ∈ pZeroTwo.weights, ν.re ≤ μ'.re :=
    ⟨2, h2, fun ν hν => (key ν hν).1⟩
  unfold highestWeight
  rw [dif_pos hex]
  obtain ⟨h1, h2'⟩ := hex.choose_spec
  exact (key _ h1).2 (h2' 2 h2)

/-- `P_0` at `r = 2` is four-dimensional. -/
theorem finrank_pZeroTwo : Module.finrank ℂ pZeroTwo = 4 :=
  Module.finrank_fin_fun ℂ

/-- Every morphism `S_0 → P_0` at `r = 2` followed by `quotPZeroTwo` is zero: a morphism from `S_0`
is killed by `E`, so its image has no `v0L`-coordinate (`E v0L = v2U`). -/
theorem quotPZeroTwo_comp_eq_zero (g : Hom sZeroTwo pZeroTwo) :
    quotPZeroTwo.toLinearMap ∘ₗ g.toLinearMap = 0 := by
  have hE := g.comm (Restricted.gen .E)
  rw [pZeroTwo_ρ_gen, sZeroTwo_ρ_gen] at hE
  refine LinearMap.ext fun x => funext fun i => ?_
  have h1 := congr_fun (LinearMap.congr_fun hE x) 1
  change g.toLinearMap (highestWeightAction 2 ((0 : ℕ) : ℂ) 1 .E x) 1 = g.toLinearMap x 0 at h1
  have hE0 : highestWeightAction 2 ((0 : ℕ) : ℂ) 1 .E x = (0 : sZeroTwo) := by
    funext j
    fin_cases j
    rfl
  rw [hE0, map_zero] at h1
  fin_cases i
  exact h1.symm

/-- The quotient map `P_0 → S_0` at `r = 2` has no section in `C`. This holds of every morphism
`P_0 → S_0`, zero included; with `quotPZeroTwo_surjective` it says that the term is an
epimorphism that does not split. -/
theorem quotPZeroTwo_not_split :
    ¬ ∃ g : Hom sZeroTwo pZeroTwo, quotPZeroTwo.toLinearMap ∘ₗ g.toLinearMap = LinearMap.id := by
  rintro ⟨g, hg⟩
  rw [quotPZeroTwo_comp_eq_zero g] at hg
  have h1 := LinearMap.congr_fun hg (fun _ => (1 : ℂ))
  change (fun _ : Fin 1 => (0 : ℂ)) = fun _ : Fin 1 => (1 : ℂ) at h1
  exact zero_ne_one (congr_fun h1 0)

/-- The highest weight of `S_1` at `r = 3` is `1`. Catches a highest weight taken as the weight of
least real part (that gives `−1`; one-dimensional modules do not see the difference).
Catalogue: qt-def-lowest-and-highest-weight-of-a-homogeneous-module-and-of-a-d. -/
theorem highestWeight_standardSimple_three_one :
    highestWeight (standardSimple 3 ⟨1, by norm_num⟩) = 1 := by
  rw [highestWeight_standardSimple]; simp

/-- `S_1` at `r = 3` is two-dimensional. Catches `S_i` indexed by its dimension (highest weight
`i − 1`, dimension `i`), which makes `S_1` one-dimensional.
Catalogue: qt-def-the-standard-simple-modules-s-i. -/
theorem finrank_standardSimple_three_one :
    Module.finrank ℂ (standardSimple 3 ⟨1, by norm_num⟩) = 2 :=
  finrank_standardSimple 3 ⟨1, by norm_num⟩

/-- `3 = kr` is a weight of `C^H_3` at `r = 3`. Catches weights read as eigenvalues of `K`
instead of `H` (then the only weight of `C^H_3` is `q³ = −1`).
Catalogue: qt-def-weight-module. -/
theorem three_mem_weights_oneDim_three_one : (3 : ℂ) ∈ weights (oneDim 3 1) := by
  rw [oneDim, weights_ofHighestWeight]
  exact ⟨0, by norm_num⟩

namespace RestrictedHopfAtThree

section Complex

open Complex

/-- For `q = exp (π i / 3)`: `1 + q ^ 2 + q ^ 4 = 0`. -/
theorem qRoot_cube_rel :
    1 + ((qRootUnit 3 : ℂˣ) : ℂ) ^ 2 + (((qRootUnit 3 : ℂˣ) : ℂ) ^ 2) ^ 2 = 0 := by
  have hz : ((qRootUnit 3 : ℂˣ) : ℂ) = qPow 3 1 := rfl
  rw [hz]
  have hz0 : qPow 3 1 ≠ 0 := exp_ne_zero _
  have h3 : qPow 3 1 ^ 3 = -1 := by
    rw [qPow, ← Complex.exp_nat_mul]
    have e : ((3 : ℕ) : ℂ) * ((Real.pi : ℂ) * I * 1 / ((3 : ℕ) : ℂ)) = (Real.pi : ℂ) * I := by
      push_cast
      ring
    rw [e, Complex.exp_pi_mul_I]
  have hw : qPow 3 (-1) * qPow 3 1 = 1 := by
    rw [qPow, qPow, ← Complex.exp_add]
    have e : (Real.pi : ℂ) * I * (-1) / ((3 : ℕ) : ℂ)
        + (Real.pi : ℂ) * I * 1 / ((3 : ℕ) : ℂ) = 0 := by
      ring
    rw [e, Complex.exp_zero]
  have hne : qPow 3 1 ^ 2 ≠ 1 := by
    intro h1
    apply qBracket_one_ne_zero 3
    have e : (qPow 3 1 - qPow 3 (-1)) * qPow 3 1 = 0 := by
      rw [sub_mul, hw, ← sq, h1, sub_self]
    exact (mul_eq_zero.mp e).resolve_right hz0
  have e : (qPow 3 1 ^ 2 - 1) * (1 + qPow 3 1 ^ 2 + (qPow 3 1 ^ 2) ^ 2) = 0 := by
    have e' : (qPow 3 1 ^ 2 - 1) * (1 + qPow 3 1 ^ 2 + (qPow 3 1 ^ 2) ^ 2)
        = (qPow 3 1 ^ 3) ^ 2 - 1 := by ring
    rw [e', h3]
    norm_num
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)

end Complex

/-- A Hopf structure in the library's sense (three algebra maps with the fifteen generator
values, satisfying the Hopf laws) exists on the restricted quantum `sl2` at `r = 3`,
`q = exp (π i / 3)`. -/
theorem nonempty_hopfStructure_three : Nonempty (Restricted.HopfStructure ℂ (qRootUnit 3) 3) :=
  ⟨hopfStructure (qRootUnit 3) qRoot_cube_rel⟩

end RestrictedHopfAtThree

end QuantumSl2

namespace QuantumSl2

open WeightModule

/-- At `r = 2` the power `q^1 = e^{π√−1/2}` is `√−1`: `e^{iπ/2} = cos(π/2) +
i sin(π/2) = i`. A junk power (`0`, `1`, `e^0`) fails, and so does `q` taken as an `r`-th root
of unity (`e^{2πi/2} = −1`) instead of a `2r`-th one.
Catalogue: qt-not-the-q-power-and-bracket-notation-q-x-x. -/
theorem qPow_two_one_eq_I : qPow 2 1 = I := by
  rw [qPow, show (Real.pi : ℂ) * I * 1 / ((2 : ℕ) : ℂ) = (Real.pi / 2 : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

/-- At `r = 3` the bracket `{1} = q − q⁻¹` is `√3 · √−1`: `q = e^{iπ/3}`, so
`q − q⁻¹ = 2i sin(π/3) = 2i · √3/2 = i√3`. A junk bracket (`0`), the sum `q + q⁻¹ = 1` in place
of the difference, or the quantum integer `[1] = 1` all fail.
Catalogue: qt-not-the-q-power-and-bracket-notation-q-x-x. -/
theorem qBracket_three_one_eq_sqrt_three_mul_I : qBracket 3 1 = (Real.sqrt 3 : ℂ) * I := by
  have h1 : (Real.pi : ℂ) * I * 1 / ((3 : ℕ) : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  have h2 : (Real.pi : ℂ) * I * (-1) / ((3 : ℕ) : ℂ) = ((-(Real.pi / 3) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [qBracket, qPow, qPow, h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.sin_pi_div_three]
  push_cast
  ring

/-- At `r = 3` the unit `q = e^{π√−1/3}` is `1/2 + (√3/2)√−1` (not proved here), since `cos(π/3) = 1/2`
and `sin(π/3) = √3/2`. A junk unit (`1`) fails, and so does `q` taken as `e^{2πi/3}` (real part
`−1/2`).
Catalogue: qt-not-the-q-power-and-bracket-notation-q-x-x. -/
theorem qRootUnit_three_val :
    ((qRootUnit 3 : ℂˣ) : ℂ) = 1 / 2 + (Real.sqrt 3 : ℂ) / 2 * I := by
  rw [qRootUnit, Units.val_mk0, qPow,
    show (Real.pi : ℂ) * I * 1 / ((3 : ℕ) : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast
  ring

/-- The standard simple module `S_2` at `r = 3` (three-dimensional, highest weight `2`) has
exactly the weights `2`, `0`, `−2`: by the source's list, `H vⱼ = (2 − 2j) vⱼ` for `j = 0, 1, 2`.
The empty set (a junk `weights`) fails, and so do weights read as eigenvalues of `K`
(`q², 1, q⁻²`, and `2` is not among them since `|q²| = 1`).
Catalogue: qt-def-weight-module. -/
theorem weights_standardSimple_three_two :
    (standardSimple 3 ⟨2, by norm_num⟩).weights = {2, 0, -2} := by
  rw [standardSimple, weights_ofHighestWeight]
  ext ν
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    rcases j with ⟨j, hj⟩
    interval_cases j <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨1, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨2, by norm_num⟩, by norm_num⟩

/-- `S_2` at `r = 3` (weights `2, 0, −2`, all even) is homogeneous of degree `0` in `ℂ/2ℤ` and
is not homogeneous of degree the class of `1`. A junk predicate (always true, always false) fails
one half; a grading read off `μ + 1` instead of `μ` fails both.
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
theorem isHomogeneous_standardSimple_three_two :
    (standardSimple 3 ⟨2, by norm_num⟩).IsHomogeneous 0 ∧
      ¬ (standardSimple 3 ⟨2, by norm_num⟩).IsHomogeneous
        ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  refine ⟨fun μ hμ => ?_, fun hh => ?_⟩
  · rw [weights_standardSimple_three_two] at hμ
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    rcases hμ with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by simp⟩
  · have h2 : (2 : ℂ) ∈ (standardSimple 3 ⟨2, by norm_num⟩).weights := by
      rw [weights_standardSimple_three_two]; simp
    have h0 := hh 2 h2
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at h0
    obtain ⟨k, hk⟩ := h0
    rw [zsmul_eq_mul] at hk
    have h3 : ((k * 2 : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; rw [hk]; norm_num
    have := Int.cast_injective h3
    omega

/-- The graded piece `C_0` at `r = 3` holds `S_2` (weights `2, 0, −2`) and does not hold `S_1`
(weights `1, −1`). The empty category fails the first half; the whole of `C` (every module, no
grading) fails the second.
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
theorem component_three_zero_objects :
    (∃ X : Component.{0} 3 0, X.obj = standardSimple 3 ⟨2, by norm_num⟩) ∧
      ¬ ∃ X : Component.{0} 3 0, X.obj = standardSimple 3 ⟨1, by norm_num⟩ := by
  refine ⟨⟨⟨_, isHomogeneous_standardSimple_three_two.1⟩, rfl⟩, ?_⟩
  rintro ⟨X, hX⟩
  apply not_isHomogeneous_standardSimple_three_one_zero
  rw [← hX]
  exact X.property

/-- The tensor product `S_1 ⊗ S_1` at `r = 3`, for the Hopf structure of this file at `r = 3`,
is four-dimensional (`2 · 2`) and has the weight `2 = 1 + 1`: `H = H ⊗ 1 + 1 ⊗ H` acts on
`v₀ ⊗ v₀` by `1 + 1`. A junk product (`M` itself, the zero module, the field `ℂ`) has dimension
`2`, `0` or `1` and no weight `2`; `H` acting by `H ⊗ H` gives `1 · 1 = 1` on `v₀ ⊗ v₀`.
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
theorem tensorObj_s1Three_s1Three_finrank_weight :
    Module.finrank ℂ (tensorObj (RestrictedHopfAtThree.hopfStructure (qRootUnit 3)
        RestrictedHopfAtThree.qRoot_cube_rel) s1Three s1Three) = 4 ∧
      (2 : ℂ) ∈ (tensorObj (RestrictedHopfAtThree.hopfStructure (qRootUnit 3)
        RestrictedHopfAtThree.qRoot_cube_rel) s1Three s1Three).weights := by
  refine ⟨?_, ?_⟩
  · show Module.finrank ℂ (s1Three ⊗[ℂ] s1Three) = 4
    rw [Module.finrank_tensorProduct, finrank_s1Three]
  · have hH : s1Three.ρ (Restricted.gen .H) (Pi.single (0 : Fin 2) (1 : ℂ)) =
        (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) := by
      rw [s1Three_ρ_gen]
      refine (highestWeightAction_H_single 3 _ 2 0 1).trans ?_
      norm_num
    have hne : (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) ⊗ₜ[ℂ]
        (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) ≠ 0 := by
      have h := ((Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2))).ne_zero (0, 0)
      rwa [Module.Basis.tensorProduct_apply, Pi.basisFun_apply] at h
    have hmem := tensorObj_ρ_H_tmul (RestrictedHopfAtThree.hopfStructure (qRootUnit 3)
      RestrictedHopfAtThree.qRoot_cube_rel) s1Three s1Three (Pi.single (0 : Fin 2) (1 : ℂ))
      (Pi.single (0 : Fin 2) (1 : ℂ))
    rw [hH] at hmem
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (hmem.trans (two_smul ℂ _).symm), hne⟩

/-- The tensor product `quotS1Three ⊗ twoS1Three : M(1) ⊗ S_1 ⟶ S_1 ⊗ S_1` at `r = 3` (for the
Hopf structure of this file) sends `v₀ ⊗ v₁` to `2 (v₀ ⊗ v₁)` (the quotient keeps `v₀`, the
second factor doubles) and `v₂ ⊗ v₁` to `0` (the quotient kills `v₂`); the value `2 (v₀ ⊗ v₁)`
is not `0`. The zero morphism fails the first half; `f ⊗ 𝟙` or `𝟙`-like junk on the second factor
gives `v₀ ⊗ v₁`, not twice it.
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
theorem tensorHom_quotS1Three_twoS1Three_tmul :
    (tensorHom (RestrictedHopfAtThree.hopfStructure (qRootUnit 3)
        RestrictedHopfAtThree.qRoot_cube_rel) quotS1Three twoS1Three).toLinearMap
        ((Pi.single 0 1 : Fin 3 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ)) =
      (2 : ℂ) • ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ)) ∧
    (tensorHom (RestrictedHopfAtThree.hopfStructure (qRootUnit 3)
        RestrictedHopfAtThree.qRoot_cube_rel) quotS1Three twoS1Three).toLinearMap
        ((Pi.single 2 1 : Fin 3 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ)) = 0 ∧
    (2 : ℂ) • ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ)) ≠ 0 := by
  have hq0 : LinearMap.funLeft ℂ ℂ (Fin.castSucc : Fin 2 → Fin 3) (Pi.single 0 1) =
      (Pi.single 0 1 : Fin 2 → ℂ) := by
    funext i; fin_cases i <;> rfl
  have hq2 : LinearMap.funLeft ℂ ℂ (Fin.castSucc : Fin 2 → Fin 3) (Pi.single 2 1) =
      (0 : Fin 2 → ℂ) := by
    funext i; fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · change TensorProduct.map (LinearMap.funLeft ℂ ℂ (Fin.castSucc : Fin 2 → Fin 3))
      ((2 : ℂ) • LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
      ((Pi.single 0 1 : Fin 3 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ)) = _
    rw [TensorProduct.map_tmul, hq0]
    exact TensorProduct.tmul_smul (2 : ℂ) (Pi.single 0 1 : Fin 2 → ℂ) (Pi.single 1 1 : Fin 2 → ℂ)
  · change TensorProduct.map (LinearMap.funLeft ℂ ℂ (Fin.castSucc : Fin 2 → Fin 3))
      ((2 : ℂ) • LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
      ((Pi.single 2 1 : Fin 3 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ)) = 0
    rw [TensorProduct.map_tmul, hq2, zero_tmul]
  · have h := ((Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2))).ne_zero (0, 1)
    rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply] at h
    exact smul_ne_zero two_ne_zero h

/-- The typical module `V_{1/2}` at `r = 3` (three-dimensional, weights `5/2`, `1/2`, `−3/2`, by
the source's list: highest weight `α + r − 1 = 1/2 + 2`) has highest weight `5/2`. A junk value
(`0`) fails, and so does the weight of least real part (`−3/2`).
Catalogue: qt-def-lowest-and-highest-weight-of-a-homogeneous-module-and-of-a-d. -/
theorem highestWeight_typical_three_half :
    (typical 3 (1 / 2) (half_mem_typicalColours 3)).highestWeight = 5 / 2 := by
  rw [highestWeight_typical]
  norm_num

/-- The typical module `V_{1/2}` at `r = 3` (weights `5/2`, `1/2`, `−3/2`) has lowest weight
`−3/2`: `α − r + 1 = 1/2 − 3 + 1`. A junk value (`0`) fails, and so does the weight
of largest real part (`5/2`).
Catalogue: qt-def-lowest-and-highest-weight-of-a-homogeneous-module-and-of-a-d. -/
theorem lowestWeight_typical_three_half :
    (typical 3 (1 / 2) (half_mem_typicalColours 3)).lowestWeight = -3 / 2 := by
  rw [lowestWeight_typical]
  norm_num

/-- At `r = 6` (twice an odd) the coefficient of `E v₂ = [2][μ − 2 + 1] v₁` for `μ = 3` is
`[2][2] = 3`: with `q = e^{π√−1/6}`, `{1} = 2√−1 sin(π/6) = √−1`,
`{2} = 2√−1 sin(π/3) = √3 √−1`, so `{2}{2}/{1}² = (−3)/(−1) = 3` (the quantum integer
`[2] = q + q⁻¹ = 2 cos(π/6) = √3`, squared). The coefficients `0` and `1` are wrong; so are
`[m][μ − m] = [2][1] = √3` and the unsquared denominator `{2}{2}/{1} = 3√−1`.
Catalogue: qt-def-the-simple-projective-highest-weight-modules-v-and-the-set-h. -/
theorem eCoeff_six_three_two : eCoeff 6 3 2 = 3 := by
  have h1 : qBracket 6 1 = I := by
    have e1 : (Real.pi : ℂ) * I * 1 / ((6 : ℕ) : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) * I := by
      push_cast; ring
    have e2 : (Real.pi : ℂ) * I * (-1) / ((6 : ℕ) : ℂ) = ((-(Real.pi / 6) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [qBracket, qPow, qPow, e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.sin_pi_div_six]
    push_cast
    ring
  have h2 : qBracket 6 2 = (Real.sqrt 3 : ℂ) * I := by
    have e1 : (Real.pi : ℂ) * I * 2 / ((6 : ℕ) : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * I := by
      push_cast; ring
    have e2 : (Real.pi : ℂ) * I * (-2) / ((6 : ℕ) : ℂ) = ((-(Real.pi / 3) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [qBracket, qPow, qPow, e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.sin_pi_div_three]
    push_cast
    ring
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [eCoeff, show ((2 : ℕ) : ℂ) = 2 by norm_num, show (3 : ℂ) - 2 + 1 = 2 by norm_num, h1, h2]
  rw [← sq, mul_pow, hs, I_sq]
  norm_num

/-- The generators on `ℂ⁴` at `r = 6`, `μ = 3` (the module `S_3`), by the source's formulas:
`E v₂ = [2][2] v₁ = 3 v₁`, `F v₁ = v₂`, `H v₂ = (3 − 4) v₂ = −v₂`. A junk action (`0`, the
identity, one map for every generator) fails at least one of the three; an `E` that lowers
without its coefficient gives `v₁`, not `3 v₁`.
Catalogue: qt-def-the-simple-projective-highest-weight-modules-v-and-the-set-h. -/
theorem highestWeightAction_six_three_four_values :
    highestWeightAction 6 3 4 .E (Pi.single 2 1) = (3 : ℂ) • (Pi.single 1 1 : Fin 4 → ℂ) ∧
      highestWeightAction 6 3 4 .F (Pi.single 1 1) = (Pi.single 2 1 : Fin 4 → ℂ) ∧
      highestWeightAction 6 3 4 .H (Pi.single 2 1) = (-1 : ℂ) • (Pi.single 2 1 : Fin 4 → ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [highestWeightAction, eCoeff_six_three_two]
  · funext i
    fin_cases i <;> simp [highestWeightAction]
  · rw [highestWeightAction_H_single]
    norm_num

/-- The representation of `U_q sl(2)` on `ℂ⁴` at `r = 6`, `μ = 3` (the module `S_3`:
`μ − n + 1 = 0 ∈ 6ℤ`) sends the product `E F` to the map with `E F v₁ = E v₂ = [2][2] v₁ = 3 v₁`.
A junk algebra map (the one through the counit, `E, F ↦ 0`) gives `0`; a map that is not
multiplicative, or `F E` in place of `E F` (`F E v₁ = [1][3] v₁ = 2 v₁`, as `[3] = 2` at
`r = 6`), fails.
Catalogue: qt-def-the-simple-projective-highest-weight-modules-v-and-the-set-h. -/
theorem highestWeightRep_six_three_four_EF :
    highestWeightRep 6 3 4 (by norm_num) ⟨0, Or.inr (by norm_num)⟩
        (Restricted.gen .E * Restricted.gen .F) (Pi.single 1 1) =
      (3 : ℂ) • (Pi.single 1 1 : Fin 4 → ℂ) := by
  have hg : ∀ g : GeneratorH, highestWeightRep 6 3 4 (by norm_num) ⟨0, Or.inr (by norm_num)⟩
      (Restricted.gen g) = highestWeightAction 6 3 4 g := fun g => by
    simp only [highestWeightRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply]
  rw [map_mul, Module.End.mul_apply, hg, hg, highestWeightAction_six_three_four_values.2.1,
    highestWeightAction_six_three_four_values.1]

/-- The highest-weight module of highest weight `5/2` and dimension `3` at `r = 3` (`n = r`) is
three-dimensional with weights `5/2`, `1/2`, `−3/2` (`H vⱼ = (5/2 − 2j) vⱼ`); it is `V_{1/2}`. The
zero module (no weights), the field `ℂ` (dimension `1`), and a module of highest weight other than
`5/2` (other weights) all fail.
Catalogue: qt-def-the-simple-projective-highest-weight-modules-v-and-the-set-h. -/
theorem ofHighestWeight_three_five_halves_weights :
    (ofHighestWeight 3 (5 / 2) 3 le_rfl ⟨1, Or.inl (by norm_num)⟩).weights =
        {5 / 2, 1 / 2, -3 / 2} ∧
      Module.finrank ℂ (ofHighestWeight 3 (5 / 2) 3 le_rfl ⟨1, Or.inl (by norm_num)⟩) = 3 := by
  refine ⟨?_, ?_⟩
  · rw [weights_ofHighestWeight]
    ext ν
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> norm_num
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨2, by norm_num⟩
  · show Module.finrank ℂ (Fin 3 → ℂ) = 3
    simp

/-- The standard simple module `S_3` at `r = 6` is four-dimensional with weights `3, 1, −1, −3`
(highest weight `i = 3`, dimension `i + 1 = 4`). A junk module (zero, no weights) fails, and so
does `S_i` indexed by its dimension (three-dimensional, weights `2, 0, −2`).
Catalogue: qt-def-the-standard-simple-modules-s-i. -/
theorem standardSimple_six_three_weights_finrank :
    (standardSimple 6 ⟨3, by norm_num⟩).weights = {3, 1, -1, -3} ∧
      Module.finrank ℂ (standardSimple 6 ⟨3, by norm_num⟩) = 4 := by
  refine ⟨?_, finrank_standardSimple 6 ⟨3, by norm_num⟩⟩
  rw [standardSimple, weights_ofHighestWeight]
  ext ν
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j <;> norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨3, by norm_num⟩

/-- The one-dimensional module `C^H_{−3}` at `r = 3` (`k = −1`) has the single weight
`kr = −3`, and `K` acts on it by `q^{−3} = e^{−π√−1} = −1 = (−1)^k`. A junk module (zero: no
weight; `K` the identity) fails, and so does the opposite sign convention (weight `+3`).
Catalogue: qt-def-the-one-dimensional-modules-c-h-kr. -/
theorem oneDim_three_neg_one_weights_K :
    (oneDim 3 (-1)).weights = {-3} ∧
      (oneDim 3 (-1)).ρ (Restricted.gen .K) = -1 := by
  refine ⟨?_, ?_⟩
  · rw [oneDim, weights_ofHighestWeight]
    ext ν
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      norm_num
    · rintro rfl
      exact ⟨0, by norm_num⟩
  · have hq : qPow 3 (-3) = -1 := by
      rw [qPow, show (Real.pi : ℂ) * I * (-3) / ((3 : ℕ) : ℂ) = -(Real.pi * I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [oneDim, ofHighestWeight_ρ_gen]
    refine LinearMap.ext fun v => funext fun i => ?_
    fin_cases i
    simp [highestWeightAction, hq]
    rfl

/-- The module `S_2 ⊗ C^H_{−3}` at `r = 3` (`i = 2`, `k = −1`) is three-dimensional with
weights `−1, −3, −5`: its highest weight is `i + kr = 2 − 3 = −1` and its
dimension `i + 1 = 3`, so its weights are `−1 − 2j` for `j = 0, 1, 2`. A junk module (zero: no
weights) fails; so does a shift that forgets `k` (the weights `2, 0, −2` of `S_2`), and a shift
by `+kr` with the opposite sign (weights `5, 3, 1`).
Catalogue: qt-def-the-one-dimensional-modules-c-h-kr. -/
theorem standardSimpleShift_three_two_neg_one_weights_finrank :
    (standardSimpleShift 3 ⟨2, by norm_num⟩ (-1)).weights = {-1, -3, -5} ∧
      Module.finrank ℂ (standardSimpleShift 3 ⟨2, by norm_num⟩ (-1)) = 3 := by
  refine ⟨?_, ?_⟩
  · rw [standardSimpleShift, weights_ofHighestWeight]
    ext ν
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> norm_num
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨2, by norm_num⟩
  · show Module.finrank ℂ (Fin 3 → ℂ) = 3
    simp

/-- At `r = 3` the integer `−3 = (−1) · 3` is a typical colour (it lies in `rℤ`), while the
integer `2` is not (it is an integer and not a multiple of `3`): by the source's
`C̈ = (ℂ ∖ ℤ) ∪ rℤ`. The empty set fails the first half and the whole of `ℂ` the second; the
non-integers alone fail the first half, and so do the multiples of `2r` (`−3 ∉ 6ℤ`).
Catalogue: qt-not-the-set-of-typical-colours-c. -/
theorem typicalColours_three_neg_three_mem_two_not_mem :
    (-3 : ℂ) ∈ typicalColours 3 ∧ (2 : ℂ) ∉ typicalColours 3 := by
  refine ⟨Or.inr ⟨-1, by push_cast; ring⟩, ?_⟩
  rintro (h | ⟨k, hk⟩)
  · exact h ⟨2, by simp⟩
  · have h2 : ((2 : ℤ) : ℂ) = ((k * 3 : ℤ) : ℂ) := by push_cast; exact hk
    have := Int.cast_injective h2
    omega

/-- At `r = 5` the set `H_5 = {−(r − 1), −(r − 3), …, r − 1}` is `{−4, −2, 0, 2, 4}` and it is the set of weights of the typical module `V_0` at
`r = 5` (highest weight `0 + r − 1 = 4`, dimension `5`: weights `4 − 2j`, `j = 0, …, 4`),
as the source's `V_α` has the weights `α + H_r`. The empty set fails; a set centred at `−r`
(`{−5, −3, −1, 1, 3}`) or `r + 1` integers fails both halves.
Catalogue: qt-def-the-simple-projective-highest-weight-modules-v-and-the-set-h. -/
theorem weightSetH_five_eq_weights_typical_five_zero :
    weightSetH 5 = {-4, -2, 0, 2, 4} ∧
      (typical 5 0 (Or.inr ⟨0, by simp⟩)).weights =
        ((↑) : ℤ → ℂ) '' (weightSetH 5 : Set ℤ) := by
  have hH : weightSetH 5 = {-4, -2, 0, 2, 4} := by decide
  refine ⟨hH, ?_⟩
  rw [hH]
  unfold typical
  rw [weights_ofHighestWeight]
  ext ν
  simp only [Set.mem_range, Set.mem_image, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨-2, by norm_num, by norm_num⟩
    · exact ⟨-4, by norm_num, by norm_num⟩
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩

/-- `r' = r/2 = 3` at `r = 6` (twice an odd) and `r' = r = 5` at `r = 5` (odd), by the source's
definition; the power `q^{2r'}` by which `K` acts on `σ = C^H_{2r'}` is then
`q^6 = e^{π√−1} = −1` at `r = 6` and `q^{10} = e^{2π√−1} = 1` at `r = 5` (not proved here). A junk
`r'` (`0`, `1`) fails; so does `r' = r` for every `r` (`q^{12} = 1` at `r = 6`), and
`r' = r/2` for every `r` (`2` at `r = 5`, and `q^4 ≠ 1`).
Catalogue: qt-def-the-invertible-module-and-its-powers-k. -/
theorem rPrime_six_five_qPow_two_mul :
    rPrime 6 = 3 ∧ qPow 6 (2 * (rPrime 6 : ℂ)) = -1 ∧
      rPrime 5 = 5 ∧ qPow 5 (2 * (rPrime 5 : ℂ)) = 1 := by
  have h6 : rPrime 6 = 3 := by unfold rPrime; norm_num
  have h5 : rPrime 5 = 5 := by unfold rPrime; norm_num
  refine ⟨h6, ?_, h5, ?_⟩
  · rw [h6, qPow, show (Real.pi : ℂ) * I * (2 * ((3 : ℕ) : ℂ)) / ((6 : ℕ) : ℂ) = Real.pi * I by
      push_cast; ring, Complex.exp_pi_mul_I]
  · rw [h5, qPow, show (Real.pi : ℂ) * I * (2 * ((5 : ℕ) : ℂ)) / ((5 : ℕ) : ℂ) =
      2 * Real.pi * I by push_cast; ring, Complex.exp_two_pi_mul_I]

/-- The typical module `V_{1/2}` at `r = 2` is two-dimensional with weights `3/2` and `−1/2`:
its highest weight is `α + r − 1 = 1/2 + 1 = 3/2` and its dimension is `r = 2`.
A junk module (zero: no weights; the field `ℂ`: dimension `1`) fails, and so does a module of
highest weight `α` (weights `1/2, −3/2`).
Catalogue: qt-def-the-simple-projective-highest-weight-modules-v-and-the-set-h. -/
theorem typical_two_half_weights_finrank :
    (typical 2 (1 / 2) (half_mem_typicalColours 2)).weights = {3 / 2, -1 / 2} ∧
      Module.finrank ℂ (typical 2 (1 / 2) (half_mem_typicalColours 2)) = 2 := by
  refine ⟨?_, ?_⟩
  · rw [typical, weights_ofHighestWeight]
    ext ν
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> norm_num
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
  · show Module.finrank ℂ (Fin 2 → ℂ) = 2
    simp

/-- The invertible module `σ^{−1} = C^H_{−2r'}` at `r = 6` (`r' = 3`) has the single weight
`−6`, and `K` acts on it by `q^{−6} = e^{−π√−1} = −1` (not proved here). A junk module (zero: no
weight; `K` the identity) fails, and so does `σ^k` read as `C^H_{2kr}` (weight `−12`, on which
`K` acts by `q^{−12} = 1`).
Catalogue: qt-def-the-invertible-module-and-its-powers-k. -/
theorem sigmaPow_six_neg_one_weights_K :
    (sigmaPow 6 (-1)).weights = {-6} ∧
      (sigmaPow 6 (-1)).ρ (Restricted.gen .K) = -1 := by
  have h6 : rPrime 6 = 3 := by unfold rPrime; norm_num
  refine ⟨?_, ?_⟩
  · rw [sigmaPow, weights_ofHighestWeight, h6]
    ext ν
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      norm_num
    · rintro rfl
      exact ⟨0, by norm_num⟩
  · have hq : qPow 6 (-6) = -1 := by
      rw [qPow, show (Real.pi : ℂ) * I * (-6) / ((6 : ℕ) : ℂ) = -(Real.pi * I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [sigmaPow, ofHighestWeight_ρ_gen]
    refine LinearMap.ext fun v => funext fun i => ?_
    fin_cases i
    simp [highestWeightAction, h6]
    norm_num [hq]
    rfl

/-- The normalisation at `r = 3`, `β = 1/2` (a typical colour) is `d(1/2) = 3/2`: 
hand, `d(β) = (−1)² {1}{2}/({β + 2}{β + 1})` with `{x} = 2√−1 sin(πx/3)`, so
`{1} = {2} = √3 √−1`, `{5/2} = √−1` and `{3/2} = 2√−1`, and `d(1/2) = (−3)/(−2) = 3/2`. A junk
value (`0`, `1`) fails; so does the product shifted to `j = 0, 1` (its factor `{0} = 0` gives
`0`), and the inverse ratio (`2/3`).
Catalogue: qt-def-the-normalization-function-d-on-c-c-z-rz. -/
theorem normalization_three_half : normalization 3 (1 / 2) = 3 / 2 := by
  have hb : ∀ x : ℝ, qBracket 3 x = 2 * I * (Real.sin (Real.pi * x / 3) : ℂ) := by
    intro x
    have h1 : (Real.pi : ℂ) * I * (x : ℂ) / ((3 : ℕ) : ℂ) = ((Real.pi * x / 3 : ℝ) : ℂ) * I := by
      push_cast; ring
    have h2 : (Real.pi : ℂ) * I * (-(x : ℂ)) / ((3 : ℕ) : ℂ) =
        ((-(Real.pi * x / 3)) : ℝ) * I := by
      push_cast; ring
    rw [qBracket, qPow, qPow, h1, h2, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have s1 : Real.sin (Real.pi * 1 / 3) = Real.sqrt 3 / 2 := by
    rw [mul_one, Real.sin_pi_div_three]
  have s2 : Real.sin (Real.pi * 2 / 3) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have s3 : Real.sin (Real.pi * (5 / 2) / 3) = 1 / 2 := by
    rw [show Real.pi * (5 / 2) / 3 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_six]
  have s4 : Real.sin (Real.pi * (3 / 2) / 3) = 1 := by
    rw [show Real.pi * (3 / 2) / 3 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have e1 : qBracket 3 ((1 : ℕ) : ℂ) = 2 * I * (Real.sqrt 3 / 2 : ℝ) := by
    rw [show ((1 : ℕ) : ℂ) = ((1 : ℝ) : ℂ) by norm_num, hb, s1]
  have e2 : qBracket 3 ((2 : ℕ) : ℂ) = 2 * I * (Real.sqrt 3 / 2 : ℝ) := by
    rw [show ((2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) by norm_num, hb, s2]
  have e3 : qBracket 3 (1 / 2 + ((3 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) = 2 * I * (1 / 2 : ℝ) := by
    rw [show (1 / 2 + ((3 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) = ((5 / 2 : ℝ) : ℂ) by push_cast; ring, hb,
      s3]
  have e4 : qBracket 3 (1 / 2 + ((3 : ℕ) : ℂ) - ((2 : ℕ) : ℂ)) = 2 * I * (1 : ℝ) := by
    rw [show (1 / 2 + ((3 : ℕ) : ℂ) - ((2 : ℕ) : ℂ)) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, hb,
      s4]
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hI : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
  rw [normalization, hI, Finset.prod_insert (by decide), Finset.prod_singleton, e1, e2, e3, e4]
  push_cast
  field_simp
  linear_combination hs

/-- `E` acts on `v ⊗ w` by `v ⊗ E w + E v ⊗ K w`: the side of the printed `∆(E) = 1 ⊗ E + E ⊗ K`
(CGP p. 38, the coproduct of [12]). The opposite coproduct `E ⊗ 1 + K ⊗ E` gives
`E v ⊗ w + K v ⊗ E w` instead.
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
theorem tensorObj_ρ_E_tmul {r : ℕ} (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{u} r) (v : M) (w : N) :
    (tensorObj Δ M N).ρ (Restricted.gen .E) (v ⊗ₜ w : M ⊗[ℂ] N) =
      v ⊗ₜ N.ρ (Restricted.gen .E) w +
        M.ρ (Restricted.gen .E) v ⊗ₜ N.ρ (Restricted.gen .K) w := by
  show (Module.endTensorEndAlgHom.comp ((Algebra.TensorProduct.map M.ρ N.ρ).comp Δ.comul))
      (Restricted.gen .E) (v ⊗ₜ w) = _
  simp only [AlgHom.comp_apply, Δ.comul_E, map_add, Algebra.TensorProduct.map_tmul, map_one,
    Module.endTensorEndAlgHom_apply, LinearMap.add_apply, AlgebraTensorModule.map_tmul,
    Module.End.one_apply]
  rfl

/-- `F` acts on `v ⊗ w` by `K⁻¹ v ⊗ F w + F v ⊗ w`: the side of the printed
`∆(F) = K^{−1} ⊗ F + F ⊗ 1` (CGP p. 38, the coproduct of [12]). The opposite coproduct
`F ⊗ K⁻¹ + 1 ⊗ F` gives `F v ⊗ K⁻¹ w + v ⊗ F w` instead.
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
theorem tensorObj_ρ_F_tmul {r : ℕ} (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{u} r) (v : M) (w : N) :
    (tensorObj Δ M N).ρ (Restricted.gen .F) (v ⊗ₜ w : M ⊗[ℂ] N) =
      M.ρ (Restricted.gen .Kinv) v ⊗ₜ N.ρ (Restricted.gen .F) w +
        M.ρ (Restricted.gen .F) v ⊗ₜ w := by
  show (Module.endTensorEndAlgHom.comp ((Algebra.TensorProduct.map M.ρ N.ρ).comp Δ.comul))
      (Restricted.gen .F) (v ⊗ₜ w) = _
  simp only [AlgHom.comp_apply, Δ.comul_F, map_add, Algebra.TensorProduct.map_tmul, map_one,
    Module.endTensorEndAlgHom_apply, LinearMap.add_apply, AlgebraTensorModule.map_tmul,
    Module.End.one_apply]
  rfl

/-- The tensor product `tensorObj Δ M N` does not depend on the Hopf structure `Δ`: the
comultiplication, counit and antipode are algebra maps out of a quotient of a free algebra, pinned
by their values on the generators, so any two Hopf structures are equal.
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
theorem tensorObj_congr_hopf {r : ℕ} (Δ Δ' : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{u} r) : tensorObj Δ M N = tensorObj Δ' M N := by
  have ext : ∀ {B : Type} [Semiring B] [Algebra ℂ B]
      {f g : Restricted ℂ (qRootUnit r) r →ₐ[ℂ] B},
      (∀ x, f (Restricted.gen x) = g (Restricted.gen x)) → f = g :=
    fun h => RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext h))
  have hc : Δ.comul = Δ'.comul := ext fun g => by
    cases g <;> simp only [Δ.comul_E, Δ'.comul_E, Δ.comul_F, Δ'.comul_F, Δ.comul_K,
      Δ'.comul_K, Δ.comul_Kinv, Δ'.comul_Kinv, Δ.comul_H, Δ'.comul_H]
  have he : Δ.counit = Δ'.counit := ext fun g => by
    cases g <;> simp only [Δ.counit_E, Δ'.counit_E, Δ.counit_F, Δ'.counit_F, Δ.counit_K,
      Δ'.counit_K, Δ.counit_Kinv, Δ'.counit_Kinv, Δ.counit_H, Δ'.counit_H]
  have hs : Δ.antipode = Δ'.antipode := ext fun g => by
    cases g <;> simp only [Δ.antipode_E, Δ'.antipode_E, Δ.antipode_F, Δ'.antipode_F,
      Δ.antipode_K, Δ'.antipode_K, Δ.antipode_Kinv, Δ'.antipode_Kinv, Δ.antipode_H,
      Δ'.antipode_H]
  have hΔ : Δ = Δ' := by
    cases Δ
    cases Δ'
    simp only [Restricted.HopfStructure.mk.injEq] at *
    exact ⟨hc, he, hs⟩
  rw [hΔ]

/-- At `r = 3`, for the Hopf structure of this file, `E` sends `v₁ ⊗ v₀` in `S_1 ⊗ S_1` to
`q (v₀ ⊗ v₀)`, and `q (v₀ ⊗ v₀) ≠ v₀ ⊗ v₀`. From the printed
`∆(E) = 1 ⊗ E + E ⊗ K` (CGP p. 38): `E v₀ = 0`, `E v₁ = [1][1] v₀ = v₀`, `K v₀ = q v₀`, so
`E (v₁ ⊗ v₀) = v₁ ⊗ E v₀ + E v₁ ⊗ K v₀ = q (v₀ ⊗ v₀)`. The opposite coproduct `E ⊗ 1 + K ⊗ E`
gives `E v₁ ⊗ v₀ + K v₁ ⊗ E v₀ = v₀ ⊗ v₀` and fails the statement; a junk action (`0`) fails it too.
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
theorem tensorObj_E_side_three :
    (tensorObj (RestrictedHopfAtThree.hopfStructure (qRootUnit 3)
        RestrictedHopfAtThree.qRoot_cube_rel) s1Three s1Three).ρ (Restricted.gen .E)
        ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) =
      ((qRootUnit 3 : ℂˣ) : ℂ) •
        ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) ∧
    ((qRootUnit 3 : ℂˣ) : ℂ) •
        ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) ≠
      (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ) := by
  have hc : eCoeff 3 1 1 = 1 := by
    have h := qBracket_one_ne_zero 3
    rw [eCoeff, Nat.cast_one, sub_self, zero_add, ← sq, div_self (pow_ne_zero 2 h)]
  have hE0' : highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .E (Pi.single 0 1) = 0 := by
    funext i; fin_cases i <;> simp [highestWeightAction]
  have hE1' : highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .E (Pi.single 1 1) = Pi.single 0 1 := by
    funext i; fin_cases i <;> simp [highestWeightAction, hc]
  have hK0' : highestWeightAction 3 ((1 : ℕ) : ℂ) 2 .K (Pi.single 0 1) =
      ((qRootUnit 3 : ℂˣ) : ℂ) • (Pi.single 0 1 : Fin 2 → ℂ) := by
    funext i; fin_cases i <;> simp [highestWeightAction, qRootUnit]
  have hE0 : s1Three.ρ (Restricted.gen .E) (Pi.single (0 : Fin 2) (1 : ℂ)) =
      (0 : Fin 2 → ℂ) := by
    rw [s1Three_ρ_gen]; exact hE0'
  have hE1 : s1Three.ρ (Restricted.gen .E) (Pi.single (1 : Fin 2) (1 : ℂ)) =
      (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) := by
    rw [s1Three_ρ_gen]; exact hE1'
  have hK0 : s1Three.ρ (Restricted.gen .K) (Pi.single (0 : Fin 2) (1 : ℂ)) =
      ((qRootUnit 3 : ℂˣ) : ℂ) • (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) := by
    rw [s1Three_ρ_gen]; exact hK0'
  have ht : (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ) ≠ 0 := by
    have h0 := ((Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2))).ne_zero (0, 0)
    rwa [Module.Basis.tensorProduct_apply, Pi.basisFun_apply] at h0
  have e : (Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (0 : Fin 2 → ℂ) +
      (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (((qRootUnit 3 : ℂˣ) : ℂ) • (Pi.single 0 1 : Fin 2 → ℂ)) =
      ((qRootUnit 3 : ℂˣ) : ℂ) •
        ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) := by
    rw [tmul_zero, zero_add, tmul_smul]
  refine ⟨?_, fun h => ?_⟩
  · have h := tensorObj_ρ_E_tmul (RestrictedHopfAtThree.hopfStructure (qRootUnit 3)
      RestrictedHopfAtThree.qRoot_cube_rel) s1Three s1Three (Pi.single (1 : Fin 2) (1 : ℂ))
      (Pi.single (0 : Fin 2) (1 : ℂ))
    rw [hE0, hE1, hK0] at h
    exact h.trans e
  · have hq : ((qRootUnit 3 : ℂˣ) : ℂ) = 1 :=
      smul_left_injective ℂ ht (h.trans (one_smul ℂ _).symm)
    have hre := congrArg Complex.re hq
    rw [qRootUnit_three_val] at hre
    norm_num at hre

end QuantumSl2

/-! ### The symbols `q^x`, `{x}`, `q` and `r'`: first properties -/

namespace QuantumSl2

/-- The power is additive in the exponent: `q^(x+y) = q^x q^y`. -/
theorem qPow_add (r : ℕ) (x y : ℂ) : qPow r (x + y) = qPow r x * qPow r y := by
  rw [qPow, qPow, qPow, ← exp_add]
  congr 1
  ring

/-- The power never vanishes. -/
theorem qPow_ne_zero (r : ℕ) (x : ℂ) : qPow r x ≠ 0 := exp_ne_zero _

/-- `q^(−x)` is the inverse of `q^x`. -/
theorem qPow_neg (r : ℕ) (x : ℂ) : qPow r (-x) = (qPow r x)⁻¹ := by
  rw [qPow, qPow, ← exp_neg]
  congr 1
  ring

/-- On integers the chosen branch is the ordinary power of the unit `q`. -/
theorem qPow_intCast (r : ℕ) (k : ℤ) : qPow r k = (((qRootUnit r) ^ k : ℂˣ) : ℂ) := by
  rw [Units.val_zpow_eq_zpow_val, qRootUnit, Units.val_mk0, qPow, qPow, ← exp_int_mul]
  congr 1
  ring

/-- The branch at a non-integer: at `r = 2`, `q^(1/2) = e^{π√−1/4} = (√2/2)(1 + √−1)`, the square
root of `q = √−1` in the first quadrant (the other square root is not taken). -/
theorem qPow_two_half : qPow 2 (1 / 2) = (Real.sqrt 2 / 2 : ℂ) * (1 + I) := by
  rw [qPow, show (Real.pi : ℂ) * I * (1 / 2) / ((2 : ℕ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

/-- `q^x` has period `2r` in `x` (and `q^(x+r) = −q^x`). -/
theorem qPow_add_self (r : ℕ) (hr : r ≠ 0) (x : ℂ) : qPow r (x + r) = -qPow r x := by
  rw [qPow_add, show qPow r (r : ℂ) = -1 by
    rw [qPow, mul_div_assoc, div_self (Nat.cast_ne_zero.mpr hr), mul_one, exp_pi_mul_I], mul_neg_one]

/-- The bracket is odd: `{−x} = −{x}`. -/
theorem qBracket_neg (r : ℕ) (x : ℂ) : qBracket r (-x) = -qBracket r x := by
  rw [qBracket, qBracket, neg_neg, neg_sub]

/-- The bracket in trigonometric form: `{x} = 2√−1 sin(πx/r)`. -/
theorem qBracket_eq_sin (r : ℕ) (x : ℂ) :
    qBracket r x = 2 * I * Complex.sin (Real.pi * x / r) := by
  rw [qBracket, qPow, qPow, Complex.sin,
    show (Real.pi : ℂ) * I * x / r = Real.pi * x / r * I by ring,
    show (Real.pi : ℂ) * I * (-x) / r = -(Real.pi * x / r) * I by ring]
  linear_combination (exp (Real.pi * x / r * I) - exp (-(Real.pi * x / r) * I)) * I_mul_I

/-- For `r ≠ 0` the bracket vanishes exactly on `rℤ` (so `{x} ≠ 0` off the integers, and the
denominators `{β + r − j}` of the normalisation `d` do not vanish for `β ∈ (ℂ ∖ ℤ) ∪ rℤ`). -/
theorem qBracket_eq_zero_iff {r : ℕ} (hr : r ≠ 0) (x : ℂ) :
    qBracket r x = 0 ↔ ∃ k : ℤ, x = k * r := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [qBracket, sub_eq_zero, qPow, qPow, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    field_simp at hk
    linear_combination hk / 2
  · rintro ⟨k, rfl⟩
    exact ⟨k, by field_simp; ring⟩

/-- In particular `{kr} = 0` for every integer `k`, whatever `r`. -/
theorem qBracket_int_mul_self (r : ℕ) (k : ℤ) : qBracket r (k * r) = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [qBracket, qPow]
  · exact (qBracket_eq_zero_iff hr.ne' _).mpr ⟨k, rfl⟩

/-- `{1} ≠ 0` for every `r ≥ 2`, and `{x}` at a half-integer: at `r = 2`, `{1/2} = √2 √−1`. -/
theorem qBracket_two_half : qBracket 2 (1 / 2) = (Real.sqrt 2 : ℂ) * I := by
  rw [qBracket_eq_sin, show (Real.pi : ℂ) * (1 / 2) / ((2 : ℕ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by
    push_cast; ring, ← Complex.ofReal_sin, Real.sin_pi_div_four]
  push_cast
  ring

/-- The unit `q` has the source's value `e^{π√−1/r}`. -/
theorem qRootUnit_val_eq_exp (r : ℕ) : ((qRootUnit r : ℂˣ) : ℂ) = exp (Real.pi * I / r) := by
  rw [qRootUnit, Units.val_mk0, qPow, mul_one]

/-- `q^r = −1` for `r ≠ 0`. -/
theorem qRootUnit_pow_self (r : ℕ) (hr : r ≠ 0) : ((qRootUnit r : ℂˣ) : ℂ) ^ r = -1 := by
  rw [qRootUnit_val_eq_exp, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr),
    exp_pi_mul_I]

/-- At `r = 3`, `q` is a primitive sixth root of unity (a primitive `2r`-th root in general). -/
theorem isPrimitiveRoot_qRootUnit_three : IsPrimitiveRoot ((qRootUnit 3 : ℂˣ) : ℂ) 6 :=
  isPrimitiveRoot_qRootUnit (r := 3) (by norm_num)

/-- `r' = r` for odd `r`, `r' = r/2` for even `r`. -/
theorem rPrime_odd_even (m : ℕ) : rPrime (2 * m + 1) = 2 * m + 1 ∧ rPrime (2 * m) = m := by
  constructor
  · rw [rPrime, if_pos (by omega)]
  · rw [rPrime, if_neg (by omega)]
    omega

/-- `r'` is the generator of the integers `m` with `2m ∈ rℤ`: `r ∣ 2m ↔ r' ∣ m`. So `σ^k` has weight
`2kr' ∈ rℤ`, and `r'` is the least positive `m` such that `C^H_{2m}` is defined. -/
theorem dvd_two_mul_iff_rPrime_dvd (r m : ℕ) : r ∣ 2 * m ↔ rPrime r ∣ m := by
  rcases Nat.even_or_odd' r with ⟨s, rfl | rfl⟩
  · rw [(rPrime_odd_even s).2]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · exact Nat.mul_dvd_mul_iff_left (by norm_num)
  · rw [(rPrime_odd_even s).1]
    exact Nat.Coprime.dvd_mul_left (by simp)

/-- A weight module has only finitely many weights: it is finite-dimensional, so `H` has finitely
many eigenvalues. -/
theorem finite_weights {r : ℕ} (M : WeightModule.{u} r) : M.weights.Finite :=
  Module.End.finite_hasEigenvalue _

/-- On a weight module with a single weight `μ` the generator `H` is the scalar `μ`: a nilpotent
Jordan block for `H` (single weight `0`, `H ≠ 0`) is excluded by diagonalisability. -/
theorem H_apply_of_weights_eq_singleton {r : ℕ} (M : WeightModule.{u} r) (μ : ℂ)
    (h : M.weights = {μ}) (v : M) : M.ρ (Restricted.gen .H) v = μ • v := by
  have hbot : ∀ ν : ℂ, ν ≠ μ → (M.ρ (Restricted.gen .H)).eigenspace ν = ⊥ := by
    intro ν hν
    by_contra hne
    have hmem : ν ∈ M.weights := hne
    rw [h] at hmem
    exact hν hmem
  have hle : ⨆ ν : ℂ, (M.ρ (Restricted.gen .H)).eigenspace ν ≤
      (M.ρ (Restricted.gen .H)).eigenspace μ := by
    refine iSup_le fun ν => ?_
    rcases eq_or_ne ν μ with rfl | hν
    · exact le_rfl
    · rw [hbot ν hν]
      exact bot_le
  have hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ :=
    hle (M.iSup_eigenspace ▸ Submodule.mem_top)
  exact Module.End.mem_eigenspace_iff.mp hv

/-- On a weight module with a single weight `μ` the generator `K` is the scalar `q^μ`: with
`H = 0` the scalar `K = −1`, which satisfies `K² = q^{2H}` and the relations of the algebra, is
excluded. -/
theorem K_apply_of_weights_eq_singleton {r : ℕ} (M : WeightModule.{u} r) (μ : ℂ)
    (h : M.weights = {μ}) (v : M) : M.ρ (Restricted.gen .K) v = qPow r μ • v :=
  M.k_eq_qPow μ v (Module.End.mem_eigenspace_iff.mpr (H_apply_of_weights_eq_singleton M μ h v))

end QuantumSl2

namespace QuantumSl2

open WeightModule

/-- `S_i ⊗ ℂ^H_{kr}`: for every Hopf structure on the restricted algebra, the shifted simple
module is isomorphic to the tensor product of the simple module `S_i` with the one-dimensional
module `ℂ^H_{kr}`. -/
theorem standardSimpleShift_iso_tensorObj_oneDim (r : ℕ) [r.AtLeastTwo]
    (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r) (i : Fin r) (k : ℤ) :
    Nonempty (standardSimpleShift r i k ≅ tensorObj Δ (standardSimple r i) (oneDim r k)) :=
  nonempty_iso_standardSimpleShift_tensorObj r Δ i k

/-- At `r = 3`, where a Hopf structure exists, every shifted simple module is such a tensor
product for some Hopf structure. -/
theorem standardSimpleShift_three_iso_tensorObj_oneDim (i : Fin 3) (k : ℤ) :
    ∃ Δ : Restricted.HopfStructure ℂ (qRootUnit 3) 3,
      Nonempty (standardSimpleShift 3 i k ≅ tensorObj Δ (standardSimple 3 i) (oneDim 3 k)) :=
  RestrictedHopfAtThree.nonempty_hopfStructure_three.elim fun Δ =>
    ⟨Δ, nonempty_iso_standardSimpleShift_tensorObj 3 Δ i k⟩

/-- The shifted simple module is simple: a subspace stable under the algebra is `⊥` or `⊤`. -/
theorem standardSimpleShift_stable_subspace (r : ℕ) [r.AtLeastTwo] (i : Fin r) (k : ℤ)
    (W : Submodule ℂ (standardSimpleShift r i k))
    (hW : ∀ a, ∀ w ∈ W, (standardSimpleShift r i k).ρ a w ∈ W) : W = ⊥ ∨ W = ⊤ :=
  standardSimpleShift_invariant_eq_bot_or_eq_top r i k W hW

/-- Schur-type consequences: a morphism out of a shifted simple module is zero or injective,
and a morphism into one is zero or surjective. -/
theorem standardSimpleShift_hom_zero_or_injective_and_surjective (r : ℕ) [r.AtLeastTwo]
    (i : Fin r) (k : ℤ) {N : WeightModule.{0} r} :
    (∀ f : standardSimpleShift r i k ⟶ N, f = 0 ∨ Function.Injective f.toLinearMap) ∧
      ∀ f : N ⟶ standardSimpleShift r i k, f = 0 ∨ Function.Surjective f.toLinearMap :=
  ⟨standardSimpleShift_hom_eq_zero_or_injective r i k,
    hom_standardSimpleShift_eq_zero_or_surjective r i k⟩

end QuantumSl2

/-! ### The normalisation `d`: closed form, values on `rℤ`, and the map `C̈ → ℂ*` -/

namespace QuantumSl2

/-- The closed form of the source: at a non-integer `β`, where `{rβ} ≠ 0`, the product is
`d(β) = (−1)^{r−1} r {β} / {rβ}`. -/
theorem normalization_eq_closed_form (r : ℕ) (hr : r ≠ 0) (β : ℂ)
    (hβ : β ∉ Set.range ((↑) : ℤ → ℂ)) :
    normalization r β = (-1) ^ (r - 1) * (r * qBracket r β / qBracket r (r * β)) :=
  Normalization.eq_of_not_int r hr β hβ

/-- The closed form in trigonometric terms: `d(β) = (−1)^{r−1} r sin(πβ/r) / sin(πβ)` at a
non-integer `β`. -/
theorem normalization_eq_sin_div_sin (r : ℕ) (hr : r ≠ 0) (β : ℂ)
    (hβ : β ∉ Set.range ((↑) : ℤ → ℂ)) :
    normalization r β =
      (-1) ^ (r - 1) * (r * Complex.sin (Real.pi * β / r) / Complex.sin (Real.pi * β)) := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [normalization_eq_closed_form r hr β hβ, qBracket_eq_sin, qBracket_eq_sin,
    show (Real.pi : ℂ) * (r * β) / r = Real.pi * β by field_simp,
    show (r : ℂ) * (2 * I * Complex.sin (Real.pi * β / r)) =
      2 * I * (r * Complex.sin (Real.pi * β / r)) by ring,
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero I_ne_zero)]

/-- The denominator `{rβ}` of the closed form vanishes exactly at the integers. On `rℤ` the
numerator `{β}` vanishes too (`qBracket_int_mul_self`), the closed form reads `0/0`, and `d` is
the product alone. -/
theorem qBracket_nat_mul_eq_zero_iff (r : ℕ) (hr : r ≠ 0) (β : ℂ) :
    qBracket r (r * β) = 0 ↔ β ∈ Set.range ((↑) : ℤ → ℂ) :=
  Normalization.qBracket_natCast_mul_eq_zero_iff r hr β

/-- On `rℤ` the product is a sign: `d(kr) = ((−1)^{r−1})^{k+1}`. -/
theorem normalization_int_mul_self (r : ℕ) (hr : r ≠ 0) (k : ℤ) :
    normalization r (k * r) = ((-1 : ℂ) ^ (r - 1)) ^ (k + 1) :=
  Normalization.intCast_mul_self r hr k

/-- `d(0) = (−1)^{r−1}` for every `r ≠ 0`. -/
theorem normalization_zero (r : ℕ) (hr : r ≠ 0) : normalization r 0 = (-1) ^ (r - 1) := by
  simpa using normalization_int_mul_self r hr 0

/-- `d` does not vanish on `C̈ = (ℂ ∖ ℤ) ∪ rℤ`. At the other complex numbers, the integers that
are not multiples of `r`, a denominator `{β + r − j}` is zero and the product, read with
`x / 0 = 0`, takes the value `0`: a value of this library outside the domain of the source. -/
theorem normalization_ne_zero_iff (r : ℕ) (hr : r ≠ 0) (β : ℂ) :
    normalization r β ≠ 0 ↔ β ∈ typicalColours r :=
  Normalization.ne_zero_iff r hr β

/-- The map `d : C̈ → ℂ*` of the source: exactly one map from `C̈` to the non-zero complex numbers
has the values of the product. -/
theorem existsUnique_units_eq_normalization (r : ℕ) (hr : r ≠ 0) :
    ∃! d : typicalColours r → ℂˣ, ∀ β : typicalColours r, (d β : ℂ) = normalization r β :=
  ⟨fun β => Units.mk0 (normalization r β) ((normalization_ne_zero_iff r hr β).mpr β.2),
    fun _ => rfl, fun _ hd => funext fun β => Units.ext (hd β)⟩

/-- A value at a half-integer: at `r = 2`, `d(1/2) = −{1}/{3/2} = −2 sin(π/4)/sin(π/2) = −√2`. -/
theorem normalization_two_half : normalization 2 (1 / 2) = -(Real.sqrt 2 : ℂ) := by
  have hβ : (1 / 2 : ℂ) ∉ Set.range ((↑) : ℤ → ℂ) := by
    rintro ⟨n, hn⟩
    have h2 : ((2 * n : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; rw [hn]; norm_num
    have := Int.cast_injective h2
    omega
  rw [normalization_eq_sin_div_sin 2 (by norm_num) _ hβ,
    show (Real.pi : ℂ) * (1 / 2) / ((2 : ℕ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
    show (Real.pi : ℂ) * (1 / 2) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.sin_pi_div_four, Real.sin_pi_div_two]
  push_cast
  ring

end QuantumSl2

/-! ### The typical modules are simple -/

namespace QuantumSl2

open WeightModule

/-- The module `V_α` is simple for every typical colour `α ∈ C̈ = (ℂ ∖ ℤ) ∪ rℤ`: a subspace stable
under the action of the algebra is `⊥` or `⊤`. The coefficients of `E` on `V_α` are
`{m}{α + r − m}/{1}²`, `1 ≤ m < r`, and `{α + r − m} ≠ 0` is what `α ∈ C̈` says. -/
theorem typical_stable_subspace (r : ℕ) [r.AtLeastTwo] (α : ℂ) (hα : α ∈ typicalColours r)
    (W : Submodule ℂ (typical r α hα)) (hW : ∀ a, ∀ w ∈ W, (typical r α hα).ρ a w ∈ W) :
    W = ⊥ ∨ W = ⊤ :=
  Normalization.typical_invariant_eq_bot_or_eq_top r α hα W hW

/-- The hypothesis `α ∈ C̈` is needed for simplicity: the formula of `typical` at the atypical
colour `α = −1`, `r = 3`, gives the module `M(1)`, in which the kernel of the map onto `S_1` is
stable under the algebra and is neither `⊥` nor `⊤`. -/
theorem exists_stable_subspace_hwOneThree :
    ∃ W : Submodule ℂ hwOneThree, (∀ a, ∀ w ∈ W, hwOneThree.ρ a w ∈ W) ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
  refine ⟨LinearMap.ker quotS1Three.toLinearMap, fun a w hw => ?_, fun hbot => ?_, fun htop => ?_⟩
  · have h := LinearMap.congr_fun (quotS1Three.comm a) w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp hw, map_zero] at h
    exact LinearMap.mem_ker.mpr h
  · have hinj : Function.Injective quotS1Three.toLinearMap := LinearMap.ker_eq_bot.mp hbot
    have h2 := congr_fun (hinj (quotS1Three_v₂.trans (map_zero quotS1Three.toLinearMap).symm)) 2
    change (Pi.single 2 1 : Fin 3 → ℂ) 2 = (0 : Fin 3 → ℂ) 2 at h2
    simp at h2
  · have h0 := LinearMap.congr_fun (LinearMap.ker_eq_top.mp htop) (Pi.single 0 1 : Fin 3 → ℂ)
    have h1 := congr_fun h0 0
    change (Pi.single 0 1 : Fin 3 → ℂ) (Fin.castSucc 0) = 0 at h1
    simp at h1

end QuantumSl2

/-! ### The shift of the trivial module -/

namespace QuantumSl2

open WeightModule

/-- The source's identity `S_0 ⊗ C^H_{kr} = C^H_{kr}`, as an equality of the explicit models: the
shift by `k` of the trivial module `S_0` is the one-dimensional module `C^H_{kr}`. -/
theorem standardSimpleShift_zero_eq_oneDim (r : ℕ) [r.AtLeastTwo] (k : ℤ) :
    standardSimpleShift r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ k = oneDim r k := by
  unfold standardSimpleShift oneDim
  congr 1
  simp only [Nat.cast_zero, zero_add]

end QuantumSl2

/-! ### The tensor product of morphisms -/

namespace QuantumSl2

open WeightModule CategoryTheory

/-- On a pure tensor the tensor product of two morphisms is `(f ⊗ g)(v ⊗ w) = f v ⊗ g w`. -/
theorem tensorHom_tmul {r : ℕ} (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    {M M' N N' : WeightModule.{u} r} (f : M ⟶ M') (g : N ⟶ N') (v : M) (w : N) :
    (tensorHom Δ f g).toLinearMap (v ⊗ₜ w : M ⊗[ℂ] N) = f.toLinearMap v ⊗ₜ g.toLinearMap w :=
  rfl

/-- The interchange law: `(f ≫ f') ⊗ (g ≫ g') = (f ⊗ g) ≫ (f' ⊗ g')`. -/
theorem tensorHom_comp {r : ℕ} (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    {M M' M'' N N' N'' : WeightModule.{u} r} (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N')
    (g' : N' ⟶ N'') :
    tensorHom Δ (f ≫ f') (g ≫ g') = tensorHom Δ f g ≫ tensorHom Δ f' g' :=
  Hom.ext (TensorProduct.map_comp _ _ _ _)

/-- The tensor product of morphisms is additive in each argument. -/
theorem tensorHom_add {r : ℕ} (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    {M M' N N' : WeightModule.{u} r} (f f' : M ⟶ M') (g g' : N ⟶ N') :
    tensorHom Δ (f + f') g = tensorHom Δ f g + tensorHom Δ f' g ∧
      tensorHom Δ f (g + g') = tensorHom Δ f g + tensorHom Δ f g' :=
  ⟨Hom.ext (TensorProduct.map_add_left _ _ _), Hom.ext (TensorProduct.map_add_right _ _ _)⟩

end QuantumSl2

/-! ### Unit and associativity of the tensor product -/

namespace QuantumSl2

open WeightModule CategoryTheory

/-- The tensor product of weight modules is associative up to isomorphism, for every Hopf
structure: `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)`, by the associator of vector spaces. -/
theorem tensorObj_assoc_iso {r : ℕ} (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N P : WeightModule.{u} r) :
    Nonempty (tensorObj Δ (tensorObj Δ M N) P ≅ tensorObj Δ M (tensorObj Δ N P)) :=
  nonempty_iso_tensorObj_assoc Δ M N P

/-- The one-dimensional module `C^H_0` is a two-sided unit for the tensor product of weight
modules, up to isomorphism: `M ≅ M ⊗ C^H_0` and `M ≅ C^H_0 ⊗ M`, for every Hopf structure. -/
theorem tensorObj_oneDim_zero_iso (r : ℕ) [r.AtLeastTwo]
    (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r) (M : WeightModule.{0} r) :
    Nonempty (M ≅ tensorObj Δ M (oneDim r 0)) ∧ Nonempty (M ≅ tensorObj Δ (oneDim r 0) M) :=
  ⟨nonempty_iso_tensorObj_oneDim_zero r Δ M, nonempty_iso_oneDim_zero_tensorObj r Δ M⟩

end QuantumSl2

/-! ### Periodicity of the typical modules -/

namespace QuantumSl2

open WeightModule CategoryTheory

/-- The typical colours are stable under the shifts by `2 k r'`. -/
theorem add_two_mul_rPrime_mem_typicalColours (r : ℕ) {α : ℂ} (hα : α ∈ typicalColours r)
    (k : ℤ) : α + 2 * k * rPrime r ∈ typicalColours r := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, 2 * (k : ℂ) * rPrime r = m * r := by
    obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' r
    · exact ⟨k, by rw [(rPrime_odd_even s).2]; push_cast; ring⟩
    · exact ⟨2 * k, by rw [(rPrime_odd_even s).1]; push_cast; ring⟩
  rw [hm]
  rcases hα with hα | ⟨l, rfl⟩
  · refine Or.inl fun ⟨n, hn⟩ => hα ⟨n - m * r, ?_⟩
    push_cast
    rw [hn]
    ring
  · exact Or.inr ⟨l + m, by push_cast; ring⟩

/-- The source's periodicity `V_{α + 2 k r'} = V_α ⊗ σ^k`, for every typical colour `α`, every
integer `k` and every Hopf structure: the typical module of colour `α + 2 k r'` is isomorphic to
the tensor product of the typical module of colour `α` with the `k`-th power of `σ`. -/
theorem typical_add_iso_tensorObj_sigmaPow (r : ℕ) [r.AtLeastTwo]
    (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r) (α : ℂ) (hα : α ∈ typicalColours r)
    (k : ℤ) :
    Nonempty (typical r (α + 2 * k * rPrime r) (add_two_mul_rPrime_mem_typicalColours r hα k) ≅
      tensorObj Δ (typical r α hα) (sigmaPow r k)) := by
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr
  · have hk : 2 * (k : ℂ) * rPrime r = k * r := by
      have e : ((r / 2 : ℕ) : ℂ) * 2 = r := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hr)
      rw [rPrime, if_neg (by omega)]
      linear_combination (k : ℂ) * e
    have hT : typical r (α + 2 * k * rPrime r) (add_two_mul_rPrime_mem_typicalColours r hα k) =
        ofHighestWeight r (α + r - 1 + k * r) r le_rfl ⟨1, Or.inl (by push_cast; ring)⟩ := by
      unfold typical
      congr 1
      rw [hk]
      ring
    rw [hT, sigmaPow_eq_oneDim_of_even r hr k]
    exact nonempty_iso_ofHighestWeight_add_tensorObj_oneDim r Δ (α + r - 1) r le_rfl k _ _
  · have hk : 2 * (k : ℂ) * rPrime r = ((2 * k : ℤ) : ℂ) * r := by
      rw [rPrime, if_pos hr]
      push_cast
      ring
    have hT : typical r (α + 2 * k * rPrime r) (add_two_mul_rPrime_mem_typicalColours r hα k) =
        ofHighestWeight r (α + r - 1 + ((2 * k : ℤ) : ℂ) * r) r le_rfl
          ⟨1, Or.inl (by push_cast; ring)⟩ := by
      unfold typical
      congr 1
      rw [hk]
      ring
    rw [hT, sigmaPow_eq_oneDim_of_odd r hr k]
    exact nonempty_iso_ofHighestWeight_add_tensorObj_oneDim r Δ (α + r - 1) r le_rfl (2 * k) _ _

end QuantumSl2

/-! ### The tensor product at every `r` -/

namespace QuantumSl2

open WeightModule CategoryTheory

/-- For every `r ≥ 2` the restricted unrolled quantum group has a Hopf structure, the one of
`QuantumSl2.Restricted.hopfStructureExpPi`: the tensor product of weight modules is defined at
every `r`, not only at `r = 3`. -/
theorem nonempty_hopfStructure_qRootUnit (r : ℕ) [r.AtLeastTwo] :
    Nonempty (Restricted.HopfStructure ℂ (qRootUnit r) r) :=
  ⟨Restricted.hopfStructureExpPi r Nat.AtLeastTwo.prop⟩

/-- For every `r ≥ 2` there is a Hopf structure for which `S_i ⊗ C^H_{kr}` is the shifted simple
module, `V_{α + 2 k r'} ≅ V_α ⊗ σ^k` for every typical colour, and `C^H_0` is a unit of the tensor
product: the statements proved above for every Hopf structure hold for an actual one. -/
theorem exists_hopfStructure_tensorObj_iso (r : ℕ) [r.AtLeastTwo] :
    ∃ Δ : Restricted.HopfStructure ℂ (qRootUnit r) r,
      (∀ (i : Fin r) (k : ℤ),
        Nonempty (standardSimpleShift r i k ≅ tensorObj Δ (standardSimple r i) (oneDim r k))) ∧
      (∀ (α : ℂ) (hα : α ∈ typicalColours r) (k : ℤ),
        Nonempty (typical r (α + 2 * k * rPrime r)
            (add_two_mul_rPrime_mem_typicalColours r hα k) ≅
          tensorObj Δ (typical r α hα) (sigmaPow r k))) ∧
      ∀ M : WeightModule.{0} r, Nonempty (M ≅ tensorObj Δ M (oneDim r 0)) :=
  (nonempty_hopfStructure_qRootUnit r).elim fun Δ =>
    ⟨Δ, fun i k => nonempty_iso_standardSimpleShift_tensorObj r Δ i k,
      fun α hα k => typical_add_iso_tensorObj_sigmaPow r Δ α hα k,
      fun M => nonempty_iso_tensorObj_oneDim_zero r Δ M⟩

end QuantumSl2

/-! ### The zero module at every `r` -/

namespace QuantumSl2

open WeightModule CategoryTheory

/-- The zero module at every `r`, also `r = 0` and `r = 1`: the one-point space, on which every
element of the algebra acts by the only endomorphism. -/
noncomputable def pointModule (r : ℕ) : WeightModule.{0} r where
  carrier := PUnit
  ρ := RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ fun _ => (0 : Module.End ℂ PUnit), fun _ _ _ => Subsingleton.elim _ _⟩
  iSup_eigenspace := Subsingleton.elim _ _
  k_eq_qPow := fun _ _ _ => Subsingleton.elim _ _

/-- Every graded piece `C_α` is inhabited, at every `r`: the zero module, which has no weight,
lies in all of them. -/
theorem nonempty_component (r : ℕ) (α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    Nonempty (Component.{0} r α) := by
  refine ⟨⟨pointModule r, fun μ hμ => ?_⟩⟩
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
  exact (hv.2 (Subsingleton.elim (α := PUnit) v 0)).elim


/-! ### Agreement with the matrices of `QuantumGroup.UnrolledSl2` -/

open QuantumGroup

/-- `ofHighestWeight r μ n` and `highestWeightRep r n μ`, one over the restricted quotient and the
other over the unrolled quantum group, are the same five operators on `Fin n → ℂ`, at the same
parameter `q`. -/
theorem ofHighestWeight_eq_highestWeightRep (r : ℕ) [r.AtLeastTwo] (μ : ℂ) (n : ℕ) (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r)
    (h' : UnrolledSl2.hwCoeff r μ n = 0) :
    let M := ofHighestWeight r μ n hn h
    let N := UnrolledSl2.highestWeightRep r n μ h'
    qRootUnit r = UnrolledSl2.rootQ r ∧
      M.ρ (Restricted.gen .E) = N.ρ UnrolledSl2.E ∧
      M.ρ (Restricted.gen .F) = N.ρ UnrolledSl2.F ∧
      M.ρ (Restricted.gen .K) = N.ρ UnrolledSl2.K ∧
      M.ρ (Restricted.gen .Kinv) = N.ρ UnrolledSl2.Kinv ∧
      M.ρ (Restricted.gen .H) = N.ρ UnrolledSl2.H := by
  intro M N
  simp only [M, N]
  rw [ofHighestWeight_ρ_gen, ofHighestWeight_ρ_gen, ofHighestWeight_ρ_gen, ofHighestWeight_ρ_gen,
    ofHighestWeight_ρ_gen, UnrolledSl2.highestWeightRep_E, UnrolledSl2.highestWeightRep_F,
    UnrolledSl2.highestWeightRep_K, UnrolledSl2.highestWeightRep_Kinv,
    UnrolledSl2.highestWeightRep_H]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> refine LinearMap.ext fun v => funext fun i => ?_ <;>
    rw [Matrix.toLin'_apply]
  · simp only [Matrix.mulVec, dotProduct, UnrolledSl2.hwE, Matrix.of_apply, ite_mul, zero_mul,
      Fin.sum_ite_val_eq]
    refine dite_congr rfl (fun hi => ?_) fun _ => rfl
    congr 1
    simp only [eCoeff, UnrolledSl2.hwCoeff, qBracket, CGP.qBrace, qPow, CGP.qPow]
    push_cast
    ring_nf
  · simp only [Matrix.mulVec, dotProduct, UnrolledSl2.hwF, Matrix.of_apply, ite_mul, zero_mul,
      one_mul]
    show (if h : (i : ℕ) = 0 then (0 : ℂ) else v ⟨i - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩) = _
    by_cases hi : (i : ℕ) = 0
    · rw [dif_pos hi, Finset.sum_eq_zero fun j _ => if_neg (by omega)]
    · rw [dif_neg hi, Finset.sum_congr rfl fun (j : Fin n) _ =>
        if_congr (show (i : ℕ) = j + 1 ↔ (j : ℕ) = (i : ℕ) - 1 by omega) rfl rfl,
        Fin.sum_ite_val_eq, dif_pos ((Nat.sub_le _ _).trans_lt i.isLt)]
  · rw [UnrolledSl2.hwK, Matrix.mulVec_diagonal]; rfl
  · rw [UnrolledSl2.hwKinv, Matrix.mulVec_diagonal]; rfl
  · rw [UnrolledSl2.hwH, Matrix.mulVec_diagonal]; rfl

/-- `oneDim r k` and `oneDimModule r k` are both `ℂ^H_{kr}`: the same five operators on the same
line. -/
theorem oneDim_eq_oneDimModule (r : ℕ) [r.AtLeastTwo] (k : ℤ) :
    let N := (UnrolledSl2.oneDimModule r k).obj
    (oneDim r k).ρ (Restricted.gen .E) = N.ρ UnrolledSl2.E ∧
      (oneDim r k).ρ (Restricted.gen .F) = N.ρ UnrolledSl2.F ∧
      (oneDim r k).ρ (Restricted.gen .K) = N.ρ UnrolledSl2.K ∧
      (oneDim r k).ρ (Restricted.gen .Kinv) = N.ρ UnrolledSl2.Kinv ∧
      (oneDim r k).ρ (Restricted.gen .H) = N.ρ UnrolledSl2.H :=
  (ofHighestWeight_eq_highestWeightRep r (k * r) 1 (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r))
    ⟨k, Or.inr (by push_cast; ring)⟩
    (UnrolledSl2.hwCoeff_intCast_mul_one (NeZero.ne r) k)).2

end QuantumSl2

namespace QuantumSl2

/-- Uniqueness of the coproduct on the tensor product: at every `r ≥ 2` the tensor product of
weight modules for any Hopf structure is the one for `Restricted.hopfStructureExpPi r`. -/
theorem tensorObj_eq_hopfStructureExpPi {r : ℕ} (hr : 2 ≤ r)
    (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{u} r) :
    WeightModule.tensorObj Δ M N =
      WeightModule.tensorObj (Restricted.hopfStructureExpPi r hr) M N :=
  tensorObj_congr_hopf Δ _ M N

end QuantumSl2
