/-
Tests for admissible families of interactions.
-/
import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Canon.Published.QuantumLattice.AdmissibleFamily
import Canon.Quantum.Lattice.PlanarPath
import Canon.StandardForms.SpectralFlow
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for admissible families of interactions

* The segment between two bounded interactions of finite range is admissible. That of the Ising
  chain from the transverse field to the coupling of neighbours has range `1` and bound `1`, and
  neither number can be made smaller.
* A field of changing strength `f` is admissible exactly for a continuously differentiable `f` with
  `|f|` and `|f'|` below the bound.
* Interactions without finite range, above the bound, or not self-adjoint are not admissible.
* The norms `‖Φ‖_F` and `‖∂Φ‖_F` of an admissible family on a cubic lattice are finite.
* The gapped paths of interactions on the square lattice are admissible.
-/

namespace Published.QuantumLattice

open Quantum.Lattice Set

namespace AdmissibleFamilySanity

section General

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- A real multiple of a self-adjoint operator is self-adjoint. -/
theorem isSelfAdjoint_smul {X : Finset V} {a : VolumeOp d X} (h : IsSelfAdjoint a) (r : ℝ) :
    IsSelfAdjoint (r • a) := by
  rw [← Complex.coe_smul r a]
  exact IsSelfAdjoint.smul (R := ℂ) (A := VolumeOp d X) (Complex.conj_ofReal r) h

/-- The derivative of a path on a line of operators. -/
theorem derivWithin_line {f : ℝ → ℝ} {c s : ℝ} (hf : HasDerivAt f c s) (hs : s ∈ Icc (0 : ℝ) 1)
    {X : Finset V} (a b : VolumeOp d X) :
    derivWithin (fun r => a + f r • b) (Icc 0 1) s = c • b :=
  ((hf.smul_const b).const_add a).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs)

variable [PseudoMetricSpace V]

/-- Only the parameters in `[0, 1]` count. -/
theorem isAdmissibleFamily_congr {R C : ℝ} {Φ Ψ : ℝ → ∀ X : Finset V, VolumeOp d X}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, Φ s X = Ψ s X) (hΦ : IsAdmissibleFamily R C Φ) :
    IsAdmissibleFamily R C Ψ where
  isSelfAdjoint s hs X := h s hs X ▸ hΦ.isSelfAdjoint s hs X
  eq_zero s hs X hX := h s hs X ▸ hΦ.eq_zero s hs X hX
  contDiffOn X := (hΦ.contDiffOn X).congr fun s hs => (h s hs X).symm
  norm_le s hs X := h s hs X ▸ hΦ.norm_le s hs X
  norm_derivWithin_le s hs X := by
    rw [← derivWithin_congr (fun r hr => h r hr X) (h s hs X)]
    exact hΦ.norm_derivWithin_le s hs X

/-- Example. The segment between two interactions of range `R` with bounded terms. -/
theorem isAdmissibleFamily_segment {R C : ℝ} {Φ Ψ : ∀ X : Finset V, VolumeOp d X}
    (h : ∀ X, IsSelfAdjoint (Φ X) ∧ IsSelfAdjoint (Ψ X))
    (hR : ∀ X : Finset V, R < Metric.diam (X : Set V) → Φ X = 0 ∧ Ψ X = 0)
    (hC : ∀ X, ‖Φ X‖ ≤ C ∧ ‖Ψ X‖ ≤ C ∧ ‖Ψ X - Φ X‖ ≤ C) :
    IsAdmissibleFamily R C fun s X => Φ X + s • (Ψ X - Φ X) := by
  refine ⟨fun s _ X => ?_, fun s _ X hX => ?_, fun X => ?_, fun s hs X => ?_, fun s hs X => ?_⟩
  · exact IsSelfAdjoint.add (R := VolumeOp d X) (h X).1
      (isSelfAdjoint_smul (IsSelfAdjoint.sub (R := VolumeOp d X) (h X).2 (h X).1) s)
  · rw [(hR X hX).1, (hR X hX).2, sub_self, smul_zero (A := VolumeOp d X) s, zero_add]
  · exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  · have h1 : 0 ≤ 1 - s := by linarith [hs.2]
    calc ‖Φ X + s • (Ψ X - Φ X)‖ = ‖(1 - s) • Φ X + s • Ψ X‖ := by congr 1; module
      _ ≤ (1 - s) * ‖Φ X‖ + s * ‖Ψ X‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg h1]
      _ ≤ (1 - s) * C + s * C := by
        gcongr
        exacts [(hC X).1, hs.1, (hC X).2.1]
      _ = C := by ring
  · rw [derivWithin_line (f := fun s => s) (hasDerivAt_id s) hs, one_smul]
    exact (hC X).2.2

end General

section Chain

/-- The transverse field on the chain: the Pauli matrix `σ^x` at every site. -/
noncomputable def transverse (X : Finset ℤ) : VolumeOp (fun _ => 2) X :=
  if X.card = 1 then productOp fun _ => !![0, 1; 1, 0] else 0

/-- The coupling of the Ising chain: `σ^z ⊗ σ^z` on every pair of neighbours. -/
noncomputable def coupling (X : Finset ℤ) : VolumeOp (fun _ => 2) X :=
  if ∃ x ∈ X, X = {x, x + 1} then productOp fun _ => !![1, 0; 0, -1] else 0

/-- The product of one self-adjoint unitary matrix at every site is self-adjoint and of norm `1`. -/
theorem productOp_reflection (X : Finset ℤ) {u : Matrix (Fin 2) (Fin 2) ℂ} (h : star u = u)
    (h' : u * u = 1) :
    IsSelfAdjoint (productOp (d := fun _ => 2) fun _ : X => u) ∧
      ‖productOp (d := fun _ => 2) fun _ : X => u‖ = 1 := by
  have h1 : IsSelfAdjoint (productOp (d := fun _ => 2) fun _ : X => u) := by
    rw [IsSelfAdjoint, star_productOp, h]
  refine ⟨h1, ?_⟩
  have h2 := CStarRing.norm_self_mul_star (x := productOp (d := fun _ => 2) fun _ : X => u)
  rw [h1.star_eq, productOp_mul, h', productOp_one, norm_one] at h2
  nlinarith [norm_nonneg (productOp (d := fun _ => 2) fun _ : X => u)]

/-- The transverse field is self-adjoint with terms of norm at most `1`. -/
theorem transverse_spec (X : Finset ℤ) : IsSelfAdjoint (transverse X) ∧ ‖transverse X‖ ≤ 1 := by
  have h := productOp_reflection X (u := !![0, 1; 1, 0])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  rw [transverse]
  split_ifs
  exacts [⟨h.1, h.2.le⟩, ⟨IsSelfAdjoint.zero (VolumeOp (fun _ => 2) X), by simp⟩]

/-- The coupling is self-adjoint with terms of norm at most `1`. -/
theorem coupling_spec (X : Finset ℤ) : IsSelfAdjoint (coupling X) ∧ ‖coupling X‖ ≤ 1 := by
  have h := productOp_reflection X (u := !![1, 0; 0, -1])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  rw [coupling]
  split_ifs
  exacts [⟨h.1, h.2.le⟩, ⟨IsSelfAdjoint.zero (VolumeOp (fun _ => 2) X), by simp⟩]

/-- The transverse field at one site has norm `1`. -/
theorem norm_transverse_singleton (x : ℤ) : ‖transverse {x}‖ = 1 := by
  rw [transverse, if_pos (Finset.card_singleton x)]
  exact (productOp_reflection {x} (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)).2

/-- The coupling of two neighbours has norm `1`. -/
theorem norm_coupling_pair (x : ℤ) : ‖coupling {x, x + 1}‖ = 1 := by
  rw [coupling, if_pos ⟨x, by simp, rfl⟩]
  exact (productOp_reflection {x, x + 1} (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)).2

/-- The diameter of a pair of neighbours. -/
theorem diam_pair (x : ℤ) : Metric.diam (({x, x + 1} : Finset ℤ) : Set ℤ) = 1 := by
  rw [Finset.coe_pair, Metric.diam_pair, Int.dist_eq]
  simp

/-- On a set of diameter greater than `1` both parts vanish. -/
theorem eq_zero_of_lt_diam {X : Finset ℤ} (h : 1 < Metric.diam (X : Set ℤ)) :
    transverse X = 0 ∧ coupling X = 0 := by
  refine ⟨if_neg fun h1 => ?_, if_neg ?_⟩
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
    norm_num at h
  · rintro ⟨x, -, rfl⟩
    exact h.ne' (diam_pair x)

/-- At most one of the two parts lives on a given set. -/
theorem transverse_or_coupling (X : Finset ℤ) : transverse X = 0 ∨ coupling X = 0 := by
  refine or_iff_not_imp_right.2 fun h => if_neg fun h1 => h (if_neg ?_)
  rintro ⟨x, -, rfl⟩
  rw [Finset.card_pair (by simp)] at h1
  norm_num at h1

/-- Example. The path of the Ising chain from the transverse field to the coupling of neighbours is
admissible exactly for the ranges and the bounds from `1` on. -/
theorem isAdmissibleFamily_ising {R C : ℝ} :
    IsAdmissibleFamily R C (fun s X => transverse X + s • (coupling X - transverse X)) ↔
      1 ≤ R ∧ 1 ≤ C := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hR, hC⟩ => isAdmissibleFamily_segment
    (fun X => ⟨(transverse_spec X).1, (coupling_spec X).1⟩)
    (fun X hX => eq_zero_of_lt_diam (hR.trans_lt hX))
    fun X => ⟨(transverse_spec X).2.trans hC, (coupling_spec X).2.trans hC, ?_⟩⟩
  · by_contra! hR
    have h0 := h.eq_zero 1 ⟨zero_le_one, le_rfl⟩ {0, 0 + 1} (by rwa [diam_pair])
    rw [one_smul, add_sub_cancel] at h0
    have h1 := norm_coupling_pair 0
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  · have h0 := h.norm_le 0 ⟨le_rfl, zero_le_one⟩ {0}
    rwa [zero_smul ℝ (coupling {0} - transverse {0}), add_zero, norm_transverse_singleton] at h0
  · rcases transverse_or_coupling X with h | h
    · rw [h, sub_zero]
      exact (coupling_spec X).2.trans hC
    · rw [h, zero_sub, norm_neg]
      exact (transverse_spec X).2.trans hC

/-- A transverse field of changing strength `f s` is admissible exactly when `f` is continuously
differentiable on `[0, 1]` and `C` bounds both `|f|` and `|f'|`. -/
theorem isAdmissibleFamily_field {R C : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ} :
    IsAdmissibleFamily R C (fun s X => f s • transverse X) ↔ ContDiffOn ℝ 1 f (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, |f s| ≤ C ∧ |derivWithin f (Icc 0 1) s| ≤ C := by
  have hd : ContDiffOn ℝ 1 f (Icc 0 1) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ X,
      derivWithin (fun r => f r • transverse X) (Icc 0 1) s =
        derivWithin f (Icc 0 1) s • transverse X := fun h s hs X =>
    ((h.differentiableOn one_ne_zero s hs).hasDerivWithinAt.smul_const (transverse X)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)
  have hn : ∀ c, ‖c • transverse {0}‖ = |c| := fun c => by
    rw [norm_smul, norm_transverse_singleton, mul_one, Real.norm_eq_abs]
  have hn' : ∀ c, |c| ≤ C → ∀ X, ‖c • transverse X‖ ≤ C := fun c hc X => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg c) (transverse_spec X).2).trans hc
  refine ⟨fun h => ?_, fun ⟨hf, hC⟩ => ⟨fun s _ X => isSelfAdjoint_smul (transverse_spec X).1 _,
    fun s _ X hX => ?_, fun X => hf.smul contDiffOn_const, fun s hs X => hn' _ (hC s hs).1 X,
    fun s hs X => ?_⟩⟩
  · have h0 : transverse {0} ≠ 0 := fun h0 => by
      simpa [h0] using norm_transverse_singleton 0
    obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℝ) h0
    have hf : ContDiffOn ℝ 1 f (Icc 0 1) := (φ.contDiff.comp_contDiffOn (h.contDiffOn {0})).congr
      fun s _ => by simp [hφ]
    refine ⟨hf, fun s hs => ⟨hn (f s) ▸ h.norm_le s hs {0}, ?_⟩⟩
    have h1 := h.norm_derivWithin_le s hs {0}
    rwa [hd hf s hs, hn] at h1
  · rw [transverse, if_neg, smul_zero (A := VolumeOp (fun _ => 2) X) (f s)]
    intro h1
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.coe_singleton, Metric.diam_singleton] at hX
    exact hX.not_ge hR
  · rw [hd hf s hs]
    exact hn' _ (hC s hs).2 X

/-- Not admissible: a field within the bound `1 / 2` that changes faster. -/
theorem not_isAdmissibleFamily_steep :
    ¬ IsAdmissibleFamily 0 (1 / 2) fun s X => (s - 1 / 2) • transverse X := fun h => by
  have h1 := (((isAdmissibleFamily_field le_rfl).1 h).2 0 ⟨le_rfl, zero_le_one⟩).2
  rw [((hasDerivAt_id' (0 : ℝ)).sub_const (1 / 2)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)] at h1
  norm_num at h1

/-- Not admissible: a field with a corner, for no bound. -/
theorem not_isAdmissibleFamily_corner (C : ℝ) :
    ¬ IsAdmissibleFamily 0 C fun s X => |s - 1 / 2| • transverse X := fun h => by
  have h1 := ((isAdmissibleFamily_field le_rfl).1 h).1.differentiableOn one_ne_zero (1 / 2)
    (by norm_num)
  have h2 : DifferentiableAt ℝ (fun s : ℝ => |s - 1 / 2|) (0 + 1 / 2) := by
    rw [zero_add]
    exact h1.differentiableAt (Icc_mem_nhds (by norm_num) (by norm_num))
  refine not_differentiableAt_abs_zero ?_
  simpa [Function.comp_def] using h2.comp 0 (differentiableAt_id.add_const (1 / 2))

end Chain

section Scalar

/-- Not admissible: the identity on every finite set of integers, having no finite range. -/
theorem not_isAdmissibleFamily_everywhere (R C : ℝ) :
    ¬ IsAdmissibleFamily (V := ℤ) (d := fun _ => 2) R C fun _ _ => 1 := fun h => by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  refine one_ne_zero (h.eq_zero 0 ⟨le_rfl, zero_le_one⟩ {0, (N : ℤ)} ?_)
  rwa [Finset.coe_pair, Metric.diam_pair, dist_comm, Int.dist_eq, Int.cast_zero, sub_zero,
    Int.cast_natCast, Nat.abs_cast]

/-- Not admissible: twice the identity at one site, for the bound `1`. -/
theorem not_isAdmissibleFamily_large :
    ¬ IsAdmissibleFamily (V := Unit) (d := fun _ => 2) 0 1 fun _ _ => (2 : ℂ) • 1 := fun h => by
  have h1 := h.norm_le 0 ⟨le_rfl, zero_le_one⟩ ∅
  rw [norm_smul, norm_one] at h1
  norm_num at h1

/-- Not admissible: an imaginary multiple of the identity at one site. -/
theorem not_isAdmissibleFamily_imaginary :
    ¬ IsAdmissibleFamily (V := Unit) (d := fun _ => 2) 0 1 fun _ _ => Complex.I • 1 := fun h => by
  have h1 := (h.isSelfAdjoint 0 ⟨le_rfl, zero_le_one⟩ ∅).star_eq
  rw [star_smul (R := ℂ) (A := VolumeOp (fun _ => 2) (∅ : Finset Unit)), star_one] at h1
  have h2 := congrArg Complex.im (smul_left_injective ℂ one_ne_zero h1)
  norm_num at h2

end Scalar

section Norm

open StandardForms.SpectralFlow
open scoped ENNReal

variable {ν : ℕ} {d : (Fin ν → ℤ) → ℕ}

/-- The cube of side `2 r + 1` around a site. -/
noncomputable def cube (r : ℕ) (x : Fin ν → ℤ) : Finset (Fin ν → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (x i - r) (x i + r)

/-- The number of sites of a cube. -/
theorem card_cube (r : ℕ) (x : Fin ν → ℤ) : (cube r x).card = (2 * r + 1) ^ ν := by
  rw [cube, Fintype.card_piFinset]
  simp only [Int.card_Icc]
  rw [Finset.prod_congr rfl fun i _ => show (x i + r + 1 - (x i - r)).toNat = 2 * r + 1 by omega]
  simp

/-- A set of sites of diameter at most `r` lies in the cube around each of its points. -/
theorem subset_cube {r : ℕ} {x : Fin ν → ℤ} {X : Finset (Fin ν → ℤ)} (hx : x ∈ X)
    (h : Metric.diam (X : Set (Fin ν → ℤ)) ≤ r) : X ⊆ cube r x := fun y hy => by
  have h1 := (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hy hx).trans h
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h2 := (dist_le_pi_dist y x i).trans h1
  rw [Int.dist_eq, abs_le] at h2
  have h3 : -(r : ℤ) ≤ y i - x i ∧ y i - x i ≤ r := by exact_mod_cast h2
  omega

/-- A bounded family of finite range on a cubic lattice has a finite norm for every positive
decreasing function. -/
theorem interactionNorm_lt_top {r : ℕ} {C : ℝ} {Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp d X}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (Fin ν → ℤ), r < Metric.diam (X : Set (Fin ν → ℤ)) →
      Φ s X = 0)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (Fin ν → ℤ), X.Nonempty → ‖Φ s X‖ ≤ C)
    {F : ℝ → ℝ} (hF : Antitone F) (hF' : ∀ t, 0 < F t) :
    interactionNorm F (Icc 0 1) Φ < ⊤ := by
  have hb : ∀ X : Finset (Fin ν → ℤ), ∀ x ∈ X, (⨆ s ∈ Icc (0 : ℝ) 1, ‖Φ s X‖ₑ) ≤
      if X ∈ (cube r x).powerset then ENNReal.ofReal C else 0 := by
    intro X x hx
    refine iSup₂_le fun s hs => ?_
    split_ifs with h1
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC s hs X ⟨x, hx⟩)
    · rw [h s hs X, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
      by_contra! h2
      exact h1 (Finset.mem_powerset.2 (subset_cube hx h2))
  have hK : (2 : ℝ≥0∞) ^ (2 * r + 1) ^ ν * ENNReal.ofReal C / ENNReal.ofReal (F r) < ⊤ :=
    ENNReal.div_lt_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) (by simp [hF'])
  refine lt_of_le_of_lt (iSup₂_le fun x y => ?_) hK
  rcases lt_or_ge (r : ℝ) (dist x y) with hr | hr
  · rw [ENNReal.tsum_eq_zero.2 fun X => ?_, ENNReal.zero_div]
    · exact zero_le
    · refine (iSup₂_le fun s hs => ?_ : _ ≤ (0 : ℝ≥0∞)).antisymm zero_le
      rw [h s hs X.1 (hr.trans_le (Metric.dist_le_diam_of_mem X.1.finite_toSet.isBounded
        X.2.1 X.2.2)), ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  · refine ENNReal.div_le_div ?_ (ENNReal.ofReal_le_ofReal (hF hr))
    calc ∑' X : {X : Finset (Fin ν → ℤ) // x ∈ X ∧ y ∈ X}, ⨆ s ∈ Icc (0 : ℝ) 1, ‖Φ s X.1‖ₑ
        ≤ ∑' X : {X : Finset (Fin ν → ℤ) // x ∈ X ∧ y ∈ X},
            if X.1 ∈ (cube r x).powerset then ENNReal.ofReal C else 0 :=
          ENNReal.tsum_le_tsum fun X => hb X.1 x X.2.1
      _ ≤ ∑' X : Finset (Fin ν → ℤ),
            if X ∈ (cube r x).powerset then ENNReal.ofReal C else 0 :=
          ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
            fun X => if X ∈ (cube r x).powerset then ENNReal.ofReal C else 0
      _ = (2 : ℝ≥0∞) ^ (2 * r + 1) ^ ν * ENNReal.ofReal C := by
          rw [tsum_eq_sum fun X hX => if_neg hX, Finset.sum_congr rfl fun X hX => if_pos hX,
            Finset.sum_const, Finset.card_powerset, card_cube, nsmul_eq_mul]
          push_cast
          rfl

/-- The norms `‖Φ‖_F` and `‖∂Φ‖_F`, where `∂Φ` has the terms `|X| Φ'(X)`, are finite for an
admissible family on a cubic lattice and every positive decreasing function `F`. -/
theorem interactionNorm_isAdmissibleFamily {R C : ℝ}
    {Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp d X} (h : IsAdmissibleFamily R C Φ) {F : ℝ → ℝ}
    (hF : Antitone F) (hF' : ∀ t, 0 < F t) :
    interactionNorm F (Icc 0 1) Φ < ⊤ ∧ interactionNorm F (Icc (0 : ℝ) 1)
      (fun s X => (X.card : ℝ) • derivWithin (fun t => Φ t X) (Icc 0 1) s) < ⊤ := by
  have hR : ∀ X : Finset (Fin ν → ℤ), (⌈R⌉₊ : ℝ) < Metric.diam (X : Set (Fin ν → ℤ)) →
      R < Metric.diam (X : Set (Fin ν → ℤ)) := fun X hX => (Nat.le_ceil R).trans_lt hX
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (Fin ν → ℤ),
      (⌈R⌉₊ : ℝ) < Metric.diam (X : Set (Fin ν → ℤ)) →
        (X.card : ℝ) • derivWithin (fun t => Φ t X) (Icc 0 1) s = 0 := fun s hs X hX => by
    rw [derivWithin_congr (f := fun _ => 0) (fun t ht => h.eq_zero t ht X (hR X hX))
      (h.eq_zero s hs X (hR X hX)), derivWithin_fun_const]
    exact smul_zero (A := VolumeOp d X) (X.card : ℝ)
  refine ⟨interactionNorm_lt_top (fun s hs X hX => h.eq_zero s hs X (hR X hX))
    (fun s hs X _ => h.norm_le s hs X) hF hF', interactionNorm_lt_top (C := (2 * ⌈R⌉₊ + 1) ^ ν * C)
    hd (fun s hs X ⟨x, hx⟩ => ?_) hF hF'⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.norm_le s hs X)
  rcases lt_or_ge (⌈R⌉₊ : ℝ) (Metric.diam (X : Set (Fin ν → ℤ))) with h1 | h1
  · rw [hd s hs X h1, norm_zero]
    positivity
  · have h2 := Finset.card_le_card (subset_cube hx h1)
    rw [card_cube] at h2
    rw [norm_smul, Real.norm_natCast]
    gcongr
    exacts [by exact_mod_cast h2, h.norm_derivWithin_le s hs X]

end Norm

section Gapped

variable {A : Type*} [CStarAlgebra A] {n : ℕ}
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- The paths of interactions with unique gapped ground states on the square lattice are
admissible families. -/
theorem exists_isAdmissibleFamily_of_isGappedPath (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    {Φ : ℝ → ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X} (h : hι.IsGappedPath Φ) :
    ∃ R C, IsAdmissibleFamily R C Φ := by
  obtain ⟨R, hR⟩ := h.range
  obtain ⟨C, hC⟩ := h.bounded
  have h0 : ContinuousOn (derivWithin (fun r => Φ r ∅) (Icc 0 1)) (Icc 0 1) :=
    (h.contDiffOn ∅).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn h0
  refine ⟨max R 0, max C C', h.isSelfAdjoint, fun s hs X hX => hR s hs X ?_, h.contDiffOn,
    fun s hs X => ?_, fun s hs X => ?_⟩
  · by_contra! h1
    refine hX.not_ge (Metric.diam_le_of_forall_dist_le (le_max_right R 0) fun x hx y hy =>
      le_trans ?_ ((h1 x hx y hy).le.trans (le_max_left R 0)))
    refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    · rw [Int.dist_eq, ← Int.cast_sub]
      exact Real.abs_le_sqrt (by nlinarith)
  · exact (le_max_left C C').trans' ((le_add_of_nonneg_right (by positivity)).trans (hC s hs X))
  · rcases X.eq_empty_or_nonempty with rfl | hX
    · exact (hC' s hs).trans (le_max_right C C')
    · refine le_trans ?_ (le_max_left C C')
      have h1 := hC s hs X
      have h2 : (1 : ℝ) ≤ X.card := by exact_mod_cast hX.card_pos
      nlinarith [norm_nonneg (Φ s X), norm_nonneg (derivWithin (fun r => Φ r X) (Icc 0 1) s)]

end Gapped

end AdmissibleFamilySanity

end Published.QuantumLattice
