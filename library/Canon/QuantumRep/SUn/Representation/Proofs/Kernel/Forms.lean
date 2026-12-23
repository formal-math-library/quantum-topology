/-
An endomorphism of a surface group that fixes traces of twisted representations is inner or
hyperelliptic.
-/
import Canon.QuantumRep.SUn.Representation.Proofs.Kernel.Sides

/-!
# Endomorphisms fixing the traces of twisted representations

On each side of the separating curve such an endomorphism is, up to a power of the curve, the
identity or, for one handle and `n = 2`, the inversion of the generators.  The top coefficient
of a bent product of one generator from each side leaves the identity and the hyperelliptic
involution.

## Main results

* `LowDimensionalTopology.SUn.exists_conj_or_hyperelliptic`
-/

open Matrix LowDimensionalTopology.SUnKernel Canon.SurfaceWord Canon.CharacterVariety.HandlebodyDensity
  Canon.CharacterVariety.CharacterRigidity
open scoped commutatorElement MatrixGroups

noncomputable section

namespace LowDimensionalTopology.SUn

variable {p q k : ℕ} {ζ : ℂ}

variable (q) in
/-- The endomorphism of one side is conjugation by `c ^ j` (`s = 0`), or the inversion of the
generators of one handle followed by it (`s = 1`, which needs `n = 2`). -/
def IsSideForm (θ : FreeGroup (Fin (k + 1) × Fin 2) →* FreeGroup (Fin (k + 1) × Fin 2))
    (j : ℤ) (s : ℕ) : Prop :=
  (s = 0 ∧ ∀ x, θ x = orientableWord (k + 1) ^ j * x * (orientableWord (k + 1) ^ j)⁻¹) ∨
    (s = 1 ∧ q = 0 ∧ k = 0 ∧
      ∀ r, θ (.of r) = orientableWord (k + 1) ^ j * (.of (0, 1) * .of (0, 0)) *
        (.of r)⁻¹ * (orientableWord (k + 1) ^ j * (.of (0, 1) * .of (0, 0)))⁻¹)

/-- The sum of an element of `SL₂` and its inverse is scalar. -/
theorem coe_add_coe_inv {R : Type*} [CommRing R] (Z : SL(2, R)) :
    Z.1 + (Z⁻¹).1 = Matrix.trace Z.1 • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
      add_comm]

/-- One minus a commutator of `Y` and `X` carries both to their inverses conjugated by `Y * X`. -/
theorem conj_inv_mul_one_sub {R : Type*} [CommRing R] (X Y : SL(2, R)) :
    (Y * X * X⁻¹ * (Y * X)⁻¹).1 * (1 - (Y * X * Y⁻¹ * X⁻¹).1) =
        (1 - (Y * X * Y⁻¹ * X⁻¹).1) * X.1 ∧
      (Y * X * Y⁻¹ * (Y * X)⁻¹).1 * (1 - (Y * X * Y⁻¹ * X⁻¹).1) =
        (1 - (Y * X * Y⁻¹ * X⁻¹).1) * Y.1 := by
  -- scalar matrices pass through every product
  have hX : Y.1 * (X.1 + (X⁻¹).1) * (Y⁻¹).1 = X.1 + (X⁻¹).1 := by
    rw [coe_add_coe_inv, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hY : (Y * X).1 * (Y.1 + (Y⁻¹).1) * (Y⁻¹ * X⁻¹).1 =
      (Y * X * Y⁻¹ * X⁻¹).1 * (Y.1 + (Y⁻¹).1) := by
    rw [coe_add_coe_inv, Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.mul_smul, mul_one,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc]
  simp only [mul_add, add_mul, ← Matrix.SpecialLinearGroup.coe_mul] at hX hY
  simp only [mul_sub, sub_mul, mul_one, one_mul, sub_eq_sub_iff_add_eq_add,
    ← Matrix.SpecialLinearGroup.coe_mul]
  constructor
  · simpa [mul_assoc, add_comm] using hX
  · simpa [mul_assoc, add_comm] using hY.symm

/-- Entries of matrices intertwined by a diagonal one. -/
theorem apply_eq_div_mul {κ : Type*} [Fintype κ] [DecidableEq κ] {W V : Matrix κ κ ℂ} {d : κ → ℂ}
    (hd : ∀ i, d i ≠ 0) (h : W * diagonal d = diagonal d * V) (i j : κ) :
    W i j = d i / d j * V i j := by
  have h' := congrFun (congrFun h i) j
  rw [mul_diagonal, diagonal_mul] at h'
  field_simp [hd j]
  linear_combination h'

/-- A diagonal special unitary matrix has no zero on the diagonal. -/
theorem ne_zero_of_coe_eq_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : specialUnitaryGroup κ ℂ} {μ : κ → ℂ} (hU : (U : Matrix κ κ ℂ) = diagonal μ) (i : κ) :
    μ i ≠ 0 := fun h => by
  have := (mem_specialUnitaryGroup_iff.1 U.2).2
  rw [hU, det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) h] at this
  exact zero_ne_one this

/-- Powers of a diagonal special unitary matrix. -/
theorem coe_zpow_eq_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : specialUnitaryGroup κ ℂ} {μ : κ → ℂ} (hU : (U : Matrix κ κ ℂ) = diagonal μ) (j : ℤ) :
    ((U ^ j : specialUnitaryGroup κ ℂ) : Matrix κ κ ℂ) = diagonal fun i => μ i ^ j := by
  have hμ := ne_zero_of_coe_eq_diagonal hU
  have hinv : ((U⁻¹ : specialUnitaryGroup κ ℂ) : Matrix κ κ ℂ) = diagonal fun i => (μ i)⁻¹ := by
    refine left_inv_eq_right_inv (congrArg Subtype.val (inv_mul_cancel U)) ?_
    rw [hU, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun i => mul_inv_cancel₀ (hμ i))
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [_root_.zpow_add_one, Submonoid.coe_mul, ih, hU, diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => (zpow_add_one₀ (hμ i) _).symm)
  | pred j ih =>
    rw [_root_.zpow_sub_one, Submonoid.coe_mul, ih, hinv, diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => (zpow_sub_one₀ (hμ i) _).symm)

/-- The inclusion of `SU(2)` in `SL(2, ℂ)`. -/
def unitaryToSL : specialUnitaryGroup (Fin 2) ℂ →* SL(2, ℂ) where
  toFun U := ⟨U.1, (mem_specialUnitaryGroup_iff.1 U.2).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A side form is intertwined, at the first generator, by a diagonal matrix with known ratio. -/
theorem IsSideForm.exists_intertwiner
    {θ : FreeGroup (Fin (k + 1) × Fin 2) →* FreeGroup (Fin (k + 1) × Fin 2)} {j : ℤ} {s : ℕ}
    (h : IsSideForm q θ j s)
    (σ : FreeGroup (Fin (k + 1) × Fin 2) →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ)
    {μ : Fin (q + 1 + 1) → ℂ}
    (hμ : (σ (orientableWord (k + 1)) : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) = diagonal μ)
    (hne : s = 1 → ∀ i, μ i ≠ 1) :
    ∃ d : Fin (q + 1 + 1) → ℂ, (∀ i, d i ≠ 0) ∧
      (σ (θ (.of (0, 0)))).1 * diagonal d = diagonal d * (σ (.of (0, 0))).1 ∧
      (d 1 / d 0) ^ 2 = (μ 1 / μ 0) ^ (2 * j) * (μ 0 ^ 2) ^ s := by
  have hμ0 := ne_zero_of_coe_eq_diagonal hμ
  have hsq : ((μ 1) ^ j / (μ 0) ^ j) ^ 2 = (μ 1 / μ 0) ^ (2 * j) := by
    rw [← div_zpow, ← zpow_natCast, ← _root_.zpow_mul, mul_comm j]
    norm_num
  rcases h with ⟨rfl, hθ⟩ | ⟨rfl, rfl, rfl, hθ⟩
  · refine ⟨fun i => μ i ^ j, fun i => zpow_ne_zero j (hμ0 i), ?_, by rw [hsq]; simp⟩
    rw [hθ, map_mul, map_mul, map_inv, map_zpow, ← coe_zpow_eq_diagonal hμ j,
      ← Submonoid.coe_mul, ← Submonoid.coe_mul, inv_mul_cancel_right]
  have h1 := hne rfl
  refine ⟨fun i => μ i ^ j * (1 - (μ i)⁻¹), fun i => mul_ne_zero (zpow_ne_zero j (hμ0 i))
    (sub_ne_zero.2 fun e => h1 i (inv_eq_one.1 e.symm)), ?_, ?_⟩
  · set x : FreeGroup (Fin 1 × Fin 2) := .of (0, 0) with hx
    set y : FreeGroup (Fin 1 × Fin 2) := .of (0, 1) with hy
    set c := orientableWord 1 with hc
    have hM := (conj_inv_mul_one_sub (unitaryToSL (σ x)) (unitaryToSL (σ y))).1
    simp only [← map_mul, ← map_inv] at hM
    rw [show y * x * y⁻¹ * x⁻¹ = c⁻¹ by
      simp [hc, orientableWord, x, y, commutatorElement_def, mul_assoc]] at hM
    change (σ (y * x * x⁻¹ * (y * x)⁻¹)).1 * (1 - (σ c⁻¹).1) = (1 - (σ c⁻¹).1) * (σ x).1 at hM
    have hd : diagonal (fun i => μ i ^ j * (1 - (μ i)⁻¹)) =
        (σ (c ^ j)).1 * (1 - (σ c⁻¹).1) := by
      rw [map_zpow, map_inv, ← zpow_neg_one (σ c), coe_zpow_eq_diagonal hμ,
        coe_zpow_eq_diagonal hμ, mul_sub, mul_one, diagonal_mul_diagonal]
      ext a b
      rcases eq_or_ne a b with rfl | h <;> simp [mul_sub, *]
    rw [hd, hθ, mul_assoc _ _ (σ x).1, ← hM]
    simp only [← mul_assoc, ← Submonoid.coe_mul, ← map_mul]
    congr 3
    rw [hx]
    group
  · have hdet : μ 0 * μ 1 = 1 := by
      have := (mem_specialUnitaryGroup_iff.1 (σ (orientableWord 1)).2).2
      rwa [hμ, det_diagonal, Fin.prod_univ_two] at this
    have h10 : μ 1 = (μ 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
    rw [mul_div_mul_comm, mul_pow, hsq, pow_one, h10, inv_inv]
    congr 1
    have : μ 0 - 1 ≠ 0 := sub_ne_zero.2 (h1 0)
    have := hμ0 0
    field_simp
    ring

/-- A representation of a twisted pair on the second side, at the curve. -/
theorem coe_snd_eq_diagonal {pA pB : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {μ : κ → ℂ}
    {σA : FreeGroup (Fin pA × Fin 2) →* specialUnitaryGroup κ ℂ}
    {σB : FreeGroup (Fin pB × Fin 2) →* specialUnitaryGroup κ ℂ} (h : IsTwistedPair ζ σA σB)
    (hμ : (σA (orientableWord pA) : Matrix κ κ ℂ) = diagonal μ) :
    (σB (orientableWord pB) : Matrix κ κ ℂ) = diagonal fun i => ζ / μ i := by
  have h' : (σA (orientableWord pA) : Matrix κ κ ℂ) * (σB (orientableWord pB) : Matrix κ κ ℂ) =
      ζ • 1 := h
  rw [hμ] at h'
  ext i l
  have := congrFun (congrFun h' i) l
  rw [diagonal_mul] at this
  have hi := ne_zero_of_coe_eq_diagonal hμ i
  rcases eq_or_ne i l with rfl | hil
  · simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at this
    rw [diagonal_apply_eq, eq_div_iff hi]
    linear_combination this
  · simp only [Matrix.smul_apply, one_apply_ne hil, smul_zero] at this
    rw [diagonal_apply_ne _ hil]
    exact (mul_eq_zero.1 this).resolve_left hi

variable {φ : SurfaceGroup (p + 1 + 1) →* SurfaceGroup (p + 1 + 1)}
  {θA : FreeGroup (Fin 1 × Fin 2) →* FreeGroup (Fin 1 × Fin 2)}
  {θB : FreeGroup (Fin (p + 1) × Fin 2) →* FreeGroup (Fin (p + 1) × Fin 2)}
  (hζ : ζ ^ (q + 1 + 1) = 1) (hφ : TraceFixing (Fin (q + 1 + 1)) ζ (orientableWord (p + 1 + 1)) φ)
  (hA : ∀ a, PresentedGroup.mk {orientableWord (p + 1 + 1)} (sideA (p + 1) (θA a)) =
    φ (PresentedGroup.mk _ (sideA (p + 1) a)))
  (hB : ∀ b, PresentedGroup.mk {orientableWord (p + 1 + 1)} (sideB (p + 1) (θB b)) =
    φ (PresentedGroup.mk _ (sideB (p + 1) b)))
include hζ hφ hA hB

/-- The powers and the inversions of the two sides cancel. -/
theorem add_eq_two_mul {jA jB : ℤ} {sA sB : ℕ} (hfA : IsSideForm (k := 0) q θA jA sA)
    (hfB : IsSideForm q θB jB sB) : ((sA + sB : ℕ) : ℤ) = 2 * (jA + jB) := by
  classical
  by_contra hne
  set e : ℤ := ((sA + sB : ℕ) : ℤ) - 2 * (jA + jB) with he
  have he0 : e ≠ 0 := fun h => hne (sub_eq_zero.1 h)
  set a : FreeGroup (Fin 1 × Fin 2) := .of (0, 0)
  set b : FreeGroup (Fin (p + 1) × Fin 2) := .of (0, 0)
  obtain ⟨c, -, htr⟩ := hφ (sideA (p + 1) a * sideB (p + 1) b)
    (sideA (p + 1) (θA a) * sideB (p + 1) (θB b)) (by
      rw [map_mul (PresentedGroup.mk _), map_mul (PresentedGroup.mk _), hA, hB, map_mul])
  obtain ⟨σA, σB, μ, hpair, hμ, hgen, hent⟩ := exists_pair_ratio hζ (a' := θA a) (b' := θB b)
    (of_notMem_zpowers (0, 0)) (of_notMem_zpowers (0, 0)) htr {1, 2, e.natAbs}
    (by simp [Int.natAbs_pos, he0])
  have hμ0 := ne_zero_of_coe_eq_diagonal hμ
  have hμB := coe_snd_eq_diagonal hpair hμ
  have h01 : (0 : Fin (q + 1 + 1)) ≠ 1 := by simp
  have hne1 : q = 0 → ∀ i, μ i ≠ 1 ∧ ζ / μ i ≠ 1 := by
    rintro rfl
    have hdet : μ 0 * μ 1 = 1 := by
      have := (mem_specialUnitaryGroup_iff.1 (σA (orientableWord 1)).2).2
      rwa [show (σA (orientableWord 1)).1 = diagonal μ from hμ, det_diagonal,
        Fin.prod_univ_two] at this
    have key : ∀ i, μ i ^ 2 ≠ 1 := fun i hi => hgen 2 (by simp) 0 1 h01 (by
      have hm : μ 0 ^ 2 * μ 1 ^ 2 = 1 := by rw [← mul_pow, hdet, one_pow]
      fin_cases i
      · simp only [Fin.zero_eta] at hi
        rw [hi, one_mul] at hm
        rw [hi, hm]
      · simp only [Fin.mk_one] at hi
        rw [hi, mul_one] at hm
        rw [hi, hm])
    refine fun i => ⟨fun h => key i (by rw [h, one_pow]), fun h => key i ?_⟩
    rw [← (div_eq_one_iff_eq (hμ0 i)).1 h]
    exact hζ
  have hqA : sA = 1 → q = 0 := fun h => by
    rcases hfA with ⟨h', -⟩ | ⟨-, h', -⟩
    exacts [absurd (h'.symm.trans h) zero_ne_one, h']
  have hqB : sB = 1 → q = 0 := fun h => by
    rcases hfB with ⟨h', -⟩ | ⟨-, h', -⟩
    exacts [absurd (h'.symm.trans h) zero_ne_one, h']
  obtain ⟨dA, hdA, hWA, hrA⟩ := hfA.exists_intertwiner σA hμ fun h i => (hne1 (hqA h) i).1
  obtain ⟨dB, hdB, hWB, hrB⟩ := hfB.exists_intertwiner σB hμB fun h i => (hne1 (hqB h) i).2
  set f := dA 1 / dA 0 * (dB 0 / dB 1) with hf
  have hf1 : f ^ 2 = 1 := by
    obtain ⟨hn1, h1⟩ := hent 0 1 h01
    obtain ⟨hn2, h2⟩ := hent 1 0 h01.symm
    rw [apply_eq_div_mul hdA hWA, apply_eq_div_mul hdB hWB] at h1 h2
    have e1 : f = c := mul_right_cancel₀ hn1 (by linear_combination h1)
    have e2 : dA 0 / dA 1 * (dB 1 / dB 0) = c := mul_right_cancel₀ hn2 (by linear_combination h2)
    have := hdA 0; have := hdA 1; have := hdB 0; have := hdB 1
    rw [sq]
    conv_lhs => arg 2; rw [e1, ← e2]
    rw [hf]
    field_simp
  have hz : ζ ≠ 0 := by
    rintro rfl
    simp at hζ
  set δ := μ 0 / μ 1 with hδ
  have hδ0 : δ ≠ 0 := div_ne_zero (hμ0 0) (hμ0 1)
  have hsA : (μ 0 ^ 2) ^ sA = δ ^ sA := by
    rcases hfA with ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩
    · simp
    · have := (mem_specialUnitaryGroup_iff.1 (σA (orientableWord 1)).2).2
      rw [show (σA (orientableWord 1)).1 = diagonal μ from hμ, det_diagonal,
        Fin.prod_univ_two] at this
      rw [hδ, eq_inv_of_mul_eq_one_right this, div_inv_eq_mul, sq]
  have hsB : ((ζ / μ 0) ^ 2) ^ sB = (δ ^ sB)⁻¹ := by
    rcases hfB with ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩
    · simp
    · have := (mem_specialUnitaryGroup_iff.1 (σA (orientableWord 1)).2).2
      rw [show (σA (orientableWord 1)).1 = diagonal μ from hμ, det_diagonal,
        Fin.prod_univ_two] at this
      rw [hδ, eq_inv_of_mul_eq_one_right this, div_inv_eq_mul, div_pow, pow_one, pow_one,
        show ζ ^ 2 = 1 from hζ, ← sq, one_div]
  have hB1 : ζ / μ 1 / (ζ / μ 0) = δ := by
    have := hμ0 0; have := hμ0 1
    rw [hδ]; field_simp
  have hfe : f ^ 2 = δ ^ e := by
    rw [hf, mul_pow, hrA, show dB 0 / dB 1 = (dB 1 / dB 0)⁻¹ from (inv_div _ _).symm, inv_pow, hrB,
      hB1, hsA, hsB, show μ 1 / μ 0 = δ⁻¹ from (inv_div _ _).symm, ← zpow_natCast δ sA,
      ← zpow_natCast δ sB, ← _root_.zpow_neg δ (sB : ℤ), ← zpow_add₀ hδ0, ← _root_.zpow_neg,
      _root_.inv_zpow', ← zpow_add₀ hδ0, ← zpow_add₀ hδ0]
    congr 1
    simp only [he, Nat.cast_add]
    ring
  have hpow : δ ^ e.natAbs = 1 := by
    rcases Int.natAbs_eq e with h | h
    · rw [← zpow_natCast, ← h, ← hfe, hf1]
    · rw [← zpow_natCast, show (e.natAbs : ℤ) = -e by omega, _root_.zpow_neg, ← hfe, hf1, inv_one]
  refine hgen e.natAbs (by simp) 0 1 h01 ?_
  rw [hδ, div_pow, div_eq_one_iff_eq (pow_ne_zero _ (hμ0 1))] at hpow
  exact hpow

omit hB in
/-- For `n ≥ 3` the first side is not inverted. -/
theorem exists_isSideForm_fst (hfix : FixesCharacters θA) {N : ℤ}
    (hN : θA (orientableWord 1) = orientableWord 1 ^ N) : ∃ j s, IsSideForm (k := 0) q θA j s := by
  obtain ⟨j, h | ⟨h0, h⟩⟩ := exists_side_form (k := 0) hfix hN
  · exact ⟨j, 0, .inl ⟨rfl, h⟩⟩
  refine ⟨j, 1, .inr ⟨rfl, by_contra fun hq => ?_, h0, h⟩⟩
  refine not_pair_trace_inv (pA := 0) (pB := p) hζ (Nat.one_le_iff_ne_zero.2 hq) (0, 0)
    (orientableWord 1 ^ j * (.of (0, 1) * .of (0, 0))) ?_
  obtain ⟨c, -, htr⟩ := hφ (sideA (p + 1) (.of (0, 0))) (sideA (p + 1) (θA (.of (0, 0)))) (hA _)
  refine ⟨c, fun σA σB hp => ?_⟩
  rw [← h]
  simpa using htr _ (isTwistedRep_glueRep hp)

omit hA in
/-- For `n ≥ 3` the other side is not inverted. -/
theorem exists_isSideForm_snd (hfix : FixesCharacters θB) {N : ℤ}
    (hN : θB (orientableWord (p + 1)) = orientableWord (p + 1) ^ N) :
    ∃ j s, IsSideForm q θB j s := by
  obtain ⟨j, h | ⟨h0, h⟩⟩ := exists_side_form hfix hN
  · exact ⟨j, 0, .inl ⟨rfl, h⟩⟩
  refine ⟨j, 1, .inr ⟨rfl, by_contra fun hq => ?_, h0, h⟩⟩
  refine not_pair_trace_inv (pA := p) (pB := 0) hζ (Nat.one_le_iff_ne_zero.2 hq) (0, 0)
    (orientableWord (p + 1) ^ j * (.of (0, 1) * .of (0, 0))) ?_
  obtain ⟨c, -, htr⟩ := hφ (sideB (p + 1) (.of (0, 0))) (sideB (p + 1) (θB (.of (0, 0)))) (hB _)
  refine ⟨c, fun σB σA hp => ?_⟩
  rw [← h]
  simpa using htr _ (isTwistedRep_glueRep hp.symm)

/-- With both sides kept, the endomorphism is inner or, for `n = 2`, hyperelliptic. -/
theorem exists_conj_or_hyperelliptic_of_sides (hfixA : FixesCharacters θA)
    (hfixB : FixesCharacters θB) {N : ℤ} (hNA : θA (orientableWord 1) = orientableWord 1 ^ N)
    (hNB : θB (orientableWord (p + 1)) = orientableWord (p + 1) ^ N) :
    (∃ v, ∀ x, φ x = v * x * v⁻¹) ∨
      (p = 0 ∧ q = 0 ∧
        ∃ v, ∀ r, φ (PresentedGroup.of r) = v * hyperellipticImage r * v⁻¹) := by
  obtain ⟨jA, sA, hfA⟩ := exists_isSideForm_fst hζ hφ hA hfixA hNA
  obtain ⟨jB, sB, hfB⟩ := exists_isSideForm_snd hζ hφ hB hfixB hNB
  have key := add_eq_two_mul hζ hφ hA hB hfA hfB
  set C := firstHandle (p + 1) handleCommutator
  have hCA : PresentedGroup.mk {orientableWord (p + 1 + 1)}
      (sideA (p + 1) (orientableWord 1)) = C := by
    rw [mk_sideA, map_snd_orientableWord_one]
  have hCB : PresentedGroup.mk {orientableWord (p + 1 + 1)}
      (sideB (p + 1) (orientableWord (p + 1))) = C⁻¹ := otherHandles_orientableWord
  rcases hfA with ⟨rfl, hθA⟩ | ⟨rfl, -, -, hθA⟩ <;>
    rcases hfB with ⟨rfl, hθB⟩ | ⟨rfl, hq, hp, hθB⟩
  · refine .inl ⟨C ^ jA, DFunLike.congr_fun (f := φ) (g := (MulAut.conj (C ^ jA)).toMonoidHom)
      (handles_hom_ext (fun w => ?_) fun w => ?_)⟩
    · obtain ⟨a, ha⟩ := exists_mk_sideA (p := p) (x := firstHandle (p + 1) w) ⟨w, rfl⟩
      rw [← ha, ← hA, hθA]
      simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, map_zpow, hCA]
      rw [← map_zpow MulAut.conj, MulAut.conj_apply]
    · rw [show otherHandles (p + 1) w = PresentedGroup.mk _ (sideB (p + 1) w) from rfl, ← hB,
        hθB]
      simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, map_zpow, hCB]
      rw [show jA = -jB by omega, _root_.inv_zpow', ← map_zpow MulAut.conj, MulAut.conj_apply]
  · omega
  · omega
  · subst hp
    refine .inr ⟨rfl, hq, C ^ jA, fun ⟨i, r⟩ => ?_⟩
    cases i using Fin.cases with
    | zero =>
      rw [show (PresentedGroup.of ((0 : Fin 2), r) : SurfaceGroup 2) =
        PresentedGroup.mk _ (sideA 1 (.of ((0 : Fin 1), r))) from rfl, ← hA, hθA]
      simp only [map_mul, map_inv, map_zpow, hCA]
      simp [hyperellipticImage, sideA, PresentedGroup.of, mul_assoc]
    | succ i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [show (PresentedGroup.of (Fin.succ (0 : Fin 1), r) : SurfaceGroup 2) =
        PresentedGroup.mk _ (sideB 1 (.of ((0 : Fin 1), r))) from rfl, ← hB, hθB]
      simp only [map_mul, map_inv, map_zpow, hCB]
      have hc : (C⁻¹ : SurfaceGroup 2) = PresentedGroup.of ((1 : Fin 2), (0 : Fin 2)) *
          PresentedGroup.of (1, 1) * (PresentedGroup.of (1, 0))⁻¹ *
            (PresentedGroup.of (1, 1))⁻¹ := by
        rw [← hCB, show orientableWord (0 + 1) = ⁅(FreeGroup.of (0, 0) : FreeGroup (Fin 1 × Fin 2)),
          FreeGroup.of (0, 1)⁆ by simp [orientableWord]]
        simp [sideB, PresentedGroup.of, commutatorElement_def, map_mul, map_inv]
      rw [show jB = -jA + 1 by omega, _root_.zpow_add_one, _root_.inv_zpow', neg_neg, hc]
      simp [hyperellipticImage, sideB, PresentedGroup.of, mul_assoc]

omit hA hB in
/-- **Endomorphisms fixing the traces of twisted representations.**  They are inner, or in genus
two for `n = 2` inner after the hyperelliptic involution. -/
theorem exists_conj_or_hyperelliptic :
    (∃ v, ∀ x, φ x = v * x * v⁻¹) ∨
      (p = 0 ∧ q = 0 ∧
        ∃ v, ∀ r, φ (PresentedGroup.of r) = v * hyperellipticImage r * v⁻¹) := by
  obtain ⟨v, θA, θB, N, hA, hB, hfA, hfB, hNA, hNB⟩ := exists_conj_sides hζ hφ
  set ψ := (MulAut.conj v⁻¹).toMonoidHom.comp φ with hψ
  rcases exists_conj_or_hyperelliptic_of_sides (φ := ψ) hζ (hφ.conj _)
      (fun a => by simp [hψ, hA]) (fun b => by simp [hψ, hB]) hfA hfB hNA hNB with
    ⟨u, hu⟩ | ⟨hp, hq, u, hu⟩
  · refine .inl ⟨v * u, fun x => ?_⟩
    have := hu x
    simp only [hψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      inv_inv] at this
    rw [show φ x = v * (v⁻¹ * φ x * v) * v⁻¹ by group, this]
    group
  · refine .inr ⟨hp, hq, v * u, fun r => ?_⟩
    have := hu r
    simp only [hψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      inv_inv] at this
    rw [show φ (PresentedGroup.of r) = v * (v⁻¹ * φ (PresentedGroup.of r) * v) * v⁻¹ by group,
      this]
    group

end LowDimensionalTopology.SUn
