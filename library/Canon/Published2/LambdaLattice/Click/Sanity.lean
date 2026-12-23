/-
Tests of the one-click rotation of a λ-lattice.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.HalfTurn.ClickRotation
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Published2.LambdaLattice.Click
import Canon.Published2.LambdaLattice.TwoShift.Sanity

/-!
# Tests of the one-click rotation of a λ-lattice

The rotation is characterised by a relation without expectations. It preserves the inner product of
the trace, it has the expected values on parallel strings and on a cup with a cap, and with the
adjoints in between it is its own inverse. In the tensor λ-lattice a click transposes the matrices
of one site. That `k` clicks make half a turn is tested together with the reflection.
-/

namespace Published2.LambdaLattice.ClickTest

open _root_.LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {i k : ℕ} (hk : 1 ≤ k)

private theorem coe_click (y : L.alg (i + 1) (i + k + 1)) : (click L i hk y : 𝔄) =
    (L.modulus : ℂ) ^ (k - 1) • SmallIndexSubfactors.click L i k y := by
  rw [SmallIndexSubfactors.click_apply, smul_smul, ← pow_add, show k - 1 + 2 = k + 1 by omega]
  rfl

/-- The relation that characterises the rotation: `y` meets a word of Jones projections. -/
theorem click_mul_e (y : L.alg (i + 1) (i + k + 1)) :
    (click L i hk y : 𝔄) * L.e (i + k) =
      (L.modulus : ℂ) ^ (k - 1) •
        ((y : 𝔄) * ((List.range k).map fun r => L.e (i + r + 1)).prod) := by
  have h : ∀ m, ((List.range m).map fun r => L.e (i + r + 1)).prod = L.asc i m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ, ih, L.asc_succ]
  rw [coe_click, smul_mul_assoc, SmallIndexSubfactors.click_mul_e hk y.2, h]

/-- The relation determines the rotation. -/
theorem eq_click (y : L.alg (i + 1) (i + k + 1)) (x : L.alg i (i + k))
    (h : (x : 𝔄) * L.e (i + k) =
      (L.modulus : ℂ) ^ (k - 1) • ((y : 𝔄) * ((List.range k).map fun r => L.e (i + r + 1)).prod)) :
    x = click L i hk y := by
  have hd : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
  have h1 := congrArg (L.cond i (i + k)) (h.trans (click_mul_e hk y).symm)
  rw [L.cond_mul_of_mem_left x.2, L.cond_mul_of_mem_left (click L i hk y).2,
    L.cond_e i (i + k) (by omega), mul_smul_comm, mul_smul_comm, mul_one, mul_one] at h1
  exact Subtype.ext (smul_right_injective 𝔄 L.inv_modulus_sq_ne_zero h1)

private theorem star_pow_modulus (m : ℕ) :
    star ((L.modulus : ℂ) ^ m) = (L.modulus : ℂ) ^ m := by
  simp [Complex.conj_ofReal]

private theorem pow_modulus_mul (m : ℕ) :
    (L.modulus : ℂ) ^ m * (L.modulus : ℂ) ^ m * ((L.modulus : ℂ)⁻¹ ^ 2) ^ m = 1 := by
  have hd : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
  rw [← mul_pow, ← mul_pow, inv_pow, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hd), one_pow]

/-- The rotation preserves the inner product of the trace. -/
theorem tr_star_click_mul_click (y y' : L.alg (i + 1) (i + k + 1)) :
    L.tr (star (click L i hk y : 𝔄) * click L i hk y') = L.tr (star (y : 𝔄) * y') := by
  rw [coe_click, coe_click, star_smul, star_pow_modulus, smul_mul_smul_comm, map_smul,
    SmallIndexSubfactors.tr_star_click_mul_click hk y.2 y'.2, smul_eq_mul, ← mul_assoc,
    pow_modulus_mul, one_mul]

/-- The unit, that is `k` parallel strings, is turned into a multiple of a word of `k - 1` Jones
projections. -/
theorem click_one : (click L i hk 1 : 𝔄) =
    (L.modulus : ℂ) ^ (k - 1) • ((List.range (k - 1)).map fun r => L.e (i + r + 1)).prod := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h : ((List.range m).map fun r => L.e (i + r + 1)).prod ∈ L.alg i (i + (m + 1)) :=
    list_prod_mem fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      have := List.mem_range.1 hr
      exact L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem (i + r + 1) (by omega))
  refine congrArg Subtype.val (eq_click hk 1 ⟨_, (L.alg i (i + (m + 1))).smul_mem h _⟩ ?_).symm
  simp [List.range_succ, add_assoc]

/-- Two strings: a cup and a cap are turned into the unit. -/
theorem click_e : click L i one_le_two ⟨(L.modulus : ℂ) • L.e (i + 2),
    (L.alg (i + 1) (i + 2 + 1)).smul_mem (L.e_mem (i + 2) (by omega)) _⟩ = 1 := by
  have hd : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
  refine (eq_click one_le_two _ _ ?_).symm
  have h := L.e_succ_mul_e_mul_e_succ (i + 1) (by omega)
  simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Nat.add_zero, smul_mul_assoc, ← mul_assoc, OneMemClass.coe_one, one_mul]
  rw [show i + 2 = i + 1 + 1 from rfl, h, smul_smul, smul_smul, inv_pow, show 2 - 1 = 1 from rfl,
    pow_one, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hd), one_smul]

/-- The adjoint `x` of a rotated element, moved on by the 2-shift and rotated, is the adjoint of the
element. -/
theorem click_star_click (y : L.alg (0 + 1) (0 + k + 1))
    (x : L.toCommutingSquareLattice.alg 0 (0 + k)) (hx : (x : 𝔄) = star (click L 0 hk y : 𝔄))
    (z : L.alg (1 + 1) (1 + k + 1))
    (hz : (z : 𝔄) = twoShift L.toCommutingSquareLattice (Nat.le_add_right 0 k) x) :
    (click L 1 hk z : 𝔄) = star (y : 𝔄) := by
  have hy : (y : 𝔄) ∈ L.alg 1 (k + 1) := by simpa using y.2
  rw [coe_click, hz, TwoShiftSanity.twoShift_eq_shift (Nat.le_add_right 0 k) x, hx, coe_click,
    star_smul, star_pow_modulus, L.shift_smul, map_smul,
    FarTopology.Subfactor.click_shift_star_click hk hy, smul_smul, smul_smul, pow_modulus_mul,
    one_smul]

open TensorTower in
/-- In the tensor λ-lattice a click turns a matrix unit of one site into the transposed matrix unit
of the site before. -/
theorem click_siteUnit (n : ℕ) [NeZero n] (a b : Fin n)
    (y : (tensorLattice n).alg (i + 1) (i + 1 + 1))
    (hy : (y : TensorTower n) = siteUnit (i + 1) a b) :
    (click (tensorLattice n) i le_rfl y : TensorTower n) = siteUnit i b a := by
  have hm : siteUnit i b a ∈ (tensorLattice n).alg i (i + 1) := by
    change siteUnit i b a ∈ loc n (Finset.Ico i (i + 1))
    rw [Nat.Ico_succ_singleton]
    exact siteUnit_mem_loc i b a
  refine congrArg Subtype.val (eq_click le_rfl y ⟨siteUnit i b a, hm⟩ ?_).symm
  have he : (tensorLattice n).e (i + 1) = jonesAt i (i + 1) := jones_of_pos (Nat.le_add_left 1 i)
  simp only [Nat.sub_self, pow_zero, one_smul, List.range_one, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Nat.add_zero, hy, he, jonesAt, mul_smul_comm,
    siteUnit_mul_pairSum_transpose (Nat.lt_succ_self i).ne]

end Published2.LambdaLattice.ClickTest
