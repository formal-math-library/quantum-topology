import Canon.Published.Braid.FullTwist
import Canon.Lemmas.Braid.GarsideDivisors
import Canon.Lemmas.Braid.GarsideValues

/-!
# Values and properties of the full twist on a block of strands
-/

namespace Published.Braid

open _root_.Braid

/-! ### Values -/

/-- On all the strands the full twist is the square of the Garside element. -/
theorem fullTwist_all (j : ℕ) (h : 0 + j < j + 1) : fullTwist 0 j h = garside (j + 1) ^ 2 := by
  rw [fullTwist, BraidGroup.shiftHom_zero_self]

/-- A single strand is not twisted. -/
theorem fullTwist_single {n : ℕ} (a : ℕ) (h : a + 0 < n) : fullTwist a 0 h = 1 := by
  have h1 : garside (0 + 1) = 1 := rfl
  rw [fullTwist, h1, map_one, one_pow]

/-- The full twist of two neighbouring strands is the square of their crossing. -/
theorem fullTwist_pair {n : ℕ} (a : ℕ) (h : a + 1 < n) :
    fullTwist a 1 h = BraidGroup.σ ⟨a, by omega⟩ ^ 2 := by
  have h1 : garside (1 + 1) = BraidGroup.σ 0 := rfl
  rw [fullTwist, h1, BraidGroup.shiftHom_σ]
  rfl

/-- The full twist of three neighbouring strands is the third power of the product of their two
crossings. -/
theorem fullTwist_triple {n : ℕ} (a : ℕ) (h : a + 2 < n) :
    fullTwist a 2 h =
      (BraidGroup.σ ⟨a, by omega⟩ * BraidGroup.σ ⟨a + 1, by omega⟩) ^ 3 := by
  have h1 : garside (2 + 1) = BraidGroup.σ 1 * BraidGroup.σ 0 * BraidGroup.σ 1 := rfl
  have h2 : BraidGroup.shiftHom (N := n) a (n := 2 + 1) (by omega) (BraidGroup.σ 0) =
      BraidGroup.σ ⟨a, by omega⟩ := BraidGroup.shiftHom_σ _ _ _
  have h3 : BraidGroup.shiftHom (N := n) a (n := 2 + 1) (by omega) (BraidGroup.σ 1) =
      BraidGroup.σ ⟨a + 1, by omega⟩ := BraidGroup.shiftHom_σ _ _ _
  have h4 : BraidGroup.σ (n := n) ⟨a, by omega⟩ * BraidGroup.σ ⟨a + 1, by omega⟩ *
      BraidGroup.σ ⟨a, by omega⟩ = BraidGroup.σ ⟨a + 1, by omega⟩ * BraidGroup.σ ⟨a, by omega⟩ *
        BraidGroup.σ ⟨a + 1, by omega⟩ := BraidGroup.σ_braid rfl
  rw [fullTwist, h1, map_mul, map_mul, h2, h3, pow_two]
  nth_rewrite 1 [← h4]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- The full twist of `j + 1` strands has `j * (j + 1)` crossings, counted with sign: every two
of the strands cross twice, positively. -/
theorem toAdd_exponentSum_fullTwist {n : ℕ} (a j : ℕ) (h : a + j < n) :
    Multiplicative.toAdd (BraidGroup.exponentSum n (fullTwist a j h)) = j * (j + 1) := by
  have key (b : BraidGroup (j + 1)) :
      BraidGroup.exponentSum n (BraidGroup.shiftHom a (by omega) b) =
        BraidGroup.exponentSum (j + 1) b := by
    refine (BraidGroup.map_eq_zpow_exponentSum
      ((BraidGroup.exponentSum n).comp (BraidGroup.shiftHom a (by omega)))
      (Multiplicative.ofAdd 1) (fun i => ?_) b).trans ?_
    · rw [MonoidHom.comp_apply, BraidGroup.shiftHom_σ, BraidGroup.exponentSum_σ]
    · rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  have h2 : (j + 1) * (j + 1 - 1) / 2 * 2 = (j + 1) * j := by
    rw [Nat.add_sub_cancel]
    exact Nat.div_mul_cancel (by rw [mul_comm]; exact (Nat.even_mul_succ_self j).two_dvd)
  rw [fullTwist, map_pow, key, toAdd_pow, toAdd_exponentSum_garside, nsmul_eq_mul, mul_comm]
  exact_mod_cast h2.trans (mul_comm _ _)

/-! ### Properties -/

/-- The full twist is a pure braid: every strand returns to its place. -/
theorem toPerm_fullTwist {n : ℕ} (a j : ℕ) (h : a + j < n) :
    BraidGroup.toPerm n (fullTwist a j h) = 1 := by
  rw [fullTwist, ← map_pow]
  refine shiftHom_mem_pureBraidGroup a (by omega) (p := garside (j + 1) ^ 2) ?_
  change BraidGroup.toPerm (j + 1) (garside (j + 1) ^ 2) = 1
  rw [map_pow, toPerm_garside]
  ext i
  simp [pow_two]

/-- The full twist of a block commutes with every braid of the strands of the block. -/
theorem commute_fullTwist_block {n : ℕ} (a j : ℕ) (h : a + j < n) (β : BraidGroup (j + 1)) :
    Commute (fullTwist a j h) (BraidGroup.shiftHom a (by omega) β) := by
  rw [fullTwist, ← map_pow]
  exact Commute.map (Subgroup.mem_center_iff.1 (garside_sq_mem_center (j + 1)) β).symm _

/-- The full twist of a block commutes with the crossings of the strands on either side of the
block. -/
theorem commute_fullTwist_σ {n : ℕ} (a j : ℕ) (h : a + j < n) (i : Fin (n - 1))
    (hi : i.val + 1 < a ∨ a + j < i.val) : Commute (fullTwist a j h) (BraidGroup.σ i) := by
  have hi' := i.isLt
  have h1 : BraidGroup.σ i = BraidGroup.shiftHom (N := n) i.val (n := 2) (by omega)
      (BraidGroup.σ (0 : Fin 1)) := (BraidGroup.shiftHom_σ i.val (n := 2) (by omega) 0).symm
  rw [h1, fullTwist, ← map_pow]
  rcases hi with hi | hi
  · exact (commute_shiftHom _ _ (by omega) _ _).symm
  · exact commute_shiftHom _ _ (by omega) _ _

/-- The full twist of a block of at least two strands, but not of all the strands, is not
central. -/
theorem fullTwist_notMem_center {n : ℕ} (a j : ℕ) (h : a + j < n) (hj : 0 < j) (hn : j + 1 < n) :
    fullTwist a j h ∉ Subgroup.center (BraidGroup n) := by
  rw [center_eq_zpowers_garside_sq (by omega), Subgroup.mem_zpowers_iff]
  rintro ⟨k, hk⟩
  have h1 := toAdd_exponentSum_fullTwist a j h
  have h2 : (n * (n - 1) / 2 : ℕ) * 2 = n * (n - 1) :=
    Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
  rw [← hk, map_zpow, map_pow, toAdd_zpow, toAdd_pow, toAdd_exponentSum_garside, nsmul_eq_mul,
    smul_eq_mul, mul_comm ((2 : ℕ) : ℤ)] at h1
  have h3 : k * ((n * (n - 1) : ℕ) : ℤ) = j * (j + 1) := by rw [← h2]; exact_mod_cast h1
  have h4 : j * (j + 1) < n * (n - 1) :=
    calc j * (j + 1) = (j + 1) * j := mul_comm _ _
      _ < n * (n - 1) := Nat.mul_lt_mul'' hn (by omega)
  have h5 : (j : ℤ) * (j + 1) < ((n * (n - 1) : ℕ) : ℤ) := by exact_mod_cast h4
  have h6 : (0 : ℤ) < j * (j + 1) := by positivity
  rcases le_or_gt k 0 with hk0 | hk0
  · nlinarith
  · nlinarith

end Published.Braid
