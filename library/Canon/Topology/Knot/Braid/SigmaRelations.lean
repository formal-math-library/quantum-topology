import Canon.Topology.Knot.Braid.Permutation

noncomputable section

universe u

namespace BraidGroup

variable {n : ℕ}

/-- The braid relation of the pair `(i, j)` read off the presentation. -/
theorem sigma_braidWord_eq (i j : Fin (n - 1)) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map sigma).prod =
      ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map sigma).prod := by
  have rel := PresentedGroup.one_of_mem
    (rels := (CoxeterMatrix.A (n - 1)).braidRelationsSet) ⟨(i, j), rfl⟩
  simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
    map_list_prod, List.map_map] at rel
  exact mul_inv_eq_one.1 rel

/-- Far generators commute: `σ_i σ_j = σ_j σ_i` for `i + 1 < j`. -/
theorem sigma_commute_of_lt (i j : Fin (n - 1)) (h : i.val + 1 < j.val) :
    Commute (sigma i) (sigma j) := by
  have hm : CoxeterMatrix.A (n - 1) i j = 2 := by
    show (if _ then 1 else _) = 2
    rw [if_neg (fun e => by subst e; omega), if_neg (by omega)]
  have := sigma_braidWord_eq i j
  simp only [CoxeterSystem.braidWord, hm, (CoxeterMatrix.A (n - 1)).symmetric j i,
    CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
  exact this

/-- Adjacent generators satisfy the braid relation `σ_i σ_j σ_i = σ_j σ_i σ_j` (`i + 1 = j`). -/
theorem sigma_braid_of_succ (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j := by
  have hm : CoxeterMatrix.A (n - 1) i j = 3 := by
    show (if _ then 1 else _) = 3
    rw [if_neg (fun e => by subst e; omega), if_pos (Or.inr h)]
  have := sigma_braidWord_eq i j
  simp only [CoxeterSystem.braidWord, hm, (CoxeterMatrix.A (n - 1)).symmetric j i,
    CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
  rw [mul_assoc, mul_assoc]
  exact this.symm

/-- `sigmaOfNat` in range is `sigma`. -/
theorem sigmaOfNat_of_lt (k : ℕ) (h : k < n - 1) : (sigmaOfNat k : BraidGroup n) = sigma ⟨k, h⟩ :=
  dif_pos h

/-- `sigmaOfNat` out of range is `1`. -/
theorem sigmaOfNat_of_le (k : ℕ) (h : n - 1 ≤ k) : (sigmaOfNat k : BraidGroup n) = 1 :=
  dif_neg (by omega)

/-- `sigmaOfNat a` and `sigmaOfNat b` commute when `a + 1 < b`, in range or not. -/
theorem sigmaOfNat_commute (a b : ℕ) (h : a + 1 < b) :
    Commute (sigmaOfNat a : BraidGroup n) (sigmaOfNat b) := by
  by_cases ha : a < n - 1
  · by_cases hb : b < n - 1
    · rw [sigmaOfNat_of_lt a ha, sigmaOfNat_of_lt b hb]
      exact sigma_commute_of_lt _ _ h
    · rw [sigmaOfNat_of_le b (by omega)]
      exact Commute.one_right _
  · rw [sigmaOfNat_of_le a (by omega)]
    exact Commute.one_left _

/-- `sigmaOfNat a` and `sigmaOfNat b` commute when `|a - b| ≥ 2`. -/
theorem sigmaOfNat_commute' (a b : ℕ) (h : a + 1 < b ∨ b + 1 < a) :
    Commute (sigmaOfNat a : BraidGroup n) (sigmaOfNat b) := by
  rcases h with h | h
  · exact sigmaOfNat_commute a b h
  · exact (sigmaOfNat_commute b a h).symm

/-- The braid relation for `sigmaOfNat`, `b = a + 1` in range. -/
theorem sigmaOfNat_braid (a b : ℕ) (hab : a + 1 = b) (hb : b < n - 1) :
    (sigmaOfNat a : BraidGroup n) * sigmaOfNat b * sigmaOfNat a =
      sigmaOfNat b * sigmaOfNat a * sigmaOfNat b := by
  rw [sigmaOfNat_of_lt a (by omega), sigmaOfNat_of_lt b hb]
  exact sigma_braid_of_succ _ _ hab

/-- Far commutation with a right factor `x`. -/
theorem sigmaOfNat_commute_tail (a b : ℕ) (h : a + 1 < b) (x : BraidGroup n) :
    sigmaOfNat a * (sigmaOfNat b * x) = sigmaOfNat b * (sigmaOfNat a * x) := by
  rw [← mul_assoc, (sigmaOfNat_commute a b h).eq, mul_assoc]

/-- The braid relation with a right factor `x`. -/
theorem sigmaOfNat_braid_tail (a b : ℕ) (hab : a + 1 = b) (hb : b < n - 1) (x : BraidGroup n) :
    sigmaOfNat a * (sigmaOfNat b * (sigmaOfNat a * x)) =
      sigmaOfNat b * (sigmaOfNat a * (sigmaOfNat b * x)) := by
  rw [← mul_assoc, ← mul_assoc, sigmaOfNat_braid a b hab hb, mul_assoc, mul_assoc]

/-- A map of the generators of `B_n` into a group that satisfies the far commutations and the
adjacent braid relations kills every relation of the presentation: the premise of `toGroup`. -/
theorem lift_braidRelation_eq_one {G : Type u} [Group G] (f : Fin (n - 1) → G)
    (hc : ∀ i j : Fin (n - 1), i.val + 1 < j.val → f i * f j = f j * f i)
    (hb : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    ∀ r ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet, FreeGroup.lift f r = 1 := by
  have key : ∀ i j : Fin (n - 1), i.val < j.val →
      ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map f).prod =
        ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map f).prod := by
    intro i j h
    rcases Nat.lt_or_ge (i.val + 1) j.val with h' | h'
    · have hm : CoxeterMatrix.A (n - 1) i j = 2 := by
        show (if _ then 1 else _) = 2
        rw [if_neg (fun e => by subst e; omega), if_neg (by omega)]
      simp only [CoxeterSystem.braidWord, hm, (CoxeterMatrix.A (n - 1)).symmetric j i,
        CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact hc i j h'
    · have h'' : i.val + 1 = j.val := by omega
      have hm : CoxeterMatrix.A (n - 1) i j = 3 := by
        show (if _ then 1 else _) = 3
        rw [if_neg (fun e => by subst e; omega), if_pos (Or.inr h'')]
      simp only [CoxeterSystem.braidWord, hm, (CoxeterMatrix.A (n - 1)).symmetric j i,
        CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [← mul_assoc, ← mul_assoc]
      exact (hb i j h'').symm
  rintro _ ⟨⟨i, j⟩, rfl⟩
  simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
    map_list_prod, List.map_map]
  simp only [Function.comp_def, FreeGroup.lift_apply_of]
  rw [mul_inv_eq_one]
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact key i j h
  · rw [Fin.ext h]
  · exact (key j i h).symm

/-- Strands added on the right at the level of braid groups: `σ_i ↦ σ_i`, `B_n →* B_N` (`n ≤ N`).
On pure braids it is `addStrands n 0 N` (the bridge `AddStrandsPad`, a named statement). -/
def padRight (n N : ℕ) (h : n ≤ N) : BraidGroup n →* BraidGroup N :=
  PresentedGroup.toGroup (f := fun i : Fin (n - 1) => (sigmaOfNat i : BraidGroup N)) <|
    lift_braidRelation_eq_one _ (fun i j hij => (sigmaOfNat_commute _ _ hij).eq)
      (fun i j hij => sigmaOfNat_braid _ _ hij (by omega))

/-- `padRight` on a generator. -/
theorem padRight_sigma (n N : ℕ) (h : n ≤ N) (i : Fin (n - 1)) :
    padRight n N h (sigma i) = sigmaOfNat i :=
  PresentedGroup.toGroup.of _

end BraidGroup
