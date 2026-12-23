/-
Tests of the Young–Jucys–Murphy braids.
-/
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Braid.PureGenerators
import Canon.Published3.Braid.JucysMurphy
import Canon.Published3.Hecke.JucysMurphy.Sanity

/-!
# Tests of the Young–Jucys–Murphy braids

* Values: the braid of the first strand is trivial, that of the second strand is `σ₀²`, and on four
  strands that of the last strand is `σ₂ σ₁ σ₀ σ₀ σ₁ σ₂`.
* The recursion `D_(k+1) = σ_k D_k σ_k`.
* The braid of the strand `k` is pure and is the product of the `k` full twists of this strand with
  the strands before it; it has `2 k` crossings, so that it is not trivial for `k ≠ 0`.
* The braids commute with each other and with the crossings that do not move their strand, and the
  full twist is their product.
* Their images in the Hecke algebra are its Jucys–Murphy elements.
-/

namespace Published3.BraidSanity

open Published3.Braid _root_.Braid _root_.Braid.BraidGroup

variable {n : ℕ}

/-- The first strand has no strand before it. -/
theorem jucysMurphy_zero : jucysMurphy (0 : Fin (n + 1)) = 1 :=
  mul_one 1

/-- The recursion: the strand `k + 1` runs around the strands `0, …, k`. -/
theorem jucysMurphy_succ (k : Fin (n - 1)) :
    jucysMurphy (⟨k + 1, by omega⟩ : Fin n) =
      σ k * jucysMurphy (⟨k, by omega⟩ : Fin n) * σ k := by
  rw [jucysMurphy, jucysMurphy, Garside.descRun_succ, Garside.ascRun_succ, Nat.zero_add, σNat_val]
  group

/-- The second strand runs around the first one: a full twist of two strands. -/
theorem jucysMurphy_one (i : Fin (n - 1)) (hi : i.val = 0) :
    jucysMurphy (⟨i + 1, by omega⟩ : Fin n) = σ i ^ 2 := by
  have h0 : jucysMurphy (⟨i, by omega⟩ : Fin n) = 1 := by
    simp only [hi]
    exact mul_one 1
  rw [jucysMurphy_succ, h0, mul_one, sq]

/-- The last of four strands runs around the three others. -/
theorem jucysMurphy_three : jucysMurphy (3 : Fin 4) =
    σ (2 : Fin 3) * σ (1 : Fin 3) * σ (0 : Fin 3) * σ (0 : Fin 3) * σ (1 : Fin 3) *
      σ (2 : Fin 3) :=
  rfl

/-- Induction on the strand. -/
private theorem strand_induction {P : Fin n → Prop} (h0 : ∀ h : 0 < n, P ⟨0, h⟩)
    (hs : ∀ k : Fin (n - 1), P ⟨k, by omega⟩ → P ⟨k + 1, by omega⟩) : ∀ k, P k
  | ⟨0, h⟩ => h0 h
  | ⟨k + 1, h⟩ => hs ⟨k, by omega⟩ (strand_induction h0 hs ⟨k, by omega⟩)

/-- The braid is pure: every strand comes back to its place. -/
theorem jucysMurphy_mem_pureBraidGroup (k : Fin n) : jucysMurphy k ∈ PureBraidGroup n := by
  induction k using strand_induction with
  | h0 h => exact (congrArg (· ∈ PureBraidGroup n) (mul_one 1)).mpr (one_mem _)
  | hs k ih =>
    rw [jucysMurphy_succ]
    have h := mul_mem ((inferInstance : (PureBraidGroup n).Normal).conj_mem _ ih (σ k))
      (PureBraidGroup.σ_sq_mem k)
    rwa [sq, ← mul_assoc, inv_mul_cancel_right] at h

/-- The strand makes a full twist with each of the strands before it, one after the other. -/
theorem jucysMurphy_eq_prod_A (k : Fin n) : jucysMurphy k =
    (List.ofFn fun j : Fin k => PureBraidGroup.A (⟨j, by omega⟩ : Fin n) k).prod := by
  induction k using strand_induction with
  | h0 h => exact mul_one 1
  | hs k ih =>
    have hk : k.val + 1 < n := by omega
    have h : List.ofFn (fun j : Fin (k + 1) => PureBraidGroup.A (⟨j, by omega⟩ : Fin n)
        ⟨k + 1, by omega⟩) = (List.ofFn fun j : Fin k => PureBraidGroup.A (⟨j, by omega⟩ : Fin n)
        ⟨k, by omega⟩).map (MulAut.conj (σ k)) ++ [σ k ^ 2] := by
      rw [List.ofFn_succ', List.map_ofFn, List.concat_eq_append, ← PureBraidGroup.A_adjacent]
      congr 2
      funext j
      exact PureBraidGroup.A_succ_right (s := (⟨j, by omega⟩ : Fin n)) (t := ⟨k, by omega⟩) j.2 hk
    change _ = (List.ofFn (fun j : Fin (k + 1) => PureBraidGroup.A (⟨j, by omega⟩ : Fin n)
      ⟨k + 1, by omega⟩)).prod
    rw [h, List.prod_append, ← map_list_prod, ← ih, jucysMurphy_succ, MulAut.conj_apply,
      List.prod_singleton]
    group

/-- The braid has two crossings for each of the strands before the strand `k`. -/
theorem exponentSum_jucysMurphy (k : Fin n) :
    exponentSum n (jucysMurphy k) = Multiplicative.ofAdd (2 * (k : ℤ)) := by
  induction k using strand_induction with
  | h0 h => exact (congrArg _ (mul_one 1)).trans (map_one _)
  | hs k ih =>
    have h : exponentSum n (σ k) = Multiplicative.ofAdd 1 := lift_σ _ _ _ k
    rw [jucysMurphy_succ, map_mul, map_mul, ih, h, ← ofAdd_add, ← ofAdd_add]
    congr 1
    push_cast
    ring

/-- Apart from the first one, the braids are not trivial. -/
theorem jucysMurphy_ne_one {k : Fin n} (hk : k.val ≠ 0) : jucysMurphy k ≠ 1 := by
  intro h
  have h' := exponentSum_jucysMurphy k
  rw [h, map_one, ← ofAdd_zero] at h'
  have := Multiplicative.ofAdd.injective h'
  omega

/-- The braid of the strand `k` commutes with every crossing of the strands before it. -/
theorem commute_jucysMurphy_σ (k : Fin n) (i : Fin (n - 1)) (hi : i.val + 1 < k) :
    Commute (jucysMurphy k) (σ i) := by
  have h := (artinFamily_σNat n).commute_jucysMurphy (a := 0) (k := k) (i := i) (Nat.zero_le _)
    (by omega) (by omega)
  rwa [σNat_val] at h

/-- The braid of the strand `k` commutes with every crossing of the strands behind it. -/
theorem commute_jucysMurphy_σ_of_lt (k : Fin n) (i : Fin (n - 1)) (hi : k.val < i) :
    Commute (jucysMurphy k) (σ i) := by
  have h (j : ℕ) (_ : 0 ≤ j) (hj : j < 0 + k) : Commute (σ i) (σNat n j) := by
    rw [← σNat_val i]
    exact ((artinFamily_σNat n).comm j i (by omega) i.isLt).symm
  exact ((Garside.commute_descRun h).mul_right (Garside.commute_ascRun h)).symm

/-- It does not commute with a crossing that moves the strand `k`: three strands. -/
theorem not_commute_jucysMurphy_σ : ¬ Commute (jucysMurphy (1 : Fin 3)) (σ (n := 3) 1) := fun h => by
  have h1 : jucysMurphy (1 : Fin 3) = PureBraidGroup.A 0 1 := by
    refine (jucysMurphy_eq_prod_A 1).trans ?_
    exact List.prod_singleton
  have h2 : PureBraidGroup.A (0 : Fin 3) 2 = σ 1 * PureBraidGroup.A 0 1 * (σ 1)⁻¹ :=
    PureBraidGroup.A_succ_right (s := (0 : Fin 3)) (t := 1) (by decide) (by decide)
  rw [← h1, ← h.eq, mul_inv_cancel_right, h1] at h2
  exact PureBraidGroup.A_castSucc_last_notMem_range_inclSucc (0 : Fin 2)
    ⟨⟨PureBraidGroup.A 0 1, PureBraidGroup.A_mem _ _⟩,
      (PureBraidGroup.inclSucc_mk_A _ _).trans (Subtype.ext h2.symm)⟩

/-- The Young–Jucys–Murphy braids commute with each other. -/
theorem commute_jucysMurphy (j k : Fin n) : Commute (jucysMurphy j) (jucysMurphy k) := by
  wlog h : j < k generalizing j k
  · rcases eq_or_lt_of_not_gt h with h | h
    · exact h ▸ Commute.refl _
    · exact (this k j h).symm
  have h' (i : ℕ) (_ : 0 ≤ i) (hi : i < 0 + j) : Commute (jucysMurphy k) (σNat n i) := by
    have := commute_jucysMurphy_σ k ⟨i, by omega⟩ (by simp; omega)
    rwa [← σNat_val] at this
  exact ((Garside.commute_descRun h').mul_right (Garside.commute_ascRun h')).symm

/-- The full twist of all strands is the product of the Young–Jucys–Murphy braids. -/
theorem garside_sq_eq_prod (n : ℕ) :
    garside n ^ 2 = (List.ofFn fun k : Fin n => jucysMurphy k).prod := by
  have h (m : ℕ) (hm : m ≤ n - 1) : Garside.halfTwist (σNat n) m ^ 2 =
      (List.ofFn fun k : Fin (m + 1) => Garside.jucysMurphy (σNat n) 0 k).prod := by
    induction m with
    | zero => simp [Garside.halfTwist, Garside.jucysMurphy]
    | succ m ih =>
      rw [(artinFamily_σNat n).halfTwist_succ_sq hm, ih (by omega), List.ofFn_succ' (n := m + 1),
        List.concat_eq_append, List.prod_append, List.prod_singleton]
      rfl
  cases n with
  | zero => exact one_pow 2
  | succ n =>
    rw [garside_eq_halfTwist]
    exact h n le_rfl

/-- The image of the Young–Jucys–Murphy braid of a strand in the Hecke algebra is the Jucys–Murphy
element of the strand. -/
theorem braidHom_jucysMurphy {R : Type*} [CommRing R] (a b : R) [Invertible b] (k : Fin n) :
    HeckeAlgebraB.braidHom a b n (jucysMurphy k) = heckeJucysMurphy a b k := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (congrArg _ jucysMurphy_zero).trans
      ((map_one _).trans (HeckeJucysMurphySanity.heckeJucysMurphy_zero a b hk).symm)
  | succ k ih =>
    rw [HeckeJucysMurphySanity.heckeJucysMurphy_succ, ← ih, ← HeckeAlgebraB.braidHom_σ, ← map_mul,
      ← map_mul]
    exact congrArg _ (jucysMurphy_succ ⟨k, by omega⟩)

end Published3.BraidSanity
