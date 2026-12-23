import Canon.Topology.Knot.Braid.PrefixOrder
import Canon.Topology.Knot.Braid.SigmaRelations

namespace BraidGroup.PrefixOrderWitnesses

def wordA {G : Type*} [Monoid G] (s : ℕ → G) (r : ℕ) : G := ((List.range r).map s).prod

def wordD {G : Type*} [Monoid G] (s : ℕ → G) : ℕ → G
  | 0 => 1
  | r + 1 => wordA s (r + 1) * wordD s r

section Abstract

variable {G : Type*} [Group G] {s : ℕ → G} {m : ℕ}

theorem wordA_succ (s : ℕ → G) (r : ℕ) : wordA s (r + 1) = wordA s r * s r := by
  rw [wordA, wordA, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton]

theorem wordA_comm (hfar : ∀ i j, i + 2 ≤ j → j < m → s i * s j = s j * s i)
    {k r : ℕ} (hk : r + 1 ≤ k) (hkm : k < m) : s k * wordA s r = wordA s r * s k := by
  induction r with
  | zero => rw [wordA, List.range_zero, List.map_nil, List.prod_nil, one_mul, mul_one]
  | succ r ih =>
    rw [wordA_succ, ← mul_assoc, ih (by omega), mul_assoc, mul_assoc,
      hfar r k (by omega) hkm]

theorem wordA_mul_letter (hfar : ∀ i j, i + 2 ≤ j → j < m → s i * s j = s j * s i)
    (hbr : ∀ i, i + 2 ≤ m → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1))
    {i r : ℕ} (hi : i + 2 ≤ r) (hrm : r ≤ m) :
    wordA s r * s i = s (i + 1) * wordA s r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.lt_or_ge (i + 2) (r + 1) with h | h
    · rw [wordA_succ, mul_assoc, ← hfar i r (by omega) (by omega), ← mul_assoc,
        ih (by omega) (by omega), mul_assoc]
    · obtain rfl : r = i + 1 := by omega
      have hb : s i * (s (i + 1) * s i) = s (i + 1) * (s i * s (i + 1)) := by
        rw [← mul_assoc, hbr i (by omega), mul_assoc]
      have hc := wordA_comm hfar (k := i + 1) (r := i) (by omega) (by omega)
      rw [wordA_succ, wordA_succ]
      simp only [mul_assoc]
      rw [hb, ← mul_assoc, ← hc, mul_assoc]

theorem wordA_mem {S : Submonoid G} (hs : ∀ k, s k ∈ S) (r : ℕ) : wordA s r ∈ S :=
  S.list_prod_mem fun x hx => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact hs k

theorem wordD_mem {S : Submonoid G} (hs : ∀ k, s k ∈ S) : ∀ r, wordD s r ∈ S
  | 0 => S.one_mem
  | r + 1 => S.mul_mem (wordA_mem hs _) (wordD_mem hs r)

theorem wordD_eq_mul_of_lt (hfar : ∀ i j, i + 2 ≤ j → j < m → s i * s j = s j * s i)
    (hbr : ∀ i, i + 2 ≤ m → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1)) :
    ∀ r, r ≤ m → ∀ i, i < r →
      ∃ x ∈ Submonoid.closure (Set.range s), wordD s r = s i * x
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | r + 1, h, i, hi => by
    have hmem : ∀ k, s k ∈ Submonoid.closure (Set.range s) :=
      fun k => Submonoid.subset_closure ⟨k, rfl⟩
    rcases i with _ | i
    · refine ⟨((List.range r).map fun j => s (j + 1)).prod * wordD s r, ?_, ?_⟩
      · refine Submonoid.mul_mem _ (Submonoid.list_prod_mem _ fun x hx => ?_)
          (wordD_mem hmem r)
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
        exact hmem _
      · show wordA s (r + 1) * wordD s r = _
        rw [wordA, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map,
          mul_assoc]
        rfl
    · obtain ⟨x, hx, hD⟩ := wordD_eq_mul_of_lt hfar hbr r (by omega) i (by omega)
      refine ⟨wordA s (r + 1) * x, Submonoid.mul_mem _ (wordA_mem hmem _) hx, ?_⟩
      show wordA s (r + 1) * wordD s r = _
      rw [hD, ← mul_assoc, wordA_mul_letter hfar hbr (by omega) h, mul_assoc]

end Abstract

def sigmaNat (n k : ℕ) : BraidGroup n := if h : k < n - 1 then sigma ⟨k, h⟩ else 1

theorem sigmaNat_far (n : ℕ) : ∀ i j, i + 2 ≤ j → j < n - 1 →
    sigmaNat n i * sigmaNat n j = sigmaNat n j * sigmaNat n i := by
  intro i j hij hj
  rw [sigmaNat, sigmaNat, dif_pos (by omega), dif_pos hj]
  exact (sigma_commute_of_lt _ _ (show i + 1 < j by omega)).eq

theorem sigmaNat_braid (n : ℕ) : ∀ i, i + 2 ≤ n - 1 →
    sigmaNat n i * sigmaNat n (i + 1) * sigmaNat n i =
      sigmaNat n (i + 1) * sigmaNat n i * sigmaNat n (i + 1) := by
  intro i hi
  rw [sigmaNat, sigmaNat, dif_pos (by omega), dif_pos (by omega)]
  exact sigma_braid_of_succ _ _ rfl

theorem range_filter_add_lt {m j : ℕ} (hj : j ≤ m) :
    (List.range m).filter (fun i => decide (i + j < m)) = List.range (m - j) := by
  have hm : m = (m - j) + j := by omega
  conv_lhs => rw [hm, List.range_add]
  rw [List.filter_append, List.filter_eq_self.2, (List.filter_eq_nil_iff).2, List.append_nil]
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hb
    rw [decide_eq_true_eq]
    omega
  · intro a ha
    rw [List.mem_range] at ha
    rw [decide_eq_true_eq]
    omega

theorem map_range_wordA {G : Type*} [Monoid G] (s : ℕ → G) :
    ∀ m, ((List.range m).map fun j => wordA s (m - j)).prod = wordD s m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons, Nat.sub_zero]
    have h : ((fun j => wordA s (m + 1 - j)) ∘ Nat.succ) = fun j => wordA s (m - j) := by
      funext j
      rw [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_sub_add_right]
    rw [h, map_range_wordA s m]
    rfl

theorem halfTwist_eq_wordD (n : ℕ) : halfTwist n = wordD (sigmaNat n) (n - 1) := by
  have hmap : ∀ L : List (Fin (n - 1)), L.map sigma = (L.map Fin.val).map (sigmaNat n) := by
    intro L
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp_apply, sigmaNat, dif_pos i.isLt]
  have hinner : ∀ j : Fin (n - 1), (((List.finRange (n - 1)).filter
      fun i : Fin (n - 1) => i.val + j.val < n - 1).map sigma).prod =
        wordA (sigmaNat n) (n - 1 - j.val) := by
    intro j
    have hf : ((List.finRange (n - 1)).filter fun i : Fin (n - 1) => i.val + j.val < n - 1).map
        Fin.val = (List.range (n - 1)).filter fun i => decide (i + j.val < n - 1) := by
      rw [← List.map_coe_finRange_eq_range, List.filter_map]
      rfl
    rw [hmap, hf, range_filter_add_lt j.isLt.le]
    rfl
  rw [halfTwist, ← map_range_wordA, ← List.map_coe_finRange_eq_range, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun j _ => hinner j)

theorem sigma_prefixLE_halfTwist {n : ℕ} (i : Fin (n - 1)) :
    PrefixLE (sigma i) (halfTwist n) := by
  obtain ⟨x, hx, h⟩ :=
    wordD_eq_mul_of_lt (sigmaNat_far n) (sigmaNat_braid n) (n - 1) le_rfl i.val i.isLt
  have hs : sigmaNat n i.val = sigma i := by rw [sigmaNat, dif_pos i.isLt]
  have hle : Submonoid.closure (Set.range (sigmaNat n)) ≤
      MonoidHom.mrange (ArtinPositiveMonoid.toBraidGroup (n := n)) :=
    Submonoid.closure_le.2 (by
      rintro _ ⟨k, rfl⟩
      unfold sigmaNat
      split
      · rename_i hk
        exact MonoidHom.mem_mrange.2 ⟨PresentedMonoid.of _ ⟨k, hk⟩, rfl⟩
      · exact Submonoid.one_mem _)
  obtain ⟨c, hc⟩ := MonoidHom.mem_mrange.1 (hle hx)
  exact ⟨c, by rw [hc, ← hs, ← h, halfTwist_eq_wordD]⟩

theorem sigma_prefixLE_halfTwist_forall :
    ∀ n : ℕ, ∀ i : Fin (n - 1), PrefixLE (sigma i) (halfTwist n) :=
  fun _ i => sigma_prefixLE_halfTwist i

theorem prefixLE_sigma_one_halfTwist_four :
    PrefixLE (sigma (n := 4) ⟨1, by decide⟩) (halfTwist 4) :=
  sigma_prefixLE_halfTwist _

end BraidGroup.PrefixOrderWitnesses
