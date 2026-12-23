import Canon.Topology.Knot.Braid.PositiveMonoid
import Canon.Lemmas.BraidGroup.ArtinMonoid

/-!
# Tests for Artin's positive braid monoid

The relation between positive words, the presented monoid `B_n^+`, its homomorphism to the braid
group and the submonoid of positive braids are tested on small numbers of strands, against
Garside's embedding theorem, and against the presentation of the same monoid over the braid
group of Artin's presentation (`Braid.PositiveBraidMonoid`, `Braid.positiveSubmonoid`).
-/

namespace BraidGroup.PositiveMonoidSanity

open ArtinPositiveMonoid

variable {n : ℕ}

/-! ### The relation between positive words -/

/-- The relation is the one that presents `Braid.PositiveBraidMonoid`. -/
theorem artinRelation_iff (u v : FreeMonoid (Fin (n - 1))) :
    ArtinRelation u v ↔ Braid.artinMonoidRel n u v :=
  artinRelation_iff_artinMonoidRel

/-- On four strands `σ₁ σ₃` is related to `σ₃ σ₁`; each relation is listed in one direction
only, so `σ₃ σ₁` is not related to `σ₁ σ₃`. -/
theorem artinRelation_far_four :
    ArtinRelation (n := 4) (FreeMonoid.of 0 * FreeMonoid.of 2)
        (FreeMonoid.of 2 * FreeMonoid.of 0) ∧
      ¬ ArtinRelation (n := 4) (FreeMonoid.of 2 * FreeMonoid.of 0)
        (FreeMonoid.of 0 * FreeMonoid.of 2) := by
  refine ⟨.commute 0 2 (by decide), fun h => ?_⟩
  rcases artinRelation_iff_artinMonoidRel.1 h with ⟨i, j, hij, h1, -⟩ | ⟨i, j, -, h1, -⟩
  · have h2 := congrArg FreeMonoid.toList h1
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.cons.injEq, and_true] at h2
    obtain ⟨rfl, rfl⟩ := h2
    revert hij
    decide
  · have h2 := congrArg FreeMonoid.length h1
    simp [FreeMonoid.length_mul] at h2

/-- On three strands `σ₁ σ₂ σ₁` is related to `σ₂ σ₁ σ₂`, and the neighbours `σ₁`, `σ₂` get no
commutation relation. -/
theorem artinRelation_braid_three :
    ArtinRelation (n := 3) (FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 0)
        (FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 1) ∧
      ¬ ArtinRelation (n := 3) (FreeMonoid.of 0 * FreeMonoid.of 1)
        (FreeMonoid.of 1 * FreeMonoid.of 0) := by
  refine ⟨.braid 0 1 rfl, fun h => ?_⟩
  rcases artinRelation_iff_artinMonoidRel.1 h with ⟨i, j, hij, -, -⟩ | ⟨i, j, -, h1, -⟩
  · omega
  · have h2 := congrArg FreeMonoid.length h1
    simp [FreeMonoid.length_mul] at h2

/-- There is no relation on two strands. -/
theorem artinRelation_two (u v : FreeMonoid (Fin (2 - 1))) : ¬ ArtinRelation (n := 2) u v := by
  intro h
  rcases artinRelation_iff_artinMonoidRel.1 h with ⟨i, j, hij, -, -⟩ | ⟨i, j, hij, -, -⟩ <;> omega

/-- Related words have the same number of letters. -/
theorem artinRelation_length (u v : FreeMonoid (Fin (n - 1))) (h : ArtinRelation u v) :
    u.length = v.length :=
  h.length_eq

/-! ### The monoid -/

/-- The braid relation holds in `B_3^+`, and its two generators do not commute. -/
theorem braid_three :
    (PresentedMonoid.of ArtinRelation 0 * PresentedMonoid.of ArtinRelation 1 *
        PresentedMonoid.of ArtinRelation 0 : ArtinPositiveMonoid 3) =
      PresentedMonoid.of ArtinRelation 1 * PresentedMonoid.of ArtinRelation 0 *
        PresentedMonoid.of ArtinRelation 1 ∧
    (PresentedMonoid.of ArtinRelation 0 * PresentedMonoid.of ArtinRelation 1 :
        ArtinPositiveMonoid 3) ≠
      PresentedMonoid.of ArtinRelation 1 * PresentedMonoid.of ArtinRelation 0 := by
  refine ⟨of_braid rfl, fun h => sigma_zero_mul_sigma_one_ne ?_⟩
  have h1 := congrArg toBraidGroup h
  rw [map_mul, map_mul] at h1
  exact h1

/-- Far commutation holds in `B_4^+`: `σ₁ σ₃ = σ₃ σ₁`. -/
theorem far_comm_four :
    (PresentedMonoid.of ArtinRelation 0 * PresentedMonoid.of ArtinRelation 2 :
        ArtinPositiveMonoid 4) =
      PresentedMonoid.of ArtinRelation 2 * PresentedMonoid.of ArtinRelation 0 ∧
    (PresentedMonoid.of ArtinRelation 0 : ArtinPositiveMonoid 4) ≠
      PresentedMonoid.of ArtinRelation 2 := by
  refine ⟨of_comm (by decide), fun h => ?_⟩
  have h1 := congrArg (fun c => toPerm 4 (toBraidGroup c) 0) h
  simp only [toBraidGroup_of, SigmaWord.toPerm_sigma] at h1
  revert h1
  decide

/-- The monoid is the positive braid monoid of Artin's presentation: there is an isomorphism
with `Braid.PositiveBraidMonoid n` that matches the generators. -/
theorem exists_equiv_positiveBraidMonoid (n : ℕ) :
    ∃ e : ArtinPositiveMonoid n ≃* Braid.PositiveBraidMonoid n,
      ∀ i : Fin (n - 1), e (PresentedMonoid.of ArtinRelation i) = Braid.PositiveBraidMonoid.σ i :=
  ⟨equivPositiveBraidMonoid n, equivPositiveBraidMonoid_of⟩

/-- The universal property: generators of a monoid that satisfy far commutation and the braid
relation are the images of the generators under exactly one homomorphism. -/
theorem existsUnique_hom {M : Type*} [Monoid M] (f : Fin (n - 1) → M)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    ∃! φ : ArtinPositiveMonoid n →* M, ∀ i, φ (PresentedMonoid.of ArtinRelation i) = f i := by
  refine ⟨PresentedMonoid.lift (rels := ArtinRelation) f fun u v h => ?_, fun i => rfl,
    fun ψ hψ => PresentedMonoid.ext _ fun i => (hψ i).trans rfl⟩
  cases h with
  | commute i j h => simpa using hcomm i j h
  | braid i j h => simpa using hbraid i j h

/-- The monoid has no inverses: a product is the identity only if both factors are. -/
theorem eq_one_of_mul_eq_one (a b : ArtinPositiveMonoid n) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  have h1 := congrArg (fun c => Multiplicative.toAdd (length n c)) h
  simp only [map_mul, toAdd_mul, map_one, toAdd_one] at h1
  refine ⟨eq_one_of_length_eq_one ?_, eq_one_of_length_eq_one ?_⟩ <;>
    apply Multiplicative.toAdd.injective <;> rw [toAdd_one] <;> omega

/-- A generator is not the identity, and the powers of a generator are distinct. -/
theorem of_pow_injective (i : Fin (n - 1)) :
    Function.Injective fun k : ℕ =>
      (PresentedMonoid.of ArtinRelation i : ArtinPositiveMonoid n) ^ k := by
  intro k l h
  have h1 := congrArg (fun c => Multiplicative.toAdd (length n c)) h
  simpa using h1

/-- The monoid is cancellative on both sides (Garside). -/
theorem mul_cancel (a b c : ArtinPositiveMonoid n) :
    (a * b = a * c → b = c) ∧ (b * a = c * a → b = c) := by
  refine ⟨fun h => toBraidGroup_injective n ?_, fun h => toBraidGroup_injective n ?_⟩
  · exact mul_left_cancel (a := toBraidGroup a) (by rw [← map_mul, ← map_mul, h])
  · exact mul_right_cancel (b := toBraidGroup a) (by rw [← map_mul, ← map_mul, h])

/-- `B_0^+` and `B_1^+` are trivial, and `B_2^+` is not. -/
theorem subsingleton_iff_of_le_two :
    Subsingleton (ArtinPositiveMonoid 0) ∧ Subsingleton (ArtinPositiveMonoid 1) ∧
      ¬ Subsingleton (ArtinPositiveMonoid 2) := by
  have key : ∀ m : ℕ, m ≤ 1 → Subsingleton (ArtinPositiveMonoid m) := by
    intro m hm
    have hE : IsEmpty (Fin (m - 1)) := by
      rw [show m - 1 = 0 by omega]
      infer_instance
    refine ⟨fun a b => ?_⟩
    have ht : ∀ c : ArtinPositiveMonoid m, c ∈ (⊥ : Submonoid (ArtinPositiveMonoid m)) := by
      intro c
      have hc : c ∈ Submonoid.closure
          (Set.range (PresentedMonoid.of (ArtinRelation (n := m)))) := by
        rw [PresentedMonoid.closure_range_of]
        exact Submonoid.mem_top c
      rwa [Set.range_eq_empty, Submonoid.closure_empty] at hc
    rw [Submonoid.mem_bot.1 (ht a), Submonoid.mem_bot.1 (ht b)]
  refine ⟨key 0 (by decide), key 1 le_rfl, fun h => ?_⟩
  have h1 : (Multiplicative.ofAdd 1 : Multiplicative ℕ) = 1 :=
    congrArg (length 2) (h.elim (PresentedMonoid.of ArtinRelation 0) 1)
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-! ### The homomorphism to the braid group -/

/-- The homomorphism to the braid group is the only one that sends every generator `σ_i` of
`B_n^+` to the generator `σ_i` of `B_n`. -/
theorem toBraidGroup_unique (φ : ArtinPositiveMonoid n →* BraidGroup n) :
    (∀ i : Fin (n - 1), φ (PresentedMonoid.of ArtinRelation i) = sigma i) ↔ φ = toBraidGroup := by
  refine ⟨fun h => PresentedMonoid.ext _ fun i => (h i).trans rfl, ?_⟩
  rintro rfl i
  rfl

/-- **Garside's embedding theorem**: the homomorphism from `B_n^+` to `B_n` is injective. -/
theorem toBraidGroup_injective_forall (n : ℕ) :
    Function.Injective (toBraidGroup : ArtinPositiveMonoid n → BraidGroup n) :=
  toBraidGroup_injective n

/-- With at least two strands the homomorphism is not surjective: the inverse of a generator is
not the braid of a positive word. -/
theorem toBraidGroup_not_surjective (hn : 2 ≤ n) :
    ¬ Function.Surjective (toBraidGroup : ArtinPositiveMonoid n → BraidGroup n) := by
  intro h
  obtain ⟨c, hc⟩ := h (sigma (⟨0, by omega⟩ : Fin (n - 1)))⁻¹
  have hmem : toBraidGroup c ∈ MonoidHom.mrange (toBraidGroup (n := n)) := ⟨c, rfl⟩
  rw [mrange_toBraidGroup, hc] at hmem
  exact sigma_inv_notMem_closure_range_sigma _ hmem

/-- Garside's fundamental braid on three strands is the braid of the positive word
`σ₁ σ₂ σ₁`. -/
theorem toBraidGroup_halfTwist_three :
    toBraidGroup (PresentedMonoid.of ArtinRelation 0 * PresentedMonoid.of ArtinRelation 1 *
      PresentedMonoid.of ArtinRelation 0 : ArtinPositiveMonoid 3) = halfTwist 3 := by
  rw [halfTwist_three, map_mul, map_mul, toBraidGroup_of, toBraidGroup_of]

/-- The exponent sum of the braid of a positive word is the number of its letters. -/
theorem exponentSum_toBraidGroup_mk (w : FreeMonoid (Fin (n - 1))) :
    Multiplicative.toAdd (SigmaWord.exponentSum n
      (toBraidGroup (PresentedMonoid.mk ArtinRelation w))) = w.length := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a w ih =>
    have h1 : toBraidGroup (PresentedMonoid.mk ArtinRelation (FreeMonoid.of a * w)) =
        sigma a * toBraidGroup (PresentedMonoid.mk ArtinRelation w) := by
      rw [map_mul, map_mul]
      rfl
    rw [h1, map_mul, toAdd_mul, ih, SigmaWord.exponentSum_sigma, toAdd_ofAdd,
      FreeMonoid.length_mul, FreeMonoid.length_of]
    push_cast
    rfl

/-! ### The positive braids -/

/-- The positive braids are the submonoid of `B_n` generated by the generators. -/
theorem positiveBraids_eq_closure (n : ℕ) :
    positiveBraids n = Submonoid.closure (Set.range (sigma : Fin (n - 1) → BraidGroup n)) :=
  mrange_toBraidGroup n

/-- A braid is positive exactly when it is the product of a list of generators, that is, when
it has a word with no inverse letter. -/
theorem mem_positiveBraids_iff (x : BraidGroup n) :
    x ∈ positiveBraids n ↔ ∃ w : List (Fin (n - 1)), x = (w.map sigma).prod := by
  rw [positiveBraids, mrange_toBraidGroup, mem_closure_range_sigma_iff_exists_list]

/-- The generators and Garside's fundamental braid are positive braids. -/
theorem sigma_mem_and_halfTwist_mem (i : Fin (n - 1)) :
    sigma i ∈ positiveBraids n ∧ halfTwist n ∈ positiveBraids n := by
  rw [positiveBraids, mrange_toBraidGroup]
  exact ⟨Submonoid.subset_closure ⟨i, rfl⟩, halfTwist_mem_closure_range_sigma n⟩

/-- Permutation braids are positive braids. -/
theorem permBraid_mem (π : Equiv.Perm (Fin n)) : permBraid π ∈ positiveBraids n := by
  rw [positiveBraids, mrange_toBraidGroup]
  exact permBraid_mem_closure_range_sigma π

/-- The inverse of a generator is not a positive braid. -/
theorem sigma_inv_notMem (i : Fin (n - 1)) : (sigma i)⁻¹ ∉ positiveBraids n := by
  rw [positiveBraids, mrange_toBraidGroup]
  exact sigma_inv_notMem_closure_range_sigma i

/-- A positive braid whose inverse is positive is trivial. -/
theorem eq_one_of_mem_of_inv_mem (x : BraidGroup n) (hx : x ∈ positiveBraids n)
    (hx' : x⁻¹ ∈ positiveBraids n) : x = 1 := by
  rw [positiveBraids, mrange_toBraidGroup] at hx hx'
  exact eq_one_of_mem_closure_range_sigma_of_inv_mem hx hx'

/-- With at most one strand the only positive braid is the trivial braid; with at least two
strands there are others, and not every braid is positive. -/
theorem positiveBraids_eq_bot_iff (n : ℕ) :
    (n ≤ 1 → positiveBraids n = ⊥) ∧ (2 ≤ n → positiveBraids n ≠ ⊥ ∧ positiveBraids n ≠ ⊤) := by
  refine ⟨fun hn => ?_, fun hn => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hE : IsEmpty (Fin (n - 1)) := by
      rw [show n - 1 = 0 by omega]
      infer_instance
    rw [positiveBraids, mrange_toBraidGroup, Set.range_eq_empty, Submonoid.closure_empty]
  · have h1 : sigma (⟨0, by omega⟩ : Fin (n - 1)) ∈ positiveBraids n :=
      (sigma_mem_and_halfTwist_mem _).1
    rw [h, Submonoid.mem_bot] at h1
    exact sigma_ne_one _ h1
  · refine sigma_inv_notMem (⟨0, by omega⟩ : Fin (n - 1)) ?_
    rw [h]
    exact Submonoid.mem_top _

/-- The positive braids generate the braid group. -/
theorem closure_positiveBraids (n : ℕ) :
    Subgroup.closure (positiveBraids n : Set (BraidGroup n)) = ⊤ := by
  rw [eq_top_iff, ← subgroup_closure_range_sigma n]
  apply Subgroup.closure_mono
  rintro _ ⟨i, rfl⟩
  exact (sigma_mem_and_halfTwist_mem i).1

/-- The isomorphism with the braid group of Artin's presentation carries the positive braids
onto `Braid.positiveSubmonoid`. -/
theorem map_artinEquiv_positiveBraids (n : ℕ) :
    (positiveBraids n).map (artinEquiv n : BraidGroup n →* Braid.BraidGroup n) =
      Braid.positiveSubmonoid n := by
  rw [positiveBraids, mrange_toBraidGroup, map_artinEquiv_closure_range_sigma]

end BraidGroup.PositiveMonoidSanity
