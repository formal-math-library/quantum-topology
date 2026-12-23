import Canon.Topology.Knot.Braid.PrefixOrder
import Canon.Lemmas.BraidGroup.ArtinMonoid
import Canon.Lemmas.Braid.GarsideValues
import Canon.QT.Witnesses.Topology.Knot.Braid.PrefixOrder

/-!
# Tests for the prefix order on the braid group

The prefix order is tested as a partial order that is invariant under left multiplication and
not under right multiplication, whose positive cone is the submonoid of positive braids, and
which restricts to left divisibility on Artin's positive monoid (through Garside's embedding
theorem). Generators are compared with each other, with the trivial braid and with Garside's
fundamental braid, and the order is compared with divisibility by positive braids in the braid
group of Artin's presentation.
-/

namespace BraidGroup.PrefixOrderSanity

open ArtinPositiveMonoid

variable {n : ℕ}

/-! ### Characterisations -/

/-- `a ≼ b` exactly when `a⁻¹ b` is a product of generators. -/
theorem prefixLE_iff_inv_mul_mem (a b : BraidGroup n) :
    PrefixLE a b ↔
      a⁻¹ * b ∈ Submonoid.closure (Set.range (sigma : Fin (n - 1) → BraidGroup n)) := by
  rw [← mrange_toBraidGroup]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [inv_mul_cancel_left]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc, mul_inv_cancel_left]⟩

/-- The braids above the trivial braid are the positive braids. -/
theorem one_prefixLE_iff (b : BraidGroup n) : PrefixLE 1 b ↔ b ∈ positiveBraids n := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [one_mul]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, one_mul _⟩

/-- On positive braids the prefix order is left divisibility in Artin's positive monoid. -/
theorem dvd_iff_prefixLE (a b : ArtinPositiveMonoid n) :
    a ∣ b ↔ PrefixLE (toBraidGroup a) (toBraidGroup b) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, (map_mul _ _ _).symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, toBraidGroup_injective n (by rw [map_mul, hc])⟩

/-- Under the isomorphism with the braid group of Artin's presentation, `a ≼ b` says that
`a⁻¹ b` is a positive braid there. -/
theorem prefixLE_iff_artinEquiv (a b : BraidGroup n) :
    PrefixLE a b ↔ (artinEquiv n a)⁻¹ * artinEquiv n b ∈ Braid.positiveSubmonoid n := by
  rw [prefixLE_iff_inv_mul_mem, ← artinEquiv_mem_positiveSubmonoid_iff, map_mul, map_inv]

/-! ### The order -/

/-- The prefix order is reflexive. -/
theorem prefixLE_refl (a : BraidGroup n) : PrefixLE a a :=
  ⟨1, by rw [map_one, mul_one]⟩

/-- The prefix order is transitive. -/
theorem prefixLE_trans (a b c : BraidGroup n) (hab : PrefixLE a b) (hbc : PrefixLE b c) :
    PrefixLE a c := by
  obtain ⟨x, rfl⟩ := hab
  obtain ⟨y, rfl⟩ := hbc
  exact ⟨x * y, by rw [map_mul, mul_assoc]⟩

/-- The prefix order is antisymmetric: a positive braid with a positive inverse is trivial. -/
theorem prefixLE_antisymm (a b : BraidGroup n) (hab : PrefixLE a b) (hba : PrefixLE b a) :
    a = b := by
  rw [prefixLE_iff_inv_mul_mem] at hab hba
  have h : (a⁻¹ * b)⁻¹ ∈ Submonoid.closure (Set.range (sigma : Fin (n - 1) → BraidGroup n)) := by
    rwa [mul_inv_rev, inv_inv]
  exact inv_mul_eq_one.1 (eq_one_of_mem_closure_range_sigma_of_inv_mem hab h)

/-- The prefix order is invariant under multiplication on the left. -/
theorem prefixLE_mul_left_iff (c a b : BraidGroup n) :
    PrefixLE (c * a) (c * b) ↔ PrefixLE a b := by
  rw [prefixLE_iff_inv_mul_mem, prefixLE_iff_inv_mul_mem, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left]

/-- The prefix order is not invariant under multiplication on the right: on three strands
`1 ≼ σ₁`, and `σ₂ ≼ σ₁ σ₂` fails. -/
theorem not_prefixLE_mul_right :
    PrefixLE (1 : BraidGroup 3) (sigma 0) ∧
      ¬ PrefixLE (sigma 1 : BraidGroup 3) (sigma 0 * sigma 1) := by
  refine ⟨⟨PresentedMonoid.of ArtinRelation 0, one_mul _⟩, fun h => ?_⟩
  rw [prefixLE_iff_inv_mul_mem] at h
  obtain ⟨k, hk⟩ := exists_eq_sigma_of_mem_closure_range_sigma_of_exponentSum h (by
    simp [SigmaWord.exponentSum_sigma])
  have h1 : (sigma 0 * sigma 1 : BraidGroup 3) = sigma 1 * sigma k := by
    rw [← hk, mul_inv_cancel_left]
  have h2 := congrArg (fun b => toPerm 3 b) h1
  simp only [map_mul, SigmaWord.toPerm_sigma] at h2
  clear hk h1
  revert k
  decide

/-- Any two braids have a common upper bound for the prefix order. -/
theorem exists_prefixLE_prefixLE (a b : BraidGroup n) : ∃ c, PrefixLE a c ∧ PrefixLE b c := by
  obtain ⟨k, hk⟩ := Braid.exists_garside_pow_mul_mem ((artinEquiv n b)⁻¹ * artinEquiv n a)
  have hcomm : ∀ x : Braid.BraidGroup n,
      (Braid.garside n ^ 2) ^ k * x = x * (Braid.garside n ^ 2) ^ k := fun x =>
    ((Subgroup.mem_center_iff.1
      (Subgroup.pow_mem _ (Braid.garside_sq_mem_center n) k)) x).symm
  have hpos : ∀ j : ℕ, Braid.garside n ^ j ∈ Braid.positiveSubmonoid n := fun j =>
    Submonoid.pow_mem _ (Braid.garside_mem_positiveSubmonoid n) j
  refine ⟨(artinEquiv n).symm (artinEquiv n a * (Braid.garside n ^ 2) ^ k), ?_, ?_⟩
  · rw [prefixLE_iff_artinEquiv, MulEquiv.apply_symm_apply, inv_mul_cancel_left, ← pow_mul]
    exact hpos _
  · rw [prefixLE_iff_artinEquiv, MulEquiv.apply_symm_apply, ← mul_assoc, ← hcomm, ← pow_mul,
      show 2 * k = k + k by omega, pow_add, mul_assoc]
    exact Submonoid.mul_mem _ (hpos k) hk

/-! ### Examples -/

/-- A generator is a prefix of its product with any generator, and of Garside's fundamental
braid. -/
theorem sigma_prefixLE (i j : Fin (n - 1)) :
    PrefixLE (sigma i) (sigma i * sigma j) ∧ PrefixLE (sigma i) (halfTwist n) :=
  ⟨⟨PresentedMonoid.of ArtinRelation j, rfl⟩, PrefixOrderWitnesses.sigma_prefixLE_halfTwist i⟩

/-- A generator is not below the trivial braid, and the trivial braid is not below the inverse
of a generator. -/
theorem not_sigma_prefixLE_one (i : Fin (n - 1)) :
    ¬ PrefixLE (sigma i) 1 ∧ ¬ PrefixLE 1 (sigma i)⁻¹ := by
  rw [prefixLE_iff_inv_mul_mem, prefixLE_iff_inv_mul_mem, mul_one, inv_one, one_mul]
  exact ⟨sigma_inv_notMem_closure_range_sigma i, sigma_inv_notMem_closure_range_sigma i⟩

/-- The prefix order is not total: the two generators on three strands are not comparable. -/
theorem not_prefixLE_sigma_sigma :
    ¬ PrefixLE (sigma 0 : BraidGroup 3) (sigma 1) ∧
      ¬ PrefixLE (sigma 1 : BraidGroup 3) (sigma 0) := by
  have key : ∀ x y : BraidGroup 3, SigmaWord.exponentSum 3 x = SigmaWord.exponentSum 3 y →
      PrefixLE x y → x = y := by
    intro x y hxy h
    rw [prefixLE_iff_inv_mul_mem] at h
    exact inv_mul_eq_one.1 (eq_one_of_mem_closure_range_sigma_of_exponentSum h (by
      rw [map_mul, map_inv, hxy, inv_mul_cancel, toAdd_one]))
  exact ⟨fun h => SigmaWord.sigma_zero_ne_sigma_one (key _ _ (by
      rw [SigmaWord.exponentSum_sigma, SigmaWord.exponentSum_sigma]) h),
    fun h => SigmaWord.sigma_zero_ne_sigma_one (key _ _ (by
      rw [SigmaWord.exponentSum_sigma, SigmaWord.exponentSum_sigma]) h).symm⟩

end BraidGroup.PrefixOrderSanity
