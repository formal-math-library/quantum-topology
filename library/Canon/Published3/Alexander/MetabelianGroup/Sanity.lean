/-
Tests for the metabelian group of a module over the integral Laurent polynomials.
-/
import Canon.Published3.Alexander.MetabelianGroup
import Canon.Lemmas.Alexander.Module
import Mathlib.GroupTheory.Solvable

/-!
# Tests for `Published3.MetabelianGroup`

* The product, and conjugation by the generator.
* The group is metabelian, and it is the group of a knot modulo its second commutator subgroup: for
  every group `G` whose abelianisation is infinite cyclic, `G / G''` is the metabelian group of the
  Alexander module of `G`.
* **The trefoil**: two elements over the generator satisfy the braid relation `a b a = b a b` of the
  trefoil group exactly if `T² - T + 1` annihilates their difference.
-/

namespace Published3

open LaurentPolynomial

namespace MetabelianGroup

variable {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]

/-- **The product** of `(x, m)` and `(y, n)` is `(x + T ^ m y, m + n)`. -/
theorem mk_mul_mk (x y : M) (m n : ℤ) :
    (⟨.ofAdd x, .ofAdd m⟩ : MetabelianGroup M) * ⟨.ofAdd y, .ofAdd n⟩ =
      ⟨.ofAdd (x + (T m : ℤ[T;T⁻¹]) • y), .ofAdd (m + n)⟩ :=
  rfl

/-- Conjugation by the generator is multiplication by `T`. -/
theorem conj_inl (x : M) :
    (SemidirectProduct.inr (.ofAdd 1) * SemidirectProduct.inl (.ofAdd x) *
      (SemidirectProduct.inr (.ofAdd 1))⁻¹ : MetabelianGroup M) =
      SemidirectProduct.inl (.ofAdd ((T 1 : ℤ[T;T⁻¹]) • x)) := by
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  rfl

/-- In `ℤ[T;T⁻¹] ⋊ ℤ` the generator of the second factor conjugates `1` to `T`. -/
theorem conj_inl_one :
    (SemidirectProduct.inr (.ofAdd 1) * SemidirectProduct.inl (.ofAdd 1) *
      (SemidirectProduct.inr (.ofAdd 1))⁻¹ : MetabelianGroup ℤ[T;T⁻¹]) =
      SemidirectProduct.inl (.ofAdd (T 1)) := by
  rw [conj_inl, smul_eq_mul, mul_one]

/-- **The group is metabelian**: commutators commute with each other. -/
theorem derivedSeries_two : derivedSeries (MetabelianGroup M) 2 = ⊥ := by
  have h1 : ∀ g ∈ derivedSeries (MetabelianGroup M) 1, g.right = 1 := fun g hg => by
    rw [derivedSeries_one] at hg
    exact Abelianization.commutator_subset_ker SemidirectProduct.rightHom hg
  rw [derivedSeries_succ, eq_bot_iff, Subgroup.commutator_le]
  intro g hg h hh
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, h1 g hg, h1 h hh, map_one,
      MulAut.one_apply, MulAut.one_apply, mul_comm]
  · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, mul_comm]

/-- **The metabelian quotient of a knot group**: when the abelianisation of `G` is infinite cyclic,
the quotient of `G` by its second commutator subgroup is the metabelian group of the Alexander
module of `G`. -/
theorem nonempty_quotient_mulEquiv {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (hker : φ.ker = commutator G) :
    Nonempty (G ⧸ derivedSeries G 2 ≃* MetabelianGroup (Alexander.Module φ hφ)) := by
  obtain ⟨t, ht⟩ := hφ (.ofAdd 1)
  have hpow : ∀ n : ℤ, φ (t ^ n) = .ofAdd n := fun n => by
    rw [map_zpow, ht, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hmem : ∀ g : G, g * (t ^ (φ g).toAdd)⁻¹ ∈ φ.ker := fun g => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hpow, ofAdd_toAdd, mul_inv_cancel]
  obtain ⟨c, hc⟩ : ∃ c : G → Alexander.Module φ hφ,
      ∀ g, c g = Alexander.Module.mk φ hφ ⟨_, hmem g⟩ := ⟨_, fun _ => rfl⟩
  have hcof : ∀ (g : G) (k : φ.ker), g * (t ^ (φ g).toAdd)⁻¹ = k →
      c g = Alexander.Module.mk φ hφ k := fun g k hk => by
    rw [hc]
    exact congrArg _ (Subtype.ext hk)
  have hcmul : ∀ g h, c (g * h) = c g + (T (φ g).toAdd : ℤ[T;T⁻¹]) • c h := fun g h => by
    have h1 := Alexander.T_smul_mk φ hφ (t ^ (φ g).toAdd) ⟨_, hmem h⟩
    rw [hpow, toAdd_ofAdd] at h1
    rw [hc h, h1, hc g, ← Alexander.Module.mk_mul]
    refine hcof _ _ ?_
    simp only [map_mul, toAdd_mul, zpow_add, Subgroup.coe_mul]
    group
  let Φ : G →* MetabelianGroup (Alexander.Module φ hφ) :=
    { toFun := fun g => ⟨.ofAdd (c g), φ g⟩
      map_one' := SemidirectProduct.ext (congrArg Multiplicative.ofAdd
        (hcof 1 1 (by simp))) (map_one φ)
      map_mul' := fun g h =>
        SemidirectProduct.ext (congrArg Multiplicative.ofAdd (hcmul g h)) (map_mul φ g h) }
  have hsurj : Function.Surjective Φ := by
    rintro ⟨x, n⟩
    obtain ⟨k, hk⟩ := Alexander.Module.mk_surjective φ hφ x.toAdd
    have hn : φ (k * t ^ n.toAdd) = n := by
      rw [map_mul, show φ k = 1 from k.2, one_mul, hpow, ofAdd_toAdd]
    exact ⟨k * t ^ n.toAdd, SemidirectProduct.ext (congrArg Multiplicative.ofAdd
      ((hcof _ k (by rw [hn, mul_inv_cancel_right])).trans hk)) hn⟩
  have hkerΦ : Φ.ker = derivedSeries G 2 := by
    rw [derivedSeries_succ, derivedSeries_one, ← hker, ← Subgroup.map_subtype_commutator]
    ext g
    constructor
    · intro hg
      have h2 : φ g = 1 := congrArg SemidirectProduct.right (MonoidHom.mem_ker.1 hg)
      have h1 : c g = Alexander.Module.mk φ hφ 1 :=
        Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left (MonoidHom.mem_ker.1 hg))
      rw [hcof g ⟨g, h2⟩ (by simp [h2])] at h1
      have h3 := (Alexander.Module.mk_eq_mk_iff φ hφ 1 _).1 h1.symm
      rw [inv_one, one_mul] at h3
      exact ⟨_, h3, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have h2 : φ k = 1 := k.2
      refine MonoidHom.mem_ker.2 (SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_) h2)
      refine (hcof k k (by simp [h2])).trans ((Alexander.Module.mk_eq_mk_iff φ hφ k 1).2 ?_)
      rw [mul_one]
      exact inv_mem hk
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hkerΦ.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective Φ hsurj)⟩

/-- **The trefoil**: the elements `(0, 1)` and `(x, 1)` satisfy the relation `a b a = b a b` of the
trefoil group exactly if `x` is annihilated by `T² - T + 1`, the Alexander polynomial of the
trefoil. -/
theorem braid_relation_iff (x : M) :
    ((⟨.ofAdd 0, .ofAdd 1⟩ * ⟨.ofAdd x, .ofAdd 1⟩ * ⟨.ofAdd 0, .ofAdd 1⟩ : MetabelianGroup M) =
        ⟨.ofAdd x, .ofAdd 1⟩ * ⟨.ofAdd 0, .ofAdd 1⟩ * ⟨.ofAdd x, .ofAdd 1⟩) ↔
      (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) • x = 0 := by
  rw [mk_mul_mk, mk_mul_mk, mk_mul_mk, mk_mul_mk, SemidirectProduct.ext_iff]
  simp only [smul_zero, add_zero, zero_add, and_true, EmbeddingLike.apply_eq_iff_eq]
  rw [add_smul, sub_smul, one_smul, show (1 : ℤ) + 1 = 2 from rfl]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    rw [← sub_eq_zero, ← neg_eq_zero, ← h]
    abel

end MetabelianGroup

end Published3
