/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.ThetaBases.Monomial
import Canon.Bridge.Proofs.Cluster.ThetaScattering.Main
import Canon.Lemmas.Cluster.Bipartite.Expansion
import Canon.Lemmas.Cluster.Bipartite.SeedBridge
import Canon.Lemmas.Cluster.Scattering.LineBrokenLines
import Canon.Lemmas.Cluster.Scattering.ThetaProduct

/-!
# Leading exponents of cluster monomials

For a skew-symmetric exchange matrix of full rank a cluster monomial is `x ^ g` times one plus a
combination of the products `∏ ŷ k ^ ν k`, `ν ≠ 0`, and it is determined by `g`: it is the theta
series of `g`.

## Main definitions

* `Cluster.indeterminateFamily`, `Cluster.HasLeadingExponent`.

## Main statements

* `Cluster.exists_hasLeadingExponent`, `Cluster.clusterMonomial_eq_of_hasLeadingExponent`.
* `Cluster.hasLeadingExponent_blockExpansion`.
-/

noncomputable section

open Matrix Finset MvPolynomial

namespace Cluster

open SkewSymmetrizableSeed ScatteringDiagram

-- the algebra structure over `ℚ` is that of the localisation
attribute [local instance 10] DivisionRing.toRatAlgebra

variable {m : ℕ} {ex : Finset (Fin m)}

/-- The indeterminates in the field of rational functions, as a family. -/
abbrev indeterminateFamily (m : ℕ) : Fin m → FractionRing (MvPolynomial (Fin m) ℚ) :=
  fun l => algebraMap (MvPolynomial (Fin m) ℚ) _ (X l)

/-- The element is a sum of Laurent monomials with exponents `g + B ν`, `ν ≥ 0`, that at `ν = 0`
with coefficient one. -/
def HasLeadingExponent (B : Matrix (Fin m) ex ℤ) (z : FractionRing (MvPolynomial (Fin m) ℚ))
    (g : Fin m → ℤ) : Prop :=
  ∃ c : (ex →₀ ℕ) →₀ ℚ, c 0 = 1 ∧
    z = c.sum fun ν q => ↑q * ∏ i, indeterminateFamily m i ^ (g + B *ᵥ (Nat.cast ∘ ν)) i

variable {B : Matrix (Fin m) ex ℤ} {g g' : Fin m → ℤ}

/-- The Laurent monomials are linearly independent over the rationals. -/
theorem linearIndependent_laurentMonomial :
    LinearIndependent ℚ fun e : Fin m → ℤ => ∏ i, indeterminateFamily m i ^ e i := by
  have : IsScalarTower ℤ ℚ (FractionRing (MvPolynomial (Fin m) ℚ)) := ⟨fun x y z => by
    simp only [zsmul_eq_mul, Algebra.smul_def, eq_ratCast, eq_intCast]
    push_cast
    ring⟩
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  exact linearIndependent_prod_zpow (algebraicIndependent_int_of_injective
    (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)))
    (e := id) Function.injective_id)

/-- **The leading exponent is determined by the element.** -/
theorem HasLeadingExponent.unique {z : FractionRing (MvPolynomial (Fin m) ℚ)}
    (hinj : Function.Injective B.mulVec)
    (h : HasLeadingExponent B z g) (h' : HasLeadingExponent B z g') : g = g' := by
  obtain ⟨c, hc, hz⟩ := h
  obtain ⟨c', hc', hz'⟩ := h'
  let φ : (Fin m → ℤ) → (ex →₀ ℕ) → Fin m → ℤ := fun g ν => g + B *ᵥ (Nat.cast ∘ ν)
  have hφ : ∀ g, Function.Injective (φ g) := fun g ν ν' e => Finsupp.ext fun j =>
    Int.ofNat.inj (congrFun (hinj (add_left_cancel e)) j)
  have hlin : ∀ (c : (ex →₀ ℕ) →₀ ℚ) (g : Fin m → ℤ),
      Finsupp.linearCombination ℚ (fun e => ∏ i, indeterminateFamily m i ^ e i)
          (c.mapDomain (φ g)) =
        c.sum fun ν q => ↑q * ∏ i, indeterminateFamily m i ^ (g + B *ᵥ (Nat.cast ∘ ν)) i := by
    intro c g
    rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
    simp only [Algebra.smul_def, eq_ratCast, Function.comp_apply, φ]
  have he : c.mapDomain (φ g) = c'.mapDomain (φ g') := linearIndependent_laurentMonomial (by
    rw [hlin, hlin, ← hz, ← hz'])
  have hzero : ∀ g, φ g 0 = g := fun g => by
    simp [φ]
  have key : ∀ (g g' : Fin m → ℤ) (c c' : (ex →₀ ℕ) →₀ ℚ), c 0 = 1 →
      c.mapDomain (φ g) = c'.mapDomain (φ g') →
      ∃ ν : ex →₀ ℕ, g' + B *ᵥ (Nat.cast ∘ ν) = g := by
    intro g g' c c' hc he
    by_contra hne
    have h := congrArg (fun f : (Fin m → ℤ) →₀ ℚ => f g) he
    have h1 := Finsupp.mapDomain_apply (hφ g) c 0
    rw [hzero g, hc, h] at h1
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨ν, hν⟩; exact hne ⟨ν, hν⟩)] at h1
    exact zero_ne_one h1
  obtain ⟨ν, hν⟩ := key g g' c c' hc he
  obtain ⟨ν', hν'⟩ := key g' g c' c hc' he.symm
  have h0 : B *ᵥ ((Nat.cast ∘ ν : ex → ℤ) + Nat.cast ∘ ν') = B *ᵥ 0 := by
    rw [mulVec_add, mulVec_zero]
    linear_combination (norm := abel) hν + hν'
  have hν0 : (Nat.cast ∘ ν : ex → ℤ) = 0 := funext fun j => by
    have := congrFun (hinj h0) j
    simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply] at this ⊢
    omega
  rw [hν0, mulVec_zero, add_zero] at hν
  exact hν.symm

/-- The scaled data of a skew-symmetric matrix of full rank, with the multipliers one. -/
private theorem isScaledFullRank_one (hskew : ∀ i j : ex, B i j = -B j i)
    (hinj : Function.Injective B.mulVec) : IsScaledFullRank (1 : Fin m → ℕ+) B := by
  have hL : multiplierLcm (1 : Fin m → ℕ+) = 1 :=
    Nat.dvd_one.1 (Finset.lcm_dvd fun i _ => by simp)
  have hB : scaledMatrix (1 : Fin m → ℕ+) B = B := by
    ext i j
    simp [scaledMatrix, dualBasisPoint, hL]
  have hd : ∀ i j : ex, (((1 : Fin m → ℕ+) j : ℕ) : ℤ) * B i j =
      -((((1 : Fin m → ℕ+) i : ℕ) : ℤ) * B j i) := fun i j => by simpa using hskew i j
  exact ⟨scaledMatrix_skew hd, hasMultipliers_scaledMatrix (fun _ _ => rfl) hd,
    by rw [hB]; exact hinj⟩

/-- The theta series of an exponent at a fixed general point gives every cluster monomial of that
leading exponent. -/
private theorem exists_leading_family (hskew : ∀ i j : ex, B i j = -B j i)
    (hinj : Function.Injective B.mulVec) :
    ∃ Θ : (Fin m → ℤ) → (ex →₀ ℕ) → ℚ, ∀ T, LabelledReachable (indeterminateFamily m, B) T →
      ∀ a : Fin m → ℤ, (∀ i ∈ ex, 0 ≤ a i) → ∃ (g : Fin m → ℤ) (c : (ex →₀ ℕ) →₀ ℚ),
        c 0 = 1 ∧ ⇑c = Θ g ∧ (∏ i, T.1 i ^ a i) =
          c.sum fun ν q => ↑q * ∏ i, indeterminateFamily m i ^ (g + B *ᵥ (Nat.cast ∘ ν)) i := by
  have hB := isScaledFullRank_one hskew hinj
  obtain ⟨𝔇, h⟩ := exists_isClusterDiagram ℚ hB.multipliers hB.skew hB.injective
  obtain ⟨Q, hQpos, hQ⟩ := exists_linearIndependent_mem_nhds (y := fun _ : Fin m => (1 : ℝ))
    (U := {Q | ∀ i, 0 < Q i}) (by
      refine IsOpen.mem_nhds ?_ fun i => one_pos
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i))
  refine ⟨fun g => (𝔇.rescale 1).lineSum 1 (dualBasisPoint 1 g) Q, fun T hT a ha => ?_⟩
  obtain ⟨g, hg⟩ := exists_lineSum_eq_clusterMonomial (S := T) hT hB ha
  obtain ⟨hfin, hsum⟩ := hg 𝔇 h Q (isGenericOn_zero_of_linearIndependent hQ) fun i _ => hQpos i
  refine ⟨g, Finsupp.ofSupportFinite _ hfin, lineSum_eq_one_of_zero _ _ _, rfl, ?_⟩
  rw [← hsum, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun ν hν => ?_,
    Finsupp.sum]
  · refine Finset.sum_congr (by ext ν; simp [Finsupp.ofSupportFinite_coe]) fun ν _ => ?_
    rw [eq_ratCast, Finsupp.ofSupportFinite_coe]
  · exact hfin.mem_toFinset.2 fun h0 => hν (by simp [h0])

/-- **A cluster monomial has a leading exponent.** -/
theorem exists_hasLeadingExponent (hskew : ∀ i j : ex, B i j = -B j i)
    (hinj : Function.Injective B.mulVec)
    {T : (Fin m → FractionRing (MvPolynomial (Fin m) ℚ)) × Matrix (Fin m) ex ℤ}
    (hT : LabelledReachable (indeterminateFamily m, B) T)
    {a : Fin m → ℤ} (ha : ∀ i ∈ ex, 0 ≤ a i) :
    ∃ g, HasLeadingExponent B (∏ i, T.1 i ^ a i) g := by
  obtain ⟨Θ, hΘ⟩ := exists_leading_family hskew hinj
  obtain ⟨g, c, hc, -, hz⟩ := hΘ T hT a ha
  exact ⟨g, c, hc, hz⟩

/-- **A cluster monomial is determined by its leading exponent.** -/
theorem clusterMonomial_eq_of_hasLeadingExponent (hskew : ∀ i j : ex, B i j = -B j i)
    (hinj : Function.Injective B.mulVec)
    {T T' : (Fin m → FractionRing (MvPolynomial (Fin m) ℚ)) × Matrix (Fin m) ex ℤ}
    (hT : LabelledReachable (indeterminateFamily m, B) T)
    (hT' : LabelledReachable (indeterminateFamily m, B) T')
    {a a' : Fin m → ℤ} (ha : ∀ i ∈ ex, 0 ≤ a i) (ha' : ∀ i ∈ ex, 0 ≤ a' i)
    (hg : HasLeadingExponent B (∏ i, T.1 i ^ a i) g)
    (hg' : HasLeadingExponent B (∏ i, T'.1 i ^ a' i) g) :
    ∏ i, T.1 i ^ a i = ∏ i, T'.1 i ^ a' i := by
  obtain ⟨Θ, hΘ⟩ := exists_leading_family hskew hinj
  obtain ⟨g₁, c₁, hc₁, hcΘ₁, hz₁⟩ := hΘ T hT a ha
  obtain ⟨g₂, c₂, hc₂, hcΘ₂, hz₂⟩ := hΘ T' hT' a' ha'
  obtain rfl : g₁ = g := HasLeadingExponent.unique hinj ⟨c₁, hc₁, hz₁⟩ hg
  obtain rfl : g₂ = g₁ := HasLeadingExponent.unique hinj ⟨c₂, hc₂, hz₂⟩ hg'
  rw [hz₁, hz₂, show c₁ = c₂ from DFunLike.coe_injective (hcΘ₁.trans hcΘ₂.symm)]

/-- **The leading exponent of an expansion**, when the number at the corner `β k = γ k` at the
signs `-1` and `0` at the others is one. -/
theorem hasLeadingExponent_blockExpansion {coeff : (ex → ℤ) → (ex → ℕ) → ℕ} {ε : ex → ℤ}
    (hε : ∀ k, ε k = 1 ∨ ε k = -1) (γ : ex → ℤ)
    (htop : coeff γ (fun k => if ε k = -1 then (γ k).toNat else 0) = 1) :
    HasLeadingExponent B (blockExpansion coeff univ γ ε (indeterminateFamily m, B))
      (-Function.extend Subtype.val γ 0 -
        B *ᵥ fun k => if ε k = -1 then ((γ k).toNat : ℤ) else 0) := by
  classical
  let ν : (ex → ℕ) → ex →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm
    fun k => if ε k = -1 then (γ k).toNat - β k else β k
  have hν : Set.InjOn ν (expansionBox univ γ) := fun β hβ β' hβ' he => funext fun k => by
    have h := DFunLike.congr_fun he k
    have h1 : β k ≤ (γ k).toNat := by simpa using mem_expansionBox.1 hβ k
    have h2 : β' k ≤ (γ k).toNat := by simpa using mem_expansionBox.1 hβ' k
    simp only [ν, Finsupp.equivFunOnFinite_symm_apply_apply] at h
    split_ifs at h <;> omega
  refine ⟨∑ β ∈ expansionBox univ γ, Finsupp.single (ν β) (coeff γ β : ℚ), ?_, ?_⟩
  · rw [Finsupp.finsetSum_apply,
      Finset.sum_eq_single_of_mem (fun k => if ε k = -1 then (γ k).toNat else 0)
        (mem_expansionBox.2 fun k => by split_ifs <;> simp_all) fun β hβ hne => ?_]
    · rw [show ν _ = 0 from Finsupp.ext fun k => by
        rcases hε k with h | h <;> simp [ν, h], Finsupp.single_eq_same, htop, Nat.cast_one]
    · refine Finsupp.single_eq_of_ne' fun h0 => hne (funext fun k => ?_)
      have h := DFunLike.congr_fun h0 k
      have h1 : β k ≤ (γ k).toNat := by simpa using mem_expansionBox.1 hβ k
      simp only [ν, Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_zero,
        Pi.zero_apply] at h
      split_ifs at h ⊢ <;> omega
  · rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; simp [add_mul]), blockExpansion,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [Finsupp.sum_single_index (by simp), Rat.cast_natCast, mul_left_comm]
    refine congrArg _ ?_
    have hX : ∀ i, indeterminateFamily m i ≠ 0 := isPositiveFamily_X.ne_zero
    have hγ : ∏ k : ex, indeterminateFamily m k ^ (-γ k) =
        ∏ i, indeterminateFamily m i ^ (-Function.extend Subtype.val γ 0) i := by
      rw [← Finset.prod_subset (subset_univ ex) fun i _ hi => by
          simp [Function.extend_apply' (f := (Subtype.val : ex → Fin m)) γ (0 : Fin m → ℤ) i
            (by rintro ⟨k, rfl⟩; exact hi k.2)],
        ← Finset.prod_coe_sort ex]
      exact Finset.prod_congr rfl fun k _ => by
        rw [Pi.neg_apply, Subtype.val_injective.extend_apply]
    have hu : ∏ k : ex, bipartiteVar ε (indeterminateFamily m, B) k ^ β k =
        ∏ i, indeterminateFamily m i ^ (B *ᵥ fun k => ε k * β k) i := by
      simp only [bipartiteVar, ← Finset.prod_pow, mulVec, dotProduct]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hsum : ∀ (s : Finset ex) (f : ex → ℤ),
          indeterminateFamily m i ^ ∑ k ∈ s, f k = ∏ k ∈ s, indeterminateFamily m i ^ f k := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, zpow_add₀ (hX i), ih]
      rw [hsum]
      exact Finset.prod_congr rfl fun k _ => by rw [← zpow_natCast, ← zpow_mul]; ring_nf
    rw [hγ, hu, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hexp : -Function.extend Subtype.val γ 0 + B *ᵥ (fun k => ε k * (β k : ℤ)) =
        -Function.extend Subtype.val γ 0 -
          B *ᵥ (fun k => if ε k = -1 then ((γ k).toNat : ℤ) else 0) +
            B *ᵥ (Nat.cast ∘ ν β) := by
      rw [sub_add, ← mulVec_sub, sub_eq_add_neg (G := Fin m → ℤ), ← mulVec_neg]
      refine congrArg _ (congrArg _ (funext fun k => ?_))
      have h1 : β k ≤ (γ k).toNat := by simpa using mem_expansionBox.1 hβ k
      simp only [ν, Pi.neg_apply, Pi.sub_apply, Function.comp_apply,
        Finsupp.equivFunOnFinite_symm_apply_apply]
      rcases hε k with h | h <;> simp [h, Nat.cast_sub h1]
    rw [← zpow_add₀ (hX i), ← Pi.add_apply, hexp]

end Cluster
