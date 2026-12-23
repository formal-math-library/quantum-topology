import Canon.Other.Proofs.Lemmas.QuantumGroup.ClosedAlcove
import Canon.Other.Proofs.Lemmas.QuantumGroup.Parity.Form
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleModule.Weights
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleOperator
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Weyl.Product

/-!
# Bases of Weyl modules adapted to `v ↦ -v`

Let a ring map `σ` of the scalars send a transcendental parameter `ζ` to `-ζ`. A Weyl module
whose highest weight lies in the root lattice has a basis of products of the `F i` applied to
the highest vector, with signs, in which applying `σ` to the coefficients of `F i` changes them
only by the signs: the linear relations between such products are kept, since the module is
simple and `σ` commutes with the `E i` up to signs.

## Main definitions

* `Canon.LusztigSpecialisation.IsParityBasis`: such a basis of a module.

## Main statements

* `Canon.LusztigSpecialisation.exists_isParityBasis_weylModule`
* `Canon.LusztigSpecialisation.IsParityBasis.pi`: products of modules.
-/

noncomputable section

open Finsupp

namespace Canon.LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ : kˣ}
  (hζ : Function.Injective (evalLaurent ζ))

variable (D) in
/-- A basis of weight vectors of root weights with signs, in which `σ` changes the matrices of
the `F i` by the signs of the parity form only, and which has all singular vectors among its
spans of singular basis vectors. -/
structure IsParityBasis (σ : k →+* k) {V : Type*} [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    {ι : Type*} (b : Module.Basis ι k V) (deg : ι → I →₀ ℤ) (ε : ι → ℤˣ) : Prop where
  /-- The basis vectors are weight vectors of root weights. -/
  mem_weightSpace : ∀ a, b a ∈ weightSpace D ζ V (D.weightLattice.rootHom (deg a))
  /-- The coefficients of the `F i` change by signs under `σ`. -/
  map_F : ∀ i a a', σ (b.repr (genericAction D hζ V (QuantumGroup.F i) (b a)) a') =
    (((D.parityForm (single i 1) (deg a)).negOnePow * ε a * ε a' : ℤˣ) : ℤ) *
      b.repr (genericAction D hζ V (QuantumGroup.F i) (b a)) a'
  /-- The singular vectors are combinations of singular basis vectors. -/
  singular_mem : ∀ μ, ∀ v ∈ weightSpace D ζ V μ,
    (∀ i, genericAction D hζ V (QuantumGroup.E i) v = 0) →
      v ∈ Submodule.span k (b '' {a | ∀ i, genericAction D hζ V (QuantumGroup.E i) (b a) = 0})

section Words

variable {n : I → ℕ} (η₀ : I →₀ ℤ)

/-- The degree of a product of the `F i` applied to a vector of degree `η₀`. -/
def wordDegree : List I → I →₀ ℤ
  | [] => η₀
  | i :: w => wordDegree w - single i 1

variable (D) in
/-- The sign of such a product. -/
def wordSign : List I → ℤˣ
  | [] => 1
  | i :: w => (D.parityForm (single i 1) (wordDegree η₀ w)).negOnePow * wordSign w

variable (D n) in
/-- The product applied to the highest vector of a Weyl module. -/
def wordVector : List I → WeylModule D ζ n
  | [] => weylVector D ζ n
  | i :: w => genericAction D hζ _ (QuantumGroup.F i) (wordVector w)

variable (D) in
/-- The scalar of `E i F i - F i E i` at the degree `η`. -/
def commutatorValue (i : I) (η : I →₀ ℤ) : k :=
  (((ζ ^ (D.d i : ℤ) : kˣ) : k) - ((ζ ^ (-(D.d i : ℤ)) : kˣ) : k))⁻¹ *
    (((ζ ^ D.form (single i 1) η : kˣ) : k) - ((ζ ^ (-D.form (single i 1) η) : kˣ) : k))

open scoped Classical in
variable (D) in
/-- The coefficients of `E j` on the products. -/
def wordLowering (j : I) : List I → List I →₀ k
  | [] => 0
  | i :: w => (wordLowering j w).mapDomain (i :: ·) +
      if i = j then single w (commutatorValue D (ζ := ζ) i (wordDegree η₀ w)) else 0

omit [Fintype I] in
lemma wordDegree_sum (w : List I) [Fintype I] :
    ∑ i, wordDegree η₀ w i = (∑ i, η₀ i) - w.length := by
  induction w with
  | nil => simp [wordDegree]
  | cons i w ih =>
    simp only [wordDegree, Finsupp.coe_sub, Pi.sub_apply, Finset.sum_sub_distrib, ih,
      Finsupp.univ_sum_single_apply, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

omit [Fintype I] [CharZero k] in
lemma map_zpow_neg_one {σ : k →+* k} (hσ : σ (ζ : k) = -(ζ : k)) (m : ℤ) :
    σ ((ζ ^ m : kˣ) : k) = ((m.negOnePow : ℤˣ) : ℤ) * ((ζ ^ m : kˣ) : k) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hσ, neg_eq_neg_one_mul, mul_zpow,
    Int.negOnePow_def]
  congr 1
  rcases Int.even_or_odd m with h | h
  · simp [h.neg_one_zpow]
  · simp [h.neg_one_zpow]

variable {η₀}

omit [Fintype I] [CharZero k] in
lemma wordDegree_of_wordLowering_ne_zero {j : I} {w v : List I}
    (h : wordLowering D (ζ := ζ) η₀ j w v ≠ 0) :
    wordDegree η₀ v = wordDegree η₀ w + single j 1 := by
  classical
  induction w generalizing v with
  | nil => simp [wordLowering] at h
  | cons i w ih =>
    simp only [wordLowering, Finsupp.add_apply] at h
    by_cases hm : (wordLowering D (ζ := ζ) η₀ j w).mapDomain (i :: ·) v = 0
    · rw [hm, zero_add] at h
      split_ifs at h with hij
      · rw [Finsupp.single_apply] at h
        split_ifs at h with hv
        · subst hij hv
          simp [wordDegree]
        · exact absurd rfl h
      · simp at h
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1
        (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hm))
      simp only [wordDegree, ih (Finsupp.mem_support_iff.1 hu)]
      abel

variable {σ : k →+* k}

/-- The coefficients of `E j` change by signs under `σ`. -/
lemma map_wordLowering (hσ : σ (ζ : k) = -(ζ : k)) (j : I) (w v : List I) :
    σ (wordLowering D (ζ := ζ) η₀ j w v) =
      (((D.parityForm (wordDegree η₀ w + single j 1) (single j 1) + D.d j).negOnePow *
        wordSign D η₀ w * wordSign D η₀ v : ℤˣ) : ℤ) * wordLowering D (ζ := ζ) η₀ j w v := by
  classical
  induction w generalizing v with
  | nil => simp [wordLowering]
  | cons i w ih =>
    simp only [wordLowering, Finsupp.add_apply, map_add, mul_add]
    congr 1
    · by_cases hv : v ∈ Set.range (i :: · : List I → List I)
      · obtain ⟨u, rfl⟩ := hv
        rw [Finsupp.mapDomain_apply List.cons_injective]
        rcases eq_or_ne (wordLowering D (ζ := ζ) η₀ j w u) 0 with h | h
        · simp [h]
        rw [ih]
        congr 3
        simp only [wordSign, wordDegree, wordDegree_of_wordLowering_ne_zero h, map_add, map_sub,
          LinearMap.add_apply, LinearMap.sub_apply, Int.negOnePow_add, Int.negOnePow_sub]
        set a := (D.parityForm (single i 1) (wordDegree η₀ w)).negOnePow
        set b := (D.parityForm (single i 1) (single j 1)).negOnePow
        set p := (D.parityForm (wordDegree η₀ w) (single j 1)).negOnePow
        set q := (D.parityForm (single j 1) (single j 1)).negOnePow
        set e := (D.d j : ℤ).negOnePow
        calc p * q * e * wordSign D η₀ w * wordSign D η₀ u =
            p * q * e * wordSign D η₀ w * wordSign D η₀ u * (a * a) * (b * b) := by
              rw [Int.units_mul_self a, Int.units_mul_self b, mul_one, mul_one]
          _ = _ := by ac_rfl
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hv, map_zero, mul_zero]
    · split_ifs with hij
      · subst hij
        rw [Finsupp.single_apply]
        split_ifs with hv
        · subst hv
          rw [commutatorValue, map_mul, map_inv₀, map_sub, map_sub, map_zpow_neg_one hσ,
            map_zpow_neg_one hσ, map_zpow_neg_one hσ, map_zpow_neg_one hσ, Int.negOnePow_neg,
            Int.negOnePow_neg, ← mul_sub, ← mul_sub, mul_inv]
          have hinv : (((D.d i : ℤ).negOnePow : ℤ) : k)⁻¹ = (((D.d i : ℤ).negOnePow : ℤ) : k) := by
            rcases Int.units_eq_one_or ((D.d i : ℤ).negOnePow) with h | h <;> simp [h]
          rw [hinv, mul_mul_mul_comm]
          congr 1
          rw [← Int.cast_mul, ← Units.val_mul]
          congr 2
          rw [← map_add, show wordDegree η₀ (i :: w) + single i 1 = wordDegree η₀ w from
            sub_add_cancel _ _]
          simp only [wordSign, Int.negOnePow_add, D.negOnePow_parityForm_flip (single i 1)]
          set a := (D.parityForm (single i 1) (wordDegree η₀ w)).negOnePow
          set p := (D.parityForm (wordDegree η₀ w) (single i 1)).negOnePow
          set e := (D.d i : ℤ).negOnePow
          set t := wordSign D η₀ w
          calc e * (a * p) = e * (a * p) * (t * t) := by rw [Int.units_mul_self t, mul_one]
            _ = _ := by ac_rfl
        · simp
      · simp

omit [Fintype I] in
include hζ in
/-- The products are weight vectors. -/
lemma mem_weightSpace_wordVector [FiniteDimensional k (WeylModule D ζ n)]
    (hn : D.weightLattice.rootHom η₀ = fun i => (n i : ℤ)) (w : List I) :
    wordVector D hζ n w ∈ weightSpace D ζ _ (D.weightLattice.rootHom (wordDegree η₀ w)) := by
  induction w with
  | nil => rw [wordDegree, hn]; exact weylVector_mem_weightSpace
  | cons i w ih =>
    rw [wordDegree, wordVector, sub_eq_add_neg, map_add]
    refine genericAction_mem_weightSpace hζ (isTypeOne_weylModule D ζ n) (fun l => ?_) ih
    rw [QuantumGroup.K_mul_F, map_neg, Pi.neg_apply, CartanDatum.weightLattice_rootHom_apply,
      mul_neg]
    rw [← D.form_single_one_left, ← D.form_single_one_left, D.form_comm]

omit [Fintype I] in
include hζ in
/-- The coefficients are those of `E j`. -/
lemma linearCombination_wordLowering [FiniteDimensional k (WeylModule D ζ n)]
    (hn : D.weightLattice.rootHom η₀ = fun i => (n i : ℤ)) (j : I) (w : List I) :
    Finsupp.linearCombination k (wordVector D hζ n) (wordLowering D (ζ := ζ) η₀ j w) =
      genericAction D hζ _ (QuantumGroup.E j) (wordVector D hζ n w) := by
  classical
  induction w with
  | nil =>
    rw [wordLowering, map_zero, wordVector, genericAction_E]
    exact (dividedE_smul_weylVector j one_ne_zero).symm
  | cons i w ih =>
    have hcomm : (QuantumGroup.E j : GenericQuantumGroup D) * QuantumGroup.F i =
        QuantumGroup.F i * QuantumGroup.E j + if i = j then
          (((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
            ((qVar ^ D.d i : (RatFunc ℚ)ˣ)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ •
            (QuantumGroup.K (single i 1) - QuantumGroup.K (-single i 1)) else 0 := by
      split_ifs with h
      · subst h
        rw [← sub_eq_iff_eq_add', QuantumGroup.E_mul_F_self, QuantumGroup.Ki_eq]
        rfl
      · rw [add_zero, QuantumGroup.E_mul_F_of_ne (Ne.symm h)]
    have hmap : ∀ c : List I →₀ k, Finsupp.linearCombination k (wordVector D hζ n)
        (c.mapDomain (i :: ·)) = genericAction D hζ _ (QuantumGroup.F i)
          (Finsupp.linearCombination k (wordVector D hζ n) c) := fun c => by
      rw [Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
      rfl
    rw [wordLowering, map_add, hmap, ih]
    conv_rhs => rw [wordVector, ← Module.End.mul_apply, ← map_mul, hcomm, map_add, map_mul,
      LinearMap.add_apply, Module.End.mul_apply]
    congr 1
    split_ifs with h
    · subst h
      rw [Finsupp.linearCombination_single, genericAction_smul, map_sub, LinearMap.smul_apply,
        LinearMap.sub_apply, genericAction_K_apply hζ (mem_weightSpace_wordVector hζ hn w),
        genericAction_K_apply hζ (mem_weightSpace_wordVector hζ hn w),
        map_neg, ← sub_smul, smul_smul, commutatorValue, map_inv₀, map_sub,
        CartanDatum.weightPairing_rootHom]
      congr 3
      rw [← zpow_natCast qVar, ← zpow_neg, map_qVar_zpow, map_qVar_zpow]
    · simp

end Words

variable {n : I → ℕ} {η₀ : I →₀ ℤ} {σ : k →+* k}

include hζ in
/-- A singular vector of a Weyl module that is not of the highest weight is zero. -/
lemma eq_zero_of_singular (hD : D.IsFiniteType) {s : kˣ} (hs : s ^ D.weightDenominator = ζ)
    {μ : I → ℤ} (hμ : μ ≠ fun i => (n i : ℤ)) {v : WeylModule D ζ n}
    (hv : v ∈ weightSpace D ζ _ μ)
    (hE : ∀ i, genericAction D hζ _ (QuantumGroup.E i) v = 0) : v = 0 := by
  rcases isEmpty_or_nonempty I with hI | hI
  · exact absurd (Subsingleton.elim _ _) hμ
  obtain ⟨word, hword⟩ := hD.exists_isLongestWord
  have := finiteDimensional_weylModule (ζ := ζ) (n := n) hD
  have hord : orderOf (ζ ^ D.symmetriserGcd) = 0 := orderOf_eq_zero_iff'.2 fun m hm => by
      rw [← pow_mul]
      exact pow_ne_one_of_evalLaurent hζ (Nat.mul_pos D.symmetriserGcd_pos hm)
  have := isSimpleModule_weylModule_of_orderOf_eq_zero hD hs hword hord n
  obtain ⟨top, bot, t, ht⟩ := exists_hasExtremeWeights hζ hD (isTypeOne_weylModule D ζ n)
  have htop : top = fun i => (n i : ℤ) := by
    by_contra h
    exact weylVector_ne_zero D ζ n (ht.singular _ (Ne.symm h) _ weylVector_mem_weightSpace
      fun i => by rw [genericAction_E]; exact dividedE_smul_weylVector i one_ne_zero)
  exact ht.singular μ (htop ▸ hμ) v hv hE

include hζ in
/-- The linear relations between the products of one degree are kept by `σ` with the signs. -/
lemma linearCombination_signed_eq_zero (hD : D.IsFiniteType) {s : kˣ}
    (hs : s ^ D.weightDenominator = ζ) (hσ : σ (ζ : k) = -(ζ : k))
    (hn : D.weightLattice.rootHom η₀ = fun i => (n i : ℤ)) {η : I →₀ ℤ} {c : List I →₀ k}
    (hc : ∀ w ∈ c.support, wordDegree η₀ w = η)
    (h0 : Finsupp.linearCombination k (wordVector D hζ n) c = 0) :
    (c.sum fun w a => ((((wordSign D η₀ w : ℤˣ) : ℤ) : k) * σ a) • wordVector D hζ n w) = 0 := by
  classical
  have hfd := finiteDimensional_weylModule (ζ := ζ) (n := n) hD
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ w ∈ c.support, w.length = r := by
    refine ⟨((∑ i, η₀ i) - ∑ i, η i).toNat, fun w hw => ?_⟩
    rw [← hc w hw, wordDegree_sum]
    omega
  induction r generalizing η c with
  | zero =>
    have e : c = single [] (c []) := Finsupp.ext fun w => by
      rcases eq_or_ne w [] with rfl | hw
      · simp
      · rw [Finsupp.single_eq_of_ne hw]
        by_contra h
        exact hw (List.length_eq_zero_iff.1 (hr w (Finsupp.mem_support_iff.2 h)))
    rw [e, Finsupp.linearCombination_single, smul_eq_zero] at h0
    rw [e]
    rcases h0 with h0 | h0
    · simp [h0]
    · exact absurd h0 (weylVector_ne_zero D ζ n)
  | succ r ih =>
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    obtain ⟨w₀, hw₀⟩ := Finsupp.support_nonempty_iff.2 hc0
    refine eq_zero_of_singular hζ hD hs (μ := D.weightLattice.rootHom η) (fun e => ?_)
      (sum_mem fun w hw => Submodule.smul_mem _ _
        (hc w hw ▸ (mem_weightSpace_wordVector hζ hn w))) fun j => ?_
    · have := wordDegree_sum η₀ w₀
      rw [hc w₀ hw₀, hD.rootHom_injective (e.trans hn.symm), hr w₀ hw₀] at this
      omega
    have hE := fun w => linearCombination_wordLowering hζ hn j w
    set c' : List I →₀ k := c.sum fun w a => a • wordLowering D (ζ := ζ) η₀ j w with hc'
    have hsupp : ∀ v ∈ c'.support, ∃ w ∈ c.support, wordLowering D (ζ := ζ) η₀ j w v ≠ 0 := by
      intro v hv
      obtain ⟨w, hw, hwv⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hv)
      exact ⟨w, hw, right_ne_zero_of_mul (Finsupp.mem_support_iff.1 hwv)⟩
    have hdeg : ∀ v ∈ c'.support, wordDegree η₀ v = η + single j 1 := fun v hv => by
      obtain ⟨w, hw, h⟩ := hsupp v hv
      rw [wordDegree_of_wordLowering_ne_zero h, hc w hw]
    have hlen : ∀ v ∈ c'.support, v.length = r := fun v hv => by
      obtain ⟨w, hw, h⟩ := hsupp v hv
      have h1 := congrArg (fun f : I →₀ ℤ => ∑ i, f i) (wordDegree_of_wordLowering_ne_zero h)
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, wordDegree_sum,
        Finsupp.univ_sum_single_apply, hr w hw, Nat.cast_add, Nat.cast_one] at h1
      omega
    have h0' : Finsupp.linearCombination k (wordVector D hζ n) c' = 0 := by
      simp only [hc', Finsupp.sum, map_sum, map_smul, hE]
      simp only [← map_smul, ← map_sum]
      rw [show ∑ w ∈ c.support, c w • wordVector D hζ n w = 0 from
        (Finsupp.linearCombination_apply k c).symm.trans h0, map_zero]
    have := ih hdeg h0' hlen
    have hlin : (c'.sum fun v a =>
        ((((wordSign D η₀ v : ℤˣ) : ℤ) : k) * σ a) • wordVector D hζ n v) =
        c.sum fun w a => (wordLowering D (ζ := ζ) η₀ j w).sum fun v e =>
          ((((wordSign D η₀ v : ℤˣ) : ℤ) : k) * σ (a * e)) • wordVector D hζ n v := by
      rw [hc', Finsupp.sum_sum_index (fun v => by simp) fun v a a' => by
        rw [map_add, mul_add, add_smul]]
      exact Finsupp.sum_congr fun w _ => Finsupp.sum_smul_index (by simp)
    set ε : ℤˣ := (D.parityForm (η + single j 1) (single j 1) + D.d j).negOnePow with hε
    have hsign : ∀ w ∈ c.support, ∀ v, (((wordSign D η₀ v : ℤˣ) : ℤ) : k) *
        σ (c w * wordLowering D (ζ := ζ) η₀ j w v) =
          ((ε : ℤ) : k) * (((((wordSign D η₀ w : ℤˣ) : ℤ) : k) * σ (c w)) *
            wordLowering D (ζ := ζ) η₀ j w v) := fun w hw v => by
      rw [map_mul, map_wordLowering hσ, hc w hw, ← hε]
      push_cast
      have h : (((wordSign D η₀ v : ℤˣ) : ℤ) : k) * (((wordSign D η₀ v : ℤˣ) : ℤ) : k) = 1 := by
        rcases Int.units_eq_one_or (wordSign D η₀ v) with h | h <;> simp [h]
      linear_combination ((ε : ℤ) : k) * (((wordSign D η₀ w : ℤˣ) : ℤ) : k) * σ (c w) *
        wordLowering D (ζ := ζ) η₀ j w v * h
    have key : ((ε : ℤ) : k) • genericAction D hζ _ (QuantumGroup.E j)
        (c.sum fun w a => ((((wordSign D η₀ w : ℤˣ) : ℤ) : k) * σ a) • wordVector D hζ n w) =
          0 := by
      rw [← this, hlin, map_finsuppSum, Finsupp.smul_sum]
      refine Finsupp.sum_congr fun w hw => ?_
      rw [map_smul, ← hE, Finsupp.linearCombination_apply, Finsupp.smul_sum, Finsupp.smul_sum]
      refine Finsupp.sum_congr fun v _ => ?_
      rw [smul_smul, smul_smul, hsign w hw v, mul_assoc]
    refine (smul_eq_zero.1 key).resolve_left ?_
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]

include hζ in
/-- A Weyl module of a highest weight in the root lattice has a parity basis. -/
theorem exists_isParityBasis_weylModule (hD : D.IsFiniteType) {s : kˣ}
    (hs : s ^ D.weightDenominator = ζ) (hσ : σ (ζ : k) = -(ζ : k))
    (hn : D.weightLattice.rootHom η₀ = fun i => (n i : ℤ)) :
    ∃ (S : Set (List I)) (_ : Fintype S) (b : Module.Basis S k (WeylModule D ζ n)),
      IsParityBasis D hζ σ b (fun a => wordDegree η₀ a.1) fun a => wordSign D η₀ a.1 := by
  classical
  have hfd := finiteDimensional_weylModule (ζ := ζ) (n := n) hD
  set M := wordVector D hζ n
  obtain ⟨κ, e, he, hspan, hli⟩ := exists_linearIndependent' k M
  have htop : Submodule.span k (Set.range M) = ⊤ :=
    weylModule_induction hζ _ (Submodule.subset_span ⟨[], rfl⟩) fun i v hv => by
      induction hv using Submodule.span_induction with
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
      | mem x hx => obtain ⟨w, rfl⟩ := hx; exact Submodule.subset_span ⟨i :: w, rfl⟩
  let f : κ ≃ Set.range e := Equiv.ofInjective e he
  let b : Module.Basis (Set.range e) k (WeylModule D ζ n) :=
    (Module.Basis.mk hli (hspan.trans htop).ge).reindex f
  have hb : ∀ a : Set.range e, b a = M a.1 := fun a => by
    obtain ⟨c, rfl⟩ := f.surjective a
    simp [b, f]
  have hfin : Finite (Set.range e) := b.linearIndependent.finite
  have hwt : ∀ a, b a ∈ weightSpace D ζ _ (D.weightLattice.rootHom (wordDegree η₀ a.1)) :=
    fun a => hb a ▸ mem_weightSpace_wordVector hζ hn a.1
  refine ⟨Set.range e, Fintype.ofFinite _, b, hwt, fun i a a' => ?_, fun μ v hv hE => ?_⟩
  · -- the coordinates of `F i` give a relation in one degree
    set w : List I := i :: a.1
    have hF : genericAction D hζ _ (QuantumGroup.F i) (b a) = M w := by rw [hb]; rfl
    rw [hF]
    have hdeg : ∀ x, b.repr (M w) x ≠ 0 → wordDegree η₀ x.1 = wordDegree η₀ w := fun x hx =>
      hD.rootHom_injective (eq_of_repr_ne_zero hζ b hwt
        (fun j => (mem_weightSpace.1 (mem_weightSpace_wordVector hζ hn w)).1 j) hx)
    set r : List I →₀ k := (b.repr (M w)).mapDomain Subtype.val with hr
    have hM : ∀ (φ : List I → k) (c : Set.range e →₀ k),
        ((c.mapDomain Subtype.val).sum fun u x => (φ u * σ x) • M u) =
          c.sum fun x y => (φ x.1 * σ y) • b x := fun φ c => by
      rw [Finsupp.sum_mapDomain_index (fun u => by simp) fun u x y => by
        rw [map_add, mul_add, add_smul]]
      simp only [hb]
    have h0 : Finsupp.linearCombination k M (r - single w 1) = 0 := by
      rw [map_sub, hr, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_single,
        one_smul, sub_eq_zero,
        show M ∘ Subtype.val = (b : Set.range e → WeylModule D ζ n) from (funext hb).symm]
      exact b.linearCombination_repr _
    have hrel := linearCombination_signed_eq_zero hζ hD hs hσ hn (η := wordDegree η₀ w)
      (c := r - single w 1) (fun u hu => ?_) h0
    · rw [Finsupp.sum_sub_index (fun u x y => by rw [map_sub, mul_sub, sub_smul]), sub_eq_zero,
        Finsupp.sum_single_index (by simp), map_one, mul_one, hr,
        hM (fun u => (((wordSign D η₀ u : ℤˣ) : ℤ) : k))] at hrel
      have := congrArg (fun x => b.repr x a') hrel
      simp only [map_finsuppSum, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.sum_apply, Finsupp.single_apply, Finsupp.coe_smul, Pi.smul_apply] at this
      rw [Finsupp.sum_ite_eq'] at this
      rcases eq_or_ne (b.repr (M w) a') 0 with h | h
      · simp [h]
      rw [if_pos (Finsupp.mem_support_iff.2 h)] at this
      have hs' : (((wordSign D η₀ a'.1 : ℤˣ) : ℤ) : k) * (((wordSign D η₀ a'.1 : ℤˣ) : ℤ) : k) =
          1 := by rcases Int.units_eq_one_or (wordSign D η₀ a'.1) with h | h <;> simp [h]
      change σ _ = (((wordSign D η₀ w * wordSign D η₀ a'.1 : ℤˣ) : ℤ) : k) * _
      push_cast
      linear_combination (((wordSign D η₀ a'.1 : ℤˣ) : ℤ) : k) * this - σ (b.repr (M w) a') * hs'
    · rcases Finset.mem_union.1 (Finsupp.support_sub hu) with h | h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
        exact hdeg x (Finsupp.mem_support_iff.1 hx)
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
  · rcases eq_or_ne μ (fun i => (n i : ℤ)) with rfl | hμ
    · rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply]
      refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have h := hD.rootHom_injective ((eq_of_repr_ne_zero hζ b hwt
        (fun j => (mem_weightSpace.1 hv).1 j) (Finsupp.mem_support_iff.1 hx)).trans hn.symm)
      have hnil : x.1 = [] := List.length_eq_zero_iff.1 (by
        have := wordDegree_sum η₀ x.1
        rw [h] at this
        omega)
      refine ⟨x, fun i => ?_, rfl⟩
      rw [hb, hnil, genericAction_E]
      exact dividedE_smul_weylVector i one_ne_zero
    · rw [eq_zero_of_singular hζ hD hs hμ hv hE]
      exact zero_mem _

omit [Fintype I] in
/-- A finite product of modules with parity bases has one. -/
theorem IsParityBasis.pi [Fintype I] {J : Type*} [Fintype J] {V : J → Type*}
    [∀ j, AddCommGroup (V j)]
    [∀ j, Module k (V j)] [∀ j, Module (LusztigSpecialisation D ζ) (V j)]
    [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (V j)] {ι : J → Type*}
    {b : ∀ j, Module.Basis (ι j) k (V j)} {deg : ∀ j, ι j → I →₀ ℤ} {ε : ∀ j, ι j → ℤˣ}
    (h : ∀ j, IsParityBasis D hζ σ (b j) (deg j) (ε j)) :
    IsParityBasis D hζ σ (Pi.basis b) (fun a => deg a.1 a.2) fun a => ε a.1 a.2 := by
  classical
  refine ⟨fun a => mem_weightSpace_pi.2 fun j => ?_, fun i a a' => ?_, fun μ v hv hE => ?_⟩
  · obtain ⟨l, a⟩ := a
    rcases eq_or_ne j l with rfl | hj
    · simpa [Pi.basis_apply] using (h j).mem_weightSpace a
    · simp [Pi.basis_apply, hj]
  · obtain ⟨l, a⟩ := a
    obtain ⟨l', a'⟩ := a'
    simp only [Pi.basis_repr, genericAction_pi_apply, Pi.basis_apply]
    rcases eq_or_ne l' l with rfl | hl
    · simpa using (h l').map_F i a a'
    · simp [hl]
  · rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hj := (h j).singular_mem μ (v j) (mem_weightSpace_pi.1 hv j) fun i =>
      (genericAction_pi_apply hζ _ v j).symm.trans (congrFun (hE i) j)
    have := Submodule.mem_map_of_mem (f := LinearMap.single k V j) hj
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨⟨j, x⟩, fun i => funext fun l => ?_, by simp [Pi.basis_apply]⟩
    rw [genericAction_pi_apply, Pi.basis_apply]
    rcases eq_or_ne l j with rfl | hl
    · simpa using hx i
    · simp [hl]

end Canon.LusztigSpecialisation

end
