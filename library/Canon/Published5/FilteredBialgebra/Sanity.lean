import Canon.Models.AdditiveGroupHopf
import Canon.Published5.FilteredAlgebra.Sanity
import Canon.Published5.FilteredBialgebra
import Canon.Published5.GradedOperations
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for filtered bialgebras and filtered bases
-/

namespace Published5.FilteredBialgebraTests

open FilteredAlgebraTests TensorProduct

variable {K A ι : Type*} [Field K]

section WeightFiltration

variable [AddCommGroup A] [Module K A] (b : Module.Basis ι K A) (w : ι → ℕ)

/-- A vector lies in step `n` of the weight filtration exactly when its coordinates at the basis
vectors of weight less than `n` vanish. -/
theorem mem_weightFiltration_iff (n : ℕ) (x : A) :
    x ∈ weightFiltration b w n ↔ ∀ i, w i < n → b.repr x i = 0 := by
  change x ∈ Submodule.span K (b '' {i | n ≤ w i}) ↔ _
  rw [b.mem_span_image]
  constructor
  · intro h i hi
    by_contra hx
    exact absurd (h (Finsupp.mem_support_iff.2 hx)) (not_le.2 hi)
  · intro h i hi
    by_contra hx
    exact Finsupp.mem_support_iff.1 hi (h i (not_le.1 hx))

/-- A basis vector lies in the steps up to its weight and in no other. -/
theorem basis_mem_weightFiltration_iff (n : ℕ) (i : ι) :
    b i ∈ weightFiltration b w n ↔ n ≤ w i := by
  classical
  rw [mem_weightFiltration_iff]
  constructor
  · intro h
    by_contra hn
    simpa using h i (not_le.1 hn)
  · intro h j hj
    rw [b.repr_self, Finsupp.single_apply, if_neg]
    rintro rfl
    omega

/-- Step `n` of the filtration that the weight filtration induces on `A ⊗ A` consists of the
tensors whose coordinates at `b j ⊗ b l` vanish if `w j + w l < n`. -/
theorem mem_tensorAntidiagonal_iff (n : ℕ) (t : A ⊗[K] A) :
    t ∈ Submodule.tensorAntidiagonal (weightFiltration b w) n ↔
      ∀ j l, w j + w l < n → (b.tensorProduct b).repr t (j, l) = 0 := by
  constructor
  · intro h j l hjl
    have hle : Submodule.tensorAntidiagonal (weightFiltration b w) n ≤
        LinearMap.ker ((b.tensorProduct b).coord (j, l)) := by
      refine iSup₂_le fun pq hpq => Submodule.map₂_le.2 fun x hx y hy => ?_
      rw [LinearMap.mem_ker, TensorProduct.mk_apply, Module.Basis.coord_apply,
        Module.Basis.tensorProduct_repr_tmul_apply]
      rcases lt_or_ge (w j) pq.1 with h | h
      · rw [(mem_weightFiltration_iff b w _ _).1 hx j h, smul_eq_mul, mul_zero]
      · rw [(mem_weightFiltration_iff b w _ _).1 hy l (by omega), smul_eq_mul, zero_mul]
    exact LinearMap.mem_ker.1 (hle h)
  · intro h
    rw [← (b.tensorProduct b).linearCombination_repr t, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun jl hjl => Submodule.smul_mem _ _ ?_
    have hn : n ≤ w jl.1 + w jl.2 := by
      by_contra hlt
      exact Finsupp.mem_support_iff.1 hjl (h jl.1 jl.2 (not_le.1 hlt))
    rw [Module.Basis.tensorProduct_apply]
    refine Submodule.mem_iSup_of_mem (min (w jl.1) n, n - min (w jl.1) n)
      (Submodule.mem_iSup_of_mem (by dsimp only; omega) (Submodule.apply_mem_map₂ _ ?_ ?_))
    · exact (basis_mem_weightFiltration_iff b w _ _).2 (min_le_left _ _)
    · exact (basis_mem_weightFiltration_iff b w _ _).2 (by dsimp only; omega)

/-- Decreasing filtrations with the same steps are equal. -/
theorem filtration_ext {F G : DecreasingFiltration K A} (h : ∀ n, F n = G n) : F = G := by
  cases F
  cases G
  congr
  exact funext h

open DirectSum in
/-- For a basis of homogeneous vectors of a graded vector space, with their degrees as weights, the
weight filtration is the canonical decreasing filtration. -/
theorem weightFiltration_eq_canonicalDecreasingFiltration (𝒜 : ℕ → Submodule K A)
    [Decomposition 𝒜] (h : ∀ i, b i ∈ 𝒜 (w i)) :
    weightFiltration b w = canonicalDecreasingFiltration 𝒜 := by
  refine filtration_ext fun n => le_antisymm (Submodule.span_le.2 ?_) (iSup₂_le fun i hi x hx => ?_)
  · rintro _ ⟨i, hi, rfl⟩
    exact Submodule.mem_iSup_of_mem (w i) (Submodule.mem_iSup_of_mem hi (h i))
  · refine (mem_weightFiltration_iff b w n x).2 fun j hj => ?_
    let P : A →ₗ[K] A := (𝒜 (w j)).subtype ∘ₗ component K ℕ (fun i => 𝒜 i) (w j) ∘ₗ
      (decomposeLinearEquiv 𝒜).toLinearMap
    have hP : ∀ {m : ℕ} {y : A}, y ∈ 𝒜 m → P y = if m = w j then y else 0 := fun {m y} hy => by
      split_ifs with hm
      · subst hm
        exact decompose_of_mem_same 𝒜 hy
      · exact decompose_of_mem_ne 𝒜 hy hm
    have h₁ : b.coord j ∘ₗ P = b.coord j := b.ext fun l => by
      rw [LinearMap.comp_apply, hP (h l)]
      split_ifs with hl
      · rfl
      · rw [map_zero, b.coord_apply, b.repr_self,
          Finsupp.single_eq_of_ne fun hlj => hl (congrArg w hlj.symm)]
    rw [← b.coord_apply, ← h₁, LinearMap.comp_apply, hP hx, if_neg (by omega), map_zero]

/-- The steps of a weight filtration have intersection zero. -/
theorem iInf_weightFiltration : ⨅ n, weightFiltration b w n = ⊥ := by
  refine eq_bot_iff.2 fun x hx => b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_)
  exact (mem_weightFiltration_iff b w (w i + 1) x).1 (Submodule.mem_iInf _ |>.1 hx _) i
    (Nat.lt_succ_self _)

/-- Every decreasing filtration of finite length of a vector space is the weight filtration of some
basis. -/
theorem exists_weightFiltration_eq (F : DecreasingFiltration K A) {N : ℕ} (hN : F N = ⊥) :
    ∃ (s : Set A) (b : Module.Basis s K A) (w : s → ℕ), weightFiltration b w = F := by
  classical
  have key : ∀ m ≤ N, ∃ s : Set A, s ⊆ F (N - m) ∧ LinearIndepOn K id s ∧
      ∀ n, N - m ≤ n → F n = Submodule.span K (s ∩ F n) := by
    intro m
    induction m with
    | zero =>
      refine fun _ => ⟨∅, Set.empty_subset _, linearIndepOn_empty K id, fun n hn => ?_⟩
      rw [Set.empty_inter, Submodule.span_empty]
      exact eq_bot_iff.2 ((F.antitone hn).trans hN.le)
    | succ m ih =>
      intro hm
      obtain ⟨s, hs, hli, hspan⟩ := ih (by omega)
      obtain ⟨t, ht, hst, hFt, hlt⟩ := exists_linearIndepOn_id_extension hli
        (hs.trans (F.antitone (by omega : N - (m + 1) ≤ N - m)))
      refine ⟨t, ht, hlt, fun n hn => le_antisymm ?_ (Submodule.span_le.2 Set.inter_subset_right)⟩
      rcases hn.eq_or_lt with rfl | hn
      · rwa [Set.inter_eq_left.2 ht]
      · exact (hspan n (by omega)).le.trans
          (Submodule.span_mono (Set.inter_subset_inter_left _ hst))
  obtain ⟨s, -, hli, hspan⟩ := key N le_rfl
  have hs : ⊤ ≤ Submodule.span K s := by
    rw [← F.zero_eq_top, hspan 0 (by omega)]
    exact Submodule.span_mono Set.inter_subset_left
  let b : Module.Basis s K A := Module.Basis.mk hli (by simpa using hs)
  refine ⟨s, b, fun x => Nat.findGreatest (fun n => (x : A) ∈ F n) N, filtration_ext fun n => ?_⟩
  have hb : b '' {i | n ≤ Nat.findGreatest (fun n => (i : A) ∈ F n) N} = s ∩ F n := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [show b i = i from Module.Basis.mk_apply _ _ _]
      refine ⟨i.2, F.antitone hi ?_⟩
      exact Nat.findGreatest_spec (P := fun n => (i : A) ∈ F n) (Nat.zero_le N)
        (F.zero_eq_top ▸ Submodule.mem_top)
    · rintro ⟨hx, hxn⟩
      refine ⟨⟨x, hx⟩, Nat.le_findGreatest ?_ hxn, Module.Basis.mk_apply _ _ _⟩
      by_contra hn
      have h0 : x ∈ F N := F.antitone (not_le.1 hn).le hxn
      rw [hN, Submodule.mem_bot] at h0
      exact LinearIndepOn.ne_zero hli hx h0
  change Submodule.span K (b '' _) = _
  rw [hb, ← hspan n (by omega)]

end WeightFiltration

section Directions

variable [Ring A] [Bialgebra K A]

/-- For a decreasing filtration the condition is the one of the library. -/
theorem isFilteredBialgebra_decreasing_iff (F : DecreasingFiltration K A) :
    IsFilteredBialgebra (.decreasing F) ↔ F.IsBialgebraFiltration :=
  ⟨fun h => ⟨⟨h.one_mem, h.mul_le⟩, ⟨h.comul_mem⟩⟩, fun h =>
    { one_mem := h.isAlgebraFiltration.one_mem
      mul_le := h.isAlgebraFiltration.mul_le
      comul_mem := h.isCoalgebraFiltration.comul_mem }⟩

/-- Example: a graded bialgebra is a filtered bialgebra with its canonical increasing filtration by
the sums of the parts of degree at most `n`. -/
theorem isFilteredBialgebra_canonicalIncreasingFiltration (𝒜 : ℕ → Submodule K A)
    [GradedBialgebra 𝒜] :
    IsFilteredBialgebra (.increasing (DirectSum.canonicalIncreasingFiltration 𝒜)) where
  __ := (isFilteredAlgebra_canonical 𝒜).1
  __ := (isFilteredCoalgebra_canonical 𝒜).1

end Directions

section FilteredBasis

variable [Ring A] [Bialgebra K A] (b : Module.Basis ι K A) (w : ι → ℕ)

/-- The weight filtration makes a bialgebra a filtered bialgebra exactly when, in the structure
constants of the basis, products have at least the sum of the weights of their factors and
coproducts at least the weight of their argument. -/
theorem isFilteredBialgebra_weightFiltration_iff :
    IsFilteredBialgebra (.decreasing (weightFiltration b w)) ↔
      (∀ i j l, w l < w i + w j → b.repr (b i * b j) l = 0) ∧
      ∀ i j l, w j + w l < w i →
        (b.tensorProduct b).repr (Coalgebra.comul (R := K) (b i)) (j, l) = 0 := by
  constructor
  · intro h
    refine ⟨fun i j l hl => ?_, fun i j l hl => ?_⟩
    · have := h.mul_le (w i) (w j) (Submodule.mul_mem_mul
        ((basis_mem_weightFiltration_iff b w _ _).2 le_rfl)
        ((basis_mem_weightFiltration_iff b w _ _).2 le_rfl))
      exact (mem_weightFiltration_iff b w _ _).1 this l hl
    · exact (mem_tensorAntidiagonal_iff b w _ _).1 (h.comul_mem (w i) (b i)
        ((basis_mem_weightFiltration_iff b w _ _).2 le_rfl)) j l hl
  · rintro ⟨hmul, hcomul⟩
    refine { one_mem := (weightFiltration b w).zero_eq_top.ge Submodule.mem_top
             mul_le := fun p q => ?_
             comul_mem := fun n => ?_ }
    · change Submodule.span K _ * Submodule.span K _ ≤ _
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
      exact (mem_weightFiltration_iff b w _ _).2 fun l hl =>
        hmul i j l (hl.trans_le (add_le_add hi hj))
    · refine fun a ha => (Submodule.span_le (p := (Submodule.tensorAntidiagonal
        (weightFiltration b w) n).comap (Coalgebra.comul (R := K)))).2 ?_ ha
      rintro _ ⟨i, hi, rfl⟩
      exact (mem_tensorAntidiagonal_iff b w _ _).2 fun j l hl => hcomul i j l (hl.trans_le hi)

/-- A basis with weights is filtered exactly when, in its structure constants, products have at
least the sum of the weights of their factors, coproducts at least the weight of their argument,
and the counit is zero in positive weight. -/
theorem isFilteredBasis_iff :
    IsFilteredBasis b w ↔
      (∀ i j l, w l < w i + w j → b.repr (b i * b j) l = 0) ∧
      (∀ i j l, w j + w l < w i →
        (b.tensorProduct b).repr (Coalgebra.comul (R := K) (b i)) (j, l) = 0) ∧
      ∀ i, 0 < w i → Coalgebra.counit (R := K) (b i) = 0 := by
  rw [← and_assoc, ← isFilteredBialgebra_weightFiltration_iff]
  exact ⟨fun h => ⟨h.toIsFilteredBialgebra, h.counit_eq_zero⟩, fun h =>
    { __ := h.1, counit_eq_zero := h.2 }⟩

/-- A basis with weights is filtered exactly when its weight filtration satisfies the two conditions
under which the associated graded space is a bialgebra (`Published5.gradedBialgebra`): it makes `A`
a filtered bialgebra, and the counit respects it. -/
theorem isFilteredBasis_iff_hasFilteredCounit :
    IsFilteredBasis b w ↔ IsFilteredBialgebra (.decreasing (weightFiltration b w)) ∧
      HasFilteredCounit (.decreasing (weightFiltration b w)) := by
  refine ⟨fun h => ⟨h.toIsFilteredBialgebra, fun a ha => ?_⟩, fun h =>
    { __ := h.1, counit_eq_zero := fun i hi => h.2 _ ?_ }⟩
  · refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker
      (Coalgebra.counit (R := K) (A := A)))).2 ?_ ha)
    rintro _ ⟨i, hi, rfl⟩
    exact h.counit_eq_zero i hi
  · exact (basis_mem_weightFiltration_iff b w 1 i).2 hi

/-- Every basis of a bialgebra, with all weights zero, is a filtered basis. -/
theorem isFilteredBasis_zero : IsFilteredBasis b fun _ => 0 :=
  (isFilteredBasis_iff b _).2 ⟨fun _ _ _ h => absurd h (by simp), fun _ _ _ h => absurd h (by simp),
    fun _ h => absurd h (lt_irrefl _)⟩

/-- An idempotent vector of a filtered basis has weight zero. -/
theorem weight_eq_zero (h : IsFilteredBasis b w) {i : ι} (hi : b i * b i = b i) : w i = 0 := by
  by_contra hw
  have h1 := ((isFilteredBasis_iff b w).1 h).1 i i i (by omega)
  rw [hi, b.repr_self, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

/-- A group-like vector of a filtered basis has weight zero. -/
theorem weight_eq_zero_of_isGroupLikeElem (h : IsFilteredBasis b w) {i : ι}
    (hi : IsGroupLikeElem K (b i)) : w i = 0 := by
  by_contra hw
  exact one_ne_zero (hi.counit_eq_one.symm.trans (h.counit_eq_zero i (Nat.pos_of_ne_zero hw)))

end FilteredBasis

/-- Step `0` of an increasing filtration that makes `A` a filtered bialgebra is a subbialgebra: it
contains `1`, the products of its elements and their coproducts. -/
theorem isSubbialgebra_zero [Ring A] [Bialgebra K A] (F : IncreasingFiltration K A)
    (h : IsFilteredBialgebra (.increasing F)) :
    1 ∈ F 0 ∧ (∀ x ∈ F 0, ∀ y ∈ F 0, x * y ∈ F 0) ∧ ∀ x ∈ F 0,
      Coalgebra.comul (R := K) x ∈ Submodule.map₂ (TensorProduct.mk K A A) (F 0) (F 0) := by
  refine ⟨h.one_mem, fun x hx y hy => h.mul_le 0 0 (Submodule.mul_mem_mul hx hy), fun x hx => ?_⟩
  refine (iSup₂_le fun pq hpq => ?_ : Submodule.tensorAntidiagonal F 0 ≤ _) (h.comul_mem 0 x hx)
  rw [show pq = (0, 0) from Prod.ext (by omega) (by omega)]

section Augmentation

variable (K A) [Ring A] [Bialgebra K A]

/-- The augmentation ideal of a bialgebra, as a subspace. -/
abbrev augmentation : Submodule K A :=
  LinearMap.ker (Coalgebra.counit (R := K) (A := A))

/-- The filtration of a bialgebra by the powers of its augmentation ideal. -/
def augmentationFiltration : DecreasingFiltration K A where
  toFun n := ⊤ * augmentation K A ^ n
  zero_eq_top := by rw [pow_zero, mul_one]
  antitone := antitone_nat_of_succ_le fun n => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul' le_top le_rfl

variable {K A}

/-- The augmentation ideal is a right ideal. -/
theorem augmentation_mul_top_le : augmentation K A * ⊤ ≤ augmentation K A :=
  Submodule.mul_le.2 fun x hx y _ => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [Bialgebra.counit_mul, hx, zero_mul]

/-- The powers of the augmentation ideal are right ideals. -/
theorem augmentation_pow_mul_top_le (n : ℕ) :
    augmentation K A ^ n * ⊤ ≤ ⊤ * augmentation K A ^ n := by
  induction n with
  | zero => rw [pow_zero, one_mul, mul_one]
  | succ n ih =>
    calc augmentation K A ^ (n + 1) * ⊤ = augmentation K A ^ n * (augmentation K A * ⊤) := by
          rw [pow_succ, mul_assoc]
      _ ≤ augmentation K A ^ n * augmentation K A := mul_le_mul' le_rfl augmentation_mul_top_le
      _ = 1 * augmentation K A ^ (n + 1) := by rw [one_mul, pow_succ]
      _ ≤ ⊤ * augmentation K A ^ (n + 1) := mul_le_mul' le_top le_rfl

/-- Step `1` of the filtration by the powers of the augmentation ideal is the ideal itself. -/
theorem augmentationFiltration_one_le : augmentationFiltration K A 1 ≤ augmentation K A := by
  change ⊤ * augmentation K A ^ 1 ≤ _
  rw [pow_one]
  refine Submodule.mul_le.2 fun x _ y hy => ?_
  rw [LinearMap.mem_ker] at hy ⊢
  rw [Bialgebra.counit_mul, hy, mul_zero]

/-- For a filtration compatible with the product, the induced steps on `A ⊗ A` multiply. -/
theorem tensorAntidiagonal_mul_le {F : ℕ → Submodule K A} (hF : ∀ p q, F p * F q ≤ F (p + q))
    (m n : ℕ) : Submodule.tensorAntidiagonal F m * Submodule.tensorAntidiagonal F n ≤
      Submodule.tensorAntidiagonal F (m + n) := by
  rw [Submodule.tensorAntidiagonal, Submodule.tensorAntidiagonal]
  simp only [Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup₂_le fun rs hrs => iSup₂_le fun pq hpq => ?_
  rw [Submodule.map₂_eq_span_image2, Submodule.map₂_eq_span_image2, Submodule.span_mul_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨c, hc, d, hd, rfl⟩, rfl⟩
  refine Submodule.mem_iSup_of_mem (pq.1 + rs.1, pq.2 + rs.2) (Submodule.mem_iSup_of_mem
    (by dsimp only; omega) ?_)
  simp only [TensorProduct.mk_apply, Algebra.TensorProduct.tmul_mul_tmul]
  exact Submodule.apply_mem_map₂ _ (hF _ _ (Submodule.mul_mem_mul ha hc))
    (hF _ _ (Submodule.mul_mem_mul hb hd))

/-- The coproduct of an element of the augmentation ideal `I` lies in `A ⊗ I + I ⊗ A`. -/
theorem comul_mem_of_mem_augmentation {x : A} (hx : x ∈ augmentation K A) :
    Coalgebra.comul (R := K) x ∈
      Submodule.tensorAntidiagonal (augmentationFiltration K A) 1 := by
  have key : ∀ t : A ⊗[K] A, t - (LinearMap.mul' K K (TensorProduct.map (Coalgebra.counit (R := K))
      (Coalgebra.counit (R := K)) t)) • (1 ⊗ₜ[K] 1 : A ⊗[K] A) ∈
        Submodule.tensorAntidiagonal (augmentationFiltration K A) 1 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht =>
      rw [map_add, map_add, add_smul, add_sub_add_comm]
      exact add_mem hs ht
    | tmul a b =>
      have e : ∀ a : A, a - algebraMap K A (Coalgebra.counit (R := K) a) ∈
          augmentationFiltration K A 1 := fun a => by
        change _ ∈ ⊤ * augmentation K A ^ 1
        rw [pow_one, ← one_mul (a - _)]
        refine Submodule.mul_mem_mul Submodule.mem_top ?_
        rw [LinearMap.mem_ker, map_sub, Bialgebra.counit_algebraMap, sub_self]
      have h0 : ∀ a : A, a ∈ augmentationFiltration K A 0 := fun a =>
        (augmentationFiltration K A).zero_eq_top ▸ Submodule.mem_top
      have : a ⊗ₜ[K] b - (LinearMap.mul' K K (TensorProduct.map (Coalgebra.counit (R := K))
          (Coalgebra.counit (R := K)) (a ⊗ₜ[K] b))) • (1 ⊗ₜ[K] 1 : A ⊗[K] A) =
          (a - algebraMap K A (Coalgebra.counit (R := K) a)) ⊗ₜ[K] b +
            algebraMap K A (Coalgebra.counit (R := K) a) ⊗ₜ[K]
              (b - algebraMap K A (Coalgebra.counit (R := K) b)) := by
        rw [TensorProduct.map_tmul, LinearMap.mul'_apply, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, sub_tmul, tmul_sub, tmul_smul, ← smul_tmul', ← smul_tmul',
          smul_smul, mul_comm (Coalgebra.counit (R := K) b)]
        abel
      rw [this]
      refine add_mem ?_ ?_
      · exact Submodule.mem_iSup_of_mem (1, 0) (Submodule.mem_iSup_of_mem rfl
          (Submodule.apply_mem_map₂ _ (e a) (h0 b)))
      · exact Submodule.mem_iSup_of_mem (0, 1) (Submodule.mem_iSup_of_mem rfl
          (Submodule.apply_mem_map₂ _ (h0 _) (e b)))
  have h := key (Coalgebra.comul (R := K) x)
  have hε : LinearMap.mul' K K (TensorProduct.map (Coalgebra.counit (R := K))
      (Coalgebra.counit (R := K)) (Coalgebra.comul (R := K) x)) = 0 := by
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
      LinearMap.lTensor_tmul, LinearMap.mem_ker.1 hx, tmul_zero, map_zero]
  rwa [hε, zero_smul, sub_zero] at h

/-- The powers of the augmentation ideal multiply. -/
theorem augmentationFiltration_mul_le (p q : ℕ) :
    augmentationFiltration K A p * augmentationFiltration K A q ≤
      augmentationFiltration K A (p + q) :=
  calc ⊤ * augmentation K A ^ p * (⊤ * augmentation K A ^ q)
      = ⊤ * (augmentation K A ^ p * ⊤) * augmentation K A ^ q := by simp only [mul_assoc]
    _ ≤ ⊤ * (⊤ * augmentation K A ^ p) * augmentation K A ^ q :=
        mul_le_mul' (mul_le_mul' le_rfl (augmentation_pow_mul_top_le p)) le_rfl
    _ = ⊤ * ⊤ * augmentation K A ^ (p + q) := by simp only [mul_assoc, pow_add]
    _ ≤ ⊤ * augmentation K A ^ (p + q) := mul_le_mul' le_top le_rfl

/-- Step `0` of the filtration of `A ⊗ A` by the powers of the augmentation ideal is everything. -/
theorem tensorAntidiagonal_zero :
    Submodule.tensorAntidiagonal (augmentationFiltration K A) 0 = ⊤ := by
  refine eq_top_iff.2 fun t _ => ?_
  have h0 : ∀ a : A, a ∈ augmentationFiltration K A 0 := fun a =>
    (augmentationFiltration K A).zero_eq_top ▸ Submodule.mem_top
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add s t hs ht => exact add_mem (hs trivial) (ht trivial)
  | tmul a b =>
    exact Submodule.mem_iSup_of_mem (0, 0) (Submodule.mem_iSup_of_mem rfl
      (Submodule.apply_mem_map₂ _ (h0 a) (h0 b)))

variable (K A) in
/-- Example: with the powers of its augmentation ideal every bialgebra is a filtered bialgebra. -/
theorem isFilteredBialgebra_augmentationFiltration :
    IsFilteredBialgebra (.decreasing (augmentationFiltration K A)) := by
  refine { one_mem := ?_, mul_le := augmentationFiltration_mul_le, comul_mem := fun n a ha => ?_ }
  · exact (augmentationFiltration K A).zero_eq_top.ge Submodule.mem_top
  · have hpow : ∀ n, (augmentation K A ^ n).map (Bialgebra.comulAlgHom K A).toLinearMap ≤
        Submodule.tensorAntidiagonal (augmentationFiltration K A) n := by
      intro n
      induction n with
      | zero => rw [tensorAntidiagonal_zero]; exact le_top
      | succ n ih =>
        rw [pow_succ, Submodule.map_mul]
        refine (mul_le_mul' ih ?_).trans
          (tensorAntidiagonal_mul_le augmentationFiltration_mul_le n 1)
        rintro _ ⟨x, hx, rfl⟩
        exact comul_mem_of_mem_augmentation hx
    have h : (⊤ * augmentation K A ^ n).map (Bialgebra.comulAlgHom K A).toLinearMap ≤
        Submodule.tensorAntidiagonal (augmentationFiltration K A) n := by
      rw [Submodule.map_mul]
      refine (mul_le_mul' ?_ (hpow n)).trans
        ((tensorAntidiagonal_mul_le augmentationFiltration_mul_le 0 n).trans_eq (by rw [zero_add]))
      rw [tensorAntidiagonal_zero]
      exact le_top
    exact h ⟨a, ha, rfl⟩

end Augmentation

section Examples

/-- The products of the monomials in the bialgebra `K[ℕ] = K[X]`, in their coordinates. -/
theorem repr_monomial_mul (i j l : ℕ) :
    (AddMonoidAlgebra.basis ℕ K).repr (AddMonoidAlgebra.basis ℕ K i * AddMonoidAlgebra.basis ℕ K j)
      l = if i + j = l then 1 else 0 := by
  rw [AddMonoidAlgebra.basis_apply, AddMonoidAlgebra.basis_apply,
    AddMonoidAlgebra.single_mul_single, one_mul, ← AddMonoidAlgebra.basis_apply,
    Module.Basis.repr_self, Finsupp.single_apply]

/-- The `X`-adic filtration makes the bialgebra `K[ℕ] = K[X]`, with `X` group-like, a filtered
algebra and a filtered coalgebra: it is the weight filtration of the monomials, with the degree as
weight. -/
theorem isFilteredBialgebra_monomials :
    IsFilteredBialgebra (.decreasing (weightFiltration (AddMonoidAlgebra.basis ℕ K) id)) := by
  classical
  refine (isFilteredBialgebra_weightFiltration_iff _ _).2 ⟨fun i j l hl => ?_, fun i j l hl => ?_⟩
  · rw [repr_monomial_mul, if_neg]
    rintro rfl
    exact lt_irrefl _ hl
  · have h : Coalgebra.comul (R := K) (AddMonoidAlgebra.basis ℕ K i) =
        (AddMonoidAlgebra.basis ℕ K).tensorProduct (AddMonoidAlgebra.basis ℕ K) (i, i) := by
      rw [Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply,
        AddMonoidAlgebra.comul_single]
      simp
    rw [h, Module.Basis.repr_self, Finsupp.single_apply, if_neg]
    rintro ⟨⟩
    simp only [id_eq] at hl
    omega

/-- Nothing is asked of the counit: with `X` group-like it is `1` on every power of `X`, so that it
vanishes on no step of the `X`-adic filtration. -/
theorem exists_counit_eq_one_monomials (n : ℕ) :
    ∃ x ∈ weightFiltration (AddMonoidAlgebra.basis ℕ K) id n, Coalgebra.counit (R := K) x = 1 :=
  ⟨_, (basis_mem_weightFiltration_iff _ _ n n).2 le_rfl, by
    rw [AddMonoidAlgebra.basis_apply, AddMonoidAlgebra.counit_single, CommSemiring.counit_apply]⟩

/-- Non-example: the monomials of `K[ℕ] = K[X]`, with `X` group-like and the degree as weight, are
not a filtered basis, as the counit of `X` is `1`. -/
theorem not_isFilteredBasis_monomials_id : ¬ IsFilteredBasis (AddMonoidAlgebra.basis ℕ K) id :=
  fun h => by
    have h1 := h.counit_eq_zero 1 one_pos
    rw [AddMonoidAlgebra.basis_apply, AddMonoidAlgebra.counit_single] at h1
    exact one_ne_zero h1

/-- Non-example: if `X` alone has weight `1`, the monomials are not a filtered basis of `K[X]`, as
`X * X` has weight `0`. -/
theorem not_isFilteredBasis_monomials :
    ¬ IsFilteredBasis (AddMonoidAlgebra.basis ℕ K) (Pi.single 1 1) := fun h => by
  have h1 := ((isFilteredBasis_iff _ _).1 h).1 1 1 2 (by decide)
  rw [repr_monomial_mul, if_pos rfl] at h1
  exact one_ne_zero h1

variable (K) in
/-- The filtration of `K[ℕ] = K[X]` by the degree. -/
noncomputable def degreeFiltration : IncreasingFiltration K (AddMonoidAlgebra K ℕ) where
  toFun n := Submodule.span K (AddMonoidAlgebra.basis ℕ K '' {i | i ≤ n})
  monotone _ _ h := Submodule.span_mono (Set.image_mono fun _ hi => hi.trans h)

/-- Non-example: with `X` group-like the filtration by the degree does not make `K[X]` a filtered
bialgebra, as `X ⊗ X` has degree `2`. -/
theorem not_isFilteredBialgebra_degreeFiltration :
    ¬ IsFilteredBialgebra (.increasing (degreeFiltration K)) := fun h => by
  set b := AddMonoidAlgebra.basis ℕ K
  have h1 := h.comul_mem 1 (b 1) (Submodule.subset_span ⟨1, le_refl 1, rfl⟩)
  have hle : Submodule.tensorAntidiagonal (degreeFiltration K) 1 ≤
      LinearMap.ker ((b.tensorProduct b).coord (1, 1)) := by
    have h0 : ∀ x ∈ degreeFiltration K 0, b.repr x 1 = 0 := fun x hx => by
      by_contra hx1
      exact absurd (b.mem_span_image.1 hx (Finsupp.mem_support_iff.2 hx1)) (by simp)
    refine iSup₂_le fun pq hpq => Submodule.map₂_le.2 fun x hx y hy => ?_
    rw [LinearMap.mem_ker, TensorProduct.mk_apply, Module.Basis.coord_apply,
      Module.Basis.tensorProduct_repr_tmul_apply]
    obtain ⟨hp, -⟩ | ⟨-, hq⟩ : (pq.1 = 0 ∧ pq.2 = 1) ∨ (pq.1 = 1 ∧ pq.2 = 0) := by omega
    · rw [h0 x (hp ▸ hx), smul_zero]
    · rw [h0 y (hq ▸ hy), zero_smul]
  have hX : Coalgebra.comul (R := K) (b 1) = b.tensorProduct b (1, 1) := by
    rw [Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply,
      AddMonoidAlgebra.comul_single]
    simp
  have h2 := LinearMap.mem_ker.1 (hle h1)
  rw [hX, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h2
  exact one_ne_zero h2

section Additive

open AdditiveGroupHopf Polynomial

/-- The coordinates of `p ⊗ q` in the monomials of `k[X] ⊗ k[X]` are products of coefficients. -/
theorem repr_tmul_monomials {k : Type} [Field k] (p q : k[X]) (j l : ℕ) :
    ((basisMonomials k).tensorProduct (basisMonomials k)).repr (p ⊗ₜ q) (j, l) =
      p.coeff j * q.coeff l := by
  rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  rfl

/-- Example: let `X` be primitive, as for the additive group.  The monomials, with the degree as
weight, form a filtered basis of the bialgebra `k[X]`: the coproduct of `X ^ i` is the sum of the
`X ^ m ⊗ X ^ (i - m)` with binomial coefficients, and its counit is zero for `i > 0`. -/
theorem isFilteredBasis_basisMonomials (k : Type) [Field k] :
    IsFilteredBasis (basisMonomials k) id := by
  have hX : ∀ i, (basisMonomials k) i = X ^ i := fun i => by simp [X_pow_eq_monomial]
  refine (isFilteredBasis_iff _ _).2 ⟨fun i j l hl => ?_, fun i j l hl => ?_, fun i hi => ?_⟩
  · rw [hX, hX, ← pow_add]
    exact (coeff_X_pow (i + j) l).trans (if_neg (ne_of_lt hl))
  · rw [hX, Bialgebra.comul_pow, ga_comul_X, add_pow, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, mul_one, one_mul, ← nsmul_eq_mul',
      map_nsmul, Finsupp.smul_apply, repr_tmul_monomials, coeff_X_pow, coeff_X_pow]
    have := Finset.mem_range.1 hm
    simp only [id_eq] at hl
    by_cases hj : j = m
    · rw [if_neg (by omega : ¬ l = i - m), mul_zero, smul_zero]
    · rw [if_neg hj, zero_mul, smul_zero]
  · rw [hX, Bialgebra.counit_pow, ga_counit_X]
    exact zero_pow (ne_of_gt hi)

/-- Non-example: let `X` be primitive, as for the additive group.  With `i ^ 2` as the weight of
`X ^ i` the weights of products are large enough, but the coproduct of `X ^ 2` has the term
`2 X ⊗ X` of weight `2`. -/
theorem not_isFilteredBasis_sq : ¬ IsFilteredBasis (basisMonomials ℚ) fun i => i ^ 2 := fun h => by
  have h1 := ((isFilteredBasis_iff _ _).1 h).2.1 2 1 1 (by decide)
  have h2 : (basisMonomials ℚ) 2 = X ^ 2 := by simp [X_pow_eq_monomial]
  rw [h2, Bialgebra.comul_pow, ga_comul_X, add_sq, mul_assoc, two_mul] at h1
  simp only [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_mul,
    mul_one, map_add, Finsupp.add_apply, repr_tmul_monomials] at h1
  simp [coeff_one, coeff_X_pow] at h1

end Additive

variable (K) in
/-- The augmentation ideal of the group algebra of the group of order two in characteristic two is
spanned by `1 + g`. -/
theorem augmentation_groupAlgebra_le [CharP K 2] :
    augmentation K (AddMonoidAlgebra K (ZMod 2)) ≤
      Submodule.span K {AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 1 1} := by
  intro x hx
  have hsum := (AddMonoidAlgebra.basis (ZMod 2) K).sum_repr x
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide)] at hsum
  simp only [AddMonoidAlgebra.basis_apply] at hsum
  rw [LinearMap.mem_ker, ← hsum, map_add, map_smul, map_smul, AddMonoidAlgebra.counit_single,
    AddMonoidAlgebra.counit_single, CommSemiring.counit_apply, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one] at hx
  rw [← hsum, eq_neg_of_add_eq_zero_left hx, CharTwo.neg_eq, ← smul_add]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

variable (K) in
/-- The augmentation ideal of that group algebra has square zero. -/
theorem augmentationFiltration_two [CharP K 2] :
    augmentationFiltration K (AddMonoidAlgebra K (ZMod 2)) 2 = ⊥ := by
  have : CharP (AddMonoidAlgebra K (ZMod 2)) 2 := charP_of_injective_algebraMap' K 2
  have h : augmentation K (AddMonoidAlgebra K (ZMod 2)) ^ 2 = ⊥ := by
    refine eq_bot_iff.2 ?_
    rw [pow_two]
    refine (mul_le_mul' (augmentation_groupAlgebra_le K) (augmentation_groupAlgebra_le K)).trans ?_
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton, Submodule.span_singleton_le_iff_mem,
      Submodule.mem_bot, CharTwo.add_mul_self, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, add_zero, show (1 + 1 : ZMod 2) = 0 from rfl,
      CharTwo.add_self_eq_zero]
  change ⊤ * augmentation K (AddMonoidAlgebra K (ZMod 2)) ^ 2 = ⊥
  rw [h, Submodule.mul_bot]

variable (K) in
/-- Example: the group algebra of the group of order two in characteristic two has a filtered basis
with a vector of weight one; its weight filtration is that by the powers of the augmentation
ideal. -/
theorem exists_isFilteredBasis_groupAlgebra [CharP K 2] :
    ∃ (s : Set (AddMonoidAlgebra K (ZMod 2))) (b : Module.Basis s K (AddMonoidAlgebra K (ZMod 2)))
      (w : s → ℕ), IsFilteredBasis b w ∧ ∃ i, w i = 1 := by
  obtain ⟨s, b, w, h⟩ := exists_weightFiltration_eq _ (augmentationFiltration_two K)
  refine ⟨s, b, w, (isFilteredBasis_iff_hasFilteredCounit b w).2 ?_, ?_⟩
  · rw [h]
    exact ⟨isFilteredBialgebra_augmentationFiltration K _, fun a ha =>
      LinearMap.mem_ker.1 (augmentationFiltration_one_le ha)⟩
  · by_contra hw
    rw [not_exists] at hw
    have hmem : (AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 1 1 :
        AddMonoidAlgebra K (ZMod 2)) ∈ weightFiltration b w 1 := by
      rw [h]
      change _ ∈ ⊤ * augmentation K (AddMonoidAlgebra K (ZMod 2)) ^ 1
      rw [pow_one, ← one_mul (_ + _)]
      refine Submodule.mul_mem_mul Submodule.mem_top ?_
      rw [LinearMap.mem_ker, map_add, AddMonoidAlgebra.counit_single,
        AddMonoidAlgebra.counit_single, CharTwo.add_self_eq_zero]
    have h2 := (mem_weightFiltration_iff b w 2 _).2 fun i hi =>
      (mem_weightFiltration_iff b w 1 _).1 hmem i
        (lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) (hw i))
    rw [h, augmentationFiltration_two, Submodule.mem_bot] at h2
    have h3 := congrArg (fun x => (AddMonoidAlgebra.basis (ZMod 2) K).repr x 0) h2
    simp only [← AddMonoidAlgebra.basis_apply, map_add, Module.Basis.repr_self, map_zero,
      Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply] at h3
    norm_num at h3

end Examples

end Published5.FilteredBialgebraTests
