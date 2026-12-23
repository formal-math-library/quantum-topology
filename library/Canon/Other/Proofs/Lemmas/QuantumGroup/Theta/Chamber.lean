import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.ChamberTransfer
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.Criterion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TransportMutation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TropicalExchange

/-!
# The chamber of a seed reached by mutations

Let a chain of mutations carry the point `x` of `S` to the point `x'` of `T`, no mutable component
of `x'` negative. Then near `x` one linear map `G` of exponents reads the series transported from
the positive chamber of `S` as the expansions in `T`, and so transfers their supports.

## Main statements

* `Canon.QuantumSeed.exists_isSeenThrough`;
* `Canon.QuantumSeed.exists_isSupportTransfer`;
* `Canon.QuantumSeed.IsPointedExpansion.isThetaFunction_of_tropicalSteps`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {S S' T : QuantumSeed v F ex} {i : ex}

/-- The element `f` is `∑ P n z^m z^(B n)` in the torus of `S`, the sum finite. -/
def IsExpansion (S : QuantumSeed v F ex) (m : ι → ℤ) (P : (ex →₀ ℕ) → k) (f : F) : Prop :=
  ∃ s : Finset (ex →₀ ℕ), (∀ n ∉ s, P n = 0) ∧
    f = ∑ n ∈ s, P n • (S.M m * S.M (seriesExponent S.B n))

/-- A pointed expansion is an expansion. -/
lemma IsPointedExpansion.isExpansion {m : ι → ℤ} {P : (ex →₀ ℕ) → ℤ[T;T⁻¹]} {f : F}
    (h : S.IsPointedExpansion m P f) :
    S.IsExpansion m (fun n => LaurentPolynomial.eval₂ (Int.castRingHom k) v (P n)) f :=
  let ⟨_, s, hs, hf⟩ := h
  ⟨s, fun n hn => by simp [hs n hn], hf⟩

variable (φ : k →+* RatFunc ℚ)

/-- The Weyl ordered coefficients of an expansion are those of the element. -/
private lemma IsExpansion.exists_coeff (hφ : φ v = (qUnit : RatFunc ℚ)) {m : ι → ℤ}
    {P : (ex →₀ ℕ) → k} {f : F} (h : S.IsExpansion m P f) :
    ∃ L : (ι → ℤ) →₀ k, Finsupp.linearCombination k S.M L = f ∧
      ∀ α, weylCoeff S.B S.Λ m (φ ∘ P) α = φ (L α) := by
  classical
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨∑ n ∈ s, Finsupp.single (m + seriesExponent S.B n)
      (((v ^ seriesPairing S.B S.Λ n m : kˣ) : k) * P n), ?_, fun α => ?_⟩
  · rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finsupp.linearCombination_single, M_mul_M, smul_smul, mul_comm]
    rfl
  rw [Finsupp.finsetSum_apply]
  by_cases hα : ∃ n, m + seriesExponent S.B n = α
  · obtain ⟨n, rfl⟩ := hα
    rw [weylCoeff_apply S.seriesExponent_injective, Finset.sum_eq_single n
      (fun q _ hq => Finsupp.single_eq_of_ne fun e =>
        hq (S.seriesExponent_injective (add_left_cancel e)).symm)
      (fun hn => by simp [hs n hn]), Finsupp.single_eq_same, map_mul, map_units_zpow v φ hφ]
    rfl
  · rw [weylCoeff, Function.extend_apply' _ _ _ hα, Finset.sum_eq_zero fun q _ =>
      Finsupp.single_eq_of_ne fun e => hα ⟨q, e.symm⟩]
    simp

/-- The Weyl ordered coefficients do not depend on the exponent of the expansion. -/
lemma IsExpansion.weylCoeff_eq (hφ : φ v = (qUnit : RatFunc ℚ)) {m m' : ι → ℤ}
    {P P' : (ex →₀ ℕ) → k} {f : F} (h : S.IsExpansion m P f) (h' : S.IsExpansion m' P' f) :
    weylCoeff S.B S.Λ m (φ ∘ P) = weylCoeff S.B S.Λ m' (φ ∘ P') := by
  obtain ⟨L, hL, e⟩ := h.exists_coeff φ hφ
  obtain ⟨L', hL', e'⟩ := h'.exists_coeff φ hφ
  funext α
  rw [e, e', S.linearIndependent_M.finsuppLinearCombination_injective (hL.trans hL'.symm)]

/-- An element expanded in a seed and lying in the torus of a mutation has an expansion there. -/
lemma IsMutationAt.exists_isExpansion (h : IsMutationAt i S S')
    (hφ : φ v = (qUnit : RatFunc ℚ)) {m : ι → ℤ} {P : (ex →₀ ℕ) → k} {f : F}
    (hf : S.IsExpansion m P f) (hf' : f ∈ S'.laurentTorus) :
    ∃ m' P', S'.IsExpansion m' P' f := by
  classical
  obtain ⟨g, hg, -⟩ := existsUnique_isScatteringSeries S.B S.Λ S.Λ_skew
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf'
  obtain ⟨s, hs, hf⟩ := hf
  have hgood := (h.transported_wall
    (hg.isWallSeries (E := axisPart i g) (fun p hp => eq_single_of_axisPart_ne_zero hp)
      (axisSeries_axisPart g i)) φ hφ m hs (t := c.support) (c := c)
    (fun α hα => Finsupp.notMem_support_iff.1 hα) hf.symm).1
  obtain ⟨m', hm'⟩ := h.exists_lead m c.support fun α hα => hgood α (Finsupp.mem_support_iff.1 hα)
  set e : (ex →₀ ℕ) → ι → ℤ := fun n => m' + seriesExponent S'.B n
  have hinj : Function.Injective e := fun _ _ he =>
    S'.seriesExponent_injective (add_left_cancel he)
  refine ⟨m', fun n => ((v ^ (-seriesPairing S'.B S'.Λ n m') : kˣ) : k) * c (e n),
    c.support.preimage e hinj.injOn, fun n hn => ?_, ?_⟩
  · rw [Finset.mem_preimage, Finsupp.notMem_support_iff] at hn
    exact mul_eq_zero_of_right _ hn
  · rw [Finsupp.sum, ← Finset.sum_preimage e c.support hinj.injOn _ fun α hα hα' =>
      absurd ((hm' α hα).imp fun _ => Eq.symm) hα']
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [M_mul_M, smul_smul, mul_right_comm, ← Units.val_mul, ← zpow_add]
    show _ = (((v ^ (-seriesPairing S'.B S'.Λ n m' + seriesPairing S'.B S'.Λ n m') : kˣ) : k) *
      c (e n)) • S'.M (e n)
    rw [neg_add_cancel, zpow_zero, Units.val_one, one_mul]

/-- At the point `x` of `S` the transported series are read through `G` as expansions in `T`. -/
def IsSeenThrough (S : QuantumSeed v F ex) (x : ι → ℤ) (T : QuantumSeed v F ex)
    (G : (ι → ℤ) →+ (ι → ℤ)) : Prop :=
  ∀ g, IsScatteringSeries S.B S.Λ g → ∀ f ∈ S.quantumUpperClusterAlgebra, ∀ m P m' P',
    S.IsExpansion m P f → T.IsExpansion m' P' f →
      weylCoeff T.B T.Λ m' (φ ∘ P') =
        weylCoeff S.B S.Λ m (transported S.B S.Λ m (leftFactor S.B S.Λ x g) (φ ∘ P)) ∘ G

variable {φ}

/-- In the positive chamber transport does nothing. -/
private lemma transported_leftFactor_of_nonneg {x : ι → ℤ} (hx : ∀ j ∈ ex, 0 ≤ x j)
    {g : (ex →₀ ℕ) → RatFunc ℚ} (m : ι → ℤ) (P : (ex →₀ ℕ) → RatFunc ℚ) :
    transported S.B S.Λ m (leftFactor S.B S.Λ x g) P = P := by
  classical
  have h1 : leftFactor S.B S.Λ x g = seriesOne := funext fun n => by
    have := seriesPairing_nonneg S.B S.Λ (x := x)
      (fun j => by
        rw [seriesPairing_seed]; exact mul_nonneg (hx j j.2) (S.compatDiag_pos j).le) n
    simp [leftFactor, seriesSector, seriesOne, not_lt.2 this]
  rw [h1]
  exact (eq_transported S.B S.Λ m (by simp [seriesOne])
    (by rw [seriesTwist_one, one_seriesMul, seriesMul_one])).symm

/-- The maps of exponents on the sides of a wall preserve the forms. -/
lemma IsMutationAt.pairing_crossingMap (h : IsMutationAt i S S') (x a b : ι → ℤ) :
    S.pairing (S.crossingMap i x a) (S.crossingMap i x b) = S'.pairing a b := by
  obtain rfl := h.eq_mutate
  unfold crossingMap
  split_ifs
  · exact (S.dotProduct_mutatedMatrix_mulVec i a b).symm
  · have e := (S.mutate i).dotProduct_mutatedMatrix_mulVec i ((S.mutate i).exchangeMap i a)
      ((S.mutate i).exchangeMap i b)
    rw [exchangeMap_involutive, exchangeMap_involutive,
      show (S.mutate i).mutatedMatrix i = S.Λ from
        (congrArg QuantumSeed.Λ h.symm.eq_mutate).symm] at e
    exact e

/-- Some multiple of a positive value outweighs any other. -/
private lemma eventually_pos_mul_add {a : ℤ} (ha : 0 < a) (b : ℤ) :
    ∀ᶠ N : ℤ in Filter.atTop, 0 < N * a + b :=
  Filter.eventually_atTop.2 ⟨|b| + 1, fun N hN => by nlinarith [neg_abs_le b, abs_nonneg b]⟩

/-- Along a chain of mutations one linear map reads the transported series near the point. -/
theorem exists_isSeenThrough (hφ : φ v = (qUnit : RatFunc ℚ)) {x x' : ι → ℤ}
    (hchain : Relation.ReflTransGen IsTropicalStep (S, x) (T, x'))
    (hx' : ∀ j ∈ ex, 0 ≤ x' j) :
    ∃ (G : (ι → ℤ) →+ (ι → ℤ)) (p : ι → ℤ), Function.Surjective G ∧
      (∀ a b, S.pairing (G a) (G b) = T.pairing a b) ∧ G x' = x ∧
      ∀ M : ℤ, 0 ≤ M → IsSeenThrough φ S (M • x + G p) T G := by
  classical
  suffices key : ∀ q : QuantumSeed v F ex × (ι → ℤ),
      Relation.ReflTransGen IsTropicalStep q (T, x') →
      ∃ (G : (ι → ℤ) →+ (ι → ℤ)) (p : ι → ℤ) (Φ : Finset ((ι → ℤ) →+ ℤ)), Function.Surjective G ∧
        (∀ a b, q.1.pairing (G a) (G b) = T.pairing a b) ∧ G x' = q.2 ∧
        (∀ ψ ∈ Φ, 0 ≤ ψ x' ∧ 0 < ψ p) ∧
        ∀ y, (∀ ψ ∈ Φ, 0 < ψ y) → IsSeenThrough φ q.1 (G y) T G by
    obtain ⟨G, p, Φ, hsurj, hpair, hGx, hΦ, hseen⟩ := key _ hchain
    refine ⟨G, p, hsurj, hpair, hGx, fun M hM => ?_⟩
    have e : M • x + G p = G (M • x' + p) := by rw [map_add, map_zsmul, hGx]
    rw [e]
    refine hseen _ fun ψ hψ => ?_
    rw [map_add, map_zsmul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hM (hΦ ψ hψ).1) (hΦ ψ hψ).2
  intro q hq
  induction hq using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨AddMonoidHom.id _, fun _ => 1, ex.image fun j => Pi.evalAddMonoidHom _ j,
      Function.surjective_id, fun a b => rfl, rfl, ?_, fun y hy g _ f _ m P m' P' hP hP' => ?_⟩
    · simp only [Finset.forall_mem_image]
      exact fun j hj => ⟨hx' j hj, one_pos⟩
    · simp only [Finset.forall_mem_image] at hy
      rw [AddMonoidHom.id_apply,
        transported_leftFactor_of_nonneg (x := y) fun j hj => (show 0 < y j from hy hj).le]
      exact hP'.weylCoeff_eq φ hφ hP
  | @head a b hab _ ih =>
    obtain ⟨i, hm, hb⟩ := hab
    obtain ⟨G₁, p, Φ, hsurj, hpair, hGx, hΦ, hseen⟩ := ih
    set ψ₀ : (ι → ℤ) →+ ℤ := (Pi.evalAddMonoidHom _ (i : ι)).comp G₁ with hψ₀
    obtain ⟨e, he⟩ := hsurj (Pi.single (i : ι) 1)
    have he' : ψ₀ e = 1 := by simp [hψ₀, he]
    obtain ⟨N, hN, hN'⟩ := (((Finset.eventually_all Φ).2 fun ψ hψ =>
      eventually_pos_mul_add (hΦ ψ hψ).2 (ψ e)).and
      (Filter.eventually_atTop.2 ⟨2, fun N hN => show N * ψ₀ p + 1 ≠ 0 by
        intro h0
        rcases lt_trichotomy (ψ₀ p) 0 with h | h | h <;> nlinarith⟩)).exists
    set p₁ := N • p + e
    have hp₁ : ∀ ψ ∈ Φ, 0 < ψ p₁ := fun ψ hψ => by
      simpa only [p₁, map_add, map_zsmul, smul_eq_mul] using hN ψ hψ
    have hp₁' : ψ₀ p₁ ≠ 0 := by simpa only [p₁, map_add, map_zsmul, smul_eq_mul, he'] using hN'
    -- the side of the wall
    obtain ⟨ε, hε, hεx, hεp⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * ψ₀ x' ∧
        (0 < ε * ψ₀ x' ∨ 0 < ε * ψ₀ p₁) := by
      rcases lt_trichotomy (ψ₀ x') 0 with h | h | h
      · exact ⟨-1, Or.inr rfl, by omega, Or.inl (by omega)⟩
      · rcases hp₁'.lt_or_gt with h' | h'
        · exact ⟨-1, Or.inr rfl, by omega, Or.inr (by omega)⟩
        · exact ⟨1, Or.inl rfl, by omega, Or.inr (by omega)⟩
      · exact ⟨1, Or.inl rfl, by omega, Or.inl (by omega)⟩
    obtain ⟨M, hM, hM'⟩ : ∃ M : ℤ, 0 < ε * (M * ψ₀ x' + ψ₀ p₁) ∧ 0 ≤ M := by
      rcases hεp with h | h
      · obtain ⟨M, h1, h2⟩ :=
          ((eventually_pos_mul_add h (ε * ψ₀ p₁)).and (Filter.eventually_ge_atTop 0)).exists
        exact ⟨M, by linarith, h2⟩
      · exact ⟨0, by simpa using h, le_rfl⟩
    set p₂ := M • x' + p₁
    set H : (ι → ℤ) →+ (ι → ℤ) := a.1.crossingMap i (-(ε • Pi.single (i : ι) 1)) with hH
    have hHinv : ∀ z, H (H z) = z := crossingMap_involutive _ _ _
    have hside : ∀ z : ι → ℤ, 0 < ε * z i → a.1.crossingMap i (H z) = H ∧ H z i ≠ 0 := by
      intro z hz
      have hzi : H z i = -z i := by
        simp only [hH, crossingMap]
        split_ifs <;> simp [exchangeMap_apply_self]
      refine ⟨?_, by rw [hzi]; rcases hε with rfl | rfl <;> omega⟩
      simp only [crossingMap, hzi]
      simp only [hH, crossingMap, Pi.neg_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one]
      rcases hε with rfl | rfl <;> simp at hz ⊢ <;> simp [hz, hz.le]
    refine ⟨H.comp G₁, p₂, insert (ε • ψ₀) Φ, ?_, fun c d => ?_, ?_, ?_, fun y hy => ?_⟩
    · exact fun z => (hsurj (H z)).imp fun w hw => by simp [hw, hHinv]
    · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hm.pairing_crossingMap, hpair]
    · rw [AddMonoidHom.comp_apply, hGx, hb]
      have hbi : ψ₀ x' = -a.2 i := by
        simp [hψ₀, hGx, hb, tropicalExchange_apply_self]
      rw [hbi] at hεx
      simp only [hH, crossingMap, Pi.neg_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one]
      rcases hε with rfl | rfl
      · simp [tropicalExchange_of_nonpos _ _ (show a.2 i ≤ 0 by omega), exchangeMap_involutive]
      · simp [tropicalExchange_of_nonneg _ _ (show 0 ≤ a.2 i by omega), exchangeMap_involutive]
    · intro ψ hψ
      rcases Finset.mem_insert.1 hψ with rfl | hψ
      · refine ⟨hεx, ?_⟩
        simp only [AddMonoidHom.smul_apply, p₂, map_add, map_zsmul, smul_eq_mul]
        linarith
      · refine ⟨(hΦ ψ hψ).1, ?_⟩
        simp only [p₂, map_add, map_zsmul, smul_eq_mul]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hM' (hΦ ψ hψ).1) (hp₁ ψ hψ)
    · intro g hg f hf m P m' P' hP hP'
      obtain ⟨g', hg', -⟩ := existsUnique_isScatteringSeries b.1.B b.1.Λ b.1.Λ_skew
      have hf' : f ∈ b.1.quantumUpperClusterAlgebra := by
        rwa [← quantumUpperClusterAlgebra_eq_of_equivalent
          (Relation.EqvGen.rel _ _ (Or.inl ⟨i, hm⟩))]
      obtain ⟨m₁, P₁, hP₁⟩ := hm.exists_isExpansion φ hφ hP
        (b.1.quantumUpperClusterAlgebra_le_laurentTorus hf')
      have hy' := hseen y (fun ψ hψ => hy ψ (Finset.mem_insert_of_mem hψ)) g' hg' f hf' m₁ P₁ m' P'
        hP₁ hP'
      obtain ⟨hcm, hne⟩ := hside (G₁ y) (by simpa [hψ₀] using hy _ (Finset.mem_insert_self _ _))
      obtain ⟨s, hs, e₁⟩ := hP
      obtain ⟨s₁, hs₁, e₂⟩ := hP₁
      have step := hm.weylCoeff_transported_leftFactor φ hφ hg hg' hs hs₁ (e₁.symm.trans e₂) hne
      rw [hcm, hHinv] at step
      rw [hy', step]
      rfl

variable (φ) in
/-- A coefficient ring map carrying `v` to `q^(1/2)` carries a pointed expansion to its rational
series. -/
private lemma map_eval₂_eq (hφ : φ v = (qUnit : RatFunc ℚ)) (P : ℤ[T;T⁻¹]) :
    φ (LaurentPolynomial.eval₂ (Int.castRingHom k) v P) =
      LaurentPolynomial.eval₂ (Int.castRingHom _) qUnit P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    simp [map_units_zpow v φ hφ]

/-- Along a chain of mutations that takes `x` to the closed chamber of `T`, one linear map `G`
carrying the chamber point to `x` and one direction `q` transfer, at `M x + q` for every `M ≥ 0`,
the supports of all elements of the upper algebra pointed in both seeds. -/
theorem exists_isSupportTransfer (hφ : φ v = (qUnit : RatFunc ℚ)) {x x' : ι → ℤ}
    (hchain : Relation.ReflTransGen IsTropicalStep (S, x) (T, x'))
    (hx' : ∀ j ∈ ex, 0 ≤ x' j) :
    ∃ (G : (ι → ℤ) →+ (ι → ℤ)) (q : ι → ℤ), Function.Surjective G ∧
      (∀ a b, S.pairing (G a) (G b) = T.pairing a b) ∧ G x' = x ∧
      ∀ g, IsScatteringSeries S.B S.Λ g → ∀ f ∈ S.quantumUpperClusterAlgebra, ∀ m P m' P',
        S.IsPointedExpansion m P f → T.IsPointedExpansion m' P' f → ∀ M : ℤ, 0 ≤ M →
          IsSupportTransfer S T G m
            (transported S.B S.Λ m (leftFactor S.B S.Λ (M • x + q) g) (ratSeries P)) m' P' := by
  obtain ⟨G, p, hsurj, hpair, hGx, hseen⟩ := exists_isSeenThrough hφ hchain hx'
  refine ⟨G, G p, hsurj, hpair, hGx, fun g hg f hf m P m' P' hP hP' M hM => ?_⟩
  have hr : ∀ R : (ex →₀ ℕ) → ℤ[T;T⁻¹],
      φ ∘ (fun n => LaurentPolynomial.eval₂ (Int.castRingHom k) v (R n)) = ratSeries R :=
    fun R => funext fun n => map_eval₂_eq φ hφ (R n)
  have hW := hseen M hM g hg f hf _ _ _ _ hP.isExpansion hP'.isExpansion
  rw [hr, hr] at hW
  refine ⟨fun n hn => ?_, fun n' hn' => ?_⟩
  · obtain ⟨α, hα⟩ := hsurj (m + seriesExponent S.B n)
    have e := congrFun hW α
    rw [Function.comp_apply, hα, weylCoeff_apply S.seriesExponent_injective] at e
    obtain ⟨n', rfl, h⟩ := exists_of_weylCoeff_ne_zero T.seriesExponent_injective
      (e.trans_ne (mul_ne_zero (Units.ne_zero _) hn))
    exact ⟨n', fun h0 => h (by simp [ratSeries, h0]), hα⟩
  · have e := congrFun hW (m' + seriesExponent T.B n')
    rw [weylCoeff_apply T.seriesExponent_injective, Function.comp_apply] at e
    obtain ⟨n, hn, -⟩ := exists_of_weylCoeff_ne_zero S.seriesExponent_injective
      (e.symm.trans_ne (mul_ne_zero (Units.ne_zero _) fun h0 => hn'
        (eval₂_qUnit_injective (h0.trans (map_zero _).symm))))
    exact ⟨n, hn⟩

/-- A pointed expansion `P` of `f` is that of a theta function if at every degree `n` mutations
carry a point `K (m + B n) + p` to a non-negative point of a seed `T` in which `f` has the key
inequalities. Their witnesses may be degrees of an element with the same exponents as `f` in both
seeds. -/
theorem IsPointedExpansion.isThetaFunction_of_tropicalSteps (hφ : φ v = (qUnit : RatFunc ℚ))
    {m : ι → ℤ} {P : (ex →₀ ℕ) → ℤ[T;T⁻¹]} {f : F} (hP : S.IsPointedExpansion m P f)
    (hf : f ∈ S.quantumUpperClusterAlgebra)
    (h : ∀ n, n ≠ 0 → ∃ (K : ℤ) (p : ι → ℤ) (T : QuantumSeed v F ex) (x' m' : ι → ℤ)
        (P' : (ex →₀ ℕ) → ℤ[T;T⁻¹]) (f' : F) (Q Q' : (ex →₀ ℕ) → ℤ[T;T⁻¹]),
      (∀ j, 0 < seriesPairing S.B S.Λ (Finsupp.single j 1) p) ∧
      seriesPairing S.B S.Λ n p < K ∧
      Relation.ReflTransGen IsTropicalStep (S, K • (m + seriesExponent S.B n) + p) (T, x') ∧
      (∀ j ∈ ex, 0 ≤ x' j) ∧ T.IsPointedExpansion m' P' f ∧
      f' ∈ S.quantumUpperClusterAlgebra ∧ S.IsPointedExpansion m Q f' ∧
      T.IsPointedExpansion m' Q' f' ∧ T.IsKeySupport m' P' {κ | P' κ ≠ 0 ∨ Q' κ ≠ 0}) :
    S.IsThetaFunction m f := by
  obtain ⟨g, hg, -⟩ := existsUnique_isScatteringSeries S.B S.Λ S.Λ_skew
  refine hP.isThetaFunction_of_chamberSupports hg fun n hn => ?_
  obtain ⟨K, p, T, x', m', P', f', Q, Q', hp, hK, hchain, hx', hP', hf', hQ, hQ', hkey⟩ := h n hn
  obtain ⟨G, q, -, hG, hGx, htr⟩ := exists_isSupportTransfer hφ hchain hx'
  refine ⟨K, p, q, hp, hK, fun M hM => ?_⟩
  have t := htr g hg f hf m P m' P' hP hP' M hM
  have t' := htr g hg f' hf' m Q m' Q' hQ hQ' M hM
  rw [← hGx] at t ⊢
  refine t.isChamberSupport hG hkey (fun κ hκ => ?_) ?_ fun j => hx' j j.2
  · exact hκ.elim (t.exists_exponent κ) (t'.exists_exponent κ)
  · have ha := (isFactorizationAt_factors S.B S.Λ (M • G x' + q) hg.1).left_zero
    have e := congrFun (transported_spec S.B S.Λ m ha (ratSeries P)) 0
    simp only [seriesMul_zero_apply, seriesTwist_zero, ha, one_mul, mul_one] at e
    rw [e]
    simp [ratSeries, hP.1]

end Canon.QuantumSeed
