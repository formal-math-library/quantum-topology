import Canon.Skein.Cluster.QuantumEnsemble.Positive
import Canon.Skein.Cluster.QuantumEnsemble.Torus.Sanity
import Canon.Lemmas.ComplementaryLemmas.QuantumCluster.ClassicalDouble
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

noncomputable section

open MeasureTheory LinearMap.BilinForm LaurentPolynomial

namespace ClusterAlgebra

/-- `(1)` is a positive point of the feed A-torus and `(−1)` is not.
Catalogue: qt-con-positive-part-of-the-feed-a-torus-ai. -/
theorem one_mem_neg_one_not_mem_positiveATorus :
    (fun _ => (1 : ℝ)) ∈ positiveATorus (Fin 1) ∧ (fun _ => (-1 : ℝ)) ∉ positiveATorus (Fin 1) := by
  refine ⟨fun _ => one_pos, fun h => ?_⟩
  have := h 0
  norm_num at this

/-- The log-unit box `{A | 1 ≤ A_a ≤ e}` (log coordinates in `[0, 1]^I`) has `da`-measure `1`.
Catalogue: qt-con-positive-part-of-the-feed-a-torus-ai. -/
theorem positiveATorusMeasure_logUnitBox (I : Type) [Fintype I] :
    positiveATorusMeasure I (Set.Icc (fun _ => 1) (fun _ => Real.exp 1)) = 1 := by
  have hmeas : Measurable fun (a : I → ℝ) (b : I) => Real.exp (a b) :=
    measurable_pi_lambda _ fun b => Real.measurable_exp.comp (measurable_pi_apply b)
  have hsub : Set.Icc (fun _ : I => (1 : ℝ)) (fun _ => Real.exp 1) ⊆ positiveATorus I :=
    fun A hA b => lt_of_lt_of_le one_pos (hA.1 b)
  rw [positiveATorusMeasure, Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.2 hsub,
    Measure.map_apply hmeas measurableSet_Icc]
  have hpre : (fun (a : I → ℝ) (b : I) => Real.exp (a b)) ⁻¹'
      Set.Icc (fun _ => 1) (fun _ => Real.exp 1) = Set.Icc 0 1 := by
    ext a
    simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, Real.one_le_exp_iff, Real.exp_le_exp,
      Pi.zero_apply, Pi.one_apply]
  rw [hpre, Real.volume_Icc_pi]
  simp only [Pi.one_apply, Pi.zero_apply, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]

/-- `L²(A_i^+)` is a Hilbert space (the exponent is `2`).
Catalogue: qt-con-positive-part-of-the-feed-a-torus-ai. -/
theorem positiveATorusL2_innerProductSpace (I : Type) [Fintype I] :
    Nonempty (InnerProductSpace ℂ (positiveATorusL2 I)) :=
  ⟨inferInstance⟩

end ClusterAlgebra

namespace LinearMap.BilinForm.QuantumTorus

/-- `ω⁻¹` (for a feed torus `q^{-1/D}`) is positive: negative powers of `q` are allowed.
Catalogue: qt-def-space-of-regular-positive-functions-on-the-quantum-double. -/
theorem algebraMap_inv_mem_positivePart (R : Type) [CommRing R] {E : Type} [AddCommGroup E]
    (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) :
    algebraMap R (QuantumTorus R ω B) ↑ω⁻¹ ∈ positivePart R ω B :=
  Subsemiring.subset_closure (Or.inr ⟨-1, by simp only [zpow_neg, zpow_one]⟩)

/-- `−1` is not positive in the formal quantum torus over `ℤ[T;T⁻¹]`: under the augmentation
`Z_v ↦ 1`, `T ↦ 1` to `ℤ`, positive elements go to `ℕ`.
Catalogue: qt-def-space-of-regular-positive-functions-on-the-quantum-double. -/
theorem neg_one_not_mem_positivePart {E : Type} [AddCommGroup E] (B : LinearMap.BilinForm ℤ E) :
    (-1 : QuantumTorus ℤ[T;T⁻¹] formalQ B) ∉ positivePart ℤ[T;T⁻¹] formalQ B := by
  let ev : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
  let _ : Algebra ℤ[T;T⁻¹] ℤ := ev.toAlgebra
  have hq : ∀ n : ℤ, algebraMap ℤ[T;T⁻¹] ℤ ↑(formalQ ^ n) = 1 := fun n => by
    have h1 : Units.map ev.toMonoidHom formalQ = 1 := Units.ext (by
      simp only [RingHom.toMonoidHom_eq_coe, formalQ, Int.reduceNeg, Units.map_mk,
        MonoidHom.coe_coe, eval₂_T, zpow_ofNat, one_pow, Units.val_one, zpow_neg, inv_one, ev])
    have := Units.coe_map ev.toMonoidHom (formalQ ^ n)
    rw [map_zpow, h1, one_zpow, Units.val_one] at this
    exact this.symm
  let φ : QuantumTorus ℤ[T;T⁻¹] formalQ B →ₐ[ℤ[T;T⁻¹]] ℤ :=
    RingQuot.liftAlgHom ℤ[T;T⁻¹] ⟨FreeAlgebra.lift ℤ[T;T⁻¹] fun _ => (1 : ℤ), by
      rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, hq, mul_one]
      · simp only [FreeAlgebra.lift_ι_apply, map_one]⟩
  have hsub : Set.range (monomial ℤ[T;T⁻¹] formalQ B) ∪ Set.range (fun n : ℤ =>
      algebraMap ℤ[T;T⁻¹] (QuantumTorus ℤ[T;T⁻¹] formalQ B) ↑(formalQ ^ n)) ⊆
      ((⊥ : Subsemiring ℤ).comap φ.toRingHom : Set _) := by
    rintro _ (⟨a, rfl⟩ | ⟨n, rfl⟩)
    · change φ (monomial _ _ _ a) ∈ (⊥ : Subsemiring ℤ)
      rw [monomial, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
      exact one_mem _
    · change φ (algebraMap _ _ _) ∈ (⊥ : Subsemiring ℤ)
      rw [AlgHom.commutes, hq]
      exact one_mem _
  intro h
  obtain ⟨n, hn⟩ := Subsemiring.mem_bot.1 (Subsemiring.closure_le.2 hsub h)
  have h1 : φ.toRingHom (-1) = -1 := by
    simp only [AlgHom.toRingHom_eq_coe, map_neg, map_one, Int.reduceNeg]
  omega

end LinearMap.BilinForm.QuantumTorus

namespace ClusterAlgebra

namespace Feed

variable {I : Type} [Fintype I] [DecidableEq I]

/-- `−1` is not a regular positive function on the double: in the initial chart every element of
`L₊(D)` is `p / m` with `p` of nonnegative coefficients and `m` a monomial.
Catalogue: qt-def-semiring-of-regular-positive-functions-on-the-double. -/
theorem neg_one_not_mem_positiveDoubleFunctions (i : Feed I) :
    (-1 : DoubleFunctionField I) ∉ i.positiveDoubleFunctions := by
  intro h
  simp only [positiveDoubleFunctions, Subsemiring.mem_iInf] at h
  have h0 := h _ Relation.ReflTransGen.refl
  let ι := algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
  have hnn : ∀ p q : MvPolynomial (I ⊕ I) ℤ, (∀ n, 0 ≤ p.coeff n) → (∀ n, 0 ≤ q.coeff n) →
      ∀ n, 0 ≤ (p * q).coeff n := fun p q hp hq n => by
    rw [MvPolynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)
  have hmon : ∀ (s : I ⊕ I →₀ ℕ) n, 0 ≤ (MvPolynomial.monomial s (1 : ℤ)).coeff n := fun s n => by
    rw [MvPolynomial.coeff_monomial]
    split_ifs <;> norm_num
  have hmm : ∀ s s' : I ⊕ I →₀ ℕ, ι (MvPolynomial.monomial (s + s') 1) =
      ι (MvPolynomial.monomial s 1) * ι (MvPolynomial.monomial s' 1) := fun s s' => by
    rw [← map_mul, MvPolynomial.monomial_mul, one_mul]
  have key : ∀ x ∈ Subsemiring.closure (Set.range (fun a => ι (MvPolynomial.X (Sum.inl a))) ∪
      Set.range (fun a => (ι (MvPolynomial.X (Sum.inl a)))⁻¹) ∪
      Set.range (fun a => ι (MvPolynomial.X (Sum.inr a))) ∪
      Set.range (fun a => (ι (MvPolynomial.X (Sum.inr a)))⁻¹)),
      ∃ (p : MvPolynomial (I ⊕ I) ℤ) (s : I ⊕ I →₀ ℕ), (∀ n, 0 ≤ p.coeff n) ∧
        x * ι (MvPolynomial.monomial s 1) = ι p := by
    have hvar : ∀ v, ∃ (p : MvPolynomial (I ⊕ I) ℤ) (s : I ⊕ I →₀ ℕ), (∀ n, 0 ≤ p.coeff n) ∧
        ι (MvPolynomial.X v) * ι (MvPolynomial.monomial s 1) = ι p := fun v =>
      ⟨MvPolynomial.X v, 0, hmon _, by
        simp only [MvPolynomial.monomial_zero', map_one, mul_one]⟩
    have hinv : ∀ v, ∃ (p : MvPolynomial (I ⊕ I) ℤ) (s : I ⊕ I →₀ ℕ), (∀ n, 0 ≤ p.coeff n) ∧
        (ι (MvPolynomial.X v))⁻¹ * ι (MvPolynomial.monomial s 1) = ι p := fun v =>
      ⟨1, Finsupp.single v 1, fun n => by rw [MvPolynomial.coeff_one]; split_ifs <;> norm_num, by
        rw [← MvPolynomial.X, map_one]; exact inv_mul_cancel₀ (coordUnit v).ne_zero⟩
    intro x hx
    induction hx using Subsemiring.closure_induction with
    | mem x hx =>
      rcases hx with ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
      exacts [hvar _, hinv _, hvar _, hinv _]
    | zero => exact ⟨0, 0, fun _ => le_rfl, by
        simp only [MvPolynomial.monomial_zero', map_one, mul_one, map_zero]⟩
    | one => exact ⟨1, 0, hmon 0, by
        simp only [MvPolynomial.monomial_zero', map_one, mul_one]⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, s, hp, hx⟩ := hx
      obtain ⟨p', s', hp', hy⟩ := hy
      have hpos : ∀ n,
          0 ≤ (p * MvPolynomial.monomial s' 1 + p' * MvPolynomial.monomial s 1).coeff n :=
        fun n => by
          rw [MvPolynomial.coeff_add]
          exact add_nonneg (hnn _ _ hp (hmon _) n) (hnn _ _ hp' (hmon _) n)
      refine ⟨_, s + s', hpos, ?_⟩
      rw [hmm, map_add, map_mul, map_mul, ← hx, ← hy]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨p, s, hp, hx⟩ := hx
      obtain ⟨p', s', hp', hy⟩ := hy
      refine ⟨p * p', s + s', hnn _ _ hp hp', ?_⟩
      rw [hmm, map_mul, ← hx, ← hy]
      ring
  obtain ⟨p, s, hp, hps⟩ := key _ h0
  have hp' : p = -MvPolynomial.monomial s 1 :=
    IsFractionRing.injective (MvPolynomial (I ⊕ I) ℤ) _ (by rw [← hps, map_neg]; ring)
  have := hp s
  rw [hp', MvPolynomial.coeff_neg, MvPolynomial.coeff_monomial, if_pos rfl] at this
  norm_num at this

/-- Regular positive functions on the double are regular: `L₊(D) ⊆ O(D)`.
Catalogue: qt-def-semiring-of-regular-positive-functions-on-the-double. -/
theorem positiveDoubleFunctions_subset_doubleRing (i : Feed I) :
    ∀ x ∈ i.positiveDoubleFunctions, x ∈ i.doubleRing := by
  intro x hx
  simp only [positiveDoubleFunctions, Subsemiring.mem_iInf] at hx
  simp only [doubleRing, Algebra.mem_iInf]
  intro p hp
  exact Subsemiring.closure_le (t := (Algebra.adjoin ℤ _).toSubsemiring).2 Algebra.subset_adjoin
    (hx p hp)

/-- A non-constant lower bound: for a feed with `ε = 0` the X-coordinates of every coordinate
system of `D_{|i|}` are the `X_b^{±1}` up to relabelling (`µ_k` inverts `X_k` and fixes the other
`X_a`), so `X_a + X_a⁻¹ ∈ L₊(D)`.
Catalogue: qt-def-semiring-of-regular-positive-functions-on-the-double. -/
theorem doubleX_add_inv_mem_positiveDoubleFunctions (i : Feed I) (h : ∀ a b, i.ε a b = 0)
    (a : I) :
    algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I) (MvPolynomial.X (Sum.inr a)) +
      (algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
        (MvPolynomial.X (Sum.inr a)))⁻¹ ∈ i.positiveDoubleFunctions := by
  simp only [positiveDoubleFunctions, Subsemiring.mem_iInf]
  intro p hp
  have key : (∀ a b, p.1.ε a b = 0) ∧ ∀ b, ∃ c, p.2.2 c =
      algebraMap (MvPolynomial (I ⊕ I) ℤ) _ (MvPolynomial.X (Sum.inr b)) ∨
      p.2.2 c = (algebraMap (MvPolynomial (I ⊕ I) ℤ) _ (MvPolynomial.X (Sum.inr b)))⁻¹ := by
    induction hp with
    | refl => exact ⟨h, fun b => ⟨b, Or.inl rfl⟩⟩
    | tail _ hs ih =>
      obtain ⟨hε, hX⟩ := ih
      rcases hs with ⟨k, rfl⟩ | ⟨σ, rfl⟩
      · refine ⟨fun a b => ?_, fun b => ?_⟩
        · simp only [mutate, Matrix.of_apply, hε, neg_zero, max_self, mul_zero, add_zero,
            sub_zero, ite_self]
        · obtain ⟨c, hc⟩ := hX b
          refine ⟨c, ?_⟩
          by_cases hck : c = k
          · subst hck
            simp only [mutateD, mutateXCluster, ↓reduceIte]
            rcases hc with hc | hc
            · exact Or.inr (by rw [hc])
            · exact Or.inl (by rw [hc, inv_inv])
          · simp only [mutateD, mutateXCluster, if_neg hck, hε, neg_zero, zpow_zero, mul_one]
            exact hc
      · refine ⟨fun a b => ?_, fun b => ?_⟩
        · simp only [relabel, Matrix.submatrix_apply, hε]
        · obtain ⟨c, hc⟩ := hX b
          exact ⟨σ c, by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hc⟩
  obtain ⟨c, hc⟩ := key.2 a
  have h1 : p.2.2 c ∈ Subsemiring.closure (Set.range p.2.1 ∪ Set.range (fun a => (p.2.1 a)⁻¹) ∪
      Set.range p.2.2 ∪ Set.range fun a => (p.2.2 a)⁻¹) :=
    Subsemiring.subset_closure (Or.inl (Or.inr ⟨c, rfl⟩))
  have h2 : (p.2.2 c)⁻¹ ∈ Subsemiring.closure (Set.range p.2.1 ∪
      Set.range (fun a => (p.2.1 a)⁻¹) ∪ Set.range p.2.2 ∪ Set.range fun a => (p.2.2 a)⁻¹) :=
    Subsemiring.subset_closure (Or.inr ⟨c, rfl⟩)
  rcases hc with hc | hc
  · rw [hc] at h1 h2
    exact add_mem h1 h2
  · rw [hc] at h1 h2
    rw [inv_inv] at h2
    rw [add_comm]
    exact add_mem h1 h2

variable {R : Type} [CommRing R] {t : Rˣ}

/-- FG's element [1]: `B_a ∈ L'_q` for `a ≠ k` (`µ♯_k B_a = B_a`).
Catalogue: qt-def-the-space-l-q-of-laurent-q-polynomials-with-laurent-mutation. -/
theorem doubleB_mem_laurentSubalgebra {i : Feed I} {k : I}
    {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m : QuantumDoubleMutation R t i k F F') (a : I) (ha : a ≠ k) :
    i.doubleB R t a ∈ m.laurentSubalgebra := by
  change m.sharp (F.ι (i.doubleB R t a)) ∈ F.ι.range
  rw [m.sharp_B, if_neg ha]
  exact ⟨_, rfl⟩

/-- FG's element [6]: `X_a⁻¹ ∈ L'_q` when `ε_ak ≥ 0`
(`µ♯_k X_a⁻¹ = Ψ(X_k)/Ψ(q_k^{-2ε_ak}X_k) X_a⁻¹`, a polynomial in `X_k` times `X_a⁻¹`); `X_a⁻¹` is
any `x ∈ D_i` with `ι x = (ι X_a)⁻¹`.
Catalogue: qt-def-the-space-l-q-of-laurent-q-polynomials-with-laurent-mutation. -/
theorem inv_doubleX_mem_laurentSubalgebra {i : Feed I} {k : I}
    {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m : QuantumDoubleMutation R t i k F F') (a : I) (ha : 0 ≤ i.ε a k)
    (x : i.doubleQuantumTorus R t) (hx : F.ι x = (F.ι (i.doubleX R t a))⁻¹) :
    x ∈ m.laurentSubalgebra := by
  change m.sharp (F.ι x) ∈ F.ι.range
  rw [hx, map_inv₀, m.sharp_X, mul_inv_rev, ← hx]
  refine Subalgebra.mul_mem _ ?_ ⟨x, rfl⟩
  unfold quantumDilogRatio
  split_ifs with he
  · have h0 : (-i.ε a k).toNat = 0 := by omega
    simp only [h0, List.range_zero, List.map_nil, List.prod_nil, inv_one]
    exact Subalgebra.one_mem _
  · rw [inv_inv]
    refine Subalgebra.list_prod_mem _ fun y hy => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
    refine Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.mul_mem _ ?_ ⟨_, rfl⟩)
    rw [← map_units_inv, ← map_pow]
    exact Subalgebra.algebraMap_mem _ _

/-- The relation `Z_v Z_w = t^{(v, w)} Z_{v + w}` in the fractions of a quantum torus. -/
theorem ι_monomial_mul {i : Feed I} (F : SkewFractionField R (i.doubleQuantumTorus R t))
    (v w : i.toFeedLattice.DoubleLattice) :
    F.ι (QuantumTorus.monomial R t _ v) * F.ι (QuantumTorus.monomial R t _ w) =
      algebraMap R F.K ↑(t ^ i.doubleQuantumForm v w) *
        F.ι (QuantumTorus.monomial R t _ (v + w)) := by
  rw [← F.ι.commutes, ← map_mul, ← map_mul]
  refine congrArg F.ι ?_
  simp only [QuantumTorus.monomial, ← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _)]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨v, w, rfl, rfl⟩)

/-- The monomial `Z_0` is `1`. -/
theorem ι_monomial_zero {i : Feed I} (F : SkewFractionField R (i.doubleQuantumTorus R t)) :
    F.ι (QuantumTorus.monomial R t i.doubleQuantumForm 0) = 1 := by
  have h : QuantumTorus.monomial R t i.doubleQuantumForm 0 = 1 := by
    refine Eq.trans ?_ (map_one (RingQuot.mkAlgHom R _))
    exact RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)
  rw [h, map_one]

theorem algebraMap_zpow_ne_zero {i : Feed I} (F : SkewFractionField R (i.doubleQuantumTorus R t))
    (n : ℤ) : algebraMap R F.K ↑(t ^ n) ≠ 0 :=
  ((t ^ n).isUnit.map (algebraMap R F.K)).ne_zero

/-- Monomials are not zero in the fractions of a quantum torus. -/
theorem ι_monomial_ne_zero {i : Feed I} (F : SkewFractionField R (i.doubleQuantumTorus R t))
    (v : i.toFeedLattice.DoubleLattice) : F.ι (QuantumTorus.monomial R t _ v) ≠ 0 := fun h => by
  have h₁ := ι_monomial_mul F v (-v)
  rw [h, zero_mul, add_neg_cancel, ι_monomial_zero, mul_one] at h₁
  exact algebraMap_zpow_ne_zero F _ h₁.symm

/-- If `µ♯_k` fixes some monomials, it fixes all monomials in them and their inverses. -/
theorem sharp_monomial_eq {i : Feed I} {k : I}
    {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m : QuantumDoubleMutation R t i k F F') {S : Set i.toFeedLattice.DoubleLattice}
    (hS : ∀ v ∈ S, m.sharp (F.ι (QuantumTorus.monomial R t _ v)) =
      F.ι (QuantumTorus.monomial R t _ v)) {v : i.toFeedLattice.DoubleLattice}
    (hv : v ∈ AddSubgroup.closure S) :
    m.sharp (F.ι (QuantumTorus.monomial R t _ v)) = F.ι (QuantumTorus.monomial R t _ v) := by
  induction hv using AddSubgroup.closure_induction with
  | mem x hx => exact hS x hx
  | zero => rw [ι_monomial_zero, map_one]
  | add a b _ _ ha hb =>
    refine mul_left_cancel₀ (algebraMap_zpow_ne_zero F (i.doubleQuantumForm a b)) ?_
    rw [← ι_monomial_mul, ← m.sharp.commutes, ← map_mul, ← ι_monomial_mul, map_mul, ha, hb]
  | neg a _ ha =>
    refine mul_left_cancel₀ (ι_monomial_ne_zero F a) ?_
    rw [ι_monomial_mul, add_neg_cancel, ι_monomial_zero, mul_one, ← ha, ← map_mul, ι_monomial_mul,
      add_neg_cancel, ι_monomial_zero, mul_one, m.sharp.commutes]

/-- The automorphism `µ♯_k` fixes `X̃_k`. -/
theorem sharp_tilde_eq {i : Feed I} {k : I}
    {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m : QuantumDoubleMutation R t i k F F') :
    m.sharp (F.ι (QuantumTorus.monomial R t _ (i.toFeedLattice.doubleBasis (.inl k) +
      ∑ j, i.ε k j • i.toFeedLattice.doubleBasis (.inr j)))) =
    F.ι (QuantumTorus.monomial R t _ (i.toFeedLattice.doubleBasis (.inl k) +
      ∑ j, i.ε k j • i.toFeedLattice.doubleBasis (.inr j))) := by
  have hk : i.ε k k = 0 := by
    have h := i.skew k k
    exact (mul_eq_zero.1 (by linarith : i.ε k k * i.d k = 0)).resolve_right (i.d_pos k).ne'
  refine sharp_monomial_eq m (S := insert (i.toFeedLattice.doubleBasis (.inl k))
    {v | ∃ j ≠ k, i.toFeedLattice.doubleBasis (.inr j) = v}) ?_ ?_
  · rintro v (rfl | ⟨j, hj, rfl⟩)
    · refine (m.sharp_X k).trans ?_
      simp only [hk, quantumDilogRatio, le_refl, ↓reduceIte, neg_zero, Int.toNat_zero,
        List.range_zero, List.map_nil, List.prod_nil, mul_one]
      rfl
    · exact (m.sharp_B j).trans (if_neg hj)
  · refine add_mem (AddSubgroup.subset_closure (Or.inl rfl)) (sum_mem fun j _ => ?_)
    by_cases hj : j = k
    · rw [hj, hk, zero_smul]
      exact zero_mem _
    · refine zsmul_mem ?_ _
      exact AddSubgroup.subset_closure (Or.inr ⟨j, hj, rfl⟩)

/-- FG's element [2]: `B_k (1 + q_k X̃_k) ∈ L'_q`, since `µ♯_k` takes it to `B_k (1 + q_k X_k)`.
Catalogue: qt-def-the-space-l-q-of-laurent-q-polynomials-with-laurent-mutation. -/
theorem doubleB_mul_mem_laurentSubalgebra {i : Feed I} {k : I}
    {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m : QuantumDoubleMutation R t i k F F') :
    i.doubleB R t k * (1 + algebraMap R _ ↑(t ^ i.integralLanglandsDual.d k) *
      QuantumTorus.monomial R t _ (i.toFeedLattice.doubleBasis (.inl k) +
        ∑ j, i.ε k j • i.toFeedLattice.doubleBasis (.inr j))) ∈ m.laurentSubalgebra := by
  have key : ∀ (B X Y : i.doubleQuantumTorus R t) (r : R), m.sharp (F.ι Y) = F.ι Y →
      m.sharp (F.ι B) = F.ι B * (1 + algebraMap R F.K r * F.ι X) *
        (1 + algebraMap R F.K r * F.ι Y)⁻¹ →
      m.sharp (F.ι (B * (1 + algebraMap R _ r * Y))) ∈ F.ι.range := by
    intro B X Y r hY hB
    have e : m.sharp (F.ι (B * (1 + algebraMap R _ r * Y))) =
        m.sharp (F.ι B) * (1 + algebraMap R F.K r * F.ι Y) := by
      simp only [map_mul, map_add, map_one, AlgHom.commutes, AlgEquiv.commutes, hY]
    rw [e, hB]
    by_cases h : 1 + algebraMap R F.K r * F.ι Y = 0
    · rw [h, mul_zero]
      exact zero_mem _
    · rw [inv_mul_cancel_right₀ h]
      exact ⟨B * (1 + algebraMap R _ r * X), by simp⟩
  exact key _ (i.doubleX R t k) _ _ (sharp_tilde_eq m) ((m.sharp_B k).trans (if_pos rfl))

/-- The elements of `L'_q` are those that are Laurent polynomials before and after the mutation: a
Laurent polynomial `y` of the mutated feed is carried by the mutation `µ♯_k ∘ µ'_k` to a Laurent
polynomial if and only if `µ'_k(y)` lies in `L'_q`.
Catalogue: qt-def-the-space-l-q-of-laurent-q-polynomials-with-laurent-mutation. -/
theorem mem_laurentSubalgebra_iff {i : Feed I} {k : I}
    {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m : QuantumDoubleMutation R t i k F F') {x : i.doubleQuantumTorus R t}
    {y : (i.mutate k).doubleQuantumTorus R t} (h : m.prime (F'.ι y) = F.ι x) :
    x ∈ m.laurentSubalgebra ↔ m.toAlgHom R t (F'.ι y) ∈ F.ι.range := by
  change m.sharp (F.ι x) ∈ F.ι.range ↔ m.sharp (m.prime (F'.ι y)) ∈ F.ι.range
  rw [h]

/-- Degenerate case: if `k` is isolated (`ε_ak = ε_ka = 0` for all `a`), then `µ♯_k` fixes every
generator `B_a`, `X_a` (`X̃_k = X_k`), hence every monomial of `D_i`, and `L'_q = D_i`.
Catalogue: qt-def-the-space-l-q-of-laurent-q-polynomials-with-laurent-mutation. -/
theorem laurentSubalgebra_eq_top_of_isolated {i : Feed I} {k : I}
    {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m : QuantumDoubleMutation R t i k F F') (h : ∀ a, i.ε a k = 0) (h' : ∀ a, i.ε k a = 0) :
    m.laurentSubalgebra = ⊤ := by
  have hgen : ∀ v ∈ Set.range i.toFeedLattice.doubleBasis,
      m.sharp (F.ι (QuantumTorus.monomial R t _ v)) = F.ι (QuantumTorus.monomial R t _ v) := by
    rintro _ ⟨x | a, rfl⟩
    · refine (m.sharp_X x).trans ?_
      simp only [h x, quantumDilogRatio, le_refl, ↓reduceIte, neg_zero, Int.toNat_zero,
        List.range_zero, List.map_nil, List.prod_nil, mul_one]
      rfl
    · change m.sharp (F.ι (i.doubleB R t a)) = F.ι (i.doubleB R t a)
      by_cases ha : a = k
      · subst ha
        have e := m.sharp_B a
        simp only [↓reduceIte, h', zero_smul, Finset.sum_const_zero, add_zero] at e
        have key : ∀ y : F.K, m.sharp (F.ι (i.doubleB R t a)) = F.ι (i.doubleB R t a) * y * y⁻¹ →
            m.sharp (F.ι (i.doubleB R t a)) = F.ι (i.doubleB R t a) := fun y hy => by
          by_cases hy0 : y = 0
          · subst hy0
            simp only [mul_zero, zero_mul] at hy
            exact absurd ((map_eq_zero_iff _ m.sharp.injective).1 hy) (ι_monomial_ne_zero F _)
          · rw [hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
        exact key _ e
      · rw [m.sharp_B, if_neg ha]
  have hext : m.sharp.toAlgHom.comp F.ι = F.ι := by
    refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun v => ?_))
    refine sharp_monomial_eq m hgen ?_
    have h1 := Submodule.span_int_eq_addSubgroupClosure (Set.range i.toFeedLattice.doubleBasis)
    rw [i.toFeedLattice.doubleBasis.span_eq] at h1
    exact h1 ▸ AddSubgroup.mem_top v
  exact eq_top_iff.2 fun x _ => ⟨x, (AlgHom.congr_fun hext x).symm⟩

/-- An exclusion (FG's element [2] is `B_k (1 + q_k X̃_k)`, not `B_k`): in the formal setting
`R = ℤ[T;T⁻¹]`, `t = T`, if `ε_ka ≠ 0` for some `a`, then `B_k ∉ L'_q`, because
`µ♯_k B_k = B_k (1 + q_k X_k)(1 + q_k X̃_k)⁻¹` is not a Laurent `q`-polynomial. The witness is the
character `T ↦ 1`, `X_k ↦ −2^{−ε_ka}`, `B_a ↦ 2` (the other generators `↦ 1`) of `D_i` to `ℚ`: it
sends `1 + q_k X̃_k` to `0` and `B_k (1 + q_k X_k)` to a nonzero number.
Catalogue: qt-def-the-space-l-q-of-laurent-q-polynomials-with-laurent-mutation. -/
theorem doubleB_not_mem_laurentSubalgebra {i : Feed I} {k : I}
    {F : SkewFractionField ℤ[T;T⁻¹] (i.doubleQuantumTorus ℤ[T;T⁻¹] QuantumTorus.formalQ)}
    {F' : SkewFractionField ℤ[T;T⁻¹]
      ((i.mutate k).doubleQuantumTorus ℤ[T;T⁻¹] QuantumTorus.formalQ)}
    (m : QuantumDoubleMutation ℤ[T;T⁻¹] QuantumTorus.formalQ i k F F') (h : ∃ a, i.ε k a ≠ 0) :
    i.doubleB ℤ[T;T⁻¹] QuantumTorus.formalQ k ∉ m.laurentSubalgebra := by
  obtain ⟨a, ha⟩ := h
  let ev : ℤ[T;T⁻¹] →+* ℚ := LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1
  let _ : Algebra ℤ[T;T⁻¹] ℚ := ev.toAlgebra
  have hq : ∀ n : ℤ, algebraMap ℤ[T;T⁻¹] ℚ ↑(QuantumTorus.formalQ ^ n) = 1 := fun n => by
    have h1 : Units.map ev.toMonoidHom QuantumTorus.formalQ = 1 :=
      Units.ext (by
        simp only [RingHom.toMonoidHom_eq_coe, QuantumTorus.formalQ, Int.reduceNeg, Units.map_mk,
          MonoidHom.coe_coe, eval₂_T, zpow_ofNat, one_pow, Units.val_one, zpow_neg, inv_one, ev])
    have := Units.coe_map ev.toMonoidHom (QuantumTorus.formalQ ^ n)
    rw [map_zpow, h1, one_zpow, Units.val_one] at this
    exact this.symm
  let b := i.toFeedLattice.doubleBasis
  let c : ℚ := -(2 : ℚ) ^ (-i.ε k a)
  have hc : c ≠ 0 := neg_ne_zero.2 (zpow_ne_zero _ two_ne_zero)
  have hc1 : 1 + c ≠ 0 := fun h0 => by
    have h2 : (2 : ℚ) ^ (-i.ε k a) = (2 : ℚ) ^ (0 : ℤ) := by
      rw [zpow_zero]
      linarith
    exact ha (neg_eq_zero.1 (zpow_right_injective₀ (by norm_num) (by norm_num) h2))
  let χ : i.toFeedLattice.DoubleLattice → ℚ := fun v =>
    c ^ b.repr v (.inl k) * 2 ^ b.repr v (.inr a)
  have hχ0 : ∀ v, χ v ≠ 0 := fun v => mul_ne_zero (zpow_ne_zero _ hc) (zpow_ne_zero _ two_ne_zero)
  have hχadd : ∀ v w, χ (v + w) = χ v * χ w := fun v w => by
    simp only [χ, map_add, Finsupp.add_apply, zpow_add₀ hc, zpow_add₀ (two_ne_zero' ℚ)]
    ring
  let φ : i.doubleQuantumTorus ℤ[T;T⁻¹] QuantumTorus.formalQ →ₐ[ℤ[T;T⁻¹]] ℚ :=
    RingQuot.liftAlgHom ℤ[T;T⁻¹] ⟨FreeAlgebra.lift ℤ[T;T⁻¹] χ, by
      rintro x y (⟨v, w, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, hq, one_mul, hχadd]
      · simp only [FreeAlgebra.lift_ι_apply, map_one, χ, map_zero, Finsupp.zero_apply, zpow_zero,
          mul_one]⟩
  have hφ : ∀ v, φ (QuantumTorus.monomial _ _ _ v) = χ v := fun v => by
    rw [QuantumTorus.monomial, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  have hXk : χ (b (.inl k)) = c := by
    simp only [Module.Basis.repr_self, Finsupp.single_eq_same, zpow_ofNat, pow_one, ne_eq,
      reduceCtorEq, not_false_eq_true, Finsupp.single_eq_of_ne, pow_zero, mul_one, χ, b]
  have hXt : χ (b (.inl k) + ∑ j, i.ε k j • b (.inr j)) = -1 := by
    simp only [zpow_neg, map_add, Module.Basis.repr_self, map_sum, map_smul, Finsupp.smul_single,
      Int.zsmul_eq_mul, mul_one, Finsupp.coe_add, Finsupp.coe_finsetSum, Pi.add_apply,
      Finsupp.single_eq_same, Finset.sum_apply, ne_eq, reduceCtorEq, not_false_eq_true,
      Finsupp.single_eq_of_ne, Finset.sum_const_zero, add_zero, zpow_ofNat, pow_one,
      Finsupp.single_apply, Sum.inr.injEq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      zero_add, neg_mul, inv_mul_cancel₀ (zpow_ne_zero _ (two_ne_zero' ℚ)), χ, c, b]
  let B := i.doubleB ℤ[T;T⁻¹] QuantumTorus.formalQ k
  let r := algebraMap ℤ[T;T⁻¹] (i.doubleQuantumTorus ℤ[T;T⁻¹] QuantumTorus.formalQ)
    ↑(QuantumTorus.formalQ ^ i.integralLanglandsDual.d k)
  let P := 1 + r * i.doubleX ℤ[T;T⁻¹] QuantumTorus.formalQ k
  let Q := 1 + r * QuantumTorus.monomial ℤ[T;T⁻¹] QuantumTorus.formalQ _
    (b (.inl k) + ∑ j, i.ε k j • b (.inr j))
  have e : m.sharp (F.ι B) = F.ι B * F.ι P * (F.ι Q)⁻¹ := by
    have e0 := m.sharp_B k
    rw [if_pos rfl] at e0
    simp only [P, Q, r, map_add, map_one, map_mul, AlgHom.commutes]
    exact e0
  have hφr : φ r = 1 := (φ.commutes _).trans (hq _)
  have hφP : φ P = 1 + c := by
    simp only [P, map_add, map_one, map_mul, hφr, one_mul]
    rw [← hXk]
    exact congrArg (1 + ·) (hφ _)
  have hφQ : φ Q = 0 := by
    simp only [Q, map_add, map_one, map_mul, hφr, one_mul, hφ, hXt, add_neg_cancel]
  have hφB : φ B ≠ 0 := (hφ _).trans_ne (hχ0 _)
  intro hmem
  change m.sharp (F.ι B) ∈ F.ι.range at hmem
  obtain ⟨z, hz⟩ := hmem
  replace hz : F.ι z = m.sharp (F.ι B) := hz
  by_cases h0 : F.ι Q = 0
  · have h1 : m.sharp (F.ι B) = 0 := by rw [e, h0, inv_zero, mul_zero]
    have hB0 : B = 0 :=
      F.injective (((map_eq_zero_iff _ m.sharp.injective).1 h1).trans (map_zero F.ι).symm)
    exact hφB (by rw [hB0, map_zero])
  · have e2 : F.ι (z * Q) = F.ι (B * P) := by
      rw [map_mul, map_mul, hz]
      rw [e, inv_mul_cancel_right₀ h0]
    have e3 := congrArg φ (F.injective e2)
    rw [map_mul, map_mul, hφQ, mul_zero, hφP] at e3
    exact mul_ne_zero hφB hc1 e3.symm

open ComplementaryLemmas.ClassicalDouble in
/-- A mutation that moves coordinates, for every feed: at `q = 1` the fractions are the rational
functions in the `X_a` and `B_a` over a field, and `µ♯_k` is an automorphism of them. If `ε_ak` is
positive, then `X_a⁻¹` lies in `L'_q` and `X_a` does not, since `µ♯_k` divides `X_a` by a power of
`1 + X_k`.
Catalogue: qt-def-the-space-l-q-of-laurent-q-polynomials-with-laurent-mutation. -/
theorem doubleX_not_mem_laurentSubalgebra (K : Type) [Field K] (i : Feed I) {k a : I}
    (h : 0 < i.ε a k) :
    QuantumTorus.monomial K 1 _ (-i.toFeedLattice.doubleBasis (.inl a)) ∈
      (mutation K i k).laurentSubalgebra ∧
    i.doubleX K 1 a ∉ (mutation K i k).laurentSubalgebra := by
  refine ⟨inv_doubleX_mem_laurentSubalgebra _ a h.le _ ?_, ?_⟩
  · exact (torusHom_monomial ..).trans
      ((mono_neg ..).trans (congrArg _ (torusHom_monomial ..).symm))
  · rintro ⟨y, hy⟩
    refine torusHom_ne_mono_mul_inv _ _ y (i.toFeedLattice.doubleBasis (.inl a)) (.inl k)
      (Nat.pos_iff_ne_zero.1 (Int.pos_iff_toNat_pos.1 h)) ((hy.trans (congrArg (sharp K i k)
        (feedChart_doubleX i a))).trans ?_)
    rw [sharp_inl_of_pos i k h, mono_basis]

end Feed

end ClusterAlgebra

namespace ClusterAlgebra.QuantumEnsemblePositiveSanity

section MonomialMul

variable {R : Type} [CommRing R] {E : Type} [AddCommGroup E] {ω : Rˣ} {B : LinearMap.BilinForm ℤ E}

/-- `Z_a Z_b = ω^{B(a,b)} Z_{a+b}`. -/
theorem monomial_mul' (a b : E) : QuantumTorus.monomial R ω B a * QuantumTorus.monomial R ω B b =
    algebraMap R _ ↑(ω ^ B a b) * QuantumTorus.monomial R ω B (a + b) := by
  simp only [QuantumTorus.monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

end MonomialMul

section CommFrac

variable {R E E' G G' : Type} [CommRing R] [AddCommGroup E] [AddCommGroup E'] [AddCommGroup G]
  [AddCommGroup G'] {ω ω' : Rˣ} {B : LinearMap.BilinForm ℤ E} {B' : LinearMap.BilinForm ℤ E'}

/-- `Z_0 = 1`. -/
theorem monomial_zero : QuantumTorus.monomial R ω B 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- The preferred basis is the family of monomials. -/
theorem basis_eq (a : E) : QuantumTorus.basis ω B a = QuantumTorus.monomial R ω B a := by
  simp only [QuantumTorus.basis, Module.Basis.mk_apply]

/-- `Z_a ↦ Z_{f a}` on monomials. -/
theorem map_monomial (f : E →+ E') (hf : ∀ a b, ω' ^ B' (f a) (f b) = ω ^ B a b) (a : E) :
    QuantumTorus.map f hf (QuantumTorus.monomial R ω B a) =
      QuantumTorus.monomial R ω' B' (f a) := by
  simp only [QuantumTorus.map, QuantumTorus.monomial, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- A linear map sending a basis to a linearly independent family is injective. -/
theorem injective_of_basis {ι M N : Type} [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] (L : M →ₗ[R] N) (b : Module.Basis ι R M) (hv : LinearIndependent R (L ∘ b)) :
    Function.Injective L := by
  have h : L = Finsupp.linearCombination R (L ∘ b) ∘ₗ b.repr.toLinearMap :=
    b.ext fun i => by simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul]
  rw [h, LinearMap.coe_comp]
  exact Function.Injective.comp hv b.repr.injective

/-- A monomial map along an injective `f` is injective. -/
theorem map_injective (f : E →+ E') (hf : ∀ a b, ω' ^ B' (f a) (f b) = ω ^ B a b)
    (hfi : Function.Injective f) : Function.Injective (QuantumTorus.map f hf) := by
  refine injective_of_basis (QuantumTorus.map f hf).toLinearMap (QuantumTorus.basis ω B) ?_
  have e : ⇑(QuantumTorus.map f hf).toLinearMap ∘ ⇑(QuantumTorus.basis ω B) =
      ⇑(QuantumTorus.basis ω' B') ∘ f := funext fun a => by
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply, basis_eq, map_monomial]
  rw [e]; exact (QuantumTorus.basis ω' B').linearIndependent.comp f hfi

end CommFrac

/-- `ε = 0` for every feed on one vertex. -/
theorem ε_unit (j : Feed Unit) : j.ε () () = 0 := by
  have h := j.skew () (); have hd := j.d_pos ()
  exact (mul_eq_zero.1 (by linarith : j.ε () () * j.d () = 0)).resolve_right hd.ne'

/-- The form of `D_i` is skew (helper; the proof of `doubleQuantumTorusStar`). -/
theorem doubleQuantumForm_skew {I : Type} [Fintype I] [DecidableEq I] (i : Feed I)
    (a b : i.toFeedLattice.DoubleLattice) :
    i.doubleQuantumForm b a = -i.doubleQuantumForm a b := by
  simp only [Feed.doubleQuantumForm, LinearMap.compl₁₂_apply, Matrix.toBilin'_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_comm.trans
    (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  have h : ∀ x y, -i.ε y x * i.integralLanglandsDual.d x =
      -(-i.ε x y * i.integralLanglandsDual.d y) :=
    fun x y => i.integralLanglandsDual.skew x y
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.neg_apply, Matrix.diagonal_apply,
      Matrix.zero_apply, eq_comm (a := x)]
  · let g := Finsupp.lcoeFun ∘ₗ
      (i.toFeedLattice.doubleBasis.repr : i.toFeedLattice.DoubleLattice →ₗ[ℤ] I ⊕ I →₀ ℤ)
    linear_combination (-(g b (Sum.inl y) * g a (Sum.inl x))) * h x y
  all_goals by_cases hxy : y = x <;> (try simp only [hxy, ↓reduceIte]) <;> ring

section Concrete

variable {R : Type} [CommRing R]

/-- `t'_k e'_k = −e_k` on one vertex. -/
theorem basisChangeD_inl_unit (j : Feed Unit) :
    j.basisChangeD () ((j.mutate ()).toFeedLattice.doubleBasis (.inl ())) =
      -j.toFeedLattice.doubleBasis (.inl ()) := by
  rw [Feed.basisChangeD, Module.Basis.equiv_apply, Equiv.refl_apply]
  simp only [FeedLattice.mutatedBasis, FeedLattice.mutationAut, ↓reduceIte, Module.Basis.prod_apply,
      LinearMap.coe_inl, LinearMap.coe_inr, Sum.elim_inl, Function.comp_apply,
      Module.Basis.map_apply, LinearEquiv.coe_ofInvolutive, Module.Basis.constr_apply_fintype,
      Finset.univ_unique, PUnit.default_eq_unit, Module.Basis.equivFun_self, smul_neg, one_smul,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_singleton, FeedLattice.doubleBasis,
      Prod.neg_mk, neg_zero]

/-- `Z_{−v} Z_v = 1` for a skew form. -/
theorem monomial_neg_mul {E : Type} [AddCommGroup E] {ω : Rˣ} {B : LinearMap.BilinForm ℤ E}
    (hB : ∀ a b, B b a = -B a b) (v : E) :
    QuantumTorus.monomial R ω B (-v) * QuantumTorus.monomial R ω B v = 1 := by
  have h0 : B v v = 0 := by have := hB v v; omega
  rw [monomial_mul', LinearMap.map_neg₂, h0, neg_zero, zpow_zero, Units.val_one, map_one, one_mul,
    neg_add_cancel, monomial_zero]

end Concrete

/-- `t'_k f'_k = −f_k` on one vertex (`ε = 0`). -/
theorem basisChangeD_inr_unit (j : Feed Unit) :
    j.basisChangeD () ((j.mutate ()).toFeedLattice.doubleBasis (.inr ())) =
      -j.toFeedLattice.doubleBasis (.inr ()) := by
  rw [Feed.basisChangeD, Module.Basis.equiv_apply, Equiv.refl_apply]
  simp only [FeedLattice.dualMutationAut, ↓reduceIte, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, ε_unit, neg_zero, max_self, zero_smul, add_zero,
      Module.Basis.prod_apply, LinearMap.coe_inl, LinearMap.coe_inr, Sum.elim_inr,
      Function.comp_apply, Module.Basis.map_apply, LinearEquiv.coe_ofInvolutive,
      Module.Basis.constr_apply_fintype, Module.Basis.equivFun_self, smul_neg, one_smul,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_singleton, FeedLattice.doubleBasis,
      Prod.neg_mk]

section SkewFrac

variable {R E ι : Type} [CommRing R] [AddCommGroup E] {ω : Rˣ} {B : LinearMap.BilinForm ℤ E}

/-- The coefficients of a product in the monomial basis. -/
theorem reprMul [DecidableEq E] (x y : QuantumTorus R ω B) (c : E) :
    (QuantumTorus.basis ω B).repr (x * y) c =
      ∑ a ∈ ((QuantumTorus.basis ω B).repr x).support,
        ∑ b ∈ ((QuantumTorus.basis ω B).repr y).support,
          if a + b = c then (QuantumTorus.basis ω B).repr x a *
            (QuantumTorus.basis ω B).repr y b * ↑(ω ^ B a b) else 0 := by
  set P := QuantumTorus.basis ω B
  conv_lhs => rw [← P.linearCombination_repr x, ← P.linearCombination_repr y]
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_smul_comm, basis_eq, basis_eq, monomial_mul', ← Algebra.smul_def, smul_smul,
    map_smul, ← basis_eq, P.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp only [mul_comm, one_mul, zero_mul]

variable [Fintype ι]

/-- A quantum torus of a free lattice over a domain has no zero divisors. -/
theorem noZeroDivisorsOfBasis [IsDomain R] (b : Module.Basis ι ℤ E) :
    NoZeroDivisors (QuantumTorus R ω B) := by
  classical
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra hne
  obtain ⟨hx, hy⟩ := not_or.1 hne
  set P := QuantumTorus.basis ω B
  let g : E →+ (ι → ℤ) := b.equivFun.toLinearMap.toAddMonoidHom
  have hg : Function.Injective g := b.equivFun.injective
  have hxs : (P.repr x).support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h => hx (P.repr.injective (h.trans (map_zero _).symm))
  have hys : (P.repr y).support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h => hy (P.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨a0', ha0, b0', hb0, hu⟩ :=
    UniqueSums.uniqueAdd_of_nonempty (hxs.image g) (hys.image g)
  obtain ⟨a0, ha0s, rfl⟩ := Finset.mem_image.1 ha0
  obtain ⟨b0, hb0s, rfl⟩ := Finset.mem_image.1 hb0
  have hmem : ∀ {a b}, a ∈ (P.repr x).support → b ∈ (P.repr y).support → a + b = a0 + b0 →
      a = a0 ∧ b = b0 := fun {a b} ha hb hab => by
    have := hu (Finset.mem_image_of_mem g ha) (Finset.mem_image_of_mem g hb)
      (by rw [← map_add, ← map_add, hab])
    exact ⟨hg this.1, hg this.2⟩
  have h := reprMul x y (a0 + b0)
  rw [hxy, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_eq_single_of_mem a0 ha0s
    (fun a ha hne => Finset.sum_eq_zero fun b hb => if_neg fun hab => hne (hmem ha hb hab).1),
    Finset.sum_eq_single_of_mem b0 hb0s
      (fun b hb hne => if_neg fun hab => hne (hmem ha0s hb hab).2), if_pos rfl] at h
  exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.1 ha0s)
    (Finsupp.mem_support_iff.1 hb0s)) (Units.ne_zero _) h.symm

/-- A quantum torus over a non-trivial ring is non-trivial. -/
theorem nontrivialTorus [Nontrivial R] : Nontrivial (QuantumTorus R ω B) :=
  ⟨⟨1, 0, by rw [← monomial_zero, ← basis_eq]; exact (QuantumTorus.basis ω B).ne_zero 0⟩⟩

/-- `(2w, v) ↦ ω^{B(2w, v)}` is symmetric at `ω⁴ = 1` for a skew `B`. -/
theorem zpow_two_smul (hB : ∀ a b, B b a = -B a b) (hω : ω ^ 4 = 1) (w v : E) :
    ω ^ B ((2 : ℤ) • w) v = ω ^ B v ((2 : ℤ) • w) := by
  have h2 : B ((2 : ℤ) • w) v = 2 * B w v := by
    rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  rw [hB ((2 : ℤ) • w) v, h2, zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add,
    show 2 * B w v + 2 * B w v = ((4 : ℕ) : ℤ) * B w v by push_cast; ring, zpow_mul, zpow_natCast,
    hω, one_zpow]

/-- `c Z_{2w}` is central at `ω⁴ = 1`. -/
theorem mem_center_two_smul (hB : ∀ a b, B b a = -B a b) (hω : ω ^ 4 = 1) (c : R) (w : E) :
    algebraMap R _ c * QuantumTorus.monomial R ω B ((2 : ℤ) • w) ∈
      Subring.center (QuantumTorus R ω B) := by
  rw [Subring.mem_center_iff]
  intro z
  have key : LinearMap.mulRight R (algebraMap R _ c * QuantumTorus.monomial R ω B ((2 : ℤ) • w)) =
      LinearMap.mulLeft R (algebraMap R _ c * QuantumTorus.monomial R ω B ((2 : ℤ) • w)) :=
    (QuantumTorus.basis ω B).ext fun v => by
      rw [LinearMap.mulRight_apply, LinearMap.mulLeft_apply, basis_eq, Algebra.left_comm,
        mul_assoc, monomial_mul', monomial_mul', add_comm v, zpow_two_smul hB hω]
  exact LinearMap.congr_fun key z

/-- `Σ ε_x b_x`, `ε_x ∈ {0, 1}`: representatives of `E / 2E`. -/
def twoRep (b : Module.Basis ι ℤ E) (ε : ι → Bool) : E :=
  ∑ x, (if ε x then (1 : ℤ) else 0) • b x

/-- Every `v` is `2w + r` with `r` a representative. -/
theorem exists_two_smul_add (b : Module.Basis ι ℤ E) (v : E) :
    ∃ w ε, v = (2 : ℤ) • w + twoRep b ε := by
  refine ⟨∑ x, (b.repr v x / 2) • b x, fun x => decide (b.repr v x % 2 = 1), ?_⟩
  conv_lhs => rw [← b.sum_repr v]
  rw [twoRep, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul, ← add_smul]
  congr 1
  rcases Int.emod_two_eq_zero_or_one (b.repr v x) with h | h <;> simp only [h, zero_ne_one,
      decide_false, Bool.false_eq_true, ↓reduceIte, add_zero, decide_true] <;> omega

/-- At `ω⁴ = 1` a quantum torus of a free lattice is finite over its centre. -/
theorem finiteCenter (hB : ∀ a b, B b a = -B a b) (hω : ω ^ 4 = 1) (b : Module.Basis ι ℤ E) :
    Module.Finite (Subring.center (QuantumTorus R ω B)) (QuantumTorus R ω B) := by
  classical
  refine ⟨⟨Finset.univ.image fun ε => QuantumTorus.monomial R ω B (twoRep b ε), ?_⟩⟩
  refine eq_top_iff.2 fun z _ => ?_
  rw [← (QuantumTorus.basis ω B).linearCombination_repr z, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun v _ => ?_
  obtain ⟨w, ε, rfl⟩ := exists_two_smul_add b v
  set u := ω ^ B ((2 : ℤ) • w) (twoRep b ε)
  set c := (QuantumTorus.basis ω B).repr z ((2 : ℤ) • w + twoRep b ε)
  have hc := mem_center_two_smul hB hω (↑u⁻¹ * c) w
  have e : c • QuantumTorus.basis ω B ((2 : ℤ) • w + twoRep b ε) =
      (⟨_, hc⟩ : Subring.center (QuantumTorus R ω B)) •
        QuantumTorus.monomial R ω B (twoRep b ε) := by
    rw [Subring.smul_def, smul_eq_mul, mul_assoc, monomial_mul', ← mul_assoc, ← map_mul,
      Algebra.smul_def, basis_eq, mul_right_comm, Units.inv_mul, one_mul]
  change c • QuantumTorus.basis ω B ((2 : ℤ) • w + twoRep b ε) ∈ _
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end SkewFrac

section CentralMultiple

variable {A : Type} [Ring A] [NoZeroDivisors A] [Module.Finite (Subring.center A) A]

/-- In a domain finite over its centre, a non-zero `s` has a non-zero central multiple `u s`. -/
theorem exists_central_multiple (s : A) (hs : s ≠ 0) :
    ∃ u c : A, c ∈ Subring.center A ∧ c ≠ 0 ∧ u * s = c := by
  let C := Subring.center A
  obtain ⟨p, hp, hps⟩ := LinearMap.exists_monic_and_aeval_eq_zero C (Algebra.lmul C A s)
  have h1 : Polynomial.aeval s p = 0 := by
    rw [Polynomial.aeval_algHom_apply] at hps
    simpa only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply_apply, mul_one,
        LinearMap.zero_apply] using LinearMap.congr_fun hps 1
  have : Nontrivial A := nontrivial_of_ne s 0 hs
  have : Nontrivial C := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  set k := p.natTrailingDegree
  obtain ⟨q, hq⟩ : Polynomial.X ^ k ∣ p := Polynomial.X_pow_dvd_iff.2 fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hq0 : q.coeff 0 ≠ 0 := by
    have h := congrArg (fun r => Polynomial.coeff r k) hq
    simp only [Polynomial.coeff_X_pow_mul', le_refl, if_true, Nat.sub_self] at h
    rw [← h]
    exact mt Polynomial.trailingCoeff_eq_zero.1 hp0
  have hqs : Polynomial.aeval s q = 0 := by
    rw [hq, map_mul, map_pow, Polynomial.aeval_X] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hs)
  refine ⟨-Polynomial.aeval s q.divX, algebraMap C A (q.coeff 0), (q.coeff 0).2, ?_, ?_⟩
  · exact fun h => hq0 (Subtype.ext h)
  · have h2 := congrArg (Polynomial.aeval s) (Polynomial.divX_mul_X_add q)
    rw [hqs, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h2
    rw [neg_mul, neg_eq_iff_eq_neg]
    exact eq_neg_of_add_eq_zero_left h2

variable [Nontrivial A]

/-- The non-zero-divisors of a domain finite over its centre are an Ore set. -/
@[instance_reducible]
def oreSetOfFiniteCenter : OreLocalization.OreSet (nonZeroDivisors A) := by
  classical
  have H : ∀ s : nonZeroDivisors A, ∃ u c : A, c ∈ Subring.center A ∧ c ≠ 0 ∧ u * s = c :=
    fun s => exists_central_multiple (s : A) (nonZeroDivisors.coe_ne_zero s)
  choose u c hcC hc0 hus using H
  exact OreLocalization.oreSetOfNoZeroDivisors (fun r s => r * u s)
    (fun _ s => ⟨c s, mem_nonZeroDivisors_of_ne_zero (hc0 s)⟩) fun r s => by
      show c s * r = r * u s * s
      rw [mul_assoc, hus, Subring.mem_center_iff.1 (hcC s) r]

end CentralMultiple

/-- `1 + c Z_e ≠ 0` for `e ≠ 0`. -/
theorem one_add_smul_ne_zero {R E : Type} [CommRing R] [Nontrivial R] [AddCommGroup E] {ω : Rˣ}
    {B : LinearMap.BilinForm ℤ E} {e : E} (he : e ≠ 0) (c : R) :
    (1 : QuantumTorus R ω B) + algebraMap R _ c * QuantumTorus.monomial R ω B e ≠ 0 := by
  classical
  intro h
  have h1 : (1 : QuantumTorus R ω B) = QuantumTorus.basis ω B 0 := by
    rw [basis_eq, monomial_zero]
  have h2 : algebraMap R _ c * QuantumTorus.monomial R ω B e = c • QuantumTorus.basis ω B e := by
    rw [Algebra.smul_def, basis_eq]
  rw [h1, h2] at h
  have h0 := congrArg (fun x => (QuantumTorus.basis ω B).repr x 0) h
  simp only [map_add, Module.Basis.repr_self, map_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ne_eq, he, not_false_eq_true,
      Finsupp.single_eq_of_ne', add_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply,
      one_ne_zero] at h0

section Lift

variable {R A T : Type} [CommRing R] [Ring A] [Algebra R A] [Nontrivial A] [NoZeroDivisors A]
  [OreLocalization.OreSet (nonZeroDivisors A)] [DivisionRing T]

/-- The extension of an injective ring map `A → T` into a skew field to `Frac A`. -/
def liftFrac (f : A →+* T) (hf : Function.Injective f) :
    OreLocalization (nonZeroDivisors A) A →+* T :=
  OreLocalization.universalHom f
    { toFun := fun s => Units.mk0 (f ↑s) ((map_ne_zero_iff f hf).2 (nonZeroDivisors.coe_ne_zero s))
      map_one' := Units.ext (map_one f)
      map_mul' := fun s t => Units.ext (by
        simp only [Units.val_mul, Units.val_mk0, Submonoid.coe_mul, map_mul]) } fun _ => rfl

omit [NoZeroDivisors A] in
/-- `liftFrac f` extends `f`. -/
theorem liftFrac_numerator (f : A →+* T) (hf : Function.Injective f) (z : A) :
    liftFrac f hf (OreLocalization.numeratorRingHom z) = f z :=
  OreLocalization.universalHom_commutes _ _ _

/-- The map `Frac A → F` of an injective algebra map `A → A'`, `F` a fraction field of `A'`. -/
def fracAlgHom {A' : Type} [Ring A'] [Algebra R A'] (F : SkewFractionField R A')
    (φ : A →ₐ[R] A') (hφ : Function.Injective φ) :
    (SkewFractionField.oreLocalization R A).K →ₐ[R] F.K :=
  { liftFrac (F.ι.toRingHom.comp φ.toRingHom) (F.injective.comp hφ) with
    commutes' := fun c => by
      show liftFrac _ _ (OreLocalization.numeratorRingHom (algebraMap R A c)) = _
      rw [liftFrac_numerator]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
          AlgHom.commutes] }

/-- `fracAlgHom` extends the algebra map. -/
theorem fracAlgHom_ι {A' : Type} [Ring A'] [Algebra R A'] (F : SkewFractionField R A')
    (φ : A →ₐ[R] A') (hφ : Function.Injective φ) (z : A) :
    fracAlgHom F φ hφ ((SkewFractionField.oreLocalization R A).ι z) = F.ι (φ z) :=
  liftFrac_numerator (F.ι.toRingHom.comp φ.toRingHom) (F.injective.comp hφ) z

end Lift

/-- `t = q^{1/D} = i`, so `q² = −1`. -/
def tI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- `i⁴ = 1`. -/
theorem tI_pow_four : tI ^ 4 = 1 :=
  Units.ext (by simp only [tI, Units.val_pow_eq_pow_val, Units.val_mk0, Complex.I_pow_four,
      Units.val_one])

/-- `d∨ = 1` on one vertex. -/
theorem dualD_unit (j : Feed Unit) (x : Unit) : j.integralLanglandsDual.d x = 1 := by
  cases x
  have h : Finset.univ.lcm j.d = j.d () := by
    rw [show (Finset.univ : Finset Unit) = {()} from rfl, Finset.lcm_singleton,
      Int.normalize_of_nonneg (j.d_pos ()).le]
  show Finset.univ.lcm j.d / j.d () = 1
  rw [h, Int.ediv_self (j.d_pos ()).ne']

/-- The matrix of `D·(∗,∗)_D` on one vertex in the basis `(e, f)`. -/
def dMat : Unit ⊕ Unit → Unit ⊕ Unit → ℤ
  | .inl _, .inr _ => 1
  | .inr _, .inl _ => -1
  | _, _ => 0

/-- `D·(∗,∗)_D` on the basis `(e, f)` of a one-vertex feed. -/
theorem dForm_basis (j : Feed Unit) (x y : Unit ⊕ Unit) :
    j.doubleQuantumForm (j.toFeedLattice.doubleBasis x) (j.toFeedLattice.doubleBasis y) =
      dMat x y := by
  rcases x with ⟨⟩ | ⟨⟩ <;> rcases y with ⟨⟩ | ⟨⟩ <;>
    simp only [Feed.doubleQuantumForm, dualD_unit, mul_one, Matrix.diagonal_neg, Int.reduceNeg,
        LinearMap.compl₁₂_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        Module.Basis.repr_self, Finsupp.lcoeFun_apply, Matrix.toBilin'_apply, Fintype.sum_sum_type,
        Finset.univ_unique, PUnit.default_eq_unit, Finsupp.single_eq_same, Finset.sum_singleton,
        ne_eq, reduceCtorEq, not_false_eq_true, Finsupp.single_eq_of_ne, mul_zero,
        Finset.sum_const_zero, add_zero, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, one_mul,
        ε_unit, Matrix.fromBlocks_apply₂₁, Matrix.diagonal_apply_eq, mul_neg, neg_zero, dMat,
        zero_add, Matrix.fromBlocks_apply₁₂, Finset.sum_const, Finset.card_singleton,
        Int.nsmul_eq_mul, Nat.cast_one, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul]

/-- A lattice map `b'_x ↦ s b_x` (`s² = 1`) between one-vertex doubles matches the forms. -/
theorem dForm_compat {j j' : Feed Unit}
    (f : j'.toFeedLattice.DoubleLattice →ₗ[ℤ] j.toFeedLattice.DoubleLattice) (s : ℤ)
    (hs : s * s = 1)
    (hf : ∀ x, f (j'.toFeedLattice.doubleBasis x) = s • j.toFeedLattice.doubleBasis x)
    (a b : j'.toFeedLattice.DoubleLattice) :
    j.doubleQuantumForm (f a) (f b) = j'.doubleQuantumForm a b := by
  have h : j.doubleQuantumForm.compl₁₂ f f = j'.doubleQuantumForm :=
    LinearMap.BilinForm.ext_basis j'.toFeedLattice.doubleBasis fun x y => by
      simp only [LinearMap.compl₁₂_apply, hf, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
        dForm_basis]
      rw [← mul_assoc, hs, one_mul]
  exact LinearMap.congr_fun₂ h a b

instance (j : Feed Unit) : NoZeroDivisors (j.doubleQuantumTorus ℂ tI) :=
  noZeroDivisorsOfBasis j.toFeedLattice.doubleBasis

instance (j : Feed Unit) : Nontrivial (j.doubleQuantumTorus ℂ tI) :=
  nontrivialTorus

instance (j : Feed Unit) :
    Module.Finite (Subring.center (j.doubleQuantumTorus ℂ tI)) (j.doubleQuantumTorus ℂ tI) :=
  finiteCenter (doubleQuantumForm_skew j) tI_pow_four j.toFeedLattice.doubleBasis

instance (j : Feed Unit) : OreLocalization.OreSet (nonZeroDivisors (j.doubleQuantumTorus ℂ tI)) :=
  oreSetOfFiniteCenter

/-- `Frac D_j`, a non-commutative skew field (`X B = −B X`), for a one-vertex feed at `t = i`: the
Ore localisation of `D_j`. -/
def dFracI (j : Feed Unit) : SkewFractionField ℂ (j.doubleQuantumTorus ℂ tI) :=
  SkewFractionField.oreLocalization ℂ _

/-- The map `Frac D_{j'} → Frac D_j` of a lattice isomorphism `b'_x ↦ s b_x`. -/
def dMapI {j j' : Feed Unit}
    (f : j'.toFeedLattice.DoubleLattice ≃ₗ[ℤ] j.toFeedLattice.DoubleLattice) (s : ℤ)
    (hs : s * s = 1)
    (hf : ∀ x, f (j'.toFeedLattice.doubleBasis x) = s • j.toFeedLattice.doubleBasis x) :
    (dFracI j').K →ₐ[ℂ] (dFracI j).K :=
  fracAlgHom (dFracI j) (QuantumTorus.map f.toLinearMap.toAddMonoidHom fun a b =>
    congrArg (tI ^ ·) (dForm_compat f.toLinearMap s hs hf a b)) (map_injective _ _ f.injective)

/-- `dMapI` on monomials. -/
theorem dMapI_ι {j j' : Feed Unit}
    (f : j'.toFeedLattice.DoubleLattice ≃ₗ[ℤ] j.toFeedLattice.DoubleLattice) (s : ℤ)
    (hs : s * s = 1)
    (hf : ∀ x, f (j'.toFeedLattice.doubleBasis x) = s • j.toFeedLattice.doubleBasis x)
    (v : j'.toFeedLattice.DoubleLattice) :
    dMapI f s hs hf ((dFracI j').ι (QuantumTorus.monomial ℂ tI _ v)) =
      (dFracI j).ι (QuantumTorus.monomial ℂ tI _ (f v)) :=
  (fracAlgHom_ι _ _ _ _).trans (congrArg _ (map_monomial _ _ _))

/-- `t'_k` on the basis of a one-vertex double: `b'_x ↦ −b_x`. -/
theorem basisChangeD_basis_unit (j : Feed Unit) (k : Unit) (x : Unit ⊕ Unit) :
    j.basisChangeD k ((j.mutate k).toFeedLattice.doubleBasis x) =
      (-1 : ℤ) • j.toFeedLattice.doubleBasis x := by
  cases k
  rcases x with ⟨⟩ | ⟨⟩
  · rw [basisChangeD_inl_unit, neg_one_smul]
  · rw [basisChangeD_inr_unit, neg_one_smul]

/-- The quantum mutation `µ^q_k = µ♯_k ∘ µ'_k : Frac D_{µ_k j} → Frac D_j` of a one-vertex feed at
`q = i`: `µ♯_k = id` (its factors are `1` at `ε = 0`: `X̃_k = X_k`) and `µ'_k` the monomial map
of `t'_k : e' ↦ −e, f' ↦ −f`. -/
def dMutI (j : Feed Unit) (k : Unit) :
    Feed.QuantumDoubleMutation ℂ tI j k (dFracI j) (dFracI (j.mutate k)) where
  sharp := AlgEquiv.refl
  prime := dMapI (j.basisChangeD k) (-1) (by norm_num) (basisChangeD_basis_unit j k)
  prime_ι v := dMapI_ι _ _ _ _ v
  sharp_B a := by
    cases a; cases k
    rw [if_pos rfl]
    show (dFracI j).ι _ = _
    simp only [Fintype.sum_unique]
    rw [show j.ε () default = 0 from ε_unit j, zero_smul, add_zero]
    have hne : 1 + algebraMap ℂ (dFracI j).K ↑(tI ^ j.integralLanglandsDual.d ()) *
        (dFracI j).ι (j.doubleX ℂ tI ()) ≠ 0 := by
      have e : (dFracI j).ι (1 + algebraMap ℂ _ ↑(tI ^ j.integralLanglandsDual.d ()) *
          j.doubleX ℂ tI ()) = 1 + algebraMap ℂ (dFracI j).K ↑(tI ^ j.integralLanglandsDual.d ()) *
            (dFracI j).ι (j.doubleX ℂ tI ()) := by
        rw [map_add, map_mul, map_one, AlgHom.commutes]
      rw [← e]
      exact (map_ne_zero_iff _ (dFracI j).injective).2
        (one_add_smul_ne_zero (j.toFeedLattice.doubleBasis.ne_zero (.inl ())) _)
    exact (mul_inv_cancel_right₀ hne _).symm
  sharp_X a := by cases a; cases k; simp only [AlgEquiv.coe_refl, id_eq, quantumDilogRatio, ε_unit,
      Std.le_refl, ↓reduceIte, Units.val_zpow_eq_zpow_val, map_zpow₀, neg_zero, Int.toNat_zero,
      List.range_zero, List.map_nil, List.prod_nil, mul_one]

/-- The relabelling map of a one-vertex double at `q = i`. -/
def dRelI (j : Feed Unit) (σ : Equiv.Perm Unit) : (dFracI (j.relabel σ)).K →ₐ[ℂ] (dFracI j).K :=
  dMapI ((j.relabel σ).toFeedLattice.doubleBasis.equiv j.toFeedLattice.doubleBasis
    (Equiv.sumCongr σ.symm σ.symm)) 1 (by norm_num) fun x => by
      rw [Module.Basis.equiv_apply, one_smul]
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl

/-- The feed on one vertex with `ε = 0`, `d = 1`. -/
def feedOne : Feed Unit where
  ε := 0
  d := fun _ => 1
  d_pos _ := one_pos
  skew _ _ := by norm_num

/-- A monomial map along a map of lattices onto the second lattice is onto. -/
theorem map_surjective {R E E' : Type} [CommRing R] [AddCommGroup E] [AddCommGroup E'] {ω ω' : Rˣ}
    {B : LinearMap.BilinForm ℤ E} {B' : LinearMap.BilinForm ℤ E'} (f : E →+ E')
    (hf : ∀ a b, ω' ^ B' (f a) (f b) = ω ^ B a b) (hs : Function.Surjective f) :
    Function.Surjective (QuantumTorus.map f hf) := by
  have h : LinearMap.range (QuantumTorus.map f hf).toLinearMap = ⊤ := by
    rw [eq_top_iff, ← (QuantumTorus.basis ω' B').span_eq, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨QuantumTorus.monomial R ω B a, by rw [basis_eq]; exact map_monomial f hf a⟩
  exact LinearMap.range_eq_top.1 h

/-- The skew fields of fractions of the quantum doubles of the feeds on one vertex at `q = i`, with
the quantum mutations and the relabellings. -/
def doubleSystemI : FeedFracSystem ℂ Unit fun j => j.doubleQuantumTorus ℂ tI where
  frac := dFracI
  mutMap j k := (dMutI j k).toAlgHom
  relMap := dRelI

/-- A lattice isomorphism carries the quantum torus onto the quantum torus. -/
theorem range_dMapI {j j' : Feed Unit}
    (f : j'.toFeedLattice.DoubleLattice ≃ₗ[ℤ] j.toFeedLattice.DoubleLattice) (s : ℤ)
    (hs : s * s = 1)
    (hf : ∀ x, f (j'.toFeedLattice.doubleBasis x) = s • j.toFeedLattice.doubleBasis x) :
    ((dMapI f s hs hf).comp (dFracI j').ι).range = (dFracI j).ι.range := by
  have h : ∀ a b, tI ^ j.doubleQuantumForm (f.toLinearMap.toAddMonoidHom a)
      (f.toLinearMap.toAddMonoidHom b) = tI ^ j'.doubleQuantumForm a b := fun a b =>
    congrArg (tI ^ ·) (dForm_compat f.toLinearMap s hs hf a b)
  have h1 : ∀ z, dMapI f s hs hf ((dFracI j').ι z) =
      (dFracI j).ι (QuantumTorus.map f.toLinearMap.toAddMonoidHom h z) := fun z =>
    fracAlgHom_ι _ _ (map_injective _ _ f.injective) z
  refine SetLike.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, (h1 z).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := map_surjective f.toLinearMap.toAddMonoidHom h f.surjective z
    exact ⟨w, h1 w⟩

/-- The algebra `L_q` of the double of a feed on one vertex at `q = i`: the mutation only inverts
the two coordinates, so every element of the quantum torus is Laurent in each chart. In it
`X B = - B X`, so this is an algebra that is not commutative. -/
theorem regularFunctions_doubleSystemI (j : Feed Unit) :
    doubleSystemI.regularFunctions j = (dFracI j).ι.range := by
  refine ComplementaryLemmas.RegularFunctionsSanity.regularFunctions_eq_range doubleSystemI
    (fun {l m} e => ?_) j
  cases e with
  | mutate k =>
    exact range_dMapI (l.basisChangeD k) (-1) (by norm_num) (basisChangeD_basis_unit l k)
  | relabel σ =>
    exact range_dMapI _ 1 (by norm_num) fun x => by
      rw [Module.Basis.equiv_apply, one_smul]
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl

end ClusterAlgebra.QuantumEnsemblePositiveSanity
