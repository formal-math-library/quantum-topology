import Canon.Other.Proofs.Lemmas.KnotPolynomial.HExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.SplitDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.AlternatingSum

/-!
# The first Ohtsuki coefficient of an algebraically split link

For a framed link with linking matrix diagonal with entries `±1` only the indices `0` and `1` of
the cyclotomic expansion reach the first order at `q = 1`, and the coefficient at such an index is
the alternating sum of the values in colour two over a sublink. So four times the coefficient of
`q - 1` of the element of the Habiro ring of the link is a signed sum of coefficients of
`Canon.LinkDiagram.altTwo`.

## Main results

* `Canon.LinkDiagram.RepresentsFramed.exists_habiroRing_coeff_one`
-/

noncomputable section

open Finset LaurentPolynomial Canon.KnotPolynomial

namespace Canon

/-- Taking off `b` for the elements left out inverts the sum over subsets with `b` for them. -/
theorem sum_powerset_neg_pow_mul_sum_powerset {ι R : Type*} [DecidableEq ι] [CommRing R] (b : R)
    (S : Finset ι) (F : Finset ι → R) :
    ∑ U ∈ S.powerset, (-b) ^ #(S \ U) * ∑ W ∈ U.powerset, F W * b ^ #(U \ W) = F S := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_powerset_insert ha, ← sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun U hU => ?_) (ih fun W => F (insert a W))
    have haU : a ∉ U := fun h => ha (mem_powerset.1 hU h)
    have h₁ : insert a S \ insert a U = S \ U := by
      ext i; simp only [mem_sdiff, mem_insert]; grind
    have h₂ : ∑ W ∈ U.powerset, F W * b ^ #(insert a U \ W) =
        b * ∑ W ∈ U.powerset, F W * b ^ #(U \ W) := by
      rw [mul_sum]
      refine sum_congr rfl fun W hW => ?_
      rw [insert_sdiff_of_notMem _ fun h => haU (mem_powerset.1 hW h),
        card_insert_of_notMem fun h => haU (mem_sdiff.1 h).1, pow_succ]
      ring
    have h₃ : ∑ W ∈ U.powerset, F (insert a W) * b ^ #(insert a U \ insert a W) =
        ∑ W ∈ U.powerset, F (insert a W) * b ^ #(U \ W) := by
      refine sum_congr rfl fun W hW => ?_
      congr 3
      ext i
      have := mem_powerset.1 hW
      simp only [mem_sdiff, mem_insert]
      grind
    rw [insert_sdiff_of_notMem _ haU, card_insert_of_notMem fun h => ha (mem_sdiff.1 h).1, h₁,
      sum_powerset_insert haU, h₂, h₃, pow_succ]
    ring

namespace HabiroRing

/-- The expansion at `q = 1` of a convergent series up to degree `k` comes from the terms up to
index `k`. -/
theorem coeff_taylorOne_series_eq_sum (a : ℕ → HabiroRing ℤ) (k : ℕ) :
    PowerSeries.coeff k (taylorOne (series a)) = PowerSeries.coeff k (taylorOne
      (∑ i ∈ range (k + 1), a i * ofPolynomial (qPochhammer Polynomial.X i))) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (proj (k + 1) (series a))
  rw [coeff_taylorOne _ k.lt_succ_self hp.symm, coeff_taylorOne _ k.lt_succ_self (p := p)]
  rw [hp, proj_series, map_sum]
  simp only [map_mul, proj_ofPolynomial]

theorem mapLaurent_T_one : mapLaurent (T 1) = q ℤ := by
  simp [mapLaurent]

theorem taylorOne_q_eq : taylorOne (q ℤ) = (1 + PowerSeries.X : PowerSeries ℤ) := by
  ext k
  rw [q, coeff_taylorOne _ k.lt_succ_self (p := Polynomial.X) (proj_ofPolynomial _ _),
    Polynomial.taylor_X, ← Polynomial.coeff_coe, Polynomial.coe_add, Polynomial.coe_X,
    Polynomial.coe_C, map_one, add_comm]

/-- To first order the expansion at `q = 1` of a Laurent polynomial in `q` is its expansion at
`q = exp (c h)`, with `c (q - 1)` for `h`. -/
theorem coeff_taylorOne_mapLaurent (c : ℚ) (g : ℤ[T;T⁻¹]) :
    PowerSeries.coeff 0 (expSubst c g) = (PowerSeries.coeff 0 (taylorOne (mapLaurent g)) : ℤ) ∧
      PowerSeries.coeff 1 (expSubst c g) =
        c * (PowerSeries.coeff 1 (taylorOne (mapLaurent g)) : ℤ) := by
  have hT : ∀ n : ℤ, PowerSeries.coeff 0 (taylorOne (mapLaurent (T n))) = 1 ∧
      PowerSeries.coeff 1 (taylorOne (mapLaurent (T n))) = n := by
    have h : ∀ n : ℤ,
        PowerSeries.coeff 0 (taylorOne (mapLaurent (T (n + 1)))) =
          PowerSeries.coeff 0 (taylorOne (mapLaurent (T n))) ∧
        PowerSeries.coeff 1 (taylorOne (mapLaurent (T (n + 1)))) =
          PowerSeries.coeff 1 (taylorOne (mapLaurent (T n))) +
            PowerSeries.coeff 0 (taylorOne (mapLaurent (T n))) := fun n => by
      rw [T_add, map_mul, map_mul, mapLaurent_T_one, taylorOne_q_eq, PowerSeries.coeff_one_mul]
      simp [PowerSeries.coeff_one]
    intro n
    induction n using Int.induction_on with
    | zero => simp [PowerSeries.coeff_one]
    | succ n ih =>
      obtain ⟨e₀, e₁⟩ := h n
      omega
    | pred n ih =>
      obtain ⟨e₀, e₁⟩ := h (-(n : ℤ) - 1)
      rw [sub_add_cancel] at e₀ e₁
      omega
  induction g using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, hf, hg, Int.cast_add]
    exact ⟨trivial, (mul_add _ _ _).symm⟩
  | C_mul_T n a =>
    simp only [eq_intCast, map_mul, map_intCast, expSubst_T]
    have hc : ∀ k : ℕ, ∀ f : PowerSeries ℤ,
        PowerSeries.coeff k ((a : PowerSeries ℤ) * f) = a * PowerSeries.coeff k f := fun k f => by
      rw [← map_intCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C_mul, Int.cast_id]
    have hc' : ∀ k : ℕ, ∀ f : PowerSeries ℚ,
        PowerSeries.coeff k ((a : PowerSeries ℚ) * f) = a * PowerSeries.coeff k f := fun k f => by
      rw [← map_intCast (PowerSeries.C (R := ℚ)), PowerSeries.coeff_C_mul]
    simp only [hc, hc', hT, coeff_expUnit]
    push_cast
    constructor
    · simp
    · simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      ring

end HabiroRing

namespace LinkDiagram

variable {D : LinkDiagram} {u : D.Component → ℤˣ}

/-- Functions to `{0, 1}` are indicators of sets. -/
theorem sum_piFinset_range_two {M : Type*} [AddCommMonoid M] (F : (D.Component → ℕ) → M) :
    ∑ p ∈ Fintype.piFinset (fun _ : D.Component => range 2), F p =
      ∑ W ∈ (univ : Finset D.Component).powerset, F fun i => if i ∈ W then 1 else 0 := by
  classical
  have h : ∀ p ∈ Fintype.piFinset (fun _ : D.Component => range 2),
      (fun i => if i ∈ univ.filter (fun j => p j = 1) then 1 else 0) = p := fun p hp =>
    funext fun i => by
      have := mem_range.1 (Fintype.mem_piFinset.1 hp i)
      simp only [mem_filter, mem_univ, true_and]
      split_ifs <;> omega
  refine sum_nbij' (fun p => univ.filter fun i => p i = 1)
    (fun W i => if i ∈ W then 1 else 0) (fun p _ => mem_powerset.2 (subset_univ _))
    (fun W _ => Fintype.mem_piFinset.2 fun i => mem_range.2 (by split_ifs <;> omega)) h
    (fun W _ => by ext i; simp) fun p hp => by rw [h p hp]

/-- `A ↦ exp h` after `v ↦ A²` is `v ↦ exp (2 h)`. -/
theorem expSubst_quantumSquare (a : ℚ) (p : ℤ[T;T⁻¹]) :
    expSubst a (quantumSquare p) = expSubst (a * 2) p := by
  have := expSubst_comp_eq quantumSquare 2 (fun m => by
    rw [quantumSquare, eval₂_T, T_unit_zpow, mul_comm]) a p
  simpa using this

/-- A coefficient of the cyclotomic expansion at indices `0` and `1` times a power of `v - v⁻¹`
is the alternating sum over the sublink of the indices `1`. -/
theorem altTwo_eq_expSubst (hu : D.doubledLinkingMatrix = Matrix.diagonal fun i => 2 * (u i : ℤ))
    {c : (D.Component → ℕ) → ℤ[T;T⁻¹]} (hc : D.HasCyclotomicExpansion u 2 c)
    (S : Finset D.Component) :
    D.altTwo S = expSubst 2 (c (fun i => if i ∈ S then 1 else 0) *
      qBrace (isUnit_T (R := ℤ) 1).unit 1 ^ S.card) := by
  classical
  set v := (isUnit_T (R := ℤ) 1).unit
  set ind : Finset D.Component → D.Component → ℕ := fun W i => if i ∈ W then 1 else 0
  have hs : ∀ i, D.selfWrithe i = u i := fun i => by
    have := (D.doubledLinkingMatrix_self i).symm.trans (congrFun₂ hu i i)
    rw [Matrix.diagonal_apply_eq] at this
    omega
  have hb11 : cyclotomicBasis v 1 1 = qBrace v 1 := by
    simp [cyclotomicBasis_self, qBraceProd]
  have hb2 : quantumSquare (qSymmPow v 1) = bracketQInt 2 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, bracketQInt, qInt_natCast]
    simp only [qSymmPow, v, qNat, quantumSquare, T_unit_zpow, map_add, eval₂_T, sum_range_succ,
      sum_range_zero, zero_add]
    norm_num
  have hexp : ∀ U : Finset D.Component,
      (T (-3 * ∑ i ∈ U, D.selfWrithe i) * D.framedColoredJones fun i => if i ∈ U then 2 else 1) =
        ∑ W ∈ U.powerset, quantumSquare (c (ind W) * qBrace v 1 ^ W.card) *
          bracketQInt 2 ^ #(U \ W) := by
    intro U
    have hn : (fun i => if i ∈ U then (2 : ℕ) else 1) = fun i => ind U i + 1 := funext fun i => by
      by_cases h : i ∈ U <;> simp [ind, h]
    rw [hn, hc (ind U) fun i => by by_cases h : i ∈ U <;> simp [ind, h], ← mul_assoc, ← T_add]
    have hexp0 : -3 * ∑ i ∈ U, D.selfWrithe i +
        ∑ i, (u i : ℤ) * ((ind U i : ℤ) * ((ind U i : ℤ) + 2)) = 0 := by
      rw [← sum_subset (subset_univ U) fun i _ hi => by simp [ind, hi], mul_sum, ← sum_add_distrib]
      exact sum_eq_zero fun i hi => by simp [ind, hi, hs]; ring
    rw [hexp0, T_zero, one_mul, map_sum]
    rw [sum_piFinset_range_two, ← sum_subset (powerset_mono.2 (subset_univ U))
      fun W _ hW => ?_]
    · refine sum_congr rfl fun W hW => ?_
      rw [← hb2, ← map_pow quantumSquare, ← map_mul, mul_assoc]
      congr 2
      rw [mem_powerset] at hW
      rw [← prod_subset (subset_univ U) fun i _ hi => by
          simp only [ind, if_neg hi, if_neg fun h => hi (hW h), cyclotomicBasis_zero_zero],
        ← prod_sdiff hW, prod_eq_pow_card (b := qSymmPow v 1), prod_eq_pow_card (b := qBrace v 1),
        mul_comm]
      · exact fun i hi => by simp only [ind, if_pos (hW hi), if_pos hi, ← hb11]; rfl
      · exact fun i hi => by
          simp only [ind, if_pos (mem_sdiff.1 hi).1, if_neg (mem_sdiff.1 hi).2,
              cyclotomicBasis_zero_one]; rfl
    · obtain ⟨i, hiW, hiU⟩ := not_subset.1 fun h => hW (mem_powerset.2 h)
      rw [prod_eq_zero (mem_univ i)
        (by simp only [ind, if_pos hiW, if_neg hiU]; exact cyclotomicBasis_eq_zero_of_lt _ one_pos),
            mul_zero,
        map_zero]
  rw [altTwo, sum_congr rfl fun U _ => by rw [hexp U],
    sum_powerset_neg_pow_mul_sum_powerset, expSubst_quantumSquare, one_mul]

/-- A coefficient at indices `0` and `1` of the twisted expansion to first order. -/
theorem coeff_one_expSubst_twist
    (hu : D.doubledLinkingMatrix = Matrix.diagonal fun i => 2 * (u i : ℤ))
    {c : (D.Component → ℕ) → ℤ[T;T⁻¹]} (hc : D.HasCyclotomicExpansion u 2 c)
    (hdiv : ∀ p i, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p i + 1 : ℕ) (p i) *
      qNat (isUnit_T (R := ℤ) 1).unit (p i + 1) ∣ c p)
    (S : Finset D.Component) :
    PowerSeries.coeff 1 (expSubst 2 (c (fun i => if i ∈ S then 1 else 0) *
        ∏ i, twistCoefficient (u i) (if i ∈ S then 1 else 0))) =
      (∏ i ∈ S, -(u i : ℚ)) * PowerSeries.coeff (S.card + 1) (D.altTwo S) / 4 ^ S.card := by
  classical
  set p : D.Component → ℕ := fun i => if i ∈ S then 1 else 0
  set γ := expSubst 2 (c p)
  set e := expSubst 2 (qBrace (isUnit_T (R := ℤ) 1).unit 1)
  have he : e = (expUnit 2 : PowerSeries ℚ) - (expUnit (-2) : PowerSeries ℚ) := by
    simp only [e, qBrace, T_unit_zpow, map_sub, expSubst_T]
    norm_num
  obtain ⟨w, hw⟩ : PowerSeries.X ∣ e := PowerSeries.X_dvd_iff.2 (by simp [he])
  have hw₀ : PowerSeries.coeff 0 w = 4 := by
    have := congrArg (PowerSeries.coeff 1) hw
    rw [PowerSeries.coeff_succ_X_mul, he, map_sub, coeff_expUnit, coeff_expUnit] at this
    rw [← this]
    norm_num
  have hw₁ : PowerSeries.coeff 1 w = 0 := by
    have := congrArg (PowerSeries.coeff 2) hw
    rw [PowerSeries.coeff_succ_X_mul, he, map_sub, coeff_expUnit, coeff_expUnit] at this
    rw [← this]
    norm_num
  have hγ₀ : S.Nonempty → PowerSeries.coeff 0 γ = 0 := by
    rintro ⟨i, hi⟩
    obtain ⟨d, hd⟩ := hdiv p i
    simp only [γ, hd, p, if_pos hi, qBraceProd, prod_range_one, map_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [qBrace, T_unit_zpow, map_sub, expSubst_T, constantCoeff_expUnit, sub_self,
      zero_mul]
  have hwS : ∀ n : ℕ, PowerSeries.coeff 0 (w ^ n) = 4 ^ n ∧
      PowerSeries.coeff 1 (w ^ n) = 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, ih, hw₀, hw₁, pow_succ] at *
  have halt : PowerSeries.coeff (S.card + 1) (D.altTwo S) =
      PowerSeries.coeff 1 γ * 4 ^ S.card := by
    rw [altTwo_eq_expSubst hu hc, map_mul, map_pow, show expSubst 2 _ ^ S.card =
        (PowerSeries.X * w) ^ S.card by
        rw [← hw], mul_pow, mul_left_comm, add_comm, PowerSeries.coeff_X_pow_mul]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, hwS, γ, p]
  have htw : expSubst 2 (∏ i, twistCoefficient (u i) (p i)) =
      (PowerSeries.C (∏ i ∈ S, -(u i : ℚ))) *
        ∏ i ∈ S, (expUnit (-4 * (u i : ℚ)) : PowerSeries ℚ) := by
    rw [map_prod, map_prod, ← prod_mul_distrib, ← prod_subset (subset_univ S) fun i _ hi => by
      simp [p, hi, twistCoefficient, twistExponent]]
    refine prod_congr rfl fun i hi => ?_
    simp only [p, if_pos hi, twistCoefficient, pow_one, map_mul, expSubst_T]
    congr 1
    · simp
    · congr 1
      simp [twistExponent]
      ring_nf
  rw [map_mul, htw, halt, mul_left_comm, PowerSeries.coeff_C_mul, mul_div_assoc,
    mul_div_cancel_right₀ _ (by positivity)]
  congr 1
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [γ]
  · simp [hγ₀ hS, map_prod, γ]

/-- To first order a series read off from coefficients indexed by tuples comes from the indices
with entries at most one. -/
theorem coeff_one_taylorOne_series (g : (D.Component → ℕ) → ℤ[T;T⁻¹]) :
    PowerSeries.coeff 1 (HabiroRing.taylorOne (HabiroRing.series fun m =>
      ∑ p ∈ (Fintype.piFinset fun _ : D.Component => range (m + 1)).filter
        (fun p => univ.sup p = m), HabiroRing.mapLaurent (g p))) =
      PowerSeries.coeff 1 (HabiroRing.taylorOne (HabiroRing.mapLaurent
        (∑ p ∈ Fintype.piFinset (fun _ : D.Component => range 2),
          g p * qPochhammer (T 1) (univ.sup p)))) := by
  classical
  have hpoly : ∀ m, HabiroRing.ofPolynomial (qPochhammer (Polynomial.X : Polynomial ℤ) m) =
      HabiroRing.mapLaurent (qPochhammer (T 1) m) := fun m => by
    rw [map_qPochhammer, map_qPochhammer, HabiroRing.mapLaurent_T_one]
    rfl
  rw [HabiroRing.coeff_taylorOne_series_eq_sum]
  congr 2
  rw [map_sum, ← sum_fiberwise_of_maps_to (g := fun p => univ.sup p) (t := range 2) fun p hp =>
    mem_range.2 ((Finset.sup_lt_iff (show (⊥ : ℕ) < 2 from two_pos)).2
      fun i _ => mem_range.1 (Fintype.mem_piFinset.1 hp i))]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_mul]
  refine sum_congr ?_ fun p hp => ?_
  · ext p
    simp only [mem_filter, Fintype.mem_piFinset, mem_range]
    refine and_congr_left fun hp => ⟨fun _ i => ?_, fun _ i => ?_⟩ <;>
      · have := Finset.le_sup (f := p) (mem_univ i)
        have := mem_range.1 hm
        omega
  · rw [(mem_filter.1 hp).2, map_mul, hpoly]

/-- For a diagram of a framed link whose doubled linking matrix is diagonal with entries `±2`, four
times the coefficient of `q - 1` of the element of the Habiro ring of the values of the link is the
signed sum of the coefficients of order `|S| + 1` of the alternating sums over the sublinks. -/
theorem RepresentsFramed.exists_habiroRing_coeff_one {L : SpatialFramedLink}
    (hD : D.RepresentsFramed L)
    (hu : D.doubledLinkingMatrix = Matrix.diagonal fun i => 2 * (u i : ℤ)) :
    ∃ J : HabiroRing ℤ,
      (∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
        ∀ (h : IsOfFinOrder ((z : ℂ) ^ 4)) (x : ℂ),
          L.IsWRTValue r z x ↔ x = HabiroRing.eval ((z : ℂ) ^ 4) h J) ∧
      4 * ((PowerSeries.coeff 1 (HabiroRing.taylorOne J) : ℤ) : ℚ) = ∑ S : Finset D.Component,
        (∏ i ∈ S, -(u i : ℚ)) * PowerSeries.coeff (S.card + 1) (D.altTwo S) / 4 ^ S.card := by
  classical
  obtain ⟨κ, hκ⟩ := hD.exists_componentEquiv
  have hw : L.linkingMatrix = Matrix.diagonal fun i => (u (κ.symm i) : ℤ) :=
    Matrix.ext fun i j => by
      have := hκ (κ.symm i) (κ.symm j)
      rw [hu, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      rcases eq_or_ne i j with rfl | h
      · rw [Matrix.diagonal_apply_eq] at this ⊢
        omega
      · rw [Matrix.diagonal_apply_ne _ (κ.symm.injective.ne h)] at this
        rw [Matrix.diagonal_apply_ne _ h]
        omega
  obtain ⟨c, hc, hdiv, hpar⟩ := L.exists_cyclotomicExpansion_of_diagonal _ hw hD hu
  obtain ⟨g, hg, hJ⟩ := exists_habiroRing_series hu hc hdiv hpar
  refine ⟨_, fun r z hr hz h x => (hD.isWRTValue_iff r z x).trans (by rw [hJ r z hr hz h]), ?_⟩
  have h4 : ∀ f, expSubst 4 f = expSubst 2 (quantumSquare f) := fun f => by
    rw [expSubst_quantumSquare]
    norm_num
  rw [coeff_one_taylorOne_series, ← (HabiroRing.coeff_taylorOne_mapLaurent 4 _).2, h4, map_sum,
    map_sum, map_sum, sum_piFinset_range_two, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [hg]
  exact coeff_one_expSubst_twist hu (hc 2) hdiv S

end LinkDiagram

end Canon

end
