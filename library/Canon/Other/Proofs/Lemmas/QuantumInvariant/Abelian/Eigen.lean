import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Closure
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ParallelWeights
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TypicalLinkWitness
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SignTwist

/-!
# A two-dimensional component threaded with the Chebyshev polynomial, on framed links

For odd `r` and `ω = i ^ r`, the values of the links with parallels of a component of the
two-dimensional colour, combined by the coefficients of `C r`, give the value of the link without
the component times minus the sum of the product of the meridian values by linking numbers and its
inverse, when some component has a typical colour.

## Main definitions

* `Canon.UnrolledWeightModule.meridianValue`

## Main results

* `Canon.UnrolledWeightModule.eventually_linkValue_chebyshev_eigen`
-/

noncomputable section

open CategoryTheory MonoidalCategory Polynomial Filter
open scoped Topology

namespace Canon.UnrolledWeightModule

open SlicedTangle BraidWord BraidGroup RenormalizedInvariant UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {ι : Type} (α : ι → ℂ)

/-- The degrees of the colours. -/
def abelianDegree : ι ⊕ Unit → ℂ := Sum.elim α fun _ => 1

/-- The value at a meridian of a component of typical colour `V_α` is `exp (π i α)`; components of
the two-dimensional colour are not seen. -/
def meridianValue : ι ⊕ Unit → ℂ :=
  Sum.elim (fun a => Complex.exp (Real.pi * Complex.I * α a)) fun _ => 1

theorem weightDegree_doublet :
    weightDegree (QuotientAddGroup.mk (1 : ℂ)) (doublet r) := by
  refine weightDegree_of_iSup (eq_top_iff.2 fun x _ => ?_)
  have H : ∀ (q : Submodule ℂ (Fin 2 → ℂ)), (∀ i, Pi.single i 1 ∈ q) →
      ∀ v : Fin 2 → ℂ, v ∈ q := fun q hq v => by
    rw [← (Pi.basisFun ℂ (Fin 2)).sum_repr v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (by simpa using hq i)
  refine H _ (fun i => le_iSup₂ (f := fun μ
      (_ : (QuotientAddGroup.mk μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = QuotientAddGroup.mk 1) =>
    weightSpace (doublet r).obj μ) (doubletWeight i) ?_ (single_mem_weightSpace_doublet i)) x
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ?_)
  fin_cases i
  · exact ⟨0, by simp [doubletWeight]⟩
  · exact ⟨1, by simp [doubletWeight]; norm_num⟩

/-- For odd `r` the colours have these degrees. -/
theorem weightDegree_abelianColour (hodd : Odd r) : ∀ k : ι ⊕ Unit,
    weightDegree (QuotientAddGroup.mk (abelianDegree α k)) (abelianColour r α k)
  | .inl a => by
    refine weightDegree_highestWeightModule (QuotientAddGroup.eq.2
      (AddSubgroup.mem_zmultiples_iff.2 ?_))
    obtain ⟨m, hm⟩ := hodd
    exact ⟨-m, by simp [hwWeight, abelianDegree, hm]; ring⟩
  | .inr _ => weightDegree_doublet

omit [r.AtLeastTwo] in
theorem zpow_finsetSum {M κ : Type*} [CommGroupWithZero M] {x : M} (hx : x ≠ 0) (s : Finset κ)
    (k : κ → ℤ) : x ^ ∑ i ∈ s, k i = ∏ i ∈ s, x ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]

variable {α} [DecidableEq ι] {ω : ℂˣ} {F : SpatialFramedLink}
  (χ : Fin F.numComponents → ι ⊕ Unit) {K : Fin F.numComponents}

omit [r.AtLeastTwo] in
/-- The parallels add their number to the count of the others. -/
theorem doubletCount_eq (hK : χ K = Sum.inr ()) (j : ℕ) (i : Fin F.numComponents) :
    doubletCount χ K j i = (if i = K then j else 0) + doubletCount χ K 0 i := by
  by_cases hi : i = K
  · subst hi
    simp [doubletCount, parallelCount, hK]
  · simp [doubletCount, parallelCount, hi]

/-- The product of the powers of the colours by linking numbers is that of the meridian values
times the parity of the linking with the two-dimensional components. -/
theorem prod_qPow_abelianDegree :
    ∏ i ∈ Finset.univ.erase K, qPow r (r * abelianDegree α (χ i)) ^ F.linkingMatrix i K =
      (∏ i ∈ Finset.univ.erase K, meridianValue α (χ i) ^ F.linkingMatrix i K) *
        (-1 : ℂ) ^ ∑ i, F.linkingMatrix i K * (doubletCount χ K 0 i : ℤ) := by
  rw [zpow_finsetSum (by norm_num), ← Finset.prod_erase (s := Finset.univ) (a := K)
    (f := fun i => (-1 : ℂ) ^ (F.linkingMatrix i K * (doubletCount χ K 0 i : ℤ)))
    (by simp [doubletCount, parallelCount]), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hq : ∀ x : ℂ, qPow r (r * x) = Complex.exp (Real.pi * Complex.I * x) := fun x => by
    have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
    unfold qPow
    congr 1
    field_simp
  rcases hc : χ i with a | u
  · simp [hq, hc, doubletCount, abelianDegree, meridianValue]
  · have hq1 := hq 1
    rw [mul_one, mul_one, Complex.exp_pi_mul_I] at hq1
    simp [hq1, hc, doubletCount, parallelCount, (Finset.mem_erase.1 hi).1, abelianDegree,
      meridianValue]

/-- **A component threaded with `C r` is deleted with the meridian values.** For small `ε` the
values of the links in which a component `K` of the two-dimensional colour is replaced by `j`
parallels along its framing, combined by the coefficients of `C r`, are minus the sum of the
product of the meridian values by linking numbers and its inverse times the value of the link
without `K`. -/
theorem eventually_linkValue_chebyshev_eigen (hodd : Odd r) (hω : (ω : ℂ) = Complex.I ^ r)
    (hK : χ K = Sum.inr ()) {i₀ : Fin F.numComponents} {a : ι} (hi₀ : χ i₀ = Sum.inl a)
    (hα : α a ∈ typicalParameters r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v : ℕ → ℂ,
      (∀ j ∈ Finset.range ((Chebyshev.C ℂ (r : ℤ)).natDegree + 1),
        ∃ (G : SpatialFramedLink) (e : (Σ i, Fin (parallelCount K j i)) ≃ Fin G.numComponents),
          (∀ p, G.curve (e p) = parallelCurve F.curve F.framing ε p) ∧
          (∀ p, G.framing (e p) = F.framing p.1) ∧
          v j = linkValue r α ω G (fun b => χ (e.symm b).1)) →
        ∑ j ∈ Finset.range ((Chebyshev.C ℂ (r : ℤ)).natDegree + 1),
            (Chebyshev.C ℂ (r : ℤ)).coeff j * v j =
          -((∏ i ∈ Finset.univ.erase K, meridianValue α (χ i) ^ F.linkingMatrix i K) +
              (∏ i ∈ Finset.univ.erase K, meridianValue α (χ i) ^ F.linkingMatrix i K)⁻¹) *
            v 0 := by
  classical
  obtain ⟨n, β, f, h⟩ := BraidGroup.exists_isLabelledClosure F
  rcases n with _ | n
  · exact (h.surjective K).choose.elim0
  obtain ⟨w, rfl, hw⟩ := h.exists_blockCable
  have hne : i₀ ≠ K := fun he => Sum.inl_ne_inr (hi₀.symm.trans ((congrArg χ he).trans hK))
  obtain ⟨p₀, hp₀⟩ := h.surjective i₀
  obtain ⟨w', f', h', hlast, hiso⟩ := h.isConjugateLabelling.exists_last (n - p₀) p₀
    (by have := p₀.isLt; omega) w f
  rw [hp₀] at hlast
  have hw' : topColours ((componentLabel K ∘ f') ∘ Fin.rev)
      (w'.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
        (componentLabel K ∘ f') ∘ Fin.rev := by
    rw [Function.comp_assoc, BraidWord.topColours_comp, h'.topColours_rev]
  obtain ⟨L, -, hL⟩ := exists_framedWeight_blockClosure χ K hK (skeinWeight r α ω) w' f'
  let T : ℕ → ℂ := fun j =>
    closedTrace (withColour (abelianColour r α ∘ χ) (doubletPower r j)) _ _ hw'
  let cls : ℕ → ℤ := fun j =>
    crossingLabelSum (fun a b => (doubletCount χ K j a : ℤ) * doubletCount χ K j b) w' f'
  have hω2 : (ω : ℂ) ^ 2 = -1 := by
    rw [hω, ← pow_mul, mul_comm, pow_mul, Complex.I_sq, hodd.neg_one_pow]
  filter_upwards [((Finset.range ((Chebyshev.C ℂ (r : ℤ)).natDegree + 1)).eventually_all).2
    fun j _ => hw (parallelCount K j)] with ε hε v hv
  have hval : ∀ j ∈ Finset.range ((Chebyshev.C ℂ (r : ℤ)).natDegree + 1),
      v j =
        modifiedDim r (α a) / r * T j *
          ((L * (-1) ^ (∑ p, doubletCount χ K j (f' p)) * ω ^ cls j : ℂˣ) : ℂ) := by
    intro j hj
    obtain ⟨G, e, hGc, hGf, hG⟩ := hv j hj
    obtain ⟨M, hM⟩ := hε j hj G e hGc hGf
    rw [hG, linkValue_eq_blockClosure (w := w) χ K ⟨p₀, hp₀ ▸ hne⟩ j e ⟨M, hM⟩,
      wordValue_congr (hiso (parallelEnds χ K j))]
    have hS : selfWeight (framingUnit r ω) (blockClosure (parallelEnds χ K j) (f ∘ Fin.rev)
        (w.map (Prod.map Fin.rev _root_.id))) =
        selfWeight (framingUnit r ω) (blockClosure (parallelEnds χ K j) (f' ∘ Fin.rev)
          (w'.map (Prod.map Fin.rev _root_.id))) := by
      rw [selfWeight_blockClosure χ K hK _ (fun _ => rfl), selfWeight_blockClosure χ K hK _
        (fun _ => rfl)]
      refine congrArg _ ((h.isConjugateLabelling.crossingLabelSum_eq
        (G := fun a b => (doubletCount χ K j a : ℤ) * doubletCount χ K j b)
        (fun a b => mul_comm _ _) _root_.id).trans (h'.crossingLabelSum_eq
          (G := fun a b => (doubletCount χ K j a : ℤ) * doubletCount χ K j b)
          (fun a b => mul_comm _ _) _root_.id).symm)
    rw [hS]
    have hhead : parallelBlock χ K j ((f' ∘ Fin.rev) 0) = [Sum.inl a] := by
      simp [parallelBlock, parallelCount, hlast, hne, hi₀]
    obtain ⟨m, hm⟩ : ∃ m, ((List.ofFn (f' ∘ Fin.rev)).flatMap (parallelBlock χ K j)).length =
        m + 1 := by
      rw [List.ofFn_succ, List.flatMap_cons, hhead]
      exact ⟨_, rfl⟩
    obtain ⟨v₂, c₂, hc₂, hflat, hword, hslices⟩ := exists_closeUp_eq_blockClosure
      (parallelBlock χ K j) (f' ∘ Fin.rev) _ h'.topColours_rev hm
    have hc₀ : id (c₂ 0) = Sum.inl a := by
      have h2 := hflat
      rw [List.ofFn_succ, List.ofFn_succ (f := f' ∘ Fin.rev), List.flatMap_cons, hhead,
        List.singleton_append, List.cons.injEq] at h2
      exact h2.1
    have hx := isLevelValue_colourStrands_closedTrace (r := r) α (_root_.id : ι ⊕ Unit → ι ⊕ Unit)
      hc₂ hc₂ hc₀ hα
    have hword' := wordValue_mul_selfWeight (ω := ω)
      (closeUp (cutClosure (Coupon := NoCoupon (ι ⊕ Unit)) c₂ v₂ hc₂)).isPath hx
    rw [hslices] at hword'
    refine hword'.trans ?_
    refine congrArg₂ (fun x (u : ℂˣ) => x * (u : ℂ)) (congrArg (fun y => modifiedDim r
        (α a) / r * y) ?_) ?_
    · exact closedTrace_blockCable h' (abelianColour r α) χ K (by simp [hK, abelianColour])
        (hlast ▸ hne) j v₂ c₂ hflat hword hc₂ hw'
    · refine (hL j).trans ?_
      rw [skeinWeight_inr hω2, neg_neg]
  have hsum : ∀ j, ∑ p, doubletCount χ K j (f' p) =
      j * (Finset.univ.filter fun p => f' p = K).card + ∑ p, doubletCount χ K 0
          (f' p) := fun j => by
    simp only [doubletCount_eq χ hK j, Finset.sum_add_distrib]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, add_zero, mul_comm]
  set lk := F.linkingMatrix with hlk
  set ℓ : ℤ := ∑ i, lk i K * (doubletCount χ K 0 i : ℤ) with hℓ
  have hsymm : ∀ a b, lk a b = lk b a := fun a b =>
    ((SpatialFramedLink.isSymm_linkingMatrix F).apply a b).symm
  have hcls : ∀ j, cls j = (j : ℤ) * j * lk K K + 2 * j * ℓ + cls 0 := fun j => by
    have hform : ∀ j, cls j = ∑ a, ∑ b,
        lk a b * ((doubletCount χ K j a : ℤ) * doubletCount χ K j b) := fun j => by
      refine (h'.crossingLabelSum_eq
        (G := fun a b => (doubletCount χ K j a : ℤ) * doubletCount χ K j b)
        (fun a b => mul_comm _ _) _root_.id).trans ?_
      simp [hlk]
    have hsplit : ∀ a b, lk a b * ((doubletCount χ K j a : ℤ) * doubletCount χ K j b) =
        (if a = K then if b = K then (j : ℤ) * j * lk K K else 0 else 0) +
          (if a = K then (j : ℤ) * (lk b K * doubletCount χ K 0 b) else 0) +
          (if b = K then (j : ℤ) * (lk a K * doubletCount χ K 0 a) else 0) +
          lk a b * ((doubletCount χ K 0 a : ℤ) * doubletCount χ K 0 b) := fun a b => by
      rw [doubletCount_eq χ hK j a, doubletCount_eq χ hK j b]
      split_ifs with ha hb hb
      · subst ha hb
        push_cast
        ring
      · subst ha
        rw [hsymm a b]
        push_cast
        ring
      · subst hb
        push_cast
        ring
      · push_cast
        ring
    rw [hform, hform 0]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.mem_univ, if_true, ← Finset.mul_sum, hℓ]
    ring
  set C : ℂ := modifiedDim r (α a) / r *
    ((L * (-1) ^ (∑ p, doubletCount χ K 0 (f' p)) * ω ^ cls 0 : ℂˣ) : ℂ) with hC
  set P : ℂ := (-1) ^ (Finset.univ.filter fun p => f' p = K).card * (ω : ℂ) ^ lk K K * (-1) ^ ℓ
    with hP
  have hω0 : (ω : ℂ) ≠ 0 := ω.ne_zero
  have hterm : ∀ j ∈ Finset.range ((Chebyshev.C ℂ (r : ℤ)).natDegree + 1),
      (Chebyshev.C ℂ (r : ℤ)).coeff j * v j =
        C * P * ((Chebyshev.C ℂ (r : ℤ)).coeff j * T j) := fun j hj => by
    by_cases hc : (Chebyshev.C ℂ (r : ℤ)).coeff j = 0
    · simp [hc]
    obtain ⟨k, rfl⟩ := Skein.odd_of_coeff_chebyshevC_ne_zero hodd hc
    rw [hval _ hj, hsum, hcls, hC, hP]
    push_cast
    rw [pow_add, zpow_add₀ hω0, zpow_add₀ hω0,
      show (2 * (k : ℤ) + 1) * (2 * k + 1) * lk K K =
        lk K K + 4 * (k * k + k) * lk K K by ring,
      show 2 * (2 * (k : ℤ) + 1) * ℓ = 2 * ℓ + 4 * k * ℓ by ring,
      zpow_add₀ hω0, zpow_add₀ hω0]
    have h4 : ∀ x : ℤ, (ω : ℂ) ^ (4 * x) = 1 := fun x => by
      rw [zpow_mul, show (ω : ℂ) ^ (4 : ℤ) = ((ω : ℂ) ^ 2) ^ 2 by
        rw [← pow_mul]; norm_cast, hω2]
      norm_num
    have h2 : (ω : ℂ) ^ (2 * ℓ) = (-1) ^ ℓ := by
      rw [zpow_mul, show (ω : ℂ) ^ (2 : ℤ) = (ω : ℂ) ^ 2 from zpow_natCast _ 2, hω2]
    rw [show 4 * ((k : ℤ) * k + k) * lk K K = 4 * ((k * k + k) * lk K K) by ring,
      show 4 * (k : ℤ) * ℓ = 4 * (k * ℓ) by ring, h4, h4, h2, pow_mul, Odd.neg_one_pow ⟨k, rfl⟩]
    ring
  have hT := closedTrace_chebyshev_eigen (V := abelianColour r α ∘ χ)
    (g := fun i => abelianDegree α (χ i)) hodd h' (fun i => weightDegree_abelianColour α hodd (χ i))
    K hw'
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hT, prod_qPow_abelianDegree,
    hval 0 (Finset.mem_range.2 (Nat.succ_pos _))]
  rw [← hlk, ← hℓ]
  set X := ∏ i ∈ Finset.univ.erase K, meridianValue α (χ i) ^ lk i K
  have hq : (ω : ℂ) * qPow r ((r : ℂ) * r / 2) = -1 := by
    have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
    have hI : qPow r ((r : ℂ) * r / 2) = Complex.I ^ r := by
      conv_rhs => rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_nat_mul]
      unfold qPow
      congr 1
      field_simp
    rw [hI, hω, ← mul_pow, Complex.I_mul_I, hodd.neg_one_pow]
  have hsign : ((-1 : ℂ) ^ (Finset.univ.filter fun p => f' p = K).card) *
      (-1 : ℂ) ^ lk K K = -1 := by
    let φ : ℤˣ →* ℂ := (Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)
    have hp := congrArg φ (h'.neg_one_zpow_framingNumber K)
    rw [map_zpow' φ (fun u => by rcases Int.units_eq_one_or u with rfl | rfl <;> simp [φ]),
      map_pow] at hp
    simp [φ] at hp
    rw [show lk K K = F.framingNumber K from dif_pos rfl, hp]
    obtain ⟨d, hd⟩ : ∃ d, (Finset.univ.filter fun p => f' p = K).card = d + 1 :=
      ⟨_, (Nat.sub_add_cancel (Finset.card_pos.2 ⟨(h'.surjective K).choose, by
        simp [(h'.surjective K).choose_spec]⟩)).symm⟩
    rw [hd, Nat.add_sub_cancel, pow_succ, mul_right_comm, ← pow_add, Even.neg_one_pow ⟨d, rfl⟩,
      one_mul]
  have hfr : (ω : ℂ) ^ lk K K * qPow r ((r : ℂ) * r / 2) ^ lk K K = (-1) ^ lk K K := by
    rw [← mul_zpow, hq]
  have hpm : ∀ x : ℂ, (-1 : ℂ) ^ ℓ * (x * (-1 : ℂ) ^ ℓ + (x * (-1 : ℂ) ^ ℓ)⁻¹) = x +
      x⁻¹ := fun x => by
    rcases Int.even_or_odd ℓ with hl | hl
    · rw [hl.neg_one_zpow]
      ring_nf
    · rw [hl.neg_one_zpow, mul_inv, inv_neg_one]
      ring
  rw [hP]
  linear_combination (C * T 0 * ((-1 : ℂ) ^ ℓ * (X * (-1 : ℂ) ^ ℓ + (X * (-1 : ℂ) ^ ℓ)⁻¹)) *
      (-1 : ℂ) ^ (Finset.univ.filter fun p => f' p = K).card) * hfr +
    (C * T 0 * ((-1 : ℂ) ^ ℓ * (X * (-1 : ℂ) ^ ℓ + (X * (-1 : ℂ) ^ ℓ)⁻¹))) * hsign -
    (C * T 0) * hpm X

end Canon.UnrolledWeightModule

end
