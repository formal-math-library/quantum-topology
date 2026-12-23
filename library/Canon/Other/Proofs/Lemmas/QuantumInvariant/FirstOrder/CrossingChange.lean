import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Loop
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.SwitchVisits
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.LinkCoefficient
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.SublinkValue

/-!
# The first Ohtsuki coefficients of a pair under the switch of a self crossing

A framed link without linking and one of its components give the surgeries on the whole link and
on the rest. The difference of their coefficients of `q - 1` is carried by the sets of components
through that component, so a change of diagram that moves the alternating sum of only one of these
sets moves it by that one term. A switch of a crossing of a component with itself moves the
alternating sum of a set through it only if the set has one or two components, by the linking
numbers of the two parts of the smoothed component.

## Main results

* `Canon.LinkDiagram.coeff_altTwo_sub_switchCrossing`
* `Canon.LinkDiagram.Visits.four_mul_coeff_one_sub_of_altTwo_sub`
* `Canon.LinkDiagram.Visits.coeff_one_sub_switchCrossing`
* `Canon.LinkDiagram.Visits.coeff_one_sub_switchCrossing_of_numComponents_eq_one`
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon.LinkDiagram

open KnotPolynomial SkeinState

/-- The labels of the visits may be renamed. -/
private theorem altSum_map {α ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] (e : ι ↪ ι')
    (F : Equiv.Perm (α × Bool) → Finset α → (α → Bool) → PowerSeries ℚ)
    (σ : Equiv.Perm (α × Bool)) (S : Finset α) (o : α → Bool) (cl : α × Bool → ι) (L : Finset ι) :
    altSum F σ S o (e ∘ cl) (L.map e) = altSum F σ S o cl L := by
  rw [altSum, altern_map]
  refine altern_congr fun U _ => ?_
  rw [term, term, show liveIn (e ∘ cl) S (U.map e) = liveIn cl S U by ext y; simp [mem_liveIn]]
  refine congrArg (fun m : ℤ => F σ _ o * (expUnit (3 * m : ℤ) : PowerSeries ℚ)) ?_
  exact Finset.sum_congr rfl fun y _ => by simp [Function.comp_apply, e.injective.eq_iff]

/-- The subsets through `k` are those left when the subsets avoiding it are taken away. -/
private theorem sum_sub_sum_powerset_erase {α : Type*} [Fintype α] [DecidableEq α] (k : α)
    (a : Finset α → ℚ) :
    ∑ S, a S - ∑ S ∈ (univ.erase k).powerset, a S = ∑ S, if k ∈ S then a S else 0 := by
  rw [← sum_filter, sub_eq_iff_eq_add, ← sum_filter_add_sum_filter_not univ (k ∈ ·) a]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp [mem_powerset, subset_erase]

variable {D D' : LinkDiagram} {L L' : Link}

/-- A switch of a crossing of the component `c` with itself leaves the alternating sums of the
sets avoiding `c` and moves the coefficient of `h ^ (m + 1)` for a set of `m` components through
`c` by the linking of the two parts into which the smoothing cuts `c`. -/
theorem coeff_altTwo_sub_switchCrossing (hD : D.IsPlanar)
    (hlk : ∀ i j, i ≠ j → D.doubledLinkingMatrix i j = 0) {x : Fin D.numCrossings}
    (e : D.Component ≃ (D.switchCrossing x).Component)
    (he : ∀ v, e (D.componentAt v) = (D.switchCrossing x).componentAt (switchVisit x v))
    (hx : D.componentAt (x, false) = D.componentAt (x, true)) (S : Finset D.Component) :
    PowerSeries.coeff (S.card + 1) (D.altTwo S) -
        PowerSeries.coeff (S.card + 1) ((D.switchCrossing x).altTwo (S.map e.toEmbedding)) =
      if D.componentAt (x, true) ∈ S then
        (D.sign x : ℚ) * if S.card = 1 then
          -48 * (pairWrithe (splitLabel D.visitPerm x D.stateComponent) (univ.erase x) D.upperVisit
            (some (D.componentAt (x, true))) none : ℚ)
        else if S.card = 2 then
          96 * ∑ j ∈ S.erase (D.componentAt (x, true)),
            (pairWrithe (splitLabel D.visitPerm x D.stateComponent) (univ.erase x) D.upperVisit
              none (some j) : ℚ) ^ 2
        else 0
      else 0 := by
  classical
  set c := D.componentAt (x, true) with hc
  set k := Fintype.card D.Component - S.card with hk
  have hF := D.isSkeinFunction_jonesSkein
  have hflat := D.isFlat_visitPerm hD
  have hn : (univ : Finset (Fin D.numCrossings)).card ≤ D.numCrossings := by simp
  have hcl := D.stateComponent_visitPerm
  have hlk' : ∀ i j : (D.switchCrossing x).Component, i ≠ j →
      (D.switchCrossing x).doubledLinkingMatrix i j = 0 :=
    fun i j h => doubledLinkingMatrix_switchCrossing_eq_zero x hD hlk hx h
  have hlab : (D.switchCrossing x).stateComponent = e ∘ D.stateComponent := by
    refine funext fun (w : Fin D.numCrossings × Bool) => ?_
    obtain ⟨d, b⟩ := w
    show (D.switchCrossing x).stateComponent (d, b) = e (D.componentAt (d, xor b (D.isPositive d)))
    rw [he]
    refine (stateComponent_eq_componentAt _ _).trans (congrArg _ ?_)
    by_cases hd : d = x
    · subst hd
      cases hp : D.isPositive d <;> cases b <;> simp [switchVisit, switchCrossing, hp] <;>
        exact Prod.ext rfl (by first | exact (decide_eq_true rfl).symm | exact (congrArg not (decide_eq_true rfl)).symm)
    · simp [switchVisit, switchCrossing, hd]
      exact Prod.ext rfl (if_neg hd).symm
  have hpat : (D.switchCrossing x).upperVisit = switchAt D.upperVisit x := by
    refine funext fun (d : Fin D.numCrossings) => ?_
    by_cases hd : d = x
    · subst hd; simp [upperVisit, switchCrossing]
    · rw [switchAt_apply_of_ne hd]; simp [upperVisit, switchCrossing, hd]
  have hA := altSum_eq_circleSeries_pow_mul_altTwo hD (S := S) fun i _ j _ h => hlk i j h
  have hA' : altSum D.jonesSkein D.visitPerm univ (switchAt D.upperVisit x) D.stateComponent S =
      circleSeries ^ k * (D.switchCrossing x).altTwo (S.map e.toEmbedding) := by
    have h := altSum_eq_circleSeries_pow_mul_altTwo (IsPlanar.switchCrossing x hD)
      (S := S.map e.toEmbedding) fun i _ j _ h => hlk' i j h
    rw [hlab, hpat, card_map, ← Fintype.card_congr e, visitPerm_switchCrossing] at h
    rw [← h]
    exact (altSum_map e.toEmbedding _ _ _ _ D.stateComponent S).symm
  have hxx : D.stateComponent (x, false) = c ∧ D.stateComponent (x, true) = c := by
    cases hp : D.isPositive x <;> simp [stateComponent_eq_componentAt, hp, hc, hx]
  by_cases hS : c ∈ S
  swap
  · rw [if_neg hS, sub_eq_zero]
    refine congrArg _ ((isUnit_circleSeries.pow k).mul_left_cancel ?_)
    rw [← hA, ← hA']
    refine altern_congr fun U hU => (term_congr hF hflat hn hcl fun y hy => ?_).symm
    refine switchAt_apply_of_ne fun h => hS (hU ?_)
    subst h
    rw [← hxx.1]
    exact (mem_liveIn.1 hy).2.1
  rw [if_pos hS]
  have hone : ∀ v w, D.stateComponent v = D.stateComponent w → D.stateComponent v ∈ S →
      D.visitPerm.SameCycle v w :=
    fun v w h _ => D.sameCycle_of_stateComponent_eq h
  have hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → pairWrithe D.stateComponent univ D.upperVisit i j = 0 :=
    fun i _ j _ h => (pairWrithe_stateComponent D h).trans (hlk i j h)
  have hpair' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → pairWrithe D.stateComponent univ
      (switchAt D.upperVisit x) i j = 0 :=
    fun i hi j hj h => by
      rw [pairWrithe_switchAt_of_ne, hpair i hi j hj h]
      rw [hxx.1, hxx.2]
      intro e
      rcases Sym2.eq_iff.1 e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [h (h₁.symm.trans h₂), h (h₂.symm.trans h₁)]
  have hout : ∀ i j, pairWrithe (splitLabel D.visitPerm x D.stateComponent) (univ.erase x)
      (switchAt D.upperVisit x) i j =
      pairWrithe (splitLabel D.visitPerm x D.stateComponent) (univ.erase x) D.upperVisit i j :=
          fun i j =>
    Finset.sum_congr rfl fun y hy => by
      simp [crossingSign, switchAt_apply_of_ne (mem_erase.1 hy).1]
  have hpow : PowerSeries.constantCoeff (circleSeries ^ D.numFreeCircles) *
      2 ^ numCycles D.visitPerm = (2 : ℚ) ^ (k + S.card) := by
    have hcc : Fintype.card D.Component = D.numComponents := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      rfl
    have := D.numComponents_eq_numCycles
    rw [map_pow, constantCoeff_circleSeries, ← pow_add]
    congr 1
    have := S.card_le_univ
    omega
  have hdiff : ∀ P Q : PowerSeries ℚ,
      (PowerSeries.X : PowerSeries ℚ) ^ (S.card + 1) ∣ circleSeries ^ k * P - circleSeries ^ k * Q →
      PowerSeries.coeff (S.card + 1) (circleSeries ^ k * P - circleSeries ^ k * Q) =
        2 ^ k * (PowerSeries.coeff (S.card + 1) P - PowerSeries.coeff (S.card + 1) Q) :=
    fun P Q h => by
      rw [← mul_sub] at h ⊢
      rw [coeff_mul_of_X_pow_dvd _ ((isUnit_circleSeries.pow k).dvd_mul_left.1 h), map_sub,
        map_pow, constantCoeff_circleSeries]
  refine mul_left_cancel₀ (pow_ne_zero k (two_ne_zero (α := ℚ))) ?_
  cases hp : D.upperVisit x
  · have hs : (D.sign x : ℚ) = 1 := by simp_all [upperVisit, sign]
    have hd := X_pow_succ_dvd_altSum_sub_switchAt hF hflat hn hcl (mem_univ x) hp hxx.1 hxx.2 hS
      hone
    have hc₁ := coeff_altSum_sub_switchAt_self hF hflat hn hcl (mem_univ x) hp hxx.1 hxx.2 hS
      hone hpair
    rw [hA, hA'] at hd hc₁
    rw [← hdiff _ _ hd, hc₁, hpow, pow_add, hs]
    split_ifs with h₁ h₂
    · rw [h₁]; ring
    · rw [h₂]; ring
    · ring
  · have hs : (D.sign x : ℚ) = -1 := by simp_all [upperVisit, sign]
    have hp' : switchAt D.upperVisit x x = false := by simp [hp]
    have hd := X_pow_succ_dvd_altSum_sub_switchAt hF hflat hn hcl (mem_univ x) hp' hxx.1 hxx.2 hS
      hone
    have hc₁ := coeff_altSum_sub_switchAt_self hF hflat hn hcl (mem_univ x) hp' hxx.1 hxx.2 hS
      hone hpair'
    simp only [switchAt_switchAt, hout] at hd hc₁
    rw [hA, hA'] at hd hc₁
    have h := hdiff _ _ hd
    rw [hc₁, hpow, pow_add, mul_sub] at h
    rw [mul_sub, hs]
    split_ifs at h ⊢ with h₁ h₂
    · rw [h₁] at h ⊢; linarith
    · rw [h₂] at h ⊢; linarith
    · linarith

/-- When the alternating sums of two diagrams through the component `k` differ at one set `S₀`
only, the differences of the coefficients of `q - 1` of the whole link and of the rest differ by
that term. -/
theorem Visits.four_mul_coeff_one_sub_of_altTwo_sub (V : D.Visits L)
    (κ : D.Component ≃ Fin L.numComponents) (hκ : ∀ v, κ (D.componentAt v) = (V.strand v).1)
    (V' : D'.Visits L') (κ' : D'.Component ≃ Fin L'.numComponents)
    (hκ' : ∀ v, κ' (D'.componentAt v) = (V'.strand v).1)
    (h : L'.numComponents = L.numComponents) (k : Fin L.numComponents)
    {u : Fin L.numComponents → ℤˣ}
    {g : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ i, IsFraming (L.curve i) (g i)}
    (hu : ∀ i, (⟨L, g, hg⟩ : SpatialFramedLink).framingNumber i = (u i : ℤ))
    {gₖ : Fin (L.sublink (univ.erase k)).numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hgₖ : ∀ i, IsFraming ((L.sublink (univ.erase k)).curve i) (gₖ i)}
    (huₖ : ∀ i, (⟨L.sublink (univ.erase k), gₖ, hgₖ⟩ : SpatialFramedLink).framingNumber i =
      (u ((univ.erase k).orderEmbOfFin rfl i) : ℤ))
    {g' : Fin L'.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg' : ∀ i, IsFraming (L'.curve i) (g' i)}
    (hu' : ∀ i, (⟨L', g', hg'⟩ : SpatialFramedLink).framingNumber i = (u (Fin.cast h i) : ℤ))
    {gₖ' : Fin (L'.sublink (univ.erase (Fin.cast h.symm k))).numComponents →
      ℝ → EuclideanSpace ℝ (Fin 3)}
    {hgₖ' : ∀ i, IsFraming ((L'.sublink (univ.erase (Fin.cast h.symm k))).curve i) (gₖ' i)}
    (huₖ' : ∀ i, (⟨L'.sublink (univ.erase (Fin.cast h.symm k)), gₖ', hgₖ'⟩ :
        SpatialFramedLink).framingNumber i =
      (u (Fin.cast h ((univ.erase (Fin.cast h.symm k)).orderEmbOfFin rfl i)) : ℤ))
    (hlk : ∀ i j (e : i ≠ j), L.linkingNumber e = 0)
    (hlk' : ∀ i j (e : i ≠ j), L'.linkingNumber e = 0) {N M N' M' : HabiroRing ℤ}
    (hN : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (hz : IsOfFinOrder ((z : ℂ) ^ 4)) (w : ℂ),
        (⟨L, g, hg⟩ : SpatialFramedLink).IsWRTValue r z w ↔
          w = HabiroRing.eval ((z : ℂ) ^ 4) hz N)
    (hM : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (hz : IsOfFinOrder ((z : ℂ) ^ 4)) (w : ℂ),
        (⟨L.sublink (univ.erase k), gₖ, hgₖ⟩ : SpatialFramedLink).IsWRTValue r z w ↔
          w = HabiroRing.eval ((z : ℂ) ^ 4) hz M)
    (hN' : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (hz : IsOfFinOrder ((z : ℂ) ^ 4)) (w : ℂ),
        (⟨L', g', hg'⟩ : SpatialFramedLink).IsWRTValue r z w ↔
          w = HabiroRing.eval ((z : ℂ) ^ 4) hz N')
    (hM' : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (hz : IsOfFinOrder ((z : ℂ) ^ 4)) (w : ℂ),
        (⟨L'.sublink (univ.erase (Fin.cast h.symm k)), gₖ', hgₖ'⟩ :
            SpatialFramedLink).IsWRTValue r z w ↔
          w = HabiroRing.eval ((z : ℂ) ^ 4) hz M')
    {S₀ : Finset D.Component} (hS₀ : κ.symm k ∈ S₀) {δ : ℚ}
    (hjump : ∀ S : Finset D.Component, κ.symm k ∈ S →
      PowerSeries.coeff (S.card + 1) (D.altTwo S) - PowerSeries.coeff (S.card + 1)
          (D'.altTwo (S.map ((κ.trans (finCongr h.symm)).trans κ'.symm).toEmbedding)) =
        if S = S₀ then δ else 0) :
    4 * ((((PowerSeries.coeff 1 (HabiroRing.taylorOne N) : ℤ) : ℚ) -
          ((PowerSeries.coeff 1 (HabiroRing.taylorOne M) : ℤ) : ℚ)) -
        (((PowerSeries.coeff 1 (HabiroRing.taylorOne N') : ℤ) : ℚ) -
          ((PowerSeries.coeff 1 (HabiroRing.taylorOne M') : ℤ) : ℚ))) =
      (∏ y ∈ S₀, -((u (κ y) : ℤ) : ℚ)) * δ / 4 ^ S₀.card := by
  classical
  set e := (κ.trans (finCongr h.symm)).trans κ'.symm
  have hfil : (univ.filter fun y => κ y ∈ univ.erase k) = univ.erase (κ.symm k) := by
    ext y; simp [Equiv.eq_symm_apply]
  have hfil' : (univ.filter fun y => κ' y ∈ univ.erase (Fin.cast h.symm k)) =
      univ.erase (κ'.symm (Fin.cast h.symm k)) := by
    ext y; simp [Equiv.eq_symm_apply]
  have hek : e (κ.symm k) = κ'.symm (Fin.cast h.symm k) := by simp [e]
  rw [mul_sub, mul_sub, mul_sub, V.four_mul_coeff_one_taylorOne κ hκ hu hlk hN,
    V.four_mul_coeff_one_taylorOne_sublink κ hκ _ huₖ hlk hM,
    V'.four_mul_coeff_one_taylorOne κ' hκ' (u := fun i => u (Fin.cast h i)) hu' hlk' hN',
    V'.four_mul_coeff_one_taylorOne_sublink κ' hκ' _ (u := fun i => u (Fin.cast h i)) huₖ' hlk'
      hM', hfil, hfil', sum_sub_sum_powerset_erase, sum_sub_sum_powerset_erase,
    ← e.finsetCongr.sum_comp, ← sum_sub_distrib]
  rw [sum_eq_single S₀]
  · simp only [Equiv.finsetCongr_apply, card_map, prod_map, ← hek, mem_map_equiv,
      Equiv.symm_apply_apply, if_pos hS₀]
    have := hjump S₀ hS₀
    rw [if_pos rfl] at this
    simp only [e, Equiv.coe_toEmbedding, Equiv.trans_apply, finCongr_apply,
      Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self] at this ⊢
    rw [← this]
    ring
  · intro S _ hS
    simp only [Equiv.finsetCongr_apply, card_map, prod_map, ← hek, mem_map_equiv,
      Equiv.symm_apply_apply]
    split_ifs with hk
    · have := hjump S hk
      rw [if_neg hS] at this
      simp only [e, Equiv.coe_toEmbedding, Equiv.trans_apply, finCongr_apply,
        Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self] at this ⊢
      rw [← sub_div, ← mul_sub, this, mul_zero, zero_div]
    · exact sub_self _
  · exact fun hS => absurd (mem_univ S₀) hS

/-- Components without linking in space do not link in a projection. -/
theorem Visits.doubledLinkingMatrix_eq_zero (V : D.Visits L)
    (κ : D.Component ≃ Fin L.numComponents) (hκ : ∀ v, κ (D.componentAt v) = (V.strand v).1)
    (hlk : ∀ i j (e : i ≠ j), L.linkingNumber e = 0) (i j : D.Component) (hij : i ≠ j) :
    D.doubledLinkingMatrix i j = 0 := by
  rw [V.doubledLinkingMatrix_eq κ hκ, mul_eq_zero]
  exact Or.inr ((dif_neg (κ.injective.ne hij)).trans (hlk _ _ (κ.injective.ne hij)))

/-- Numbering the components alike carries the component of a visit to that of the switched
visit. -/
theorem Visits.componentEquiv_switchVisit {x : Fin D.numCrossings} (V : D.Visits L)
    {V' : (D.switchCrossing x).Visits L'} {κ : D.Component ≃ Fin L.numComponents}
    (hκ : ∀ v, κ (D.componentAt v) = (V.strand v).1)
    {κ' : (D.switchCrossing x).Component ≃ Fin L'.numComponents}
    (hκ' : ∀ v, κ' ((D.switchCrossing x).componentAt v) = (V'.strand v).1)
    (h : L'.numComponents = L.numComponents)
    (hstr : ∀ y, ((V'.strand y).1 : ℕ) = (V.strand (switchVisit x y)).1)
    (v : Fin D.numCrossings × Bool) :
    ((κ.trans (finCongr h.symm)).trans κ'.symm) (D.componentAt v) =
      (D.switchCrossing x).componentAt (switchVisit x v) := by
  refine κ'.injective ((κ'.apply_symm_apply _).trans (Eq.trans ?_ (hκ' _).symm))
  refine Fin.ext (Eq.trans ?_ (hstr _).symm)
  exact (congrArg Fin.val (hκ v)).trans
    (congrArg (fun z => ((V.strand z).1 : ℕ)) (switchVisit_involutive x v)).symm

/-- A switch of a crossing of a component other than `k` with itself moves the difference of the
coefficients of `q - 1` of the surgeries on the whole link and on the rest by six times the square
of the passages of the loop at the crossing under `k`. -/
theorem Visits.coeff_one_sub_switchCrossing {x : Fin D.numCrossings} (V : D.Visits L)
    (κ : D.Component ≃ Fin L.numComponents) (hκ : ∀ v, κ (D.componentAt v) = (V.strand v).1)
    (V' : (D.switchCrossing x).Visits L')
    (κ' : (D.switchCrossing x).Component ≃ Fin L'.numComponents)
    (hκ' : ∀ v, κ' ((D.switchCrossing x).componentAt v) = (V'.strand v).1)
    (h : L'.numComponents = L.numComponents)
    (hstr : ∀ y, ((V'.strand y).1 : ℕ) = (V.strand (switchVisit x y)).1)
    (hx : (V.strand (x, false)).1 = (V.strand (x, true)).1) (k : Fin L.numComponents)
    {u : Fin L.numComponents → ℤˣ} (huk : u k = 1)
    {g : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ i, IsFraming (L.curve i) (g i)}
    (hu : ∀ i, (⟨L, g, hg⟩ : SpatialFramedLink).framingNumber i = (u i : ℤ))
    {gₖ : Fin (L.sublink (univ.erase k)).numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hgₖ : ∀ i, IsFraming ((L.sublink (univ.erase k)).curve i) (gₖ i)}
    (huₖ : ∀ i, (⟨L.sublink (univ.erase k), gₖ, hgₖ⟩ : SpatialFramedLink).framingNumber i =
      (u ((univ.erase k).orderEmbOfFin rfl i) : ℤ))
    {g' : Fin L'.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg' : ∀ i, IsFraming (L'.curve i) (g' i)}
    (hu' : ∀ i, (⟨L', g', hg'⟩ : SpatialFramedLink).framingNumber i = (u (Fin.cast h i) : ℤ))
    {gₖ' : Fin (L'.sublink (univ.erase (Fin.cast h.symm k))).numComponents →
      ℝ → EuclideanSpace ℝ (Fin 3)}
    {hgₖ' : ∀ i, IsFraming ((L'.sublink (univ.erase (Fin.cast h.symm k))).curve i) (gₖ' i)}
    (huₖ' : ∀ i, (⟨L'.sublink (univ.erase (Fin.cast h.symm k)), gₖ', hgₖ'⟩ :
        SpatialFramedLink).framingNumber i =
      (u (Fin.cast h ((univ.erase (Fin.cast h.symm k)).orderEmbOfFin rfl i)) : ℤ))
    (hlk : ∀ i j (e : i ≠ j), L.linkingNumber e = 0)
    (hlk' : ∀ i j (e : i ≠ j), L'.linkingNumber e = 0) {N M N' M' : HabiroRing ℤ}
    (hN : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (hz : IsOfFinOrder ((z : ℂ) ^ 4)) (w : ℂ),
        (⟨L, g, hg⟩ : SpatialFramedLink).IsWRTValue r z w ↔
          w = HabiroRing.eval ((z : ℂ) ^ 4) hz N)
    (hM : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (hz : IsOfFinOrder ((z : ℂ) ^ 4)) (w : ℂ),
        (⟨L.sublink (univ.erase k), gₖ, hgₖ⟩ : SpatialFramedLink).IsWRTValue r z w ↔
          w = HabiroRing.eval ((z : ℂ) ^ 4) hz M)
    (hN' : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (hz : IsOfFinOrder ((z : ℂ) ^ 4)) (w : ℂ),
        (⟨L', g', hg'⟩ : SpatialFramedLink).IsWRTValue r z w ↔
          w = HabiroRing.eval ((z : ℂ) ^ 4) hz N')
    (hM' : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (hz : IsOfFinOrder ((z : ℂ) ^ 4)) (w : ℂ),
        (⟨L'.sublink (univ.erase (Fin.cast h.symm k)), gₖ', hgₖ'⟩ :
            SpatialFramedLink).IsWRTValue r z w ↔
          w = HabiroRing.eval ((z : ℂ) ^ 4) hz M')
    (hxk : (V.strand (x, true)).1 ≠ k) {n : ℕ} (hn : D.nextVisit^[n] (x, true) = (x, false))
    (hnN : n < Function.minimalPeriod D.nextVisit (x, true)) :
    (PowerSeries.coeff 1 (HabiroRing.taylorOne N) - PowerSeries.coeff 1 (HabiroRing.taylorOne M)) -
        (PowerSeries.coeff 1 (HabiroRing.taylorOne N') -
          PowerSeries.coeff 1 (HabiroRing.taylorOne M')) =
      6 * D.sign x * u (V.strand (x, true)).1 * D.knotLevel (κ.symm k) (x, true) n ^ 2 := by
  classical
  have hD : D.IsPlanar := V.isProjectionOf.isPlanar
  have hlkD := V.doubledLinkingMatrix_eq_zero κ hκ hlk
  have hxc : D.componentAt (x, false) = D.componentAt (x, true) := κ.injective (by rw [hκ, hκ, hx])
  have hck : D.componentAt (x, true) ≠ κ.symm k := fun e => hxk (by
    rw [← hκ, e, Equiv.apply_symm_apply])
  have hloop := sq_pairWrithe_splitLabel_visitPerm hD
    (fun i j e => underMatrix_eq_zero hD (hlkD i j e)) hxc hck hn hnN
  have hlab : (fun w => D.componentAt (MelvinMorton.visitFlip D w)) = D.stateComponent :=
    funext fun w => by rw [stateComponent_eq_componentAt, MelvinMorton.visitFlip_apply]
  rw [hlab] at hloop
  have := V.four_mul_coeff_one_sub_of_altTwo_sub κ hκ V' κ' hκ' h k hu huₖ hu' huₖ' hlk hlk' hN
    hM hN' hM' (S₀ := {D.componentAt (x, true), κ.symm k}) (by simp)
    (δ := 384 * (D.sign x : ℚ) * (D.knotLevel (κ.symm k) (x, true) n : ℚ) ^ 2) fun S hS => by
      rw [coeff_altTwo_sub_switchCrossing hD hlkD _ (V.componentEquiv_switchVisit hκ hκ' h hstr)
        hxc]
      by_cases hc : D.componentAt (x, true) ∈ S
      swap
      · rw [if_neg hc, if_neg fun e : S = _ => hc (e ▸ mem_insert_self _ _)]
      have hsub : {D.componentAt (x, true), κ.symm k} ⊆ S := by
        simp [insert_subset_iff, hc, hS]
      have htwo : ({D.componentAt (x, true), κ.symm k} : Finset D.Component).card = 2 :=
        card_pair hck
      rw [if_pos hc]
      by_cases hS₂ : S.card = 2
      · obtain rfl := (eq_of_subset_of_card_le hsub (hS₂.trans htwo.symm).le).symm
        rw [if_neg (by omega), if_pos hS₂, if_pos rfl, erase_insert (by simpa using hck),
          sum_singleton, ← Int.cast_pow, hloop]
        push_cast
        ring
      · rw [if_neg fun h₁ => by have := card_le_card hsub; omega, if_neg hS₂,
          if_neg fun e : S = _ => hS₂ (e ▸ htwo), mul_zero]
  rw [prod_pair hck, card_pair hck, Equiv.apply_symm_apply, huk, hκ] at this
  refine Int.cast_injective (α := ℚ) ?_
  push_cast at this ⊢
  linarith

/-- For a knot alone a switch moves that difference by three times the signs of the crossings
between the two parts of the smoothed knot, so by six times their linking number. -/
theorem Visits.coeff_one_sub_switchCrossing_of_numComponents_eq_one {x : Fin D.numCrossings}
    (V : D.Visits L)
    (κ : D.Component ≃ Fin L.numComponents) (hκ : ∀ v, κ (D.componentAt v) = (V.strand v).1)
    (V' : (D.switchCrossing x).Visits L')
    (κ' : (D.switchCrossing x).Component ≃ Fin L'.numComponents)
    (hκ' : ∀ v, κ' ((D.switchCrossing x).componentAt v) = (V'.strand v).1)
    (h : L'.numComponents = L.numComponents)
    (hstr : ∀ y, ((V'.strand y).1 : ℕ) = (V.strand (switchVisit x y)).1)
    (k : Fin L.numComponents)
    {u : Fin L.numComponents → ℤˣ} (huk : u k = 1)
    {g : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ i, IsFraming (L.curve i) (g i)}
    (hu : ∀ i, (⟨L, g, hg⟩ : SpatialFramedLink).framingNumber i = (u i : ℤ))
    {gₖ : Fin (L.sublink (univ.erase k)).numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hgₖ : ∀ i, IsFraming ((L.sublink (univ.erase k)).curve i) (gₖ i)}
    (huₖ : ∀ i, (⟨L.sublink (univ.erase k), gₖ, hgₖ⟩ : SpatialFramedLink).framingNumber i =
      (u ((univ.erase k).orderEmbOfFin rfl i) : ℤ))
    {g' : Fin L'.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg' : ∀ i, IsFraming (L'.curve i) (g' i)}
    (hu' : ∀ i, (⟨L', g', hg'⟩ : SpatialFramedLink).framingNumber i = (u (Fin.cast h i) : ℤ))
    {gₖ' : Fin (L'.sublink (univ.erase (Fin.cast h.symm k))).numComponents →
      ℝ → EuclideanSpace ℝ (Fin 3)}
    {hgₖ' : ∀ i, IsFraming ((L'.sublink (univ.erase (Fin.cast h.symm k))).curve i) (gₖ' i)}
    (huₖ' : ∀ i, (⟨L'.sublink (univ.erase (Fin.cast h.symm k)), gₖ', hgₖ'⟩ :
        SpatialFramedLink).framingNumber i =
      (u (Fin.cast h ((univ.erase (Fin.cast h.symm k)).orderEmbOfFin rfl i)) : ℤ))
    (hlk : ∀ i j (e : i ≠ j), L.linkingNumber e = 0)
    (hlk' : ∀ i j (e : i ≠ j), L'.linkingNumber e = 0) {N M N' M' : HabiroRing ℤ}
    (hN : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (hz : IsOfFinOrder ((z : ℂ) ^ 4)) (w : ℂ),
        (⟨L, g, hg⟩ : SpatialFramedLink).IsWRTValue r z w ↔
          w = HabiroRing.eval ((z : ℂ) ^ 4) hz N)
    (hM : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (hz : IsOfFinOrder ((z : ℂ) ^ 4)) (w : ℂ),
        (⟨L.sublink (univ.erase k), gₖ, hgₖ⟩ : SpatialFramedLink).IsWRTValue r z w ↔
          w = HabiroRing.eval ((z : ℂ) ^ 4) hz M)
    (hN' : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (hz : IsOfFinOrder ((z : ℂ) ^ 4)) (w : ℂ),
        (⟨L', g', hg'⟩ : SpatialFramedLink).IsWRTValue r z w ↔
          w = HabiroRing.eval ((z : ℂ) ^ 4) hz N')
    (hM' : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (hz : IsOfFinOrder ((z : ℂ) ^ 4)) (w : ℂ),
        (⟨L'.sublink (univ.erase (Fin.cast h.symm k)), gₖ', hgₖ'⟩ :
            SpatialFramedLink).IsWRTValue r z w ↔
          w = HabiroRing.eval ((z : ℂ) ^ 4) hz M')
    (hone : L.numComponents = 1) :
    (PowerSeries.coeff 1 (HabiroRing.taylorOne N) - PowerSeries.coeff 1 (HabiroRing.taylorOne M)) -
        (PowerSeries.coeff 1 (HabiroRing.taylorOne N') -
          PowerSeries.coeff 1 (HabiroRing.taylorOne M')) =
      3 * D.sign x * pairWrithe (splitLabel D.visitPerm x D.stateComponent) (univ.erase x)
        D.upperVisit (some (D.componentAt (x, true))) none := by
  classical
  have hD : D.IsPlanar := V.isProjectionOf.isPlanar
  have hsub : ∀ i j : D.Component, i = j := fun i j => κ.injective (Fin.ext (by omega))
  have := V.four_mul_coeff_one_sub_of_altTwo_sub κ hκ V' κ' hκ' h k hu huₖ hu' huₖ' hlk hlk' hN
    hM hN' hM' (S₀ := {κ.symm k}) (by simp)
    (δ := (D.sign x : ℚ) * (-48 * (pairWrithe (splitLabel D.visitPerm x D.stateComponent)
      (univ.erase x) D.upperVisit (some (D.componentAt (x, true))) none : ℚ))) fun S hS => by
      rw [coeff_altTwo_sub_switchCrossing hD (fun i j e => absurd (hsub i j) e) _
        (V.componentEquiv_switchVisit hκ hκ' h hstr) (hsub _ _)]
      obtain rfl : S = {κ.symm k} := eq_singleton_iff_unique_mem.2 ⟨hS, fun y _ => hsub _ _⟩
      rw [if_pos (mem_singleton.2 (hsub _ _)), if_pos (card_singleton _), if_pos rfl]
  rw [prod_singleton, card_singleton, Equiv.apply_symm_apply, huk] at this
  refine Int.cast_injective (α := ℚ) ?_
  push_cast at this ⊢
  linarith

end Canon.LinkDiagram

end
