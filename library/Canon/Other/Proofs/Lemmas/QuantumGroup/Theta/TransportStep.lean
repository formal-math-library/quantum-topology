import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.Expansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TransportMonomial
import Canon.Other.Proofs.Lemmas.QuantumGroup.ThetaSeries
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Homogeneous
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationDegree

/-!
# Crossing the wall of a mutation

Let the seed `S'` be the mutation of `S` at `i`, let `G` be the map of exponents of the mutation
and `E` a series along the axis of `i` with the functional equation of the quantum dilogarithm.
A monomial of `S'` with `i`-th exponent `j ≥ 0` is `z^(G α)` times a polynomial along that axis,
which is also the ratio of `E` to its twist. Hence, for an element with expansions in both seeds,
transporting its series in `S` by `E` gives its coefficients in `S'`, read through `G`.

## Main results

* `Canon.QuantumSeed.IsMutationAt.transported_wall`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

section WallCoeff

variable {k : Type*} [CommRing k] (v : kˣ) (d : ℤ)

/-- The coefficient of `Y^t` in the product of `1 + v^((2 r + 1) d) Y` over `r < j`. -/
def wallCoeff : ℕ → ℕ → k
  | 0, t => if t = 0 then 1 else 0
  | j + 1, 0 => wallCoeff j 0
  | j + 1, t + 1 => ((v ^ (2 * d * (t + 1)) : kˣ) : k) * wallCoeff j (t + 1) +
      ((v ^ (d * (2 * t + 1)) : kˣ) : k) * wallCoeff j t

lemma wallCoeff_zero (j : ℕ) : wallCoeff v d j 0 = 1 := by
  induction j with
  | zero => simp [wallCoeff]
  | succ j ih => rw [wallCoeff, ih]

lemma wallCoeff_eq_zero {j t : ℕ} (h : j < t) : wallCoeff v d j t = 0 := by
  induction j generalizing t with
  | zero => simp [wallCoeff, Nat.ne_of_gt h]
  | succ j ih =>
    obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    simp [wallCoeff, ih (show j < t + 1 by omega), ih (show j < t by omega)]

/-- The recursion of the coefficients, under a sum. -/
lemma sum_wallCoeff_succ {M : Type*} [AddCommGroup M] [Module k M] (j : ℕ) (T : ℕ → M) :
    ∑ r ∈ range (j + 1 + 1), wallCoeff v d (j + 1) r • T r =
      ∑ r ∈ range (j + 1), (((v ^ (2 * d * r) : kˣ) : k) * wallCoeff v d j r) • T r +
      ∑ r ∈ range (j + 1),
        (((v ^ (d * (2 * r + 1)) : kˣ) : k) * wallCoeff v d j r) • T (r + 1) := by
  rw [Finset.sum_range_succ' _ (j + 1), Finset.sum_range_succ'
    (fun r => (((v ^ (2 * d * r) : kˣ) : k) * wallCoeff v d j r) • T r) j]
  simp only [wallCoeff, add_smul, Finset.sum_add_distrib, Nat.cast_succ, Nat.cast_zero,
    mul_zero, zpow_zero, Units.val_one, one_mul]
  rw [Finset.sum_range_succ
    (fun r => (((v ^ (2 * d * ((r : ℤ) + 1)) : kˣ) : k) * wallCoeff v d j (r + 1)) • T (r + 1)) j,
    wallCoeff_eq_zero v d (show j < j + 1 by omega), mul_zero, zero_smul, add_zero]
  abel

lemma map_units_zpow {l : Type*} [CommRing l] (φ : k →+* l) {w : lˣ} (h : φ v = w) (e : ℤ) :
    φ ((v ^ e : kˣ) : k) = ((w ^ e : lˣ) : l) := by
  have h' : Units.map (φ : k →* l) v = w := Units.ext h
  rw [← h', ← map_zpow]
  rfl

lemma map_wallCoeff {l : Type*} [CommRing l] (φ : k →+* l) {w : lˣ} (h : φ v = w) (j t : ℕ) :
    φ (wallCoeff v d j t) = wallCoeff w d j t := by
  induction j generalizing t with
  | zero => simp [wallCoeff, apply_ite φ]
  | succ j ih => cases t <;> simp [wallCoeff, ih, map_units_zpow v φ h]

end WallCoeff

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  (S : QuantumSeed v F ex) (i : ex)

/-- The exponent of a multiple of a unit degree. -/
lemma seriesExponent_single (r : ℕ) :
    seriesExponent S.B (Finsupp.single i r) = (r : ℤ) • fun l => S.B l i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finsupp.single_add, seriesExponent_add, ih, seriesExponent_single_one]
    push_cast
    rw [add_smul, one_smul]

/-- The polynomial `∏ r < j, (1 + v^((2 r + 1) d) Y)` along the axis of `i`. -/
def wallPoly (j : ℕ) : (ex →₀ ℕ) → RatFunc ℚ :=
  ∑ r ∈ range (j + 1),
    wallCoeff qUnit (S.compatDiag i) j r • seriesMonomial (Finsupp.single i r)

/-- The series `E` satisfies the functional equation of the quantum dilogarithm of the wall
of `i`. -/
structure IsWallSeries (E : (ex →₀ ℕ) → RatFunc ℚ) : Prop where
  /-- The constant term is one. -/
  apply_zero : E 0 = 1
  /-- An exponent without `i`-th component commutes with the series. -/
  twist_eq_self : ∀ x : ι → ℤ, x i = 0 → seriesTwist S.B S.Λ x E = E
  /-- An exponent with `i`-th component `-1` gives the factor `1 + v^d Y`. -/
  twist_eq_mul : ∀ x : ι → ℤ, x i = -1 → seriesTwist S.B S.Λ x E = seriesMul S.B S.Λ
    (seriesMonomial 0 + ((qUnit ^ S.compatDiag i : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      seriesMonomial (Finsupp.single i 1)) E

variable {S i}

lemma IsWallSeries.twist_eq_wallPoly_mul {E : (ex →₀ ℕ) → RatFunc ℚ} (hE : S.IsWallSeries i E)
    (j : ℕ) : ∀ q : ι → ℤ, q i = -(j : ℤ) →
      seriesTwist S.B S.Λ q E = seriesMul S.B S.Λ (S.wallPoly i j) E := by
  classical
  have h1 : (seriesMonomial 0 : (ex →₀ ℕ) → RatFunc ℚ) = seriesOne := funext fun n => by
    simp [seriesMonomial, seriesOne, Pi.single_apply]
  induction j with
  | zero =>
    intro q hq
    rw [hE.twist_eq_self q (by simpa using hq)]
    simp [wallPoly, wallCoeff_zero, h1, one_seriesMul]
  | succ j ih =>
    intro q hq
    set x := S.exchangeNeg i
    have hx : x i = -1 := S.exchangeNeg_apply_self i
    rw [show q = (q - x) + x by rw [sub_add_cancel], seriesTwist_add,
      ih (q - x) (by simp only [Pi.sub_apply, hq, hx]; push_cast; ring), seriesTwist_mul,
      hE.twist_eq_mul x hx, ← seriesMul_assoc]
    congr 1
    set d := S.compatDiag i
    have e1 : ∀ r : ℕ, seriesTwist S.B S.Λ x (seriesMonomial (Finsupp.single i r)) =
        ((qUnit ^ (2 * d * r) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          seriesMonomial (Finsupp.single i r) := fun r => by
      rw [seriesTwist_monomial, seriesPairing_single, seriesPairing_seed, hx]
      congr 3
      ring
    have e2 : ∀ r : ℕ, seriesMul S.B S.Λ (seriesMonomial (Finsupp.single i r))
        (seriesMonomial (Finsupp.single i 1)) = seriesMonomial (Finsupp.single i (r + 1)) :=
      fun r => by
      rw [seriesMonomial_mul_monomial, seriesPairing_single_exponent _ _ i S.Λ_skew,
        zpow_zero, Units.val_one, one_smul, Finsupp.single_add]
    simp only [wallPoly, seriesTwist_sum, seriesTwist_smul, sum_seriesMul, seriesMul_add,
      seriesMul_smul, smul_seriesMul, e1, e2, h1, seriesMul_one, smul_smul,
      Finset.smul_sum]
    rw [sum_wallCoeff_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_)
      (Finset.sum_congr rfl fun r _ => ?_)
    · rw [mul_comm]
    · congr 1
      rw [show d * (2 * (r : ℤ) + 1) = d + 2 * d * r by ring, coe_qUnit_zpow_add]
      ring

/-- A monomial of the mutated seed with `i`-th exponent `j ≥ 0`, in the old torus. -/
lemma IsMutationAt.M_eq_sum {S' : QuantumSeed v F ex} (h : IsMutationAt i S S') (j : ℕ) :
    ∀ α : ι → ℤ, α i = j → S'.M α = ∑ r ∈ range (j + 1), wallCoeff v (S.compatDiag i) j r •
      (S.M (S.exchangeMap i α) * S.M (seriesExponent S.B (Finsupp.single i r))) := by
  obtain rfl := h.eq_mutate
  set d := S.compatDiag i
  set neg := S.exchangeNeg i
  set pos := S.exchangePos i
  induction j with
  | zero =>
    intro α hα
    simp [wallCoeff, S.exchangeMap_of_eq_zero i (show α i = 0 by simpa using hα),
      S.mutate_M_of_eq_zero i (show α i = 0 by simpa using hα), S.M_zero]
  | succ j ih =>
    intro α hα
    obtain ⟨δ, rfl⟩ : ∃ δ, α = δ + Pi.single (i : ι) 1 :=
      ⟨α - Pi.single (i : ι) 1, (sub_add_cancel _ _).symm⟩
    have hδ : δ i = j := by
      simp only [Pi.add_apply, Pi.single_eq_same] at hα; push_cast at hα; omega
    have hp : (S.mutate i).pairing δ (Pi.single (i : ι) 1) =
        S.pairing (S.exchangeMap i δ) neg := by
      have := S.dotProduct_mutatedMatrix_mulVec i δ (Pi.single (i : ι) 1)
      rwa [exchangeMap_single] at this
    have hG : S.exchangeMap i (δ + Pi.single (i : ι) 1) = S.exchangeMap i δ + neg := by
      rw [exchangeMap_add, exchangeMap_single]
    set γ := S.exchangeMap i δ
    set b : ℕ → ι → ℤ := fun r => seriesExponent S.B (Finsupp.single i r)
    have hb : ∀ r : ℕ, S.pairing neg (b r) = -(r : ℤ) * d := fun r => by
      show seriesPairing S.B S.Λ (Finsupp.single i r) neg = _
      rw [seriesPairing_single, seriesPairing_seed, show neg i = -1 from exchangeNeg_apply_self ..]
      ring
    have hpos : S.M pos = ((v ^ d : kˣ) : k) • (S.M neg * S.M (b 1)) := by
      have e : pos = neg + b 1 := by
        simp only [b, seriesExponent_single, Nat.cast_one, one_smul, pos, neg]
        rw [← exchangePos_sub_exchangeNeg, add_sub_cancel]
      rw [e, M_add, hb]
      congr 3
      simp
    have step : ∀ r : ℕ, S.M γ * S.M (b r) * S.exchangeSum i =
        ((v ^ S.pairing γ neg : kˣ) : k) •
          (((v ^ (2 * d * r) : kˣ) : k) • (S.M (γ + neg) * S.M (b r)) +
            ((v ^ (d * (2 * r + 1)) : kˣ) : k) • (S.M (γ + neg) * S.M (b (r + 1)))) := fun r => by
      have hc : S.M (b r) * S.M neg = ((v ^ (2 * d * r) : kˣ) : k) • (S.M neg * S.M (b r)) := by
        rw [M_mul_comm, pairing_comm, hb]
        congr 3
        ring
      have hbb : S.M (b r) * S.M (b 1) = S.M (b (r + 1)) := by
        rw [M_mul_M, show S.pairing (b r) (b 1) = 0 from
          seriesPairing_single_exponent _ _ i S.Λ_skew 1 r, units_zpow_zero_smul]
        simp only [b, Finsupp.single_add, seriesExponent_add]
      have h1 : S.M γ * S.M (b r) * S.M neg = ((v ^ (2 * d * r) : kˣ) : k) •
          ((v ^ S.pairing γ neg : kˣ) : k) • (S.M (γ + neg) * S.M (b r)) := by
        rw [mul_assoc, hc, mul_smul_comm, ← mul_assoc, M_mul_M, smul_mul_assoc]
      rw [exchangeSum_eq, hpos, mul_add, mul_smul_comm, ← mul_assoc, h1, smul_mul_assoc,
        smul_mul_assoc, mul_assoc (S.M (γ + neg)), hbb]
      simp only [smul_smul, smul_add, ← Units.val_mul, ← zpow_add]
      rw [add_comm]
      congr 4 <;> ring
    rw [(S.mutate i).M_add, mutate_M_single, hp, ih δ hδ, show S.exchangeMap i δ = γ from rfl, hG,
      Finset.sum_mul]
    simp only [b] at step
    simp only [smul_mul_assoc, step, Finset.smul_sum, smul_smul, smul_add, Finset.sum_add_distrib]
    have u : ((v ^ (-S.pairing γ neg) : kˣ) : k) * ((v ^ S.pairing γ neg : kˣ) : k) = 1 := by
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    have e4 : ∀ (r : ℕ) (x : k),
        ((v ^ (-S.pairing γ neg) : kˣ) : k) *
          (wallCoeff v d j r * (((v ^ S.pairing γ neg : kˣ) : k) * x)) =
          x * wallCoeff v d j r := fun r x => by
      linear_combination (x * wallCoeff v d j r) * u
    simp only [e4]
    exact (sum_wallCoeff_succ v d j fun r => S.M (γ + neg) * S.M (b r)).symm

/-- Transport across the wall of a mutation. If an element has the coefficients `P` at the
exponent `m` in `S` and `c` in the mutated seed `S'`, then every exponent with non-zero
coefficient in `S'` goes by the map of exponents to some `m + B n`, and the transported series has
those coefficients, moved to the frame `z^m z^(B n)`. -/
theorem IsMutationAt.transported_wall {S' : QuantumSeed v F ex} (h : IsMutationAt i S S')
    {E : (ex →₀ ℕ) → RatFunc ℚ} (hE : S.IsWallSeries i E) (φ : k →+* RatFunc ℚ)
    (hφ : φ v = (qUnit : RatFunc ℚ)) (m : ι → ℤ) {s : Finset (ex →₀ ℕ)} {P : (ex →₀ ℕ) → k}
    (hs : ∀ n, n ∉ s → P n = 0) {t : Finset (ι → ℤ)} {c : (ι → ℤ) → k}
    (hc : ∀ α, α ∉ t → c α = 0)
    (hf : ∑ n ∈ s, P n • (S.M m * S.M (seriesExponent S.B n)) = ∑ α ∈ t, c α • S'.M α) :
    (∀ α, c α ≠ 0 → ∃ n, S.exchangeMap i α = m + seriesExponent S.B n) ∧
      ∀ n, transported S.B S.Λ m E (φ ∘ P) n =
        ((qUnit ^ (-seriesPairing S.B S.Λ n m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
          φ (c (S.exchangeMap i (m + seriesExponent S.B n))) := by
  classical
  set d := S.compatDiag i
  set N : ℕ := t.sup fun α => (-α i).toNat with hN
  set p : ι → ℤ := S.exchangeMap i ((N : ℤ) • Pi.single (i : ι) 1) with hp
  set b : ℕ → ι → ℤ := fun r => seriesExponent S.B (Finsupp.single i r)
  let j : (ι → ℤ) → ℕ := fun α => (α i + N).toNat
  have hj : ∀ α ∈ t, ((j α : ℕ) : ℤ) = α i + N := fun α hα => by
    have : (-α i).toNat ≤ N := hN ▸ Finset.le_sup (f := fun α : ι → ℤ => (-α i).toNat) hα
    simp only [j]; omega
  have hpi : p i = -(N : ℤ) := by simp [hp, exchangeMap_apply_self]
  have hpair : ∀ α β, S'.pairing α β = S.pairing (S.exchangeMap i α) (S.exchangeMap i β) := by
    intro α β
    obtain rfl := h.eq_mutate
    exact S.dotProduct_mutatedMatrix_mulVec i α β
  let L : (ι → ℤ) →₀ k := ∑ α ∈ t, ∑ r ∈ range (j α + 1),
    Finsupp.single (S.exchangeMap i α + p + b r)
      (c α * (((v ^ (S.pairing (S.exchangeMap i α) p +
        S.pairing (S.exchangeMap i α + p) (b r)) : kˣ) : k) * wallCoeff v d (j α) r))
  let R : (ι → ℤ) →₀ k := ∑ n ∈ s, ∑ r ∈ range (N + 1),
    Finsupp.single (m + seriesExponent S.B n + (p + b r))
      (P n * (((v ^ (S.pairing m (seriesExponent S.B n) + S.pairing p (b r) +
        S.pairing (m + seriesExponent S.B n) (p + b r)) : kˣ) : k) * wallCoeff v d N r))
  have hLR : L = R := by
    refine S.linearIndependent_M.finsuppLinearCombination_injective ?_
    trans (∑ α ∈ t, c α • S'.M α) * S'.M ((N : ℤ) • Pi.single (i : ι) 1)
    · rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [map_sum, smul_mul_assoc, S'.M_mul_M, hpair, ← hp,
        h.M_eq_sum (j α) _ (by simp [hj α hα]), S.exchangeMap_add, ← hp, Finset.smul_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finsupp.linearCombination_single, S.M_mul_M, smul_smul, smul_smul, smul_smul,
        zpow_add, Units.val_mul]
      congr 1
      ring
    · rw [← hf, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_sum, smul_mul_assoc, h.M_eq_sum N _ (by simp), ← hp, Finset.mul_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finsupp.linearCombination_single, mul_smul_comm, S.M_mul_M p, S.M_mul_M m,
        smul_mul_assoc, mul_smul_comm, S.M_mul_M, smul_smul, smul_smul, smul_smul, smul_smul,
        zpow_add, zpow_add, Units.val_mul, Units.val_mul]
      congr 1
      ring
  have good : ∀ α, c α ≠ 0 → ∃ n, S.exchangeMap i α = m + seriesExponent S.B n := by
    by_contra! hbad
    obtain ⟨α₁, hα₁, hα₁'⟩ := hbad
    let bad := t.filter fun α => c α ≠ 0 ∧ ∀ n, S.exchangeMap i α ≠ m + seriesExponent S.B n
    obtain ⟨α₀, hmem, hmin⟩ := bad.exists_min_image
      (fun α => S.pairing (Pi.single (i : ι) 1) (S.exchangeMap i α))
      ⟨α₁, Finset.mem_filter.2 ⟨by_contra fun h' => hα₁ (hc _ h'), hα₁, hα₁'⟩⟩
    obtain ⟨ht₀, hc₀, hne⟩ := Finset.mem_filter.1 hmem
    have e := DFunLike.congr_fun hLR (S.exchangeMap i α₀ + p)
    simp only [L, R, Finsupp.finsetSum_apply] at e
    rw [Finset.sum_eq_zero (s := s) fun n _ => Finset.sum_eq_zero fun r _ =>
        Finsupp.single_eq_of_ne ?_, Finset.sum_eq_single α₀,
      Finset.sum_eq_single (0 : ℕ)] at e
    · refine hc₀ ?_
      simpa [b, wallCoeff_zero] using e
    · intro r _ hr
      refine Finsupp.single_eq_of_ne fun e' => hr ?_
      have e'' : seriesExponent S.B (Finsupp.single i r) = seriesExponent S.B 0 := by
        rw [seriesExponent_zero]
        exact add_left_cancel (a := S.exchangeMap i α₀ + p) (by rw [← e', add_zero])
      simpa using DFunLike.congr_fun (S.seriesExponent_injective e'') i
    · simp
    · intro α hα hαne
      refine Finset.sum_eq_zero fun r _ => ?_
      rcases eq_or_ne (c α) 0 with h0 | h0
      · simp [h0]
      refine Finsupp.single_eq_of_ne fun e' => ?_
      have e'' : S.exchangeMap i α + b r = S.exchangeMap i α₀ := by
        linear_combination -e'
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact hαne (Function.LeftInverse.injective (exchangeMap_involutive S i)
          (by simpa [b] using e''))
      · have hω : S.pairing (Pi.single (i : ι) 1) (b r) = r * d := by
          show seriesPairing S.B S.Λ (Finsupp.single i r) _ = _
          rw [seriesPairing_single, seriesPairing_seed, Pi.single_eq_same, one_mul]
        by_cases hg : ∃ n, S.exchangeMap i α = m + seriesExponent S.B n
        · obtain ⟨n, hn⟩ := hg
          exact hne (n + Finsupp.single i r) (by rw [seriesExponent_add, ← e'', hn, add_assoc])
        · have := hmin α (Finset.mem_filter.2 ⟨hα, h0, not_exists.1 hg⟩)
          rw [← e'', S.pairing_add_right, hω] at this
          have := mul_pos (Int.natCast_pos.2 hr) (show 0 < d from S.compatDiag_pos i)
          omega
    · exact fun h' => absurd ht₀ h'
    · intro e'
      refine hne (n + Finsupp.single i r) ?_
      rw [seriesExponent_add]
      linear_combination e'
  refine ⟨good, ?_⟩
  let a : (ι → ℤ) → ex →₀ ℕ := fun α =>
    if hg : ∃ n, S.exchangeMap i α = m + seriesExponent S.B n then hg.choose else 0
  have ha : ∀ α, c α ≠ 0 → S.exchangeMap i α = m + seriesExponent S.B (a α) := fun α hα => by
    simp only [a, dif_pos (good α hα)]
    exact (good α hα).choose_spec
  let Φ : ((ι → ℤ) →₀ k) →+ ((ex →₀ ℕ) → RatFunc ℚ) := AddMonoidHom.mk'
    (fun D n => ((qUnit ^ (-seriesPairing S.B S.Λ n (m + p)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      φ (D (m + p + seriesExponent S.B n)))
    fun D D' => funext fun n => by simp [mul_add]
  have hΦ : ∀ (a : ex →₀ ℕ) (x : k), Φ (Finsupp.single (m + p + seriesExponent S.B a) x) =
      (((qUnit ^ (-seriesPairing S.B S.Λ a (m + p)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * φ x) •
        seriesMonomial a := fun a x => by
    ext n
    rcases eq_or_ne n a with rfl | hna
    · simp [Φ, seriesMonomial]
    · have : m + p + seriesExponent S.B n ≠ m + p + seriesExponent S.B a := fun e =>
        hna (S.seriesExponent_injective (add_left_cancel e))
      simp [Φ, seriesMonomial, Finsupp.single_eq_of_ne this, hna]
  set W : (ex →₀ ℕ) → RatFunc ℚ := ∑ α ∈ t,
    (((qUnit ^ (-seriesPairing S.B S.Λ (a α) m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * φ (c α)) •
      seriesMonomial (a α) with hW
  have hPsum : (φ ∘ P : (ex →₀ ℕ) → RatFunc ℚ) = ∑ n ∈ s, φ (P n) • seriesMonomial n := by
    ext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · simp [seriesMonomial]
    · intro n _ hn; simp [seriesMonomial, hn.symm]
    · intro h'; simp [hs l h']
  set u : RatFunc ℚ := ((qUnit ^ S.pairing m p : (RatFunc ℚ)ˣ) : RatFunc ℚ)
  have hL : Φ L = u • ∑ α ∈ t, ((((qUnit ^ (-seriesPairing S.B S.Λ (a α) m) : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) * φ (c α)) * ((qUnit ^ (-2 * seriesPairing S.B S.Λ (a α) p) : (RatFunc ℚ)ˣ) :
        RatFunc ℚ)) • seriesMul S.B S.Λ (seriesMonomial (a α)) (S.wallPoly i (j α)) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_sum, wallPoly, seriesMul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases eq_or_ne (c α) 0 with h0 | h0
    · simp [h0]
    have e : S.exchangeMap i α + p + b r =
        m + p + seriesExponent S.B (a α + Finsupp.single i r) := by
      rw [ha α h0, seriesExponent_add]; simp only [b]; abel
    rw [e, hΦ, seriesMul_smul, seriesMonomial_mul_monomial, smul_smul, smul_smul, smul_smul,
      map_mul, map_mul, map_units_zpow v φ hφ, map_wallCoeff v d φ hφ]
    congr 1
    simp only [u]
    have ex1 : S.pairing (S.exchangeMap i α) p + S.pairing (S.exchangeMap i α + p) (b r) +
        -seriesPairing S.B S.Λ (a α + Finsupp.single i r) (m + p) = S.pairing m p +
          (-seriesPairing S.B S.Λ (a α) m + -2 * seriesPairing S.B S.Λ (a α) p +
            seriesPairing S.B S.Λ (Finsupp.single i r) (seriesExponent S.B (a α))) := by
      rw [ha α h0]
      simp only [S.pairing_add_left, seriesPairing_add, seriesPairing_add_right, b]
      have : S.pairing (seriesExponent S.B (a α)) p = -seriesPairing S.B S.Λ (a α) p :=
        S.pairing_comm _ _
      change _ = S.pairing m p + (-S.pairing m (seriesExponent S.B (a α)) + _ + _)
      simp only [seriesPairing, ← pairing.eq_def] at this ⊢
      omega
    have ex2 := congrArg (fun e => ((qUnit ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ)) ex1
    simp only [coe_qUnit_zpow_add] at ex2 ⊢
    linear_combination (φ (c α) * wallCoeff qUnit d (j α) r) * ex2
  have hR : Φ R = u • seriesMul S.B S.Λ (seriesTwist S.B S.Λ p (φ ∘ P)) (S.wallPoly i N) := by
    rw [hPsum, seriesTwist_sum, sum_seriesMul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_sum, seriesTwist_smul, seriesTwist_monomial, smul_seriesMul, smul_seriesMul, wallPoly,
      seriesMul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have e : m + seriesExponent S.B n + (p + b r) =
        m + p + seriesExponent S.B (n + Finsupp.single i r) := by
      rw [seriesExponent_add]; simp only [b]; abel
    rw [e, hΦ, seriesMul_smul, seriesMonomial_mul_monomial, smul_smul, smul_smul, smul_smul,
      smul_smul, map_mul, map_mul, map_units_zpow v φ hφ, map_wallCoeff v d φ hφ]
    congr 1
    simp only [u]
    have ex1 : S.pairing m (seriesExponent S.B n) + S.pairing p (b r) +
        S.pairing (m + seriesExponent S.B n) (p + b r) +
        -seriesPairing S.B S.Λ (n + Finsupp.single i r) (m + p) = S.pairing m p +
          (-2 * seriesPairing S.B S.Λ n p +
            seriesPairing S.B S.Λ (Finsupp.single i r) (seriesExponent S.B n)) := by
      simp only [S.pairing_add_left, S.pairing_add_right, seriesPairing_add,
        seriesPairing_add_right, b]
      have : S.pairing (seriesExponent S.B n) p = -seriesPairing S.B S.Λ n p :=
        S.pairing_comm _ _
      simp only [seriesPairing, ← pairing.eq_def] at this ⊢
      omega
    have ex2 := congrArg (fun e => ((qUnit ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ)) ex1
    simp only [coe_qUnit_zpow_add] at ex2 ⊢
    linear_combination (φ (P n) * wallCoeff qUnit d N r) * ex2
  have hu0 : u ≠ 0 := Units.ne_zero _
  have key : seriesMul S.B S.Λ (seriesTwist S.B S.Λ m E) W =
      seriesMul S.B S.Λ (φ ∘ P) E := by
    refine seriesTwist_injective S.B S.Λ p ?_
    rw [seriesTwist_mul, seriesTwist_mul, hE.twist_eq_wallPoly_mul N p hpi, ← seriesMul_assoc,
      (smul_right_injective _ hu0 (hR.symm.trans ((congrArg Φ hLR).symm.trans hL)) :),
      sum_seriesMul, hW, seriesTwist_sum, seriesMul_sum, ← seriesTwist_add]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [smul_seriesMul, seriesMul_assoc, seriesTwist_smul, seriesTwist_monomial, seriesMul_smul,
      seriesMul_smul, smul_smul]
    rcases eq_or_ne (c α) 0 with h0 | h0
    · simp [h0]
    rw [← hE.twist_eq_wallPoly_mul (j α) (m + p + seriesExponent S.B (a α)) ?_,
      seriesMonomial_mul_twist _ _ S.Λ_skew]
    have := congrFun (ha α h0) i
    rw [exchangeMap_apply_self] at this
    simp only [Pi.add_apply] at this ⊢
    rw [hpi, hj α hα]
    omega
  intro n
  rw [← eq_transported S.B S.Λ m hE.apply_zero key, hW, Finset.sum_apply]
  set α₀ := S.exchangeMap i (m + seriesExponent S.B n)
  rw [Finset.sum_eq_single α₀]
  · rcases eq_or_ne (c α₀) 0 with h0 | h0
    · simp [h0]
    have : a α₀ = n := by
      have := ha α₀ h0
      rw [(exchangeMap_involutive S i)] at this
      exact (S.seriesExponent_injective (add_left_cancel this)).symm
    simp [this, seriesMonomial]
  · intro α _ hne
    rcases eq_or_ne (c α) 0 with h0 | h0
    · simp [h0]
    have : n ≠ a α := by
      rintro rfl
      exact hne (by simp only [α₀, ← ha α h0, (exchangeMap_involutive S i)])
    simp [seriesMonomial, this]
  · intro h'; simp [hc _ h']

end Canon.QuantumSeed
