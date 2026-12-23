import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TransportCoeff
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TransportWall
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationFactors

/-!
# Transport and mutation

The flip of degrees of a mutation and its map of exponents carry the products with series supported
in the bounded degrees to one another, in Weyl ordered coefficients, and with them the transported
series. So a series transported to a point off the wall of `i` has, through the map of exponents
chosen by the side of the point, the coefficients of the transported series of the mutated seed.

## Main statements

* `Canon.QuantumSeed.IsMutationAt.weylCoeff_transported_transportSeries`;
* `Canon.QuantumSeed.IsMutationAt.weylCoeff_transported_leftFactor`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

section Factor

variable {B : Matrix ι ex ℤ} {Λ : Matrix ι ι ℤ} {x : ι → ℤ} {e f : (ex →₀ ℕ) → RatFunc ℚ}

/-- A factor of negative pairing on the left stays on the left. -/
theorem leftFactor_seriesMul_of_neg (he0 : e 0 = 1) (hf0 : f 0 = 1)
    (he : ∀ n, n ≠ 0 → e n ≠ 0 → seriesPairing B Λ n x < 0) :
    leftFactor B Λ x (seriesMul B Λ e f) = seriesMul B Λ e (leftFactor B Λ x f) := by
  have h := isFactorizationAt_factors B Λ x hf0
  have H : IsFactorizationAt B Λ x (seriesMul B Λ e f) (seriesMul B Λ e (leftFactor B Λ x f))
      (middleFactor B Λ x f) (rightFactor B Λ x f) := by
    refine ⟨by simp [seriesMul_zero_apply, he0, h.left_zero], h.middle_zero, h.right_zero,
      fun n hn hne => ?_, h.middle_eq, h.right_pos, ?_⟩
    · by_contra hlt
      exact hne (seriesMul_apply_eq_zero B Λ (s := fun p => seriesPairing B Λ p x < 0)
        (fun a b ha hb => by rw [seriesPairing_add]; omega) (fun a _ => he a)
        (fun a _ => h.left_neg a) hn hlt)
    · conv_lhs => rw [h.eq_mul]
      simp only [seriesMul_assoc]
  exact (H.eq_factors B Λ).1.symm

/-- A factor of positive pairing on the right does not change the left factor. -/
theorem leftFactor_seriesMul_of_pos (he0 : e 0 = 1) (hf0 : f 0 = 1)
    (he : ∀ n, n ≠ 0 → e n ≠ 0 → 0 < seriesPairing B Λ n x) :
    leftFactor B Λ x (seriesMul B Λ f e) = leftFactor B Λ x f := by
  have h := isFactorizationAt_factors B Λ x hf0
  have H : IsFactorizationAt B Λ x (seriesMul B Λ f e) (leftFactor B Λ x f)
      (middleFactor B Λ x f) (seriesMul B Λ (rightFactor B Λ x f) e) := by
    refine ⟨h.left_zero, h.middle_zero, by simp [seriesMul_zero_apply, he0, h.right_zero],
      h.left_neg, h.middle_eq, fun n hn hne => ?_, ?_⟩
    · by_contra hlt
      exact hne (seriesMul_apply_eq_zero B Λ (s := fun p => 0 < seriesPairing B Λ p x)
        (fun a b ha hb => by rw [seriesPairing_add]; omega) (fun a _ => h.right_pos a)
        (fun a _ => he a) hn hlt)
    · conv_lhs => rw [h.eq_mul]
      simp only [seriesMul_assoc]
  exact (H.eq_factors B Λ).1.symm

end Factor

variable [DecidableEq ι] {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F]
  [Algebra k F] {S S' : QuantumSeed v F ex} {i : ex}

lemma exchangeMap_sub (S : QuantumSeed v F ex) (i : ex) (γ δ : ι → ℤ) :
    S.exchangeMap i (γ - δ) = S.exchangeMap i γ - S.exchangeMap i δ :=
  eq_sub_of_add_eq (by rw [← exchangeMap_add, sub_add_cancel])

/-- The product with a series supported in the bounded degrees commutes with the mutation, read
in Weyl ordered coefficients. -/
theorem IsMutationAt.weylMul_transportSeries (h : IsMutationAt i S S')
    {f : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsSupportedIn (boundedDegrees i (S.B i)) f) (s : ℤ)
    (w : (ι → ℤ) → RatFunc ℚ) :
    weylMul S'.B S'.Λ s (w ∘ S.exchangeMap i)
        (transportSeries (boundedDegrees i (S.B i)) (flipDegree i (axisBound (S.B i))) f) =
      weylMul S.B S.Λ s w f ∘ S.exchangeMap i := by
  classical
  funext α
  set Q := boundedDegrees i (S.B i)
  set ψ := flipDegree i (axisBound (S.B i))
  have H := h.isDegreeInvolution
  have key : ∀ g : (ex →₀ ℕ) → RatFunc ℚ, (∀ q ∉ Q, g q = 0) →
      ∑ᶠ q, g q = ∑ᶠ q ∈ (Q : Set (ex →₀ ℕ)), g q := fun g hg => by
    rw [finsum_mem_def, Set.indicator_eq_self.2 fun q hq => by_contra fun hqQ => hq (hg q hqQ)]
  simp only [Function.comp_apply, weylMul]
  refine (key _ fun q hq => by simp [transportSeries, Q, hq]).trans
    (Eq.trans ?_ (key _ fun q hq => by simp [hf q hq]).symm)
  refine finsum_mem_eq_of_bijOn ψ ⟨fun p hp => H.mem p hp, fun p hp q hq e => ?_,
    fun p hp => ⟨ψ p, H.mem p hp, H.involutive p hp⟩⟩ fun p hp => ?_
  · exact (H.involutive p hp).symm.trans ((congrArg ψ e).trans (H.involutive q hq))
  · have hψ := H.mem p hp
    have he := h.seriesExponent_flipDegree hψ
    have hp' := h.seriesPairing_flipDegree hψ (S.exchangeMap i α)
    rw [H.involutive p hp] at he hp'
    rw [exchangeMap_involutive] at hp'
    rw [transportSeries_apply _ hp, exchangeMap_sub, he, exchangeMap_involutive, hp']

/-- If two series have the same coefficients in Weyl order through the map of exponents, so have
their transports by a series supported in the bounded degrees and by the flipped series. -/
theorem IsMutationAt.weylCoeff_transported_transportSeries (h : IsMutationAt i S S')
    {f : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsSupportedIn (boundedDegrees i (S.B i)) f) (hf0 : f 0 = 1)
    {m m' : ι → ℤ} {u u' : (ex →₀ ℕ) → RatFunc ℚ}
    (hu : weylCoeff S'.B S'.Λ m' u' = weylCoeff S.B S.Λ m u ∘ S.exchangeMap i) :
    weylCoeff S'.B S'.Λ m' (transported S'.B S'.Λ m'
        (transportSeries (boundedDegrees i (S.B i)) (flipDegree i (axisBound (S.B i))) f) u') =
      weylCoeff S.B S.Λ m (transported S.B S.Λ m f u) ∘ S.exchangeMap i := by
  have hB := S.seriesExponent_injective
  have hB' := S'.seriesExponent_injective
  refine (eq_weylCoeff_transported hB' S'.Λ_skew
    ((h.isDegreeInvolution.transportSeries_zero f).trans hf0) (fun α hα => ?_) ?_).symm
  · obtain ⟨n, hn, hne⟩ := exists_of_weylCoeff_ne_zero hB hα
    obtain ⟨p, hp, q, hq, rfl⟩ := exists_add_of_transported_ne_zero hf0 hf hne
    have hp' : weylCoeff S'.B S'.Λ m' u' (S.exchangeMap i (m + seriesExponent S.B p)) ≠ 0 := by
      rw [hu, Function.comp_apply, exchangeMap_involutive, weylCoeff_apply hB]
      exact mul_ne_zero (Units.ne_zero _) hp
    obtain ⟨p', hp'', -⟩ := exists_of_weylCoeff_ne_zero hB' hp'
    refine ⟨p' + flipDegree i (axisBound (S.B i)) q, ?_⟩
    rw [← exchangeMap_involutive S i α, hn, seriesExponent_add, ← add_assoc, exchangeMap_add,
      hp'', ← h.seriesExponent_flipDegree hq, seriesExponent_add, add_assoc]
  · rw [h.weylMul_transportSeries hf, weylMul_weylCoeff_transported hB S.Λ_skew hf0, hu,
      h.weylMul_transportSeries hf]

/-- The part on the axis pairs with a point as its `i`-th component says. -/
private lemma seriesPairing_axisPart (S : QuantumSeed v F ex) {g : (ex →₀ ℕ) → RatFunc ℚ}
    {n : ex →₀ ℕ} (hn : n ≠ 0) (h : axisPart i g n ≠ 0) (x : ι → ℤ) :
    (x i < 0 → seriesPairing S.B S.Λ n x < 0) ∧ (0 < x i → 0 < seriesPairing S.B S.Λ n x) := by
  have e := eq_single_of_axisPart_ne_zero h
  have hl : (0 : ℤ) < n i := by
    refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun h0 => hn ?_)
    rw [e, h0, Finsupp.single_zero]
  rw [e, seriesPairing_single, seriesPairing_seed]
  have hd := S.compatDiag_pos i
  exact ⟨fun hx => mul_neg_of_pos_of_neg hl (mul_neg_of_neg_of_pos hx hd),
    fun hx => mul_pos hl (mul_pos hx hd)⟩

/-- The map of exponents from the mutation at `i` on the side of the point `x`. -/
def crossingMap (S : QuantumSeed v F ex) (i : ex) (x : ι → ℤ) : (ι → ℤ) →+ (ι → ℤ) :=
  if x i < 0 then AddMonoidHom.mk' (S.exchangeMap i) (S.exchangeMap_add i)
  else AddMonoidHom.mk' ((S.mutate i).exchangeMap i) ((S.mutate i).exchangeMap_add i)

lemma crossingMap_involutive (S : QuantumSeed v F ex) (i : ex) (x y : ι → ℤ) :
    S.crossingMap i x (S.crossingMap i x y) = y := by
  unfold crossingMap
  split_ifs <;> exact exchangeMap_involutive _ i y

variable (φ : k →+* RatFunc ℚ) {g g' : (ex →₀ ℕ) → RatFunc ℚ}

/-- The transport to a point where the `i`-th component is negative. -/
private lemma IsMutationAt.weylCoeff_transported_leftFactor_of_neg (h : IsMutationAt i S S')
    (hφ : φ v = (qUnit : RatFunc ℚ)) (hg : IsScatteringSeries S.B S.Λ g)
    (hg' : IsScatteringSeries S'.B S'.Λ g') {m m' : ι → ℤ} {P P' : (ex →₀ ℕ) → k}
    {s s' : Finset (ex →₀ ℕ)} (hs : ∀ n ∉ s, P n = 0) (hs' : ∀ n ∉ s', P' n = 0)
    (hf : ∑ n ∈ s, P n • (S.M m * S.M (seriesExponent S.B n)) =
      ∑ n ∈ s', P' n • (S'.M m' * S'.M (seriesExponent S'.B n)))
    {x : ι → ℤ} (hx : x i < 0) :
    weylCoeff S'.B S'.Λ m' (transported S'.B S'.Λ m'
        (leftFactor S'.B S'.Λ (S.exchangeMap i x) g') (φ ∘ P')) =
      weylCoeff S.B S.Λ m (transported S.B S.Λ m (leftFactor S.B S.Λ x g) (φ ∘ P)) ∘
        S.exchangeMap i := by
  classical
  obtain ⟨a, c, -, hc0, -, hc, -, hcQ, hT, -⟩ := h.exists_wallFactors hg hg'
  set E := axisPart i g
  set T := transportSeries (boundedDegrees i (S.B i)) (flipDegree i (axisBound (S.B i))) c
  have hE0 : E 0 = 1 := (axisPart_zero _ _).trans hg.1
  have hT0 : T 0 = 1 := (h.isDegreeInvolution.transportSeries_zero c).trans hc0
  have hL : leftFactor S.B S.Λ x g = seriesMul S.B S.Λ E (leftFactor S.B S.Λ x c) := by
    conv_lhs => rw [hc]
    exact leftFactor_seriesMul_of_neg hE0 hc0 fun n hn hne =>
      (seriesPairing_axisPart S hn hne x).1 hx
  have hL' : leftFactor S'.B S'.Λ (S.exchangeMap i x) g' =
      transportSeries (boundedDegrees i (S.B i)) (flipDegree i (axisBound (S.B i)))
        (leftFactor S.B S.Λ x c) := by
    rw [hT, leftFactor_seriesMul_of_pos ((axisPart_zero _ _).trans hg'.1) hT0 fun n hn hne =>
      (seriesPairing_axisPart S' hn hne _).2 (by rw [exchangeMap_apply_self]; omega)]
    exact ((h.isDegreeInvolution.isFactorizationAt_transportSeries hcQ hc0
      fun p hp => h.seriesPairing_flipDegree hp x).eq_factors S'.B S'.Λ).1.symm
  have hLc0 := (isFactorizationAt_factors S.B S.Λ x hc0).left_zero
  rw [hL, hL', transported_seriesMul hE0 hLc0]
  refine h.weylCoeff_transported_transportSeries (hcQ.leftFactor x) hLc0 ?_
  -- the coefficients in the mutated seed at each exponent
  set C : (ι → ℤ) → k := Function.extend (fun n => m' + seriesExponent S'.B n)
    (fun n => ((v ^ seriesPairing S'.B S'.Λ n m' : kˣ) : k) * P' n) 0 with hC
  have hinj : Function.Injective fun n => m' + seriesExponent S'.B n := fun _ _ e =>
    S'.seriesExponent_injective (add_left_cancel e)
  obtain ⟨hgood, hval⟩ := h.transported_wall
    (hg.isWallSeries (E := E) (fun p hp => eq_single_of_axisPart_ne_zero hp)
      (axisSeries_axisPart g i)) φ hφ m hs
    (t := s'.image fun n => m' + seriesExponent S'.B n) (c := C) (fun α hα => by
      by_cases hn : ∃ n, m' + seriesExponent S'.B n = α
      · obtain ⟨n, rfl⟩ := hn
        rw [hC, hinj.extend_apply, hs' n fun hn' => hα (Finset.mem_image_of_mem _ hn'), mul_zero]
      · exact Function.extend_apply' _ _ _ hn)
    (by
      rw [hf, Finset.sum_image fun _ _ _ _ e => hinj e]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hC, hinj.extend_apply, M_mul_M, smul_smul, mul_comm]
      rfl)
  funext α
  rw [Function.comp_apply]
  have hCφ : weylCoeff S'.B S'.Λ m' (φ ∘ P') α = φ (C α) := by
    by_cases hn : ∃ n, m' + seriesExponent S'.B n = α
    · obtain ⟨n, rfl⟩ := hn
      rw [weylCoeff_apply S'.seriesExponent_injective, hC, hinj.extend_apply, map_mul,
        map_units_zpow v φ hφ]
      rfl
    · rw [weylCoeff, Function.extend_apply' _ _ _ hn, hC, Function.extend_apply' _ _ _ hn]
      simp
  rw [hCφ]
  by_cases hn : ∃ n, m + seriesExponent S.B n = S.exchangeMap i α
  · obtain ⟨n, hn⟩ := hn
    rw [← hn, weylCoeff_apply S.seriesExponent_injective, hval, ← mul_assoc,
      ← coe_qUnit_zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul, hn,
      exchangeMap_involutive]
  · rw [weylCoeff, Function.extend_apply' _ _ _ hn, Pi.zero_apply]
    by_contra hne
    exact hn ((hgood α fun e => hne (by rw [e, map_zero])).imp fun _ => Eq.symm)

/-- Transport and mutation: at a point `x` off the wall of `i` the transported series of an element
has, through the map of exponents of the side of `x`, the Weyl ordered coefficients of its
transported series in the mutated seed at the image of `x`. -/
theorem IsMutationAt.weylCoeff_transported_leftFactor (h : IsMutationAt i S S')
    (hφ : φ v = (qUnit : RatFunc ℚ)) (hg : IsScatteringSeries S.B S.Λ g)
    (hg' : IsScatteringSeries S'.B S'.Λ g') {m m' : ι → ℤ} {P P' : (ex →₀ ℕ) → k}
    {s s' : Finset (ex →₀ ℕ)} (hs : ∀ n ∉ s, P n = 0) (hs' : ∀ n ∉ s', P' n = 0)
    (hf : ∑ n ∈ s, P n • (S.M m * S.M (seriesExponent S.B n)) =
      ∑ n ∈ s', P' n • (S'.M m' * S'.M (seriesExponent S'.B n)))
    {x : ι → ℤ} (hx : x i ≠ 0) :
    weylCoeff S'.B S'.Λ m' (transported S'.B S'.Λ m'
        (leftFactor S'.B S'.Λ (S.crossingMap i x x) g') (φ ∘ P')) =
      weylCoeff S.B S.Λ m (transported S.B S.Λ m (leftFactor S.B S.Λ x g) (φ ∘ P)) ∘
        S.crossingMap i x := by
  rcases hx.lt_or_gt with hx | hx
  · simp only [crossingMap, if_pos hx, AddMonoidHom.mk'_apply]
    exact h.weylCoeff_transported_leftFactor_of_neg φ hφ hg hg' hs hs' hf hx
  · obtain rfl := h.eq_mutate
    simp only [crossingMap, if_neg hx.not_gt, AddMonoidHom.mk'_apply]
    have key := h.symm.weylCoeff_transported_leftFactor_of_neg φ hφ hg' hg hs' hs hf.symm
      (x := (S.mutate i).exchangeMap i x) (by rw [exchangeMap_apply_self]; omega)
    rw [exchangeMap_involutive] at key
    rw [key]
    funext α
    simp [exchangeMap_involutive]

end Canon.QuantumSeed
