import Canon.Other.Proofs.Skein.ChekhovFock.Flip
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.Adjacency
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.MutationAut

/-!
# Existence of the coordinate change along a diagonal exchange

The change of lattice `a ↦ a + (c · a) e_i` followed by the multiplicative part of a quantum
mutation at `e_i` obeys the Chekhov–Fock rule; so for every exchanged edge the rule is obeyed by
an injective algebra map.

## Main results

* `Canon.TriangleGluing.exchangeHom`
* `Canon.TriangleGluing.exists_isDiagonalExchangeMap`
-/

namespace Canon.TriangleGluing

open BasedQuantumTorus

variable {E E' F F' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

/-- The change of exponents of a diagonal exchange of `i` with sides `k, m`. -/
def exchangeExponent (e : E' ≃ E) (i k m : E) : (E' → ℤ) →+ (E → ℤ) where
  toFun a := a ∘ e.symm + Pi.single i (exchangeShift i k m ⬝ᵥ (a ∘ e.symm))
  map_zero' := by
    funext x
    simp [dotProduct]
  map_add' a b := by
    have : (a + b) ∘ e.symm = a ∘ e.symm + b ∘ e.symm := rfl
    rw [this, dotProduct_add, Pi.single_add]
    abel

omit [Fintype E] [DecidableEq E] in
/-- The skew adjacency matrix is skew-symmetric. -/
theorem skewAdjacency_transpose (G : TriangleGluing E F) :
    G.skewAdjacency.transpose = -G.skewAdjacency := by
  ext a b
  simp [skewAdjacency]

/-- The change of exponents at a basis vector. -/
theorem exchangeExponent_single (e : E' ≃ E) (i k m h : E) :
    exchangeExponent e i k m (Pi.single (e.symm h) 1) =
      Pi.single h 1 + Pi.single i (exchangeShift i k m h) := by
  have : (Pi.single (e.symm h) (1 : ℤ) : E' → ℤ) ∘ e.symm = Pi.single h 1 := by
    funext x
    simp [Pi.single_apply]
  simp [exchangeExponent, this]

omit [Fintype E'] [DecidableEq E'] in
/-- The change of exponents is injective. -/
theorem exchangeExponent_injective (e : E' ≃ E) {i k m : E} (hk : k ≠ i) (hm : m ≠ i) :
    Function.Injective (exchangeExponent e i k m) := by
  have hci : exchangeShift i k m i = -2 := by simp [exchangeShift, hk, hm]
  intro a b hab
  simp only [exchangeExponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hab
  have h := congrArg (fun z => exchangeShift i k m ⬝ᵥ z) hab
  simp only [dotProduct_add, dotProduct_single, hci] at h
  have h' : exchangeShift i k m ⬝ᵥ (a ∘ e.symm) = exchangeShift i k m ⬝ᵥ (b ∘ e.symm) := by omega
  rw [h', add_left_inj] at hab
  funext x
  simpa using congrFun hab (e x)

omit [DecidableEq E'] in
/-- The change of exponents carries the form after the exchange to the form before it. -/
theorem dotProduct_mulVec_exchangeExponent {G : TriangleGluing E F} {G' : TriangleGluing E' F'}
    (e : E' ≃ E) (i k m : E)
    (hσ : ∀ h g, G'.skewAdjacency (e.symm h) (e.symm g) = G.skewAdjacency h g +
      exchangeShift i k m h * G.skewAdjacency i g - exchangeShift i k m g * G.skewAdjacency i h)
    (a b : E' → ℤ) :
    exchangeExponent e i k m a ⬝ᵥ G.skewAdjacency.mulVec (exchangeExponent e i k m b) =
      a ⬝ᵥ G'.skewAdjacency.mulVec b := by
  set c := exchangeShift i k m
  set a' := a ∘ e.symm
  set b' := b ∘ e.symm
  have hanti : ∀ h g, G.skewAdjacency h g = -G.skewAdjacency g h := fun h g => by
    simp [skewAdjacency]
  have hii : G.skewAdjacency i i = 0 := by simp [skewAdjacency]
  have hR : a ⬝ᵥ G'.skewAdjacency.mulVec b =
      ∑ h, a' h * ∑ g, (G.skewAdjacency h g + c h * G.skewAdjacency i g -
        c g * G.skewAdjacency i h) * b' g := by
    rw [dotProduct, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.mulVec, dotProduct, ← e.symm.sum_comp]
    simp only [hσ]
    rfl
  have hL : exchangeExponent e i k m a ⬝ᵥ G.skewAdjacency.mulVec (exchangeExponent e i k m b) =
      (∑ h, a' h * ∑ g, G.skewAdjacency h g * b' g) +
        (c ⬝ᵥ a') * (∑ g, G.skewAdjacency i g * b' g) -
        (c ⬝ᵥ b') * (∑ h, a' h * G.skewAdjacency i h) := by
    simp only [exchangeExponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec_add,
      add_dotProduct, dotProduct_add, single_dotProduct, Matrix.mulVec_single, Pi.smul_apply,
      Matrix.col_apply, op_smul_eq_smul, smul_eq_mul, hii, mul_zero, add_zero]
    have : (a' ⬝ᵥ fun x => G.skewAdjacency x i) = -∑ h, a' h * G.skewAdjacency i h := by
      rw [dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun h _ => by rw [hanti h i, mul_neg]
    rw [dotProduct_smul, smul_eq_mul, show G.skewAdjacency.col i = fun x => G.skewAdjacency x i from
      rfl, this]
    simp only [Matrix.mulVec, dotProduct]
    ring
  rw [hR, hL]
  have e₁ : (c ⬝ᵥ a') * (∑ g, G.skewAdjacency i g * b' g) =
      ∑ h, ∑ g, a' h * (c h * G.skewAdjacency i g * b' g) := by
    rw [dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => by ring
  have e₂ : (c ⬝ᵥ b') * (∑ h, a' h * G.skewAdjacency i h) =
      ∑ h, ∑ g, a' h * (c g * G.skewAdjacency i h * b' g) := by
    rw [dotProduct, mul_comm, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => by ring
  rw [e₁, e₂]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => by ring

variable {R : Type*} [CommRing R] [IsDomain R] (G : TriangleGluing E F) (q : Rˣ)

/-- The binomials of the exchange rule are binomials of the mutation. -/
theorem one_add_smul_fractionGen (i : E) (r : Rˣ) (m : ℤ) (h : r = q ^ (-(2 * m + 1))) :
    1 + (r : R) • G.fractionGen q i =
      toFractionRing q G.skewAdjacency (mutationFactor q G.skewAdjacency (Pi.single i 1) m) := by
  subst h
  rw [mutationFactor, map_add, map_one, map_smul]
  rfl

/-- The generators are non-zero. -/
theorem fractionGen_ne_zero (i : E) : G.fractionGen q i ≠ 0 :=
  toFractionRing_ne_zero _ _ (isUnit_monomial _ _ _).ne_zero

omit [IsDomain R] in
/-- Rewriting `(1 + r x⁻¹)⁻¹` as `(1 + r⁻¹ x)⁻¹ r⁻¹ x`. -/
theorem inv_one_add_smul_inv {D : Type*} [DivisionRing D] [Algebra R D] (r : Rˣ) (x : D)
    (hx : x ≠ 0) :
    (1 + (r : R) • x⁻¹)⁻¹ = (1 + ((r⁻¹ : Rˣ) : R) • x)⁻¹ * (((r⁻¹ : Rˣ) : R) • x) := by
  have h : 1 + (r : R) • x⁻¹ =
      ((r : R) • x⁻¹) * (1 + ((r⁻¹ : Rˣ) : R) • x) := by
    rw [mul_add, mul_one, smul_mul_smul_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_smul, inv_mul_cancel₀ hx, add_comm]
  rw [h, mul_inv_rev]
  congr 1
  refine inv_eq_of_mul_eq_one_right ?_
  rw [smul_mul_smul_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul,
    inv_mul_cancel₀ hx]

/-- A map with the values of the exchange rule, grouped by the entries of the row of the
exchanged edge, obeys the rule. -/
theorem isDiagonalExchangeMap_of_values [Fintype F] (G' : TriangleGluing E' F') (e : E' ≃ E)
    {i j k l m : E} (hsq : G.IsSquare i j k l m) (hf : G.IsFlip (G'.relabel e) i)
    (Φ : FractionRing q G'.skewAdjacency →ₐ[R] FractionRing q G.skewAdjacency)
    (yi : Φ (G'.fractionGen q (e.symm i)) = (G.fractionGen q i)⁻¹)
    (yfix : ∀ h, h ≠ i → j ≠ h → k ≠ h → l ≠ h → m ≠ h →
      Φ (G'.fractionGen q (e.symm h)) = G.fractionGen q h)
    (yneg : ∀ h, h ≠ i → k ≠ h → m ≠ h → G.skewAdjacency i h = -1 →
      Φ (G'.fractionGen q (e.symm h)) = (1 + (q : R) • G.fractionGen q i) * G.fractionGen q h)
    (yneg2 : ∀ h, h ≠ i → k ≠ h → m ≠ h → G.skewAdjacency i h = -2 →
      Φ (G'.fractionGen q (e.symm h)) = (1 + (q : R) • G.fractionGen q i) *
        (1 + (q : R) ^ 3 • G.fractionGen q i) * G.fractionGen q h)
    (ypos : ∀ h, h ≠ i → exchangeShift i k m h = 1 → G.skewAdjacency i h = 1 →
      Φ (G'.fractionGen q (e.symm h)) =
        (1 + (q : R) • (G.fractionGen q i)⁻¹)⁻¹ * G.fractionGen q h)
    (ymid : ∀ h, h ≠ i → exchangeShift i k m h = 1 → G.skewAdjacency i h = 0 →
      Φ (G'.fractionGen q (e.symm h)) = G.fractionGen q i * G.fractionGen q h)
    (ypos2 : ∀ h, h ≠ i → exchangeShift i k m h = 2 → G.skewAdjacency i h = 2 →
      Φ (G'.fractionGen q (e.symm h)) = (1 + (q : R) • (G.fractionGen q i)⁻¹)⁻¹ *
        (1 + (q : R) ^ 3 • (G.fractionGen q i)⁻¹)⁻¹ * G.fractionGen q h) :
    IsDiagonalExchangeMap G G' q e i Φ := by
  refine ⟨hf, fun j' k' l' m' hsq' => ?_⟩
  have row := skewAdjacency_row_of_square hsq
  obtain ⟨hj, hk, hl, hm⟩ := side_ne_of_square hsq
  obtain ⟨t₁, t₂, t₃, t₄⟩ := not_three_sides_of_square hsq
  rcases isSquare_unique hsq hsq' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals
    refine ⟨yi, fun h h₀ a b c d => yfix h h₀ (Ne.symm ?_) (Ne.symm ?_) (Ne.symm ?_) (Ne.symm ?_),
      fun n₁ n₂ n₃ n₄ n₅ n₆ =>
        ⟨yneg _ ?_ ?_ ?_ ?_, ypos _ ?_ ?_ ?_, yneg _ ?_ ?_ ?_ ?_, ypos _ ?_ ?_ ?_⟩,
      fun e₁ n₁ => ⟨yneg2 _ ?_ ?_ ?_ ?_, ypos _ ?_ ?_ ?_, ypos _ ?_ ?_ ?_⟩,
      fun e₁ n₁ => ⟨ymid _ ?_ ?_ ?_, yneg _ ?_ ?_ ?_ ?_, ypos _ ?_ ?_ ?_⟩,
      fun e₁ e₂ => ⟨yneg2 _ ?_ ?_ ?_ ?_, ypos2 _ ?_ ?_ ?_⟩,
      fun e₁ e₂ => ⟨ymid _ ?_ ?_ ?_, ymid _ ?_ ?_ ?_⟩,
      fun e₁ n₁ => ⟨yneg _ ?_ ?_ ?_ ?_, yneg _ ?_ ?_ ?_ ?_, ypos2 _ ?_ ?_ ?_⟩,
      fun e₁ n₁ => ⟨ymid _ ?_ ?_ ?_, ypos _ ?_ ?_ ?_, yneg _ ?_ ?_ ?_ ?_⟩,
      fun e₁ e₂ => ⟨ymid _ ?_ ?_ ?_, ymid _ ?_ ?_ ?_⟩⟩
    all_goals clear yfix yneg yneg2 ypos ymid ypos2 yi
    all_goals first
      | assumption
      | grind [exchangeShift]

/-- The map of skew fields along a diagonal exchange of `i` with sides `k, m`: the change of
lattice `exchangeExponent e i k m` followed by the mutation endomorphism at `e_i`. -/
noncomputable def exchangeHom (G' : TriangleGluing E' F') (e : E' ≃ E) {i k m : E} (hk : k ≠ i)
    (hm : m ≠ i)
    (hσ : ∀ h g, G'.skewAdjacency (e.symm h) (e.symm g) = G.skewAdjacency h g +
      exchangeShift i k m h * G.skewAdjacency i g - exchangeShift i k m g * G.skewAdjacency i h) :
    FractionRing q G'.skewAdjacency →ₐ[R] FractionRing q G.skewAdjacency :=
  (mutationAlgHom G.skewAdjacency_transpose (Pi.single i 1)
      (Pi.single_ne_zero_iff.2 one_ne_zero)).comp
    (mapFraction (exchangeExponent e i k m)
      (fun a b => congrArg (q ^ ·) (dotProduct_mulVec_exchangeExponent e i k m hσ a b))
      (exchangeExponent_injective e hk hm))

/-- The value of `exchangeHom` at a generator. -/
theorem exchangeHom_fractionGen (G' : TriangleGluing E' F') (e : E' ≃ E) {i k m : E} (hk : k ≠ i)
    (hm : m ≠ i)
    (hσ : ∀ h g, G'.skewAdjacency (e.symm h) (e.symm g) = G.skewAdjacency h g +
      exchangeShift i k m h * G.skewAdjacency i g - exchangeShift i k m g * G.skewAdjacency i h)
    (h : E) :
    G.exchangeHom q G' e hk hm hσ (G'.fractionGen q (e.symm h)) =
      mutationProd q G.skewAdjacency (Pi.single i 1) (G.skewAdjacency i h) *
        toFractionRing q _ (monomial q _ (Pi.single h 1 +
          Pi.single i (exchangeShift i k m h))) := by
  rw [exchangeHom, AlgHom.comp_apply, fractionGen, gen, mapFraction_monomial,
    exchangeExponent_single, mutationAlgHom_monomial]
  congr 2
  have hii : G.skewAdjacency i i = 0 := by simp [skewAdjacency]
  simp [Matrix.mulVec_add, Matrix.mulVec_single, hii]

/-- `exchangeHom` obeys the rule of the diagonal exchange. -/
theorem isDiagonalExchangeMap_exchangeHom [Fintype F] (G' : TriangleGluing E' F')
    (e : E' ≃ E) {i j k l m : E} (hsq : G.IsSquare i j k l m) (hf : G.IsFlip (G'.relabel e) i)
    (hσ : ∀ h g, G'.skewAdjacency (e.symm h) (e.symm g) = G.skewAdjacency h g +
      exchangeShift i k m h * G.skewAdjacency i g - exchangeShift i k m g * G.skewAdjacency i h)
    (hk : k ≠ i) (hm : m ≠ i) :
    IsDiagonalExchangeMap G G' q e i (G.exchangeHom q G' e hk hm hσ) := by
  set L := G.skewAdjacency
  set x := G.fractionGen q
  set ei : E → ℤ := Pi.single i 1
  have hii : L i i = 0 := by simp [L, skewAdjacency]
  let M := fun a => toFractionRing q L (monomial q L a)
  let P := mutationProd q L ei
  let Φ : FractionRing q G'.skewAdjacency →ₐ[R] FractionRing q L := G.exchangeHom q G' e hk hm hσ
  have val : ∀ h, Φ (G'.fractionGen q (e.symm h)) =
      P (L i h) * M (Pi.single h 1 + Pi.single i (exchangeShift i k m h)) :=
    G.exchangeHom_fractionGen q G' e hk hm hσ
  have hx0 := G.fractionGen_ne_zero q i
  have row : ∀ h, L i h = -(if j = h then 1 else 0) + (if k = h then 1 else 0) -
      (if l = h then 1 else 0) + (if m = h then 1 else 0) := skewAdjacency_row_of_square hsq
  have step : ∀ h, h ≠ i → ∀ n : ℤ, M (Pi.single h 1 + Pi.single i (n + 1)) =
      ((q ^ (-L i h) : Rˣ) : R) • (x i * M (Pi.single h 1 + Pi.single i n)) := fun h hh n => by
    have : x i * M (Pi.single h 1 + Pi.single i n) =
        ((q ^ L i h : Rˣ) : R) • M (Pi.single h 1 + Pi.single i (n + 1)) := by
      simp only [x, M, fractionGen, gen]
      rw [← map_mul, monomial_mul_monomial, map_smul]
      congr 3
      · simp [Matrix.mulVec_add, hii, Matrix.mulVec_single, L]
      · rw [Pi.single_add]; abel
    rw [this, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      one_smul]
  have m0 : ∀ h, M (Pi.single h 1) = x h := fun h => rfl
  have m1 : ∀ h, h ≠ i → M (Pi.single h 1 + Pi.single i 1) =
      ((q ^ (-L i h) : Rˣ) : R) • (x i * x h) := fun h hh => by
    simpa [m0] using step h hh 0
  have pneg1 : P (-1) = 1 + (q : R) • x i := by
    rw [G.one_add_smul_fractionGen q i q (-1) (by simp)]
    change mutationNeg q L ei 1 = _
    simp [mutationNeg]
    rfl
  have pneg2 : P (-2) = (1 + (q : R) • x i) * (1 + (q : R) ^ 3 • x i) := by
    rw [G.one_add_smul_fractionGen q i q (-1) (by simp), ← Units.val_pow_eq_pow_val,
      G.one_add_smul_fractionGen q i (q ^ 3) (-2) (by norm_num)]
    change mutationNeg q L ei 2 = _
    simp [mutationNeg]
    rfl
  have p1 : P 1 = (1 + ((q⁻¹ : Rˣ) : R) • x i)⁻¹ := by
    rw [G.one_add_smul_fractionGen q i q⁻¹ 0 (by simp)]
    change mutationPos q L ei 1 = _
    simp [mutationPos]
    rfl
  have hk1 : P 1 * (((q⁻¹ : Rˣ) : R) • x i) = (1 + (q : R) • (x i)⁻¹)⁻¹ := by
    rw [p1, inv_one_add_smul_inv q (x i) hx0]
  have hk3 : P 2 * ((((q ^ 4)⁻¹ : Rˣ) : R) • (x i * x i)) =
      (1 + (q : R) • (x i)⁻¹)⁻¹ * (1 + (q : R) ^ 3 • (x i)⁻¹)⁻¹ := by
    have p2 : P 2 = P 1 * (1 + (((q ^ 3)⁻¹ : Rˣ) : R) • x i)⁻¹ := by
      rw [G.one_add_smul_fractionGen q i (q ^ 3)⁻¹ 1 (by norm_num)]
      rfl
    rw [← hk1, ← Units.val_pow_eq_pow_val, inv_one_add_smul_inv (q ^ 3) (x i) hx0, p2]
    have hc : Commute (x i) (1 + (((q ^ 3)⁻¹ : Rˣ) : R) • x i)⁻¹ :=
      ((Commute.one_right _).add_right ((Commute.refl _).smul_right _)).inv_right₀
    simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    · rw [← Units.val_mul, ← mul_inv, ← pow_succ]
    · rw [← mul_assoc (x i), hc.eq, mul_assoc]
  have hci : exchangeShift i k m i = -2 := by simp [exchangeShift, hk, hm]
  have yi : Φ (G'.fractionGen q (e.symm i)) = (x i)⁻¹ := by
    rw [val, hci, hii, ← Pi.single_add]
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    simp only [x, P, M, fractionGen, gen, mutationProd_zero, one_mul]
    rw [← map_mul, monomial_mul_monomial, map_smul, Matrix.mulVec_single, single_dotProduct]
    norm_num [hii, ← Pi.single_add, L, skewAdjacency]
  have yfix : ∀ h, h ≠ i → j ≠ h → k ≠ h → l ≠ h → m ≠ h →
      Φ (G'.fractionGen q (e.symm h)) = x h := fun h hi₀ a b c d => by
    rw [val, row h]
    simp [exchangeShift, P, a, b, c, d, hi₀.symm, m0]
  have yneg : ∀ h, h ≠ i → k ≠ h → m ≠ h → L i h = -1 →
      Φ (G'.fractionGen q (e.symm h)) = (1 + (q : R) • x i) * x h := fun h hi₀ a b hL => by
    rw [val, hL, pneg1]
    simp [exchangeShift, a, b, hi₀.symm, m0]
  have yneg2 : ∀ h, h ≠ i → k ≠ h → m ≠ h → L i h = -2 →
      Φ (G'.fractionGen q (e.symm h)) = (1 + (q : R) • x i) * (1 + (q : R) ^ 3 • x i) * x h :=
    fun h hi₀ a b hL => by
    rw [val, hL, pneg2]
    simp [exchangeShift, a, b, hi₀.symm, m0]
  have ypos : ∀ h, h ≠ i → exchangeShift i k m h = 1 → L i h = 1 →
      Φ (G'.fractionGen q (e.symm h)) = (1 + (q : R) • (x i)⁻¹)⁻¹ * x h := fun h hi₀ a hL => by
    rw [val, hL, a, m1 h hi₀, hL, ← hk1, zpow_neg, zpow_one, mul_assoc, smul_mul_assoc]
  have ymid : ∀ h, h ≠ i → exchangeShift i k m h = 1 → L i h = 0 →
      Φ (G'.fractionGen q (e.symm h)) = x i * x h := fun h hi₀ a hL => by
    rw [val, hL, a, m1 h hi₀, hL]
    simp [P]
  have ypos2 : ∀ h, h ≠ i → exchangeShift i k m h = 2 → L i h = 2 →
      Φ (G'.fractionGen q (e.symm h)) =
        (1 + (q : R) • (x i)⁻¹)⁻¹ * (1 + (q : R) ^ 3 • (x i)⁻¹)⁻¹ * x h := fun h hi₀ a hL => by
    rw [val, hL, a, show (2 : ℤ) = 1 + 1 from rfl, step h hi₀ 1, m1 h hi₀, hL,
      show (1 + 1 : ℤ) = 2 from rfl, ← hk3]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 2
  exact G.isDiagonalExchangeMap_of_values q G' e hsq hf Φ yi yfix yneg yneg2 ypos ymid ypos2

/-- A map obeying the rule of the diagonal exchange exists as soon as the skew matrix changes as it
should. -/
theorem exists_isDiagonalExchangeMap_of_skewAdjacency [Fintype F] (G' : TriangleGluing E' F')
    (e : E' ≃ E) {i j k l m : E} (hsq : G.IsSquare i j k l m) (hf : G.IsFlip (G'.relabel e) i)
    (hσ : ∀ h g, G'.skewAdjacency (e.symm h) (e.symm g) = G.skewAdjacency h g +
      exchangeShift i k m h * G.skewAdjacency i g - exchangeShift i k m g * G.skewAdjacency i h) :
    ∃ Φ : FractionRing q G'.skewAdjacency →ₐ[R] FractionRing q G.skewAdjacency,
      IsDiagonalExchangeMap G G' q e i Φ :=
  ⟨_, G.isDiagonalExchangeMap_exchangeHom q G' e hsq hf hσ (side_ne_of_square hsq).2.1
    (side_ne_of_square hsq).2.2.2⟩

omit [Fintype E'] [DecidableEq E'] in
/-- The coordinate change exists for every diagonal exchange. -/
theorem exists_isDiagonalExchangeMap [Fintype F] [Fintype F'] {G' : TriangleGluing E F'} {i : E}
    (h : IsFlip G G' i) :
    ∃ Φ : FractionRing q G'.skewAdjacency →ₐ[R] FractionRing q G.skewAdjacency,
      IsDiagonalExchangeMap G G' q (Equiv.refl E) i Φ := by
  obtain ⟨j, k, l, m, T₁, T₂, π, hne, h₁, h₂, h₁', h₂', hf⟩ := h
  exact G.exists_isDiagonalExchangeMap_of_skewAdjacency q G' (Equiv.refl E)
    ⟨T₁, T₂, hne, h₁, h₂⟩ ⟨j, k, l, m, T₁, T₂, π, hne, h₁, h₂, h₁', h₂', hf⟩
    (skewAdjacency_of_exchange G' π hne h₁ h₂ h₁' h₂' hf)

end Canon.TriangleGluing
