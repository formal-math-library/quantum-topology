/-
The twist sum of a cusp modulo a prime.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Twist.Saddle

/-!
# The twist sum modulo a prime

A point over the saddle in a field of characteristic `ℓ` at which the root of the saddle
polynomial is simple and no factor of a symbol vanishes lifts to the Witt vectors.  So if the twist
sum is not zero there it is not zero at any point over the saddle in characteristic zero.

## Main results

* `VolumeConjecture.ModularityAux.cuspTwist_ne_zero_of_modular`: the criterion.
* `VolumeConjecture.ModularityAux.cuspTwist_saddle_ne_zero_of_modular`: the same at every cusp.
-/

noncomputable section

open Finset Polynomial VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {D : DilogData n} {f : ℤ[X]} {P Q : Fin n → ℤ[X]}

/-- Elements `x` and `y` are related if one element of `A` lifts both. -/
def IsLiftPair {A E k : Type*} [CommRing A] [CommRing E] [CommRing k] (φ : A →+* E)
    (ψ : A →+* k) (x : E) (y : k) : Prop :=
  ∃ a : A, φ a = x ∧ ψ a = y

section

variable {A E k : Type*} [CommRing A] [Field E] [Field k] {φ : A →+* E} {ψ : A →+* k}

theorem IsLiftPair.of_mem (a : A) : IsLiftPair φ ψ (φ a) (ψ a) :=
  ⟨a, rfl, rfl⟩

theorem IsLiftPair.one : IsLiftPair φ ψ 1 1 :=
  ⟨1, map_one φ, map_one ψ⟩

theorem IsLiftPair.neg_one : IsLiftPair φ ψ (-1) (-1) :=
  ⟨-1, by simp, by simp⟩

theorem IsLiftPair.sub {x x' : E} {y y' : k} (h : IsLiftPair φ ψ x y)
    (h' : IsLiftPair φ ψ x' y') : IsLiftPair φ ψ (x - x') (y - y') := by
  obtain ⟨a, rfl, rfl⟩ := h
  obtain ⟨b, rfl, rfl⟩ := h'
  exact ⟨a - b, map_sub φ a b, map_sub ψ a b⟩

theorem IsLiftPair.mul {x x' : E} {y y' : k} (h : IsLiftPair φ ψ x y)
    (h' : IsLiftPair φ ψ x' y') : IsLiftPair φ ψ (x * x') (y * y') := by
  obtain ⟨a, rfl, rfl⟩ := h
  obtain ⟨b, rfl, rfl⟩ := h'
  exact ⟨a * b, map_mul φ a b, map_mul ψ a b⟩

theorem IsLiftPair.prod {ι : Type*} (s : Finset ι) {x : ι → E} {y : ι → k}
    (h : ∀ i, IsLiftPair φ ψ (x i) (y i)) : IsLiftPair φ ψ (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  choose a ha ha' using h
  exact ⟨∏ i ∈ s, a i, by simp [ha], by simp [ha']⟩

theorem IsLiftPair.sum {ι : Type*} (s : Finset ι) {x : ι → E} {y : ι → k}
    (h : ∀ i, IsLiftPair φ ψ (x i) (y i)) : IsLiftPair φ ψ (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  choose a ha ha' using h
  exact ⟨∑ i ∈ s, a i, by simp [ha], by simp [ha']⟩

variable (hψ : ∀ a, ψ a ≠ 0 → IsUnit a)

include hψ in
theorem IsLiftPair.inv {x : E} {y : k} (h : IsLiftPair φ ψ x y) (hy : y ≠ 0) :
    IsLiftPair φ ψ x⁻¹ y⁻¹ := by
  obtain ⟨a, rfl, rfl⟩ := h
  obtain ⟨u, rfl⟩ := hψ a hy
  exact ⟨↑u⁻¹, by rw [← map_units_inv], by rw [← map_units_inv]⟩

include hψ in
theorem IsLiftPair.zpow {x : E} {y : k} (h : IsLiftPair φ ψ x y) (hy : y ≠ 0) (m : ℤ) :
    IsLiftPair φ ψ (x ^ m) (y ^ m) := by
  have hp : ∀ {a : E} {b : k}, IsLiftPair φ ψ a b → ∀ j : ℕ, IsLiftPair φ ψ (a ^ j) (b ^ j) := by
    rintro _ _ ⟨c, rfl, rfl⟩ j
    exact ⟨c ^ j, map_pow φ c j, map_pow ψ c j⟩
  obtain ⟨j, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using hp h j
  · simpa using hp (h.inv hψ hy) j

include hψ in
theorem IsLiftPair.twistProduct {ζ w : E} {ζ' w' : k} (hζ : IsLiftPair φ ψ ζ ζ') (hζ' : ζ' ≠ 0)
    (hw : IsLiftPair φ ψ w w') (hne : ∀ t : ℤ, 1 - w' * ζ' ^ t ≠ 0) (lo r : ℤ) :
    IsLiftPair φ ψ (ModularityAux.twistProduct ζ w lo r)
      (ModularityAux.twistProduct ζ' w' lo r) := by
  have hfac : ∀ t : ℤ, IsLiftPair φ ψ (1 - w * ζ ^ t) (1 - w' * ζ' ^ t) := fun t =>
    IsLiftPair.one.sub (hw.mul (hζ.zpow hψ hζ' t))
  rw [ModularityAux.twistProduct, ModularityAux.twistProduct, div_eq_mul_inv, div_eq_mul_inv]
  exact (IsLiftPair.prod _ fun t => hfac _).mul
    ((IsLiftPair.prod _ fun t => hfac _).inv hψ (prod_ne_zero_iff.2 fun _ _ => hne _))

include hψ in
theorem IsLiftPair.cuspTwist {c : ℕ} {ζ : E} {ζ' : k} {θ : Fin n → E} {θ' : Fin n → k}
    (hζ : IsLiftPair φ ψ ζ ζ') (hθ : ∀ i, IsLiftPair φ ψ (θ i) (θ' i))
    (hζ' : IsPrimitiveRoot ζ' c) (hc : c ≠ 0) (hθ' : ∀ i, θ' i ≠ 0)
    (hne : ∀ j, (∏ i, θ' i ^ (D.term j).coeff i) ^ c ≠ 1) :
    IsLiftPair φ ψ (ModularityAux.cuspTwist D c ζ θ) (ModularityAux.cuspTwist D c ζ' θ') := by
  refine IsLiftPair.sum _ fun σ => ?_
  exact (((IsLiftPair.neg_one.zpow hψ (neg_ne_zero.2 one_ne_zero) _).mul
    (hζ.zpow hψ (hζ'.ne_zero hc) _)).mul
    (IsLiftPair.prod _ fun i => (hθ i).zpow hψ (hθ' i) _)).mul
      (IsLiftPair.prod _ fun j => (IsLiftPair.twistProduct hψ hζ (hζ'.ne_zero hc)
        (IsLiftPair.prod _ fun i => (hθ i).zpow hψ (hθ' i) _)
        (one_sub_mul_zpow_ne_zero hζ' (hne j)) _ _).zpow hψ
        (twistProduct_ne_zero hζ' (hne j) _ _) _)

end

/-- A non-zero twist sum at a point over the saddle modulo a prime keeps the twist sum from
vanishing at every point over the saddle in characteristic zero. -/
theorem cuspTwist_ne_zero_of_modular {L : Type*} [Field L] [CharZero L] (hD : HasRootPhase D)
    (hlin : ∀ i, D.lin i = -D.linN i) (hf : f.Monic) (hirr : Irreducible f)
    (hp : ∀ p : ℕ, ∀ _ : Fact p.Prime, ∃ r : AlgebraicClosure (ZMod p),
      aeval r f = 0 ∧ aeval r (derivative f) ≠ 0)
    {c : ℕ} {α ζ : L} {θ : Fin n → L} (h : IsSaddleTuple f P Q c α ζ θ)
    (hcrit : IsCriticalPower D fun i => θ i ^ c)
    {ℓ : ℕ} [Fact ℓ.Prime] {k : Type*} [Field k] [CharP k ℓ] {r η : k} {t : Fin n → k}
    (hm : IsSaddleTuple f P Q c r η t) (hsimple : aeval r (derivative f) ≠ 0)
    (ht : ∀ i, t i ≠ 0) (hsym : ∀ j, ∏ i, (t i ^ c) ^ (D.term j).coeff i ≠ 1)
    (hne : cuspTwist D c η t ≠ 0) : cuspTwist D c ζ θ ≠ 0 := by
  let K := AlgebraicClosure k
  let ι : k →+* K := algebraMap k K
  have : CharP K ℓ := charP_of_injective_ringHom ι.injective ℓ
  let W := WittVector ℓ K
  let E := FractionRing W
  let Ω := AlgebraicClosure E
  have : CharZero W := WittVector.charZero
  have hmap : ∀ (x : k) (g : ℤ[X]), ι (aeval x g) = aeval (ι x) g := fun x g => by
    rw [aeval_def, aeval_def, hom_eval₂]
    congr 1
  have hc0 : c ≠ 0 := hm.pos.ne'
  have hζ0 : ι η ≠ 0 := (map_ne_zero ι).2 (hm.primitive.ne_zero hc0)
  have hℓc : ¬ℓ ∣ c := fun hd => by
    obtain ⟨m, rfl⟩ := hd
    have h1 := hm.primitive.pow_eq_one
    rw [mul_comm, pow_mul] at h1
    have h2 : (η ^ m - 1) ^ ℓ = 0 := by rw [sub_pow_char, h1, one_pow, sub_self]
    have h3 : η ^ m = 1 := sub_eq_zero.1 (eq_zero_of_pow_eq_zero h2)
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hc0 (by simp [h])
    have := Nat.le_of_dvd hm0 ((hm.primitive.pow_eq_one_iff_dvd m).1 h3)
    have := (Fact.out : ℓ.Prime).two_le
    nlinarith
  obtain ⟨x, hx, hxr⟩ := WittVector.exists_root_of_simpleRoot (p := ℓ) hf
    (r := ι r) ((hmap r f).symm.trans (by rw [hm.root, map_zero]))
    (fun h0 => (map_ne_zero ι).2 hsimple ((hmap r _).trans h0))
  have hcoeff : ∀ g : ℤ[X], WittVector.constantCoeff (aeval x g) = ι (aeval r g) := fun g => by
    rw [hmap, ← hxr, aeval_def, aeval_def, hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  have hden : ∀ i, IsUnit (aeval x (Q i)) := fun i => WittVector.isUnit_of_coeff_zero_ne_zero _
    (by
      change WittVector.constantCoeff _ ≠ 0
      rw [hcoeff]
      exact (map_ne_zero ι).2 (hm.den_ne_zero i))
  choose q hq using fun i => (hden i).exists_right_inv
  have hlift : ∀ i, ∃ y : W, y ^ c = aeval x (P i) * q i ∧
      WittVector.constantCoeff y = ι (t i) := fun i => by
    have hq' : ι (aeval r (Q i)) * WittVector.constantCoeff (q i) = 1 := by
      rw [← hcoeff, ← map_mul, hq, map_one]
    have hres : WittVector.constantCoeff (aeval x (P i) * q i) = ι (t i) ^ c := by
      rw [map_mul, hcoeff, ← map_pow, hm.pow_eq, map_div₀, eq_div_iff
        ((map_ne_zero ι).2 (hm.den_ne_zero i)), mul_assoc, mul_comm (WittVector.constantCoeff _),
        hq', mul_one]
    obtain ⟨y, hy, hy'⟩ := WittVector.exists_isRoot_of_simpleRoot (p := ℓ)
      (g := X ^ c - C (aeval x (P i) * q i)) (monic_X_pow_sub_C _ hc0)
      (r := ι (t i)) (by
        rw [IsRoot, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow,
          eval_X, eval_C, hres, sub_self])
      (by
        simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, derivative_sub,
          derivative_X_pow, derivative_C, sub_zero, IsRoot, eval_mul, eval_C, eval_pow, eval_X]
        exact mul_ne_zero (fun h0 => hℓc ((CharP.cast_eq_zero_iff K ℓ c).1 h0))
          (pow_ne_zero _ ((map_ne_zero ι).2 (ht i))))
    exact ⟨y, sub_eq_zero.1 (by simpa [IsRoot] using hy), hy'⟩
  choose y hy hy' using hlift
  let φ : W →+* Ω := (algebraMap E Ω).comp (algebraMap W E)
  have hφ : Function.Injective φ :=
    (algebraMap E Ω).injective.comp (IsFractionRing.injective W E)
  have : CharZero Ω := charZero_of_injective_ringHom hφ
  let : Algebra ℤ Ω := Ring.toIntAlgebra Ω
  have hφmap : ∀ g : ℤ[X], φ (aeval x g) = aeval (φ x) g := fun g => by
    rw [aeval_def, aeval_def, hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  have hz : WittVector.constantCoeff (WittVector.teichmuller ℓ (ι η)) = ι η :=
    WittVector.teichmuller_coeff_zero ℓ _
  have hΩ : IsSaddleTuple f P Q c (φ x) (φ (WittVector.teichmuller ℓ (ι η))) fun i => φ (y i) := by
    refine ⟨(hφmap f).symm.trans (by rw [hx, map_zero]), hm.pos, ?_, fun i => ?_, fun i => ?_⟩
    · exact ((hm.primitive.map_of_injective ι.injective).map_of_injective
        (Function.LeftInverse.injective (g := fun a : W => a.coeff 0) fun a =>
          WittVector.teichmuller_coeff_zero ℓ a)).map_of_injective hφ
    · exact fun h0 => ((hden i).map φ).ne_zero ((hφmap (Q i)).trans h0)
    · refine Eq.trans ?_ (congrArg₂ (· / ·) (hφmap (P i)) (hφmap (Q i)))
      rw [← map_pow, hy, map_mul, eq_div_iff ((hden i).map φ).ne_zero,
        mul_assoc, ← map_mul φ (q i), mul_comm (q i), hq, map_one, mul_one]
  refine cuspTwist_ne_zero_transfer hD hlin hf hirr hp h hcrit hΩ fun hS => ?_
  have hfac : ∀ j, (∏ i, ι (t i) ^ (D.term j).coeff i) ^ c ≠ 1 := fun j h0 => by
    refine hsym j (ι.injective ?_)
    rw [← monomial_pow, map_one, ← h0, map_pow, map_prod]
    simp
  obtain ⟨a, ha, ha'⟩ := IsLiftPair.cuspTwist (D := D) (φ := φ)
    (ψ := WittVector.constantCoeff) (c := c)
    (fun a ha => WittVector.isUnit_of_coeff_zero_ne_zero a ha) ⟨_, rfl, hz⟩
    (fun i => ⟨y i, rfl, hy' i⟩) (hm.primitive.map_of_injective ι.injective) hc0
    (fun i => (map_ne_zero ι).2 (ht i)) hfac
  rw [hS, map_eq_zero_iff φ hφ] at ha
  rw [ha, map_zero, ← map_cuspTwist] at ha'
  exact hne ((map_eq_zero ι).1 ha'.symm)

/-- The twist sum at every cusp `a / c` is non-zero if it is at one point over the saddle modulo a
prime `ℓ`. -/
theorem cuspTwist_saddle_ne_zero_of_modular {z : Fin n → ℂ} (hz : IsAlgebraicSaddle D f P Q z)
    {a : ℤ} {c : ℕ} (hc : 0 < c) (hac : IsCoprime a c) {ℓ : ℕ} [Fact ℓ.Prime] {r η : ZMod ℓ}
    {t : Fin n → ZMod ℓ} (hm : IsSaddleTuple f P Q c r η t)
    (hsimple : aeval r (derivative f) ≠ 0) (ht : ∀ i, t i ≠ 0)
    (hsym : ∀ j, ∏ i, (t i ^ c) ^ (D.term j).coeff i ≠ 1)
    (hne : cuspTwist D c η t ≠ 0) :
    cuspTwist D c (Complex.exp (-(2 * π * Complex.I * a / c)))
      (fun i => Complex.exp (2 * π * Complex.I * z i / c)) ≠ 0 := by
  obtain ⟨α, hα, hQ, hu⟩ := hz.exists_root
  exact cuspTwist_ne_zero_of_modular hz.rootPhase hz.lin_eq hz.monic hz.irreducible hz.simpleRoot
    (isSaddleTuple_exp hα hQ hu hc (isPrimitiveRoot_exp_neg hc hac))
    (critical_exp_pow hz.rootPhase hz.critical hz.symbol_ne_one hc) hm hsimple ht hsym hne

end VolumeConjecture.ModularityAux

end
