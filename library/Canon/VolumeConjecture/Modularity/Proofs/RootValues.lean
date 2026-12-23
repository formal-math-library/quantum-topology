import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesExponents
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.RootOfUnity
import Canon.Other.Proofs.QuantumInvariant.HabiroRing
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Values
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Values of the coloured Jones polynomial at every primitive root

The coloured Jones polynomial of a knot in colour `N` involves only powers of `q = T⁴`, with
integral coefficients, and the primitive roots of order `N` are conjugate over `ℚ`.  So a formula
for its value at `q = exp (-2πi/N)` by a rational expression in the root gives the values at all
primitive roots of order `N`, in particular the function of a rational number `x` whose value is
that at `T = exp (2πix/4)`.

## Main definitions

* `VolumeConjecture.ModularityAux.rootAlgebra`: the functions of a primitive root of order `N`
  that are rational polynomials in it.

## Main results

* `VolumeConjecture.ModularityAux.eq_of_mem_rootAlgebra`: two such functions that agree at one
  root agree at every root.
* `VolumeConjecture.ModularityAux.eval₂_ofLink_eq_of_mem_rootAlgebra`: the values at all roots
  from the one at `exp (-2πi/N)`.
* `VolumeConjecture.ModularityAux.eval₂_ofLink_exp_eq`: the values at the rational numbers.
-/

noncomputable section

open scoped Manifold Real

open Complex LaurentPolynomial

namespace VolumeConjecture.ModularityAux

open Canon (qPochhammer bracketQInt)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

variable {N : ℕ}

/-- The primitive roots of unity of order `N`. -/
abbrev PrimitiveRoot (N : ℕ) : Type := {z : ℂ // IsPrimitiveRoot z N}

/-- The functions of a primitive root of order `N` that are rational polynomials in it. -/
def rootAlgebra (N : ℕ) : Subalgebra ℚ (PrimitiveRoot N → ℂ) :=
  (Polynomial.aeval (R := ℚ) fun z : PrimitiveRoot N => z.1).range

/-- A function is in the algebra when it is given by one rational polynomial. -/
theorem mem_rootAlgebra_iff {F : PrimitiveRoot N → ℂ} :
    F ∈ rootAlgebra N ↔
      ∃ p : Polynomial ℚ, ∀ z : PrimitiveRoot N, Polynomial.aeval z.1 p = F z := by
  simp [rootAlgebra, funext_iff, Polynomial.aeval_pi_apply]

/-- A rational polynomial that vanishes at one primitive root vanishes at all of them. -/
theorem aeval_eq_zero_of_isPrimitiveRoot (hN : 0 < N) {z w : ℂ} (hz : IsPrimitiveRoot z N)
    (hw : IsPrimitiveRoot w N) {p : Polynomial ℚ} (h : Polynomial.aeval z p = 0) :
    Polynomial.aeval w p = 0 :=
  minpoly.dvd_iff.1 <| by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hw hN,
      Polynomial.cyclotomic_eq_minpoly_rat hz hN]
    exact minpoly.dvd ℚ z h

/-- Two functions in the algebra that agree at one root agree at every root. -/
theorem eq_of_mem_rootAlgebra (hN : 0 < N) {F G : PrimitiveRoot N → ℂ} (hF : F ∈ rootAlgebra N)
    (hG : G ∈ rootAlgebra N) {z₀ : PrimitiveRoot N} (h : F z₀ = G z₀) : F = G := by
  obtain ⟨p, hp⟩ := mem_rootAlgebra_iff.1 (sub_mem hF hG)
  funext z
  refine sub_eq_zero.1 ((hp z).symm.trans ?_)
  exact aeval_eq_zero_of_isPrimitiveRoot hN z₀.2 z.2 ((hp z₀).trans (sub_eq_zero.2 h))

/-- The root is in the algebra. -/
theorem self_mem_rootAlgebra : (fun z : PrimitiveRoot N => z.1) ∈ rootAlgebra N :=
  mem_rootAlgebra_iff.2 ⟨Polynomial.X, fun z => Polynomial.aeval_X z.1⟩

/-- The algebra is closed under inverses. -/
theorem inv_mem_rootAlgebra (hN : 0 < N) {F : PrimitiveRoot N → ℂ} (hF : F ∈ rootAlgebra N) :
    F⁻¹ ∈ rootAlgebra N := by
  obtain ⟨p, hp⟩ := mem_rootAlgebra_iff.1 hF
  refine mem_rootAlgebra_iff.2 ?_
  by_cases hd : Polynomial.cyclotomic N ℚ ∣ p
  · refine ⟨0, fun z => ?_⟩
    have h : Polynomial.aeval z.1 p = 0 :=
      minpoly.dvd_iff.1 (Polynomial.cyclotomic_eq_minpoly_rat z.2 hN ▸ hd)
    simp [← hp z, h]
  · obtain ⟨a, b, hab⟩ :=
      ((Polynomial.cyclotomic.irreducible_rat hN).coprime_iff_not_dvd.2 hd).symm
    refine ⟨a, fun z => ?_⟩
    have h := congrArg (Polynomial.aeval z.1) hab
    rw [Polynomial.cyclotomic_eq_minpoly_rat z.2 hN] at h
    simp only [map_add, map_mul, map_one, minpoly.aeval, mul_zero, add_zero, hp z] at h
    rw [Pi.inv_apply]
    exact eq_inv_of_mul_eq_one_left h

/-- Integral powers are in the algebra. -/
theorem zpow_mem_rootAlgebra (hN : 0 < N) {F : PrimitiveRoot N → ℂ} (hF : F ∈ rootAlgebra N)
    (k : ℤ) : F ^ k ∈ rootAlgebra N := by
  rcases k with k | k
  · simpa using pow_mem hF k
  · rw [zpow_negSucc]
    exact inv_mem_rootAlgebra hN (pow_mem hF _)

/-- Quotients are in the algebra. -/
theorem div_mem_rootAlgebra (hN : 0 < N) {F G : PrimitiveRoot N → ℂ} (hF : F ∈ rootAlgebra N)
    (hG : G ∈ rootAlgebra N) : F / G ∈ rootAlgebra N :=
  div_eq_mul_inv F G ▸ mul_mem hF (inv_mem_rootAlgebra hN hG)

/-- The q-Pochhammer symbol of a member is in the algebra. -/
theorem qPochhammer_mem_rootAlgebra {F : PrimitiveRoot N → ℂ} (hF : F ∈ rootAlgebra N) (n : ℕ) :
    (fun z => qPochhammer (F z) n) ∈ rootAlgebra N := by
  have h : (fun z => qPochhammer (F z) n) = qPochhammer F n := by
    funext z
    simp [qPochhammer, Finset.prod_apply]
  rw [h, qPochhammer]
  exact prod_mem fun r _ => sub_mem (one_mem _) (pow_mem hF _)

/-- The reduced coloured Jones polynomial of a knot diagram involves only powers of `T⁴`. -/
theorem four_dvd_of_coeff_ne_zero {D : Canon.LinkDiagram} (hk : D.IsKnotDiagram) (hP : D.IsPlanar)
    (hN : 1 ≤ N) {p : ℤ[T;T⁻¹]} (hp : D.coloredJones N = p * bracketQInt N) {e : ℤ}
    (he : p.coeff e ≠ 0) : (4 : ℤ) ∣ e := by
  classical
  -- `p₁` collects the exponents that four does not divide, `c` is the class of `[N]`.
  set p₁ : ℤ[T;T⁻¹] := .ofCoeff (p.coeff.filter fun j => ¬(4 : ℤ) ∣ j) with hp₁
  set c : ℤ := 2 * ((N : ℤ) - 1)
  have hQ : ∀ j ∈ (bracketQInt (N : ℤ)).coeff.support, (4 : ℤ) ∣ j - c := by
    intro j hj
    rw [Canon.LinkDiagram.bracketQInt_natCast, AddMonoidAlgebra.coeff_sum] at hj
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hj)
    rw [T, AddMonoidAlgebra.coeff_single] at hi
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hi)]
    exact ⟨-i, by ring⟩
  have hsup : ∀ (r : ℤ[T;T⁻¹]) (j : ℤ), (r * bracketQInt N).coeff j ≠ 0 →
      ∃ a, r.coeff a ≠ 0 ∧ (4 : ℤ) ∣ j - c - a := fun r j hj => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1
      (AddMonoidAlgebra.support_coeff_mul_subset r _ (Finsupp.mem_support_iff.2 hj))
    refine ⟨a, Finsupp.mem_support_iff.1 ha, ?_⟩
    simpa [show a + b - c - a = b - c by ring] using hQ b hb
  have hzero : p₁ * bracketQInt N = 0 := by
    ext j
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra hj
    obtain ⟨a, ha, hd⟩ := hsup p₁ j hj
    have ha4 : ¬(4 : ℤ) ∣ a := fun h => ha (by simp [hp₁, h])
    have hj4 : ¬(4 : ℤ) ∣ j - c := fun h => ha4 (by simpa using dvd_sub h hd)
    have h0 : (D.coloredJones N).coeff j = 0 :=
      Canon.LinkDiagram.coeff_coloredJones_eq_zero hk hP _ hj4
    have hrest : ((p - p₁) * bracketQInt N).coeff j = 0 := by
      by_contra h
      obtain ⟨a', ha', hd'⟩ := hsup _ j h
      have : (4 : ℤ) ∣ a' := by
        by_contra h4
        exact ha' (by simp [hp₁, h4])
      exact hj4 (by simpa using dvd_add hd' this)
    rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← hp, h0, zero_sub,
      neg_eq_zero] at hrest
    exact hj hrest
  by_contra h4
  refine he ?_
  have := congrArg (fun r : ℤ[T;T⁻¹] => r.coeff e)
    ((mul_eq_zero.1 hzero).resolve_right (Canon.bracketQInt_ne_zero hN))
  simpa [hp₁, h4] using this

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The value at every primitive root is that of one rational polynomial at `T⁻⁴`. -/
theorem exists_eval₂_ofLink_eq_mem_rootAlgebra (hK : K₀.toSphere.IsotopicB K) (hN : 1 ≤ N) :
    ∃ R : ℂ → ℂ, (fun z : PrimitiveRoot N => R z.1) ∈ rootAlgebra N ∧
      ∀ u : ℂˣ, eval₂ (Int.castRingHom ℂ) u (ColoredJones.ofLink K N) = R ((u : ℂ) ^ 4)⁻¹ := by
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K₀
  have hD := hw.closureDiagram_represents
  have hk : (Canon.BraidWord.closureDiagram w).IsKnotDiagram := hD.isKnotDiagram_iff.2 rfl
  obtain ⟨p, hp⟩ := Canon.LinkDiagram.bracketQInt_dvd_coloredJones hk hD.isPlanar hN
  have hp' := hp.trans (mul_comm _ p)
  refine ⟨fun z => ∑ e ∈ p.coeff.support, (p.coeff e : ℂ) * z ^ (-(e / 4)), ?_, fun u => ?_⟩
  · convert sum_mem (t := p.coeff.support)
      (f := fun e (z : PrimitiveRoot N) => (p.coeff e : ℂ) * z.1 ^ (-(e / 4)))
      (fun e _ => mul_mem (intCast_mem (rootAlgebra N) (p.coeff e))
        (zpow_mem_rootAlgebra (by omega) self_mem_rootAlgebra (-(e / 4)))) using 1
    funext z
    simp [Finset.sum_apply]
  · have hu : u = Units.mk0 (exp (4 * log (u : ℂ) / 4)) (exp_ne_zero _) := Units.ext <| by
      rw [Units.val_mk0, mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0), exp_log u.ne_zero]
    conv_lhs => rw [hu, ColoredJones.eval₂_ofLink_eq_reducedColoredJonesValue hK hD (by omega),
      Canon.LinkDiagram.reducedColoredJonesValue_eq_eval hk hN hp', ← hu]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [single_eq_C_mul_T, eval₂_C_mul_T, Units.val_zpow_eq_zpow_val, inv_zpow', neg_neg,
      ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat,
      Int.mul_ediv_cancel' (four_dvd_of_coeff_ne_zero hk hD.isPlanar hN hp'
        (Finsupp.mem_support_iff.1 he))]
    rfl

/-- **The values at all primitive roots.** A formula by a rational expression in the root for the
value at `T = exp (-2πi/(4N))` holds at every `T` whose fourth power is a primitive root. -/
theorem eval₂_ofLink_eq_of_mem_rootAlgebra (hK : K₀.toSphere.IsotopicB K) (hN : 1 ≤ N)
    {G : ℂ → ℂ} (hG : (fun z : PrimitiveRoot N => G z.1) ∈ rootAlgebra N)
    (h₀ : eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (-(2 * π * I) / N / 4)) (exp_ne_zero _)) (ColoredJones.ofLink K N) =
      G (root N))
    {u : ℂˣ} (hu : IsPrimitiveRoot ((u : ℂ) ^ 4) N) :
    eval₂ (Int.castRingHom ℂ) u (ColoredJones.ofLink K N) = G ((u : ℂ) ^ 4)⁻¹ := by
  obtain ⟨R, hR, hval⟩ := exists_eval₂_ofLink_eq_mem_rootAlgebra hK hN
  have e : (exp (-(2 * π * I) / N / 4) ^ 4)⁻¹ = root N := by
    rw [root, ← exp_nat_mul, ← exp_neg]
    ring_nf
  have h := eq_of_mem_rootAlgebra (by omega) hR hG
    (z₀ := ⟨root N, isPrimitiveRoot_root (by omega)⟩) ?_
  · rw [hval]
    exact congrFun h ⟨_, hu.inv⟩
  · rw [← h₀, hval, Units.val_mk0, e]

/-- The exponential of a rational number is a primitive root of the order of its denominator. -/
theorem isPrimitiveRoot_exp_rat (x : ℚ) :
    IsPrimitiveRoot (exp (2 * π * I * (x : ℂ))) x.den := by
  have h := (Complex.isPrimitiveRoot_exp x.den x.den_nz).zpow_of_gcd_eq_one x.num
    (by rw [Int.gcd_def, Int.natAbs_natCast]; exact x.reduced)
  rwa [← exp_int_mul, show (x.num : ℂ) * (2 * π * I / x.den) = 2 * π * I * x by
    rw [Rat.cast_def]; ring] at h

/-- **The values at the rational numbers.** The value at `T = exp (2πix/4)` in the colour of the
denominator of `x` is the expression at `exp (-2πix)`. -/
theorem eval₂_ofLink_exp_eq (hK : K₀.toSphere.IsotopicB K) {G : ℕ → ℂ → ℂ}
    (hG : ∀ N : ℕ, 1 ≤ N → (fun z : PrimitiveRoot N => G N z.1) ∈ rootAlgebra N)
    (h₀ : ∀ N : ℕ, 1 ≤ N → eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (-(2 * π * I) / N / 4)) (exp_ne_zero _)) (ColoredJones.ofLink K N) =
      G N (root N)) (x : ℚ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I * x / 4)) (exp_ne_zero _))
        (ColoredJones.ofLink K x.den) = G x.den (exp (-(2 * π * I * x))) := by
  have h4 : exp (2 * π * I * x / 4) ^ 4 = exp (2 * π * I * x) := by
    rw [← exp_nat_mul]
    ring_nf
  rw [eval₂_ofLink_eq_of_mem_rootAlgebra hK x.pos (hG _ x.pos) (h₀ _ x.pos)
    (by rw [Units.val_mk0, h4]; exact isPrimitiveRoot_exp_rat x), Units.val_mk0, h4, exp_neg]

end VolumeConjecture.ModularityAux

end
