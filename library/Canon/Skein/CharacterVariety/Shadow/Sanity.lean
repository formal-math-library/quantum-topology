import Canon.Skein.CharacterVariety.Shadow
import Canon.CharacterVariety.SignTwist
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.Complex

open MvPolynomial Matrix MatrixGroups
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- `m = ord i⁴ = 1` for `ζ = i` (`n = 4`). -/
theorem fourthPowerOrder_I : fourthPowerOrder Complex.I = 1 := by
  rw [fourthPowerOrder, Complex.I_pow_four, orderOf_one]

/-- `m₀ = ord i² = 2` for `ζ = i` (`n = 4`). -/
theorem squareOrder_I : squareOrder Complex.I = 2 := by
  rw [squareOrder, Complex.I_sq, orderOf_neg_one, ringChar.eq_zero]; rfl

/-- `ε = i^{m²} = i` for `ζ = i`: `n = 4 ≡ 4 (mod 8)`, so `ε ∈ {±i}`. -/
theorem frobeniusRoot_I : frobeniusRoot Complex.I = Complex.I := by
  rw [frobeniusRoot, fourthPowerOrder_I, one_pow, pow_one]

/-- For a primitive eighth root of unity `ζ`: `m = 2` and `ε = ζ⁴ = -1` (`n = 8 ≢ 4 (mod 8)`). -/
theorem frobeniusRoot_of_isPrimitiveRoot_eight {ζ : ℂ} (h : IsPrimitiveRoot ζ 8) :
    fourthPowerOrder ζ = 2 ∧ frobeniusRoot ζ = -1 := by
  have h4 : IsPrimitiveRoot (ζ ^ 4) 2 := by
    simpa using h.pow_of_dvd (p := 4) (by norm_num) (by norm_num)
  have hm : fourthPowerOrder ζ = 2 := h4.eq_orderOf.symm
  refine ⟨hm, ?_⟩
  rw [frobeniusRoot, hm, show (2 : ℕ) ^ 2 = 4 by norm_num]
  exact h4.eq_neg_one_of_two_right

/-- `ε⁴ = 1` for every `ζ` in every monoid (so `ε ∈ {±1, ±i}` in `ℂ`). -/
theorem frobeniusRoot_pow_four {M : Type*} [Monoid M] (ζ : M) : frobeniusRoot ζ ^ 4 = 1 := by
  rw [frobeniusRoot, fourthPowerOrder, ← pow_mul,
    show orderOf (ζ ^ 4) ^ 2 * 4 = 4 * orderOf (ζ ^ 4) * orderOf (ζ ^ 4) by ring, pow_mul,
    pow_mul, pow_orderOf_eq_one, one_pow]

/-- The decided degenerate case: for `ζ` of infinite order, `m = m₀ = 0` and `ε = ζ⁰ = 1`. -/
theorem fourthPowerOrder_of_not_isOfFinOrder {M : Type*} [Monoid M] {ζ : M}
    (h : ¬ IsOfFinOrder ζ) :
    fourthPowerOrder ζ = 0 ∧ squareOrder ζ = 0 ∧ frobeniusRoot ζ = 1 := by
  have h4 : fourthPowerOrder ζ = 0 :=
    orderOf_eq_zero_iff.2 fun hf => h ((isOfFinOrder_pow.1 hf).resolve_right (by norm_num))
  refine ⟨h4, orderOf_eq_zero_iff.2 fun hf =>
    h ((isOfFinOrder_pow.1 hf).resolve_right (by norm_num)), ?_⟩
  rw [frobeniusRoot, h4, zero_pow two_ne_zero, pow_zero]

/-- The classical point `ζ = -1` (Bullock–Przytycki–Sikora, `n = 2`): `m = m₀ = 1`, `ε = -1`. -/
theorem frobeniusRoot_neg_one :
    fourthPowerOrder (-1 : ℂ) = 1 ∧ squareOrder (-1 : ℂ) = 1 ∧ frobeniusRoot (-1 : ℂ) = -1 := by
  have h4 : fourthPowerOrder (-1 : ℂ) = 1 := by
    rw [fourthPowerOrder, show (-1 : ℂ) ^ 4 = 1 by norm_num, orderOf_one]
  refine ⟨h4, by rw [squareOrder, neg_one_sq, orderOf_one], ?_⟩
  rw [frobeniusRoot, h4, one_pow, pow_one]

/-- `m₀ = n / gcd(n, 2)` for an element of order `n` of any monoid. -/
theorem squareOrder_eq_orderOf_div_gcd {M : Type*} [Monoid M] (ζ : M) :
    squareOrder ζ = orderOf ζ / Nat.gcd (orderOf ζ) 2 :=
  orderOf_pow' ζ two_ne_zero

/-- `m = n / gcd(n, 4)` for an element of order `n` of any monoid. -/
theorem fourthPowerOrder_eq_orderOf_div_gcd {M : Type*} [Monoid M] (ζ : M) :
    fourthPowerOrder ζ = orderOf ζ / Nat.gcd (orderOf ζ) 4 :=
  orderOf_pow' ζ four_ne_zero

/-- For a root of unity of odd order `n`: `m₀ = m = n`, the order itself, and `ε = 1`. -/
theorem squareOrder_of_isPrimitiveRoot_of_odd {M : Type*} [CommMonoid M] {ζ : M} {n : ℕ}
    (h : IsPrimitiveRoot ζ n) (hn : Odd n) :
    squareOrder ζ = n ∧ fourthPowerOrder ζ = n ∧ frobeniusRoot ζ = 1 := by
  have h2 : Nat.Coprime 2 n := Nat.coprime_two_left.2 hn
  have h4 : Nat.Coprime 4 n := Nat.Coprime.pow_left 2 h2
  have hm : fourthPowerOrder ζ = n := (h.pow_of_coprime 4 h4).eq_orderOf.symm
  refine ⟨(h.pow_of_coprime 2 h2).eq_orderOf.symm, hm, ?_⟩
  rw [frobeniusRoot, hm, sq, pow_mul, h.pow_eq_one, one_pow]

/-- For a root of unity of even order `n = 2k`: `m₀ = k`, half of the order. -/
theorem squareOrder_of_isPrimitiveRoot_two_mul {M : Type*} [CommMonoid M] {ζ : M} {k : ℕ}
    (h : IsPrimitiveRoot ζ (2 * k)) (hk : 0 < k) : squareOrder ζ = k :=
  (IsPrimitiveRoot.pow (by omega) h rfl).eq_orderOf.symm

/-- The primitive cube root of unity `e^{2πi/3}` has `m₀ = 3`, its order and not half of it. -/
theorem squareOrder_exp_two_pi_div_three :
    squareOrder (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))) = 3 :=
  (squareOrder_of_isPrimitiveRoot_of_odd (Complex.isPrimitiveRoot_exp 3 (by norm_num))
    (by decide)).1

/-- `m` divides `m₀`, and `m₀` divides the order of `ζ`. -/
theorem fourthPowerOrder_dvd_squareOrder {M : Type*} [Monoid M] (ζ : M) :
    fourthPowerOrder ζ ∣ squareOrder ζ ∧ squareOrder ζ ∣ orderOf ζ := by
  refine ⟨?_, orderOf_pow_dvd 2⟩
  rw [fourthPowerOrder, show ζ ^ 4 = (ζ ^ 2) ^ 2 by rw [← pow_mul]]
  exact orderOf_pow_dvd 2

/-- For a primitive twelfth root of unity `ζ`: `m = 3`, `m₀ = 6`, and `ε = ζ⁹` is a square root
of `-1` (`n = 12 ≡ 4 (mod 8)`). -/
theorem frobeniusRoot_of_isPrimitiveRoot_twelve {ζ : ℂ} (h : IsPrimitiveRoot ζ 12) :
    fourthPowerOrder ζ = 3 ∧ squareOrder ζ = 6 ∧ frobeniusRoot ζ ^ 2 = -1 := by
  have hm : fourthPowerOrder ζ = 3 :=
    (IsPrimitiveRoot.pow (n := 12) (a := 4) (b := 3) (by norm_num) h rfl).eq_orderOf.symm
  refine ⟨hm, squareOrder_of_isPrimitiveRoot_two_mul (k := 6) h (by norm_num), ?_⟩
  have h6 : IsPrimitiveRoot (ζ ^ 6) 2 :=
    IsPrimitiveRoot.pow (n := 12) (a := 6) (b := 2) (by norm_num) h rfl
  rw [frobeniusRoot, hm, ← pow_mul, show 3 ^ 2 * 2 = 12 + 6 by norm_num, pow_add, h.pow_eq_one,
    one_mul]
  exact h6.eq_neg_one_of_two_right

/-- Every class `u ∈ H¹(G; ℤ/2)` takes values `±1`: `u(g)² = 1`. -/
theorem SignCohomology.mul_self {G : Type*} [Group G] (u : SignCohomology G) (g : G) :
    u g * u g = 1 :=
  Int.units_mul_self _

/-- `H¹(ℤ; ℤ/2)` is nontrivial: `n ↦ (-1)ⁿ` is a nontrivial class. -/
theorem SignCohomology.nontrivial_multiplicative_int :
    Nontrivial (SignCohomology (Multiplicative ℤ)) :=
  ⟨⟨(zpowersHom ℤˣ (-1) : SignCohomology (Multiplicative ℤ)), 1, fun h => by
    have h1 := congrArg Units.val (DFunLike.congr_fun h (Multiplicative.ofAdd 1))
    norm_num [zpowersHom_apply] at h1⟩⟩

/-- `H¹` of the trivial group is trivial. -/
theorem SignCohomology.subsingleton_punit : Subsingleton (SignCohomology PUnit) :=
  ⟨fun u v => MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one]⟩

/-- The fundamental group of a surface of finite type with a puncture is free; on the free group
with `n` generators a class assigns a sign to each generator at will, so there are `2ⁿ` classes
(the order of `H¹` with coefficients in the group of order two). -/
theorem SignCohomology.card_freeGroup (n : ℕ) :
    Nat.card (SignCohomology (FreeGroup (Fin n))) = 2 ^ n := by
  rw [← Nat.card_congr (FreeGroup.lift (α := Fin n) (β := ℤˣ)), Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- A class is determined by its signs on the generators of a free group, and the signs are
arbitrary. -/
theorem SignCohomology.exists_unique_freeGroup {α : Type*} (s : α → ℤˣ) :
    ∃! u : SignCohomology (FreeGroup α), ∀ a, u (FreeGroup.of a) = s a :=
  ⟨FreeGroup.lift s, fun a => FreeGroup.lift_apply_of, fun u hu => by
    ext a; rw [hu, FreeGroup.lift_apply_of]⟩

/-- Classes vanish on commutators: `u(g h g⁻¹ h⁻¹) = 1`, the target `{±1}` being abelian. -/
theorem SignCohomology.apply_commutator {G : Type*} [Group G] (u : SignCohomology G) (g h : G) :
    u (g * h * g⁻¹ * h⁻¹) = 1 := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (u g), mul_assoc (u h), mul_inv_cancel,
    mul_one, mul_inv_cancel]

section Twist

variable {R : Type*} [CommRing R] {G : Type*} [Group G]

private theorem lift_universalRep' {S : Type*} [CommRing S] [Algebra R S] (ρ : G →* SL(2, S))
    (g : G) (i k : Fin 2) :
    SLRepRing.lift ρ ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k) =
      (ρ g : Matrix (Fin 2) (Fin 2) S) i k :=
  aeval_X (R := R) _ (g, i, k)

/-- The twist on the representation ring multiplies the universal entry `x^g_{ik}` by `u(g)`. -/
theorem signTwistRepRing_universalRep (u : G →* ℤˣ) (g : G) (i k : Fin 2) :
    signTwistRepRing R u ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k) =
      ((u g : ℤ) : SLRepRing R 2 G) *
        (universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k :=
  aeval_X (R := R) _ (g, i, k)

/-- `tr (u ∗ ρ)(g) = u(g) tr ρ(g)`. -/
theorem signTwist_trace {S : Type*} [CommRing S] (u : G →* ℤˣ) (ρ : G →* SL(2, S)) (g : G) :
    (signTwist u ρ g : Matrix (Fin 2) (Fin 2) S).trace =
      (u g : ℤ) * (ρ g : Matrix (Fin 2) (Fin 2) S).trace := by
  change (((u g : ℤ) : S) • (ρ g : Matrix (Fin 2) (Fin 2) S)).trace = _
  rw [trace_smul, smul_eq_mul]

/-- Twisting preserves the squared trace, `tr((u ∗ ρ)(g))² = tr(ρ(g))²`. -/
theorem signTwist_trace_sq {S : Type*} [CommRing S] (u : G →* ℤˣ) (ρ : G →* SL(2, S)) (g : G) :
    (signTwist u ρ g : Matrix (Fin 2) (Fin 2) S).trace ^ 2 =
      (ρ g : Matrix (Fin 2) (Fin 2) S).trace ^ 2 := by
  rw [signTwist_trace, mul_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq,
    Units.val_one, Int.cast_one, one_mul]

/-- The trivial class twists the representation ring trivially. -/
theorem signTwistRepRing_one : signTwistRepRing R (1 : G →* ℤˣ) = AlgHom.id R _ :=
  Ideal.Quotient.algHom_ext R <| MvPolynomial.algHom_ext fun ⟨g, i, k⟩ => by
    change signTwistRepRing R 1
        ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k) =
      (universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k
    rw [signTwistRepRing_universalRep, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_mul]

/-- The trivial class `0 ∈ H¹(G; ℤ/2)` acts on `X(G)` as the identity. -/
theorem sl2CharacterVariety.signTwist_one (x : sl2CharacterVariety G) :
    sl2CharacterVariety.signTwist 1 x = x := by
  have h : ∀ y, signTwistCharacterRing ℂ (1 : G →* ℤˣ) y = y := fun y =>
    Subtype.ext (DFunLike.congr_fun (signTwistRepRing_one (R := ℂ)) y.1)
  refine MaximalSpectrum.ext (Ideal.ext fun z => ?_)
  change signTwistCharacterRing ℂ 1 z ∈ x.asIdeal ↔ z ∈ x.asIdeal
  rw [h]

/-- The action descends the twist of representations: `u · [ρ] = [u ∗ ρ]`. -/
theorem sl2CharacterVariety.signTwist_mk (u : G →* ℤˣ) (ρ : G →* SL(2, ℂ)) :
    sl2CharacterVariety.signTwist u (sl2CharacterVariety.mk ρ) =
      sl2CharacterVariety.mk (Skein.signTwist u ρ) := by
  have h : (SLRepRing.lift ρ).comp (signTwistRepRing ℂ u) = SLRepRing.lift (Skein.signTwist u ρ) :=
    Ideal.Quotient.algHom_ext ℂ <| MvPolynomial.algHom_ext fun ⟨g, i, k⟩ => by
      change SLRepRing.lift ρ (signTwistRepRing ℂ u
          ((universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G)) i k)) =
        SLRepRing.lift (Skein.signTwist u ρ)
          ((universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G)) i k)
      rw [signTwistRepRing_universalRep, map_mul, map_intCast, lift_universalRep',
        lift_universalRep']
      rfl
  refine MaximalSpectrum.ext (Ideal.ext fun z => ?_)
  simp only [sl2CharacterVariety.signTwist, sl2CharacterVariety.mk, Ideal.mem_comap,
    RingHom.mem_ker]
  exact Iff.of_eq (congrArg (· = (0 : ℂ)) (DFunLike.congr_fun h z.1))

/-- Without twists the quotient is `X` itself: `ℂ[X(G)]^{1} = ℂ[X(G)]`. -/
theorem twistInvariantCharacterRing_bot :
    twistInvariantCharacterRing R (⊥ : Subgroup (G →* ℤˣ)) = ⊤ :=
  eq_top_iff.2 fun x _ => Algebra.mem_iInf.2 fun u => (AlgHom.mem_equalizer _ _ _).2 <| by
    obtain ⟨u, hu⟩ := u
    rw [Subgroup.mem_bot] at hu
    subst hu
    exact Subtype.ext (DFunLike.congr_fun (signTwistRepRing_one (R := R)) x.1)

/-- If some `u ∈ H` has `u(g) = -1`, the trace function `t_g` is not `H`-invariant
(`u` sends it to `-t_g`, and `t_g(1) = 2 ≠ -2`). -/
theorem characterTrace_not_mem_twistInvariantCharacterRing {H : Subgroup (G →* ℤˣ)}
    {u : G →* ℤˣ} (hu : u ∈ H) {g : G} (hg : u g = -1) :
    characterTrace ℂ 2 G g ∉ twistInvariantCharacterRing ℂ H := fun hmem => by
  have h1 := (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 hmem ⟨u, hu⟩)
  have h2 := congrArg (fun y : characterRing ℂ 2 G => SLRepRing.lift (1 : G →* SL(2, ℂ)) y.1) h1
  change SLRepRing.lift 1 (signTwistRepRing ℂ u
      (universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G)).trace) =
    SLRepRing.lift 1 (universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G)).trace at h2
  rw [trace_fin_two, map_add, signTwistRepRing_universalRep, signTwistRepRing_universalRep,
    hg] at h2
  norm_num [lift_universalRep'] at h2

end Twist

end Skein

namespace Kauffman

variable {g : ℕ} {V : Finset (ClosedSurface g)}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (φ : F ≃ₜ FiniteTypeSurface g V)
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × Set.Ioo (-1 : ℝ) 1))
  (R : Type*) [CommRing R] (A : Rˣ)

/-- `∂^0 = 1`. -/
theorem SkeinAlgebra.peripheralMonomial_zero {n : ℕ} (e : Fin n ≃ V)
    (P : ∀ v : V, {K : FramedLink (F × Set.Ioo (-1 : ℝ) 1) //
      FiniteTypeSurface.IsPunctureLoop v.1 (SurfaceFramedLink.transport φ K)}) :
    SkeinAlgebra.peripheralMonomial φ o R A e P 0 = 1 := by
  simp only [SkeinAlgebra.peripheralMonomial, Pi.zero_apply, pow_zero, List.ofFn_const,
    List.prod_replicate, one_pow]

/-- Two punctures: `∂^r = ∂_{e 0}^{r(e 0)} ∂_{e 1}^{r(e 1)}`, in the order of the numbering. -/
theorem SkeinAlgebra.peripheralMonomial_two (e : Fin 2 ≃ V)
    (P : ∀ v : V, {K : FramedLink (F × Set.Ioo (-1 : ℝ) 1) //
      FiniteTypeSurface.IsPunctureLoop v.1 (SurfaceFramedLink.transport φ K)}) (r : V → ℕ) :
    SkeinAlgebra.peripheralMonomial φ o R A e P r =
      SkeinAlgebra.of F o R A (P (e 0)).1 ^ r (e 0) *
        SkeinAlgebra.of F o R A (P (e 1)).1 ^ r (e 1) := by
  simp only [SkeinAlgebra.peripheralMonomial, List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]

end Kauffman


namespace Skein

section TwistAction

variable {R : Type*} [CommRing R] {G : Type*} [Group G]

private theorem signTwist_coe {S : Type*} [CommRing S] (u : G →* ℤˣ) (ρ : G →* SL(2, S)) (g : G) :
    (signTwist u ρ g : Matrix (Fin 2) (Fin 2) S) =
      ((u g : ℤ) : S) • (ρ g : Matrix (Fin 2) (Fin 2) S) :=
  rfl

/-- The trivial class does not twist: `1 ∗ ρ = ρ`. -/
theorem signTwist_one {S : Type*} [CommRing S] (ρ : G →* SL(2, S)) : signTwist 1 ρ = ρ :=
  MonoidHom.ext fun g => Subtype.ext <| by
    rw [signTwist_coe, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul]

/-- Over the complex numbers the twist is `CharacterVariety.signTwistAction.twist`, the twist of
a representation in `SL₂(ℂ)` by a sign character which induces the action
`CharacterVariety.signTwistAction` on the characters, in the library of character varieties. -/
theorem signTwist_eq_signTwistAction_twist (u : G →* ℤˣ) (ρ : G →* SL(2, ℂ)) :
    signTwist u ρ = CharacterVariety.signTwistAction.twist u ρ :=
  MonoidHom.ext fun _ => rfl

/-- The action law: `(u v) ∗ ρ = u ∗ (v ∗ ρ)`. -/
theorem signTwist_mul {S : Type*} [CommRing S] (u v : G →* ℤˣ) (ρ : G →* SL(2, S)) :
    signTwist (u * v) ρ = signTwist u (signTwist v ρ) :=
  MonoidHom.ext fun g => Subtype.ext <| by
    rw [signTwist_coe, signTwist_coe, signTwist_coe, MonoidHom.mul_apply, Units.val_mul,
      Int.cast_mul, mul_smul]

/-- Every class acts by an involution: `u ∗ (u ∗ ρ) = ρ`. -/
theorem signTwist_signTwist {S : Type*} [CommRing S] (u : G →* ℤˣ) (ρ : G →* SL(2, S)) :
    signTwist u (signTwist u ρ) = ρ := by
  rw [← signTwist_mul, show u * u = 1 from MonoidHom.ext fun g => Int.units_mul_self _,
    signTwist_one]

/-- Where `2 ≠ 0` no representation is fixed by a nontrivial class: `u ∗ ρ = ρ` only for `u = 1`
(if `u(g) = -1` then `-ρ(g) = ρ(g)`, and the determinant gives `2 = 0`). -/
theorem signTwist_eq_self_iff {S : Type*} [CommRing S] (h2 : (2 : S) ≠ 0) (u : G →* ℤˣ)
    (ρ : G →* SL(2, S)) : signTwist u ρ = ρ ↔ u = 1 := by
  refine ⟨fun h => MonoidHom.ext fun g => ?_, fun h => h ▸ signTwist_one ρ⟩
  rcases Int.units_eq_one_or (u g) with hg | hg
  · exact hg
  · exfalso
    have hm : (((-1 : ℤˣ) : ℤ) : S) • (ρ g : Matrix (Fin 2) (Fin 2) S) = ρ g := by
      rw [← hg, ← signTwist_coe, h]
    have h00 := congrFun (congrFun hm 0) 0
    have h01 := congrFun (congrFun hm 0) 1
    have hdet := SpecialLinearGroup.det_coe (ρ g)
    rw [det_fin_two] at hdet
    simp only [Matrix.smul_apply, smul_eq_mul, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul] at h00 h01
    apply h2
    linear_combination (-2 : S) * hdet - (ρ g : Matrix (Fin 2) (Fin 2) S) 1 1 * h00 +
      (ρ g : Matrix (Fin 2) (Fin 2) S) 1 0 * h01

/-- A concrete twist: the unipotent representation `n ↦ [[1, n], [0, 1]]` of `ℤ` twisted by the
class `n ↦ (-1)ⁿ` sends the generator to `[[-1, -1], [0, -1]]` and its square to
`[[1, 2], [0, 1]]`; the trace of the generator becomes `-2`, so the twist is not unipotent. -/
theorem signTwist_zpowersHom_unipotent (T : SL(2, ℤ))
    (hT : (T : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1]) :
    (signTwist (zpowersHom ℤˣ (-1)) (zpowersHom SL(2, ℤ) T) (Multiplicative.ofAdd 1) :
        Matrix (Fin 2) (Fin 2) ℤ) = !![-1, -1; 0, -1] ∧
      (signTwist (zpowersHom ℤˣ (-1)) (zpowersHom SL(2, ℤ) T) (Multiplicative.ofAdd 2) :
        Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2; 0, 1] ∧
      (signTwist (zpowersHom ℤˣ (-1)) (zpowersHom SL(2, ℤ) T) (Multiplicative.ofAdd 1) :
        Matrix (Fin 2) (Fin 2) ℤ).trace = -2 := by
  have h1 : (signTwist (zpowersHom ℤˣ (-1)) (zpowersHom SL(2, ℤ) T) (Multiplicative.ofAdd 1) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![-1, -1; 0, -1] := by
    rw [signTwist_coe, zpowersHom_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one, zpow_one, hT]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨h1, ?_, by rw [h1]; simp [trace_fin_two]⟩
  rw [signTwist_coe, zpowersHom_apply, zpowersHom_apply, toAdd_ofAdd, zpow_ofNat, zpow_ofNat,
    SpecialLinearGroup.coe_pow, hT]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq]

/-- The twist on the representation ring is dual to the twist of representations: a regular
function `f` on the representation variety satisfies `(u · f)(ρ) = f(u ∗ ρ)`. -/
theorem lift_comp_signTwistRepRing {S : Type*} [CommRing S] [Algebra R S] (u : G →* ℤˣ)
    (ρ : G →* SL(2, S)) :
    (SLRepRing.lift ρ).comp (signTwistRepRing R u) = SLRepRing.lift (signTwist u ρ) :=
  Ideal.Quotient.algHom_ext R <| MvPolynomial.algHom_ext fun ⟨g, i, k⟩ => by
    change SLRepRing.lift ρ (signTwistRepRing R u
        ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k)) =
      SLRepRing.lift (signTwist u ρ)
        ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k)
    rw [signTwistRepRing_universalRep, map_mul, map_intCast, lift_universalRep',
      lift_universalRep']
    rfl

/-- The action law on the representation ring: `u v` acts as `u` after `v`. -/
theorem signTwistRepRing_mul (u v : G →* ℤˣ) :
    signTwistRepRing R (u * v) = (signTwistRepRing R u).comp (signTwistRepRing R v) :=
  Ideal.Quotient.algHom_ext R <| MvPolynomial.algHom_ext fun ⟨g, i, k⟩ => by
    change signTwistRepRing R (u * v)
        ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k) =
      signTwistRepRing R u (signTwistRepRing R v
        ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k))
    rw [signTwistRepRing_universalRep, signTwistRepRing_universalRep, map_mul, map_intCast,
      signTwistRepRing_universalRep, MonoidHom.mul_apply, Units.val_mul, Int.cast_mul]
    ring

/-- Every class acts on the representation ring by an involution. -/
theorem signTwistRepRing_comp_self (u : G →* ℤˣ) :
    (signTwistRepRing R u).comp (signTwistRepRing R u) = AlgHom.id R _ := by
  rw [← signTwistRepRing_mul, show u * u = 1 from MonoidHom.ext fun g => Int.units_mul_self _,
    signTwistRepRing_one]

/-- On the invariant functions the twist of the representation ring is the twist of the character
ring: the action on `R[X(G)]` is the restriction of `signTwistRepRing`. -/
theorem coe_signTwistCharacterRing (u : G →* ℤˣ) (x : characterRing R 2 G) :
    ((signTwistCharacterRing R u x : characterRing R 2 G) : SLRepRing R 2 G) =
      signTwistRepRing R u x :=
  rfl

/-- The twist multiplies the trace function `t_g` by the sign `u(g)`. -/
theorem signTwistCharacterRing_characterTrace (u : G →* ℤˣ) (g : G) :
    signTwistCharacterRing R u (characterTrace R 2 G g) =
      ((u g : ℤ) : characterRing R 2 G) * characterTrace R 2 G g :=
  Subtype.ext <| by
    change signTwistRepRing R u
        (universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)).trace =
      ((((u g : ℤ) : characterRing R 2 G) : characterRing R 2 G) : SLRepRing R 2 G) *
        (universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)).trace
    rw [trace_fin_two, map_add, signTwistRepRing_universalRep, signTwistRepRing_universalRep,
      ← mul_add]
    congr 1

/-- The action of `H¹(G; ℤ/2)` on `X(G)` is a group action: `(u v) · x = u · (v · x)`. -/
theorem sl2CharacterVariety.signTwist_mul (u v : G →* ℤˣ) (x : sl2CharacterVariety G) :
    sl2CharacterVariety.signTwist (u * v) x =
      sl2CharacterVariety.signTwist u (sl2CharacterVariety.signTwist v x) := by
  refine MaximalSpectrum.ext (Ideal.ext fun z => ?_)
  change signTwistCharacterRing ℂ (u * v) z ∈ x.asIdeal ↔
    signTwistCharacterRing ℂ v (signTwistCharacterRing ℂ u z) ∈ x.asIdeal
  have h : signTwistCharacterRing ℂ (u * v) z =
      signTwistCharacterRing ℂ v (signTwistCharacterRing ℂ u z) := Subtype.ext <| by
    rw [mul_comm u v]
    exact DFunLike.congr_fun (signTwistRepRing_mul (R := ℂ) v u) z.1
  rw [h]

end TwistAction

end Skein
