import Canon.Other.Proofs.Lemmas.Algebra.TupleSeparation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Parity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.NegVariable
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.RootEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.RootColourLaurent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistRoot
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.Cardinality

/-!
# Series of root colours lie in the Habiro ring in `q`

Let the coloured number of a closed braid be a Laurent polynomial in `s`, `s ^ L = v`. For colours
in the root lattice it is a Laurent polynomial in `q = v ^ 2`, so the series of this polynomial at
`s = exp (t ^ 2 / 2 L)` is the value of an element of the Habiro ring in `q`. The twists of such
colours are powers of `q`, so if they are distinct the sums over colourings at all framings
separate the colourings, up to a multiple that cancels in the Habiro ring in `v`.

## Main results

* `Canon.CartanDatum.IsFiniteType.eval₂_mem_range_habiroSeries_of_root`: the series.
* `Canon.FormalQuantumGroup.mem_range_habiroSeries_of_mul`: cancellation.
* `Canon.CartanDatum.IsFiniteType.mem_range_habiroSeries_of_framed_sums`: one colouring, from the
  sums over all colourings in weights with distinct twists at every framing.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T C eval₂)

namespace Canon

open LusztigSpecialisation FormalQuantumGroup

namespace LusztigSpecialisation

/-- A transcendental parameter satisfies no Laurent polynomial. -/
theorem evalLaurent_injective_of_transcendental {k : Type*} [Field k] [CharZero k] {s : kˣ}
    (h : Transcendental ℚ (s : k)) : Function.Injective (evalLaurent s) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  obtain ⟨n, p, hp⟩ := f.exists_T_pow
  have e := congrArg (evalLaurent s) hp
  rw [map_mul, hf, zero_mul, evalLaurent, LaurentPolynomial.eval₂_toLaurent] at e
  have hp0 : p = 0 := transcendental_iff.1 h p <| by
    rw [Polynomial.aeval_def, Subsingleton.elim (algebraMap ℚ k) (Rat.castHom k)]
    exact e
  rw [hp0, map_zero] at hp
  exact (LaurentPolynomial.isUnit_T _).mul_left_eq_zero.1 hp.symm

/-- There is a complex parameter that satisfies no Laurent polynomial. -/
theorem exists_injective_evalLaurent : ∃ s : ℂˣ, Function.Injective (evalLaurent s) := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, Transcendental ℚ z :=
    Set.nonempty_compl.2 fun h ↦ not_countable_complex (h ▸ Algebraic.countable ℚ ℂ)
  exact ⟨Units.mk0 z fun h ↦ hz (h ▸ isAlgebraic_zero), evalLaurent_injective_of_transcendental hz⟩

/-- An integral Laurent polynomial is determined by its value at a parameter that satisfies no
Laurent polynomial. -/
theorem eval₂_intCast_injective {k : Type*} [Field k] [CharZero k] {s : kˣ}
    (hs : Function.Injective (evalLaurent s)) :
    Function.Injective (eval₂ (Int.castRingHom k) s) := by
  let φ : ℤ[T;T⁻¹] →+* ℚ[T;T⁻¹] :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
  have e : ∀ P, evalLaurent s (φ P) = eval₂ (Int.castRingHom k) s P := fun P ↦ by
    induction P using LaurentPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | C_mul_T n a =>
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      simp only [φ, evalLaurent, AddMonoidAlgebra.mapRingHom_single]
      rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T]
      simp
  intro a b h
  rw [← e, ← e] at h
  have := hs h
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m ↦ Int.cast_injective (α := ℚ) ?_)
  simpa [φ] using congrArg (fun z : ℚ[T;T⁻¹] ↦ AddMonoidAlgebra.coeff z m) this

end LusztigSpecialisation

namespace FormalQuantumGroup

/-- An element of the image of the Habiro ring in `v` lies in the image of the one in `q = v ^ 2`
if a non-zero multiple of it by that image does. -/
theorem mem_range_habiroSeries_of_mul {z : PowerSeries ℂ}
    (hz : z ∈ (HabiroRing.seriesValue (constantCoeff_parameterHom_T 1)).range) {c : HabiroRing ℤ}
    (hc : c ≠ 0) (h : z * habiroSeries c ∈ habiroSeries.range) : z ∈ habiroSeries.range := by
  obtain ⟨f, rfl⟩ := hz
  obtain ⟨e, he⟩ := h
  set ψ := HabiroRing.seriesValue (constantCoeff_parameterHom_T 1)
  have hψ : Function.Injective ψ :=
    HabiroRing.seriesValue_injective _ (parameterHom_T_ne_one one_ne_zero)
  have := hψ.isDomain
  have h2 : ∀ x, ψ (HabiroRing.expand 2 x) = habiroSeries x := fun x ↦
    HabiroRing.seriesValue_expand _ _ (by rw [← map_pow, LaurentPolynomial.T_pow]; norm_num) x
  have hfc : HabiroRing.expand 2 e = f * HabiroRing.expand 2 c :=
    hψ (by rw [map_mul, h2, h2, he])
  have hσ := congrArg HabiroRing.negVariable hfc
  rw [map_mul, HabiroRing.negVariable_expand_two, HabiroRing.negVariable_expand_two, hfc] at hσ
  have hc2 : HabiroRing.expand 2 c ≠ 0 := fun e0 ↦
    hc <| habiroSeries_injective <| by rw [← h2, e0, map_zero, map_zero]
  obtain ⟨g, hg⟩ := HabiroRing.mem_range_expand_two_of_negVariable_eq
    (mul_right_cancel₀ hc2 hσ).symm
  exact ⟨g, by rw [← h2, hg]⟩

end FormalQuantumGroup

namespace CartanDatum

variable {I : Type} [Fintype I] {D : CartanDatum I} {J : Type} [Fintype J] {m : ℕ}
  {w : (PowerSeries ℂ)ˣ}

/-- A Laurent polynomial in `q` is read in the series of `s ^ (2 L)`. -/
theorem habiroSeries_mapLaurent_eq_eval₂
    (hwv : parameterHom (T 1) = (w : PowerSeries ℂ) ^ D.weightDenominator) (Q : ℤ[T;T⁻¹]) :
    habiroSeries (HabiroRing.mapLaurent Q) =
      eval₂ (Int.castRingHom (PowerSeries ℂ)) (w ^ (2 * (D.weightDenominator : ℤ))) Q := by
  have h2 : parameterHom (T 2) =
      ((w ^ (2 * (D.weightDenominator : ℤ)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
    rw [mul_comm, zpow_mul, zpow_natCast, zpow_ofNat, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, ← hwv, ← map_pow, LaurentPolynomial.T_pow]
    norm_num
  simp only [habiroSeries, h2]
  exact HabiroRing.seriesValue_mapLaurent_eq_eval₂ (h2 ▸ constantCoeff_parameterHom_T 2) Q

/-- A power of the series of `q`. -/
theorem zpow_two_mul_eq_habiroSeries
    (hwv : parameterHom (T 1) = (w : PowerSeries ℂ) ^ D.weightDenominator) (a : ℤ) :
    ((w ^ (2 * (D.weightDenominator * a)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
      habiroSeries (HabiroRing.mapLaurent (T a)) := by
  rw [habiroSeries_mapLaurent_eq_eval₂ hwv, LaurentPolynomial.eval₂_T, ← zpow_mul, mul_assoc]

/-- For root colours a polynomial in `s` whose values are coloured numbers has its series in the
image of the Habiro ring in `q`. -/
theorem IsFiniteType.eval₂_mem_range_habiroSeries_of_root (h : D.IsFiniteType)
    {g : J → I → ℕ} (hg : ∀ j, (fun i => (g j i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom)
    {β : BraidGroup m} {f : Fin m → J} {P : ℤ[T;T⁻¹]}
    (hwv : parameterHom (T 1) = (w : PowerSeries ℂ) ^ D.weightDenominator)
    (hP : ∀ ζ s : ℂˣ, s ^ D.weightDenominator = ζ →
      IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β f
        (eval₂ (Int.castRingHom ℂ) s P)) :
    eval₂ (Int.castRingHom (PowerSeries ℂ)) w P ∈ habiroSeries.range := by
  obtain ⟨s, hs⟩ := exists_injective_evalLaurent
  obtain ⟨Q, hQ⟩ := exists_laurentPolynomial_sq_of_root h hg β f
  let τ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
    eval₂ C (IsUnit.unit (LaurentPolynomial.isUnit_T (2 * (D.weightDenominator : ℤ))))
  have hτ : ∀ {R : Type} [CommRing R] (u : Rˣ) (Q : ℤ[T;T⁻¹]),
      eval₂ (Int.castRingHom R) u (τ Q) =
        eval₂ (Int.castRingHom R) (u ^ (2 * (D.weightDenominator : ℤ))) Q := by
    intro R _ u Q
    induction Q using LaurentPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | C_mul_T n a =>
      rw [map_mul, map_mul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C,
        LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T]
      congr 1
      rw [← MonoidHom.coe_coe, ← Units.coe_map, map_zpow]
      congr 2
      ext1
      simp
  have hPQ : P = τ Q := eval₂_intCast_injective hs <| by
    rw [hQ (s ^ D.weightDenominator) s hs _ (hP _ s rfl), hτ, ← pow_mul, ← zpow_natCast]
    push_cast
    rw [mul_comm]
  rw [hPQ, hτ, ← habiroSeries_mapLaurent_eq_eval₂ hwv]
  exact ⟨_, rfl⟩

/-- Let the colours be root weights with distinct twists. If at every framing the sum over the
colourings of the twisted values lies in the image of the Habiro ring in `q`, then so does every
value that lies in the image of the Habiro ring in `v`. -/
theorem IsFiniteType.mem_range_habiroSeries_of_framed_sums (h : D.IsFiniteType) {S : Type*}
    [Fintype S] {c : S → I → ℕ} {l : S → I →₀ ℤ}
    (hl : ∀ a, D.weightLattice.rootHom (l a) = fun i => (c a i : ℤ))
    (hinj : Function.Injective fun a => D.twistExponentOfRoot (l a))
    (hwv : parameterHom (T 1) = (w : PowerSeries ℂ) ^ D.weightDenominator) {n : ℕ}
    {z : (Fin n → S) → PowerSeries ℂ}
    (hz : ∀ j : Fin n → ℕ, ∑ y, (∏ i, ((w ^ weylTwistExponent D (c (y i)) : (PowerSeries ℂ)ˣ) :
      PowerSeries ℂ) ^ j i) * z y ∈ habiroSeries.range) (y₀ : Fin n → S)
    (hy₀ : z y₀ ∈ (HabiroRing.seriesValue (constantCoeff_parameterHom_T 1)).range) : z y₀ ∈
        habiroSeries.range := by
  have := habiroSeries_injective.isDomain habiroSeries
  let θ : S → HabiroRing ℤ := fun a => HabiroRing.mapLaurent (T (D.twistExponentOfRoot (l a)))
  have e : ∀ a, habiroSeries (θ a) = ((w ^ weylTwistExponent D (c a) : (PowerSeries ℂ)ˣ) :
      PowerSeries ℂ) := fun a => by
    rw [← zpow_two_mul_eq_habiroSeries hwv, h.weylTwistExponent_of_rootHom (hl a)]
  have hθ : Function.Injective θ := fun a b hab => hinj <| by
    have := congrArg habiroSeries hab
    simp only [θ, habiroSeries_mapLaurent_T] at this
    have e : (T (2 * D.twistExponentOfRoot (l a)) : ℤ[T;T⁻¹]) =
        T (2 * D.twistExponentOfRoot (l b)) := parameterHom_injective this
    simp only [T, AddMonoidAlgebra.single_left_inj one_ne_zero] at e
    dsimp only
    omega
  obtain ⟨r, hr, hmem⟩ := exists_mul_mem_range_of_sum_prod_pow_mul habiroSeries hθ
    (P := z) (fun j => by simpa only [e] using hz j) y₀
  exact mem_range_habiroSeries_of_mul hy₀ hr hmem

end CartanDatum

end Canon

end
