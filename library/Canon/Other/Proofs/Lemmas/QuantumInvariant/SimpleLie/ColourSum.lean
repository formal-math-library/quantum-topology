import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Parity
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleOperator
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.RootEvaluation
import Canon.Other.Proofs.QuantumInvariant.WRT.StrongKirbyColour
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The colour value of a link from the series of its colourings

Let the coloured invariants of a link be Laurent polynomials in `s`, `s ^ L = v`, such that for
every colour with natural coefficients the series of the combination over the colourings is that
over colourings of slots of the twists times elements of the Habiro ring in `v`. Then the value of
the link in any colour at a root of unity is the combination of the twists times the values of
these elements. The slots need not number the components.

## Main results

* `Canon.CartanDatum.IsFiniteType.isLinkColourValue_sum_of_series`
-/

noncomputable section

namespace Canon.CartanDatum

open LusztigSpecialisation FormalQuantumGroup HabiroRing Finset
open scoped LaurentPolynomial
open LaurentPolynomial (T eval₂)

private theorem prod_zpow_eq_zpow_sum {A : Type*} [CommGroup A] (x : A) {n : ℕ} (a : Fin n → ℤ) :
    ∏ i, x ^ a i = x ^ ∑ i, a i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih, zpow_add]

/-- Two polarised identities: if for all natural coefficients `c` the combinations agree, so do
those with any coefficients in a field of characteristic zero. -/
theorem sum_prod_mul_eq_of_forall_natCast {ι K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {α β : Type*} [Fintype α] [Fintype β] (s : Finset (α → ι)) (t : Finset (β → ι))
    (A : (α → ι) → K) (B : (β → ι) → K)
    (h : ∀ c : ι → ℕ, ∑ g ∈ s, (∏ j, (c (g j) : K)) * A g = ∑ g ∈ t, (∏ j, (c (g j) : K)) * B g)
    (c : ι → K) : ∑ g ∈ s, (∏ j, c (g j)) * A g = ∑ g ∈ t, (∏ j, c (g j)) * B g := by
  have key : ∑ g ∈ s, (∏ j, MvPolynomial.X (g j)) * MvPolynomial.C (A g) =
      ∑ g ∈ t, (∏ j, MvPolynomial.X (g j)) * MvPolynomial.C (B g) :=
    MvPolynomial.funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → K))
      (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective) fun x hx ↦ by
        choose c' hc using fun i ↦ hx i (Set.mem_univ i)
        simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_X, MvPolynomial.eval_C, ← hc, h c']
  simpa [map_sum, map_mul, map_prod] using congrArg (MvPolynomial.eval c) key

variable {I : Type*} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ} {F : SpatialFramedLink} {m n : ℕ}
  {β : BraidGroup m} {f : Fin m → Fin F.numComponents}

/-- The value in the colour `Ω` on every component, from the series of the combinations over the
colourings; `w` is the series of `s`. -/
theorem IsFiniteType.isLinkColourValue_sum_of_series (h : D.IsFiniteType)
    (hfin : IsOfFinOrder (D.rMatrixRoot ζ : ℂ)) (hl : β.IsLabelledClosure F f) (Ω : Colour I ℂ)
    (ε : Fin n → ℤˣ) {w : (PowerSeries ℂ)ˣ}
    (hw : PowerSeries.constantCoeff (w : PowerSeries ℂ) = 1) (hw1 : (w : PowerSeries ℂ) ≠ 1)
    (hwv : parameterHom (T 1) = (w : PowerSeries ℂ) ^ D.weightDenominator)
    (G : (Fin n → I → ℕ) → HabiroRing ℤ) (P : (Fin F.numComponents → I → ℕ) → ℤ[T;T⁻¹])
    (hP : ∀ g ∈ Fintype.piFinset fun _ : Fin F.numComponents => Ω.support,
      IsColouredInvariant D (D.quantumParameter ζ) (D.rMatrixRoot ζ)
        (fun j => WeylModule D (D.quantumParameter ζ) (g j)) β f
        (eval₂ (Int.castRingHom ℂ) (D.rMatrixRoot ζ) (P g)))
    (hsum : ∀ c : (I → ℕ) → ℕ,
      ∑ g ∈ Fintype.piFinset fun _ : Fin F.numComponents => Ω.support,
          (∏ j, (c (g j) : PowerSeries ℂ)) * eval₂ (Int.castRingHom _) w (P g) =
        ∑ g ∈ Fintype.piFinset fun _ : Fin n => Ω.support, (∏ i, (c (g i) : PowerSeries ℂ)) *
          ((∏ i, ((w ^ ((ε i : ℤ) * weylTwistExponent D (g i)) : (PowerSeries ℂ)ˣ) :
              PowerSeries ℂ)) * seriesValue (constantCoeff_parameterHom_T 1) (G g)))
    (hq : IsOfFinOrder (D.quantumParameter ζ : ℂ)) :
    D.IsLinkColourValue ζ F (fun _ => Ω)
      (∑ g ∈ Fintype.piFinset fun _ : Fin n => Ω.support,
        (∏ i, Ω (g i) * ((D.rMatrixRoot ζ ^ ((ε i : ℤ) * weylTwistExponent D (g i)) : ℂˣ) : ℂ)) *
          eval (D.quantumParameter ζ : ℂ) hq (G g)) := by
  classical
  set s := Fintype.piFinset fun _ : Fin n => Ω.support
  set s' := Fintype.piFinset fun _ : Fin F.numComponents => Ω.support
  let A := fun g : Fin n → I → ℕ => ∑ i, (ε i : ℤ) * weylTwistExponent D (g i)
  have hel : ∀ c : (I → ℕ) → ℕ,
      ∑ g ∈ s', (∏ j, (c (g j) : HabiroRing ℤ)) * mapLaurent (P g) =
        ∑ g ∈ s, (∏ i, (c (g i) : HabiroRing ℤ)) *
          (mapLaurent (T (A g)) * expand D.weightDenominator (G g)) := fun c =>
    seriesValue_injective hw hw1 <| by
      simp only [map_sum, map_mul, map_prod, map_natCast, seriesValue_mapLaurent_eq_eval₂ hw,
        seriesValue_expand hw (constantCoeff_parameterHom_T 1) hwv, LaurentPolynomial.eval₂_T]
      rw [hsum c]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Units.coe_prod, prod_zpow_eq_zpow_sum]
  have hnum := fun c : (I → ℕ) → ℕ => congrArg (eval (D.rMatrixRoot ζ : ℂ) hfin) (hel c)
  have e : ((D.rMatrixRoot ζ : ℂ)) ^ D.weightDenominator = (D.quantumParameter ζ : ℂ) := by
    rw [← Units.val_pow_eq_pow_val, h.rMatrixRoot_pow]
  simp only [map_sum, map_mul, map_prod, map_natCast, eval_mapLaurent hfin, eval_expand hfin, e,
    LaurentPolynomial.eval₂_T] at hnum
  have key := sum_prod_mul_eq_of_forall_natCast s' s
    (fun g => eval₂ (Int.castRingHom ℂ) (D.rMatrixRoot ζ) (P g))
    (fun g => ((D.rMatrixRoot ζ ^ A g : ℂˣ) : ℂ) * eval (D.quantumParameter ζ : ℂ) hq (G g))
    hnum fun l => Ω l
  refine ⟨h, m, β, f, hl, ⟨⟨hl.surjective, fun p q => hl.apply_eq_iff p q⟩,
    fun g' => eval₂ (Int.castRingHom ℂ) (D.rMatrixRoot ζ) (P g'), fun g' hg' => ?_, ?_⟩⟩
  · exact hP g' ((@Fintype.mem_piFinset _ (_) _ _ _ _).2 fun j =>
      (@Fintype.mem_piFinset _ (_) _ _ _ _).1 hg' j)
  · refine Eq.trans ?_ ((key.symm).trans (Finset.sum_congr ?_ fun g _ => rfl))
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.prod_mul_distrib, ← Units.coe_prod, prod_zpow_eq_zpow_sum, mul_assoc]
    · ext g
      simp [s']

end Canon.CartanDatum

end
