import Canon.Lemmas.Links2.KZ.AssociatorConjugation
import Canon.Lemmas.RingTheory.GradedCompletionDeriv
import Canon.Published2.KZ.CrossingSeries
import Canon.StrandChord.KohnoDrinfeld

/-!
# Tests for the value of a crossing
-/

namespace Published2.KZ.CrossingSeriesSanity

open PowerSeries Finset StrandChord KZAssociator

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}

/-- **The first terms.** With the block `L = ∑_{j<i} T_{j,i}` and the chord `t = T_{i,i+1}` the
value begins with `s + ħ t s / 2 + ħ² (t² s / 8 + (s [L, t] - [L, t] s) / 24)`. -/
theorem coeff_crossingSeries (T : Fin (n + 1) → Fin (n + 1) → A) (s : A) (i : Fin n) (L t : A)
    (hL : ∑ j ∈ Iio i.castSucc, T j i.castSucc = L) (ht : T i.castSucc i.succ = t) :
    coeff 0 (crossingSeries T s i) = s ∧ coeff 1 (crossingSeries T s i) = (2⁻¹ : ℂ) • (t * s) ∧
      coeff 2 (crossingSeries T s i) = (8⁻¹ : ℂ) • (t ^ 2 * s) +
        (24⁻¹ : ℂ) • (s * (L * t - t * L) - (L * t - t * L) * s) := by
  have e : crossingSeries T s i = Ring.inverse (Associator.eval _root_.KZ.phi _ _) *
    (Associator.expSeries (2⁻¹ : ℂ) (T i.castSucc i.succ) * C s) * Associator.eval _root_.KZ.phi _ _ := rfl
  rw [e, coeff_zero_conj_eval_phi, coeff_one_conj_eval_phi, coeff_two_conj_eval_phi, hL, ht]
  refine ⟨by simp [Associator.expSeries], by simp [Associator.expSeries], ?_⟩
  have hc : ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹) = -24⁻¹ := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    field_simp
    linear_combination (24 : ℂ) * hI
  have h8 : (2⁻¹ * (2 ^ 2)⁻¹ : ℂ) = 8⁻¹ := by norm_num
  simp only [← smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, hc]
  simp [Associator.expSeries, h8, ← smul_neg]

/-- **Transpositions.**  For the chords `T_ab = (a b)` in the group algebra of the permutations,
which act on the tensor powers of a vector space, the associator counts at the third crossing of
four strands. -/
theorem coeff_two_swap :
    coeff 2 (crossingSeries (fun a b : Fin 4 => MonoidAlgebra.of ℂ _ (Equiv.swap a b))
      (MonoidAlgebra.of ℂ _ (Equiv.swap 2 3)) 2) =
    (8⁻¹ : ℂ) • MonoidAlgebra.of ℂ _ (Equiv.swap 2 3) +
      (12⁻¹ : ℂ) • (MonoidAlgebra.of ℂ _ (Equiv.swap 0 3) + MonoidAlgebra.of ℂ _ (Equiv.swap 1 3) -
        MonoidAlgebra.of ℂ _ (Equiv.swap 0 2) - MonoidAlgebra.of ℂ _ (Equiv.swap 1 2)) := by
  have hL : ∑ j ∈ Iio (2 : Fin 3).castSucc, MonoidAlgebra.of ℂ _ (Equiv.swap j (2 : Fin 3).castSucc) =
      MonoidAlgebra.of ℂ _ (Equiv.swap 0 2) + MonoidAlgebra.of ℂ _ (Equiv.swap 1 2) := by
    rw [show Iio (2 : Fin 3).castSucc = {0, 1} by decide, sum_pair (by decide)]
    rfl
  rw [(coeff_crossingSeries _ _ _ _ (MonoidAlgebra.of ℂ _ (Equiv.swap 2 3)) hL rfl).2.2]
  have ht : MonoidAlgebra.of ℂ _ (Equiv.swap (2 : Fin 4) 3) * MonoidAlgebra.of ℂ _ (Equiv.swap 2 3) = 1 := by
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  have h (i : Fin 4) (hi : i < 2) : MonoidAlgebra.of ℂ _ (Equiv.swap (2 : Fin 4) 3) *
      MonoidAlgebra.of ℂ _ (Equiv.swap i 2) * MonoidAlgebra.of ℂ _ (Equiv.swap 2 3) =
      MonoidAlgebra.of ℂ _ (Equiv.swap i 3) := by
    rw [← map_mul, ← map_mul]
    exact congrArg _ ((by decide : ∀ i : Fin 4, i < 2 →
      Equiv.swap 2 3 * Equiv.swap i 2 * Equiv.swap 2 3 = Equiv.swap i 3) i hi)
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  generalize MonoidAlgebra.of ℂ _ (Equiv.swap (2 : Fin 4) 3) = x at *
  generalize MonoidAlgebra.of ℂ _ (Equiv.swap (0 : Fin 4) 2) = p at *
  generalize MonoidAlgebra.of ℂ _ (Equiv.swap (1 : Fin 4) 2) = q at *
  have e : x * ((p + q) * x - x * (p + q)) - ((p + q) * x - x * (p + q)) * x =
      (2 : ℂ) • (x * p * x + x * q * x) - x * x * (p + q) - (p + q) * (x * x) := by
    rw [two_smul]
    noncomm_ring
  rw [e, pow_two, ht, h0, h1, one_mul, one_mul, mul_one]
  module

/-- The first two strands need no associator: their crossing is the braiding `exp(ħ t / 2) s`. -/
theorem crossingSeries_zero (T : Fin (n + 2) → Fin (n + 2) → A) (s : A) :
    crossingSeries T s 0 = Associator.expSeries (2⁻¹ : ℂ) (T 0 1) * C s := by
  have h : Associator.eval _root_.KZ.phi ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∑ j ∈ Finset.Iio (0 : Fin (n + 1)).castSucc, T j (0 : Fin (n + 1)).castSucc)
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ • T (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).succ) = 1 :=
    eval_phi_of_commute (by
      rw [show Iio (0 : Fin (n + 1)).castSucc = ∅ from Finset.eq_empty_of_forall_notMem (by simp)]
      simp)
  change Ring.inverse (Associator.eval _root_.KZ.phi _ _) * _ * Associator.eval _root_.KZ.phi _ _ = _
  rw [h, Ring.inverse_one, one_mul, mul_one]
  rfl

private theorem map_val_smul {f : ChordAlgebra ℂ (Fin (n + 1)) →ₐ[ℂ] A} {ρ : Equiv.Perm (Fin (n + 1)) →* A}
    (h : ∀ τ x, f (ChordAlgebra.pull ℂ (fun a => some (τ.symm a)) x) * ρ τ = ρ τ * f x)
    (x : CompletedHorizontalAlgebra ℂ (Fin (n + 1))) (τ : Equiv.Perm (Fin (n + 1))) :
    PowerSeries.map f.toRingHom (τ • x).1 * C (ρ τ) = C (ρ τ) * PowerSeries.map f.toRingHom x.1 := by
  ext d
  rw [coeff_mul_C, coeff_C_mul]
  exact (congrArg (f · * ρ τ) (CompletedHorizontalAlgebra.component_smul ℂ τ x d)).trans (h τ _)

/-- **The Kohno–Drinfeld representation.**  Let the algebra of chord diagrams on `n + 1` strands and
the permutations of the strands act compatibly.  Then the value of a crossing, for the actions
`T_ab` of the chords and `s` of a transposition, is the action of the value of the generator `σ i`
under the Kohno–Drinfeld representation. -/
theorem liftNCRingHom_kohnoDrinfeldRep (f : ChordAlgebra ℂ (Fin (n + 1)) →ₐ[ℂ] A)
    (ρ : Equiv.Perm (Fin (n + 1)) →* A)
    (h : ∀ τ x, f (ChordAlgebra.pull ℂ (fun a => some (τ.symm a)) x) * ρ τ = ρ τ * f x) (i : Fin n) :
    SkewMonoidAlgebra.liftNCRingHom
        ((PowerSeries.map f.toRingHom).comp
          (GradedCompletion (ChordAlgebra.horizontalPart ℂ (Fin (n + 1)))).val.toRingHom)
        ((C : A →+* A⟦X⟧).toMonoidHom.comp ρ) (fun {x τ} => map_val_smul h x τ)
        (kohnoDrinfeldRep (n + 1) (Braid.BraidGroup.σ i)) =
      crossingSeries (fun a b => f (ChordAlgebra.of ℂ _ (Diagram.chord a b)))
        (ρ (Braid.BraidGroup.adjSwap (n + 1) i)) i := by
  have hΦ : PowerSeries.map f.toRingHom (KohnoDrinfeld.phiAt (n + 1) i).1 = Associator.eval _root_.KZ.phi
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∑ j ∈ Iio i.castSucc,
        f (ChordAlgebra.of ℂ _ (Diagram.chord j i.castSucc)))
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ • f (ChordAlgebra.of ℂ _ (Diagram.chord i.castSucc i.succ))) := by
    have e : ∑ j ∈ Iio i.castSucc, f (ChordAlgebra.of ℂ _ (Diagram.chord j i.castSucc)) =
        f (KohnoDrinfeld.fan (n + 1) i) := by
      rw [← map_sum]
      refine congrArg f ?_
      change _ = ∑ j ∈ univ.filter (· < KohnoDrinfeld.left (n + 1) i), _
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp [KohnoDrinfeld.left, Fin.lt_def]
    rw [e, ← map_smul, ← map_smul, ← map_eval_phi]
    refine congrArg (PowerSeries.map f.toRingHom) (PowerSeries.ext fun d => ?_)
    rfl
  have hE : PowerSeries.map f.toRingHom (GradedCompletion.exp ((2 : ℂ)⁻¹ • GradedCompletion.ofHomogeneous
      (ChordAlgebra.horizontalPart ℂ (Fin (n + 1))) 1 (KohnoDrinfeld.chord (n + 1) i))).1 =
      Associator.expSeries (2⁻¹ : ℂ) (f (ChordAlgebra.of ℂ _ (Diagram.chord i.castSucc i.succ))) := by
    ext d
    refine (congrArg f (GradedCompletion.component_exp_smul_ofHomogeneous_degree_one _ _ d)).trans ?_
    rw [map_smul, map_pow, Associator.expSeries, coeff_mk]
    congr 2
    simp
  have hu : PowerSeries.map f.toRingHom (Ring.inverse (KohnoDrinfeld.phiAt (n + 1) i)).1 =
      Ring.inverse (PowerSeries.map f.toRingHom (KohnoDrinfeld.phiAt (n + 1) i).1) := by
    have h0 := KohnoDrinfeld.component_zero_phi (KohnoDrinfeld.fan (n + 1) i) (KohnoDrinfeld.chord (n + 1) i)
    exact (Ring.inverse_unit ⟨_, PowerSeries.map f.toRingHom (Ring.inverse (KohnoDrinfeld.phiAt (n + 1) i)).1,
      by rw [← map_mul]; exact (congrArg (PowerSeries.map f.toRingHom ·.1) (mul_inverse h0)).trans (map_one _),
      by rw [← map_mul]; exact (congrArg (PowerSeries.map f.toRingHom ·.1) (inverse_mul h0)).trans (map_one _)⟩).symm
  rw [kohnoDrinfeldRep, Braid.BraidGroup.liftMonoid_σ]
  refine (SkewMonoidAlgebra.liftNC_single _ _ _ _).trans ?_
  change PowerSeries.map f.toRingHom ((Ring.inverse (KohnoDrinfeld.phiAt (n + 1) i)).1 * _ * _) * C _ = _
  rw [map_mul, map_mul, mul_assoc, map_val_smul h, hu, hΦ, hE, ← mul_assoc, mul_assoc (Ring.inverse _)]
  rfl

end Published2.KZ.CrossingSeriesSanity
