import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Injective
import Canon.Other.Proofs.QuantumInvariant.UnifiedWRT
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Ohtsuki series determines the unified invariant and the WRT invariants

Every root of unity has a quarter root of the order that the WRT invariant asks for, so a manifold
has at most one unified invariant. Two homology spheres with a common Ohtsuki series then share
the unified invariant and the whole WRT function, as Habiro observes after his Theorem 1.4.
-/

namespace Canon

/-- Every root of unity `ζ` is the fourth power of a primitive `4r`-th root, `r` its order. -/
theorem exists_primitiveRoot_pow_four_eq {ζ : ℂ} (hζ : IsOfFinOrder ζ) :
    ∃ ζ₄ : ℂˣ, IsPrimitiveRoot (ζ₄ : ℂ) (4 * orderOf ζ) ∧ (ζ₄ : ℂ) ^ 4 = ζ := by
  let r := orderOf ζ
  have hr : 0 < r := hζ.orderOf_pos
  have : NeZero r := ⟨hr.ne'⟩
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (4 * r : ℕ))
  have hω : IsPrimitiveRoot ω (4 * r) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hω4 : IsPrimitiveRoot (ω ^ 4) r := hω.pow (by omega) rfl
  obtain ⟨i, -, hi⟩ := hω4.eq_pow_of_pow_eq_one (IsPrimitiveRoot.orderOf ζ).pow_eq_one
  have hir : i.Coprime r := (hω4.pow_iff_coprime hr i).1 (hi ▸ IsPrimitiveRoot.orderOf ζ)
  obtain ⟨j, hj, hjr⟩ : ∃ j, j.Coprime (4 * r) ∧ j % r = i % r := by
    rcases Nat.even_or_odd i with hev | hod
    · have hr2 : r % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one r with h | h
        · exfalso
          exact Nat.not_coprime_of_dvd_of_dvd one_lt_two hev.two_dvd (Nat.dvd_of_mod_eq_zero h) hir
        · exact h
      refine ⟨i + r, Nat.Coprime.mul_right ?_ (by simpa using hir), by simp⟩
      have : (i + r) % 2 = 1 := by rw [Nat.even_iff] at hev; omega
      exact Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 (Nat.odd_iff.2 this))
    · exact ⟨i, Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 hod)) hir,
        rfl⟩
  refine ⟨Units.mk0 (ω ^ j) (pow_ne_zero _ (hω.ne_zero (by omega))), hω.pow_of_coprime j hj, ?_⟩
  rw [Units.val_mk0, ← pow_mul, mul_comm, pow_mul, ← hi]
  exact pow_eq_pow_of_modEq hjr hω4.pow_eq_one

namespace ClosedOrientedManifold

variable {M N : ClosedOrientedManifold 3} {hM : IsIntegralHomologySphere M.carrier}
  {hN : IsIntegralHomologySphere N.carrier} {J K : HabiroRing ℤ}

/-- A manifold has at most one unified invariant, Habiro's Proposition 1.1 applied to it. -/
theorem IsUnifiedWRTInvariant.eq (hJ : M.IsUnifiedWRTInvariant hM J)
    (hK : M.IsUnifiedWRTInvariant hM K) : J = K := by
  refine HabiroRing.eq_of_eval_eq fun ζ hζ => ?_
  obtain ⟨ζ₄, h, rfl⟩ := exists_primitiveRoot_pow_four_eq hζ
  exact (hK _ hζ.orderOf_pos ζ₄ h _).1 ((hJ _ hζ.orderOf_pos ζ₄ h _).2 rfl)

/-- The expansion at `q = 1` of a unified invariant is an Ohtsuki series: it converges at every
root of odd prime power order to the value there. -/
theorem IsUnifiedWRTInvariant.isOhtsukiSeries_taylorOne (hJ : M.IsUnifiedWRTInvariant hM J) :
    M.IsOhtsukiSeries hM (PowerSeries.map (Int.castRingHom ℚ) (HabiroRing.taylorOne J)) :=
  ⟨_, rfl, fun _ hp _ e _ ζ₄ h => ⟨_, (hJ _ (pow_pos hp.pos e) ζ₄ h _).2 rfl,
    HabiroRing.hasPAdicValueAt_taylorOne J hp (by rw [← pow_mul, h.pow_eq_one]) _⟩⟩

/-- The Ohtsuki series of a manifold with a unified invariant `J` is the expansion of `J`. -/
theorem IsUnifiedWRTInvariant.taylorOne_eq (hJ : M.IsUnifiedWRTInvariant hM J)
    {s : PowerSeries ℚ} (hs : M.IsOhtsukiSeries hM s) :
    PowerSeries.map (Int.castRingHom ℚ) (HabiroRing.taylorOne J) = s := by
  obtain ⟨s₀, rfl, hs⟩ := hs
  congr 1
  refine eq_of_hasPAdicValueAt fun p hp hp2 ζ hζ => ?_
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.pos, hζ.pow_eq_one⟩
  obtain ⟨ζ₄, h, hζ₄⟩ := exists_primitiveRoot_pow_four_eq hfin
  subst hζ₄
  have h' : IsPrimitiveRoot (ζ₄ : ℂ) (4 * p ^ 1) := by rwa [pow_one, hζ.eq_orderOf]
  obtain ⟨x, hx, hsx⟩ := hs p hp hp2 1 one_pos ζ₄ h'
  exact ⟨x, (hJ _ (pow_pos hp.pos 1) ζ₄ h' x).1 hx ▸
    HabiroRing.hasPAdicValueAt_taylorOne J hp (e := 1) (by simpa using hζ.pow_eq_one) _, hsx⟩

/-- Two homology spheres that share an Ohtsuki series share the unified invariant and, root by
root, the WRT invariants. -/
theorem IsUnifiedWRTInvariant.eq_of_isOhtsukiSeries (hJ : M.IsUnifiedWRTInvariant hM J)
    (hK : N.IsUnifiedWRTInvariant hN K) {s : PowerSeries ℚ} (hs : M.IsOhtsukiSeries hM s)
    (ht : N.IsOhtsukiSeries hN s) :
    J = K ∧ ∀ (r : ℕ) (ζ₄ : ℂˣ) (x : ℂ), M.IsWRTInvariant r ζ₄ x ↔ N.IsWRTInvariant r ζ₄ x := by
  obtain rfl : J = K := HabiroRing.taylorOne_injective <|
    PowerSeries.map_injective _ Int.cast_injective ((hJ.taylorOne_eq hs).trans (hK.taylorOne_eq ht).symm)
  refine ⟨rfl, fun r ζ₄ x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact (hK r hx.1.1 ζ₄ hx.1.2 x).2 ((hJ r hx.1.1 ζ₄ hx.1.2 x).1 hx)
  · exact (hJ r hx.1.1 ζ₄ hx.1.2 x).2 ((hK r hx.1.1 ζ₄ hx.1.2 x).1 hx)

end ClosedOrientedManifold

end Canon
