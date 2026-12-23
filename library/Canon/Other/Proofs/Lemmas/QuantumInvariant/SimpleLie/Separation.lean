import Canon.Other.Proofs.Lemmas.QuantumGroup.HighestRoot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Separation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.Root
import Canon.Other.Proofs.QuantumInvariant.WRT.SimpleLie

/-!
# The roots of integer levels separate the Habiro ring

The roots `ξ` of the levels `ℓ`, multiples of the lacing number from `d h^∨` on, have all these
`ℓ` as orders, in particular `d p ^ k` for a prime `p` not dividing `d` and all large `k`. So an
element of the Habiro ring is determined by its values there, and a manifold has at most one
unified invariant for a simple Lie algebra once the roots of these levels lie in `Z'_g`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 8.

## Main results

* `Canon.CartanDatum.IsNormalisedSimple.eq_of_forall_kirbyLevelRoot`
* `Canon.CartanDatum.IsNormalisedSimple.eq_of_forall_isWRTRoot`
* `Canon.ClosedOrientedManifold.lieUnifiedInvariant_eq`
-/

noncomputable section

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I}

/-- Elements of the Habiro ring with the same values at the roots of the levels that are multiples
of the lacing number, from `d h^∨` on, are equal. -/
theorem IsNormalisedSimple.eq_of_forall_kirbyLevelRoot (hD : D.IsNormalisedSimple)
    {f g : HabiroRing ℤ}
    (h : ∀ ℓ : ℕ, ℓ ≠ 0 → D.lacingNumber ∣ ℓ → D.lacingNumber * D.dualCoxeterNumber ≤ ℓ →
      ∀ hξ : IsOfFinOrder ((D.kirbyLevelRoot ℓ ^ (2 * D.connectionIndex) : ℂˣ) : ℂ),
        HabiroRing.eval _ hξ f = HabiroRing.eval _ hξ g) :
    f = g := by
  have hmem := hD.1.1.lacingNumber_mem
  have hN := hD.1.1.connectionIndex_pos.ne'
  set d := D.lacingNumber
  have hd1 : 1 ≤ d := hmem.1
  have hd3 : d ≤ 3 := hmem.2
  have hd : d = 1 ∨ d.Prime := by interval_cases d <;> norm_num
  refine HabiroRing.eq_of_eval_eq_at_orders (p := 5) (K := d * D.dualCoxeterNumber) hd
    (by norm_num) (fun hdvd ↦ by have := Nat.le_of_dvd (by omega) hdvd; omega) fun k hk ↦ ?_
  have hle : d * D.dualCoxeterNumber ≤ d * 5 ^ k :=
    (hk.trans (Nat.lt_pow_self (by norm_num)).le).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hℓ : d * 5 ^ k ≠ 0 := by positivity
  have ho := orderOf_kirbyLevelRoot_pow (D := D) hN hℓ
  have hξ : IsOfFinOrder ((D.kirbyLevelRoot (d * 5 ^ k) ^ (2 * D.connectionIndex) : ℂˣ) : ℂ) :=
    (Units.coeHom ℂ).isOfFinOrder (isOfFinOrder_kirbyLevelRoot hN hℓ).pow
  exact ⟨_, hξ, by rw [orderOf_units, ho], h _ hℓ (dvd_mul_right _ _) hle hξ⟩

/-- When the roots of these levels lie in `Z'_g`, elements of the Habiro ring with the same values
at the `ξ` of order divisible by the lacing number coming from `Z'_g` are equal. -/
theorem IsNormalisedSimple.eq_of_forall_isWRTRoot (hD : D.IsNormalisedSimple)
    (hroot : ∀ ℓ : ℕ, D.lacingNumber ∣ ℓ → D.lacingNumber * D.dualCoxeterNumber ≤ ℓ → ℓ ≠ 0 →
      D.IsWRTRoot (D.kirbyLevelRoot ℓ))
    {f g : HabiroRing ℤ}
    (h : ∀ (ξ : ℂˣ) (hξ : IsOfFinOrder ξ), D.lacingNumber ∣ orderOf ξ →
      ∀ ζ : ℂˣ, D.IsWRTRoot ζ → ζ ^ (2 * D.connectionIndex) = ξ →
        HabiroRing.eval (ξ : ℂ) ((Units.coeHom ℂ).isOfFinOrder hξ) f =
          HabiroRing.eval (ξ : ℂ) ((Units.coeHom ℂ).isOfFinOrder hξ) g) :
    f = g := by
  refine hD.eq_of_forall_kirbyLevelRoot fun ℓ hℓ hdvd hle hξ ↦ ?_
  have hN := hD.1.1.connectionIndex_pos.ne'
  exact h _ (isOfFinOrder_kirbyLevelRoot hN hℓ).pow
    (by rwa [orderOf_kirbyLevelRoot_pow hN hℓ]) _ (hroot ℓ hdvd hle hℓ) rfl

end Canon.CartanDatum

namespace Canon.ClosedOrientedManifold

variable {I : Type*} [Fintype I] {D : CartanDatum I} {M N : ClosedOrientedManifold 3}
  {J K : HabiroRing ℤ}

/-- When the roots of the levels lie in `Z'_g`, manifolds with the same invariants there have the
same unified invariant; in particular a manifold has at most one. -/
theorem lieUnifiedInvariant_eq (hD : D.IsNormalisedSimple)
    (hroot : ∀ ℓ : ℕ, D.lacingNumber ∣ ℓ → D.lacingNumber * D.dualCoxeterNumber ≤ ℓ → ℓ ≠ 0 →
      D.IsWRTRoot (D.kirbyLevelRoot ℓ))
    (hJ : ∀ (ξ : ℂˣ) (hξ : IsOfFinOrder ξ), D.lacingNumber ∣ orderOf ξ →
      ∀ ζ : ℂˣ, D.IsWRTRoot ζ → ζ ^ (2 * D.connectionIndex) = ξ →
        ∀ x : ℂ, M.IsLieWRTInvariant D ζ x ↔
          x = HabiroRing.eval (ξ : ℂ) ((Units.coeHom ℂ).isOfFinOrder hξ) J)
    (hK : ∀ (ξ : ℂˣ) (hξ : IsOfFinOrder ξ), D.lacingNumber ∣ orderOf ξ →
      ∀ ζ : ℂˣ, D.IsWRTRoot ζ → ζ ^ (2 * D.connectionIndex) = ξ →
        ∀ x : ℂ, N.IsLieWRTInvariant D ζ x ↔
          x = HabiroRing.eval (ξ : ℂ) ((Units.coeHom ℂ).isOfFinOrder hξ) K)
    (h : ∀ ζ x, D.IsWRTRoot ζ → M.IsLieWRTInvariant D ζ x → N.IsLieWRTInvariant D ζ x) :
    J = K :=
  hD.eq_of_forall_isWRTRoot hroot fun ξ hξ hdvd ζ hζ he ↦
    (hK ξ hξ hdvd ζ hζ he _).1 (h ζ _ hζ ((hJ ξ hξ hdvd ζ hζ he _).2 rfl))

end Canon.ClosedOrientedManifold

end
