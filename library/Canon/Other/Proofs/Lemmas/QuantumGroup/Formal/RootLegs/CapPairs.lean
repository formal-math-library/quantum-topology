import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.LegAction

/-!
# Closing pairs of legs of the completed tensor powers of `U_√ℏ` by caps

A cap run from right to left multiplies the left leg by the antipode of the right one.

## Main definitions

* `Canon.FormalQuantumGroup.capPairs`: the legs `2 a`, `2 a + 1` sent to `x S(y)` in the leg `a`.

## Main results

* `Canon.FormalQuantumGroup.capPairs_mul`, `capPairs_mul_eq`: products, absorption on the right.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {m : ℕ}

/-- Two legs with the same half and the same parity are equal. -/
theorem half_ne_or_parity_ne {i j : Fin (m * 2)} (hij : i ≠ j) :
    (⟨(i : ℕ) / 2, by omega⟩ : Fin m) ≠ ⟨(j : ℕ) / 2, by omega⟩ ∨
      decide ((i : ℕ) % 2 = 1) ≠ decide ((j : ℕ) % 2 = 1) := by
  by_cases h2 : (i : ℕ) / 2 = (j : ℕ) / 2
  · right
    have hne : (i : ℕ) % 2 ≠ (j : ℕ) % 2 := fun h3 ↦ hij (Fin.ext (by omega))
    simp only [ne_eq, decide_eq_decide]
    omega
  · exact Or.inl fun h3 ↦ h2 (congrArg Fin.val h3)

/-- The cap of the pairs of consecutive legs: `x ⊗ y` in the legs `2 a`, `2 a + 1` becomes
`x S(y)` in the leg `a`. -/
def capPairs : RootPower D.a d (m * 2) →ₗ[PowerSeries k] RootPower D.a d m :=
  (legAction h (σ := fun i : Fin (m * 2) ↦ (⟨(i : ℕ) / 2, by omega⟩ : Fin m))
    (side := fun i ↦ decide ((i : ℕ) % 2 = 1))
    fun _ _ hij ↦ half_ne_or_parity_ne hij).toLinearMap.flip 1

/-- The cap of a product is the left factor acting on the cap of the right one. -/
theorem capPairs_mul (x y : RootPower D.a d (m * 2)) :
    capPairs h (x * y) =
      legAction h (σ := fun i : Fin (m * 2) ↦ (⟨(i : ℕ) / 2, by omega⟩ : Fin m))
        (side := fun i ↦ decide ((i : ℕ) % 2 = 1))
        (fun _ _ hij ↦ half_ne_or_parity_ne hij) x (capPairs h y) := by
  simp [capPairs]

/-- What is capped to `1` is absorbed on the right. -/
theorem capPairs_mul_eq (x : RootPower D.a d (m * 2)) {z : RootPower D.a d (m * 2)}
    (hz : capPairs h z = 1) : capPairs h (x * z) = capPairs h x := by
  rw [capPairs_mul, hz]
  rfl

end Canon.FormalQuantumGroup

end
