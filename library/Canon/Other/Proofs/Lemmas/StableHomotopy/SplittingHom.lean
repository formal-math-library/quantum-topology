import Canon.Other.Proofs.StableHomotopy.SymmetryHom

/-!
# The squares of the homomorphism of a splitting

Over the sign `prodHom` is the second projection, its matrices are those of `H(S \ s)` with the
sign at the coordinate `s`, and it is natural in the set of coordinates.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open Matrix

namespace StableSymmetryType

namespace Splitting

variable {P : StableSymmetryType} {s a : ℕ} {hs : Disjoint {s} (auxiliary a)}
  (σ : P.Splitting s a hs) {S : Finset ℕ} (hS : Disjoint S (auxiliary a)) (hsS : s ∈ S)

theorem sign_signHom (e : ℤˣ) : P.sign S a (σ.signHom hsS e) = e := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp
  · rw [signHom_neg_one, sign_extendedMap, σ.sign_element]

theorem continuous_prodHom : Continuous (σ.prodHom hS hsS) :=
  (((P.continuous_toExtended S a hS).comp (P.continuous_pullbackMap _)).comp continuous_fst).mul
    ((continuous_of_discreteTopology (f := σ.signHom hsS)).comp continuous_snd)

theorem sign_prodHom (x : P.pullback (S.erase s) × ℤˣ) :
    P.sign S a (σ.prodHom hS hsS x) = x.2 := by
  simp [prodHom, sign_toExtended, sign_signHom]

/-- The matrix of a sign under the splitting: the sign at `s` and the identity elsewhere. -/
theorem coe_extendedRho_signHom (e : ℤˣ) :
    (P.extendedRho S a hS (σ.signHom hsS e)).1 =
      Matrix.diagonal fun i : S => if (i : ℕ) = s then ((e : ℤ) : ℝ) else 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp
  · rw [signHom_neg_one]
    obtain ⟨h1, h2⟩ := P.extendsMatrix_extendedMap (Finset.singleton_subset_iff.2 hsS) hs hS
      σ.element
    ext i j
    by_cases hi : (i : ℕ) = s
    · by_cases hj : (j : ℕ) = s
      · obtain rfl : i = coordIncl (Finset.singleton_subset_iff.2 hsS)
            ⟨s, Finset.mem_singleton_self s⟩ := Subtype.ext hi
        obtain rfl : j = coordIncl (Finset.singleton_subset_iff.2 hsS)
            ⟨s, Finset.mem_singleton_self s⟩ := Subtype.ext hj
        rw [h1, σ.rho_element]
        simp
      · rw [h2 _ _ (Or.inr fun h => hj (Finset.mem_singleton.1 ((mem_range_coordIncl _).1 h)))]
        simp [show i ≠ j from fun e => hj (e ▸ hi)]
    · rw [h2 _ _ (Or.inl fun h => hi (Finset.mem_singleton.1 ((mem_range_coordIncl _).1 h)))]
      simp [Matrix.diagonal_apply, hi]

theorem extendedRho_prodHom_apply (x : P.pullback (S.erase s) × ℤˣ) (i j : S) :
    (P.extendedRho S a hS (σ.prodHom hS hsS x)).1 i j =
      (P.pullbackRho S (P.pullbackMap (S.erase_subset s) x.1)).1 i j *
        if (j : ℕ) = s then ((x.2 : ℤ) : ℝ) else 1 := by
  simp only [prodHom, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, Submonoid.coe_mul,
    coe_extendedRho_signHom, coe_extendedRho_toExtended, Matrix.mul_diagonal]

theorem prodHom_extendedMap {T : Finset ℕ} (hT : Disjoint T (auxiliary a)) (h : S ⊆ T)
    (x : P.pullback (S.erase s) × ℤˣ) :
    P.extendedMap a h (σ.prodHom hS hsS x) =
      σ.prodHom hT (h hsS) (P.pullbackMap (Finset.erase_subset_erase s h) x.1, x.2) := by
  simp only [prodHom, MonoidHom.coe_mk, OneHom.coe_mk, map_mul,
    P.extendedMap_toExtended a h hS hT, P.pullbackMap_comp]
  congr 1
  rcases Int.units_eq_one_or x.2 with he | he <;> rw [he]
  · simp
  · rw [signHom_neg_one, signHom_neg_one, P.extendedMap_comp]

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
