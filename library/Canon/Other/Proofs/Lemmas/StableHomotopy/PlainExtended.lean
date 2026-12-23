import Canon.Other.Proofs.StableHomotopy.SymmetryHom
import Canon.Other.Proofs.StableHomotopy.SymmetrySpectra
import Canon.Other.Proofs.Lemmas.StableHomotopy.MapEquiv

/-!
# The spectrum underneath a spectrum with involution

`H(S)` is the kernel of the sign on the extended group `Ĥ(S)`, so the inclusion induces a stable
equivalence of `Σᵐ MTH(S)` with the spectrum underneath `Σᵐ MTH(S)^β`, compatible with the
stabilisations.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Topology

namespace StableSymmetryType

variable (P : StableSymmetryType)

/-- The kernel of the sign is `H(S)`. -/
theorem exists_toExtended_eq {S : Finset ℕ} {a : ℕ} (hS : Disjoint S (auxiliary a))
    (x : P.extended S a) (hx : P.sign S a x = 1) :
    ∃ g, P.toExtended S a hS g = x := by
  obtain ⟨⟨ε, y⟩, hy₁, hy₂⟩ := x
  obtain rfl : ε = 1 := hx
  have hsupp : SupportedOn (S : Set ℕ) (P.matrix _ y) := by
    intro i j h
    by_cases hi : (i : ℕ) ∈ auxiliary a
    · simpa using hy₂ i hi j
    by_cases hj : (j : ℕ) ∈ auxiliary a
    · simpa using column_eq (P.ρ_mul_transpose y) (hy₂ j hj) i
    · exact hy₁ i j (h.imp (fun h' h'' => by simp_all) fun h' h'' => by simp_all)
  obtain ⟨g, hg⟩ := P.exists_incl_eq (bound_mono Finset.subset_union_left) y fun i j h =>
    hsupp i j (h.imp (fun h' h'' => h' (lt_bound h'')) fun h' h'' => h' (lt_bound h''))
  refine ⟨⟨g, fun i j h => ?_⟩, Subtype.ext (Prod.ext rfl hg)⟩
  have hb := bound_mono (Finset.subset_union_left (s₁ := S) (s₂ := auxiliary a))
  have e := hsupp (Fin.castLE hb i) (Fin.castLE hb j) h
  rw [← hg, P.matrix_incl] at e
  simpa [extendMatrix, Fin.ext_iff] using e

/-- The inclusion of `H(S)` in the extended group is injective. -/
theorem toExtended_injective {S : Finset ℕ} {a : ℕ} (hS : Disjoint S (auxiliary a)) :
    Function.Injective (P.toExtended S a hS) := fun g h e =>
  Subtype.ext (P.incl_injective _ (congrArg (fun x : P.extended S a => x.1.2) e))

variable {P}
variable {S T : Finset ℕ} {s a : ℕ} (hS : Disjoint S (auxiliary a))
  (hT : Disjoint T (auxiliary a)) (hsS : s ∈ S) (hsT : s ∈ T)

/-- The inclusion of `H(S)` in the extended group. -/
abbrev plainExtended : (P.plainDatum S).Map (P.extendedDatum S a hS) where
  coord := Function.Embedding.refl _
  hom := P.toExtended S a hS
  continuous_hom := P.continuous_toExtended S a hS
  mem_N g _ := by
    change signToTwo (P.sign S a (P.toExtended S a hS g)) = 1
    rw [sign_toExtended, map_one]
  extendsMatrix g := ⟨fun i j => congrFun (congrFun
    (P.coe_extendedRho_toExtended S a hS g) i) j, fun _ _ h => absurd h (by simp)⟩

include hsS in
/-- The inclusion of `H(S)` in the extended group induces a stable equivalence. -/
theorem stableEquivalences_plainExtended :
    stableEquivalences ((plainExtended (P := P) hS).spectrumMap) := by
  have hker : ∀ x, x ∈ (P.extendedDatum S a hS).N ↔ P.sign S a x = 1 := fun x => by
    change signToTwo (P.sign S a x) = 1 ↔ _
    exact ⟨fun h => signToTwo_injective (h.trans (map_one _).symm), fun h => by rw [h, map_one]⟩
  obtain ⟨k, hk⟩ := P.sign_surjective hS hsS (-1)
  let c : ℤˣ → P.extended S a := fun e => if e = 1 then 1 else k⁻¹
  let τ : P.extended S a → P.extended S a := fun y => y * c (P.sign S a y)
  have hτ : ∀ y, P.sign S a (τ y) = 1 := fun y => by
    rcases Int.units_eq_one_or (P.sign S a y) with h | h <;>
      simp [τ, c, h, hk, show (-1 : ℤˣ) ≠ 1 by decide]
  have hc : Continuous τ := continuous_id.mul ((continuous_of_discreteTopology (f := c)).comp
    (continuous_fst.comp continuous_subtype_val))
  have hi : IsEmbedding (P.toExtended S a hS) := ((P.continuous_toExtended S a hS).isClosedEmbedding
    (P.toExtended_injective hS)).isEmbedding
  choose r hr using fun y => P.exists_toExtended_eq hS (τ y) (hτ y)
  refine (plainExtended (P := P) hS).stableEquivalences_spectrumMap (fun _ => rfl)
    ⟨r, hi.continuous_iff.2 (hc.congr fun y => (hr y).symm)⟩ (fun n _ y => ?_) fun y hy =>
      (P.exists_toExtended_eq hS y ((hker y).1 hy)).imp
        fun g hg => ⟨trivial, hg⟩
  refine P.toExtended_injective hS ((hr _).trans ?_)
  simp only [map_mul, ContinuousMap.coe_mk, hr]
  simp [τ, sign_toExtended, mul_assoc]

/-- The stabilisation of the spectra with involution lifts the one of the spectra underneath. -/
theorem plainExtended_reflectionMap (h : S ⊆ T) :
    (plainExtended (P := P) hS).spectrumMap ≫ (P.reflectionMap hS hT hsS hsT h).hom =
      P.bordismMap h ≫ (plainExtended (P := P) hT).spectrumMap := by
  let H : (P.plainDatum S).Map (P.extendedDatum T a hT) :=
    { coord := coordIncl h
      hom := (P.extendedMap a h).comp (P.toExtended S a hS)
      continuous_hom := (P.continuous_extendedMap a h).comp (P.continuous_toExtended S a hS)
      mem_N := fun g _ => (plainExtended (P := P) hS).mem_N g trivial
      extendsMatrix := fun g => by
        have h' := P.extendsMatrix_extendedMap h hS hT (P.toExtended S a hS g)
        rw [P.coe_extendedRho_toExtended S a hS g] at h'
        exact h' }
  exact ((plainExtended (P := P) hS).spectrumMap_comp (P.extendedDatumMap a hS hT h) H
    (fun _ => rfl) fun _ => rfl).trans
    (ThomDatum.Map.spectrumMap_comp (P.plainMap h) (plainExtended (P := P) hT) H (fun _ => rfl)
      fun g => P.extendedMap_toExtended a h hS hT g).symm

end StableSymmetryType

end StableHomotopy

end Canon

end
