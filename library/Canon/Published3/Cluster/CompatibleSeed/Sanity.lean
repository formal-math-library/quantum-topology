/-
Tests of the quantum seed of a compatible pair.
-/
import Canon.Lemmas.Cluster.ToricFrameSeed
import Canon.Published3.Cluster.CompatiblePair.Sanity
import Canon.Published3.Cluster.CompatibleSeed

/-!
# The quantum seed of a compatible pair, tested

* The matrices of the seed are those of the pair, and every quantum seed has the matrices of a
  compatible pair.
* The frame is a toric frame, with the values and the commutation relations of the generators of
  the quantum torus.
* The compatible pair of the coordinate ring of `SL₃`, Example 3.2 of Berenstein and Zelevinsky,
  has a quantum seed.
-/

namespace Published3.QuantumSeedSanity

open Cluster Matrix Skein QuantumSeed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
  {k : Type*} [CommRing k] [IsDomain k]

variable (v : kˣ) (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)
  (hB : ∀ i j : ex, B i j = -B j i) (h : IsCompatiblePair B Λ)

/-- The two matrices of the seed of a compatible pair are those of the pair. -/
theorem ofCompatiblePair_B_Λ :
    (ofCompatiblePair v B Λ hB h).B = B ∧ (ofCompatiblePair v B Λ hB h).Λ = Λ :=
  ⟨rfl, rfl⟩

/-- The frame sends an integer vector to the generator of the quantum torus with this exponent. -/
theorem ofCompatiblePair_M (c : ι → ℤ) : (ofCompatiblePair v B Λ hB h).M c =
    QuantumTorus.toFractionField v (TorusModel.form Λ) (QuantumTorus.e v (TorusModel.form Λ) c) :=
  rfl

/-- The frame is a toric frame in the skew field of fractions of the quantum torus of `Λ`. -/
theorem isToricFrame : IsToricFrame v (TorusModel.form Λ) (ofCompatiblePair v B Λ hB h).M :=
  (ofCompatiblePair v B Λ hB h).isToricFrame (AddEquiv.refl _) fun _ _ => rfl

/-- The variables `X i` and `X j` commute up to the power `q ^ Λ i j`, where `q = v ^ 2`. -/
theorem variables_comm (i j : ι) :
    let X (i : ι) := (ofCompatiblePair v B Λ hB h).M (Pi.single i 1)
    X i * X j = (v ^ (2 * Λ i j)) • (X j * X i) := by
  intro X
  have h1 := (ofCompatiblePair v B Λ hB h).M_comm (Pi.single i 1) (Pi.single j 1)
  have h2 := TorusModel.form_single Λ i j
  rw [TorusModel.form_apply] at h2
  refine h1.trans ?_
  change v ^ (2 * (Pi.single i 1 ⬝ᵥ Λ *ᵥ Pi.single j 1)) • _ = _
  rw [h2]

/-- In the quantum seed of the example `X 2` and `X 0` commute up to the factor `q⁻¹ = v ^ (-2)`. -/
theorem variables_comm_example (v : kˣ) :
    let S := ofCompatiblePair v exampleB (-exampleΛ) (by decide) isCompatiblePair_example
    S.M (Pi.single 2 1) * S.M (Pi.single 0 1) =
      (v ^ (-2 : ℤ)) • (S.M (Pi.single 0 1) * S.M (Pi.single 2 1)) :=
  variables_comm v exampleB (-exampleΛ) (by decide) isCompatiblePair_example 2 0

end Published3.QuantumSeedSanity
