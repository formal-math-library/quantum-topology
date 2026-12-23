import Canon.Hopf.Triplet
import Canon.Lemmas.Hopf.FRT.Comatrix
import Canon.Lemmas.Links3.Hopf.SweedlerForms
import Canon.Published3.Hopf.SkewPairing
import Canon.RingTheory.Bialgebra.Coquasitriangular.Sanity
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for skew pairings of bialgebras

* Links: for Hopf algebras a skew pairing is the pairing of a Hopf doublet; every coquasitriangular
  form is a skew pairing.
* Example: a universal `r`-form on Sweedler's algebra.
* Counterexamples: the zero form; the same form with its arguments exchanged, so that the order of
  the factors is reversed on the other side; a form that breaks only the rule for products in the
  second argument.
* The representation on a comodule has the matrices `σ a (u i j)`; its values on Sweedler's algebra,
  as a comodule over itself, tell the two legs of a coaction apart, and it is natural.
-/

namespace Published3.SkewPairingSanity

open TensorProduct Coalgebra Hopf

noncomputable section

/-- Link. For Hopf algebras a skew pairing is the same as the pairing of a Hopf doublet. -/
theorem isSkewPairing_iff_isDoubletPairing {k A B : Type*} [CommSemiring k] [Semiring A]
    [HopfAlgebra k A] [Semiring B] [HopfAlgebra k B] (σ : A →ₗ[k] B →ₗ[k] k) :
    IsSkewPairing σ ↔ IsDoubletPairing σ :=
  ⟨fun h => ⟨h.mul_left, h.mul_right, h.one_left, h.one_right⟩,
    fun h => ⟨h.mul_left, h.mul_right, h.one_left, h.one_right⟩⟩

section Coquasitriangular

variable {k H : Type*} [CommRing k] [Ring H] [Bialgebra k H]

/-- Link. A coquasitriangular form is a skew pairing of the bialgebra with itself. -/
theorem isSkewPairing_of_isCoquasitriangular {r : H →ₗ[k] H →ₗ[k] k}
    (h : HopfAlgebra.IsCoquasitriangular r) : IsSkewPairing r where
  mul_left := h.apply_mul_left
  mul_right a b b' := h.apply_mul_right a b' b
  one_left := CoquasitriangularSanity.apply_one_left h
  one_right := CoquasitriangularSanity.apply_one_right h

/-- Counterexample. The zero form is not a skew pairing. -/
theorem not_isSkewPairing_zero [Nontrivial k] : ¬ IsSkewPairing (0 : H →ₗ[k] H →ₗ[k] k) :=
  fun h => by simpa using h.one_left 1

end Coquasitriangular

section Examples

/-- Example. A universal `r`-form on Sweedler's algebra is a skew pairing. -/
theorem isSkewPairing_sweedlerForm : IsSkewPairing sweedlerForm where
  mul_left a a' b := by
    simp only [comul_sweedler, map_add, map_smul]
    simp [sweedlerForm_apply]
    ring
  mul_right a b b' := by
    simp only [comul_sweedler, map_add, map_smul]
    simp [sweedlerForm_apply]
    ring
  one_left b := by simp [sweedlerForm_apply]
  one_right a := by simp [sweedlerForm_apply]

/-- Counterexample. The same form with its two arguments exchanged is not a skew pairing: the two
product rules differ in the order of the factors. -/
theorem not_isSkewPairing_sweedlerForm_flip : ¬ IsSkewPairing sweedlerForm.flip := by
  intro h
  have h1 := h.mul_right Sweedler.x Sweedler.g Sweedler.x
  simp [sweedlerForm_apply] at h1
  norm_num at h1

/-- Counterexample. A form on Sweedler's algebra that is multiplicative in the first argument, but
not in the second, is not a skew pairing. -/
theorem not_isSkewPairing_sweedlerHalfForm : ¬ IsSkewPairing sweedlerHalfForm := by
  intro h
  have h1 := h.mul_right Sweedler.g Sweedler.x Sweedler.x
  simp [sweedlerHalfForm_apply] at h1

end Examples

section Representation

variable {k A B M N : Type*} [CommRing k] [Ring A] [Bialgebra k A] [Ring B] [Bialgebra k B]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {σ : A →ₗ[k] B →ₗ[k] k}

/-- Value. If the coaction sends `m` to `∑ i, n i ⊗ b i`, then `a` sends it to
`∑ i, σ a (b i) • n i`. -/
theorem comoduleRep_apply (hσ : IsSkewPairing σ) (P : RightComodule k B M) {ι : Type*}
    (s : Finset ι) (n : ι → M) (b : ι → B) {m : M} (hm : P.coact m = ∑ i ∈ s, n i ⊗ₜ b i) (a : A) :
    hσ.comoduleRep P a m = ∑ i ∈ s, σ a (b i) • n i := by
  change TensorProduct.rid k M ((σ a).lTensor M (P.coact m)) = _
  simp [hm]

/-- Property. A map of comodules is a map of the representations. -/
theorem comoduleRep_natural (hσ : IsSkewPairing σ) (P : RightComodule k B M)
    (Q : RightComodule k B N) (f : M →ₗ[k] N) (hf : Q.coact ∘ₗ f = f.rTensor B ∘ₗ P.coact) (a : A)
    (m : M) : hσ.comoduleRep Q a (f m) = f (hσ.comoduleRep P a m) := by
  change TensorProduct.rid k N ((σ a).lTensor N (Q.coact (f m))) =
    f (TensorProduct.rid k M ((σ a).lTensor M (P.coact m)))
  rw [show Q.coact (f m) = f.rTensor B (P.coact m) from LinearMap.congr_fun hf m]
  induction P.coact m using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x b => simp

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The right comodule on the column vectors with the coaction `e j ↦ ∑ i, e i ⊗ u i j`, for a
matrix `u` with `Δ (u i j) = ∑ l, u i l ⊗ u l j` and `ε (u i j) = δ i j`. -/
def columnComodule {u : Matrix κ κ B} (hu : Bialgebra.IsComatrix (k := k) u) :
    RightComodule k B (κ → k) where
  coact := (Pi.basisFun k κ).constr k fun j => ∑ i, Pi.single i 1 ⊗ₜ u i j
  coassoc := (Pi.basisFun k κ).ext fun j => by
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, hu.comul_apply, tmul_sum]
    simp only [← Pi.basisFun_apply, Module.Basis.constr_basis, sum_tmul, map_sum,
      LinearEquiv.coe_coe, assoc_tmul]
    exact Finset.sum_comm
  coact_counit := (Pi.basisFun k κ).ext fun j => by
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_sum, LinearMap.lTensor_tmul,
      hu.counit_apply]
    simp

/-- Value. On the comodule of column vectors with the matrix `u` the element `a` acts by the matrix
with the entries `σ a (u i j)`. -/
theorem toMatrix_comoduleRep_columnComodule (hσ : IsSkewPairing σ) {u : Matrix κ κ B}
    (hu : Bialgebra.IsComatrix (k := k) u) (a : A) (i j : κ) :
    LinearMap.toMatrix' (hσ.comoduleRep (columnComodule hu) a) i j = σ a (u i j) := by
  have h : (columnComodule hu).coact (Pi.single j 1) = ∑ i, Pi.single i 1 ⊗ₜ u i j := by
    rw [← Pi.basisFun_apply]
    exact (Pi.basisFun k κ).constr_basis k _ j
  rw [LinearMap.toMatrix'_apply, comoduleRep_apply hσ _ _ _ _ h]
  simp [Pi.single_apply]

end Representation

/-- Value. On Sweedler's algebra, as a comodule over itself, the generator `x` sends itself to `1`:
in `Δ x = x ⊗ g + 1 ⊗ x` only the second legs are paired with `x`. -/
theorem comoduleRep_sweedler_x (hσ : IsSkewPairing sweedlerForm) :
    hσ.comoduleRep (RightComodule.self ℚ (Sweedler ℚ)) Sweedler.x Sweedler.x = 1 := by
  have h : (RightComodule.self ℚ (Sweedler ℚ)).coact Sweedler.x =
      ∑ i : Fin 2, (![Sweedler.x, 1] i : Sweedler ℚ) ⊗ₜ[ℚ] (![Sweedler.g, Sweedler.x] i) := by
    rw [Fin.sum_univ_two]
    exact Sweedler.comul_x
  rw [comoduleRep_apply _ _ _ _ _ h, Fin.sum_univ_two]
  simp [sweedlerForm_apply]

end

end Published3.SkewPairingSanity
