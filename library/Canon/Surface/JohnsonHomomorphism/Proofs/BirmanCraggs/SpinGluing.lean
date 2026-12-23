/-
Regluings by spin words have the residue of the word.
-/
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.MarkedFamily
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.WordSurgery

/-!
# Regluing by a spin word

A system of bands realising the letters of the model turns a word into a word of twists of the
collared surface. When the marked pairing times the sign of the system is the Seifert form, a
closed spin word for it reglues the sphere to a homology sphere with the residue of the word.

## Main results

* `StableMappingClass.BirmanCraggs.wordResidue_units_smul`: the sign of the form does not matter.
* `StableMappingClass.BandSystem.isRokhlinInvariantMod2_of_spinWord`.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff

namespace StableMappingClass

open StableMappingClass.Torelli (HandleFree)

open BirmanCraggs
open Surface.Johnson (wordStabilizer)

namespace BirmanCraggs

variable {m : Type*} [Fintype m] {n : ℕ} (S : Matrix m m ℤ) (C : Matrix m (Fin n) ℤ)
  (ε : Fin n → ℤˣ) (τ : ℤˣ)

/-- A sign of the form comes out of the linking matrix, changing the signs of the letters. -/
theorem wordMatrix_units_smul :
    wordMatrix ((τ : ℤ) • S) C ε = (τ : ℤ) • wordMatrix S C fun i => τ * ε i := by
  have hτ : (τ : ℤ) * τ = 1 := by simp [← Units.val_mul]
  ext i j
  simp only [wordMatrix, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Units.val_mul]
  split_ifs
  · rfl
  · rfl
  · rw [mul_sub, ← mul_assoc, hτ, one_mul]

/-- A word is closed whatever the sign of the form. -/
theorem IsClosedWord.of_units_smul (h : IsClosedWord ((τ : ℤ) • S) C ε) :
    IsClosedWord S C fun i => τ * ε i := by
  classical
  have hτ : (τ : ℤ) * τ = 1 := by simp [← Units.val_mul]
  have hT : wordTriangle ((τ : ℤ) • S) C ε = (τ : ℤ) • wordTriangle S C fun i => τ * ε i := by
    rw [wordTriangle, wordTriangle, wordMatrix_units_smul, smul_sub, Matrix.mul_smul,
      Matrix.smul_mul]
  have hi : (wordTriangle ((τ : ℤ) • S) C ε)⁻¹ =
      (τ : ℤ) • (wordTriangle S C fun i => τ * ε i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hT, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hτ, one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_det_wordTriangle S C _)]
  rw [IsClosedWord, hi, Matrix.mul_smul, Matrix.smul_mul] at h
  unfold IsClosedWord
  have h' := congrArg ((τ : ℤ) • ·) h
  simpa only [smul_zero, smul_smul, hτ, one_smul] using h'

/-- The sign of the form does not change the residue of a closed word along odd curves. -/
theorem wordResidue_units_smul (h : IsClosedWord S C fun i => τ * ε i)
    (hq : ∀ i, Odd ((Cᵀ * S * C) i i)) :
    wordResidue ((τ : ℤ) • S) C ε = wordResidue S C fun i => τ * ε i := by
  rcases Int.units_eq_one_or τ with rfl | rfl
  · simp [wordResidue]
  have hd := Canon.IntegralForm.eight_dvd_signature (isEven_wordMatrix S C _ hq) h.isUnit_det
  simp only [wordResidue, wordMatrix_units_smul] at *
  rw [Canon.IntegralForm.signature_eq_neg_of_signs (s := fun _ => (1 : ℤˣ))
    (B := wordMatrix S C fun i => -1 * ε i) (fun i j => by simp)]
  rw [Int.neg_ediv_of_dvd hd, Int.cast_neg, ZMod.neg_eq_self_mod_two]

end BirmanCraggs

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] {X : Type*} [TopologicalSpace X]
  {i : C(X, F)} {x₀ : X} {g : ℕ} [NeZero g] {μ : FundamentalGroup X x₀ ≃* HandleFree g}
  (R : BandSystem i μ) (c : Canon.LayerCollar F)

include R in
/-- **A closed spin word reglues to its residue.** -/
theorem BandSystem.isRokhlinInvariantMod2_of_spinWord {τ : ℤˣ}
    (hS : IsSeifertForm ((τ : ℤ) • markedForm i μ c))
    (hτ : ∀ l : MulAut (HandleFree g) × ℤˣ, l.1 ∈ wordStabilizer g →
      letterSign c (R.band l) = τ * l.2)
    {V : Set Canon.SphereThree}
    (hV : Canon.IsSideCollar (X := Canon.orientedSphereThree.carrier)
      (Canon.toSphereThree ∘ c.toFun) V)
    {w : List (MulAut (HandleFree g) × ℤˣ)} {N : Canon.ClosedOrientedManifold 3}
    {jA : hV.lowPiece → N.carrier} {jB : hV.highPiece → N.carrier}
    (hg : Canon.IsGlueData (Canon.orientedSphereThree.orientation.restrict hV.lowPiece)
      (Canon.orientedSphereThree.orientation.restrict hV.highPiece) hV.lowEnd hV.highEnd
      ((Canon.TwistWord.toDiffeomorph (w.map R.band)).symm : F → F) jA jB)
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier)
    (hw : IsSpinWord ((τ : ℤ) • markedForm i μ c) w) (h1 : actMatrix g (wordAut w) = 1) :
    Manifold3.IsRokhlinInvariantMod2 (Manifold.Orientation.ofOther N.orientation)
      (residue ((τ : ℤ) • markedForm i μ c) w) := by
  set M := markedForm i μ c
  set n := (w.map R.band).length
  have hn : n = w.length := List.length_map _
  set C : Matrix (Idx g) (Fin n) ℤ := Matrix.of fun x j => classMatrix w x (Fin.cast hn j)
  set ε : Fin n → ℤˣ := fun j => signs w (Fin.cast hn j)
  have hget : ∀ j : Fin n, (w.map R.band)[j] = R.band w[Fin.cast hn j] := fun j =>
    List.getElem_map _
  have hmem : ∀ j : Fin n, (w[Fin.cast hn j]).1 ∈ wordStabilizer g := fun j =>
    (hw _ (List.getElem_mem _)).1
  have hsig : (fun j : Fin n => letterSign c (w.map R.band)[j]) = fun j => τ * ε j :=
    funext fun j => by rw [hget, hτ _ (hmem j)]; rfl
  have hq : ∀ j, Odd ((Cᵀ * M * C) j j) := fun j => by
    have h := hw.odd (Fin.cast hn j)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Int.odd_mul] at h
    exact h.2
  have hcast : ∀ (k : ℕ) (hk : k = w.length), IsClosedWord ((τ : ℤ) • M)
      (Matrix.of fun x j => classMatrix w x (Fin.cast hk j))
      (fun j => signs w (Fin.cast hk j)) := by
    rintro k rfl
    exact isClosedWord_of_actMatrix hS (fun l hl => (hw l hl).1) h1
  have hcl' : IsClosedWord ((τ : ℤ) • M) C ε := hcast n hn
  have hcl := hcl'.of_units_smul (S := M) (C := C) (ε := ε) (τ := τ)
  have key := isRokhlinInvariantMod2_of_word c (markedFamily i μ) (S := M) (fun _ _ => rfl)
    (C := C) (fun j => by
      rw [hget, R.core_eq _ (hmem j), markedSum_apply]
      rfl) hV hg hN (hsig ▸ hcl) hq
  rw [hsig] at key
  rw [← residue_congr hn (C := C) (ε := ε) (fun _ _ => rfl) (fun _ => rfl),
    wordResidue_units_smul _ _ _ _ hcl hq]
  exact key

end StableMappingClass
