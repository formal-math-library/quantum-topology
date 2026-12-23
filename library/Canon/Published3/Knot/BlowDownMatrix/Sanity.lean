/-
Tests for the linking matrix after a blow-down.
-/
import Canon.Kirby.FennRourke
import Canon.Lemmas.Kirby.TwistLinking
import Canon.Published3.Knot.BlowDownMatrix

/-!
# Blowing down a linking matrix: tests

The matrix is the linking matrix of the link that a Fenn–Rourke move leaves, and its determinant is
that of the whole linking matrix, up to the sign of the framing. A Hopf link with framings `n` and
`ε` becomes an unknot with framing `n - ε`.
-/

namespace Published3

open Matrix
open scoped Manifold

/-- Surgery on an unknotted component with framing `±1` gives the blown-down linking matrix. -/
theorem linkingMatrix_of_isFennRourkeBlowDown {m n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Kirby.IsFennRourkeBlowDown L L') :
    ∃ (k : Fin m) (ι : Fin n ↪ Fin m) (ε : ℤˣ), Set.range ι = {k}ᶜ ∧ L.framing k = ε ∧
      L'.toLink.linkingMatrix L'.framing =
        blowDownMatrix ((L.toLink.linkingMatrix L.framing).submatrix ι ι) ε
          fun i => L.toLink.sphereLinkingNumber (ι i) k := by
  obtain ⟨k, ι, ψ, hι, hk, hψ, hU, h⟩ := h
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, (ε : ℤ) = L.framing k := by
    rcases hk with hk | hk
    · exact ⟨1, hk.symm⟩
    · exact ⟨-1, hk.symm⟩
  have hne : ∀ i, ι i ≠ k := fun i => by
    have : ι i ∈ Set.range ι := ⟨i, rfl⟩
    rwa [hι] at this
  refine ⟨k, ι, ε, hι, hε.symm, Matrix.ext fun i j => ?_⟩
  rw [Kirby.linkingMatrix_apply_of_fullTwist L.toLink L'.toLink L.framing L'.framing k ι ψ hne hψ
      hU (fun i => (h i).1) (fun i => (h i).2), Knot.Link.linkingMatrix_apply_of_ne _ _ (hne i),
    Knot.Link.linkingMatrix_apply_of_ne _ _ (hne j).symm, Knot.Link.sphereLinkingNumber_symm _ k,
    ← hε]
  rfl

/-- The determinant of the linking matrix with the unknotted component is `ε` times that of the
matrix after the blow-down. -/
theorem det_fromBlocks_eq_mul_det_blowDownMatrix {n : ℕ} (E : Matrix (Fin n) (Fin n) ℤ) (ε : ℤˣ)
    (l : Fin n → ℤ) :
    (fromBlocks E (of fun i (_ : Unit) => l i) (of fun _ j => l j) (of fun _ _ => (ε : ℤ))).det =
      ε * (blowDownMatrix E ε l).det := by
  let D : Matrix Unit Unit ℤ := of fun _ _ => (ε : ℤ)
  have hε : (ε : ℤ) * ε = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  let : Invertible D := ⟨D, by ext; simp [D, mul_apply, hε], by ext; simp [D, mul_apply, hε]⟩
  have hinv : ⅟D = D := rfl
  have hschur : E - (of fun i (_ : Unit) => l i) * ⅟D * (of fun (_ : Unit) j => l j) =
      blowDownMatrix E ε l := by
    ext i j
    simp [hinv, D, mul_apply, blowDownMatrix, mul_comm (l i)]
  rw [det_fromBlocks₂₂ (D := D), hschur, det_unique]
  rfl

/-- A Hopf link with framings `n` and `ε` becomes an unknot with framing `n - ε`. -/
theorem blowDownMatrix_hopfLink (n : ℤ) (ε : ℤˣ) :
    blowDownMatrix !![n] ε ![1] = !![n - (ε : ℤ)] := by
  ext i j
  fin_cases i, j
  simp [blowDownMatrix]

end Published3
