import Canon.Lemmas.Links2.StraightSimplex.VolumeCocycle
import Canon.Published2.ChainVolume
import Canon.Published2.LorentzModel.Representation.Sanity
import Canon.Published2.StraightSimplex.Sanity

/-!
# Tests of the volume of a group chain

* For the action of `SL(2, ℂ)` and the point at infinity, simplices of matrices that give a regular
  ideal simplex have its volume, or minus its volume, depending on the order.
* The volume is a cocycle: it vanishes on the boundary of every simplex of dimension four.
* It is alternating, left translation changes it only by the sign of the orientation, and it
  vanishes for the trivial action.
-/

noncomputable section

open Hyperbolic hiding kleinPoint
open Matrix
open scoped MatrixGroups OnePoint

namespace Published2.ChainVolumeTests

open ChainVolume KleinModel LorentzModel LorentzModelTests StraightSimplex
open StraightSimplexTests

/-! ### The values at a regular simplex -/

/-- The Lorentz transformation of a matrix with the first column `(a, c)` sends the vector of `∞` to
a vector on the ray of `a / c`. -/
theorem lorentzRepresentation_infty (g : SL(2, ℂ)) :
    (lorentzRepresentation (moebius g)).1 (idealPoint ∞) =
      ![Complex.normSq (g 0 0) + Complex.normSq (g 1 0), 2 * (g 0 0 * star (g 1 0)).re,
        2 * (g 0 0 * star (g 1 0)).im, Complex.normSq (g 0 0) - Complex.normSq (g 1 0)] := by
  refine hermitianMatrix.injective ?_
  rw [← hermitianAction_hermitianMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianAction, hermitianMatrix, idealPoint, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff, Complex.normSq_apply] <;> ring_nf <;> simp

/-- Positive multiples of the vectors of the vertices do not change the signed volume. -/
theorem signedVolume_smul (v : Fin 4 → Fin 4 → ℝ) {c : Fin 4 → ℝ} (hc : ∀ i, 0 < c i) :
    signedVolume (fun i => c i • v i) = signedVolume v := by
  have h : (Matrix.of fun i => c i • v i).det = (∏ i, c i) * (Matrix.of v).det :=
    Matrix.det_mul_column c (Matrix.of v)
  rw [signedVolume, simplex_smul v hc, h, sign_mul, sign_pos (Finset.prod_pos fun i _ => hc i),
    one_mul, signedVolume]

/-- **A regular simplex.** For the action of `SL(2, ℂ)` and the point at infinity, a simplex of
matrices that send `∞` to `∞` and to the three cube roots of unity has the volume of the regular
ideal simplex. -/
theorem chainVolume_regular {g : Fin 4 → SL(2, ℂ)} (h0 : ∀ i, g i 0 0 =
    ![1, 1, ⟨-1 / 2, -(√3 / 2)⟩, ⟨-1 / 2, √3 / 2⟩] i) (h1 : ∀ i, g i 1 0 = ![0, 1, 1, 1] i) :
    chainVolume moebius (idealPoint ∞) (Finsupp.single g (1 : ℤ)) = v3 := by
  have e (z : ℂ) : (Complex.normSq z + 1) • idealPoint z =
      ![Complex.normSq z + 1, 2 * z.re, 2 * z.im, Complex.normSq z - 1] :=
    smul_inv_smul₀ (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) one_pos).ne' _
  rw [chainVolume, Finsupp.linearCombination_single, one_smul, ← signedVolume_regular]
  refine (congrArg signedVolume (funext fun i => ?_)).trans (signedVolume_smul _ (c := ![1,
    Complex.normSq 1 + 1, Complex.normSq ⟨-1 / 2, -(√3 / 2)⟩ + 1,
    Complex.normSq ⟨-1 / 2, √3 / 2⟩ + 1]) fun i => ?_)
  · rw [lorentzRepresentation_infty, h0, h1]
    fin_cases i
    · simp [idealPoint]
    · refine Eq.trans ?_ (e 1).symm
      simp
    · refine Eq.trans ?_ (e _).symm
      simp
    · refine Eq.trans ?_ (e _).symm
      simp
  · fin_cases i
    · exact one_pos
    all_goals exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) one_pos

/-! ### The volume as a cocycle -/

variable {Γ : Type*} [Group Γ] (ρ : Γ →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace))
  (x : Fin 4 → ℝ) (c : (Fin 4 → Γ) →₀ ℤ)

/-- **The volume is a cocycle**: the boundary of a simplex of dimension four has volume zero. -/
theorem chainVolume_boundary (p : Hyperbolic.UpperHalfSpace) (g : Fin 5 → Γ) :
    chainVolume ρ (hyperboloidPoint p) (∑ i : Fin 5,
      Finsupp.single (fun j => g (i.succAbove j)) ((-1 : ℤ) ^ (i : ℕ))) = 0 := by
  rw [map_sum, ← sum_signedVolume_eq_zero fun i => ρ (g i) p]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chainVolume, Finsupp.linearCombination_single, zsmul_eq_mul]
  simp only [lorentzRepresentation_hyperboloidPoint]
  push_cast
  rfl

/-- A permutation of the vertices multiplies the volume by its sign. -/
theorem chainVolume_comp_perm (g : Fin 4 → Γ) (n : ℤ) (σ : Equiv.Perm (Fin 4)) :
    chainVolume ρ x (Finsupp.single (g ∘ σ) n) =
      (Equiv.Perm.sign σ : ℤ) * chainVolume ρ x (Finsupp.single g n) := by
  rw [chainVolume, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    mul_smul_comm, ← signedVolume_comp_perm]
  rfl

/-- With two vertices exchanged the volume of the regular simplex is negative. -/
theorem chainVolume_regular_swap {g : Fin 4 → SL(2, ℂ)} (h0 : ∀ i, g i 0 0 =
    ![1, 1, ⟨-1 / 2, √3 / 2⟩, ⟨-1 / 2, -(√3 / 2)⟩] i) (h1 : ∀ i, g i 1 0 = ![0, 1, 1, 1] i) :
    chainVolume moebius (idealPoint ∞) (Finsupp.single g (1 : ℤ)) = -v3 := by
  have h := chainVolume_comp_perm moebius (idealPoint ∞) g 1 (Equiv.swap 2 3)
  rw [chainVolume_regular (g := g ∘ Equiv.swap 2 3) (fun i => (h0 _).trans (by fin_cases i <;> rfl))
    fun i => (h1 _).trans (by fin_cases i <;> rfl), Equiv.Perm.sign_swap (by decide)] at h
  push_cast at h
  linarith

/-- Left translation of a chain by an element of the group changes the volume by the sign of the
determinant of its Lorentz transformation. -/
theorem chainVolume_translate (γ : Γ) :
    chainVolume ρ x (c.mapDomain fun g i => γ * g i) =
      SignType.sign (LinearMap.det (lorentzRepresentation (ρ γ)).1.toLinearMap) *
        chainVolume ρ x c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, ha, hb, map_add, mul_add]
  | single g n =>
    rw [Finsupp.mapDomain_single, chainVolume, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, mul_smul_comm, ← signedVolume_lorentz
        (ρ γ) _ (lorentzRepresentation_hyperboloidPoint (ρ γ))]
    simp only [map_mul]
    rfl

/-- For the trivial action all volumes vanish. -/
theorem chainVolume_one : chainVolume (1 : Γ →* _) x c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single g n =>
    rw [chainVolume, Finsupp.linearCombination_single, signedVolume,
      Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) rfl]
    simp

end Published2.ChainVolumeTests

end
