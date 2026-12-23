import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Triple
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.TrivialCircle

/-!
# A linear form on the skein module of space at a square root of `-1`

The sum over directions of `A` to the writhe satisfies both skein relations at `A² = -1`. Over
`ℂ` its absolute value is `2 ^ n` on a link of `n` components, so it tells apart the two
smoothings of a crossing and with them `A` from `A⁻¹`.
-/

noncomputable section

open Complex
open scoped Manifold ContDiff

namespace Canon.Skein.WritheForm

open FrameParity

lemma inv_unit_I : (((Units.mk0 I I_ne_zero)⁻¹ : ℂˣ) : ℂ) = -I := by
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_I]

variable {R : Type*} [CommRing R] {ι : Rˣ}

/-- The sum over directions of `ι` to the writhe, on the skein module of space at `A = ι`. -/
def writheLinearForm (hι : (ι : R) ^ 2 = -1) :
    SkeinModule (standardOrientation 3) R ι →ₗ[R] R :=
  SkeinModule.lift (fun L => writheSum L ι) (fun _ _ h => writheSum_eq_of_isotopyStep ι h)
    (fun _ _ _ h => by
      simp only [smul_eq_mul]
      exact writheSum_kauffmanTriple hι h)
    fun L L' h => by
      rw [writheSum_trivialCircle ι h, smul_eq_mul]
      linear_combination 2 * writheSum L ι * hι +
        writheSum L ι * ((↑ι⁻¹ : R) - ι) * add_inv_unit hι

lemma writheLinearForm_mk (hι : (ι : R) ^ 2 = -1) (L : FramedLink (𝓡 3) E3) :
    writheLinearForm hι (SkeinModule.mk _ R _ L) = writheSum L ι :=
  SkeinModule.lift_mk ..

lemma sq_unit_I : ((Units.mk0 I I_ne_zero : ℂˣ) : ℂ) ^ 2 = -1 := by
  rw [Units.val_mk0, I_sq]

/-- The writhes for all directions of the components are congruent modulo four. -/
lemma four_dvd_orientedWrithe_sub (L : FramedLink (𝓡 3) E3)
    (σ : Fin L.numComponents → ℤˣ) : 4 ∣ orientedWrithe L σ - orientedWrithe L 1 := by
  set M := (toSpatial L).linkingMatrix
  have hsymm : ∀ i j, M i j = M j i := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · rw [show M i j = (toSpatial L).toLink.linkingNumber hij from dif_neg hij,
        show M j i = (toSpatial L).toLink.linkingNumber hij.symm from dif_neg hij.symm]
      exact linkingNumber_comm ((toSpatial L).toLink.areDisjointLoops hij.symm)
  have h : ∀ i j, ∃ k : ℤ, ((σ i : ℤ) * σ j - 1) = 2 * k := fun i j => by
    rcases Int.units_eq_one_or (σ i) with e | e <;>
      rcases Int.units_eq_one_or (σ j) with e' | e' <;>
      simp only [e, e'] <;>
      first | (refine ⟨0, ?_⟩; norm_num; done) | (refine ⟨-1, ?_⟩; norm_num)
  choose k hk using h
  let t : Fin L.numComponents → Fin L.numComponents → ℤ := fun i j => k i j * M i j
  have ht : ∀ i j, t i j = t j i := fun i j => by
    have : k i j = k j i := by
      have := hk i j
      have := hk j i
      rw [mul_comm (σ i : ℤ)] at *
      linarith
    simp only [t, this, hsymm i j]
  have ht0 : ∀ i, t i i = 0 := fun i => by
    have := hk i i
    rw [← pow_two, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one] at this
    simp only [t, show k i i = 0 by linarith, zero_mul]
  have key : ∀ s : Finset (Fin L.numComponents), 2 ∣ ∑ i ∈ s, ∑ j ∈ s, t i j := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.sum_add_distrib, ht0, zero_add,
        fun i => ht i a]
      rw [← add_assoc]
      exact dvd_add (Dvd.intro _ (two_mul _)) ih
  obtain ⟨c, hc⟩ := key Finset.univ
  refine ⟨c, ?_⟩
  rw [show (4 : ℤ) * c = 2 * (2 * c) by ring, ← hc, Finset.mul_sum]
  simp only [orientedWrithe, ← Finset.sum_sub_distrib, Finset.mul_sum, t]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.one_apply, Units.val_one, one_mul]
  linear_combination (M i j) * hk i j

/-- On a link of `n` components the absolute value is `2 ^ n`. -/
lemma norm_writheSum (L : FramedLink (𝓡 3) E3) :
    ‖writheSum L (Units.mk0 I I_ne_zero)‖ = 2 ^ L.numComponents := by
  have h : ∀ σ, I ^ orientedWrithe L σ = I ^ orientedWrithe L 1 := fun σ => by
    obtain ⟨k, hk⟩ := four_dvd_orientedWrithe_sub L σ
    rw [show orientedWrithe L σ = orientedWrithe L 1 + 4 * k by linarith, zpow_add₀ I_ne_zero,
      zpow_mul, show I ^ (4 : ℤ) = 1 by norm_num [zpow_ofNat], one_zpow, mul_one]
  simp only [writheSum, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rw [Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_const, nsmul_eq_mul, norm_mul,
    norm_zpow, norm_I, one_zpow, mul_one]
  simp

/-- At a triple whose smoothings differ in their number of components the crossing does not
satisfy the relation with `A` and `A⁻¹` exchanged. -/
theorem writheSum_ne_of_kauffmanTriple {L LA LB : FramedLink (𝓡 3) E3}
    (h : IsKauffmanTriple (standardOrientation 3) L LA LB)
    (hn : LA.numComponents ≠ LB.numComponents) :
    writheSum L (Units.mk0 I I_ne_zero) ≠ -I * writheSum LA (Units.mk0 I I_ne_zero) +
      I * writheSum LB (Units.mk0 I I_ne_zero) := fun e => by
  rw [writheSum_kauffmanTriple sq_unit_I h, inv_unit_I, Units.val_mk0] at e
  have e' : writheSum LA (Units.mk0 I I_ne_zero) = writheSum LB (Units.mk0 I I_ne_zero) :=
    mul_left_cancel₀ I_ne_zero (by linear_combination e / 2)
  have := congrArg norm e'
  rw [norm_writheSum, norm_writheSum] at this
  exact hn (pow_right_injective₀ two_pos (by norm_num) this)

end Canon.Skein.WritheForm
