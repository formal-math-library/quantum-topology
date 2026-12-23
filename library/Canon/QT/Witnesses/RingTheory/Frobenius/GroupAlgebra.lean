import Canon.RingTheory.Frobenius.GroupAlgebra
import Canon.RingTheory.Frobenius.GroupAlgebra.Sanity

noncomputable section

open CrossedGroupAlgebra

namespace QT.Witnesses.RingTheory.Frobenius.GroupAlgebra

/-- MODEL: `ℚ × ℚ`, the functions on two points, with the counting trace `θ (a, b) = a + b`; its
orthogonal idempotents are `(1, 0)` and `(0, 1)`, with `θ₁ = θ₂ = 1`. -/
theorem isSemisimpleFrobenius_ratProd :
    IsSemisimpleFrobenius ℚ (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ) :=
  FrobeniusGroupAlgebraSanity.isSemisimpleFrobenius_prod ℚ

/-- The counting form `η (f, g) = Σ_x f x g x` on functions `ℤˣ → ℚ`. -/
def countingForm : LinearMap.BilinForm ℚ (ℤˣ → ℚ) :=
  ∑ x : ℤˣ, (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj x) (LinearMap.proj x)

theorem countingForm_apply (f g : ℤˣ → ℚ) : countingForm f g = ∑ x, f x * g x := by
  simp [countingForm]

theorem countingForm_single (f : ℤˣ → ℚ) (y : ℤˣ) : countingForm f (Pi.single y 1) = f y := by
  rw [countingForm_apply]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

theorem countingForm_single_left (f : ℤˣ → ℚ) (y : ℤˣ) :
    countingForm (Pi.single y 1) f = f y := by
  rw [countingForm_apply]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

theorem countingForm_injective : Function.Injective countingForm := by
  intro f g h
  funext y
  have := LinearMap.congr_fun h (Pi.single y 1)
  rwa [countingForm_single, countingForm_single] at this

theorem countingForm_flip_injective : Function.Injective (LinearMap.flip countingForm) := by
  intro f g h
  funext y
  have := LinearMap.congr_fun h (Pi.single y 1)
  rwa [LinearMap.flip_apply, LinearMap.flip_apply, countingForm_single_left,
    countingForm_single_left] at this

/-- MODEL: the functions `ℤˣ → ℚ` on the group `ℤ/2 = ℤˣ`, with the counting form
`η (f, g) = Σ_x f x g x` and the action of `ℤˣ` by translation `(β · f) x = f (x β)`, are a
`ℤˣ`-F-algebra: a commutative Frobenius algebra with a non-trivial form-preserving action. -/
theorem isFAlgebra_unitsInt_translation :
    IsFAlgebra countingForm (rightTranslation (K := ℚ) (L := ℚ) (π := ℤˣ)) := by
  have hp : countingForm.IsPerfPair :=
    LinearMap.IsPerfPair.of_injective countingForm_injective countingForm_flip_injective
  let e : (⊤ : Submodule ℚ (ℤˣ → ℚ)) ≃ₗ[ℚ] (ℤˣ → ℚ) := Submodule.topEquiv
  refine ⟨?_, fun a b => mul_comm a b, fun β a b => ?_⟩
  · exact
      { independent := iSupIndep_subsingleton _
        iSup_eq_top := iSup_const
        one_mem := Submodule.mem_top
        mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top
        projective := fun _ => Module.Projective.of_equiv e.symm
        finite := fun _ => Module.Finite.equiv e.symm
        isSymm := ⟨fun x y => by simp [countingForm_apply, mul_comm]⟩
        orthogonal := fun _ _ h => absurd (Subsingleton.elim _ _) h
        isPerfPair := fun _ => LinearMap.IsPerfPair.congr countingForm e e _ (by ext; rfl)
        assoc := fun a b c => by simp [countingForm_apply, mul_assoc] }
  · simp only [countingForm_apply, FrobeniusGroupAlgebraSanity.rightTranslation_apply]
    exact Fintype.sum_equiv (Equiv.mulRight β) _ _ fun x => rfl

end QT.Witnesses.RingTheory.Frobenius.GroupAlgebra

