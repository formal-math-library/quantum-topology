/-
Tests for the Temperley–Lieb functor.
-/
import Canon.Lemmas.QuantumSl2.Dual
import Canon.Published3.TemperleyLieb.TensorFunctor

/-!
# Tests for the Temperley–Lieb functor

The two actions of quantum `sl₂` are the fundamental representation and its dual; the evaluation and
the coevaluation; a linear form on two factors that is no homomorphism; the circle; the dimensions;
linearity.
-/

namespace Published3.TemperleyLieb.TensorFunctorSanity

open CategoryTheory MonoidalCategory TemperleyLiebB
open _root_.QuantumSl2 (WeightModuleB stdModule)

universe u

variable {k : Type u} [Field k] (q : kˣ)

/-- For `ε = 1` the action is the fundamental representation. -/
theorem signedModule_one : signedModule q 1 = stdModule q := by
  simp [signedModule, stdModule]

/-- The generator `E` on the dual of the fundamental representation. -/
theorem dual_E : (stdModule q).dual.E = (!![0, 0; -(q : k), 0] : Matrix (Fin 2) (Fin 2) k) := by
  refine Matrix.ext fun i j => ?_
  change -((stdModule q).E * (stdModule q).Kinv) j i = _
  rw [WeightModuleB.Kinv, Matrix.mul_diagonal]
  revert i j
  change ∀ i j : Fin 2, _
  intro i j
  fin_cases i <;> fin_cases j <;> simp [stdModule]

/-- The generator `F` on the dual of the fundamental representation. -/
theorem dual_F : (stdModule q).dual.F = (!![0, -(q : k)⁻¹; 0, 0] : Matrix (Fin 2) (Fin 2) k) := by
  refine Matrix.ext fun i j => ?_
  change -((stdModule q).K * (stdModule q).F) j i = _
  rw [WeightModuleB.K, Matrix.diagonal_mul]
  revert i j
  change ∀ i j : Fin 2, _
  intro i j
  fin_cases i <;> fin_cases j <;> simp [stdModule]

/-- A product of two-by-two matrices. -/
theorem fin_two_mul (a b c d a' b' c' d' : k) :
    (!![a, b; c, d] * !![a', b'; c', d'] : Matrix (Fin 2) (Fin 2) k) =
      !![a * a' + b * c', a * b' + b * d'; c * a' + d * c', c * b' + d * d'] := by
  simp

/-- For `ε = -1` the action is the dual of the fundamental representation, in the source's
coordinates: the dual basis vectors are `v₋` and `q⁻¹ v₊`. -/
noncomputable def dualIso : (stdModule q).dual ≅ signedModule q (-1) where
  hom := ⟨(!![0, (q : k)⁻¹; 1, 0] : Matrix (Fin 2) (Fin 2) k), by
    refine ⟨?_, ?_, fun i j => ?_⟩
    · rw [dual_E]
      refine (fin_two_mul ..).trans (Eq.trans ?_ (fin_two_mul ..).symm)
      simp
    · rw [dual_F]
      refine (fin_two_mul ..).trans (Eq.trans ?_ (fin_two_mul ..).symm)
      simp
    · revert i j
      change ∀ i j : Fin 2, _
      intro i j
      fin_cases i <;> fin_cases j <;> simp [signedModule, stdModule]⟩
  inv := ⟨(!![0, 1; (q : k), 0] : Matrix (Fin 2) (Fin 2) k), by
    refine ⟨?_, ?_, fun i j => ?_⟩
    · rw [dual_E]
      refine (fin_two_mul ..).trans (Eq.trans ?_ (fin_two_mul ..).symm)
      simp
    · rw [dual_F]
      refine (fin_two_mul ..).trans (Eq.trans ?_ (fin_two_mul ..).symm)
      simp
    · revert i j
      change ∀ i j : Fin 2, _
      intro i j
      fin_cases i <;> fin_cases j <;> simp [signedModule, stdModule]⟩
  hom_inv_id := WeightModuleB.hom_ext <| by
    refine (fin_two_mul ..).trans (Eq.trans ?_ Matrix.one_fin_two.symm)
    simp
  inv_hom_id := WeightModuleB.hom_ext <| by
    refine (fin_two_mul ..).trans (Eq.trans ?_ Matrix.one_fin_two.symm)
    simp

/-- The diagram with one arc over two bottom points. -/
def cap : Diagram 2 0 :=
  ⟨Sum.map Fin.rev id, by decide⟩

/-- The diagram with one arc under two top points. -/
def cup : Diagram 0 2 :=
  ⟨Sum.map id Fin.rev, by decide⟩

/-- A diagram as a morphism of the Temperley–Lieb category. -/
noncomputable def toHom {m n : ℕ} (δ : k) (d : Diagram m n) : TLCat.obj k δ m ⟶ TLCat.obj k δ n :=
  (Finsupp.single d 1 : Diagram m n →₀ k)

/-- The word of a basis vector of the representation of two points. -/
theorem words_two (ε : ℤˣ) (x y : Fin 2) : words q ε 2 (x, y, ()) = ![x, y] := by
  funext i
  fin_cases i <;> rfl

/-- The functor sends the cap to the evaluation of the source: `v₊ ⊗ v₋` goes to `q`, `v₋ ⊗ v₊` to
`1`, and the other two basis vectors to `0`. -/
theorem map_cap (x y : Fin 2) :
    ((tensorFunctor q).map (toHom _ cap)).1 () (x, y, ()) = !![0, (q : k); 1, 0] x y := by
  change LinearMap.toMatrix' (tensorMap (quantumForm q) (Finsupp.single cap 1)) (words q 1 0 ())
    (words q 1 2 (x, y, ())) = _
  rw [tensorMap_single, one_smul, LinearMap.toMatrix'_toLin', words_two]
  simp [cap, tensorMatrix, arcFactor, quantumForm, Fin.prod_univ_two]

/-- The value `2` of the cap at `v₊ ⊗ v₋` for `q = 2`. -/
theorem map_cap_two : ((tensorFunctor (Units.mk0 (2 : ℚ) two_ne_zero)).map
    (X := TLCat.obj ℚ _ 2) (Y := TLCat.obj ℚ _ 0) (Finsupp.single (Diagram.capAt 0 le_rfl) 1)).1 ()
      ((0 : Fin 2), (1 : Fin 2), ()) = 2 := by
  have h : Diagram.capAt 0 (le_refl 0) = cap := by decide
  rw [h]
  exact map_cap (Units.mk0 (2 : ℚ) two_ne_zero) 0 1

/-- The functor sends the cup to the coevaluation of the source: `1` goes to
`v₊ ⊗ v₋ + q⁻¹ v₋ ⊗ v₊`. -/
theorem map_cup (x y : Fin 2) :
    ((tensorFunctor q).map (toHom _ cup)).1 (x, y, ()) () = !![0, 1; (q : k)⁻¹, 0] x y := by
  change LinearMap.toMatrix' (tensorMap (quantumForm q) (Finsupp.single cup 1))
    (words q 1 2 (x, y, ())) (words q 1 0 ()) = _
  rw [tensorMap_single, one_smul, LinearMap.toMatrix'_toLin', words_two]
  simp [cup, tensorMatrix, arcFactor, quantumForm, Fin.prod_univ_two]

/-- A sum over the words of two letters. -/
theorem sum_words (F : (Fin 2 → Fin 2) → k) :
    ∑ s, F s = F ![0, 0] + F ![0, 1] + (F ![1, 0] + F ![1, 1]) := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp [finTwoArrowEquiv]

/-- The values of the cap are forced up to a factor by the action of `E`: not every linear form on
`V ⊗ V` is a homomorphism. -/
theorem hom_apply (f : alternatingPower q 1 2 ⟶ alternatingPower q 1 0)
    (i : (alternatingPower q 1 0).ι) :
    f.1 i ((words q 1 2).symm ![0, 1]) = q * f.1 i ((words q 1 2).symm ![1, 0]) := by
  have h := WeightModuleB.hom_mul_E f
  have h0 : (alternatingPower q 1 0).E = 0 := rfl
  rw [h0, Matrix.zero_mul, alternatingPower_E, Units.val_one, Int.cast_one, one_smul] at h
  have h1 := congrFun₂ h i ((words q 1 2).symm ![1, 1])
  rw [Matrix.mul_apply, ← (words q 1 2).symm.sum_comp, sum_words] at h1
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, LinearMap.toMatrix'_apply,
    QuantumAction.raise, QuantumAction.oneStep] at h1
  simp [QuantumAction.sideFactor, QuantumAction.weight, Fin.prod_univ_two,
    show (Function.update ![0, 0] 0 1 : Fin 2 → Fin 2) ≠ ![1, 1] by decide,
    show (Function.update ![0, 0] 1 1 : Fin 2 → Fin 2) ≠ ![1, 1] by decide,
    show (Function.update ![0, 1] 0 1 : Fin 2 → Fin 2) = ![1, 1] by decide,
    show (Function.update ![1, 0] 1 1 : Fin 2 → Fin 2) = ![1, 1] by decide] at h1
  have := q.ne_zero
  field_simp at h1
  linear_combination h1

/-- The homomorphism of a sum. -/
theorem diagramHom_add {m n : ℕ} (f g : Diagram m n →₀ k) :
    diagramHom q (f + g) = diagramHom q f + diagramHom q g :=
  WeightModuleB.hom_ext <| congrArg (Matrix.submatrix · (words q 1 n) (words q 1 m)) <|
    (congrArg LinearMap.toMatrix' (map_add _ f g)).trans (map_add _ _ _)

/-- The homomorphism of a multiple. -/
theorem diagramHom_smul {m n : ℕ} (r : k) (f : Diagram m n →₀ k) :
    diagramHom q (r • f) = r • diagramHom q f :=
  WeightModuleB.hom_ext <| congrArg (Matrix.submatrix · (words q 1 n) (words q 1 m)) <|
    (congrArg LinearMap.toMatrix' (map_smul _ r f)).trans (map_smul _ _ _)

/-- The functor is additive on morphisms. -/
theorem additive : (tensorFunctor q).Additive :=
  ⟨fun {_ _ f g} => diagramHom_add q f g⟩

/-- The functor is linear on morphisms. -/
theorem linear : (tensorFunctor q).Linear k :=
  ⟨fun f r => diagramHom_smul q r f⟩

/-- In the Temperley–Lieb category a cup below a cap is `δ` times the identity of `0`. -/
theorem cup_comp_cap (δ : k) : toHom δ cup ≫ toHom δ cap = δ • 𝟙 _ := by
  change compose δ (Finsupp.single cup 1) (Finsupp.single cap 1) =
    δ • (Finsupp.single (Diagram.id 0) 1 : Diagram 0 0 →₀ k)
  have h1 : cup.loops cap = 1 := by decide
  have h2 : cup.comp cap = Diagram.id 0 := by decide
  rw [compose_single_single, h1, h2, Finsupp.smul_single]
  simp

/-- A circle goes to the multiplication by `q + q⁻¹` on the representation of `0` points. -/
theorem map_circle : (tensorFunctor q).map (toHom _ cup) ≫ (tensorFunctor q).map (toHom _ cap) =
    (q + (q : k)⁻¹) • 𝟙 _ := by
  have := linear q
  rw [← Functor.map_comp, cup_comp_cap, Functor.map_smul, CategoryTheory.Functor.map_id]

/-- The representation of `n` points has the dimension `2 ^ n`. -/
theorem card_obj (n : ℕ) : Fintype.card ((tensorFunctor q).obj (TLCat.obj k _ n)).ι = 2 ^ n :=
  (Fintype.card_congr (words q 1 n)).trans (by simp)

end Published3.TemperleyLieb.TensorFunctorSanity
