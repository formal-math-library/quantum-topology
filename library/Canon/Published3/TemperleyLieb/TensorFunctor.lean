/-
The functor from the Temperley–Lieb category to the representations of quantum `sl₂`.
-/
import Canon.Lemmas.Links3.TemperleyLieb.Equivariance
import Canon.QuantumSl2.Tensor

/-!
# The Temperley–Lieb functor

* `Published3.TemperleyLieb.signedModule`: the fundamental representation of quantum `sl₂` and its
  dual.
* `Published3.TemperleyLieb.alternatingPower`: the tensor products in which the two alternate.
* `Published3.TemperleyLieb.tensorFunctor`: the functor from the Temperley–Lieb category to the
  representations of quantum `sl₂`.
-/

noncomputable section

namespace Published3.TemperleyLieb

open CategoryTheory MonoidalCategory TemperleyLiebB
open _root_.QuantumSl2 (WeightModuleB)

universe u

variable {k : Type u} [Field k] (q : kˣ)

/-- The two actions of quantum `sl₂` on the vector space `V` with the basis `v₊`, `v₋`, here the
letters `0` and `1`, that differ by signs: `E v₋ = ε v₊`, `F v₊ = ε v₋` and `K v_± = q^{±1} v_±`.
For `ε = 1` this is the fundamental representation `V₁`, and for `ε = -1` its dual `V₁*`. -/
def signedModule (ε : ℤˣ) : WeightModuleB q where
  ι := Fin 2
  wt := ![1, -1]
  E := !![0, ((ε : ℤ) : k); 0, 0]
  F := !![0, 0; ((ε : ℤ) : k), 0]
  E_wt i j h := by fin_cases i <;> fin_cases j <;> simp at h ⊢
  F_wt i j h := by fin_cases i <;> fin_cases j <;> simp at h ⊢
  comm := by
    have h : ((ε : ℤ) : k) * ((ε : ℤ) : k) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [QuantumGroup.qInt_neg_one, h]

/-- The tensor product of `n` factors, in turn `V₁` and `V₁*`, that starts with `V₁` for `ε = 1` and
with `V₁*` for `ε = -1`. -/
def alternatingPower : ℤˣ → ℕ → WeightModuleB q
  | _, 0 => 𝟙_ (WeightModuleB q)
  | ε, n + 1 => signedModule q ε ⊗ alternatingPower (-ε) n

/-- The basis vectors of a tensor product as words: `v_x ⊗ v_y ⊗ ⋯` is the word `x y ⋯`. -/
def words : ∀ (ε : ℤˣ) (n : ℕ), (alternatingPower q ε n).ι ≃ (Fin n → Fin 2)
  | _, 0 => Equiv.ofUnique Unit (Fin 0 → Fin 2)
  | ε, n + 1 =>
    ((Equiv.refl (Fin 2)).prodCongr (words (-ε) n)).trans (Fin.consEquiv fun _ => Fin 2)

/-- The weight of a word. -/
theorem alternatingPower_wt (ε : ℤˣ) (n : ℕ) (p : (alternatingPower q ε n).ι) :
    (alternatingPower q ε n).wt p = ∑ i, (![1, -1] : Fin 2 → ℤ) (words q ε n p i) := by
  induction n generalizing ε with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact congrArg (_ + ·) (ih (-ε) p.2)

/-- The generator `K` multiplies a word by the numbers of its letters. -/
theorem zpow_alternatingPower_wt (ε : ℤˣ) (n : ℕ) (p : (alternatingPower q ε n).ι) :
    ((q ^ (alternatingPower q ε n).wt p : kˣ) : k) =
      ∏ i, QuantumAction.weight q (words q ε n p i) := by
  rw [alternatingPower_wt]
  induction n generalizing ε with
  | zero => simp
  | succ n ih =>
    have h : ∀ x : Fin 2, ((q ^ (![1, -1] : Fin 2 → ℤ) x : kˣ) : k) = QuantumAction.weight q x := by
      intro x
      fin_cases x <;> simp [QuantumAction.weight]
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, zpow_add, Units.val_mul, h]
    exact congrArg (_ * ·) (ih (-ε) p.2)

/-- The matrix of the generator `E` on words. -/
theorem alternatingPower_E (ε : ℤˣ) (n : ℕ) :
    (alternatingPower q ε n).E = ((ε : ℤ) : k) •
      (LinearMap.toMatrix' (QuantumAction.raise q n)).submatrix (words q ε n) (words q ε n) := by
  induction n generalizing ε with
  | zero =>
    ext i j
    change (0 : k) = ε * LinearMap.toMatrix' (QuantumAction.raise q 0) (words q ε 0 i)
      (words q ε 0 j)
    simp [LinearMap.toMatrix'_apply, QuantumAction.raise, QuantumAction.oneStep]
  | succ n ih =>
    ext ⟨x, i⟩ ⟨y, j⟩
    refine Eq.trans ?_ (congrArg (((ε : ℤ) : k) * ·)
      (QuantumAction.toMatrix'_oneStep_cons 0 1 1 (QuantumAction.weight q) x y _ _)).symm
    change (signedModule q ε).E x y * (alternatingPower q (-ε) n).K i j +
      (1 : Matrix (Fin 2) (Fin 2) k) x y * (alternatingPower q (-ε) n).E i j = _
    rw [ih, WeightModuleB.K_apply, zpow_alternatingPower_wt]
    revert x y
    change ∀ x y : Fin 2, _
    intro x y
    fin_cases x <;> fin_cases y <;> simp [signedModule, QuantumAction.raise]

/-- The matrix of the generator `F` on words. -/
theorem alternatingPower_F (ε : ℤˣ) (n : ℕ) :
    (alternatingPower q ε n).F = ((ε : ℤ) : k) •
      (LinearMap.toMatrix' (QuantumAction.lower q n)).submatrix (words q ε n) (words q ε n) := by
  induction n generalizing ε with
  | zero =>
    ext i j
    change (0 : k) = ε * LinearMap.toMatrix' (QuantumAction.lower q 0) (words q ε 0 i)
      (words q ε 0 j)
    simp [LinearMap.toMatrix'_apply, QuantumAction.lower, QuantumAction.oneStep]
  | succ n ih =>
    ext ⟨x, i⟩ ⟨y, j⟩
    refine Eq.trans ?_ (congrArg (((ε : ℤ) : k) * ·)
      (QuantumAction.toMatrix'_oneStep_cons 1 0 (QuantumAction.weight q⁻¹) 1 x y _ _)).symm
    change (signedModule q ε).F x y * (1 : Matrix _ _ k) i j +
      (signedModule q ε).Kinv x y * (alternatingPower q (-ε) n).F i j = _
    rw [ih, WeightModuleB.Kinv_apply]
    revert x y
    change ∀ x y : Fin 2, _
    intro x y
    fin_cases x <;> fin_cases y <;> simp [signedModule, QuantumAction.lower, QuantumAction.weight,
      Matrix.one_apply, mul_left_comm]

/-- The matrix of a combination of diagrams is a homomorphism of representations. -/
theorem submatrix_tensorMap_mem {m n : ℕ} (f : Diagram m n →₀ k) :
    (LinearMap.toMatrix' (tensorMap (quantumForm q) f)).submatrix (words q 1 n) (words q 1 m) ∈
      WeightModuleB.homSubmodule (alternatingPower q 1 m) (alternatingPower q 1 n) := by
  refine ⟨?_, ?_, fun i j h => ?_⟩
  · rw [alternatingPower_E, alternatingPower_E, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← LinearMap.toMatrix'_comp,
      ← LinearMap.toMatrix'_comp, QuantumAction.tensorMap_raise]
  · rw [alternatingPower_F, alternatingPower_F, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← LinearMap.toMatrix'_comp,
      ← LinearMap.toMatrix'_comp, QuantumAction.tensorMap_lower]
  · rw [alternatingPower_wt, alternatingPower_wt]
    refine QuantumAction.sum_weight_eq (fun x y hxy => ?_) (fun x y hxy => ?_) f h <;>
      fin_cases x <;> fin_cases y <;> simp [quantumForm] at hxy ⊢

/-- The homomorphism of representations given by a formal linear combination of crossingless
diagrams: the same combination of the maps with the matrices `tensorMatrix (quantumForm q) d` on
words. -/
def diagramHom {m n : ℕ} (f : Diagram m n →₀ k) :
    alternatingPower q 1 m ⟶ alternatingPower q 1 n :=
  ⟨_, submatrix_tensorMap_mem q f⟩

/-- The homomorphism of the identity diagram. -/
theorem diagramHom_id (n : ℕ) : diagramHom q (Finsupp.single (Diagram.id n) 1) = 𝟙 _ := by
  refine WeightModuleB.hom_ext (Eq.trans ?_ (Matrix.submatrix_one_equiv (words q 1 n)))
  refine congrArg (Matrix.submatrix · _ _) ?_
  rw [tensorMap_id, LinearMap.toMatrix'_id]

/-- The homomorphism of a diagram stacked on a diagram. -/
theorem diagramHom_compose {l m n : ℕ} (f : Diagram l m →₀ k) (g : Diagram m n →₀ k) :
    diagramHom q (compose (q + (q : k)⁻¹) f g) = diagramHom q f ≫ diagramHom q g := by
  have h : loopValue (quantumForm q) = q + (q : k)⁻¹ := by simp [loopValue, quantumForm]
  refine WeightModuleB.hom_ext (Eq.trans ?_ (Matrix.submatrix_mul_equiv _ _ _ _ _).symm)
  refine congrArg (Matrix.submatrix · _ _) ?_
  rw [← h, tensorMap_compose, LinearMap.toMatrix'_comp]

/-- The functor from the Temperley–Lieb category, in which a circle is `q + q⁻¹`, to the
representations of quantum `sl₂`. It sends `n` points to `V^⊗n`, on which quantum `sl₂` acts as on
`V₁ ⊗ V₁* ⊗ V₁ ⊗ ⋯`, a cap to the evaluation `v₊ ⊗ v₋ ↦ q`, `v₋ ⊗ v₊ ↦ 1` of two neighbouring
factors, and a cup to the coevaluation `1 ↦ v₊ ⊗ v₋ + q⁻¹ v₋ ⊗ v₊`.

See more: bpw-quantum-link-homology p.69
Convention: the scalars are a field, and the representations are finite-dimensional weight modules. -/
def tensorFunctor : TLCat k (q + (q : k)⁻¹) ⥤ WeightModuleB q where
  obj n := alternatingPower q 1 n
  map f := diagramHom q f
  map_id n := diagramHom_id q n
  map_comp f g := diagramHom_compose q f g

end Published3.TemperleyLieb
