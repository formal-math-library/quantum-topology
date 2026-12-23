/-
Tests of the braiding of graded modules by a bicharacter.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample
import Canon.Published3.QuantumGroup.BicharacterBraiding
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The braiding of a bicharacter, tested

The line of degree `x` braids with itself by the value `β x x` of the quadratic form of `β`. The
braiding of the trivial bicharacter is the flip, and the sign of degrees modulo two gives super
vector spaces. The double braiding is the symmetric bicharacter `β x y * β y x`.
-/

namespace Published3.BicharacterBraidingSanity

universe u

open CategoryTheory MonoidalCategory TensorProduct
open _root_.QuantumGroup Published3.QuantumGroup Published3.QuantumGroup.WeightRep

variable {I : Type*} [IsEmpty I] {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X}
  {h : I → X →+ ℤ} {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}
  (β : AddChar X (AddChar X kˣ)) (M N : WeightRep D k q)

/-- The value of the braiding on a tensor of weight vectors. -/
theorem braiding_tmul {x y : X} {v : M.V} {w : N.V} (hv : v ∈ M.weight x) (hw : w ∈ N.weight y) :
    ((bicharacterBraided β).braiding M N).hom.1 (v ⊗ₜ w) = (β x y : k) • w ⊗ₜ[k] v :=
  weightedFlip_tmul _ M N hv hw

/-- The double braiding is multiplication by `β x y * β y x`. -/
theorem braiding_braiding_tmul {x y : X} {v : M.V} {w : N.V} (hv : v ∈ M.weight x)
    (hw : w ∈ N.weight y) :
    ((bicharacterBraided β).braiding N M).hom.1 (((bicharacterBraided β).braiding M N).hom.1
      (v ⊗ₜ w)) = ((β x y * β y x : kˣ) : k) • v ⊗ₜ[k] w := by
  rw [braiding_tmul β M N hv hw]
  refine (map_smul _ _ _).trans ?_
  rw [braiding_tmul β N M hw hv]
  exact smul_smul _ _ (v ⊗ₜ[k] w)

/-- The trivial bicharacter gives the flip. -/
theorem braiding_one (t : M.V ⊗[k] N.V) :
    ((bicharacterBraided (1 : AddChar X (AddChar X kˣ))).braiding M N).hom.1 t =
      TensorProduct.comm k M.V N.V t :=
  LinearMap.congr_fun (tensor_ext_weight M.iSup_weight N.iSup_weight fun _ _ _ hv _ hw =>
    (braiding_tmul 1 M N hv hw).trans (one_smul k _)) t

/-- The line of degree `x` braids with itself by the value `β x x` of the quadratic form. -/
theorem braiding_line (x : X) :
    ((bicharacterBraided β).braiding (torusRep k q ![x]) (torusRep k q ![x])).hom.1
      ((1 : Fin 1 → k) ⊗ₜ (1 : Fin 1 → k)) = (β x x : k) • (1 : Fin 1 → k) ⊗ₜ[k] (1 : Fin 1 → k) :=
  braiding_tmul β (torusRep k q ![x]) (torusRep k q ![x]) (fun i hi => (hi (by simp)).elim)
    fun i hi => (hi (by simp)).elim

/-- Super vector spaces: the modules graded by the degrees modulo two have the braiding that takes
`v ⊗ w` to `(-1) ^ (x y) • w ⊗ v` for `v` of degree `x` and `w` of degree `y`. -/
theorem exists_super {α : I → ZMod 2} {h : I → ZMod 2 →+ ℤ} {D : ∀ i j, h i (α j) = C.cartan i j} :
    ∃ β : AddChar (ZMod 2) (AddChar (ZMod 2) kˣ), ∀ (M N : WeightRep D k q) (x y : ZMod 2),
      ∀ v ∈ M.weight x, ∀ w ∈ N.weight y, ((bicharacterBraided β).braiding M N).hom.1 (v ⊗ₜ w) =
        (-1 : k) ^ (x.val * y.val) • w ⊗ₜ[k] v := by
  have e : (AddChar.zmodChar 2 (neg_one_sq : (-1 : kˣ) ^ 2 = 1)) ^ 2 = 1 := by
    ext x
    simp [AddChar.zmodChar_apply, ← pow_mul, mul_comm]
  refine ⟨AddChar.zmodChar 2 e, fun M N x y v hv w hw => (braiding_tmul _ M N hv hw).trans ?_⟩
  rw [AddChar.zmodChar_apply, AddChar.pow_apply, AddChar.zmodChar_apply, ← pow_mul, mul_comm,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- The braiding of two lines of the degrees `(1, 0)` and `(0, 1)` is the value of the bicharacter.
-/
theorem braiding_lines (β : AddChar (ℤ × ℤ) (AddChar (ℤ × ℤ) ℚˣ)) :
    ((bicharacterBraided β).braiding (torusRep ℚ 1 ![(1, 0)]) (torusRep ℚ 1 ![(0, 1)])).hom.1
      ((1 : Fin 1 → ℚ) ⊗ₜ (1 : Fin 1 → ℚ)) =
        (β (1, 0) (0, 1) : ℚ) • (1 : Fin 1 → ℚ) ⊗ₜ[ℚ] (1 : Fin 1 → ℚ) :=
  braiding_tmul β (torusRep ℚ 1 ![(1, 0)]) (torusRep ℚ 1 ![(0, 1)])
    (fun i hi => (hi (by simp)).elim) fun i hi => (hi (by simp)).elim

end Published3.BicharacterBraidingSanity
