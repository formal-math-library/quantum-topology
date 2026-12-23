/-
The dimensions of the simple objects of the category of a level.
-/
import Canon.Lemmas.ReshetikhinTuraev.Tilting.LevelQuotient
import Canon.Lemmas.Tilting.LowRank.SineDimension

/-!
# The dimensions of the category of a level are positive

In the quotient of the tilting modules at the root of unity of a level `k` by the negligible
morphisms, with the braiding and the twist of the R-matrix, the image of the indecomposable
tilting module of highest weight `x ∈ P_k` has Weyl's quotient of sines as dimension, which is
positive.

## Main statements

* `Tilting.ribbonScalarDim_quotient_negligible_eq_sinWeylDim`: the dimension.
* `Tilting.sinWeylDim_pos_of_mem_levelWeights`: it is positive.
-/

open QuantumGroup CategoryTheory MonoidalCategory

namespace Tilting

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

omit [DecidableEq I] in
/-- On the weights of level `k` Weyl's quotient of sines is positive. -/
theorem sinWeylDim_pos_of_mem_levelWeights (hC : C.IsSimple) (k : ℕ) {x : I → ℤ}
    (hx : x ∈ C.levelWeights k) :
    0 < C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) x :=
  hC.sinWeylDim_pos (fun i => (hC.d_dvd_lacingNumber i).mul_right _)
    (zero_mem_alcove_lacingNumber_mul hC (Nat.le_add_left _ _))
    (alcove_lacingNumber_mul_eq_levelWeights C hC k ▸ hx)

/-- With the braiding and the twist of the R-matrix, the dimension in the quotient by the
negligible morphisms of the indecomposable tilting module of highest weight `x` of level `k` is
Weyl's quotient of sines. -/
theorem ribbonScalarDim_quotient_negligible_eq_sinWeylDim (hC : C.IsSimple) {k : ℕ} {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.rootLengthRatio * (k + C.dualCoxeterNumber) * C.index)))
    [Fact C.IsFiniteType]
    [Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ)]
    [(isTilting C (s ^ C.index)).IsMonoidal]
    [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory]
    (θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
      𝟭 (isTilting C (s ^ C.index)).FullSubcategory)
    {w : List I} (hw : C.IsLongestWord w)
    (hb : ∀ (X Y : (isTilting C (s ^ C.index)).FullSubcategory) (t : (X.obj ⊗ Y.obj).V),
      (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w t)
    (ht : ∀ (X : (isTilting C (s ^ C.index)).FullSubcategory) (v : X.obj.V),
      (θ.hom.app X).hom v = RestrictedUq.twist C s X.obj.ρ w v)
    {x : I → ℤ} (hx : x ∈ C.levelWeights k)
    {T : (isTilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj)
    (hid : 𝟙 (𝟙_ (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient)
      ≠ 0) :
    TensorCat.ribbonScalarDim ℂ
        (TensorIdeal.Quotient.natIsoId
          (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ)
        ((TensorIdeal.negligible ℂ
          (isTilting C (s ^ C.index)).FullSubcategory).quotientMonoidalFunctor.1.obj T) =
      (C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) x : ℂ) := by
  let N := TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory
  have hs' : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber : ℕ) * C.index)) := by
    rw [hs, Nat.cast_add]
    rfl
  have hθ : ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory,
      (∃ b : X ⊗ Y ⟶ Y ⊗ X, b.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w ∧
        (β_ (N.quotientFunctor.obj X) (N.quotientFunctor.obj Y)).hom =
          N.quotientFunctor.map b) ∧
      ∃ t : X ⟶ X, t.hom.1 = RestrictedUq.twist C s X.obj.ρ w ∧
        (TensorIdeal.Quotient.natIsoId N θ).hom.app (N.quotientFunctor.obj X) =
          N.quotientFunctor.map t := fun X Y =>
    ⟨⟨(β_ X Y).hom, LinearMap.ext (hb X Y), rfl⟩,
      ⟨θ.hom.app X, LinearMap.ext (ht X), rfl⟩⟩
  let T' : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory :=
    ⟨T.obj, fun _ _ hle => hle _ T.property⟩
  have hdim := quantumGroupCategory.trace_id_eq_sinWeylDim C hC (Nat.le_add_left _ k) hs'
    (x := x) (alcove_lacingNumber_mul_eq_levelWeights C hC k ▸ hx) (T := T') hT
  show TensorCat.ribbonScalarDim ℂ (TensorIdeal.Quotient.natIsoId N θ)
    (N.quotientFunctor.obj T) = _
  rw [TensorCat.ribbonScalarDim, TensorCat.ribbonDim, ← N.quotientFunctor.map_id,
    ribbonTrace_quotientFunctor_map_of_eq_isTilting C s (isTilting C (s ^ C.index)) rfl N
      (TensorIdeal.Quotient.natIsoId N θ) hw hθ (𝟙 T),
    TensorCat.endScalar_smul_id ℂ hid]
  exact hdim

end Tilting
