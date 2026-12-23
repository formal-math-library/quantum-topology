import Canon.Lemmas.PDG.Morita.RegularTensor
import Canon.Published3.PDG.DerivedTensor

/-!
# Tests for the derived tensor functor of a p-DG module

The functor is induced by tensoring on the homotopy categories, it takes a p-DG module `V` to
`M ⊗ V`, and that of the ground field is the identity.
-/

namespace Published3.PDG.DerivedTensorSanity

open CategoryTheory

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- Law. On the homotopy categories the functor is tensoring with `M`. -/
theorem nonempty_comp_derivedTensor_iso (M : PDG.Mod A) :
    Nonempty (PDG.derivedQ B ⋙ derivedTensor M ≅
      homotopyTensor.obj ((PDG.toHomotopy A).obj M) ⋙ PDG.derivedQ A) :=
  ⟨Localization.fac _ (PDG.Mod.homotopyTensor_inverts M) _⟩

/-- Value. The functor takes `V` to `M ⊗ V`. -/
theorem nonempty_derivedTensor_obj_iso (M : PDG.Mod A) (V : PDG.Mod B) :
    Nonempty ((derivedTensor M).obj (PDG.toDerived V) ≅ PDG.toDerived (tensor M V)) :=
  ⟨M.derivedTensorIso V⟩

/-- Example. Tensoring with the ground field does nothing. -/
theorem nonempty_derivedTensor_regular_iso (hB : Function.Bijective (algebraMap k B.carrier)) :
    Nonempty (derivedTensor (B := B) (PDG.Mod.regular B) ≅ 𝟭 (PDG.DerivedCategory B)) :=
  PDG.Ground.nonempty_derivedTensor_regular_iso hB

end Published3.PDG.DerivedTensorSanity
