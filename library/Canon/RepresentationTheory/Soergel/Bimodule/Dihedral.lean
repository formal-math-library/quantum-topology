import Canon.RepresentationTheory.Soergel.Bimodule
import Canon.RepresentationTheory.Coxeter.Realization
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings


universe u w₁ w₂

open Module TensorProduct CategoryTheory

namespace CoxeterMatrix.Realization

variable {B : Type u} {M : CoxeterMatrix B} {k : Type w₁} {h : Type w₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

noncomputable def invariantSubalgebra (s : B) : Subalgebra k 𝓡 :=
  AlgHom.equalizer (P.polyAction cs (cs.simple s)) (AlgHom.id k 𝓡)

noncomputable def bottSamelsonStep (s : B) :
    ModuleCat.{max w₁ w₂} (𝓡 ⊗[k] 𝓡) ⥤ ModuleCat.{max w₁ w₂} (𝓡 ⊗[k] 𝓡) :=
  let φ : P.invariantSubalgebra cs s ⊗[k] 𝓡 →+* 𝓡 ⊗[k] 𝓡 :=
    (Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val (AlgHom.id k 𝓡)).toRingHom
  ModuleCat.restrictScalars (R := P.invariantSubalgebra cs s ⊗[k] 𝓡) φ ⋙
    ModuleCat.extendScalars (R := P.invariantSubalgebra cs s ⊗[k] 𝓡) φ

noncomputable def bottSamelson (w : List B) : ModuleCat.{max w₁ w₂} (𝓡 ⊗[k] 𝓡) :=
  w.foldr (fun s N ↦ (P.bottSamelsonStep cs s).obj N)
    ((ModuleCat.restrictScalars (R := 𝓡 ⊗[k] 𝓡) (S := 𝓡)
      (Algebra.TensorProduct.lmul' (S := 𝓡) k).toRingHom).obj (ModuleCat.of 𝓡 𝓡))

def StandardGraph.bottomWord {P : M.Realization k h} (G : P.StandardGraph) : List B :=
  G.bottom.map G.color

def StandardGraph.topWord {P : M.Realization k h} (G : P.StandardGraph) : List B :=
  G.top.map G.color

end CoxeterMatrix.Realization
