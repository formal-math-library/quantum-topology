/-
Meromorphic tensor structures on the functor of Gautam and Toledano Laredo.
-/
import Canon.QuantumGroup.QuantumAffine.DrinfeldTensor
import Canon.QuantumGroup.Yangian.DrinfeldTensor
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Topology.DiscreteSubset

/-!
# Meromorphic tensor structures on the functor of Gautam and Toledano Laredo

The functor `Γ` is given by its graph: a quantum loop module `G` with an identification `V ≃ G` is
`Γ(V)` when `Yangian.IsGTLAction` holds, and tensor products are given likewise by
`IsDrinfeldTensor`.

## Main definitions

* `QuantumGroup.Yangian.IsMeromorphicTensorStructure C ħ q c J`: the operators `J_{V,W}(s)` are a
  meromorphic tensor structure on `Γ`, whose domain is the category of non-congruent modules.
-/

noncomputable section

open CategoryTheory Filter TensorProduct
open scoped ModuleCat

namespace QuantumGroup.Yangian

/-- The clauses of a meromorphic tensor structure on the functor `Γ`, asked of the modules in a
class `P` of non-congruent modules: the auxiliary form of `IsMeromorphicTensorStructure`, which is
the case of all non-congruent modules.  The operators are meromorphic in `s` and natural in `V`
and `W`; for generic `s` they are invertible and, when `V ⊗_s W` is in `P`, carry the action on
`Γ(V) ⊗_ζ Γ(W)`, `ζ = exp(2πis)`, to that on `Γ(V ⊗_s W)`; and they satisfy
`J_{U ⊗_{s₁} V,W}(s₂) (J_{U,V}(s₁) ⊗ 1) = J_{U,V ⊗_{s₂} W}(s₁ + s₂) (1 ⊗ J_{V,W}(s₂))`. -/
def IsMeromorphicTensorStructureOn {I : Type} (C : CartanDatum I) (ħ : ℂ) (q : ℂˣ)
    (c : Bool → I → ℂ) (P : ObjectProperty (ModuleCat.{0} (Yangian C ħ)))
    (J : ∀ V W : ModuleCat.{0} (Yangian C ħ), ℂ → Module.End ℂ (V ⊗[ℂ] W)) : Prop :=
  -- the parameter of the functor is not rational
  (∀ (r : ℚ), ħ ≠ r) ∧
  -- the parameter of the quantum loop algebra
  ((q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) ∧
  -- the constants of the functor
  (∀ (i : I), c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2) ∧
  -- the class lies in the domain of the functor
  (∀ (V : ModuleCat.{0} (Yangian C ħ)), P V → IsNonCongruentModule C ħ V) ∧
  -- the coefficients are meromorphic
  (∀ (V W : ModuleCat.{0} (Yangian C ħ)), P V → P W →
    ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (t : V ⊗[ℂ] W),
    MeromorphicOn (fun s => φ (J V W s t)) Set.univ) ∧
  -- naturality
  (∀ (V V' W W' : ModuleCat.{0} (Yangian C ħ)), P V → P V' → P W → P W' →
    ∀ (f : V ⟶ V') (g : W ⟶ W'),
    ∀ᶠ s in codiscrete ℂ, ∀ t : V ⊗[ℂ] W,
      J V' W' s (TensorProduct.map (f.hom.restrictScalars ℂ) (g.hom.restrictScalars ℂ) t) =
        TensorProduct.map (f.hom.restrictScalars ℂ) (g.hom.restrictScalars ℂ) (J V W s t)) ∧
  -- invertibility
  (∀ (V W : ModuleCat.{0} (Yangian C ħ)), P V → P W →
    ∀ᶠ s in codiscrete ℂ, IsUnit (J V W s)) ∧
  -- the operators intertwine the two actions of the quantum loop algebra
  (∀ (V W : ModuleCat.{0} (Yangian C ħ)), P V → P W →
    ∀ᶠ s in codiscrete ℂ, ∀ (U : ModuleCat.{0} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U)
      (GV GW GU T : ModuleCat.{0} (QuantumAffine C q)) (gV : V ≃ₗ[ℂ] GV) (gW : W ≃ₗ[ℂ] GW)
      (gU : U ≃ₗ[ℂ] GU) (t : GV ⊗[ℂ] GW ≃ₗ[ℂ] T),
      IsDrinfeldTensor C ħ s e → P U → IsGTLAction (q := q) C ħ c gV →
      IsGTLAction (q := q) C ħ c gW → IsGTLAction (q := q) C ħ c gU →
      QuantumAffine.IsDrinfeldTensor C q
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * s)) (Complex.exp_ne_zero _)) t →
      ∀ (a : QuantumAffine C q) (x : T),
        gU (e (J V W s ((TensorProduct.congr gV gW).symm (t.symm (a • x))))) =
          a • gU (e (J V W s ((TensorProduct.congr gV gW).symm (t.symm x))))) ∧
  -- the hexagon identity
  (∀ (U V W : ModuleCat.{0} (Yangian C ħ)), P U → P V → P W →
    ∀ᶠ s₁ in codiscrete ℂ, ∀ᶠ s₂ in codiscrete ℂ,
      ∀ (UV VW : ModuleCat.{0} (Yangian C ħ)) (e₁ : U ⊗[ℂ] V ≃ₗ[ℂ] UV)
        (e₂ : V ⊗[ℂ] W ≃ₗ[ℂ] VW),
        IsDrinfeldTensor C ħ s₁ e₁ → IsDrinfeldTensor C ħ s₂ e₂ → P UV → P VW →
        ∀ x : (U ⊗[ℂ] V) ⊗[ℂ] W,
          TensorProduct.assoc ℂ U V W
              ((TensorProduct.congr e₁ (LinearEquiv.refl ℂ W)).symm (J UV W s₂
                (TensorProduct.congr e₁ (LinearEquiv.refl ℂ W)
                  (LinearMap.rTensor W (J U V s₁) x)))) =
            (TensorProduct.congr (LinearEquiv.refl ℂ U) e₂).symm (J U VW (s₁ + s₂)
              (TensorProduct.congr (LinearEquiv.refl ℂ U) e₂
                (LinearMap.lTensor U (J V W s₂) (TensorProduct.assoc ℂ U V W x)))))

/-- The operators `J V W s` on `V ⊗ W` are a **meromorphic tensor structure** on the functor `Γ` of
Gautam and Toledano Laredo at the parameter `ħ`, not rational, with values at `q = exp(πiħ)` and
constants `c` with `c_i^+ c_i^- = d_i Γ(ħ d_i)²`.  The domain of `Γ` is the category of
non-congruent modules (`IsNonCongruentModule`).  For all such modules the operators are
meromorphic in `s` and natural in `V` and `W`; for generic `s` they are invertible and carry the
action on `Γ(V) ⊗_ζ Γ(W)`, `ζ = exp(2πis)`, to that on `Γ(V ⊗_s W)`; and they satisfy the
hexagon identity.  That each module has an image, and only one, is a property of the functor and
no clause here.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.8
See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.34
Convention: statements about a meromorphic function hold outside a discrete set, in two variables successively; images under `Γ` and tensor products are given by identifications of the underlying spaces. -/
def IsMeromorphicTensorStructure {I : Type} (C : CartanDatum I) (ħ : ℂ) (q : ℂˣ)
    (c : Bool → I → ℂ)
    (J : ∀ V W : ModuleCat.{0} (Yangian C ħ), ℂ → Module.End ℂ (V ⊗[ℂ] W)) : Prop :=
  IsMeromorphicTensorStructureOn C ħ q c (fun V => IsNonCongruentModule C ħ V) J

end QuantumGroup.Yangian

end
