/-
The functor of Gautam and Toledano Laredo.
-/
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# The functor of Gautam and Toledano Laredo

For `q = exp(πiħ)` Gautam and Toledano Laredo let the quantum loop algebra act on the space of each
non-congruent module over the Yangian.  This gives a functor that changes neither the spaces nor the
linear maps.

## Main definitions

* `StatementNotions.IsGTLFunctor C ħ c g`: a functor `Φ` from the non-congruent modules over the
  Yangian, with identifications `g V : V ≃ Φ(V)`, is this functor for the constants `c`.
-/

universe u

namespace StatementNotions

open CategoryTheory QuantumGroup
open scoped ModuleCat

/-- The functor `Φ`, defined on the full subcategory of the non-congruent modules over the Yangian
and with values in the modules over the quantum loop algebra, is **the functor of Gautam and
Toledano Laredo** for the constants `c s i`, written `c_i^±`, by the identifications `g V` of `V`
with `Φ(V)`: the quantum loop algebra acts on `Φ(V) = V` by their formulas
(`QuantumGroup.Yangian.IsGTLAction`); `ħ` is not rational, `q = exp(πiħ)` and
`c_i^+ c_i^- = d_i Γ(ħ d_i)²`; and `Φ(f) = f` for every map `f` of modules.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.31
Convention: `Φ(V) = V` and `Φ(f) = f` hold by the linear isomorphisms `g V`. -/
structure IsGTLFunctor {I : Type u} (C : CartanDatum I) (ħ : ℂ) {q : ℂˣ} (c : Bool → I → ℂ)
    {Φ : ObjectProperty.FullSubcategory
      (fun V : ModuleCat.{0} (Yangian C ħ) => Yangian.IsNonCongruentModule C ħ V) ⥤
        ModuleCat.{0} (QuantumAffine C q)}
    (g : ∀ V, V.obj ≃ₗ[ℂ] Φ.obj V) : Prop where
  /-- The action on `Φ(V)`. -/
  isGTLAction V : Yangian.IsGTLAction (q := q) C ħ c (g V)
  /-- The conditions on `ħ`, `q` and the constants hold, and the functor does not change maps. -/
  param_and_map_apply {V W} :
    ((∀ r : ℚ, ħ ≠ r) ∧ (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ) ∧
      ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2) ∧
    ∀ (f : V ⟶ W) (v : V.obj), Φ.map f (g V v) = g W (f.hom v)

end StatementNotions
