/-
Tensor products, twists, restrictions and Grothendieck classes of modules over the Borel algebra.
-/
import Canon.QuantumGroup.QuantumAffineBorel
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Order.RelSeries

/-!
# Modules over the Borel algebra and their classes

## Main definitions

* `QuantumAffine.Borel.IsTensorProduct M T`: `T` is the tensor product of the family `M`.
* `QuantumAffine.Borel.restrict V`: a type 1 module restricted to the Borel algebra.
* `QuantumAffine.Borel.IsGradingTwist a M N`: `N` is `M(a)`, the twist of `M` by `τ_a`.
* `QuantumAffine.Borel.compositionMultiplicity V Ψ`: the coefficient of `[L(Ψ)]` in the class of
  `V` in the Grothendieck ring of category `O`.
* `QuantumAffine.Borel.grothendieckClass V`: that class.
-/

namespace QuantumGroup

open TensorProduct

namespace QuantumAffine

open scoped ModuleCat

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- The action of the quantum loop algebra on a type 1 module, on which `c^{1/2}` is `1`. -/
noncomputable def TypeOneModule.loopEnd {C : CartanDatum I} {q : ℂˣ} (V : TypeOneModule C q) :
    QuantumLoop C q →ₐ[ℂ] Module.End ℂ V :=
  RingQuot.liftAlgHom ℂ ⟨Algebra.lsmul ℂ ℂ V, by
    rintro _ _ ⟨rfl, rfl⟩
    rw [map_one]
    exact LinearMap.ext V.typeOne.1⟩

variable [Fintype I] [DecidableEq I]

namespace Borel

/-- The restriction to the Borel algebra of a finite-dimensional type 1 module over the quantum
affine algebra.

See more: frenkel-hernandez-baxter-s-relations p.11 -/
noncomputable def restrict (V : TypeOneModule C q) : ModuleCat.{0} (borel C q) :=
  letI : Module (borel C q) V :=
    Module.compHom V ((V.loopEnd.comp (borel C q).val).toRingHom)
  ModuleCat.of (borel C q) V

/-- A restriction is finite-dimensional. -/
instance finite_restrict (V : TypeOneModule C q) : Module.Finite ℂ (restrict C q V) :=
  Module.Finite.of_surjective
    ({ toFun := fun v => v
       map_add' := fun _ _ => rfl
       map_smul' := fun c v => by
        show c • v = V.loopEnd (algebraMap ℂ (QuantumLoop C q) c) v
        rw [AlgHom.commutes]
        rfl } : V →ₗ[ℂ] restrict C q V)
    fun v => ⟨v, rfl⟩

open PiTensorProduct in
/-- `T` is the tensor product `M 0 ⊗ ⋯ ⊗ M (n - 1)` for the coproduct `Δ e = e ⊗ 1 + k ⊗ e`,
`Δ k = k ⊗ k` of the Drinfeld–Jimbo generators: an identification of `T` with the tensor product
of the vector spaces under which `k_i^{±1}`, `e_i` and `e_0` act by the iterated formulas.

See more: frenkel-hernandez-baxter-s-relations p.7
See more: frenkel-hernandez-baxter-s-relations p.8
Convention: the empty product is the trivial module; the formulas are homogeneous in `e_0`, so the choice of its nonzero factor does not matter. -/
def IsTensorProduct {n : ℕ} (M : Fin n → ModuleCat.{0} (borel C q))
    (T : ModuleCat.{0} (borel C q)) : Prop :=
  ∃ φ : (⨂[ℂ] r, M r) ≃ₗ[ℂ] T, ∀ v : (r : Fin n) → M r,
    (∀ s i, k C q s i • φ (tprod ℂ v) = φ (tprod ℂ fun r => k C q s i • v r)) ∧
    (∀ i, e C q i • φ (tprod ℂ v) = ∑ r, φ (tprod ℂ fun t =>
      if t < r then k C q 1 i • v t else if t = r then e C q i • v t else v t)) ∧
    ∀ l j (h : IsHighestRootPath C l j),
      (⟨toLoop C q (eZero C q l j),
          Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, h, rfl⟩))⟩ : borel C q) • φ (tprod ℂ v) =
        ∑ r, φ (tprod ℂ fun t => if t < r then kZero C q 1 • v t else if t = r then
          (⟨toLoop C q (eZero C q l j),
            Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, h, rfl⟩))⟩ : borel C q) • v t
          else v t)

/-- `N` is `M(a)`, the twist of `M` by the grading automorphism `τ_a`, which fixes the `k_i^{±1}`
and the `e_i`, `i ∈ I`, and multiplies `e_0` by `a`: an identification of the vector spaces under
which `k_i^{±1}` and `e_i` act alike and `e_0` on `N` is `a` times `e_0` on `M`.

See more: frenkel-hernandez-baxter-s-relations p.8
Convention: the condition is homogeneous in `e_0`, so the choice of its nonzero factor does not matter. -/
def IsGradingTwist (a : ℂˣ) (M N : ModuleCat.{0} (borel C q)) : Prop :=
  ∃ φ : M ≃ₗ[ℂ] N, ∀ v : M, (∀ s i, φ (k C q s i • v) = k C q s i • φ v) ∧
    (∀ i, φ (e C q i • v) = e C q i • φ v) ∧
    ∀ l j (h : IsHighestRootPath C l j),
      (a : ℂ) • φ ((⟨toLoop C q (eZero C q l j),
          Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, h, rfl⟩))⟩ : borel C q) • v) =
        (⟨toLoop C q (eZero C q l j),
          Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, h, rfl⟩))⟩ : borel C q) • φ v

/-- The multiplicity `[V : L(Ψ)]`: the greatest number of steps, in a finite chain of submodules
of `V`, whose quotient is a simple module of highest ℓ-weight `Ψ`.  The class of a module of
category `O` in its Grothendieck ring is `∑ [V : L(Ψ)] [L(Ψ)]`, so two classes are equal exactly
when all these multiplicities are.

See more: frenkel-hernandez-baxter-s-relations p.11
See more: standard textbooks
Convention: finite in category `O`; for any other module the supremum may be `⊤`. -/
noncomputable def compositionMultiplicity (V : ModuleCat.{0} (borel C q))
    (Ψ : I → PowerSeries ℂ) : ℕ∞ :=
  ⨆ s : LTSeries (Submodule (borel C q) V),
    ({r : Fin s.length | IsSimpleOfLWeight C q
      (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ}.ncard : ℕ∞)

/-- The class `[V]` of a module in the Grothendieck ring `K_0(O)` of category `O`: the formal sum
`∑_Ψ [V : L(Ψ)] [L(Ψ)]`, as the function of its coefficients.  Sums of classes are sums of
functions, and the product of `[M]` and `[N]` is the class of their tensor product in the sense of
`IsTensorProduct`, so relations in the ring are stated on the classes of such modules; the product
of formal sums with integer coefficients is `GarsideBaxter.Borel.grothendieckMul`.

See more: frenkel-hernandez-baxter-s-relations p.11
See more: standard textbooks
Convention: K_0(O) is Hernandez–Jimbo's, of formal sums over the simple objects, as objects may have infinite length; classes of modules have coefficients in ℕ, and outside category O a coefficient may be ⊤. -/
noncomputable def grothendieckClass (V : ModuleCat.{0} (borel C q)) :
    (I → PowerSeries ℂ) → ℕ∞ :=
  fun Ψ => compositionMultiplicity C q V Ψ

end Borel

end QuantumAffine

end QuantumGroup
