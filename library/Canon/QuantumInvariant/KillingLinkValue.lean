/-
The Reshetikhin–Turaev invariant of a framed link for a representation of a simple Lie algebra,
normalised by the Killing form.
-/
import Canon.Knot.IntFramed
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.FramedComponent
import Canon.Published3.Hadic.ModuleBraiding
import Canon.QuantumGroup.UhDrinfeldJimboRibbon
import Canon.QuantumInvariant.KillingLinkValue.Lift
import Canon.Tangle.FramedRibbon
import Canon.Tangle.StringLinkClosure
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Basic

/-!
# The invariant `τ_{g,ρ}` in the normalisation of the Killing form

Let `g` be a simple Lie algebra over `ℂ` and `ρ : g → End(V)` a representation of finite
dimension. The h-adic quantum group `U_h(g)`, a ribbon Hopf algebra normalised so that
`R₂₁ R = 1 + h t + O(h²)` for the tensor `t` dual to the Killing form
(`QuantumGroup.UhB.drinfeldJimboRibbon`), is identified with `U(g)⟦h⟧` by an isomorphism that is
the identity modulo `h`; through it `ρ` makes `V⟦h⟧` a module of the quantum group. A monoidal
functor `F` from the category of framed tangles to the modules of finite rank over `U_h(g)` that
preserves the braiding and the twist and sends the strand `+` to `V⟦h⟧` gives a power series for
every framed oriented link `L`, an endomorphism of the unit object of the category of framed
tangles. This series `F(L)` is the Reshetikhin–Turaev invariant `τ_{g,ρ}(L)`.

## Main definition

* `QuantumInvariant.IsKillingLinkValue ρ L x`: the power series `x` is `τ_{g,ρ}(L)`.
-/

open scoped Manifold

open CategoryTheory PowerSeries

noncomputable section

namespace QuantumInvariant

open QuantumGroup TangleB Hadic

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IsKillingLinkValue

/-- The morphism `f` from the unit object of the category of framed tangles to itself is the framed
oriented link `L` of the 3-sphere: `f` is the class of a closed framed tangle `T` whose curves with
their fields are a framed link `K` of `ℝ³`; the self-linking numbers of `K` are the framings of `L`,
and in the 3-sphere `ℝ³ ∪ {∞}` the link of `K` is isotopic to that of `L`, with the numbers and the
orientations of the components. -/
def IsMorphismOf {m : ℕ} (f : FT.of [] ⟶ FT.of [])
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) : Prop :=
  ∃ (T : FramedTangleB 0 m) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m),
    FT.IsMember f T ∧
      (∀ i s t, t = 2 * Real.pi * s →
        K.toFun i t = toSpace (T.circle i s) ∧ K.framing i t = toSpace (T.circleFrame i s)) ∧
      (∀ i, (K.component i).IsSelfLinkingNumber (L.framing i)) ∧
        L.toLink.IsotopicB K.toLink.toSphere

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] {V : Type}
  [AddCommGroup V] [Module ℂ V] {r : ℕ} {C : CartanDatum (Fin r)} {t : ℂ⟦X⟧}
  {𝔥 : LieSubalgebra ℂ g} {b : LieAlgebra.Basis (Fin r) 𝔥}

/-- The power series `y` is `F(f)` for a monoidal functor `F` from the category of framed tangles to
the topologically free modules of finite rank over the ribbon Hopf algebra `(U_h(g), R, v)` that
preserves the braiding and the twist, the action of `v⁻¹`, and sends the strand `+`, directed
downwards, to the module `V⟦h⟧` on which `U_h(g)` acts through `ρ` and an isomorphism `ψ` with
`U(g)⟦h⟧` that is the identity modulo `h`. -/
def IsFunctorValue {R : completedTensor ℂ (UhB ℂ C t) (UhB ℂ C t)} {v : UhB ℂ C t}
    (hA : UhB.IsNormalisedRibbon (killingForm ℂ g) b C t R v) (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (f : FT.of [] ⟶ FT.of []) (y : ℂ⟦X⟧) : Prop :=
  ∃ (M : MonoidalCategory (TopologicallyFreeModule ℂ (UhB ℂ C t)))
    (B : BraidedCategory (TopologicallyFreeModule ℂ (UhB ℂ C t)))
    (F : FT ⥤ TopologicallyFreeModule ℂ (UhB ℂ C t)) (_ : F.Braided)
    (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra ℂ g)),
    Published3.IsRMatrixBraiding hA.1.isBialgebra R M B ∧
      (∀ w, FiniteDimensional ℂ (F.obj w).V ∧ (F.map (FT.twist.hom.app w)).1 =
        FormalHom.ofSeries (FormalSeries.toPowerSeries ((F.obj w).ρ (Ring.inverse v)))) ∧
      IsLift b ψ ∧
      F.obj ([true] : List Bool) =
        ⟨V, (FormalSeries.map (UniversalEnvelopingAlgebra.lift ℂ ρ)).comp ψ.toAlgHom⟩ ∧
      ∀ n, (F.map f).1 n = coeff n y • LinearMap.id

end IsKillingLinkValue

/-- The power series `x` in `h` is the Reshetikhin–Turaev invariant `τ_{g,ρ}(L)` of the framed
oriented link `L` in the 3-sphere, for a representation `ρ` of the simple Lie algebra `g`: it is the
only value `F(L)` of monoidal functors `F` from the category of framed tangles to the topologically
free modules of finite rank over the Drinfeld–Jimbo ribbon Hopf algebra `(U_h(g), R, v)` that
preserve the braiding and the twist and send the strand `+` to `V⟦h⟧`. It is the trace of a braid
word that closes to the link, by `QuantumInvariant.isKillingLinkValue_iff_isKillingWordValue`.

The quantum group is `QuantumGroup.UhB.drinfeldJimboRibbon`, for Chevalley generators `b` of `g`
with the Cartan datum `C` and a reduced word `w` of the longest element; it acts on `V⟦h⟧` through
`ρ` and an isomorphism with `U(g)⟦h⟧` that is the identity modulo `h`. The link is an endomorphism
`f` of the unit object of the category of framed tangles, so `F(L)` is the multiplication by a power
series. None of the choices changes it.

See more: standard textbooks
See more: le-murakami-universal-vk p.21
Convention: `q = e^h`: `R₂₁ R = 1 + h t + O(h²) = q ^ t + O(h²)`, `t` dual to the Killing form `κ`, so the generators have the parameter `exp (h / (d_i κ(h_i, h_i)))`, `exp (h / 8) = q ^ (1 / 8)` for `sl₂`; a relation, nothing chosen; `+` is a strand directed downwards; the twist is the action of `v⁻¹`. -/
def IsKillingLinkValue {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSimple ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (x : ℂ⟦X⟧) : Prop :=
  {y | ∃ (r : ℕ) (𝔥 : LieSubalgebra ℂ g) (b : LieAlgebra.Basis (Fin r) 𝔥)
      (C : CartanDatum (Fin r)) (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType)
      (hC' : C.IsIndecomposable) (w : List (Fin r)) (hw : C.IsLongestWord w) (i : Fin r)
      (f : FT.of [] ⟶ FT.of []), IsKillingLinkValue.IsMorphismOf f L ∧
        IsKillingLinkValue.IsFunctorValue (UhB.drinfeldJimboRibbon b C hb hC hC' w hw i).2
          ρ f y} = {x}

end QuantumInvariant
