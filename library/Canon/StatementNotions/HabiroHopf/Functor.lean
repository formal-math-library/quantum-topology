/-
The functor from the free category on a Habiro Hopf algebra to that on a BP Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Factorizable
import Canon.CategoryTheory.Monoidal.BPHopf.Free
import Canon.StatementNotions.FreeHabiroHopf

/-!
# The functor from the free category on a Habiro Hopf algebra

A braided monoidal functor from the free category on a Habiro Hopf algebra to the free category on a
factorizable, anomaly-free BP Hopf algebra may carry the generating Habiro Hopf algebra to the
generating BP Hopf algebra.

## Main definitions

* `StatementNotions.HabiroHopfObj.IsMappedToBP Γ A B`: the functor `Γ` carries the generating Habiro
  Hopf algebra `A` to the generating BP Hopf algebra `B`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

/-- The braided monoidal functor `Γ` from the free category on a Habiro Hopf algebra to the free
category on a factorizable, anomaly-free BP Hopf algebra carries the generating Habiro Hopf algebra
`A` to the generating BP Hopf algebra `B`: `A` is the structure of the generating morphisms, and the
quotient functor carries the generating BP Hopf algebra to `B`.  Along some isomorphism `e` of the
generators `Γ` preserves the product, the unit, the coproduct, the counit and the antipode, and takes
the copairing to the copairing and the pairing to the Hopf pairing `p`, the one inverse to the
copairing.  It takes the ribbon element to the unit followed by the inverse ribbon morphism, and the
inverse of the ribbon element to the unit followed by the ribbon morphism.

See more: bbrp-algebraic-presentation-4 p.27
Convention: `A` and `B` are arguments that must be the source's generating structures; `B` may be the generating one carried along an automorphism of the generator. -/
def HabiroHopfObj.IsMappedToBP (Γ : FreeHabiroHopfCat ⥤ FreeFactorizableBPHopfCat) [Γ.Braided]
    (A : HabiroHopfObj FreeHabiroHopfCat.gen) (B : BPHopfObj FreeFactorizableBPHopfCat.gen) :
    Prop :=
  letI H := FreeHabiroHopfCat.gen
  letI K := FreeFactorizableBPHopfCat.gen
  letI := A.hopf
  letI := B.hopf
  A = FreeHabiroHopfCat.habiroHopfObj ∧
  FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor B ∧
  ∃ (e : Γ.obj H ≅ K) (p : K ⊗ K ⟶ 𝟙_ FreeFactorizableBPHopfCat),
    Functor.LaxMonoidal.μ Γ H H ≫ Γ.map μ[H] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[K] ∧
    Functor.LaxMonoidal.ε Γ ≫ Γ.map η[H] ≫ e.hom = η[K] ∧
    Γ.map Δ[H] ≫ Functor.OplaxMonoidal.δ Γ H H ≫ (e.hom ⊗ₘ e.hom) = e.hom ≫ Δ[K] ∧
    Γ.map ε[H] ≫ Functor.OplaxMonoidal.η Γ = e.hom ≫ ε[K] ∧
    Γ.map 𝒮[H] ≫ e.hom = e.hom ≫ 𝒮[K] ∧
    Functor.LaxMonoidal.ε Γ ≫ Γ.map A.copairing ≫ Functor.OplaxMonoidal.δ Γ H H ≫
      (e.hom ⊗ₘ e.hom) = B.copairing ∧
    (λ_ K).inv ≫ B.copairing ▷ K ≫ (α_ K K K).hom ≫ K ◁ p ≫ (ρ_ K).hom = 𝟙 K ∧
    (ρ_ K).inv ≫ K ◁ B.copairing ≫ (α_ K K K).inv ≫ p ▷ K ≫ (λ_ K).hom = 𝟙 K ∧
    Functor.LaxMonoidal.μ Γ H H ≫ Γ.map A.pairing ≫ Functor.OplaxMonoidal.η Γ =
      (e.hom ⊗ₘ e.hom) ≫ p ∧
    Functor.LaxMonoidal.ε Γ ≫ Γ.map A.ribbon ≫ e.hom = η[K] ≫ B.ribbon.inv ∧
    Functor.LaxMonoidal.ε Γ ≫ Γ.map A.ribbonInv ≫ e.hom = η[K] ≫ B.ribbon.hom

end StatementNotions
