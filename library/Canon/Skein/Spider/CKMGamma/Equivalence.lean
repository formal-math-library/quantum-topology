/-
Equivalences of pivotal categories between the spider of `SL_n` webs and `Rep(SL_n)`.
-/
import Canon.Skein.Spider.CKMGamma
import Canon.QuantumInvariant.WeightForm

/-!
# Equivalences of pivotal categories from the spider to `Rep(SL_n)`

The representations of `U_q(sl_n)` form a pivotal category through the element `K_{2ρ}`: the dual
`W*` has the evaluation `ψ ⊗ w ↦ ψ w` on one side and `w ⊗ ψ ↦ ψ (K_{2ρ} w)` on the other.  In
the spider the two evaluations of a strand are its two caps.

## Main definitions

* `FurtherTheory.IsLinearEquivalenceOnto K P F h`: the functor `F` is an equivalence of `K`-linear
  categories onto the full subcategory `P`.
* `Skein.CKM.GammaFunctor.IsPivotalEquivalence F`: the monoidal functor `F` is an equivalence of
  pivotal categories from the spider onto `Rep(SL_n)`.
-/

open CategoryTheory MonoidalCategory QuantumGroup TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace FurtherTheory

/-- The functor `F`, whose values lie in the full subcategory `P`, is an equivalence of `K`-linear
categories onto it: it is additive and `K`-linear, and into `P` an equivalence of categories.

See more: egno-tensor-categories p.19
Convention: `F` may end in a larger category than `P`, and linearity, asked of `F`, is the same for the functor into the full subcategory; the categories need only be preadditive and the scalars a semiring. -/
structure IsLinearEquivalenceOnto (K : Type) [Semiring K] {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [Linear K C] [Linear K D] (P : ObjectProperty D) (F : C ⥤ D)
    (h : ∀ X, P (F.obj X)) : Prop extends (P.lift F h).IsEquivalence where
  /-- It is additive. -/
  [additive : F.Additive]
  /-- It is linear. -/
  [linear : F.Linear K]

end FurtherTheory

namespace Skein.CKM

variable {K : Type} [Field K] {n : ℕ} {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The monoidal functor `F` is an equivalence of pivotal `K`-linear categories from the spider
of `SL_n` webs onto `Rep(SL_n)`.  Its values lie in the full subcategory `Rep(SL_n)` of tensor
products of exterior powers and the functor into that subcategory is an equivalence of `K`-linear
categories, so additive and linear over `K`; and it is pivotal: for every strand `k⁺` some
isomorphism `φ : F(k⁻) ≅ F(k⁺)*` carries the image of the cap `k⁻ ⊗ k⁺ ⟶ 𝟙` to `ψ ⊗ x ↦ ψ x`
and that of the cap `k⁺ ⊗ k⁻ ⟶ 𝟙` to `x ⊗ ψ ↦ ψ (K_{2ρ} x)`, the two evaluations of the pivotal
category of representations.

See more: ckm-webs-quantum-skew p.16
Convention: any monoidal F may be asked; pivotality is `TensorCat.IsPivotalFunctor`'s condition, some φ carrying both evaluations to both evaluations, at the strands k⁺, from which k⁻ and longer words follow by monoidality; 2ρ is the sum of the positive roots, K_{2ρ} = ∏ K_i^(i(n-i)). -/
def GammaFunctor.IsPivotalEquivalence
    (F : Spider n q ⥤ Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n))))
    [F.Monoidal] : Prop :=
  (∃ h : ∀ X, repSLn n q (F.obj X), FurtherTheory.IsLinearEquivalenceOnto K (repSLn n q) F h) ∧
  ∀ k : Label n, ∃ φ : F.obj (Spider.down q k) ≅ Hopf.FDRep.dual (F.obj (Spider.up q k)),
    ∀ (y : (F.obj (Spider.down q k)).V) (x : (F.obj (Spider.up q k)).V),
      (μ F _ _ ≫ F.map (Spider.capDown q k) ≫ η F).1 (y ⊗ₜ x) =
          contractLeft K _ (φ.hom.1 y ⊗ₜ x) ∧
        (μ F _ _ ≫ F.map (Spider.capUp q k) ≫ η F).1 (x ⊗ₜ y) =
          contractLeft K _ (φ.hom.1 y ⊗ₜ (F.obj (Spider.up q k)).ρ
            (Uq.K K q (RootDatum.rootLattice (glCartan n)) (glCartan n).twoRho) x)

end Skein.CKM
