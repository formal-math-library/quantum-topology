/-
Centered structures on a bimodule category between two central algebras.
-/
import Canon.PrTensor.Central

/-!
# Centered structures on a bimodule category

For braided tensor categories `A` and `B`, Brochier, Jordan and Snyder take as 2-morphisms of
their Morita theory the bimodule categories between two `A`–`B`-central algebras `C` and `D`
on which the two ways of acting by `A ⊠ Bᵇᵒᵖ`, through `C` on the left and through `D` on the
right, are identified. `PrTensor.CenteredBimod C D` is the bimodule category together with
the identification; this file has the identification on a given bimodule category.

* `PrTensor.CenteredStructure C D M`: a centered structure on the bimodule category `M`.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- A centered structure on the bimodule category `M` between the `A`–`B`-central algebras
`C` and `D`, for braided tensor categories `A` and `B` in the presentable setting; `M` is a
bimodule category between the underlying tensor categories of `C` and `D`. Let `F_C` and
`F_D` be the central functors, so that every `F_C (p)` is an object of `C` with a
half-braiding `σ^C_{p,c} : F_C (p) ⊗ c ≅ c ⊗ F_C (p)`, and every `F_D (p)` an object of `D`
with a half-braiding `σ^D_{p,d}`. The structure is a family of isomorphisms
`η_{p,m} : F_C (p) ⊙ₗ m ≅ m ⊙ᵣ F_D (p)`, one for each acting pair `p = (a, b)` and each
object `m` of `M`, natural in `p` and in `m`, such that
1. `η_{p, c ⊙ₗ m}` is `σ^C_{p,c} ⊙ₗ m` followed by `c ⊙ₗ η_{p,m}`;
2. `η_{p, m ⊙ᵣ d}` is `η_{p,m} ⊙ᵣ d` followed by `m ⊙ᵣ σ^D_{p,d}`;
3. `η_{p ⊗ q, m}` is `F_C (p) ⊙ₗ η_{q,m}` followed by `η_{p,m} ⊙ᵣ F_D (q)`;

each up to the associators of the two actions, the middle associator of the bimodule and the
monoidal structures of the central functors, which the fields write out. Nothing is asked of
`M` beyond being a bimodule category, and the field `k` is arbitrary.

Convention: `C` and `D` are central over `A ⊠ Bᵇᵒᵖ` and the structure is given on the pairs `p = (a, b)`, on which the central functors are given; (3) runs through `F_C (p) ⊙ₗ (m ⊙ᵣ F_D (q))`, the route with no double braiding, which the identity bimodule satisfies.

See more: brochier-jordan-snyder-dualizability p.38
See more: brochier-jordan-snyder-dualizability p.39
See more: brochier-jordan-snyder-dualizability p.40
See more: brochier-jordan-snyder-dualizability p.38
See more: brochier-jordan-snyder-dualizability p.39
See more: brochier-jordan-snyder-dualizability p.40 -/
structure CenteredStructure (C D : CentralAlg A B) (M : BimodCatB C.toTensCat D.toTensCat) where
  /-- The isomorphisms `η_{p,m} : F_C (p) ⊙ₗ m ≅ m ⊙ᵣ F_D (p)`. -/
  centering (p : A.carrier × B.bop.carrier) (m : M.carrier) :
    (C.functor.obj p).1 ⊙ₗ m ≅ m ⊙ᵣ (D.functor.obj p).1
  /-- The isomorphisms are natural in the acting pair and in the object of `M`. -/
  centering_naturality {p p' : A.carrier × B.bop.carrier} {m m' : M.carrier} (f : p ⟶ p')
      (g : m ⟶ m') :
    ((C.functor.map f).f ⊙ₗₘ g) ≫ (centering p' m').hom =
      (centering p m).hom ≫ (g ⊙ᵣₘ (D.functor.map f).f)
  /-- Condition (1): on `c ⊙ₗ m` the isomorphism is the half-braiding of `F_C (p)` with `c`
  followed by the isomorphism on `m`. -/
  centering_left (p : A.carrier × B.bop.carrier) (c : C.carrier) (m : M.carrier) :
    (centering p (c ⊙ₗ m)).hom =
      (αₗ (C.functor.obj p).1 c m).inv ≫ (((C.functor.obj p).2.β c).hom ⊵ₗ m) ≫
        (αₗ c (C.functor.obj p).1 m).hom ≫ (c ⊴ₗ (centering p m).hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso c m (D.functor.obj p).1).inv
  /-- Condition (2): on `m ⊙ᵣ d` the isomorphism is the isomorphism on `m` followed by the
  half-braiding of `F_D (p)` with `d`. -/
  centering_right (p : A.carrier × B.bop.carrier) (m : M.carrier) (d : D.carrier) :
    (centering p (m ⊙ᵣ d)).hom =
      (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m d).inv ≫
        ((centering p m).hom ⊵ᵣ d) ≫ (αᵣ m (D.functor.obj p).1 d).inv ≫
          (m ⊴ᵣ ((D.functor.obj p).2.β d).hom) ≫ (αᵣ m d (D.functor.obj p).1).hom
  /-- Condition (3): the isomorphism of a tensor product `p ⊗ q` of acting pairs is the one of
  `q` followed by the one of `p`. -/
  centering_tensor (p q : A.carrier × B.bop.carrier) (m : M.carrier) :
    (centering (p ⊗ q) m).hom =
      ((δ C.functor p q).f ⊵ₗ m) ≫ (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
        ((C.functor.obj p).1 ⊴ₗ (centering q m).hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m
            (D.functor.obj q).1).inv ≫
            ((centering p m).hom ⊵ᵣ (D.functor.obj q).1) ≫
              (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫
                (m ⊴ᵣ (μ D.functor p q).f)

end PrTensor
