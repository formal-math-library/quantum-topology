/-
Homomorphisms of planar algebras, after V. F. R. Jones, Planar algebras I, Definition 1.17.
-/
import Canon.PlanarAlgebra.Basic
import Canon.Lemmas.PlanarAlgebra.Relabel

/-!
# Homomorphisms of planar algebras

A family of linear maps between the levels of two presented planar algebras is a homomorphism
when it carries the value of every labelled tangle to the value of the tangle whose labels are
the images of the boxes, the target being labelled by its own elements.  A bijective one is an
isomorphism.

## Main definitions

* `PlanarAlgebraB.Presentation.IsPlanarHom`: homomorphisms of planar algebras.
-/

universe u v v' w

namespace PlanarAlgebraB.Presentation

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} {P' : ℕ → Type v'}
  [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] [∀ k, Ring (P' k)] [∀ k, Algebra K (P' k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)} {incl' : ∀ k, P' k →ₐ[K] P' (k + 1)}

/-- `Γ` is a homomorphism of planar algebras from `Φ`, on the labels `L`, to `Φ'`, which is
labelled by its own elements: in `Φ'` the box labelled `x` has the value `x`, and for every
tangle `T` on the labels `L` the image under `Γ` of the value of `T` is the value in `Φ'` of `T`
with each label `l` replaced by the image of the box labelled `l`.  A homomorphism is multiplicative
and unital at every level and respects the inclusions; one that is bijective at every level is an
isomorphism.

See more: jones-planar-algebras-i p.20
Convention: a target presented on other labels is read in its unique extension to its own elements as labels, the canonical labelling; that the kernel of the source lies in that of the extended map is automatic, the extended map being the composite of the presentation with the linear maps. -/
def IsPlanarHom (Φ : Presentation K L P incl) (Φ' : Presentation K P' P' incl')
    (Γ : ∀ k, P k →ₗ[K] P' k) : Prop :=
  (∀ (k : ℕ) (x : P' k), Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) ∧
    ∀ (k : ℕ) (T : TangleB L false k k),
      Γ k (Φ.toFun k (MonoidAlgebra.of K _ T)) =
        Φ'.toFun k (MonoidAlgebra.of K _
          (TangleB.relabel (fun j l => Γ j (Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l)))) T))

end PlanarAlgebraB.Presentation
