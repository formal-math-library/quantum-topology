import Canon.Bordism.Higher.ClosedOneMorphism
import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.GammaComplete

/-!
# Invertible values at the tori, for targets of any size

The structured bordisms and the closed manifolds are small, while the target of a field theory may
lie in any universe.  A theory is a symmetric monoidal functor on the lifted bordisms, and its
value at a torus is its value at the lift of the 1-morphism that is the torus.

## Main definitions

* `StandardForms.AnySize.HasInvertibleTorusValues hC Z`: the once-extended field theory `Z`, with a
  symmetric monoidal `(∞,2)`-category of any universe as its target, has an invertible value at the
  torus with every structure.
-/

universe w

open CategoryTheory Opposite Simplicial Bundle HigherCat HigherBord CobordismLurie
open scoped Manifold ContDiff

namespace StandardForms.AnySize

variable {k : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- Let `C` be a symmetric monoidal `(∞,2)`-category of any universe, that is a symmetric monoidal
complete 2-fold Segal space, and let `Z` be a once-extended field theory with values in `C`: a
symmetric monoidal functor from the lifted bordisms of dimension `1 + k` with an `(X, E)`-structure,
cut along two directions.  It has **invertible values at the tori** if at every 1-morphism of the
bordisms that is the torus `(S¹)^k`, up to diffeomorphism, with some structure, regarded as an
endomorphism of the empty manifold, the value of `Z` at its lift is an invertible 1-morphism of `C`,
that is one with an inverse up to invertible 2-morphisms.  All structures on the torus are taken, so
that every component of `X` is seen; the value at a single structure would not see the components
of a disconnected `X`.  The rank of `E` is meant to be `1 + k`: for any other rank no torus has a
structure and the condition is empty.  For targets in the lowest universe this corresponds to
`HigherBord.PBordStrGamma.HasInvertibleTorusValues`.

See more: schommer-pries-invertible-tft p.8
Convention: p. 8 names no structure; every (X, ξ)-structure on T^(d−1) is asked, as disconnected X needs, which implies the detection paper's weaker condition, for x_*θ₁ × θ_Lie per component; category number n = 2 only, p. 8 allowing n ≥ 2; any k = d − 1 and X, no claim made; the small bordisms are lifted. -/
def HasInvertibleTorusValues {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)}
    (_hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma F E (1 + k) (1 + 1))) C).Obj) : Prop :=
  ∀ (p : ((((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌)
    (M : Unoriented.BordismB.ClosedManifold k),
    Nonempty (M.carrier ≃ₘ⟮𝓡 k, ModelWithCorners.pi fun _ : Fin k => 𝓡 1⟯ (Fin k → Circle)) →
    PBordStrGamma.IsClosedOneMorphism p M →
      IsInvertible ((C.obj (1 : ℕ)).cellLine 1)
        ((symmMonoidalFun.evalAt C (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌)))
          (ULift.up p)).app (op ⦋0⦌) Z)

end StandardForms.AnySize
