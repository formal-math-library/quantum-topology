import Canon.Lemmas.Links2.LittleDiscs.Operad
import Canon.Published2.InfinityCat.RestrictAlgebras

/-!
# The action of the isometries on the algebras over the little discs operad

A linear isometry of `E` acts on the ∞-operad of little discs in `E`, and so on its algebras.

## Main definitions

* `Published2.LittleDiscs.rotateAlgebras φ q`: the action on the ∞-category of algebras over the
  little discs in `q`.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace Published2.LittleDiscs

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The action of the linear isometry `φ` of `E` on the algebras over the little discs of `E` in an
∞-operad `q : P ⟶ N(Fin_*)`, such as a symmetric monoidal ∞-category: composition with its action
`rotateOperad φ` on the ∞-operad of little discs, as a map of the ∞-category of algebras to itself.
For `E = ℝ^n` it is the action of the orthogonal group `O(n)` on `E_n`-algebras.

See more: ben-zvi-sakellaridis-venkatesh-relative p.424
Convention: the isometries act from the right. -/
noncomputable def rotateAlgebras (φ : E ≃ₗᵢ[ℝ] E) {P : SSet.{u}} (q : P ⟶ NFin.{u}) :
    (operadAlgebras (operad.liftProj.{u} 1 (continuous_one_apply E)) q : SSet.{u}) ⟶
      (operadAlgebras (operad.liftProj.{u} 1 (continuous_one_apply E)) q : SSet.{u}) :=
  restrictAlgebras (isOperadMap_rotate φ) q

end Published2.LittleDiscs
