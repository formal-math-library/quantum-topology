/-
Actions that are associative up to coherent homotopy.
-/
import Canon.ChainFactorization.AInfinityDGModule
import Canon.Lemmas.FieldTheoryResults.BlobAction.Pairing

/-!
# Actions that are associative up to coherent homotopy

A chain map `A ⊗ B ⟶ B`, where `A` is a differential graded algebra, is associative up to coherent
homotopy if it belongs to an A∞ module: the homotopy between acting twice and acting with the
product is the next operation, and the higher operations are its coherence.

## Main definitions

* `PLBlob.IsCoherentAction e`: the action `e` is associative up to coherent homotopy.
-/

open CategoryTheory MonoidalCategory DirectSum
open ChainFactorization FieldTheoryResults.BlobAction

universe w

noncomputable section

namespace PLBlob

variable {K : Type w} [CommRing K]

/-- An action `e : A ⊗ B ⟶ B` of a differential graded algebra on a chain complex is **associative
up to coherent homotopy** if it is the operation with one input from `A` of an A∞ module structure
on `B`.

See more: morrison-walker-blob-complex p.40 ; morrison-walker-blob-complex p.63
Convention: one algebra acts on one complex, like the chains on the self-homeomorphisms of one manifold; so the three manifolds of the source agree. -/
def IsCoherentAction {A : Mon (ChainComplex (ModuleCat.{w} K) ℕ)}
    {B : ChainComplex (ModuleCat.{w} K) ℕ} (e : A.X ⊗ B ⟶ B) : Prop :=
  ∃ m : AInfinityModule A B, ∀ (p q : ℕ) (a : A.X.X p) (b : B.X q),
    m.op 1 ![lof K ℕ (fun i => A.X.X i) p a] (lof K ℕ (fun i => B.X i) q b) =
      lof K ℕ (fun i => B.X i) (p + q) (pairing e rfl a b)

end PLBlob

end
