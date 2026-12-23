import Canon.DouglasReutter.PentagonComposition

/-!
# The summed normalized 10j symbols

For a labelled 4-simplex with vertices `0 < 1 < 2 < 3 < 4` the partially dualized 10j symbols `Z+`
and `Z-` are maps between the 2-morphisms on the three tetrahedra of the long side of the pentagon
and those on the two tetrahedra of the short side.  Multiplied with dimensions and taken for all
labels inside the two sides at once, they are linear maps between two direct sums.  Douglas and
Reutter show that the negative one is a section of the positive one.

## Main definitions

* `Published2.DouglasReutter.summedPos`, `Published2.DouglasReutter.summedNeg`: the positive and the
  negative summed normalized 10j symbol.
-/

namespace Published2.DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal
open _root_.DouglasReutter
open scoped DirectSum

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P) {ω : Skeleton M}
  {σ : SimplexLabel M 4}

open scoped Classical in
/-- The *positive summed normalized 10j symbol* of a labelled 4-simplex: the linear map from the
direct sum, over the labels `[13]`, `[013]`, `[123]`, `[134]`, of the spaces
`V⁺(0123) ⊗ V⁺(0134) ⊗ V⁺(1234)` to the direct sum, over the labels `[024]`, of the spaces
`V⁺(0234) ⊗ V⁺(0124)` whose components are `d([024]) Z+(01234)`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.93
Convention: `σ` takes its values in the skeleton `ω`, over which the labels run; the labels that `σ` itself has on the edge `13` and on the triangles `024`, `013`, `123`, `134` do not matter; sphericality is not assumed (back trace). -/
noncomputable def summedPos (hσ : σ.IsIn ω) :
    (⨁ l : σ.LongLabel ω, σ.LongSpace ω k true l) →ₗ[k]
      ⨁ g : σ.ShortLabel ω, σ.ShortSpace ω k true g :=
  DirectSum.toModule k _ _ fun l => ∑ᶠ g : σ.ShortLabel ω,
    h.dim S g.1 • DirectSum.lof k _ (σ.ShortSpace ω k true) g ∘ₗ σ.zPos ω h S hσ l g

open scoped Classical in
/-- The *negative summed normalized 10j symbol* of a labelled 4-simplex: the linear map in the
opposite direction to `summedPos` whose components are `Z-(01234)` with the factor
`d([013]) d([123]) d([134]) / d([13])`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.93
Convention: as for `summedPos`; `d` of the simple object `[13]` is the product of three dimensions that the source defines, `d` of a 1-morphism its dimension; the field may have any characteristic, and the factor is `0` where `d([13]) = 0`. -/
noncomputable def summedNeg (hσ : σ.IsIn ω) :
    (⨁ g : σ.ShortLabel ω, σ.ShortSpace ω k true g) →ₗ[k]
      ⨁ l : σ.LongLabel ω, σ.LongSpace ω k true l :=
  DirectSum.toModule k _ _ fun g => ∑ᶠ l : σ.LongLabel ω,
    (h.dim S l.2.1.1 * h.dim S l.2.2.1.1 * h.dim S l.2.2.2.1 /
        h.simpleDim S ⟨l.1.1, ω.isSimple_of_mem l.1.2⟩) •
      DirectSum.lof k _ (σ.LongSpace ω k true) l ∘ₗ σ.zNeg ω h S hσ g l

end Published2.DouglasReutter
