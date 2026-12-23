/-
Skein modules of compact piecewise-linear manifolds.
-/
import Canon.Lemmas.StatementNotions.PLBlobChain.DegreeZero
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Skein modules

The skein module of a manifold consists of the linear combinations of fields modulo the local
relations on embedded balls.

## Main definitions

* `PLBlob.LocalRelations.relations U c`: the local relations on a manifold with boundary condition
  `c`.
* `PLBlob.LocalRelations.SkeinModule U c`: the skein module.
* `PLBlob.LocalRelations.toSkeinModule U c`: the quotient map from degree `0` of the blob complex.
-/

open Function

universe w

noncomputable section

namespace PLBlob.LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) (c : S.Field X.boundary)

/-- The local relations on the manifold `X`: they are spanned by the combinations `u • r` that are
obtained by gluing every term of a local relation `u` on an embedded ball `B` to a field `r` on the
rest `R` of `X`. -/
def relations : Submodule K ({x : S.Field X // S.bd x = c} →₀ K) :=
  .span K {w | ∃ (B R M : Manifold (n + 1)) (i : B → M) (j : R → M) (g : Gluing M X) (hB : B.IsBall)
    (b : S.Field B.boundary) (u : S.Field B →₀ K) (r : S.Field R)
    (glued : S.Field B → {x : S.Field X // S.bd x = c}),
      Manifold.IsSum i j ∧ Injective (g.proj ∘ i) ∧ Injective (g.proj ∘ j) ∧ u ∈ U.rel B hB b ∧
        (∀ y ∈ u.support, S.Restricts (g.proj ∘ i) (glued y).1 y ∧
          S.Restricts (g.proj ∘ j) (glued y).1 r) ∧ u.mapDomain glued = w}

/-- The **skein module** of the manifold `X` with boundary condition `c`: the linear combinations of
the fields with boundary value `c`, modulo local relations.

See more: morrison-walker-blob-complex p.19 -/
def SkeinModule : Type w := ({x : S.Field X // S.bd x = c} →₀ K) ⧸ U.relations c
deriving AddCommGroup, Module K

/-- A combination of fields, as a combination of blob diagrams without blobs. -/
def fieldChains : ({x : S.Field X // S.bd x = c} →₀ K) →ₗ[K] (U.blobComplex {c}).X 0 :=
  Finsupp.linearCombination K fun x => U.chain {c} (m := 0) .ofIsEmpty x.1 0

theorem fieldChains_bijective : Bijective (U.fieldChains c) := by
  obtain ⟨e, he⟩ := U.exists_zero_equiv {c}
  have h : U.fieldChains c = e.symm.toLinearMap := Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
    (Finsupp.linearCombination_single ..).trans <| (one_smul ..).trans <|
      e.eq_symm_apply.2 (he .ofIsEmpty x 0)
  exact h ▸ e.symm.bijective

/-- The **quotient map** from the chains of degree `0` of the blob complex, which are the linear
combinations of fields, onto the skein module, their quotient by the local relations.

See more: morrison-walker-blob-complex p.21
See more: morrison-walker-blob-complex p.20
Convention: the map alone; that it induces the isomorphism of p.21 from the zeroth homology is the theorem `exists_homology_zero_iso_skeinModule` about it. -/
def toSkeinModule : (U.blobComplex {c}).X 0 ⟶ ModuleCat.of K (U.SkeinModule c) :=
  ModuleCat.ofHom ((U.relations c).mkQ ∘ₗ
    (LinearEquiv.ofBijective (U.fieldChains c) (U.fieldChains_bijective c)).symm.toLinearMap)

end PLBlob.LocalRelations

end
