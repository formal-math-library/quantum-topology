/-
The action of the modular group on the skein algebra of the torus.
-/
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold3.TorusBundle
import Canon.Published2.SkeinAlgebraMap

/-!
# The action of the modular group on the skein algebra of the torus

An integer matrix of determinant one acts on the torus by an orientation-preserving diffeomorphism,
and this diffeomorphism acts on the framed links of the thickened torus at every level.  The induced
map of the Kauffman bracket skein algebra is an automorphism of algebras, which moves a curve of
slope `v` to the curve of slope `M v`.

## Main definitions

* `Published2.TorusSkein.modularAction R A`: the action of `SL(2, ℤ)`.
-/

open scoped MatrixGroups

noncomputable section

namespace Published2.TorusSkein

/-- A matrix of determinant one preserves the orientation of the torus. -/
private theorem preserves (M : SL(2, ℤ)) :
    Surface.torusOrientation.Preserves Surface.torusOrientation
      (Manifold3.torusAutomorphism M) := by
  refine Surface.preserves_torusOrientation_linMap ?_
  have h := (Matrix.det_fin_two (M : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans M.det_coe
  omega

/-- The diffeomorphism of a product of matrices is the composite. -/
private theorem coe_torusAutomorphism_mul (M N : SL(2, ℤ)) :
    ⇑(Manifold3.torusAutomorphism (M * N)) =
      Manifold3.torusAutomorphism M ∘ Manifold3.torusAutomorphism N := by
  funext x
  change Torus.linMap _ _ _ _ x = Torus.linMap _ _ _ _ (Torus.linMap _ _ _ _ x)
  rw [Torus.linMap_comp]
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- The **action of the modular group** on the Kauffman bracket skein algebra of the torus: the
matrix `M` of `SL(2, ℤ)` acts by the automorphism (`Published2.SkeinAlgebra.mapEquiv`) induced by
the diffeomorphism of the torus with the matrix `M` (`Manifold3.torusAutomorphism`).  So the class
of a framed link of the thickened torus goes to the class of its image under `(x, t) ↦ (M x, t)`.

See more: frohman-gelca-torus p.5
See more: bullock-przytycki-multiplicative p.2
Convention: the matrix acts on column vectors, so that the curve of slope `(p, q)` goes to that of slope `(a p + b q, c p + d q)` for the matrix with rows `(a, b)` and `(c, d)`. -/
def modularAction (R : Type*) [CommRing R] (A : Rˣ) :
    SL(2, ℤ) →* (Skein.SkeinAlgebra Surface.torusOrientation R A ≃ₐ[R]
      Skein.SkeinAlgebra Surface.torusOrientation R A) where
  toFun M := SkeinAlgebra.mapEquiv (Manifold3.torusAutomorphism M) (preserves M) R A
  map_one' := AlgEquiv.ext fun x => by
    have h : ⇑(Manifold3.torusAutomorphism 1) = id := Torus.linMap_one
    rw [SkeinAlgebra.mapEquiv, Skein.SkeinAlgebra.mapAlgEquiv_apply, h, Prod.map_id,
      Skein.SkeinModule.map_id]
    rfl
  map_mul' M N := AlgEquiv.ext fun x => by
    rw [SkeinAlgebra.mapEquiv, Skein.SkeinAlgebra.mapAlgEquiv_apply, coe_torusAutomorphism_mul,
      Skein.SkeinModule.map_prodMap_id_comp (Manifold3.torusAutomorphism M).contMDiff
        (Manifold3.torusAutomorphism M).injective (preserves M)
        (Manifold3.torusAutomorphism N).contMDiff (Manifold3.torusAutomorphism N).injective
        (preserves N)]
    rfl

end Published2.TorusSkein
