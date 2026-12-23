/-
The curves of the once-punctured torus in its skein algebra and the action of the modular group.
-/
import Canon.Lemmas.Skein.Punctured.Shear
import Canon.Published2.SkeinAlgebraMap
import Canon.Skein.TorusMulticurve
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The skein algebra of the once-punctured torus

The curves of the once-punctured torus that are not parallel to the puncture are labelled by their
slopes.  A matrix of `SL(2, ℤ)` acts on the torus by a linear automorphism, which fixes the
puncture, and so it acts on the skein algebra of the once-punctured torus and on the slopes.

## Main definitions

* `Published2.PuncturedTorusSkein.slopeClass`: the class of the curve of a given slope.
* `Published2.PuncturedTorusSkein.linearAction`: the action of `SL(2, ℤ)` on the skein algebra.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.PuncturedTorusSkein

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus) (R : Type*)
  [CommRing R] (A : Rˣ)

/-- The element of the Kauffman bracket skein algebra of the once-punctured torus labelled by the
pair of integers `v = (p, q)`.  For coprime `p` and `q` it is the class of the simple closed curve
of slope `p / q`, which winds `p` times along the first circle and `q` times along the second one,
framed vertically.  In general it is the class of `gcd (p, q)` parallel copies of the curve of slope
`p / q` (`Skein.puncturedTorusMulticurve`).

See more: bullock-przytycki-multiplicative p.6
Convention: the torus with one boundary circle is the torus `Circle × Circle` without the point `(1, 1)`; the curve of slope `p / q` is parallel to `z ↦ (z ^ p, z ^ q)`. -/
def slopeClass (v : ℤ × ℤ) : Skein.SkeinAlgebra o R A :=
  Skein.curveClass o R A (Skein.puncturedTorusMulticurve v)

/-- The **action of `SL(2, ℤ)` on the skein algebra of the once-punctured torus**.  The matrix with
rows `(a, b)` and `(c, d)` acts on the torus by `(z, w) ↦ (z ^ a w ^ b, z ^ c w ^ d)`.  This
automorphism fixes the puncture `(1, 1)` and restricts to a diffeomorphism of the once-punctured
torus (`Skein.Punctured.linDiffeomorph`), which preserves orientation.  The matrix acts on the skein
algebra by the isomorphism that this diffeomorphism induces.

See more: bullock-przytycki-multiplicative p.2
See more: bullock-przytycki-multiplicative p.6
Convention: the torus is `Circle × Circle`, the puncture is its neutral element, and matrices act on column vectors. -/
def linearAction : Matrix.SpecialLinearGroup (Fin 2) ℤ →*
    (Skein.SkeinAlgebra o R A ≃ₐ[R] Skein.SkeinAlgebra o R A) where
  toFun M := SkeinAlgebra.mapEquiv (Skein.Punctured.linDiffeomorph
      ((Matrix.det_fin_two (M : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans M.det_coe))
    (Skein.Punctured.linDiffeomorph_preserves o _) R A
  map_one' := AlgEquiv.ext fun x => by
    have h : (Skein.Punctured.linDiffeomorph ((Matrix.det_fin_two _).symm.trans
        (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).det_coe) :
        Surface.puncturedTorus → Surface.puncturedTorus) = id :=
      funext fun x => Subtype.ext (by
        simpa [Skein.Punctured.coe_linDiffeomorph] using congrFun Torus.linMap_one x.1)
    change Skein.SkeinModule.map _ _ R A (Prod.map _ id) x = x
    rw [h, Prod.map_id, Skein.SkeinModule.map_id]
    rfl
  map_mul' M N := AlgEquiv.ext fun x => by
    have h : (Skein.Punctured.linDiffeomorph ((Matrix.det_fin_two _).symm.trans (M * N).det_coe) :
        Surface.puncturedTorus → Surface.puncturedTorus) =
        Skein.Punctured.linDiffeomorph ((Matrix.det_fin_two _).symm.trans M.det_coe) ∘
          Skein.Punctured.linDiffeomorph ((Matrix.det_fin_two _).symm.trans N.det_coe) :=
      funext fun x => Subtype.ext (by
        simp [Skein.Punctured.coe_linDiffeomorph, Torus.linMap_comp, Matrix.mul_apply,
          Fin.sum_univ_two])
    change Skein.SkeinModule.map _ _ R A (Prod.map _ id) x = _
    rw [h]
    exact LinearMap.congr_fun (Skein.SkeinModule.map_prodMap_id_comp
      (Skein.Punctured.linDiffeomorph _).contMDiff (Skein.Punctured.linDiffeomorph _).injective
      (Skein.Punctured.linDiffeomorph_preserves o _) (Skein.Punctured.linDiffeomorph _).contMDiff
      (Skein.Punctured.linDiffeomorph _).injective (Skein.Punctured.linDiffeomorph_preserves o _)) x

end Published2.PuncturedTorusSkein
