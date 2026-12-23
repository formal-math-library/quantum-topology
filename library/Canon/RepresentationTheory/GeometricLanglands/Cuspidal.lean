import Canon.AlgebraicGeometry.Stack.BunG.Pfaffian
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.CategoryTheory.ObjectProperty.Orthogonal

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory

variable {ι : Type*} {D : Type*} [Category D] {E : ι → Type*} [∀ i, Category (E i)]

/-- The cuspidal objects of the automorphic category `D = D-mod(Bun_G)`: `M` is cuspidal if it is
annihilated by the constant-term functor `CT_P : D ⥤ D_P` for every proper parabolic `P` (indexed
by `ι`), i.e. `CT_P(M)` is a zero object for all `P` (Gaitsgory's outline, §8.4.1): the meet of
the kernels `(CT i).kernel` (Mathlib's `Functor.kernel`). For `ι` empty (`G` anisotropic) every
object is cuspidal.
See more: gaitsgory-outline-gl2, §8.4.1.
Catalogue: rt-def-cuspidal-automorphic-sheaf. -/
def cuspidalObjects (CT : ∀ i, D ⥤ E i) : ObjectProperty D :=
  ⨅ i, (CT i).kernel

/-- The cuspidal subcategory of `D-mod_{1/2}(Bun_G)`, the full subcategory spanned by
the objects annihilated by all constant-term functors `CT_P`, `P` proper; its embedding is
`(cuspidalObjects CT).ι`.
See more: gaitsgory-outline-gl2, §8.4.1.
Catalogue: rt-def-cuspidal-automorphic-sheaf. -/
abbrev CuspidalSubcategory (CT : ∀ i, D ⥤ E i) : Type _ :=
  (cuspidalObjects CT).FullSubcategory

/-- The cuspidal objects of `D = D-mod_{1/2}(Bun_G)`: the right orthogonal
`(D-mod_{1/2}(Bun_G)_Eis)^⊥` of the Eisenstein subcategory, i.e. the objects `M` such that every
map `Eis_P(N) ⟶ M` vanishes, for every proper parabolic `P` and every `N ∈ D_P =
D-mod_{1/2}(Bun_M)`. For `ι` empty (`G` anisotropic, `D_Eis = 0`) every object is cuspidal.
See more: glc-iv-ambidexterity, §1.3.1, unnumbered, p. 10.
See more: glc-i-construction-functor, proof of Lemma 5.4.3.
See more: glc-iii-parabolic-induction, §17.1.3, unnumbered.
See more: gaitsgory-outline-gl2, §8.4.1.
See more: glc-v-multiplicity-one, §0.4.3, eq. (0.6).
Catalogue: rt-def-cuspidal-automorphic-category. -/
def eisensteinRightOrthogonal [Limits.HasZeroMorphisms D] (Eis : ∀ i, E i ⥤ D) :
    ObjectProperty D :=
  (⨆ i, (Eis i).essImage).rightOrthogonal

/-- The cuspidal automorphic category `D-mod_{1/2}(Bun_G)_cusp ⊂ D-mod_{1/2}(Bun_G)`, the full
subcategory on the right orthogonal of the Eisenstein subcategory; its embedding
`e : D-mod_{1/2}(Bun_G)_cusp ⥤ D-mod_{1/2}(Bun_G)` is `(eisensteinRightOrthogonal Eis).ι`.
See more: glc-iv-ambidexterity, §1.3.1, unnumbered, p. 10.
See more: glc-i-construction-functor, proof of Lemma 5.4.3.
See more: glc-iii-parabolic-induction, §17.1.3, unnumbered.
See more: gaitsgory-outline-gl2, §8.4.1.
See more: glc-v-multiplicity-one, §0.4.3, eq. (0.6).
Catalogue: rt-def-cuspidal-automorphic-category. -/
abbrev CuspidalAutomorphicCategory [Limits.HasZeroMorphisms D] (Eis : ∀ i, E i ⥤ D) : Type _ :=
  (eisensteinRightOrthogonal Eis).FullSubcategory

end CategoryTheory

namespace CategoryTheory.MonoidalCategory

variable {C C' C'' : Type*} [Category C] [MonoidalCategory C] [Category C'] [MonoidalCategory C']
  [Category C''] [MonoidalCategory C'']

/-- The pulled-back `μ₂`-gerbe `f^*(det^{1/2})`, the gerbe of square roots of `f^*det`, for the
pullback `f^* : C' ⥤ C` of line bundles and `det ∈ C'`. For `f = p̃^- : Bun~_{P⁻,Ran} → Bun_G` and
`det = det_{Bun_G}` this is `det_G^{1/2}`; for `f = q̃^- : Bun~_{P⁻,Ran} → Bun_M` and
`det = det_{Bun_M}` it is `det_M^{1/2}`.
See more: glc-iii-parabolic-induction, §9.1.3.
Catalogue: rt-def-three-2-gerbes-det-g-1-2-det-m-1-2-det-g-m-1-2-bun-p-ran. -/
abbrev PullbackHalfDet (f : C' ⥤ C) (det : C') : Type _ :=
  SquareRoot (f.obj det)

/-- The relative `μ₂`-gerbe `det_{G,M}^{1/2} := det_G^{1/2} ⊗ (det_M^{1/2})^{-1}` on
`Bun~_{P⁻,Ran}`: the gerbe of square roots of `p̃^*det_{Bun_G} ⊗ (q̃^*det_{Bun_M})^{-1}`, the
inverse of a line bundle being its (right) dual.
See more: glc-iii-parabolic-induction, §9.1.3.
Catalogue: rt-def-three-2-gerbes-det-g-1-2-det-m-1-2-det-g-m-1-2-bun-p-ran. -/
abbrev RelativeHalfDet (p : C' ⥤ C) (q : C'' ⥤ C) (detG : C') (detM : C'')
    [HasRightDual (q.obj detM)] : Type _ :=
  SquareRoot (p.obj detG ⊗ (q.obj detM)ᘁ)

end CategoryTheory.MonoidalCategory
