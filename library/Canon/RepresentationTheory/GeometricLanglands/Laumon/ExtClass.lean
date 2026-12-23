import Canon.ClassicalLanglands.Curve.Evaluation
import Canon.LanglandsStatement.ExtensionCharacter
import Canon.RepresentationTheory.GeometricLanglands.Laumon

/-!
# The morphism from Laumon's stack to the affine line

Let `C` be a smooth projective curve over a field `k`, with canonical bundle `Ω`.  The extensions of
`Ω^b` by `Ω^{b+1}` are classified by `H¹(C, Ω)`, and the trace map identifies this space with `k`.
So a bundle with a flag whose graded pieces are `Ω^{n-1}, …, Ω, O` has `n - 1` numbers, the classes
of the successive extensions, and their sum is the value of the morphism `β : Q̃ → G_a`.  The same
holds for families over an affine scheme `T`, with functions on `T` instead of numbers.

The trace map is fixed by its values on logarithmic forms.  A form on the intersection of the
complement of a closed point `x` with a neighbourhood of `x` has a class in `H¹(C, Ω)`.  If `t` is a
coordinate at `x`, the trace of the class of `dt / t` is the degree of `x`.

## Main definitions

* `ComplementaryLemmas.HasExtClass`: the condition on the class of an extension.
* `AlgebraicGeometry.Laumon.extClass`: the function that assigns to every extension its class.
* `AlgebraicGeometry.Laumon.LaumonQ.beta`: the morphism `β`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon
open AlgebraicGeometry.Scheme.Modules (localHoms pullbackSec sectionRes tensorPower tmul)

namespace ComplementaryLemmas

/-- `s` is a section of `π : E → M` over the open `U`: a map `M|_U → E|_U` with `π s = 1`. -/
def IsSectionOver {Y : Scheme.{u}} {E M : Y.Modules} (π : E ⟶ M) {U : Y.Opens}
    (s : localHoms M E U) : Prop :=
  ∀ V m, π.app V.1 (s.1 V m) = m

variable {k : Type u} [Field k] (C T : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve C.hom]

/-- The power `Ω^i` of the canonical bundle `Ω` of the curve `C`. -/
abbrev canonicalPower (i : ℕ) : C.left.Modules := tensorPower (Scheme.canonicalBundle C.hom) i

variable {C T}

/-- The product of a section of `Ω^b` with a form, a section of `Ω^{b+1}`. -/
def formMul {a b : ℕ} (h : a = b + 1) {W : C.left.Opens} (m : Γ(canonicalPower C b, W))
    (c : Γ(Scheme.canonicalBundle C.hom, W)) : Γ(canonicalPower C a, W) :=
  match a, h with
  | _, rfl => tmul m c

/-- The extension `0 → Ω^{b+1} ⊠ O_T → E → Ω^b ⊠ O_T → 0` on `C × T` has the class `r ∈ Γ(T, O)`:
there are a closed point `x` of `C`, a section `s` of `π : E → Ω^b ⊠ O_T` over the complement of `x`
and a section `s'` near `x` such that `deg (x) (s - s')` is the multiplication by `r dt / t`, where
`t` is a coordinate at `x`.

So `H¹(C, Ω)` is identified with `k` by the trace map, for which the class of `dt / t` has the value
`deg (x)`. The class of an extension is that of the section away from the point minus the section
near it. The degree of `x` has to be invertible in `k`; over a finite field and over an
algebraically closed one there are such points.
See more: fgkv-geometric-whittaker, §3.4, unnumbered (p. 12).
Catalogue: rt-con-morphism-q-g-f-q. -/
def HasExtClass {a b : ℕ} (h : a = b + 1) {E : (family C.hom T).Modules}
    (ι : family.const C.hom T (canonicalPower C a) ⟶ E)
    (π : E ⟶ family.const C.hom T (canonicalPower C b)) (r : Γ(T.left, ⊤)) : Prop :=
  let g := pullback.fst C.hom T.hom
  ∃ (x : C.left) (U V : C.left.Opens) (c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V))
    (s : localHoms _ E (g ⁻¹ᵁ U)) (s' : localHoms _ E (g ⁻¹ᵁ V)),
    LanglandsStatement.IsLogDifferential x U V c ∧ (C.hom.residueDegree x : k) ≠ 0 ∧
      IsSectionOver π s ∧ IsSectionOver π s' ∧
      ∀ (W : C.left.Opens) (hU : W ≤ U) (hV : W ≤ V) (m : Γ(canonicalPower C b, W)),
        C.hom.residueDegree x • (s.1 ⟨g ⁻¹ᵁ W, g.preimage_mono hU⟩ (pullbackSec g _ W m) -
            s'.1 ⟨g ⁻¹ᵁ W, g.preimage_mono hV⟩ (pullbackSec g _ W m)) =
          (pullback.snd C.hom T.hom).appLE ⊤ (g ⁻¹ᵁ W) le_top r •
            ι.app (g ⁻¹ᵁ W) (pullbackSec g _ W (formMul h m (sectionRes _ (le_inf hU hV) c)))

end ComplementaryLemmas

namespace AlgebraicGeometry.Laumon

open ComplementaryLemmas

variable {k : Type u} [Field k] {C T : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom]

open Classical in
/-- The class in `Γ(T, O)` of the extension `0 → Ω^{b+1} ⊠ O_T → E → Ω^b ⊠ O_T → 0` for an affine
`T` over `k` (`HasExtClass`), zero if there is none. If `C` is geometrically connected, as in the
source, and has a closed point of degree invertible in `k`, every extension has exactly one class.
See more: fgkv-geometric-whittaker, §3.4, unnumbered (p. 12).
Catalogue: rt-con-morphism-q-g-f-q. -/
def extClass [IsAffine T.left] {a b : ℕ} (h : a = b + 1) {E : (family C.hom T).Modules}
    (ι : family.const C.hom T (canonicalPower C a) ⟶ E)
    (π : E ⟶ family.const C.hom T (canonicalPower C b)) : Γ(T.left, ⊤) :=
  if hr : ∃ r, HasExtClass h ι π r then hr.choose else 0

variable [IsAffine T.left] {n : ℕ}

/-- The sum of the classes of the `n - 1` successive extensions of an `Ω`-flag.
See more: fgkv-geometric-whittaker, §3.4, unnumbered (p. 12).
Catalogue: rt-con-morphism-q-g-f-q. -/
def OmegaFlag.sumClasses (F : OmegaFlag C.hom T (canonicalPower C) n) : Γ(T.left, ⊤) :=
  ∑ j : Fin (n - 1),
    let e := F.succExtension j (by have := j.isLt; omega)
    extClass (by have := j.isLt; omega) e.1 e.2

/-- `β : Q̃ → G_a` on affine `T`, the sum of the classes of the `n - 1` successive extensions of
the flag (a morphism to `G_a` is determined by its values on affine test schemes).
See more: fgkv-geometric-whittaker, §3.4, unnumbered (p. 12).
Catalogue: rt-con-morphism-q-g-f-q. -/
def LaumonQ.beta (q : LaumonQ C.hom T (canonicalPower C) n) : Γ(T.left, ⊤) :=
  q.flag.sumClasses

end AlgebraicGeometry.Laumon

end
