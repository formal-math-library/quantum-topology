import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.RepresentationTheory.Rep.Basic

universe v u

open CategoryTheory Limits

namespace CategoryTheory

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A finite decreasing `ℤ`-indexed filtration of an object `X` of an abelian category: a
family of subobjects `F^p X` with `F^{p+1} X ⊆ F^p X`, together with integers `lo`, `hi` such that
`F^lo X = X` and `F^hi X = 0`.
See more: Deligne, La conjecture de Weil II, (0.10), p. 145.
Catalogue: rt-def-finite-filtration. -/
structure FiniteFiltration (X : C) where
  /-- The step `F^p X`. -/
  step : ℤ → Subobject X
  /-- The filtration is decreasing: `p ≤ q → F^q X ⊆ F^p X`. -/
  antitone : Antitone step
  /-- An index `n` with `F^n X = X`. -/
  lo : ℤ
  /-- An index `m` with `F^m X = 0`. -/
  hi : ℤ
  /-- `F^lo X = X`. -/
  step_lo : step lo = ⊤
  /-- `F^hi X = 0`. -/
  step_hi : step hi = ⊥

namespace FiniteFiltration

variable {X : C} (F : FiniteFiltration X)

/-- The graded piece `Gr^p X = F^p X / F^{p+1} X`: the cokernel of the inclusion
`F^{p+1} X → F^p X`.
See more: Deligne, La conjecture de Weil II, (0.10), p. 145.
Catalogue: rt-def-finite-filtration. -/
noncomputable def gr (p : ℤ) : C :=
  cokernel (Subobject.ofLE (F.step (p + 1)) (F.step p) (F.antitone (by omega)))

/-- A finite filtration is a Jordan–Hölder filtration (Jordan–Hölder sequence) if every graded
piece `Gr^p` is irreducible (a simple object) or zero.
See more: Deligne, La conjecture de Weil II, (1.1.6), p. 150.
Catalogue: rt-def-jordan-h-lder-filtration. -/
def IsJordanHolder : Prop :=
  ∀ p : ℤ, Simple (F.gr p) ∨ IsZero (F.gr p)

/-- The associated graded `gr(X) = ⨁_{lo ≤ p < hi} Gr^p X` of a finite filtration; for a
Jordan–Hölder filtration it is the direct sum of the successive quotients.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, p. 90, prose (⸢Jordan equivalence⸣).
Catalogue: rt-con-associated-graded-jordan-h-lder-filtration. -/
noncomputable def assocGraded : C :=
  ⨁ fun p : Finset.Ico F.lo F.hi => F.gr p

end FiniteFiltration

/-- `Y` is a (Jordan–Hölder) constituent of `X`: `Y` is isomorphic to a nonzero graded piece
`Gr^p X` of some Jordan–Hölder filtration of `X`.
See more: Deligne, La conjecture de Weil II, (1.1.6), p. 150.
Catalogue: rt-def-jordan-h-lder-constituents-semisimplification. -/
def IsJordanHolderConstituent (X Y : C) : Prop :=
  ∃ F : FiniteFiltration X, F.IsJordanHolder ∧
    ∃ p : ℤ, ¬ IsZero (F.gr p) ∧ Nonempty (F.gr p ≅ Y)

/-- `S` is a semisimplification of `X`: `S` is isomorphic to the associated graded object, built
from the graded pieces (the constituents, with multiplicity), of some Jordan–Hölder filtration
of `X`.
See more: Deligne, La conjecture de Weil II, (1.1.6), p. 150.
Catalogue: rt-def-jordan-h-lder-constituents-semisimplification. -/
def IsSemisimplification (X S : C) : Prop :=
  ∃ F : FiniteFiltration X, F.IsJordanHolder ∧ Nonempty (F.assocGraded ≅ S)

/-- `X` and `Y` are Jordan equivalent: they have a common semisimplification.
See more: Simpson, Higgs bundles and local systems, p. 20, prose.
Catalogue: rt-def-semisimplified-cohomology-class. -/
def JordanEquivalent (X Y : C) : Prop :=
  ∃ S : C, IsSemisimplification X S ∧ IsSemisimplification Y S

/-- An object `X` is compact (in the sense of Frenkel–Gaitsgory) if
`Hom(X, -)` commutes with direct sums: the additive Hom functor `C ⥤ AddCommGrp` preserves
coproducts indexed by any `J : Type v`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§19.3, p. 114, prose.
Catalogue: rt-def-condition-category-generation-compact-subobjects. -/
def IsDirectSumCompact (X : C) : Prop :=
  ∀ J : Type v, PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (Opposite.op X))

/-- The diagram of compact subobjects of `X`: the poset of subobjects `P ⊆ X` whose underlying
object is compact (`IsDirectSumCompact`: `Hom(P, -)` commutes with direct sums), sent to their
underlying objects.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§19.3, prose.
Catalogue: rt-def-condition-category-generation-compact-subobjects. -/
noncomputable def compactSubobjectsDiagram (X : C) :
    {P : Subobject X // IsDirectSumCompact (P : C)} ⥤ C :=
  (Subtype.mono_coe _).functor ⋙ Subobject.underlying

/-- The cocone of inclusions `P ↪ X` over the compact subobjects of `X` (`Hom(P, -)` commutes with
direct sums).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§19.3, prose.
Catalogue: rt-def-condition-category-generation-compact-subobjects. -/
noncomputable def compactSubobjectsCocone (X : C) : Cocone (compactSubobjectsDiagram X) where
  pt := X
  ι :=
    { app := fun P => P.1.arrow
      naturality := fun P Q _ =>
        (Subobject.underlying_arrow (C := C) (X := X) (Y := P.1) (Z := Q.1) _).trans
          (Category.comp_id _).symm }

/-- Condition (*) on `C`: every object is the inductive limit of its compact subobjects (those `P`
with `Hom(P, -)` commuting with direct sums), i.e. the cocone of inclusions of compact subobjects
of `X` is a colimit cocone, for every `X`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§19.3, prose.
Catalogue: rt-def-condition-category-generation-compact-subobjects. -/
def IsGeneratedByCompactSubobjects (C : Type u) [Category.{v} C] [Abelian C] : Prop :=
  ∀ X : C, Nonempty (IsColimit (compactSubobjectsCocone X))

end CategoryTheory

namespace Representation

universe w u' v'

variable {k : Type u'} {G : Type v'} [Field k] [Group G]

/-- The representation `σ` is a semisimplification of `ρ`: as objects of `Rep k G`, `σ` is
isomorphic to the associated graded object built from the irreducible subquotients of a
composition (Jordan–Hölder) series of `ρ`, each with its multiplicity. The field `k`, the group
`G` and the carriers `V`, `W` lie in independent universes, as in Mathlib's `Rep.{w} k G`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, p. 47, prose (Introduction).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §6, p. 11, prose ("The Betti moduli spaces").
Catalogue: rt-def-semisimplification. -/
def IsSemisimplification {V W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (ρ : Representation k G V) (σ : Representation k G W) : Prop :=
  CategoryTheory.IsSemisimplification (Rep.of ρ) (Rep.of σ)

variable (k G) in
/-- Semisimplified cohomology classes of rank `n`: representations `ρ : Γ → GL_n(k)` (on `kⁿ`)
up to the equivalence relation generated by having a common semisimplification (Jordan
equivalence), i.e. up to equivalence of their irreducible subquotients. The field `k` and the
group `Γ` lie in independent universes.
See more: Simpson, Higgs bundles and local systems, p. 20, prose.
Catalogue: rt-def-semisimplified-cohomology-class. -/
def SemisimplifiedCohomologyClass (n : ℕ) : Type (max u' v') :=
  Quot fun ρ σ : Representation k G (Fin n → k) =>
    CategoryTheory.JordanEquivalent (Rep.of ρ) (Rep.of σ)

end Representation
