import Canon.AlgebraicGeometry.Group.Linear.Torus
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.NumberTheory.LocalField.Basic

universe u

open CategoryTheory TensorProduct

noncomputable section

/-- The standing hypotheses on the base field of the fundamental lemma: `F` is a `p`-adic field, a
finite extension of `ℚ_p` or a field `𝔽_q((t))` of Laurent series over a finite field, i.e. a
nonarchimedean local field, and `char F ≠ 2`. The residue field `𝔽_q` is `𝓀[F]`, `F̄` is an
algebraic closure `IsAlgClosure F F̄` and `F^un ⊆ F̄` is
`IntermediateField.maxUnramified 𝒪[F] F F̄`.
See more: clay-harmonic-analysis-trace-formula, §1, Notation.
Catalogue: nt-not-standing-notation-for-p-adic-fields-in-the-fundamental-lemma. -/
structure IsFundamentalLemmaField (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] :
    Prop where
  /-- `F` is a `p`-adic field: a nonarchimedean local field. -/
  isNonarchimedeanLocalField : IsNonarchimedeanLocalField F
  /-- The standing assumption `char F ≠ 2`. -/
  ringChar_ne_two : ringChar F ≠ 2

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The closed subgroup `H` of the affine group `G` over the field `K` is **spherical**: over the
algebraic closure `K̄` of `K`, every irreducible finite-dimensional algebraic representation `V` of
`G` has at most a line of linear forms fixed by `H`.

An algebraic representation over `K̄` is a family of actions of `G(R)` on `R ⊗ V`, natural in the
`K̄`-algebra `R`.  It is irreducible when `V` is not zero and `0` and `V` are the only subspaces `W`
of `V` for which every `g` in `G(R)` takes `W` into `R ⊗ W`.  A linear form `l` on `V` is fixed by
`H` when `l (h v) = l v` in `R` for all `h` in `H(R)` and `v` in `V`.

The representations are taken over `K̄`, not over `K`.  The circle group over `ℝ` acts irreducibly
on the real plane, all of whose linear forms are fixed by the trivial subgroup; over `ℂ` the plane
is the sum of two lines, and the trivial subgroup is spherical.

In the source `G` and `H` are connected reductive groups over a number field; there the condition
says that a Borel subgroup of `G` over `K̄` has an open orbit on `G/H`.

See more: getz-hahn, Definition 14.1.
Convention: stated for every closed subgroup of an affine group over a field; outside the source's case it is the condition on linear forms alone, and says nothing of open orbits.
Catalogue: nt-def-spherical-subgroup. -/
def ClosedSubgroup.IsSpherical (H : ClosedSubgroup G) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module (AlgebraicClosure K) V]
    [FiniteDimensional (AlgebraicClosure K) V]
    (ρ : Representation (CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K) ⋙ G) V),
    (Nontrivial V ∧ ∀ W : Submodule (AlgebraicClosure K) V,
      (∀ (R : CommAlgCat.{u} (AlgebraicClosure K))
        (g : G.obj ((CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K)).obj R)) (w : W),
        ((ρ.app R).hom g).val (1 ⊗ₜ (w : V)) ∈ LinearMap.range (W.subtype.baseChange R)) →
      W = ⊥ ∨ W = ⊤) →
    Module.rank (AlgebraicClosure K) (Submodule.span (AlgebraicClosure K)
      {l : Module.Dual (AlgebraicClosure K) V | ∀ (R : CommAlgCat.{u} (AlgebraicClosure K))
        (h : H.group.obj ((CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K)).obj R))
        (v : V), l.baseChange R (((ρ.app R).hom ((H.ι.app _).hom h)).val (1 ⊗ₜ v)) =
          algebraMap (AlgebraicClosure K) R (l v)}) ≤ 1

end AlgebraicGeometry.AffineGroupScheme
