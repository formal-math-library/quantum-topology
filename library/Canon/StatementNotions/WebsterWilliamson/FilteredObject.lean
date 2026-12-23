import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationLimit
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationPages

/-!
# The spectral sequence of a filtered complex

A filtration of a complex gives a spectral sequence from the hypercohomology of the graded pieces to
that of the complex.

## Main definitions

* `WebsterWilliamson.filtrationSpectralSequence W hW H`: the spectral sequence of a finite
  filtration `W` for a homological functor `H`. It converges.
* `Supplements.WebsterWilliamson.chromatographicComplex W`: the complex of the shifted graded
  pieces. Its cohomology gives the first page.
-/

open CategoryTheory Limits

noncomputable section

variable {C A : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A] [Abelian A]

namespace Supplements.WebsterWilliamson

open _root_.WebsterWilliamson.SpectralObject

/-- The chromatographic complex of a filtration `W`: the graded piece `W (-p) / W (-p - 1)`, shifted
by `p`, stands in the degree `p`, and the differentials are the boundary maps between neighbouring
graded pieces. The source takes a weight filtration of a mixed sheaf for `W`, so that the graded
pieces are pure. Here `W` is any filtration.

See more: webster-williamson-geometric-construction-colored p.12
See more: webster-williamson-geometric-construction-colored p.13
Convention: a filtration of an object of a triangulated category is given by all quotients `W j / W i` of its steps, with functorial distinguished triangles. -/
def chromatographicComplex (W : Triangulated.SpectralObject C EInt) : CochainComplex C ℤ :=
  gradedComplex W (a := fun p ↦ ((-p : ℤ) : EInt)) antitone_coe_neg

end Supplements.WebsterWilliamson

namespace WebsterWilliamson

open Supplements.WebsterWilliamson SpectralObject

/-- The spectral sequence of a finitely filtered object of a triangulated category, such as a
derived category, for a homological functor `H`. With `H ^ n K = H (K[n])`, it has
`E₁ ^ (p, q) = H ^ (p + q) (W (-p) / W (-p - 1))`, and converges to the values of `H ^ (p + q)` on
the whole object. The differentials of the row `q` of the first page are the values of `H ^ q` on
those of the chromatographic complex. In the source, the functors `H ^ n` are the right derived
functors of a left exact functor.

See more: webster-williamson-geometric-construction-colored p.12
Convention: a filtration of an object of a triangulated category is given by all quotients `W j / W i` of its steps, with functorial distinguished triangles. -/
def filtrationSpectralSequence (W : Triangulated.SpectralObject C EInt)
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) (H : C ⥤ A) [H.IsHomological] :
    {E : CohomologicalSpectralSequence A 1 //
      (∀ q, ∃ e : ∀ p, (E.page 1).X (p, q) ≅ H.obj (((chromatographicComplex W).X p)⟦q⟧), ∀ p,
        (e p).hom ≫ (shiftFunctor C q ⋙ H).map ((chromatographicComplex W).d p (p + 1)) =
          (E.page 1).d (p, q) (p + 1, q) ≫ (e (p + 1)).hom) ∧
      ConvergesTo E fun n ↦ H.obj ((W.quotient (bot_le : ⊥ ≤ ⊤))⟦n⟧)} :=
  letI := Functor.ShiftSequence.tautological H ℤ
  ⟨(W.mapHomologicalFunctor H).spectralSequence Abelian.SpectralObject.coreE₁,
    fun q ↦ ⟨fun p ↦ firstPageIso W H p q, fun _ ↦ firstPageIso_comm W H rfl q⟩,
    convergesTo_mapHomologicalFunctor W H hW⟩

end WebsterWilliamson
