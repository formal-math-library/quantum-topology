/-
Presentations of the 3-category of finite tensor categories that are strict at the unit.
-/
import Canon.TensorCat.TC.Presentation

/-!
# Presentations that are strict at the unit

A presentation of a functor `A` from Segal's category `Γ` as the symmetric monoidal 3-category of
finite tensor categories (`TensorCat.TCPresentation`) labels cells up to equivalence, and in
every one `Vect` labels a unit object whose identities are, up to equivalence, the labels of the
identities of `Vect`. The presentation is strict at an object `e` of `A⟨0⟩` when these three
labels are chosen within their classes to be the image of `e` and its first two identities, with
equality. The 3-morphisms from the identity 2-morphism of `Vect` to itself are then the 3-fold
loops of `A⟨1⟩` at the image of `e`, which is how an endomorphism of the unit is read as a
scalar.

## Main definitions

* `TensorCat.TCPresentation.IsStrictAtUnit P e`: the presentation `P` is strict at the unit
  point `e`, an object of `A⟨0⟩`.
-/

namespace TensorCat

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

universe w

variable {k : Type w} [Field k]

/-- The object `x` of `A⟨1⟩`, the arrow `f` from `x` to itself and the arrow `g` from `f` to
itself are, as equalities, the unit at the object `e` of `A⟨0⟩` and its first two identities:
`x` is the image of `e`, `f` is the identity arrow of `x` and `g` that of `f`. -/
def TCPresentation.IsStrictAtUnit.IsUnitCells (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3)
    (e : (A.obj (0 : ℕ)).Obj) (x : (A.obj (1 : ℕ)).Obj) (f : (oneHom (A.obj (1 : ℕ)) x x).Obj)
    (g : (twoHom (A.obj (1 : ℕ)) f f).Obj) : Prop :=
  x = gammaBase A e (1 : ℕ) ∧ f = (A.obj (1 : ℕ)).idHom x ∧
    g = (oneHom (A.obj (1 : ℕ)) x x).idHom f

/-- The presentation `P` of `A` as the symmetric monoidal 3-category of finite tensor
categories over `k` is strict at the unit point `e`, an object of the unit part `A⟨0⟩`: the
object that `P` assigns to `Vect`, the category of finite-dimensional vector spaces, is the
image of `e` in `A⟨1⟩`; the 1-morphism that `P` assigns to `Vect` as a bimodule category over
itself is the identity arrow of that object; and the 2-morphism that `P` assigns to the identity
functor of this bimodule category is the identity arrow of that arrow. All three are equalities,
and they say that the unit of `A` is `Vect`, with its identities, so that endomorphisms of the
unit are scalars. Each of the three is an equivalence in every presentation, so strictness is a
choice of three labels within their classes; and a presentation is strict at one point `e` at
most, as the unit part is a retract of `A⟨1⟩`.

See more: ben-zvi-sakellaridis-venkatesh-relative p.415
See more: dsps-dualizable-tensor-categories p.9
See more: dsps-dualizable-tensor-categories p.42
Convention: the sources choose no model of TC and read iterated endomorphisms of the unit as scalars, the unit being Vect; here a model is a presentation, strict at `e` if unit and identities are labelled on the nose, by equalities, not equivalences, a normal form of labels; such `e` is unique. -/
def TCPresentation.IsStrictAtUnit [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (P : TCPresentation k A)
    (e : (A.obj (0 : ℕ)).Obj) : Prop :=
  IsStrictAtUnit.IsUnitCells A e (P.obj (FinTensorCat.vect k))
    (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
    (P.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))

end TensorCat
