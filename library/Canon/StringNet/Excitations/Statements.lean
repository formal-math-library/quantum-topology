import Canon.StringNet.ExtendedClosedSpace
import Canon.StringNet.ExtendedTuraevViroSpace
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.SphericalFusion
import Canon.TensorCat.TubeCategory
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Excitations of the Levin–Wen model and the extended Turaev–Viro space

For a spherical fusion category `C` over an algebraically closed field `k` of characteristic
zero, the excitations of the Levin–Wen model are described by the boundary values of string
nets on a circle: the category of coloured points on the circle, with the string nets on the
annulus as morphisms. The theorem of this file says that the completion of this category under
finite sums and idempotents is the Drinfeld centre of `C`, and that the string-net space of a
surface with boundary values in the centre is the Turaev–Viro space of the surface with the
dual boundary labels.

* `StringNet.nonempty_karoubi_mat_tubeCat_equivalence_and_extendedClosedSpace_linearEquiv`:
  Theorems 6.4 and 7.3 of Kirillov.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

/-- **Excitations of the Levin–Wen model and the extended Turaev–Viro space** (Kirillov,
Theorems 6.4 and 7.3). Let `k` be an algebraically closed field of characteristic zero and `C`
a spherical fusion category over `k`, with a square root `r i` of the dimension of every simple
object `i`. Let `M` be a combinatorial map, a cell decomposition of a closed oriented surface,
with an orientation `o` of its edges and a first side `base f` of every face `f`, and let the
faces `f` with `Y f = some X` be discs around the punctures, each with an object `X` of the
Drinfeld centre of `C`, the marked points of distinct discs being distinct vertices (the faces
may otherwise be any faces of the decomposition). Then:

1. the category of coloured points on the circle and string nets on the annulus, completed
   under finite sums and idempotents, is equivalent to the Drinfeld centre of `C`, and the
   equivalence gives a bijection between the isomorphism classes of simple objects of the two
   categories;
2. the string-net space of the surface without the discs, with the boundary value `X` on the
   circle around each disc, is isomorphic to the Turaev–Viro space of the extended surface
   whose discs are labelled by the duals `X*`.

The string-net space of the second part is taken in Kirillov's alternative definition (7.4): the
discs are glued back, and a string net has a strand coloured by `X` from the marked point of the
disc. That this is the space of his definition (7.3), by graphs on the surface with holes, is
Theorem 7.2 of the source, proved in `RefinedNotions.StringNet.exists_equivalence_boundarySpace_equiv`
for all parametrised boundary circles inside the discs. On the surface with holes itself the second
part is `RefinedNotions.StringNet.exists_equivalence_boundarySpace_equiv_turaevViroSpace`.

Catalogue: qt-thm-newst-091
Convention: the deleted discs are faces of the decomposition, their marked points distinct vertices: where the first side of each face starts; the string-net space with boundary values is Kirillov's alternative definition (7.4), on the surface with the discs glued back; no disc is Theorem 5.1.
First proved or stated (we believe): Kirillov (2011), String-net model of Turaev-Viro invariants; Müger (2003), From subfactors to categories and topology II [tube algebra, after Ocneanu and Izumi]. -/
theorem nonempty_karoubi_mat_tubeCat_equivalence_and_extendedClosedSpace_linearEquiv
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSphericalFusion k C]
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (o : {o : D → Bool // ∀ x, o (M.flip x) = !o x})
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (DrinfeldCenter C))
    (hY : ∀ f g, (Y f).isSome → (Y g).isSome → M.vert (base.1 f) = M.vert (base.1 g) → f = g) :
    (∃ e : Idempotents.Karoubi (Mat_ (TubeCat k C)) ≌ DrinfeldCenter C,
      ∃ b : SimpleClass (Idempotents.Karoubi (Mat_ (TubeCat k C))) ≃
          SimpleClass (DrinfeldCenter C),
        ∀ a, Nonempty (e.functor.obj a.out ≅ (b a).out)) ∧
    Nonempty (extendedClosedSpace k C M o base Y ≃ₗ[k]
      extendedTuraevViroSpace k M o base (fun f => (Y f).map fun X => (Xᘁ : DrinfeldCenter C))
        r) :=
  sorry

end StringNet
