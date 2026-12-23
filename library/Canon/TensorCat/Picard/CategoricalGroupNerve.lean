/-
The classifying simplicial set of a categorical group.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.Lemmas.CategoricalGroup.Obstruction
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The classifying simplicial set of a categorical group

A categorical group `K` is a 2-groupoid with one object.  Its nerve has, in dimension `n`, the
pseudofunctors from the order `0 ≤ ⋯ ≤ n` to `K`.

* `FurtherTheory.FourthInvariant.Simplex K ι`: such a pseudofunctor on an order `ι`.
* `FurtherTheory.FourthInvariant.classifyingSSet K`: the simplicial set they form, a model of
  the classifying space `BK`.
* `FurtherTheory.FourthInvariant.Simplex.ofVertices F P`: the image under a monoidal functor
  `F : G ⟶ K` of the simplex of `BG` with vertices `P`.
-/

universe v u w

namespace FurtherTheory.FourthInvariant

open CategoryTheory MonoidalCategory IsCategoricalGroup

set_option linter.checkUnivs false in
/-- A simplex with vertices `ι` of the nerve of a categorical group `K`, seen as a 2-groupoid
with one object.  The strictly unital simplices form the Duskin nerve of this 2-groupoid, and the
Duskin nerve is a deformation retract of the nerve formed by all simplices
(`Published2.DuskinNerve.exists_deformationRetraction_duskinNerve`).

A simplex has an object on each edge and a morphism from the product of two consecutive edges to
the third edge of their triangle (an isomorphism, `K` being a groupoid), associative on each
tetrahedron.  The edge from a vertex to itself is the unit, by an isomorphism that carries its
degenerate triangle to the unitor.

See more: gepner-meier-equivariant-tmf p.7
See more: gjs-cyclic-extensions-fusion p.5
See more: egno-tensor-categories p.282
Convention: simplices are pseudofunctors, not required to be strictly unital; the unit isomorphism is kept as a property, being fixed by its equation; the first edge is the left factor. -/
structure Simplex (K : Type u) [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]
    (ι : Type) [Preorder ι] where
  /-- The object on an edge. -/
  edge (i j : ι) (h : i ≤ j) : K
  /-- The morphism on a triangle. -/
  triangle {i j l : ι} (p : i ≤ j) (q : j ≤ l) : edge i j p ⊗ edge j l q ⟶ edge i l (p.trans q)
  /-- The morphisms are associative on each tetrahedron. -/
  triangle_assoc {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    triangle p q ▷ edge l m r ≫ triangle (p.trans q) r =
      (α_ (edge i j p) (edge j l q) (edge l m r)).hom ≫
        edge i j p ◁ triangle q r ≫ triangle p (q.trans r)
  /-- An edge from a vertex to itself is the unit, compatibly with the unitor. -/
  exists_unit (i : ι) :
    ∃ U : edge i i le_rfl ≅ 𝟙_ K,
      triangle (le_refl i) (le_refl i) ≫ U.hom = (U.hom ⊗ₘ U.hom) ≫ (λ_ (𝟙_ K)).hom

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]

/-- A simplex pulled back along a monotone map of vertices. -/
def Simplex.pullback {ι κ : Type} [Preorder ι] [Preorder κ] (x : Simplex K κ) (f : ι →o κ) :
    Simplex K ι where
  edge i j p := x.edge (f i) (f j) (f.monotone p)
  triangle p q := x.triangle (f.monotone p) (f.monotone q)
  triangle_assoc p q r := x.triangle_assoc (f.monotone p) (f.monotone q) (f.monotone r)
  exists_unit i := x.exists_unit (f i)

variable (K) in
/-- The classifying simplicial set of a categorical group `K`, the nerve of the 2-groupoid with
one object that it is: its realisation is the classifying space `BK`.  The strictly unital
simplices form the Duskin nerve of this 2-groupoid, which is a deformation retract of it
(`Published2.DuskinNerve.exists_deformationRetraction_duskinNerve`).

See more: gepner-meier-equivariant-tmf p.7
See more: gjs-cyclic-extensions-fusion p.5
See more: egno-tensor-categories p.282
Convention: the model is the unnormalised nerve, whose `n`-simplices are the pseudofunctors from `0 ≤ ⋯ ≤ n`; faces and degeneracies are composition with the maps of vertices. -/
def classifyingSSet : SSet where
  obj n := Simplex K (Fin (n.unop.len + 1))
  map f := ↾fun x => x.pullback f.unop.toOrderHom

namespace Simplex

variable {G : Type w} [Group G] (F : MonoidalFunctor (Discrete G) K)
  {ι : Type} [Preorder ι]

/-- At an idempotent degree the tensorator is the unitor, through an isomorphism with the unit. -/
theorem exists_unit_compTo {e : G} (p : e * e = e) : ∃ U : F.obj ⟨e⟩ ≅ 𝟙_ K,
    compTo (functorFamily F) p ≫ U.hom = (U.hom ⊗ₘ U.hom) ≫ (λ_ (𝟙_ K)).hom := by
  obtain rfl : e = 1 := by simpa using p
  refine ⟨(unitIso (functorFamily F)).symm, ?_⟩
  rw [Iso.symm_hom,
    ← cancel_epi ((unitIso (functorFamily F)).hom ⊗ₘ (unitIso (functorFamily F)).hom),
    tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, id_tensorHom_id, Category.id_comp,
    tensorHom_def', Category.assoc, ← Category.assoc (_ ▷ _), unitIso_spec,
    leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The image under `F` of a family of group elements on the edges that multiply on triangles. -/
noncomputable def ofEdges (D : ι → ι → G) (hD : ∀ i j l, D i j * D j l = D i l) :
    Simplex K ι where
  edge i j _ := F.obj ⟨D i j⟩
  triangle {i j l} _ _ := compTo (functorFamily F) (hD i j l)
  triangle_assoc {i j l m} _ _ _ :=
    (compTo_assoc _ (discrepancy_functorFamily F) (hD i j l) (hD j l m) (hD i l m) (hD i j m)).symm
  exists_unit i := exists_unit_compTo F (hD i i i)

/-- The image under `F` of the simplex of `BG` with vertices `P`: on the edge from `i` to `j` it
has the value of `F` at `(P i)⁻¹ P j`. -/
noncomputable def ofVertices (P : ι → G) : Simplex K ι :=
  ofEdges F (fun i j => (P i)⁻¹ * P j) fun i j l => by group

end Simplex

end FurtherTheory.FourthInvariant
