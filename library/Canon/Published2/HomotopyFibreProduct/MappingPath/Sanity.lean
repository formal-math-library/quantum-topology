/-
Tests for `Canon.Published2.HomotopyFibreProduct.MappingPath`.
-/
import Canon.Published2.HomotopyFibreProduct.MappingPath
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.MonoidNerve
import Canon.Lemmas.Links2.HomotopyFibreProduct.InvertiblePaths
import Canon.Lemmas.Links2.HomotopyFibreProduct.Vertex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for mapping path spaces and homotopy fibres

* For a functor `F` the mapping path space of the map of nerves has as points the objects `c` with
  an arrow from `F c`, and its homotopy fibre over `d` the objects `c` with an arrow from `F c` to
  `d`.  For a group, as a category with one object, the homotopy fibre of the object is the group:
  the loops.
* The mapping path space of the vertex `0` of the interval has two points, that of the vertex `1`
  has one: paths start at the image.
* Mapping path spaces and homotopy fibres of maps of Segal spaces are Segal spaces.
* For a map into a Kan complex it is the mapping path object `Export.mappingPathSpace`, whose paths
  are the invertible ones.
-/

namespace Published2.MappingPathSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat HomotopyFibreProduct HomotopyFibreProductLemmas

variable {J : Type*} [Category J]

/-! ### Points -/

/-- For a functor `F : C ⥤ D` the points of the mapping path space of the map of nerves are the
objects `c` of `C` with an arrow of `D` that starts at `F c`. -/
theorem nonempty_mappingPathSpace_nerve_equiv {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (j : J) :
    Nonempty (((mappingPathSpace ((Functor.const J).map (nerveMap F))).obj j) _⦋0⦌ ≃
      Σ (c : C) (d : D), F.obj c ⟶ d) :=
  ⟨(vertexEquiv (nerveMap F) (𝟙 (nerve D))).trans
    (Equiv.sigmaCongr nerveEquiv fun _ => Equiv.sigmaCongr nerveEquiv fun _ => nerve.homEquiv)⟩

/-- For a functor `F : C ⥤ D` the points of the homotopy fibre of the map of nerves over an object
`d` of `D` are the objects `c` of `C` with an arrow from `F c` to `d`. -/
theorem nonempty_homotopyFibre_nerve_equiv {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (d : D) (j : J) :
    Nonempty (((homotopyFibre ((Functor.const J).map (nerveMap F))
      ((Functor.const J).map (SSet.const (nerveEquiv.symm d)))).obj j) _⦋0⦌ ≃
        Σ c : C, F.obj c ⟶ d) := by
  let _ : Unique (((Functor.const J).obj (Δ[0] : SSet.{u})).obj j _⦋0⦌) :=
    (SSet.stdSimplex.obj₀Equiv (n := 0)).trans (Equiv.refl (Fin 1)) |>.unique
  have h (c : C) (z : ComposableArrows D 0) (hz : z = nerveEquiv.symm d) :
      (F.obj c ⟶ nerveEquiv z) = (F.obj c ⟶ d) := by
    rw [hz, Equiv.apply_symm_apply]
  exact ⟨(vertexEquiv (nerveMap F) (SSet.const (nerveEquiv.symm d))).trans
    (Equiv.sigmaCongr nerveEquiv fun c => (Equiv.uniqueSigma _).trans (nerve.homEquiv.trans
      (Equiv.cast (h _ _ (const_app_vertex (K := Δ[0]) (Z := nerve D) (nerveEquiv.symm d) _)))))⟩

/-- The paths of the mapping path space start at the image of the point: in the interval two paths
start at the vertex `0` and one starts at the vertex `1`. -/
theorem card_mappingPathSpace_vertex (j : J) :
    Nat.card (((mappingPathSpace ((Functor.const J).map
        (nerveMap ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2))))).obj j) _⦋0⦌) = 2 ∧
      Nat.card (((mappingPathSpace ((Functor.const J).map
        (nerveMap ((Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2))))).obj j) _⦋0⦌) = 1 := by
  obtain ⟨e⟩ := nonempty_mappingPathSpace_nerve_equiv
    ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)) j
  obtain ⟨e'⟩ := nonempty_mappingPathSpace_nerve_equiv
    ((Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2)) j
  have h (i : Fin 2) : (Σ (c : Discrete PUnit.{1}) (d : Fin 2),
      ((Functor.const (Discrete PUnit.{1})).obj i).obj c ⟶ d) ≃ {d : Fin 2 // i ≤ d} :=
    { toFun := fun t => ⟨t.2.1, leOfHom t.2.2⟩
      invFun := fun d => ⟨⟨⟨⟩⟩, d.1, homOfLE d.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (e.trans (h 0)), Nat.card_congr (e'.trans (h 1)), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  decide

/-- The homotopy fibre of a point of a space over this point consists of the loops: for a group `G`,
as a category with one object, it has the elements of `G` as points. -/
theorem nonempty_homotopyFibre_group_equiv (G : Type) [Group G] (j : J) :
    Nonempty (((homotopyFibre ((Functor.const J).map
        (nerveMap ((Functor.const (Discrete PUnit.{1})).obj (SingleObj.star G))))
      ((Functor.const J).map (SSet.const (nerveEquiv.symm (SingleObj.star G))))).obj j) _⦋0⦌ ≃ G) := by
  obtain ⟨e⟩ := nonempty_homotopyFibre_nerve_equiv
    ((Functor.const (Discrete PUnit.{1})).obj (SingleObj.star G)) (SingleObj.star G) j
  exact ⟨e.trans
    { toFun := fun t => t.2
      invFun := fun g => ⟨⟨⟨⟩⟩, g⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩

/-! ### Segal spaces -/

/-- The mapping path space of a map of Segal spaces is a Segal space. -/
theorem isSegalSpace_mappingPathSpace {X Z : SimplicialObject SSet.{u}} (f : X ⟶ Z)
    (hX : IsSegalSpace X) (hZ : IsSegalSpace Z) : IsSegalSpace (mappingPathSpace f) :=
  isSegalSpace_hoPullbackFunctor f (𝟙 Z) hX hZ hZ

/-- The homotopy fibre of a map of n-fold Segal spaces over an object, given by its degenerate
images in all levels, is an n-fold Segal space. -/
theorem isNFoldSegal_homotopyFibre {n : ℕ} {X Z : NUpleSimplicialSpace.{u} n} (f : X ⟶ Z)
    (z : (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶ Z) (hX : IsNFoldSegal X)
    (hZ : IsNFoldSegal Z) : IsNFoldSegal (homotopyFibre f z) :=
  have := kanComplex_stdSimplex_zero.{u}
  isNFoldSegal_hoPullbackFunctor f z hX hZ (isNFoldSegal_const n Δ[0])

/-! ### Relation to the mapping path object of a map of simplicial sets -/

/-- Where the target is a Kan complex, the mapping path space is the mapping path object of the
library, whose points are the pairs of a point and an invertible path that starts at its image. -/
theorem nonempty_iso_mappingPathSpace_obj {X Z : J ⥤ SSet.{u}} (f : X ⟶ Z) (j : J)
    [SSet.KanComplex (Z.obj j)] :
    Nonempty ((mappingPathSpace f).obj j ≅ Export.mappingPathSpace (f.app j)) :=
  nonempty_iso_mappingPathSpace (f.app j)

end Published2.MappingPathSanity
