import Canon.Topology.Knot.Khovanov.GradedRing
import Canon.Topology.Knot.Khovanov.SkewCube.TotalComplex
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.GradedObject
import Mathlib.LinearAlgebra.Quotient.Basic


noncomputable section

open CategoryTheory Limits MonoidalCategory Khovanov

universe u v w u₁

namespace CategoryTheory

def Cube.edges (I : Type u) : Set (Finset I × I) := {p | p.2 ∉ p.1}

abbrev CommCube (I : Type u) (B : Type v) [Category.{w} B] := Finset I ⥤ B








namespace CommCube

variable {I : Type u} {B : Type v} [Category.{w} B]

def structureMap [DecidableEq I] (V : CommCube I B) (L : Finset I) (a : I) :
    V.obj L ⟶ V.obj (insert a L) :=
  V.map (homOfLE (Finset.subset_insert a L))

/-- The face of the cube of subsets of `I` away from `a`: a subset of the complement of `a`, seen
as a subset of `I`. -/
def faceZero (a : I) : Finset {x // x ≠ a} ⥤ Finset I :=
  Monotone.functor (f := fun L => L.map (Function.Embedding.subtype _))
    fun _ _ h => Finset.map_subset_map.2 h
/-- The face of the cube of subsets of `I` through `a`: a subset of the complement of `a`, with
`a` added to it. -/
def faceOne [DecidableEq I] (a : I) : Finset {x // x ≠ a} ⥤ Finset I :=
  Monotone.functor (f := fun L => insert a (L.map (Function.Embedding.subtype _)))
    fun _ _ h => Finset.insert_subset_insert a (Finset.map_subset_map.2 h)


def faceInclusion [DecidableEq I] (a : I) : faceZero a ⟶ faceOne a where
  app L := homOfLE (by dsimp only [faceZero, faceOne, Monotone.functor]; simp)
  naturality _ _ _ := Subsingleton.elim _ _

def restrictZero (V : CommCube I B) (a : I) : CommCube {x // x ≠ a} B := faceZero a ⋙ V

def restrictOne [DecidableEq I] (V : CommCube I B) (a : I) : CommCube {x // x ≠ a} B :=
  faceOne a ⋙ V

def restrictMap [DecidableEq I] (V : CommCube I B) (a : I) : V.restrictZero a ⟶ V.restrictOne a :=
  Functor.whiskerRight (faceInclusion a) V






/-- The shifted cube `V{i}` of an `I`-cube `V` of graded `R`-modules, for a commutative ring `R`
and an integer `i`: its value at a subset `L` of `I` is the shifted module `V(L){i}`, where
`M{i}_m = M_{m - i}`, so that an element of degree `d` in `M` has degree `d + i` in `M{i}`; its
structure maps are those of `V`, which still preserve degree.

A graded `R`-module is here a family of `R`-modules indexed by `ℤ`, and a degree-preserving map is
a family of `R`-linear maps, one in each degree.

See more: bar-natan-khovanov-2002 p.4
See more: khovanov-functor-valued-tangles p.34 -/
def gradingShift {R : Type u₁} [CommRing R] (V : CommCube I (GradedObject ℤ (ModuleCat.{w} R)))
    (i : ℤ) : CommCube I (GradedObject ℤ (ModuleCat.{w} R)) :=
  V ⋙ GradedObject.comap (ModuleCat.{w} R) fun m : ℤ => m - i























end CommCube

namespace SkewCube

variable {I : Type u} [DecidableEq I] {B : Type v} [Category.{w} B]

def tensorComm [Preadditive B] [MonoidalCategory B] [MonoidalPreadditive B]
    (W : SkewCube I B) (V : CommCube I B) : SkewCube I B where
  obj L := W.obj L ⊗ V.obj L
  map L a ha := W.map L a ha ⊗ₘ V.structureMap L a
  anticomm L a b ha hb hab hba := by
    have tr : ∀ (L₁ L₂ : Finset I) (h : L₁ = L₂), eqToHom (congrArg (fun L => W.obj L ⊗ V.obj L) h)
        = eqToHom (congrArg W.obj h) ⊗ₘ eqToHom (congrArg V.obj h) := by
      intro _ _ h; subst h; simp only [eqToHom_refl, tensorHom_id, id_whiskerRight]
    have hV : V.structureMap L b ≫ V.structureMap _ a ≫ eqToHom (congrArg V.obj
        (Finset.insert_comm a b L)) = V.structureMap L a ≫ V.structureMap _ b := by
      have key : ∀ (L₁ L₂ : Finset I) (h : L₁ = L₂) (f : L ⟶ L₁) (g : L ⟶ L₂),
          V.map f ≫ eqToHom (congrArg V.obj h) = V.map g := by
        intro _ _ h f g; subst h; rw [Subsingleton.elim f g]
        simp only [eqToHom_refl, Category.comp_id]
      simp only [CommCube.structureMap, ← Functor.map_comp, ← Category.assoc]
      exact key _ _ (Finset.insert_comm a b L) _ _
    have hW := W.anticomm L a b ha hb hab hba
    rw [add_eq_zero_iff_eq_neg] at hW
    rw [tr _ _ (Finset.insert_comm a b L), tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, hV, hW,
      ← MonoidalPreadditive.add_tensor, neg_add_cancel, MonoidalPreadditive.zero_tensor]

end SkewCube










































































end CategoryTheory

namespace Khovanov

variable (k : Type u) [CommRing k] {I : Type v} [DecidableEq I]

abbrev TotalOrdering (L : Finset I) : Type v := {l : List I // l.Nodup ∧ l.toFinset = L}

def TotalOrdering.append {L : Finset I} {a : I} (ha : a ∉ L) (x : TotalOrdering L) :
    TotalOrdering (insert a L) :=
  ⟨x.1 ++ [a], by
    rw [← List.concat_eq_append]
    exact x.2.1.concat fun h => ha (by rw [← x.2.2]; exact List.mem_toFinset.2 h), by
    rw [List.toFinset_append, x.2.2]; ext
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_singleton,
      Finset.mem_insert]⟩

def orientationRel (L : Finset I) : Set (TotalOrdering L →₀ k) :=
  {v | ∃ (x y : TotalOrdering L) (l₁ l₂ : List I) (u w : I), x.1 = l₁ ++ u :: w :: l₂ ∧
    y.1 = l₁ ++ w :: u :: l₂ ∧ v = Finsupp.single x 1 + Finsupp.single y 1}

abbrev OrientationModule (L : Finset I) : Type (max v u) :=
  (TotalOrdering L →₀ k) ⧸ Submodule.span k (orientationRel k L)

/-- The canonical map `E(L) → E(L ∪ {a})` of orientation modules, for an element `a` not in the
finite set `L`.  Here `E(L)` is the quotient of the free module on the total orderings of `L` by
the relations `x + y = 0` for orderings `x`, `y` that differ by a swap of two adjacent entries,
that is, by `x = (-1)^{p(x, y)} y` for all orderings `x`, `y`; the map is induced by `x ↦ xa`,
the ordering `x` followed by `a` as its last element.

The grading is not recorded: the generators of `E(L)` have degree `0`, so that `E(L)`, free of
rank 1, is graded as the ground ring is, and the map, which sends generators to generators, has
degree `0`.

See more: standard textbooks -/
def orientationMap (L : Finset I) (a : I) (ha : a ∉ L) :
    OrientationModule k L →ₗ[k] OrientationModule k (insert a L) :=
  (Submodule.span k (orientationRel k L)).liftQ ((Submodule.span k _).mkQ ∘ₗ
    Finsupp.lmapDomain k k (TotalOrdering.append ha)) (by
      rw [Submodule.span_le]
      rintro _ ⟨x, y, l₁, l₂, u, w, hx, hy, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨_, _, l₁, l₂ ++ [a], u, w,
        by simp only [TotalOrdering.append, hx, List.append_assoc, List.cons_append],
        by simp only [TotalOrdering.append, hy, List.append_assoc, List.cons_append], rfl⟩)

end Khovanov



























