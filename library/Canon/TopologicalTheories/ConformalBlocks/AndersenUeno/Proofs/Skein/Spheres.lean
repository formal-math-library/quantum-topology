/-
The spheres with one and with two marked points in the skein modular functor.
-/
import Canon.Bordism.ModularFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereHom
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Homogeneity
import Canon.TensorCat.TensorWord

/-!
# The spheres with one and with two marked points

A marked sphere is diffeomorphic to a standard one and morphisms of labelled marked surfaces are
invertible, so a functor gives both spaces of one dimension.  If the spaces of the standard
spheres are the invariants of the words of the colours, the spheres with one and with two points
have the dimensions which a modular functor asks for.

## Main results

* `FarTopology.ConformalBlocks.Skein.exists_standardHom_markedSphere`: a marked sphere is
  isomorphic to a standard one.
* `FarTopology.ConformalBlocks.Skein.finrank_sphere_one`,
  `FarTopology.ConformalBlocks.Skein.finrank_sphere_two`: the dimensions, from those of the
  invariants of short words.
-/

open BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory
open TensorCat (tensorWord)
open scoped Manifold

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

/-- A labelled marked sphere with numbered points is isomorphic to the labelled standard sphere. -/
theorem exists_standardHom_markedSphere {Λ : Type} {n : ℕ}
    (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
    (l : P → Λ) (e : Fin n ≃ P) :
    Nonempty (Labeled.mk (markedSphere P r) l ≅ standardLabeled fun j => l (e j)) := by
  obtain ⟨f, hf⟩ := exists_markedDiffeo_standardSphere P r e
  let F : Labeled.mk (markedSphere P r) l ⟶ standardLabeled fun j => l (e j) :=
    ⟨⟨Quot.mk _ f, 0⟩, Morphism.preservesLabels_of_mk f rfl fun p => by
      obtain ⟨j, rfl⟩ := e.surjective p
      exact (congrArg (standardLabeled fun j => l (e j)).label
        (Subtype.ext (hf j) : _ = standardNumbering n j)).trans (standardLabeled_label _ j)⟩
  exact ⟨@asIso _ _ _ _ F (isIso_labeledHom F)⟩

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] {Λ : Type}
  [ModularFunctor.LabelSet Λ] {col : Λ → C} (F : Labeled Λ ⥤ FGModuleCat.{0} ℂ)

open Classical in
/-- **The space of a sphere with one marked point**, from the spaces of standard spheres. -/
theorem finrank_sphere_one
    (hread : ∀ l : Fin 1 → Λ, Nonempty (F.obj (standardLabeled l) ≃ₗ[ℂ]
      (𝟙_ C ⟶ tensorWord (List.ofFn fun k => col (l k.rev)))))
    (hword : ∀ a : Λ, Module.finrank ℂ (𝟙_ C ⟶ tensorWord [col a]) =
      if a = ModularFunctor.LabelSet.one then 1 else 0)
    (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
    (l : P → Λ) (x : P) (hx : ∀ z : P, z = x) :
    (l x = ModularFunctor.LabelSet.one →
        Module.finrank ℂ (F.obj (Labeled.mk (markedSphere P r) l)) = 1) ∧
      (l x ≠ ModularFunctor.LabelSet.one →
        Module.finrank ℂ (F.obj (Labeled.mk (markedSphere P r) l)) = 0) := by
  let e : Fin 1 ≃ P :=
    ⟨fun _ => x, fun _ => 0, fun _ => Subsingleton.elim _ _, fun z => (hx z).symm⟩
  obtain ⟨i⟩ := exists_standardHom_markedSphere P r l e
  obtain ⟨g⟩ := hread fun j => l (e j)
  have h : Module.finrank ℂ (F.obj (Labeled.mk (markedSphere P r) l)) =
      if l x = ModularFunctor.LabelSet.one then 1 else 0 :=
    ((FGModuleCat.isoToLinearEquiv (F.mapIso i)).trans g).finrank_eq.trans
      (hword (l x))
  exact ⟨fun h1 => h.trans (if_pos h1), fun h1 => h.trans (if_neg h1)⟩

open Classical in
/-- **The space of a sphere with two marked points**, from the spaces of standard spheres. -/
theorem finrank_sphere_two
    (hread : ∀ l : Fin 2 → Λ, Nonempty (F.obj (standardLabeled l) ≃ₗ[ℂ]
      (𝟙_ C ⟶ tensorWord (List.ofFn fun k => col (l k.rev)))))
    (hword : ∀ a b : Λ, Module.finrank ℂ (𝟙_ C ⟶ tensorWord [col a, col b]) =
      if a = ModularFunctor.LabelSet.dual b then 1 else 0)
    (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
    (l : P → Λ) (x y : P) (hxy : x ≠ y) (hz : ∀ z : P, z = x ∨ z = y) :
    (l x = ModularFunctor.LabelSet.dual (l y) →
        Module.finrank ℂ (F.obj (Labeled.mk (markedSphere P r) l)) = 1) ∧
      (l x ≠ ModularFunctor.LabelSet.dual (l y) →
        Module.finrank ℂ (F.obj (Labeled.mk (markedSphere P r) l)) = 0) := by
  let e : Fin 2 ≃ P := Equiv.ofBijective ![y, x] ⟨fun a b h => by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h hxy | exact absurd h.symm hxy,
    fun z => (hz z).elim (fun h => ⟨1, h.symm⟩) fun h => ⟨0, h.symm⟩⟩
  obtain ⟨i⟩ := exists_standardHom_markedSphere P r l e
  obtain ⟨g⟩ := hread fun j => l (e j)
  have h : Module.finrank ℂ (F.obj (Labeled.mk (markedSphere P r) l)) =
      if l x = ModularFunctor.LabelSet.dual (l y) then 1 else 0 :=
    ((FGModuleCat.isoToLinearEquiv (F.mapIso i)).trans g).finrank_eq.trans
      (hword (l x) (l y))
  exact ⟨fun h1 => h.trans (if_pos h1), fun h1 => h.trans (if_neg h1)⟩

end FarTopology.ConformalBlocks.Skein

end
