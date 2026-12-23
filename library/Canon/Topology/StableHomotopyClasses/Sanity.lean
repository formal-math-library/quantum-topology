import Canon.Topology.StableHomotopyClasses
import Canon.Lemmas.Topology.StableHomotopyClasses
import Canon.Lemmas.Topology.SuspensionAdd
import Canon.Topology.StableSpace.Sanity

/-!
# Tests for the stable homotopy classes of maps

The tests show the following.

* A stable homotopy class of maps from `X` to `Y` is the class of a pointed map
  `Σ^n X ⟶ Σ^n Y`, at every late stage `n`; a pointed map and its reduced suspension have the
  same class; pointed maps which are homotopic through pointed maps have the same class; and
  two pointed maps at one stage have the same class exactly when they are homotopic after
  finitely many suspensions.
* The stable homotopy classes of maps from `X` to `Y` are those from `Σ X` to `Σ Y`.
* The stable homotopy classes of maps from the sphere `S⁰` to itself: the class of the identity
  map is not the class of a constant map, at any stage; the same holds for the circle `Σ S⁰`.
  There is exactly one stable homotopy class of maps from the one-point space to a pointed
  space, and one from a pointed space to the one-point space.
* The stable homotopy classes are not the homotopy classes of the pointed maps `X ⟶ Y`: there
  is a stable homotopy class of maps from the sphere `S⁰` to the three-point space, the wedge
  of two copies of `S⁰`, which is not the class of any pointed map between these two spaces.
  It is the class of the sum of the two inclusions of `S⁰`, a pointed map between the reduced
  suspensions of the two spaces.
* The stable homotopy classes of maps from `X` to `Y` are the morphisms `(X, 0) ⟶ (Y, 0)` of
  the category of formal suspensions and stable maps.
-/

namespace StableHomotopyClassesSanity

universe u

open Topology Topology.FormalSuspension CategoryTheory

open FormalSuspensionSanity (sphereZero point constMap)

section Classes

variable {X Y : PointedTopCat.{u}}

/-- The stable homotopy class of a pointed map `f : Σ^n X ⟶ Σ^n Y` is the image in the colimit
of the class of `f` under pointed homotopy. -/
theorem of_eq_ιColimitType (n : ℕ)
    (f : (PointedTopCat.iteratedSuspension n).obj X ⟶ (PointedTopCat.iteratedSuspension n).obj Y) :
    StableHomotopyClasses.of n f =
      (stableHomotopySystem X Y).ιColimitType n (Quot.mk _ f) :=
  rfl

/-- **The colimit is taken over the natural numbers.**  Every stable homotopy class of maps
from `X` to `Y` is, at every late stage `n`, the class of a pointed map `Σ^n X ⟶ Σ^n Y`. -/
theorem exists_of_eq_of_le (φ : StableHomotopyClasses X Y) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ f : (PointedTopCat.iteratedSuspension n).obj X ⟶
        (PointedTopCat.iteratedSuspension n).obj Y, StableHomotopyClasses.of n f = φ :=
  StableHomotopyClasses.exists_of_eq_of_le φ

/-- **The maps of the directed system are the suspensions.**  A pointed map `Σ^n X ⟶ Σ^n Y`
and its reduced suspension `Σ^(n + 1) X ⟶ Σ^(n + 1) Y` have the same stable homotopy class. -/
theorem of_suspension_map (n : ℕ)
    (f : (PointedTopCat.iteratedSuspension n).obj X ⟶ (PointedTopCat.iteratedSuspension n).obj Y) :
    StableHomotopyClasses.of (n + 1) (PointedTopCat.suspension.map f) =
      StableHomotopyClasses.of n f :=
  StableHomotopyClasses.of_suspension_map n f

/-- **Classes under pointed homotopy.**  Pointed maps `Σ^n X ⟶ Σ^n Y` which are homotopic
through pointed maps have the same stable homotopy class. -/
theorem of_eq_of_homotopic (n : ℕ)
    (f g : (PointedTopCat.iteratedSuspension n).obj X ⟶ (PointedTopCat.iteratedSuspension n).obj Y)
    (h : PointedTopCat.homotopic f g) :
    StableHomotopyClasses.of n f = StableHomotopyClasses.of n g :=
  StableHomotopyClasses.of_eq_of_homotopic n h

/-- **Equality in the colimit.**  Two pointed maps `Σ^n X ⟶ Σ^n Y` have the same stable
homotopy class exactly when some iterated suspensions of them are homotopic through pointed
maps. -/
theorem of_eq_of_iff (n : ℕ)
    (f g : (PointedTopCat.iteratedSuspension n).obj X ⟶
      (PointedTopCat.iteratedSuspension n).obj Y) :
    StableHomotopyClasses.of n f = StableHomotopyClasses.of n g ↔
      ∃ j : ℕ, PointedTopCat.homotopic ((PointedTopCat.iteratedSuspension j).map f)
        ((PointedTopCat.iteratedSuspension j).map g) :=
  StableHomotopyClasses.of_eq_of_iff n f g

/-- **Suspension.**  The stable homotopy classes of maps from `X` to `Y` are the stable
homotopy classes of maps from the reduced suspension `Σ X` to `Σ Y`: there is a bijection of
`{X, Y}` with `{Σ X, Σ Y}` which sends the class of a pointed map `X ⟶ Y` to the class of its
reduced suspension. -/
theorem exists_equiv_suspension (X Y : PointedTopCat.{u}) :
    ∃ e : StableHomotopyClasses X Y ≃
        StableHomotopyClasses (PointedTopCat.suspension.obj X) (PointedTopCat.suspension.obj Y),
      ∀ f : X ⟶ Y, e (StableHomotopyClasses.of 0 f) =
        StableHomotopyClasses.of 0 (PointedTopCat.suspension.map f) :=
  ⟨StableHomotopyClasses.suspensionEquiv X Y, fun f =>
    StableHomotopyClasses.suspensionEquiv_of f⟩

end Classes

section Examples

/-- **The sphere `S⁰`.**  The stable homotopy class of the identity map of `S⁰` is not the
class of a constant map, at any stage: the identity of `S⁰` is not stably null. -/
theorem of_id_sphereZero_ne_of_constMap (n : ℕ) :
    (StableHomotopyClasses.of 0 (𝟙 sphereZero) : StableHomotopyClasses sphereZero sphereZero) ≠
      StableHomotopyClasses.of n (constMap _ _) := fun h =>
  FormalSuspensionSanity.id_sphereSpectrum_ne_of_constMap 0 n
    (congrArg (StableHomotopyClasses.stableMapEquiv sphereZero sphereZero) h)

/-- **The circle.**  The stable homotopy class of the identity map of the circle `Σ S⁰`, the
reduced suspension of the sphere `S⁰`, is not the class of the constant map. -/
theorem of_id_suspension_sphereZero_ne_of_constMap :
    (StableHomotopyClasses.of 0 (𝟙 (PointedTopCat.suspension.obj sphereZero)) :
        StableHomotopyClasses (PointedTopCat.suspension.obj sphereZero)
          (PointedTopCat.suspension.obj sphereZero)) ≠
      StableHomotopyClasses.of 0 (constMap _ _) := fun h => by
  have h1 := StableHomotopyClasses.suspensionEquiv_of (𝟙 sphereZero)
  have h2 := StableHomotopyClasses.suspensionEquiv_of (constMap sphereZero sphereZero)
  rw [CategoryTheory.Functor.map_id] at h1
  rw [show PointedTopCat.suspension.map (constMap sphereZero sphereZero) = constMap _ _ from
    PointedTopCat.suspension_map_constHom _ _] at h2
  exact of_id_sphereZero_ne_of_constMap 0
    ((StableHomotopyClasses.suspensionEquiv sphereZero sphereZero).injective
      (h1.trans (h.trans h2.symm)))

/-- **The stable homotopy classes are not all equal.**  There are two distinct stable homotopy
classes of maps from the sphere `S⁰`, the two-point space, to itself. -/
theorem not_subsingleton_sphereZero :
    ¬ Subsingleton (StableHomotopyClasses (PointedTopCat.of Bool true)
      (PointedTopCat.of Bool true)) := fun h =>
  of_id_sphereZero_ne_of_constMap 0 (h.elim _ _)

/-- **Maps from a point.**  There is exactly one stable homotopy class of maps from the
one-point space to a pointed space. -/
theorem existsUnique_point_left (Y : PointedTopCat.{0}) :
    ∃! _φ : StableHomotopyClasses point Y, True := by
  have h : Subsingleton (StableHomotopyClasses point Y) :=
    (StableHomotopyClasses.stableMapEquiv point Y).subsingleton_congr.2
      (FormalSuspensionSanity.subsingleton_hom_point 0 ⟨Y, 0⟩)
  exact ⟨StableHomotopyClasses.of 0 (constMap point Y), trivial, fun _ _ => h.elim _ _⟩

/-- **Maps to a point.**  There is exactly one stable homotopy class of maps from a pointed
space to the one-point space. -/
theorem existsUnique_point_right (X : PointedTopCat.{0}) :
    ∃! _φ : StableHomotopyClasses X point, True := by
  refine ⟨StableHomotopyClasses.of 0 (constMap X point), trivial, fun φ _ => ?_⟩
  obtain ⟨N, hN⟩ := StableHomotopyClasses.exists_of_eq_of_le φ
  obtain ⟨M, hM⟩ := StableHomotopyClasses.exists_of_eq_of_le
    (StableHomotopyClasses.of 0 (constMap X point))
  obtain ⟨f, rfl⟩ := hN (max N M) (le_max_left _ _)
  obtain ⟨g, hg⟩ := hM (max N M) (le_max_right _ _)
  have := FormalSuspensionSanity.subsingleton_point
  have := PointedTopCat.subsingleton_iteratedSuspension point (max N M)
  refine (congrArg (StableHomotopyClasses.of _) ?_).trans hg
  ext x
  exact Subsingleton.elim _ _

end Examples

section Stable

/-- The pointed map from the sphere `S⁰` to the three-point space, the wedge of two copies of
`S⁰`, which sends the point other than the base point to `j`. -/
def toFin (j : Fin 3) : PointedTopCat.of Bool true ⟶ PointedTopCat.of (Fin 3) 0 :=
  Under.homMk (TopCat.ofHom ⟨fun x => if x then 0 else j, continuous_of_discreteTopology⟩)
    (by ext ⟨⟩; rfl)

/-- The pointed map from the three-point space to the sphere `S⁰` which sends `j` to the point
other than the base point, and the two other points to the base point. -/
def ofFin (j : Fin 3) (hj : j ≠ 0) : PointedTopCat.of (Fin 3) 0 ⟶ PointedTopCat.of Bool true :=
  Under.homMk (TopCat.ofHom ⟨fun i => decide (i ≠ j), continuous_of_discreteTopology⟩)
    (by ext ⟨⟩; change decide ((0 : Fin 3) ≠ j) = true; exact decide_eq_true (Ne.symm hj))

/-- The value of a pointed map from `S⁰` to the three-point space at the point other than the
base point. -/
def value (f : PointedTopCat.of Bool true ⟶ PointedTopCat.of (Fin 3) 0) : Fin 3 :=
  f.right.hom false

/-- The inclusion of `S⁰` at `j`, followed by the projection to `S⁰` at `j`, is the
identity. -/
theorem toFin_comp_ofFin (j : Fin 3) (hj : j ≠ 0) : toFin j ≫ ofFin j hj = 𝟙 _ := by
  ext x
  cases x
  · change decide ((if false then (0 : Fin 3) else j) ≠ j) = false
    simp
  · change decide ((if true then (0 : Fin 3) else j) ≠ j) = true
    simpa using Ne.symm hj

/-- A pointed map from `S⁰` to the three-point space which does not reach `j`, followed by the
projection to `S⁰` at `j`, is the constant map. -/
theorem comp_ofFin_of_ne (f : PointedTopCat.of Bool true ⟶ PointedTopCat.of (Fin 3) 0)
    (j : Fin 3) (hj : j ≠ 0) (h : value f ≠ j) :
    f ≫ ofFin j hj = PointedTopCat.constHom _ _ := by
  ext x
  cases x
  · change decide (value f ≠ j) = true
    exact decide_eq_true h
  · have h0 : f.right.hom true = (0 : Fin 3) := PointedTopCat.hom_pt f
    change (ofFin j hj).right.hom (f.right.hom true) = true
    rw [h0]
    exact decide_eq_true (Ne.symm hj)

/-- **The stable homotopy classes are not the classes of the pointed maps `X ⟶ Y`.**  There is
a stable homotopy class of maps from the sphere `S⁰` to the three-point space, the wedge of two
copies of `S⁰`, which is not the class of any pointed map from `S⁰` to the three-point space:
the class of the sum of the two inclusions of `S⁰`, a pointed map between the reduced
suspensions of the two spaces, which is the first inclusion on the first half of the suspension
coordinate and the second inclusion on the second half. -/
theorem exists_forall_of_zero_ne :
    ∃ φ : StableHomotopyClasses (PointedTopCat.of Bool true) (PointedTopCat.of (Fin 3) 0),
      ∀ f : PointedTopCat.of Bool true ⟶ PointedTopCat.of (Fin 3) 0,
        StableHomotopyClasses.of 0 f ≠ φ := by
  refine ⟨StableHomotopyClasses.of (X := PointedTopCat.of Bool true)
    (Y := PointedTopCat.of (Fin 3) 0) 1 (PointedTopCat.suspensionAdd (toFin 1) (toFin 2)),
    fun f h => ?_⟩
  have h' : StableMap.of (E := ⟨PointedTopCat.of Bool true, 0⟩)
      (F := ⟨PointedTopCat.of (Fin 3) 0, 0⟩) 0 0 rfl f =
      StableMap.of (E := ⟨PointedTopCat.of Bool true, 0⟩)
        (F := ⟨PointedTopCat.of (Fin 3) 0, 0⟩) 1 1 rfl
        (PointedTopCat.suspensionAdd (toFin 1) (toFin 2)) :=
    congrArg (StableHomotopyClasses.stableMapEquiv _ _) h
  have h12 : toFin 1 ≫ ofFin 2 (by decide) = PointedTopCat.constHom _ _ :=
    comp_ofFin_of_ne _ 2 (by decide) (show (1 : Fin 3) ≠ 2 by decide)
  have h21 : toFin 2 ≫ ofFin 1 (by decide) = PointedTopCat.constHom _ _ :=
    comp_ofFin_of_ne _ 1 (by decide) (show (2 : Fin 3) ≠ 1 by decide)
  have key : ∀ (j : Fin 3) (hj : j ≠ 0), value f ≠ j →
      StableMap.of (E := ⟨PointedTopCat.of Bool true, 0⟩)
        (F := ⟨PointedTopCat.of (Fin 3) 0, 0⟩) 1 1 rfl
        (PointedTopCat.suspensionAdd (toFin 1) (toFin 2)) ≫
          StableMap.of (E := ⟨PointedTopCat.of (Fin 3) 0, 0⟩)
            (F := ⟨PointedTopCat.of Bool true, 0⟩) 0 0 rfl (ofFin j hj) =
        𝟙 (FormalSuspensionSanity.sphereSpectrum 0) → False := by
    intro j hj hfj hid
    have h1 : StableMap.of (E := ⟨PointedTopCat.of Bool true, 0⟩)
        (F := ⟨PointedTopCat.of (Fin 3) 0, 0⟩) 0 0 rfl f ≫
          StableMap.of (E := ⟨PointedTopCat.of (Fin 3) 0, 0⟩)
            (F := ⟨PointedTopCat.of Bool true, 0⟩) 0 0 rfl (ofFin j hj) =
        StableMap.of (E := ⟨PointedTopCat.of Bool true, 0⟩)
          (F := ⟨PointedTopCat.of Bool true, 0⟩) 0 0 rfl (f ≫ ofFin j hj) :=
      StableMap.of_comp_of (E := ⟨PointedTopCat.of Bool true, 0⟩)
        (F := ⟨PointedTopCat.of (Fin 3) 0, 0⟩) (G := ⟨PointedTopCat.of Bool true, 0⟩)
        0 0 0 rfl rfl f (ofFin j hj)
    have h2 := h1.trans (congrArg (StableMap.of (E := ⟨PointedTopCat.of Bool true, 0⟩)
      (F := ⟨PointedTopCat.of Bool true, 0⟩) 0 0 rfl) (comp_ofFin_of_ne f j hj hfj))
    exact FormalSuspensionSanity.id_sphereSpectrum_ne_of_constMap 0 0
      ((hid.symm.trans (congrArg (· ≫ StableMap.of (E := ⟨PointedTopCat.of (Fin 3) 0, 0⟩)
        (F := ⟨PointedTopCat.of Bool true, 0⟩) 0 0 rfl (ofFin j hj)) h'.symm)).trans h2)
  by_cases h1 : value f = 1
  · refine key 2 (by decide) (by rw [h1]; decide) ?_
    rw [StableMap.of_suspensionAdd_comp_of, h12, toFin_comp_ofFin,
      StableMap.of_constHom_suspensionAdd]
    exact StableMap.of_id_eq_id _ 0
  · refine key 1 (by decide) h1 ?_
    rw [StableMap.of_suspensionAdd_comp_of, h21, toFin_comp_ofFin,
      StableMap.of_suspensionAdd_constHom]
    exact StableMap.of_id_eq_id _ 0

end Stable

section Links

variable (X Y : PointedTopCat.{u})

/-- **The stable maps `(X, 0) ⟶ (Y, 0)`.**  The stable homotopy classes of maps from `X` to
`Y` are the morphisms `(X, 0) ⟶ (Y, 0)` of the category of formal suspensions and stable maps:
there is a bijection which sends the class of a pointed map `Σ^n X ⟶ Σ^n Y` to the stable map
of this pointed map. -/
theorem exists_equiv_stableMap :
    ∃ e : StableHomotopyClasses X Y ≃ ((⟨X, 0⟩ : FormalSuspension.{u}) ⟶ ⟨Y, 0⟩),
      ∀ (n : ℕ) (f : (PointedTopCat.iteratedSuspension n).obj X ⟶
        (PointedTopCat.iteratedSuspension n).obj Y),
        e (StableHomotopyClasses.of n f) =
          StableMap.of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) n n rfl f :=
  ⟨StableHomotopyClasses.stableMapEquiv X Y, fun _ _ => rfl⟩

end Links

end StableHomotopyClassesSanity
