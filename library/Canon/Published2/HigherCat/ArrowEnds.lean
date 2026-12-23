import Canon.HigherCat.HomSpace

/-!
# Arrows between the images of objects

The arrows of a Segal space `X` form the space `X₁`, and the map `X₁ ⟶ X₀ × X₀` takes an arrow to
its source and its target.  For a map `φ : X ⟶ Y` of Segal spaces the arrows of `Y` between the
images of two objects of `X` form the homotopy pullback of `Y₁ ⟶ Y₀ × Y₀` along `φ₀ × φ₀`, and `φ`
is fully faithful when the arrows of `X` are compared with them by an equivalence.

Here `X` and `Y` are (n + 1)-uple simplicial spaces, read in their first direction; for `n = 0` they
are simplicial spaces.

## Main definitions

* `Published2.ArrowEnds.endpoints X`: the map `X₁ ⟶ X₀ × X₀`.
* `Published2.ArrowEnds.betweenImages φ`: the homotopy pullback of `Y₁ ⟶ Y₀ × Y₀` along `φ₀ × φ₀`.
* `Published2.ArrowEnds.toBetweenImages φ`: the map of `X₁` to this homotopy pullback.
-/

namespace Published2.ArrowEnds

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

variable {n : ℕ}

/-- The map `X₁ ⟶ X₀ × X₀` that takes an arrow to its source and its target.

See more: rezk-model-homotopy-theory p.11
Convention: `X` is any (n + 1)-uple simplicial space, read as a simplicial object in its first direction; for `n = 0` it is a simplicial space. -/
def endpoints (X : NUpleSimplicialSpace.{u} (n + 1)) : X.curry _⦋1⦌ ⟶ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ :=
  lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

variable {X Y : NUpleSimplicialSpace.{u} (n + 1)} (φ : X ⟶ Y)

/-- The space of the arrows of `Y` between the images of objects of `X`: the homotopy pullback of
`Y₁ ⟶ Y₀ × Y₀` along `φ₀ × φ₀ : X₀ × X₀ ⟶ Y₀ × Y₀`.

See more: rezk-model-homotopy-theory p.16 -/
def betweenImages : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor (endpoints Y) ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌))

/-- The image of an arrow has the images of its source and its target for ends. -/
theorem curryMap_comp_endpoints :
    (curryMap φ).app (op ⦋1⦌) ≫ endpoints Y =
      endpoints X ≫ ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) := by
  ext : 1 <;> simp [endpoints]

/-- The comparison map from the arrows of `X` to the arrows of `Y` between the images of objects of
`X`: an arrow goes to its image together with its source and its target.

See more: rezk-model-homotopy-theory p.16 -/
def toBetweenImages : X.curry _⦋1⦌ ⟶ betweenImages φ where
  app k := hoPullback.lift (congrArg (fun t => t.app k) (curryMap_comp_endpoints φ))
  naturality k _ f := (hoPullback.comp_lift _ _).trans <|
    (hoPullback.lift_congr _ (((curryMap φ).app (op ⦋1⦌)).naturality f)
      ((endpoints X).naturality f)).trans <| Eq.symm <|
        hoPullback.lift_map (congrArg (fun t => t.app k) (curryMap_comp_endpoints φ)) _ _ _
          ((endpoints Y).naturality f).symm
          (((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)).naturality f).symm

end

end Published2.ArrowEnds
