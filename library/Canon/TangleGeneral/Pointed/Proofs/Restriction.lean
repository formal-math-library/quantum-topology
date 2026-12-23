import Canon.TangleGeneral.Local.Proofs.Pointed

/-!
# Pointed maps out of a subdiagram that contains the base

A subdiagram that contains the image of the base `j : A₀ ⟶ A` of a source is again a source
over the same base.  The pointed maps out of the diagram restrict to the pointed maps out of the
subdiagram, compatibly with inclusions and with evaluation at vertices of the subdiagram.

## Main definitions

* `TangleGeneral.Pointed.restrict`, `restrictLE`: the restrictions of pointed maps.

## Main results

* `TangleGeneral.Pointed.restrict_restrictLE`, `restrictLE_restrictLE`: restrictions compose.
* `TangleGeneral.Pointed.restrict_evalAt`: evaluation at a vertex of the subdiagram.

That restriction is a fibration, and a weak equivalence when the inclusion is local, are cases of
the calculus of `TangleGeneral.Local.pointedPrecomp`.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Pointed

open TangleGeneral.Local

variable {N : ℕ} {A₀ A : Diagram N} {j : A₀ ⟶ A}

/-- The image of the base lies in the subdiagram. -/
structure ContainsBase (S : Sub A) (j : A₀ ⟶ A) : Prop where
  /-- Every simplex of the base is sent into the subdiagram. -/
  mem : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (A₀.obj d).obj l),
    S.Mem ((j.app d).app l z)

/-- A larger subdiagram contains the base too. -/
theorem ContainsBase.mono {S T : Sub A} (hS : ContainsBase S j) (h : S ≤ T) : ContainsBase T j :=
  ⟨fun z ↦ h _ (hS.mem z)⟩

/-- The base, as a map into a subdiagram that contains it. -/
abbrev ContainsBase.lift {S : Sub A} (hS : ContainsBase S j) : A₀ ⟶ S.toDiagram :=
  Sub.lift j S hS.mem

variable {S T U : Sub A} (C : Diagram N) (x : NUpleSimplicialSpace.Obj C)

/-- Restriction of pointed maps to a subdiagram that contains the base. -/
abbrev restrict (hS : ContainsBase S j) :
    pointedMapSpace j C x ⟶ pointedMapSpace hS.lift C x :=
  pointedPrecomp S.ι (Sub.lift_ι j S hS.mem) C x

/-- Restriction of pointed maps to a smaller subdiagram that contains the base. -/
abbrev restrictLE (hS : ContainsBase S j) (h : S ≤ T) :
    pointedMapSpace (hS.mono h).lift C x ⟶ pointedMapSpace hS.lift C x :=
  pointedPrecomp (j := (hS.mono h).lift) (i := hS.lift) (Sub.homOfLE h) rfl C x

/-- Restriction to a subdiagram factors through every larger one. -/
theorem restrict_restrictLE (hS : ContainsBase S j) (h : S ≤ T) :
    restrict C x (hS.mono h) ≫ restrictLE C x hS h = restrict C x hS :=
  pointedPrecomp_comp _ _ _ _ C x

/-- Restrictions along inclusions compose. -/
theorem restrictLE_restrictLE (hS : ContainsBase S j) (h : S ≤ T) (h' : T ≤ U) :
    restrictLE C x (hS.mono h) h' ≫ restrictLE C x hS h = restrictLE C x hS (h.trans h') :=
  pointedPrecomp_comp _ _ _ _ C x

/-- Evaluation at a vertex of the subdiagram is evaluation of the restriction. -/
theorem restrict_evalAt (hS : ContainsBase S j) (K : (Fin N → SimplexCategory)ᵒᵖ)
    (a : A.obj K _⦋0⦌) (ha : S.Mem a) :
    restrict C x hS ≫ pointedMapSpace.evalAt hS.lift C x K ⟨a, ha⟩ =
      pointedMapSpace.evalAt j C x K a :=
  (pointedMapSpace.map_forget_assoc _ _ _ C x _).trans
    (congrArg (pointedMapSpace.forget j C x ≫ ·) (coherentNat.precomp_evalAt S.ι K _))

end TangleGeneral.Pointed
