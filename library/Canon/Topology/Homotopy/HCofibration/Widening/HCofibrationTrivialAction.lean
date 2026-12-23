import Canon.Topology.Homotopy.HCofibration
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

universe w

open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction

namespace HCofibrationWidening.TrivialAction

/-- The trivial left action of `TopCat` on the discrete category on `Bool`: `K ⊙ₗ X = X`, and
every map of spaces acts as an identity. Every hom-set of `Discrete Bool` has at most one element,
so every coherence law of a left action holds. A degenerate action: it is not the tensor of an
enrichment in spaces.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
scoped instance trivialAction : MonoidalLeftAction TopCat.{w} (Discrete Bool) where
  actionObj _ X := X
  actionHomLeft _ X := 𝟙 X
  actionHomRight _ _ _ g := g
  actionHom _ g := g
  actionAssocIso _ _ X := Iso.refl X
  actionUnitIso X := Iso.refl X
  actionHom_def := by intros; exact Subsingleton.elim _ _
  actionHomRight_id := by intros; exact Subsingleton.elim _ _
  id_actionHomLeft := by intros; exact Subsingleton.elim _ _
  actionHom_comp := by intros; exact Subsingleton.elim _ _
  actionAssocIso_hom_naturality := by intros; exact Subsingleton.elim _ _
  actionUnitIso_hom_naturality := by intros; exact Subsingleton.elim _ _
  whiskerLeft_actionHomLeft := by intros; exact Subsingleton.elim _ _
  whiskerRight_actionHomLeft := by intros; exact Subsingleton.elim _ _
  associator_actionHom := by intros; exact Subsingleton.elim _ _
  leftUnitor_actionHom := by intros; exact Subsingleton.elim _ _
  rightUnitor_actionHom := by intros; exact Subsingleton.elim _ _

/-- Under the trivial action of `TopCat` on `Discrete Bool`, every morphism is an h-cofibration:
the extension `h̃ = f` serves. This is the definition evaluated at an instance that the source's
standing assumption excludes (see `not_hasLimits` and `not_hasColimits`). Degenerate: it holds of
every morphism.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem isHCofibration {A X : Discrete Bool} (i : A ⟶ X) : IsHCofibration.{w} i := by
  intro Y f h hh
  exact ⟨f, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The named instance: the identity of the object `true` of `Discrete Bool` is an h-cofibration
under the trivial action.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem isHCofibration_id_true : IsHCofibration.{w} (𝟙 (⟨true⟩ : Discrete Bool)) :=
  isHCofibration _

/-- `Discrete Bool` has no terminal object: a terminal object would receive maps from both
`true` and `false`, and in a discrete category a map forces equal objects.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem not_hasTerminal : ¬ HasTerminal (Discrete Bool) := fun _ =>
  Bool.true_eq_false.mp ((Discrete.eq_of_hom (terminal.from (⟨true⟩ : Discrete Bool))).trans
    (Discrete.eq_of_hom (terminal.from (⟨false⟩ : Discrete Bool))).symm)

/-- `Discrete Bool` has no initial object, by the argument dual to `not_hasTerminal`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem not_hasInitial : ¬ HasInitial (Discrete Bool) := fun _ =>
  Bool.true_eq_false.mp ((Discrete.eq_of_hom (initial.to (⟨true⟩ : Discrete Bool))).symm.trans
    (Discrete.eq_of_hom (initial.to (⟨false⟩ : Discrete Bool))))

/-- The source's standing assumption fails at this instance: `Discrete Bool` is not complete
(it has no terminal object, the limit of the empty diagram).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem not_hasLimits : ¬ HasLimits (Discrete Bool) := fun _ =>
  not_hasTerminal inferInstance

/-- The source's standing assumption fails at this instance: `Discrete Bool` is not cocomplete
(it has no initial object, the colimit of the empty diagram).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem not_hasColimits : ¬ HasColimits (Discrete Bool) := fun _ =>
  not_hasInitial inferInstance

end HCofibrationWidening.TrivialAction
