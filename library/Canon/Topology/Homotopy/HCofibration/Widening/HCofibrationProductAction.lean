import Canon.Topology.Homotopy.HCofibration
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Topology.Order.ProjIcc

open CategoryTheory MonoidalCategory Limits unitInterval
open scoped MonoidalLeftAction

namespace HCofibrationWidening.ProductAction

/-- The left action of `TopCat` on `TopCat × Discrete Bool` through the first factor:
`K ⊙ₗ (X, b) = (K × X, b)`, the second factor untouched. Its coherence laws are those of the
cartesian monoidal structure of `TopCat` on the first factor; on the second every hom-set has at
most one element.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
scoped instance productAction : MonoidalLeftAction TopCat.{0} (TopCat.{0} × Discrete Bool) where
  actionObj K X := (K ⊗ X.1, X.2)
  actionHomLeft f X := (f ▷ X.1, 𝟙 X.2)
  actionHomRight K _ _ g := (K ◁ g.1, g.2)
  actionHom f g := (f ⊗ₘ g.1, g.2)
  actionAssocIso K L X := Iso.prod (α_ K L X.1) (Iso.refl X.2)
  actionUnitIso X := Iso.prod (λ_ X.1) (Iso.refl X.2)

/-- Under the action through the first factor, a morphism `i` of `TopCat × Discrete Bool` is an
h-cofibration exactly when its first component is an h-cofibration of spaces. This shows that
the action is not degenerate.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem isHCofibration_iff {A X : TopCat.{0} × Discrete Bool} (i : A ⟶ X) :
    IsHCofibration.{0} i ↔ i.1.hom.IsHCofibration := by
  constructor
  · intro hi Y _ φ H hH
    obtain ⟨h', h'i, h'0⟩ := hi (Y := (TopCat.of Y, X.2)) (TopCat.ofHom φ, 𝟙 X.2)
      (TopCat.ofHom (H.comp (⟨fun p => (p.2, p.1.down), by fun_prop⟩ : C(ULift I × A.1, A.1 × I))),
        i.2)
      (Prod.ext (by ext a; exact hH a) (Subsingleton.elim _ _))
    refine ⟨h'.1.hom.comp (⟨fun p => (ULift.up p.2, p.1), by fun_prop⟩ : C(X.1 × I, ULift I × X.1)),
      fun x => ?_, fun a t => ?_⟩
    · exact ConcreteCategory.congr_hom (congrArg Prod.fst h'0) x
    · exact ConcreteCategory.congr_hom (congrArg Prod.fst h'i) (ULift.up t, a)
  · intro hi Y f h hh
    obtain ⟨H', h0, h1⟩ := hi Y.1 f.1.hom
      (h.1.hom.comp (⟨fun p => (ULift.up p.2, p.1), by fun_prop⟩ : C(A.1 × I, ULift I × A.1)))
      (fun a => ConcreteCategory.congr_hom (congrArg Prod.fst hh) a)
    refine ⟨(TopCat.ofHom (H'.comp (⟨fun p => (p.2, p.1.down), by fun_prop⟩ :
      C(ULift I × X.1, X.1 × I))), f.2), Prod.ext ?_ (Subsingleton.elim _ _),
      Prod.ext ?_ (Subsingleton.elim _ _)⟩
    · ext p
      exact h1 p.2 p.1.down
    · ext x
      exact h0 x

/-- The inclusion `{0} → I` of spaces has the homotopy extension property (the extension folds
the square `I × I` onto its two edges).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem isHCofibration_space_const_zero :
    (ContinuousMap.const PUnit.{1} (0 : I)).IsHCofibration := by
  intro Y _ φ H hH
  have c1 : Continuous fun p : I × I => φ (Set.projIcc 0 1 zero_le_one ((p.1 : ℝ) - p.2)) :=
    φ.continuous.comp (continuous_projIcc.comp (by fun_prop))
  have c2 : Continuous fun p : I × I =>
      H (PUnit.unit, Set.projIcc 0 1 zero_le_one ((p.2 : ℝ) - p.1)) :=
    H.continuous.comp (continuous_const.prodMk (continuous_projIcc.comp (by fun_prop)))
  refine ⟨⟨fun p => if (p.2 : ℝ) ≤ p.1 then φ (Set.projIcc 0 1 zero_le_one ((p.1 : ℝ) - p.2))
      else H (PUnit.unit, Set.projIcc 0 1 zero_le_one ((p.2 : ℝ) - p.1)),
    c1.if_le c2 (by fun_prop) (by fun_prop) fun p (hp : (p.2 : ℝ) = p.1) => ?_⟩,
    fun x => ?_, fun a t => ?_⟩
  · rw [hp, sub_self, Set.projIcc_left]
    exact (hH PUnit.unit).symm
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero, Set.projIcc_val,
      unitInterval.nonneg x, if_true]
  · dsimp only [ContinuousMap.coe_mk, ContinuousMap.const_apply]
    split_ifs with ht
    · obtain rfl : t = 0 := le_antisymm ht unitInterval.nonneg'
      rw [sub_self, Set.projIcc_left]
      exact (hH a).symm
    · rw [Set.Icc.coe_zero, sub_zero, Set.projIcc_val]

/-- The collapse `Bool → ∗` of two points to one is not an h-cofibration of spaces.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem not_isHCofibration_space_const_bool :
    ¬ (ContinuousMap.const Bool (PUnit.unit : PUnit.{1})).IsHCofibration := by
  intro h
  obtain ⟨H', -, hH'⟩ := h I (ContinuousMap.const _ 0)
    ⟨fun p => bif p.1 then p.2 else 0,
      continuous_prod_of_discrete_left.2 fun b => by
        cases b; exacts [continuous_const, continuous_id]⟩
    (fun b => by cases b <;> rfl)
  have h10 : ((1 : I) : ℝ) = ((0 : I) : ℝ) :=
    congrArg Subtype.val ((hH' true 1).symm.trans (hH' false 1))
  norm_num at h10

/-- The named instance: the morphism `({0} → I, 𝟙 true)` of `TopCat × Discrete Bool` is an
h-cofibration under the action through the first factor.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem isHCofibration_const_zero :
    IsHCofibration.{0} (C := TopCat.{0} × Discrete Bool) (A := (TopCat.of PUnit.{1}, ⟨true⟩))
      (X := (TopCat.of I, ⟨true⟩)) (TopCat.ofHom (ContinuousMap.const PUnit.{1} (0 : I)), 𝟙 _) :=
  (isHCofibration_iff _).mpr isHCofibration_space_const_zero

/-- At the same instance the notion is not vacuous: the morphism `(Bool → ∗, 𝟙 true)` is not an
h-cofibration.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem not_isHCofibration_const_bool :
    ¬ IsHCofibration.{0} (C := TopCat.{0} × Discrete Bool) (A := (TopCat.of Bool, ⟨true⟩))
      (X := (TopCat.of PUnit.{1}, ⟨true⟩))
      (TopCat.ofHom (ContinuousMap.const Bool (PUnit.unit : PUnit.{1})), 𝟙 _) :=
  fun h => not_isHCofibration_space_const_bool ((isHCofibration_iff _).mp h)

/-- `TopCat × Discrete Bool` has no terminal object: a terminal object would receive maps from
objects over `true` and over `false`, and in `Discrete Bool` a map forces equal objects.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem not_hasTerminal : ¬ HasTerminal (TopCat.{0} × Discrete Bool) := fun _ =>
  Bool.true_eq_false.mp
    ((Discrete.eq_of_hom (terminal.from ((TopCat.of PUnit, ⟨true⟩) :
        TopCat.{0} × Discrete Bool)).2).trans
      (Discrete.eq_of_hom (terminal.from ((TopCat.of PUnit, ⟨false⟩) :
        TopCat.{0} × Discrete Bool)).2).symm)

/-- `TopCat × Discrete Bool` has no initial object, by the argument dual to `not_hasTerminal`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem not_hasInitial : ¬ HasInitial (TopCat.{0} × Discrete Bool) := fun _ =>
  Bool.true_eq_false.mp
    ((Discrete.eq_of_hom (initial.to ((TopCat.of PUnit, ⟨true⟩) :
        TopCat.{0} × Discrete Bool)).2).symm.trans
      (Discrete.eq_of_hom (initial.to ((TopCat.of PUnit, ⟨false⟩) :
        TopCat.{0} × Discrete Bool)).2))

/-- The source's standing assumption fails at this instance: `TopCat × Discrete Bool` is not
complete (it has no terminal object, the limit of the empty diagram).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem not_hasLimits : ¬ HasLimits (TopCat.{0} × Discrete Bool) := fun _ =>
  not_hasTerminal inferInstance

/-- The source's standing assumption fails at this instance: `TopCat × Discrete Bool` is not
cocomplete (it has no initial object, the colimit of the empty diagram).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
theorem not_hasColimits : ¬ HasColimits (TopCat.{0} × Discrete Bool) := fun _ =>
  not_hasInitial inferInstance

end HCofibrationWidening.ProductAction
