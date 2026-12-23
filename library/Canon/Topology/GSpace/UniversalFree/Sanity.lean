import Canon.Topology.GSpace.UniversalFree
import Canon.Topology.GSpace.FreeCellComplex.Sanity
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for universal free `G`-spaces

The tests prove that the action of `G` on a model of `EG` is free and that a model is not
empty, and give examples: a contractible group acting on itself by left multiplication, such as
the additive group of the real numbers; the real line, on which the integers act by
translations; the point, for the trivial group.  The empty `G`-space, the point for a
non-trivial group and a non-trivial discrete group acting on itself are not models of `EG`.
Over a discrete group the models are the contractible spaces built from the copowers
`∐_G ∂Dⁿ ⟶ ∐_G Dⁿ`.
-/

namespace TopGSpace

universe u

open CategoryTheory TopCat

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### Properties -/

/-- The action of `G` on a model of `EG` is free: no element of `G` other than `1` fixes a
point. -/
theorem IsUniversalFree.eq_one_of_smul_eq {E : TopGSpace G} (hE : IsUniversalFree G E) (g : G)
    (x : E.obj.V) (hx : (E.obj.ρ g).hom x = x) : g = 1 :=
  hE.1.eq_one_of_smul_eq g x hx

/-- A model of `EG` has a point. -/
theorem IsUniversalFree.nonempty {E : TopGSpace G} (hE : IsUniversalFree G E) :
    Nonempty E.obj.V :=
  have := hE.2
  inferInstance

/-- A model of `EG` is path connected. -/
theorem IsUniversalFree.pathConnectedSpace {E : TopGSpace G} (hE : IsUniversalFree G E) :
    PathConnectedSpace E.obj.V :=
  have := hE.2
  inferInstance

/-- A `G`-space isomorphic to a model of `EG` is a model of `EG`. -/
theorem IsUniversalFree.of_iso {E E' : TopGSpace G} (e : E ≅ E') (hE : IsUniversalFree G E) :
    IsUniversalFree G E' := by
  have := hE.2
  have h : E.obj.V ≃ₜ E'.obj.V := TopCat.homeoOfIso
    ((forget₂ (Action TopCat.{u} G) TopCat.{u}).mapIso ((Action.actionMapContinuous G).ι.mapIso e))
  exact ⟨hE.1.of_iso e, h.symm.contractibleSpace⟩

/-! ### Examples -/

variable (G)

/-- A topological group whose space is contractible, acting on itself by left multiplication,
is a model of `EG`: a single orbit of cells of dimension `0`. -/
theorem isUniversalFree_topLeftRegular [ContractibleSpace G] :
    IsUniversalFree G ⟨Action.topLeftRegular G,
      (continuous_mul : Continuous fun p : G × G => p.1 * p.2)⟩ :=
  ⟨isFreeCellComplex_topLeftRegular G, ‹ContractibleSpace G›⟩

/-- The additive group of the real numbers, with its usual topology, acting on itself by
translations, is a model of `EG`. -/
theorem isUniversalFree_topLeftRegular_real :
    IsUniversalFree (Multiplicative ℝ) ⟨Action.topLeftRegular (Multiplicative ℝ),
      (continuous_mul : Continuous fun p : Multiplicative ℝ × Multiplicative ℝ => p.1 * p.2)⟩ :=
  have : ContractibleSpace (Multiplicative ℝ) := (inferInstance : ContractibleSpace ℝ)
  isUniversalFree_topLeftRegular _

/-- The real line, on which the integer `n` acts by the translation `t ↦ n + t`, is a model of
`EG` for the discrete group of integers. -/
theorem isUniversalFree_realLine :
    IsUniversalFree (Multiplicative ℤ) ⟨Models.TranslationLine.realLine,
      actionMapContinuous_of_discrete _ _⟩ :=
  ⟨isFreeCellComplex_realLine, (inferInstance : ContractibleSpace ℝ)⟩

/-- For the trivial group the point is a model of `EG`. -/
theorem isUniversalFree_point [Subsingleton G] :
    IsUniversalFree G ⟨Action.trivial G (TopCat.of PUnit.{u + 1}), continuous_snd⟩ :=
  have : Unique G := uniqueOfSubsingleton 1
  ⟨(isFreeCellComplex_topLeftRegular G).of_iso (ObjectProperty.isoMk _ (Action.mkIso
      (M := Action.topLeftRegular G) (N := Action.trivial G (TopCat.of PUnit.{u + 1}))
      (TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique G PUnit.{u + 1})) fun _ => rfl)),
    (inferInstance : ContractibleSpace PUnit.{u + 1})⟩

/-! ### Spaces that are not models of `EG` -/

/-- The empty `G`-space is a free `G`-cell complex, but not a model of `EG`: it is not
contractible. -/
theorem not_isUniversalFree_empty : ¬ IsUniversalFree G (empty G) := fun h =>
  (isEmpty_empty G).false h.nonempty.some

/-- A space on which a non-trivial group acts trivially is not a model of `EG`, even if it is
contractible: the action is not free. -/
theorem not_isUniversalFree_trivial [Nontrivial G] (X : TopCat.{u}) :
    ¬ IsUniversalFree G ⟨Action.trivial G X, continuous_snd⟩ := fun h =>
  have : Nonempty X := h.nonempty
  not_isFreeCellComplex_trivial X h.1

/-- The point is not a model of `EG` when `G` is not the trivial group. -/
theorem not_isUniversalFree_point [Nontrivial G] :
    ¬ IsUniversalFree G ⟨Action.trivial G (TopCat.of PUnit.{u + 1}), continuous_snd⟩ :=
  not_isUniversalFree_trivial G _

/-- A discrete group with more than one element, acting on itself by left multiplication, is a
free `G`-cell complex, but not a model of `EG`: a discrete space with two points is not
connected. -/
theorem not_isUniversalFree_topLeftRegular_of_discrete [DiscreteTopology G] [Nontrivial G] :
    ¬ IsUniversalFree G ⟨Action.topLeftRegular G,
      (continuous_mul : Continuous fun p : G × G => p.1 * p.2)⟩ := fun h => by
  have : PathConnectedSpace G := h.pathConnectedSpace
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (PreconnectedSpace.constant inferInstance continuous_id)

/-- The integers acting on themselves by translations are not a model of `EG`. -/
theorem not_isUniversalFree_topLeftRegular_int :
    ¬ IsUniversalFree (Multiplicative ℤ) ⟨Action.topLeftRegular (Multiplicative ℤ),
      (continuous_mul : Continuous fun p : Multiplicative ℤ × Multiplicative ℤ => p.1 * p.2)⟩ :=
  not_isUniversalFree_topLeftRegular_of_discrete _

/-! ### Discrete groups -/

/-- Over a discrete group, a space with an action of `G` by continuous maps is a model of `EG`
exactly when it is contractible and built from the copowers `∐_G ∂Dⁿ ⟶ ∐_G Dⁿ`. -/
theorem isUniversalFree_iff_copowerCells [DiscreteTopology G] (X : Action TopCat.{u} G) :
    IsUniversalFree G ⟨X, actionMapContinuous_of_discrete G X⟩ ↔
      (∃ (J : Type u) (_ : LinearOrder J) (_ : OrderBot J) (_ : SuccOrder J)
        (_ : WellFoundedLT J),
        Nonempty (HomotopicalAlgebra.RelativeCellComplex.{u}
          (fun (_ : J) (n : ℕ) => Action.copowerMap (G := G) G (diskBoundaryInclusion.{u} n))
          (Limits.initial.to X))) ∧
      ContractibleSpace X.V :=
  ⟨fun h => ⟨h.1.exists_copowerCells, h.2⟩,
    fun h => ⟨isFreeCellComplex_of_copowerCells h.1, h.2⟩⟩

end TopGSpace
