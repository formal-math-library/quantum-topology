/-
Tests for the relation of a link exterior.
-/
import Canon.Export.TQFT.BoundaryRelation
import Canon.Lemmas.Links2.Bordism.SolidTorusCore
import Canon.Published2.Bordism.ExteriorRelation

/-!
# Tests for the relation of a link exterior

For the core of the solid torus, a bordism from the empty surface to the torus, the relation is the
graph of the identification of the two tori: every pair of values on the meridian and the longitude
occurs, and it gives the values of the class on the boundary of a disc and on a fibre.  For the
empty link the relation is given by the relation of the bordism.  A class of the whole bordism has
the value zero on every meridian.
-/

namespace Published2.Bordism.ExteriorRelationSanity

open Metric AlgebraicTopology
open Published2.SolidTori Published2.Bordism.SolidTorus

/-- For the core of the solid torus, the values on the meridian and on the longitude are those of
the class of the boundary torus on the boundary of a disc and on a fibre. -/
theorem solidTorus_values (p : (Unit → ℝ × ℝ) × singularCohomologyB ℝ BordismB.flatTorus.carrier ℝ 1)
    (hp : p ∈ exteriorRelation isDisjointFamily_tube outEnd_mem_coresComplement) :
    p.1 () = (singularCohomologyB.evalLoop ℝ ℝ rim.circleLoop p.2,
      singularCohomologyB.evalLoop ℝ ℝ fibre.circleLoop p.2) := by
  obtain ⟨a, rfl⟩ := hp
  refine Prod.ext ?_ ?_
  · show singularCohomologyB.evalLoop ℝ ℝ _ a =
      singularCohomologyB.evalLoop ℝ ℝ _ (singularCohomologyB.map ℝ ℝ 1 boundary a)
    rw [evalLoop_map]
    exact (evalLoop_eq_of_homotopic (homotopic_boundary ⟨fun u => (u, 1), by fun_prop⟩ _
      (fun _ => rfl) _ fun _ => rfl) a).symm
  · show singularCohomologyB.evalLoop ℝ ℝ _ a =
      singularCohomologyB.evalLoop ℝ ℝ _ (singularCohomologyB.map ℝ ℝ 1 boundary a)
    rw [evalLoop_map]
    exact (evalLoop_eq_of_homotopic (homotopic_boundary ⟨fun z => (1, z), by fun_prop⟩ _
      (fun _ => rfl) _ fun _ => rfl) a).symm

/-- For the core of the solid torus every pair of values on the meridian and the longitude
occurs. -/
theorem exists_mem_solidTorus (c : ℝ × ℝ) :
    ∃ b, (fun _ => c, b) ∈ exteriorRelation isDisjointFamily_tube outEnd_mem_coresComplement := by
  let g : singularCohomologyB ℝ Circle ℝ 1 := (singularCohomologyOneCircle ℝ ℝ).symm 1
  refine ⟨_, c.1 • singularCohomologyB.map ℝ ℝ 1 around g + c.2 • singularCohomologyB.map ℝ ℝ 1 along g,
    Prod.ext (funext fun _ => Prod.ext ?_ ?_) rfl⟩
  · show singularCohomologyB.evalLoop ℝ ℝ _ _ = c.1
    rw [map_add, map_smul, map_smul, evalLoop_turns _ _ 1 fun z => (around_meridian z).trans (by simp),
      evalLoop_turns _ _ 0 fun z => (along_meridian z).trans (by simp)]
    simp
  · show singularCohomologyB.evalLoop ℝ ℝ _ _ = c.2
    rw [map_add, map_smul, map_smul, evalLoop_turns _ _ 0 fun z => (around_longitude z).trans (by simp),
      evalLoop_turns _ _ 1 fun z => (along_longitude z).trans (by simp)]
    simp

section General

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N} {ι : Type*}
  {ν : ι → Circle × closedBall (0 : ℂ) 1 → W.carrier}

/-- A class of the whole bordism has the value zero on the meridians, and its value on a longitude
is that on the core. -/
theorem mem_of_class (h : IsDisjointFamily ν) (hν : ∀ y, W.outEnd y ∈ coresComplement ν)
    (a : singularCohomologyB ℝ W.carrier ℝ 1) :
    (fun i => (0, singularCohomologyB.evalLoop ℝ ℝ (ContinuousMap.circleLoop
        ⟨fun z => ν i (z, 0), (h.isEmbedding i).continuous.comp (by fun_prop)⟩) a),
      singularCohomologyB.map ℝ ℝ 1 W.outEnd a) ∈ exteriorRelation h hν := by
  let j : C(coresComplement ν, W.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hm (s : unitInterval) : ((s : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg s.2.1]
    exact s.2.2
  refine ⟨singularCohomologyB.map ℝ ℝ 1 j a, Prod.ext (funext fun i => Prod.ext ?_ ?_) ?_⟩
  · show singularCohomologyB.evalLoop ℝ ℝ _ _ = 0
    rw [evalLoop_map]
    exact evalLoop_eq_zero ⟨fun w => ν i (1, w), (h.isEmbedding i).continuous.comp (by fun_prop)⟩ a
  · show singularCohomologyB.evalLoop ℝ ℝ _ _ = singularCohomologyB.evalLoop ℝ ℝ _ _
    rw [evalLoop_map]
    exact (evalLoop_eq_of_homotopic ⟨⟨⟨fun p => ν i (p.2, ⟨_, hm p.1⟩),
      (h.isEmbedding i).continuous.comp (by fun_prop)⟩,
      fun z => congrArg (fun w => ν i (z, w)) (Subtype.ext (by simp)),
      fun z => congrArg (fun w => ν i (z, w)) (Subtype.ext (by simp))⟩⟩ a).symm
  · show singularCohomologyB.map ℝ ℝ 1 _ _ = _
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    rfl

/-- For the empty link the relation consists of the classes of the outgoing end that are
restrictions of classes of the bordism. -/
theorem mem_iff_of_isEmpty [IsEmpty ι] (h : IsDisjointFamily ν)
    (hν : ∀ y, W.outEnd y ∈ coresComplement ν)
    (p : (ι → ℝ × ℝ) × singularCohomologyB ℝ N.carrier ℝ 1) :
    p ∈ exteriorRelation h hν ↔ ∃ a, (a, p.2) ∈ Export.boundaryRelation W := by
  let j : C(coresComplement ν, W.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let k : C(W.carrier, coresComplement ν) :=
    ⟨fun x => ⟨x, fun hx => isEmptyElim (Set.mem_iUnion.1 hx).choose⟩, by fun_prop⟩
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨_, singularCohomologyB.map ℝ ℝ 1 k a, Prod.ext rfl ?_⟩
    show singularCohomologyB.map ℝ ℝ 1 _ _ = singularCohomologyB.map ℝ ℝ 1 _ a
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    rfl
  · rintro ⟨_, a, ha⟩
    refine ⟨singularCohomologyB.map ℝ ℝ 1 j a, Prod.ext (Subsingleton.elim _ _) ?_⟩
    have ha' : singularCohomologyB.map ℝ ℝ 1 W.outEnd a = p.2 := congrArg Prod.snd ha
    refine Eq.trans ?_ ha'
    show singularCohomologyB.map ℝ ℝ 1 _ _ = singularCohomologyB.map ℝ ℝ 1 _ a
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    rfl

end General

end Published2.Bordism.ExteriorRelationSanity
