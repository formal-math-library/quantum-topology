/-
Tests for the isomorphism between the Khovanov homologies of two codes of one diagram.
-/
import Canon.Published.Khovanov.RelabelledHomology
import Canon.Diagram.Witnesses.Standard

/-!
# Tests for the isomorphism of the Khovanov homologies of two codes

The class of a cycle goes to the class of its image.  The exchange of the two crossings of the Hopf
link acts on its homology in height `2` and degree `4`, which is not trivial, as `-1`.
-/

namespace Published.Khovanov.RelabelledHomologySanity

open Diagram KhovanovB Diagram.Example

/-- Property. The isomorphism is induced by the isomorphism of the complexes: the class of a cycle
`z` goes to the class of the image of `z`. -/
theorem relabelHomology_mk (R : Type) [CommRing R] {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' e r) (i j : ℤ)
    (z : ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D i j)) :
    ∃ z' : ↥(LinearMap.ker (differential R D') ⊓ bracketPiece R D' i j),
      z'.1 = relabelChains R h z.1 ∧
        relabelHomology R h i j (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' :=
  ⟨relabelCycles R h i j z, rfl, rfl⟩

/-! ### The Hopf link with its two crossings exchanged -/

/-- The exchange of the two crossings of the diagram of the Hopf link. -/
def swap : hopf.Crossing ≃ hopf.Crossing := Equiv.swap (0 : Fin 2) (1 : Fin 2)

/-- The exchange of the two crossings is a relabelling of the diagram of the Hopf link. -/
theorem hopfSwap : hopf.IsIsoVia hopf swap fun _ => 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · change ∀ (c : Fin 2) (i : ZMod 4), _
    decide
  · change ∀ (c : Fin 2) (i : ZMod 4), _
    decide

/-- The enhanced state of the Hopf link with two `1`-smoothings in which all circles have the label
`1`. -/
def top : EnhancedState hopf := ⟨(![true, true] : Fin 2 → Bool), fun _ => false⟩

/-- The exchange of the two crossings keeps this enhanced state. -/
theorem mapState_top : mapState hopfSwap top = top := by decide

/-- This enhanced state is the only one of height `2` and degree `4`, and there is none of height
`1` and degree `4`. -/
theorem degree_four (x : EnhancedState hopf) :
    (x.height = 2 ∧ x.qDegree = 4 ↔ x = top) ∧ ¬ (x.height = 1 ∧ x.qDegree = 4) := by
  revert x
  decide

/-- The enhanced state `top` is a cycle of height `2` and degree `4`. -/
theorem top_mem : (Pi.single top 1 : EnhancedState hopf → ℤ) ∈
    LinearMap.ker (differential ℤ hopf) ⊓ bracketPiece ℤ hopf 2 4 := by
  constructor
  · refine LinearMap.mem_ker.2 (funext fun y => ?_)
    change ∑ x, (Pi.single top 1 : EnhancedState hopf → ℤ) x *
      ((incidence hopf x y : ℤ) : ℤ) = 0
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x = top
    · subst hx
      have h0 : incidence hopf top y = 0 := by
        revert y
        decide
      rw [h0]
      exact mul_zero _
    · rw [Pi.single_eq_of_ne hx, zero_mul]
  · intro x hx
    exact (degree_four x).1.2 (by_contra fun H => hx (Pi.single_eq_of_ne H _))

/-- The class of the enhanced state `top` in the homology of the Hopf link. -/
def topClass : bracketHomology ℤ hopf 2 4 := Submodule.Quotient.mk ⟨_, top_mem⟩

/-- No multiple of the class of `top` vanishes, except for the multiple by zero. -/
theorem zsmul_topClass (n : ℤ) (h : n • topClass = 0) : n = 0 := by
  obtain ⟨f, hf, h1⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have h0 : f = 0 := funext fun x => by_contra fun hx => (degree_four x).2 (hf x hx)
  rw [h0, map_zero] at h1
  have h2 : (0 : EnhancedState hopf → ℤ) = n • Pi.single top 1 := h1
  have h3 := congrFun h2 top
  rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h3
  exact h3.symm

/-- Value. The class of the enhanced state `top` of the Hopf link is not zero, and the exchange of
the two crossings sends it to its negative. -/
theorem relabelHomology_hopfSwap :
    topClass ≠ 0 ∧ relabelHomology ℤ hopfSwap 2 4 topClass = -topClass := by
  refine ⟨fun h => one_ne_zero (zsmul_topClass 1 (by rw [h, smul_zero])), ?_⟩
  obtain ⟨z', h1, h2⟩ := relabelHomology_mk ℤ hopfSwap 2 4 ⟨_, top_mem⟩
  refine h2.trans (congrArg Submodule.Quotient.mk (?_ : z' = -⟨_, top_mem⟩))
  refine Subtype.ext (h1.trans (funext fun x => ?_))
  obtain ⟨x, rfl⟩ := (stateEquiv hopfSwap).surjective x
  change relabelChains ℤ hopfSwap (Pi.single top 1) (mapState hopfSwap x) =
    - (Pi.single top 1 : EnhancedState hopf → ℤ) (mapState hopfSwap x)
  rw [relabelChains_apply_mapState]
  by_cases hx : x = top
  · subst hx
    have hs : orderSign swap top.state = -1 := by decide
    rw [mapState_top, hs]
    simp
  · have h4 : mapState hopfSwap x ≠ top :=
      fun H => hx ((stateEquiv hopfSwap).injective (H.trans mapState_top.symm))
    rw [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne h4, mul_zero, neg_zero]

end Published.Khovanov.RelabelledHomologySanity
