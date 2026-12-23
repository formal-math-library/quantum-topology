/-
Homeomorphisms that act on the fundamental group by inner automorphisms.
-/
import Canon.Lemmas.FundamentalGroup.InducedAutomorphism

/-!
# Inner actions on the fundamental group

In the identity marking, `f.Induces (MonoidHom.id _) 1` says that along some path the homeomorphism
`f` acts on the fundamental group as the identity, that is, as an inner automorphism.

## Main results

* `Homeomorph.induces_id_one_of_homotopic`: homeomorphisms homotopic to the identity act so.
* `Homeomorph.Induces.change_base`: the condition does not depend on the base point.
* `Homeomorph.Induces.push_surjective`: it passes along maps that are onto on fundamental groups.
-/

open FundamentalGroup

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X ≃ₜ X} {x : X}

/-- A homeomorphism homotopic to the identity acts as an inner automorphism. -/
theorem induces_id_one_of_homotopic
    (h : ContinuousMap.Homotopic (f : C(X, X)) (ContinuousMap.id X)) :
    f.Induces (MonoidHom.id (FundamentalGroup X x)) 1 :=
  (induces_one (θ := MonoidHom.id (FundamentalGroup X x))).of_homotopic h

/-- An inner action at one point is an inner action at every point joined to it. -/
theorem Induces.change_base (hf : f.Induces (MonoidHom.id (FundamentalGroup X x)) 1) {y : X}
    (s : Path x y) : f.Induces (MonoidHom.id (FundamentalGroup X y)) 1 := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨((s.map f.continuous).symm.trans p).trans s, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := (fundamentalGroupMulEquivOfPath s).surjective z
  show fundamentalGroupMulEquivOfPath s w = _
  rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_trans,
    MonoidHom.id_apply, map_fundamentalGroupMulEquivOfPath]
  exact congrArg (fundamentalGroupMulEquivOfPath s)
    ((hp w).trans (congrArg (fundamentalGroupMulEquivOfPath p)
      (fundamentalGroupMulEquivOfPath_symm_apply _ _).symm))

/-- An inner action passes along a map that is onto on fundamental groups. -/
theorem Induces.push_surjective {k : C(X, Y)} {f' : Y ≃ₜ Y} (hk : ∀ a, f' (k a) = k (f a))
    (hs : Function.Surjective (map k x))
    (hf : f.Induces (MonoidHom.id (FundamentalGroup X x)) 1) :
    f'.Induces (MonoidHom.id (FundamentalGroup Y (k x))) 1 := by
  obtain ⟨p, hp⟩ := hf.push hk
  refine ⟨p, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := hs z
  exact hp w

end Homeomorph
