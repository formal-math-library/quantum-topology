import Canon.Lemmas.Links2.GraphHomology.Examples
import Canon.Lemmas.Links2.GraphHomology.Map
import Canon.Published2.GraphHomology.Closed

/-!
# Tests of the first homology of the closed surface of a fat graph
-/

namespace Published2.GraphHomology.ClosedSanity

variable {V L : Type*} {R : Type*} [CommRing R] {Γ : FatGraph V L}

/-- The face whose boundary walk runs along the link `true` of a loop on the sphere has this link as
its boundary. -/
theorem faceBoundary_sphereLoop (a : FatGraph.Face sphereLoop → ℚ)
    (h : a (FatGraph.faceOf sphereLoop true) = 1) (h' : a (FatGraph.faceOf sphereLoop false) = 0) :
    (faceBoundary ℚ sphereLoop a).1 true = 1 := by
  change a (FatGraph.faceOf sphereLoop true) - a (FatGraph.faceOf sphereLoop false) = 1
  rw [h, h', sub_zero]

/-- The sphere has no homology of degree one. -/
theorem subsingleton_sphereLoop : Subsingleton (ClosedHomology ℚ sphereLoop) := by
  classical
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun c _ => ?_)
  have hc := mem_cycles_of_unit.1 c.2
  refine ⟨fun F => if F = FatGraph.faceOf sphereLoop true then c.1 true else 0,
    Subtype.ext (funext fun i => ?_)⟩
  have h1 : c.1 false = -c.1 true := hc true
  change (if FatGraph.faceOf sphereLoop i = _ then c.1 true else 0) -
    (if FatGraph.faceOf sphereLoop (!i) = _ then c.1 true else 0) = c.1 i
  cases i <;> simp [faceOf_sphereLoop_ne.symm, h1]

/-- The two loops on the torus bound one face, whose boundary is zero. -/
theorem faceBoundary_torusLoops : faceBoundary ℚ torusLoops = 0 :=
  LinearMap.ext fun a => Subtype.ext (funext fun i => by
    change a (FatGraph.faceOf torusLoops i) - a _ = 0
    rw [faceOf_torusLoops i, sub_self])

/-- The first homology of the torus has the dimension two. -/
theorem finrank_torusLoops : Module.finrank ℚ (ClosedHomology ℚ torusLoops) = 2 := by
  rw [(Submodule.quotEquivOfEqBot _ (LinearMap.range_eq_bot.2 faceBoundary_torusLoops)).finrank_eq,
    (torusCycles ℚ).finrank_eq, Module.finrank_fin_fun]

/-- A map of fat graphs acts on the class of a cycle by its action on the cycle. -/
theorem closedMap_mk {W K : Type*} {Δ : FatGraph W K}
    (f : GraphMap Γ.toLinkGraph Δ.toLinkGraph)
    (h : LinearMap.range (faceBoundary R Γ) ≤
      (LinearMap.range (faceBoundary R Δ)).comap (cycleMap R f)) (c : cycles R Γ.toLinkGraph) :
    closedMap R f h (Submodule.Quotient.mk c) = Submodule.Quotient.mk (cycleMap R f c) :=
  rfl

/-- A twist of the torus along the first loop takes the second loop, with the coordinates `(0, 1)`,
to the sum of both, with the coordinates `(1, 1)`. -/
theorem closedMap_torusTwist : ∃ h, closedMap ℚ (Γ := torusLoops) (Δ := torusLoops) torusTwist h
    (Submodule.Quotient.mk ((torusCycles ℚ).symm ![0, 1])) =
      Submodule.Quotient.mk ((torusCycles ℚ).symm ![1, 1]) := by
  refine ⟨by rw [faceBoundary_torusLoops, LinearMap.range_zero]; exact bot_le, ?_⟩
  have h1 : ∀ k, (cycleMap ℚ torusTwist ((torusCycles ℚ).symm ![0, 1])).1 k =
      ∑ e, (![0, 1, -0, -1] : Fin 4 → ℚ) e * (torusTwist.onEdge e).count k := fun k => by
    rw [← finsum_eq_sum_of_fintype]
    change ∑ᶠ e, _ = _
    congr!
  rw [closedMap_mk]
  congr 1
  refine (LinearEquiv.eq_symm_apply _).2 (funext fun i => ?_)
  change ![_, _] i = _
  rw [h1, h1]
  fin_cases i <;> simp [Fin.sum_univ_four, torusTwist]

end Published2.GraphHomology.ClosedSanity
