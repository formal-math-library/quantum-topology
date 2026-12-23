/-
The geometric braid of a loop of configurations of the plane.
-/
import Canon.Braid.PlaneBraid
import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.ConfigurationSpace.Covering
import Canon.Published3.ConfigurationSpace.StrandLoop

/-!
# The geometric braid of a loop of configurations

The graph of a loop of unordered configurations of `n` points of the plane, based at the points
`1, …, n`, is a geometric braid: the points of the configurations trace out its strands.  Homotopic
loops have homotopic braids and consecutive loops give stacked braids, so this is a homomorphism
from the fundamental group of the configuration space to the group of geometric braids.

* `Published3.loopBraid γ`: the geometric braid of the loop `γ`.
* `Published3.loopBraidHom n`: the homomorphism on the fundamental group.
-/

open Function MulOpposite unitInterval
open Braid

noncomputable section

namespace Published3

variable {n : ℕ}

/-- The graph of a path of configurations is swept out by the entries of a lift to ordered
configurations. -/
theorem strandGraph_eq_loopGraph {γ : Path (planeBase n) (planeBase n)}
    {Γ : I → TopCat.configurationSpace (Fin n) ℂ}
    (h : ∀ t, UnorderedConfigurationSpace.mk (Γ t) = γ t) :
    strandGraph (fun i t => (Γ t).1 i) = loopGraph γ := by
  ext ⟨z, t⟩
  show (∃ i, (Γ t).1 i = z) ↔ z ∈ configurationPoints (γ t)
  rw [← h t]
  rfl

/-- The entries of a lift of a loop at `{1, …, n}` are the strands of a geometric braid. -/
theorem isStrandFamily_lift {γ : Path (planeBase n) (planeBase n)}
    {Γ : I → TopCat.configurationSpace (Fin n) ℂ} (hΓ : Continuous Γ)
    (h : ∀ t, UnorderedConfigurationSpace.mk (Γ t) = γ t) :
    IsStrandFamily fun i t => (Γ t).1 i := by
  have hends : ∀ w : TopCat.configurationSpace (Fin n) ℂ,
      UnorderedConfigurationSpace.mk w = planeBase n → Set.range w.1 = braidEnds n := by
    intro w hw
    obtain ⟨τ, hτ⟩ := UnorderedConfigurationSpace.mk_eq_mk_iff.1 hw.symm
    rw [hτ]
    exact τ.surjective.range_comp _
  exact ⟨fun i => (UnorderedConfigurationSpace.continuous_entry i).comp hΓ, fun t => (Γ t).2,
    hends _ ((h 0).trans γ.source), hends _ ((h 1).trans γ.target)⟩

/-- The **geometric braid of a loop** of unordered configurations of `n` points of the plane, based
at `{1, …, n}`: its underlying subset of `ℂ × [0, 1]` is the graph of the loop, the set of the pairs
of a point and a time such that the point belongs to the configuration at that time.

See more: birman-brendle-braids-survey p.4
See more: egno-tensor-categories p.215 -/
def loopBraid (γ : Path (planeBase n) (planeBase n)) : PlaneBraid n where
  carrier := loopGraph γ
  exists_strands := by
    have hcov := UnorderedConfigurationSpace.isCoveringMap_mk (ι := Fin n) (M := ℂ)
    have hlift := hcov.liftPath_lifts γ.toContinuousMap (orderedBase n) γ.source
    exact ⟨_, isStrandFamily_lift (hcov.liftPath γ.toContinuousMap (orderedBase n)
      γ.source).continuous (congrFun hlift), strandGraph_eq_loopGraph (congrFun hlift)⟩

/-- Homotopic loops of configurations have homotopic geometric braids. -/
theorem homotopic_loopBraid {γ γ' : Path (planeBase n) (planeBase n)} (h : γ.Homotopic γ') :
    (loopBraid γ).Homotopic (loopBraid γ') := by
  obtain ⟨H⟩ := h
  have hcov := UnorderedConfigurationSpace.isCoveringMap_mk (ι := Fin n) (M := ℂ)
  let Γ₀ := hcov.liftPath γ.toContinuousMap (orderedBase n) γ.source
  have hΓ₀ : ∀ t, UnorderedConfigurationSpace.mk (Γ₀ t) = γ t :=
    congrFun (hcov.liftPath_lifts γ.toContinuousMap (orderedBase n) γ.source)
  let G := hcov.liftHomotopy H.toContinuousMap Γ₀ fun t => by
    show H (0, t) = UnorderedConfigurationSpace.mk (Γ₀ t)
    rw [hΓ₀, H.apply_zero]; rfl
  have hG : ∀ p, UnorderedConfigurationSpace.mk (G p) = H p := congrFun (hcov.liftHomotopy_lifts ..)
  refine ⟨fun i p => (G p).1 i, fun i =>
    (UnorderedConfigurationSpace.continuous_entry i).comp G.continuous, fun s => ?_, ?_, ?_⟩
  · exact isStrandFamily_lift (γ := H.eval s) (G.continuous.comp (by fun_prop)) fun t => hG (s, t)
  · exact strandGraph_eq_loopGraph fun t => (hG (0, t)).trans (H.apply_zero t)
  · exact strandGraph_eq_loopGraph fun t => (hG (1, t)).trans (H.apply_one t)

/-- The geometric braid of one loop followed by another is the first braid with the second stacked
on it. -/
theorem loopBraid_trans (γ γ' : Path (planeBase n) (planeBase n)) :
    loopBraid (γ.trans γ') = (loopBraid γ).stack (loopBraid γ') := by
  refine PlaneBraid.ext (Set.ext fun ⟨z, t⟩ => ?_)
  show z ∈ configurationPoints (γ.trans γ' t) ↔
    if (t : ℝ) ≤ 1 / 2 then z ∈ configurationPoints (γ (PlaneBraid.firstHalf t))
      else z ∈ configurationPoints (γ' (PlaneBraid.secondHalf t))
  rw [Path.trans_apply, PlaneBraid.firstHalf, PlaneBraid.secondHalf]
  split_ifs with ht
  · rw [Set.projIcc_of_mem _ ((mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩)]
  · rw [Set.projIcc_of_mem _ (two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩)]

/-- The homomorphism from the fundamental group of the space of unordered configurations of `n`
points of the plane to the group of geometric braids on `n` strands that sends the class of a loop
to the class of its graph.

See more: birman-brendle-braids-survey p.4
See more: egno-tensor-categories p.215 -/
def loopBraidHom (n : ℕ) : ConfigBraidGroup n →* PlaneBraidGroup n where
  toFun x := Quotient.lift (fun γ => PlaneBraidGroup.mk (loopBraid γ))
    (fun _ _ h => PlaneBraidGroup.mk_eq_mk_iff.2 (homotopic_loopBraid h)) (FundamentalGroup.toPath x.unop)
  map_one' := congrArg PlaneBraidGroup.mk (PlaneBraid.ext rfl)
  map_mul' := by
    rintro ⟨x⟩ ⟨y⟩
    induction x using Quotient.inductionOn with | _ γ
    induction y using Quotient.inductionOn with | _ γ'
    exact congrArg PlaneBraidGroup.mk (loopBraid_trans γ γ')

end Published3
