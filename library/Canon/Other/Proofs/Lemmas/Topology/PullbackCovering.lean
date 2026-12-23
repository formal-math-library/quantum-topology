import Canon.Other.Proofs.Lemmas.Topology.FlowLevel
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Pullbacks of regular coverings

The pullback of a regular covering along a map is a regular covering with the same deck group, and
it is path connected when the map is surjective on fundamental groups and both spaces upstairs and
downstairs are.

## Main results

* `Canon.isQuotientCoveringMap_pullback_fst`
* `Canon.pathConnectedSpace_pullback`
-/

noncomputable section

open Set Topology

namespace Canon

variable {A B E G : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E] [Group G]
  [MulAction G E] {p : E → A}

/-- The deck group acts on the pullback through the second coordinate. -/
@[implicit_reducible] def pullbackMulAction (hp : IsQuotientCoveringMap p G) (r : C(B, A)) :
    MulAction G {y : B × E // r y.1 = p y.2} where
  smul g y := ⟨(y.1.1, g • y.1.2), by rw [hp.map_smul]; exact y.2⟩
  one_smul y := Subtype.ext (Prod.ext rfl (one_smul G y.1.2))
  mul_smul g h y := Subtype.ext (Prod.ext rfl (mul_smul g h y.1.2))

/-- The pullback of a regular covering is a regular covering with the same group. -/
theorem isQuotientCoveringMap_pullback_fst (hp : IsQuotientCoveringMap p G) (r : C(B, A)) :
    letI := pullbackMulAction hp r
    IsQuotientCoveringMap (fun y : {y : B × E // r y.1 = p y.2} => y.1.1) G := by
  let := pullbackMulAction hp r
  have := hp.toContinuousConstSMul
  have hcov := IsCoveringMap.pullback_fst hp.isCoveringMap r
  have hsurj : Function.Surjective fun y : {y : B × E // r y.1 = p y.2} => y.1.1 := fun b =>
    let ⟨e, he⟩ := hp.surjective (r b)
    ⟨⟨(b, e), he.symm⟩, rfl⟩
  refine { toIsQuotientMap :=
             hcov.isLocalHomeomorph.isOpenMap.isQuotientMap hcov.continuous hsurj
           toContinuousConstSMul := ⟨fun g => ?_⟩
           apply_eq_iff_mem_orbit := fun {x y} => ?_
           disjoint := fun y => ?_ }
  · exact ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_const_smul g).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  · refine ⟨fun h => ?_, fun ⟨g, hg⟩ => hg ▸ rfl⟩
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1
      (x.2.symm.trans ((congrArg r h).trans y.2) : p x.1.2 = p y.1.2)
    exact ⟨g, Subtype.ext (Prod.ext h.symm hg)⟩
  · obtain ⟨U, hU, hdis⟩ := hp.disjoint y.1.2
    refine ⟨(fun z => z.1.2) ⁻¹' U,
      (continuous_snd.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hU,
      fun g hg => hdis g ?_⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hgz⟩ := hg
    exact ⟨_, ⟨z.1.2, hz, rfl⟩, hgz⟩

/-- The pullback of a regular covering along a map onto on fundamental groups is path connected,
both spaces being path connected. -/
theorem pathConnectedSpace_pullback (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E]
    [PathConnectedSpace B] (r : C(B, A)) (b₀ : B)
    (hr : Function.Surjective (FundamentalGroup.map r b₀)) :
    PathConnectedSpace {y : B × E // r y.1 = p y.2} := by
  have hcov := hp.isCoveringMap
  obtain ⟨e₀, he₀⟩ := hp.surjective (r b₀)
  -- lifting a path of the base gives a path of the pullback
  have hlift : ∀ (y : {y : B × E // r y.1 = p y.2}) {b : B} (γ : Path y.1.1 b),
      Joined y ⟨(b, hcov.liftPath (r.comp γ.toContinuousMap) y.1.2 (by simp [y.2]) 1), by
        refine ((congrFun (hcov.liftPath_lifts _ _ _) 1).trans ?_).symm; simp⟩ := fun y b γ => by
    have hl := hcov.liftPath_lifts (r.comp γ.toContinuousMap) y.1.2 (by simp [y.2])
    refine ⟨⟨⟨fun t => ⟨(γ t, hcov.liftPath (r.comp γ.toContinuousMap) y.1.2 (by simp [y.2]) t),
      (congrFun hl t).symm⟩, ?_⟩, ?_, ?_⟩⟩
    · exact (γ.continuous.prodMk (ContinuousMap.continuous _)).subtype_mk _
    · exact Subtype.ext (Prod.ext γ.source (hcov.liftPath_zero _ _ _))
    · exact Subtype.ext (Prod.ext γ.target rfl)
  refine ⟨⟨⟨(b₀, e₀), he₀.symm⟩⟩, ?_⟩
  suffices h : ∀ y, Joined y (⟨(b₀, e₀), he₀.symm⟩ : {y : B × E // r y.1 = p y.2}) from
    fun y z => (h y).trans (h z).symm
  intro y
  obtain ⟨e, he, hy⟩ : ∃ (e : E) (he : r b₀ = p e), Joined y ⟨(b₀, e), he⟩ :=
    ⟨_, _, hlift y (PathConnectedSpace.somePath y.1.1 b₀)⟩
  refine hy.trans (Joined.symm ?_)
  -- a loop upstairs over the base point whose image turns `e₀` into `e`
  let γ : Path e₀ e := PathConnectedSpace.somePath e₀ e
  obtain ⟨⟨ℓ⟩, hℓ⟩ := hr (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((γ.map hcov.continuous).cast he₀.symm he)))
  have hhom : (ℓ.map r.continuous).Homotopic ((γ.map hcov.continuous).cast he₀.symm he) :=
    Path.Homotopic.Quotient.exact hℓ
  have hend : hcov.liftPath (r.comp ℓ.toContinuousMap) e₀ (by simp [he₀]) 1 = e := by
    refine (hcov.liftPath_apply_one_eq_of_homotopicRel hhom e₀ (by simp [he₀])
      (by simp [γ, he₀])).trans ?_
    have hcomp : hcov.liftPath ((γ.map hcov.continuous).cast he₀.symm he).toContinuousMap e₀
        (by simp [γ, he₀]) = γ.toContinuousMap :=
      ((hcov.eq_liftPath_iff' _).2 ⟨rfl, γ.source⟩).symm
    exact (congrArg (fun f : C(unitInterval, E) => f 1) hcomp).trans γ.target
  exact (hlift ⟨(b₀, e₀), he₀.symm⟩ ℓ).trans (hend ▸ Joined.refl _)

end Canon

end
