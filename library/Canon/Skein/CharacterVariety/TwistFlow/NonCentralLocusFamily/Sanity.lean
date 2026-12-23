import Canon.Skein.CharacterVariety.TwistFlow.NonCentralLocusFamily

noncomputable section

local notation "E²" => EuclideanSpace ℝ (Fin 2)
local notation "SU₂" => Matrix.specialUnitaryGroup (Fin 2) ℂ

namespace Skein

variable {S : Type} [TopologicalSpace S] [ChartedSpace E² S]

/-- `M°(Σ)` is, by definition, the intersection `⋂ i, M°_{C i}` over which `GoldmanTorusAction`
is stated.
Catalogue: qt-def-goldman-torus-action-action-angle-torus-for-the-su-2-moduli. -/
theorem nonCentralLocusFamily_eq_iInter {ι : Type*} (C : ι → ClosedCurve S) :
    nonCentralLocusFamily C = ⋂ i, nonCentralLocus (C i) :=
  rfl

/-- The torus action of `GoldmanTorusAction` takes its values in `nonCentralLocusFamily C`: the
action's codomain `⋂ i, nonCentralLocus (C i)` is that set (by `rfl` unfolding).
Catalogue: qt-def-goldman-torus-action-action-angle-torus-for-the-su-2-moduli. -/
theorem GoldmanTorusAction.act_mem_nonCentralLocusFamily {ι : Type*} [DecidableEq ι] [Finite ι]
    {C : ι → ClosedCurve S} {σ : ∀ i, SplitSurface S (Set.range (C i))}
    {Φ : ∀ i, GoldmanTwistFlow (C i) (σ i)} (A : GoldmanTorusAction Φ)
    (t : ι → AddCircle (1 : ℝ)) (x : ⋂ i, nonCentralLocus (C i)) :
    (A.act t x : FlatSU2Moduli S) ∈ nonCentralLocusFamily C :=
  (A.act t x).2

/-- Membership of a class in `M°(Σ)` is read off any representative: its holonomy around every
curve `C i` is not central.
Catalogue: qt-def-goldman-torus-action-action-angle-torus-for-the-su-2-moduli. -/
theorem mk_mem_nonCentralLocusFamily_iff {ι : Type*} (C : ι → ClosedCurve S)
    (E : FlatSU2Bundle S) :
    (⟦E⟧ : FlatSU2Moduli S) ∈ nonCentralLocusFamily C ↔
      ∀ i, E.holonomy (Canon.Skein.loopPath (C i)) ∉
        Subtype.val '' (Subgroup.center SU₂ : Set SU₂) := by
  rw [nonCentralLocusFamily, Set.mem_iInter]
  refine forall_congr' fun i => ⟨fun h => h E rfl, fun hE F hF hFc => hE ?_⟩
  obtain ⟨z, hz, hzF⟩ := hFc
  obtain ⟨η⟩ := Quotient.exact hF
  have h := η.hom.naturality (FundamentalGroupoid.fromPath
    (Path.Homotopic.Quotient.mk (Canon.Skein.loopPath (C i))))
  simp only [CategoryTheory.SingleObj.comp_as_mul] at h
  have key : ∀ a b c : SU₂, c * b = a * c → b ∈ Subgroup.center SU₂ → a ∈ Subgroup.center SU₂ := by
    intro a b c hcb hb
    rw [Subgroup.mem_center_iff] at hb ⊢
    have hab : a = b := mul_right_cancel (hcb.symm.trans (hb c))
    intro g; rw [hab]; exact hb g
  rw [Subtype.val_injective (hzF.trans rfl)] at hz
  exact ⟨_, key _ _ _ h hz, rfl⟩

/-- For the one-curve family, `M°(Σ)` is the single-curve set `M°_C`.
Catalogue: qt-def-goldman-torus-action-action-angle-torus-for-the-su-2-moduli. -/
theorem nonCentralLocusFamily_unique (C : ClosedCurve S) :
    nonCentralLocusFamily (fun _ : Unit => C) = nonCentralLocus C :=
  Set.iInter_const _

/-- For the empty family, `M°(Σ)` is all of `M(Σ)`.
Catalogue: qt-def-goldman-torus-action-action-angle-torus-for-the-su-2-moduli. -/
theorem nonCentralLocusFamily_of_isEmpty {ι : Type*} [IsEmpty ι] (C : ι → ClosedCurve S) :
    nonCentralLocusFamily C = Set.univ :=
  Set.iInter_of_empty _

/-- For a nonempty family, the trivial flat bundle (holonomy `1`, central) is not in `M°(Σ)`.
Catalogue: qt-def-goldman-torus-action-action-angle-torus-for-the-su-2-moduli. -/
theorem trivial_not_mem_nonCentralLocusFamily {ι : Type*} [Nonempty ι] (C : ι → ClosedCurve S) :
    (⟦(CategoryTheory.Functor.const (FundamentalGroupoid S)).obj
        (CategoryTheory.SingleObj.star SU₂)⟧ : FlatSU2Moduli S) ∉ nonCentralLocusFamily C := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact Set.mem_iInter.1 h i _ rfl ⟨1, Subgroup.one_mem _, rfl⟩

end Skein

