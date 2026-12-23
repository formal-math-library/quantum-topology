import Canon.TangleGeneral.DimensionOne.Proofs.UniversalExtensions
import Canon.TangleGeneral.Generation.Proofs.SignedProjection

/-!
# Signed turns over turns

A constant sign is a section of forgetting the sign of turns with smooth starting directions, and
every vertex has one.  So a component of configurations over the turns has all its lifts in given
components exactly when its two lifts with a constant sign are among them.

## Main definitions

* `TangleGeneral.DimensionOne.withSign`: a constant sign.

## Main results

* `TangleGeneral.DimensionOne.classesBelow_forgetSign`: the components below, by the two signs.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherBord HigherTangle HigherCat
open TangleGeneral.Generation (Turn smoothTurnSet smoothSignedTurnSet forgetSign)

noncomputable section

namespace TangleGeneral.DimensionOne

variable (r k : ℕ)

/-- **A constant sign**, a section of forgetting it. -/
def withSign (b : Bool) :
    (smoothTurnSet r k : SSet.{0}) ⟶ (smoothSignedTurnSet r k : SSet.{0}) where
  app L := ↾fun z ↦ ⟨(show C(ExtSimplex L.unop.len, Turn r k) from z.1).prodMk
    (ContinuousMap.const _ b), z.2⟩
  naturality _ _ _ := rfl

/-- Forgetting a chosen sign gives the turn back. -/
@[reassoc (attr := simp)]
theorem withSign_forgetSign (b : Bool) : withSign r k b ≫ forgetSign r k = 𝟙 _ :=
  rfl

/-- Every vertex has a constant sign. -/
theorem exists_withSign_eq (z : (smoothSignedTurnSet r k : SSet.{0}) _⦋0⦌) :
    ∃ b, (withSign r k b).app _ ((forgetSign r k).app _ z) = z :=
  ⟨((show C(ExtSimplex 0, Turn r k × Bool) from z.1) (ExtSimplex.vertex 0)).2,
    Subtype.ext (ContinuousMap.ext fun s ↦ by
      rw [ExtSimplex.eq_vertex_zero s]
      rfl)⟩

variable {r k} {Q : SSet.{0}}

/-- The configurations over the turns, lifted with a constant sign. -/
abbrev signLift (π : Q ⟶ (smoothTurnSet r k : SSet.{0})) (b : Bool) :
    Q ⟶ pullback (forgetSign r k) π :=
  pullback.lift (π ≫ withSign r k b) (𝟙 Q) (by simp)

/-- **The components below, by the two signs**: all components over one of configurations over
the turns are in `E` exactly when both its lifts with a constant sign are. -/
theorem classesBelow_forgetSign (π : Q ⟶ (smoothTurnSet r k : SSet.{0}))
    (E : Set (SSet.π₀ (pullback (forgetSign r k) π : SSet.{0}))) :
    classesBelow (pullback.snd (forgetSign r k) π) E =
      ⋂ b, SSet.mapπ₀ (signLift π b) ⁻¹' E := by
  ext c
  refine ⟨fun h ↦ Set.mem_iInter.2 fun b ↦ preimage_classesBelow_subset
    (pullback.snd (forgetSign r k) π) E ?_, fun h ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective c
    rw [Set.mem_preimage, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
      pullback.lift_snd]
    exact h
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective d
    obtain ⟨b, hb⟩ := exists_withSign_eq r k ((pullback.fst (forgetSign r k) π).app _ q)
    refine hd ?_
    have h' := Set.mem_iInter.1 h b
    rw [Set.mem_preimage, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
    have e : SSet.const (X := Δ[0]) q = SSet.const (X := Δ[0]) q ≫
        pullback.snd (forgetSign r k) π ≫ signLift π b := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, ← pullback.condition_assoc]
        simp only [SSet.const_comp, NatTrans.comp_app_apply]
        rw [hb]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.comp_id]
    have := congrArg SSet.yonedaEquiv e
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const,
      NatTrans.comp_app_apply] at this
    rw [this]
    exact h'

end TangleGeneral.DimensionOne
