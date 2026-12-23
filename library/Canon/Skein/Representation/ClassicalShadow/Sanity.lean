import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Skein.LoopTrace

/-!
# Tests for the trace of a loop at a point of the character variety

The trivial character gives every loop the trace `2`; a diagonal representation of the
fundamental group of the circle gives the identity loop the trace `2 + 1/2`, and no other; at
any character a loop has at most one trace.
-/

noncomputable section

open scoped MatrixGroups

namespace Skein.ClassicalShadowSanity

/-- At the trivial character every loop has trace `2`. -/
theorem hasLoopTrace_mk_one {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (ℓ : C(Circle, X)) :
    HasLoopTrace (sl2CharacterVariety.mk (1 : PathConnectedSpace.FundamentalGroup X →* SL(2, ℂ)))
      ℓ 2 := by
  refine (hasLoopTrace_mk_iff 1 ℓ 2).2 ⟨(PathConnectedSpace.joined _ _).somePath, ?_⟩
  simp

/-- A loop has at most one trace at a character. -/
theorem hasLoopTrace_eq {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {r : sl2CharacterVarietyOfSpace X} {ℓ : C(Circle, X)} {c c' : ℂ} (h : HasLoopTrace r ℓ c)
    (h' : HasLoopTrace r ℓ c') : c = c' :=
  hasLoopTrace_unique h h'

/-- At the character of a representation every loop has exactly one trace, and every path from
the base point computes it. -/
theorem hasLoopTrace_mk_iff_forall {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (ρ : PathConnectedSpace.FundamentalGroup X →* SL(2, ℂ)) (ℓ : C(Circle, X)) (c : ℂ) :
    HasLoopTrace (sl2CharacterVariety.mk ρ) ℓ c ↔
      ∀ p : Path (PathConnectedSpace.nonempty (X := X)).some (ℓ 1),
        (ρ (FundamentalGroup.Concat.mk ((p.trans ℓ.circleLoop).trans p.symm)) :
          Matrix (Fin 2) (Fin 2) ℂ).trace = c :=
  ⟨fun h p => hasLoopTrace_unique ((hasLoopTrace_mk_iff ρ ℓ _).2 ⟨p, rfl⟩) h,
    fun h => (hasLoopTrace_mk_iff ρ ℓ c).2
      ⟨(PathConnectedSpace.joined _ _).somePath, h _⟩⟩

/-- The diagonal matrix with entries `2` and `1/2`. -/
def diagTwo : SL(2, ℂ) :=
  ⟨!![2, 0; 0, 1 / 2], by simp [Matrix.det_fin_two]⟩

/-- The winding number as a homomorphism on the fundamental group of the circle. -/
def winding : PathConnectedSpace.FundamentalGroup Circle →* Multiplicative ℤ where
  toFun g := Circle.fundamentalGroupEquiv _ g.unop
  map_one' := map_one _
  map_mul' g h := by rw [MulOpposite.unop_mul, map_mul, mul_comm]

/-- The representation that sends the loop once around the circle to `diagTwo`. -/
def circleRep : PathConnectedSpace.FundamentalGroup Circle →* SL(2, ℂ) :=
  (zpowersHom SL(2, ℂ) diagTwo).comp winding

/-- The based identity loop of the circle winds once, whichever path bases it. -/
theorem winding_id_loop (p : Path (PathConnectedSpace.nonempty (X := Circle)).some
    ((ContinuousMap.id Circle) 1)) :
    winding (FundamentalGroup.Concat.mk
      ((p.trans (ContinuousMap.id Circle).circleLoop).trans p.symm)) = Multiplicative.ofAdd 1 := by
  change Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((p.trans (ContinuousMap.id Circle).circleLoop).trans p.symm))) = _
  rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((p.trans (ContinuousMap.id Circle).circleLoop).trans p.symm)) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p.symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (ContinuousMap.id Circle).circleLoop)) from ?_]
  · rw [Circle.fundamentalGroupEquiv_mulEquivOfPath]
    exact (Circle.fundamentalGroupEquiv_apply_eq_iff _
      ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ (fun t => rfl) 1).2 (by simp)
  · simp only [FundamentalGroup.fundamentalGroupMulEquivOfPath, FundamentalGroup.fromPath,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [CategoryTheory.Iso.conj_apply]
    change _ = (Path.Homotopic.Quotient.mk p.symm).symm.trans
      ((Path.Homotopic.Quotient.mk (ContinuousMap.id Circle).circleLoop).trans
        (Path.Homotopic.Quotient.mk p.symm))
    rw [← Path.Homotopic.Quotient.mk_symm p.symm, Path.symm_symm,
      Path.Homotopic.Quotient.mk_symm]

/-- At the character of `circleRep` the identity loop has trace `2 + 1/2`, and only that. -/
theorem hasLoopTrace_circleRep_iff (c : ℂ) :
    HasLoopTrace (sl2CharacterVariety.mk circleRep) (ContinuousMap.id Circle) c ↔
      c = 2 + 1 / 2 := by
  have key : ∀ p : Path (PathConnectedSpace.nonempty (X := Circle)).some
      ((ContinuousMap.id Circle) 1),
      (circleRep (FundamentalGroup.Concat.mk
        ((p.trans (ContinuousMap.id Circle).circleLoop).trans p.symm)) :
          Matrix (Fin 2) (Fin 2) ℂ).trace = 2 + 1 / 2 := by
    intro p
    rw [circleRep, MonoidHom.comp_apply, winding_id_loop, zpowersHom_apply, toAdd_ofAdd,
      zpow_one]
    simp [diagTwo, Matrix.trace_fin_two]
  rw [hasLoopTrace_mk_iff]
  exact ⟨fun ⟨p, hp⟩ => by rw [← hp, key p],
    fun h => ⟨(PathConnectedSpace.joined _ _).somePath, by rw [key, h]⟩⟩

/-- At the character of `circleRep` the identity loop does not have the trace of the trivial
matrix. -/
theorem not_hasLoopTrace_circleRep_two :
    ¬ HasLoopTrace (sl2CharacterVariety.mk circleRep) (ContinuousMap.id Circle) 2 := by
  rw [hasLoopTrace_circleRep_iff]
  norm_num

/-- Some representation of the fundamental group of the circle gives the identity loop the trace
`2 + 1/2`. -/
theorem exists_hasLoopTrace_two_add_half :
    ∃ ρ : PathConnectedSpace.FundamentalGroup Circle →* SL(2, ℂ),
      HasLoopTrace (sl2CharacterVariety.mk ρ) (ContinuousMap.id Circle) (2 + 1 / 2) :=
  ⟨circleRep, (hasLoopTrace_circleRep_iff _).2 rfl⟩

end Skein.ClassicalShadowSanity

end
