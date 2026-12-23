import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CylinderSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelIn
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelUnion
import Canon.Other.Proofs.TQFT.NonSemisimple.GradedStateSpace

/-!
# Maps of state spaces induced by relabellings

For a pairing by the invariant of closed composites, the mapping cylinder of a relabelling
induces a map of graded state spaces, which takes the class of a state to that of the relabelled
state. Two states on whose values the iterates of the relabelling act by different factors show
that the corresponding power of the map is no scalar.

Existence and uniqueness of composites and of the values are hypotheses here.

## Main results

* `Canon.exists_isStatePairing`, `Canon.IsStatePairing.apply_relabel`;
* `Canon.IsStatePairing.exists_isGradedStateSpaceMap_relabel`;
* `Canon.IsGradedStateSpaceMap.pow_ne_smul_id`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- A pairing by the invariant of the closed composites exists when these composites exist, are
unique and have one value each, the same on diffeomorphic ones. -/
theorem exists_isStatePairing
    (hC : ∀ (S : DecoratedSurface r) (W : DecoratedCobordism (empty r) S)
      (N : DecoratedCobordism S (empty r)), ∃ C, IsComposite W N C)
    (hU : ∀ (S : DecoratedSurface r) (W : DecoratedCobordism (empty r) S)
      (N : DecoratedCobordism S (empty r)) C C',
        IsComposite W N C → IsComposite W N C' → C.IsDiffeomorphic C')
    (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
    (hI : ∀ (C C' : DecoratedCobordism (empty r) (empty r)) z,
      C.IsDiffeomorphic C' → C.IsZValue z → C'.IsZValue z) :
    ∃ P : StatePairing r, IsStatePairing P := by
  choose C hC using hC
  choose z hz using fun C ↦ (hZ C).exists
  exact ⟨fun S N W ↦ z (C S W N), fun S N W ↦ ⟨⟨_, hC S W N⟩, fun C' h ↦
    hI _ _ _ (hU S W N _ _ (hC S W N) h) (hz _)⟩⟩

variable {P : StatePairing r}

/-- The value on a test and a state depends only on their diffeomorphism classes. -/
theorem IsStatePairing.eq_of_isDiffeomorphic (hP : IsStatePairing P)
    (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z) {S : DecoratedSurface r}
    {W W' : DecoratedCobordism (empty r) S} {N N' : DecoratedCobordism S (empty r)}
    (hW : W.IsDiffeomorphic W') (hN : N.IsDiffeomorphic N') : P S N W = P S N' W' := by
  obtain ⟨⟨C, hC⟩, h⟩ := hP S N W
  exact (hZ C).unique (h C hC)
    ((hP S N' W').2 C (hC.of_isDiffeomorphic hW hN (isDiffeomorphic_refl C)))

/-- A test sees a relabelled state as the relabelled test sees the state. -/
theorem IsStatePairing.apply_relabel (hP : IsStatePairing P)
    (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
    {S T : DecoratedSurface r}
    (L : Relabelling S T) (W : DecoratedCobordism (empty r) S)
    (N : DecoratedCobordism T (empty r)) :
    P T N (W.relabel L) = P S (N.relabelIn L) W := by
  obtain ⟨⟨C, hC⟩, h⟩ := hP S (N.relabelIn L) W
  exact (hZ C).unique ((hP T N _).2 C (hC.relabel_left L)) (h C hC)

/-- The cylinder of a relabelling induces a map of state spaces, which relabels the states. -/
theorem IsStatePairing.exists_isStateSpaceMap_relabel (hP : IsStatePairing P)
    (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
    (hU : ∀ (S T : DecoratedSurface r) (W : DecoratedCobordism (empty r) S)
      (M : DecoratedCobordism S T) C C',
        IsComposite W M C → IsComposite W M C' → C.IsDiffeomorphic C')
    {S T : DecoratedSurface r} (L : Relabelling S T) :
    ∃ f, IsStateSpaceMap P (S.identityCylinder.relabel L) f ∧
      ∀ W, f (universalSpace.vector (P S) W) = universalSpace.vector (P T) (W.relabel L) := by
  refine ⟨universalSpace.map (fun W ↦ W.relabel L)
      fun N ↦ ⟨N.relabelIn L, fun W ↦ hP.apply_relabel hZ L W N⟩,
    fun W ↦ ⟨⟨_, isComposite_relabel_identityCylinder W L⟩, fun V hV ↦ ?_⟩,
    fun W ↦ universalSpace.map_vector _ _ W⟩
  rw [universalSpace.map_vector]
  refine universalSpace.ext_evaluate fun N ↦ ?_
  simp only [universalSpace.evaluate_vector]
  exact hP.eq_of_isDiffeomorphic hZ
    (hU S T W _ _ _ (isComposite_relabel_identityCylinder W L) hV) (isDiffeomorphic_refl N)

/-- The cylinder of a relabelling induces a map of graded state spaces. -/
theorem IsStatePairing.exists_isGradedStateSpaceMap_relabel (hP : IsStatePairing P)
    (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
    (hU : ∀ (S T : DecoratedSurface r) (W : DecoratedCobordism (empty r) S)
      (M : DecoratedCobordism S T) C C',
        IsComposite W M C → IsComposite W M C' → C.IsDiffeomorphic C')
    {S T : DecoratedSurface r} (L : Relabelling S T) :
    ∃ F, IsGradedStateSpaceMap P (S.identityCylinder.relabel L) F := by
  classical
  choose f hf _ using fun m : ℤ ↦
    hP.exists_isStateSpaceMap_relabel hZ hU (L.sumRight (gradingSphere r (-m)))
  refine ⟨DirectSum.toModule ℂ ℤ _ fun m ↦ (DirectSum.lof ℂ ℤ _ m).comp (f m), fun m ↦
    ⟨_, _, f m, isIdentity_identityCylinder _,
      (isDisjointUnion_identityCylinder S _).relabel L (L.sumRight _) (fun _ ↦ rfl) fun _ ↦ rfl,
      hf m, fun x ↦ ?_⟩⟩
  simp only [DirectSum.toModule_lof, LinearMap.comp_apply]

variable {S T : DecoratedSurface r}

/-- A map induced by a cylinder whose unions with the sphere cylinders are cylinders of a
relabelling takes a state to the relabelled one. -/
theorem IsGradedStateSpaceMap.apply_relabel (L : Relabelling S T) {M : DecoratedCobordism S T}
    {F : gradedStateSpace P S →ₗ[ℂ] gradedStateSpace P T} (hF : IsGradedStateSpaceMap P M F)
    (hK : ∀ m I K, IsIdentity (S := gradingSphere r (-m)) I → IsDisjointUnion M I K →
      K.IsDiffeomorphic ((S.disjointUnion (gradingSphere r (-m))).identityCylinder.relabel
        (L.sumRight (gradingSphere r (-m)))))
    (m : ℤ) (W : DecoratedCobordism (empty r) (S.disjointUnion (gradingSphere r (-m)))) :
    F (DirectSum.lof ℂ ℤ _ m (universalSpace.vector _ W)) =
      DirectSum.lof ℂ ℤ _ m
        (universalSpace.vector _ (W.relabel (L.sumRight (gradingSphere r (-m))))) := by
  obtain ⟨I, K, f, hI, hu, hf, hFf⟩ := hF m
  rw [hFf]
  exact congrArg _ ((hf W).2 _ ((isComposite_relabel_identityCylinder W _).of_isDiffeomorphic
    (isDiffeomorphic_refl W) (hK m I K hI hu).symm (isDiffeomorphic_refl _)))

/-- If the `n`-th iterate of a relabelling multiplies the values of two states by different
factors, the `n`-th power of the map its cylinder induces is no scalar. -/
theorem IsGradedStateSpaceMap.pow_ne_smul_id (L : Relabelling S S) {M : DecoratedCobordism S S}
    {F : gradedStateSpace P S →ₗ[ℂ] gradedStateSpace P S} (hF : IsGradedStateSpaceMap P M F)
    (hK : ∀ m I K, IsIdentity (S := gradingSphere r (-m)) I → IsDisjointUnion M I K →
      K.IsDiffeomorphic ((S.disjointUnion (gradingSphere r (-m))).identityCylinder.relabel
        (L.sumRight (gradingSphere r (-m)))))
    {n : ℕ} {m : ℤ} {W W' : DecoratedCobordism (empty r) (S.disjointUnion (gradingSphere r (-m)))}
    {N N' : DecoratedCobordism (S.disjointUnion (gradingSphere r (-m))) (empty r)} {ρ ρ' : ℂ}
    (hW : P _ N W ≠ 0) (hW' : P _ N' W' ≠ 0)
    (hn : P _ N ((fun V ↦ V.relabel (L.sumRight (gradingSphere r (-m))))^[n] W) = ρ * P _ N W)
    (hn' : P _ N' ((fun V ↦ V.relabel (L.sumRight (gradingSphere r (-m))))^[n] W') =
      ρ' * P _ N' W')
    (hρ : ρ ≠ ρ') (c : ℂ) : F ^ n ≠ c • LinearMap.id := by
  intro hc
  have hpow : ∀ (j : ℕ) (V : DecoratedCobordism (empty r) (S.disjointUnion (gradingSphere r (-m)))),
      (F ^ j) (DirectSum.lof ℂ ℤ _ m (universalSpace.vector _ V)) =
        DirectSum.lof ℂ ℤ _ m (universalSpace.vector _
          ((fun V ↦ V.relabel (L.sumRight (gradingSphere r (-m))))^[j] V)) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ rfl
    | succ j ih =>
      intro V
      rw [pow_succ', Module.End.mul_apply, ih, hF.apply_relabel L hK,
        Function.iterate_succ_apply' _ j V]
  have key : ∀ (N : DecoratedCobordism (S.disjointUnion (gradingSphere r (-m))) (empty r)) V,
      P _ N ((fun V ↦ V.relabel (L.sumRight (gradingSphere r (-m))))^[n] V) = c * P _ N V := by
    intro N V
    have h := hpow n V
    rw [hc, LinearMap.smul_apply, LinearMap.id_apply, DirectSum.lof_eq_of,
      ← DirectSum.lof_eq_of (R := ℂ), ← map_smul] at h
    have h' := congrArg (universalSpace.evaluate N) (DirectSum.of_injective m h)
    simp only [map_smul, universalSpace.evaluate_vector, smul_eq_mul] at h'
    exact h'.symm
  exact hρ ((mul_right_cancel₀ hW (hn.symm.trans (key N W))).trans
    (mul_right_cancel₀ hW' (hn'.symm.trans (key N' W'))).symm)

end Canon

end
