import Canon.Subfactor.Witnesses.GroupSubgroupExamples
import Canon.Lemmas.VonNeumann.UnitaryTransfer

/-!
# Group–subgroup subfactors in every universe

A Hilbert space in the lowest universe is unitarily equivalent to one in any universe, and the
conjugation carries a hyperfinite factor of type II₁ with an outer action and its fixed point
algebras along. So for every finite group `G` and subgroup `S` there is, in every universe, a
hyperfinite factor of type II₁ with an outer action of `G`, and a group–subgroup subfactor
`R ^ G ⊆ R ^ S`.

## Main results

* `SmallIndexSubfactors.exists_unitary_universe`
* `SmallIndexSubfactors.exists_hyperfinite_outerAction`
* `SmallIndexSubfactors.exists_fixedPoint_groupSubgroupSubfactor`
-/

open Subfactor

universe u

namespace SmallIndexSubfactors

/-- A Hilbert space in the lowest universe is unitarily equivalent to one in any universe: the
square-summable families over the index set of a Hilbert basis, moved to that universe. -/
theorem exists_unitary_universe (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K),
      Nonempty (H ≃ₗᵢ[ℂ] K) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have hv : Orthonormal ℂ fun i : ULift.{u} w => b i.down :=
    b.orthonormal.comp _ ULift.down_injective
  have hsp : ⊤ ≤
      (Submodule.span ℂ (Set.range fun i : ULift.{u} w => b i.down)).topologicalClosure := by
    rw [show (Set.range fun i : ULift.{u} w => b i.down) = Set.range b from
      ULift.down_surjective.range_comp b, b.dense_span]
  exact ⟨_, inferInstance, inferInstance, inferInstance, ⟨(HilbertBasis.mk hv hsp).repr⟩⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Conjugation by a unitary, between corresponding algebras. -/
noncomputable def conjRestrict (e : H ≃ₗᵢ[ℂ] K) {R : VonNeumannAlgebra H}
    {R' : VonNeumannAlgebra K} (hR : ∀ x, e.conjStarAlgEquiv x ∈ R' ↔ x ∈ R) :
    R.toStarSubalgebra ≃⋆ₐ[ℂ] R'.toStarSubalgebra where
  toFun x := ⟨e.conjStarAlgEquiv x, (hR x).2 x.2⟩
  invFun y := ⟨e.symm.conjStarAlgEquiv y, (VonNeumannAlgebra.conj_symm_mem_iff hR y).2 y.2⟩
  left_inv x := Subtype.ext (by
    change e.symm.conjStarAlgEquiv (e.conjStarAlgEquiv x) = x
    rw [← e.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply])
  right_inv y := Subtype.ext (by
    change e.conjStarAlgEquiv (e.symm.conjStarAlgEquiv y) = y
    rw [← e.symm_conjStarAlgEquiv, StarAlgEquiv.apply_symm_apply])
  map_mul' x y := Subtype.ext (map_mul e.conjStarAlgEquiv (x : H →L[ℂ] H) y)
  map_add' x y := Subtype.ext (map_add e.conjStarAlgEquiv (x : H →L[ℂ] H) y)
  map_star' x := Subtype.ext (map_star e.conjStarAlgEquiv (x : H →L[ℂ] H))
  map_smul' c x := Subtype.ext (map_smul e.conjStarAlgEquiv c (x : H →L[ℂ] H))

/-- An action carried along a star-isomorphism. -/
noncomputable def conjugateAction {R : VonNeumannAlgebra H} {R' : VonNeumannAlgebra K}
    (ψ : R.toStarSubalgebra ≃⋆ₐ[ℂ] R'.toStarSubalgebra) {G : Type*} [Group G]
    (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)) :
    G →* (R'.toStarSubalgebra ≃⋆ₐ[ℂ] R'.toStarSubalgebra) where
  toFun g := (ψ.symm.trans (α g)).trans ψ
  map_one' := StarAlgEquiv.ext fun x => by
    change ψ (α 1 (ψ.symm x)) = x
    rw [map_one]
    exact ψ.apply_symm_apply x
  map_mul' g h := StarAlgEquiv.ext fun x => by
    change ψ (α (g * h) (ψ.symm x)) = ψ (α g (ψ.symm (ψ (α h (ψ.symm x)))))
    rw [map_mul, ψ.symm_apply_apply]
    rfl

/-- An action carried along a star-isomorphism is outer if the action was. -/
theorem isOuterAction_conjugateAction {R : VonNeumannAlgebra H} {R' : VonNeumannAlgebra K}
    (ψ : R.toStarSubalgebra ≃⋆ₐ[ℂ] R'.toStarSubalgebra) {G : Type*} [Group G]
    {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)} (hα : IsOuterAction R α) :
    IsOuterAction R' (conjugateAction ψ α) := by
  intro g hg ⟨u, hu, hu', hux⟩
  refine hα g hg ⟨ψ.symm u, ?_, ?_, fun x => EquivLike.injective ψ ?_⟩
  · rw [← map_star, ← map_mul, hu, map_one]
  · rw [← map_star, ← map_mul, hu', map_one]
  · have h := hux (ψ x)
    simp only [conjugateAction, MonoidHom.coe_mk, OneHom.coe_mk, StarAlgEquiv.trans_apply,
      ψ.symm_apply_apply] at h
    rw [h, map_mul, map_mul, map_star, ψ.apply_symm_apply]

/-- Every finite group acts outerly, in every universe, on a hyperfinite factor of type II₁, and
every set of elements has a fixed point algebra. -/
theorem exists_hyperfinite_outerAction (G : Type) [Group G] [Finite G] :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (R : VonNeumannAlgebra K) (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)),
      R.IsIIOneFactor ∧ R.IsHyperfiniteB ∧ IsOuterAction R α ∧
        ∀ S : Set G, ∃ P, IsFixedPointAlgebra R α S P := by
  obtain ⟨α, hα, hfix⟩ := GroupVonNeumann.exists_isOuterAction_groupVN_finitaryPerm G
  have hhyp : (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm).IsHyperfiniteB :=
    ⟨_, GroupVonNeumann.groupSpan_permBelow_mono,
      GroupVonNeumann.finiteDimensional_groupSpan_permBelow,
      GroupVonNeumann.image_ofCLM_groupVN_finitaryPerm⟩
  obtain ⟨K, _, _, _, ⟨e⟩⟩ :=
    exists_unitary_universe.{u} (GroupVonNeumann.GroupL2 (Equiv.Perm ℕ))
  obtain ⟨R', hR'⟩ := VonNeumannAlgebra.exists_map_conj e
    (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm)
  have hmem := VonNeumannAlgebra.conj_mem_iff_of_coe_eq hR'
  let ψ := conjRestrict e hmem
  refine ⟨K, inferInstance, inferInstance, inferInstance, R', conjugateAction ψ α,
    GroupVonNeumann.isIIOneFactor_groupVN_finitaryPerm.conj hmem, hhyp.conj hmem,
    isOuterAction_conjugateAction ψ hα, fun S => ?_⟩
  obtain ⟨P, hP⟩ := hfix S
  obtain ⟨P', hP'⟩ := VonNeumannAlgebra.exists_map_conj e P
  have hmP := VonNeumannAlgebra.conj_mem_iff_of_coe_eq hP'
  refine ⟨P', VonNeumannAlgebra.conj_le hmem hmP hP.1, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := EquivLike.surjective ψ y
  refine ((hmP x.1).trans (hP.2 x)).trans (forall₂_congr fun g _ => ?_)
  change _ ↔ ψ (α g (ψ.symm (ψ x))) = ψ x
  rw [ψ.symm_apply_apply]
  exact (EquivLike.injective ψ).eq_iff.symm

/-- In every universe, every finite group `G` with a subgroup `S` gives a group–subgroup
subfactor `R ^ G ⊆ R ^ S` of a hyperfinite factor `R` of type II₁, given with its action. -/
theorem exists_fixedPoint_groupSubgroupSubfactor (G : Type) [Group G] [Finite G]
    (S : Subgroup G) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (R P Q : VonNeumannAlgebra K) (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)),
      R.IsIIOneFactor ∧ R.IsHyperfiniteB ∧ IsOuterAction R α ∧
        IsFixedPointAlgebra R α Set.univ P ∧ IsFixedPointAlgebra R α (S : Set G) Q ∧
        IsGroupSubgroupSubfactor P Q S.index := by
  obtain ⟨K, _, _, _, R, α, hR, hhyp, hα, hfix⟩ := exists_hyperfinite_outerAction.{u} G
  obtain ⟨P, hP⟩ := hfix Set.univ
  obtain ⟨Q, hQ⟩ := hfix S
  have hPQ : P ≤ Q := fun x hx => (hQ.2 ⟨x, hP.1 hx⟩).2 fun g _ =>
    (hP.2 ⟨x, hP.1 hx⟩).1 hx g trivial
  exact ⟨K, inferInstance, inferInstance, inferInstance, R, P, Q, α, hR, hhyp, hα, hP, hQ,
    hPQ, G, inferInstance, inferInstance, S, K, inferInstance, inferInstance, inferInstance,
    R, P, Q, α, rfl, hR, hhyp, hα, hP, hQ, StarAlgEquiv.refl ℂ _, fun _ => Iff.rfl⟩

end SmallIndexSubfactors
