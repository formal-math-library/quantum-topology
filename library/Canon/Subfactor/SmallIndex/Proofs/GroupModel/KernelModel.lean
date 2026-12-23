import Canon.Subfactor.SmallIndex.Proofs.GroupModel.GroupTowerFactor
import Canon.Subfactor.SmallIndex.Proofs.GroupModel.KernelPoints

/-!
# The boxes of a group–subgroup standard invariant as invariant matrices

Let a finite group `G` act transitively on `Fin n` and outerly on a factor `R` of type II₁, let
`P` be the fixed points of `G` and `Q` those of the stabiliser of a point. In every standard
invariant of `P ≤ Q` the box `(0, 2 l)` is the algebra of the invariant matrices on the functions
`Fin l → Fin n`, and the box `(1, 2 l + 1)` that of the invariant matrices on the functions
`Fin (l + 1) → Fin n` that vanish unless the first and the last values agree.

## Main results

* `SmallIndexSubfactors.nonempty_algEquiv_box_even`
* `SmallIndexSubfactors.nonempty_algEquiv_box_odd`
-/

open scoped TensorProduct
open Subfactor TensorTower

universe u v w

namespace SmallIndexSubfactors

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R P Q : VonNeumannAlgebra H} {G : Type v} [Group G] [Finite G]
  {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)} {n : ℕ} [NeZero n]
  [MulAction G (Fin n)] {x₀ : Fin n} {𝔄 : Type w} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
  [StarModule ℂ 𝔄] {Γ : CommutingSquareLattice 𝔄}
  (hα : IsOuterAction R α) (hR : R.IsIIOneFactor) (hP : IsFixedPointAlgebra R α Set.univ P)
  (hQ : IsFixedPointAlgebra R α (MulAction.stabilizer G x₀ : Set G) Q)
  (hx₀ : ∀ y : Fin n, ∃ g : G, g • x₀ = y) (hΓ : IsStandardInvariant P Q Γ)

include hα hR hP hQ hx₀ hΓ in
/-- **The boxes `(0, 2 l)`** are the invariant matrices on the functions `Fin l → Fin n`. -/
theorem nonempty_algEquiv_box_even (l : ℕ) :
    Nonempty (Γ.alg 0 (2 * l) ≃ₐ[ℂ]
      invariantBlocks G (fun _ : Fin l → Fin n => PUnit.unit.{1})) :=
  nonempty_algEquiv_alg_zero (ρ := permAut.comp (MulAction.toPermHom G (Fin n)))
    (d := fun x => siteUnit (n := n) 0 x x) hα hR hP hQ hx₀ isAlgebraicJonesTower_kernel
    (fun _ _ hφ k _ hy hy0 => exists_pos_ampTr_kernelLevel hφ k hy hy0)
    (fun g k _ hy => permAut_comp_mem_kernelLevel g k hy) permAut_comp_kernelJones
    tr_permAut_comp permAut_point kernelLevel_zero point_mem_kernelLevel_one
    (fun _ hz => exists_eq_sum_point hz) point_mul_point point_ne_zero (sum_siteUnit_diag 0)
    star_point card_smul_sum_point hΓ
    ((levelHom n l).toAlgHom.comp (Subalgebra.val _))
    ((levelHom_injective l).comp Subtype.val_injective) fun z => by
      refine (fixed_mem_kernelLevel_even_iff (G := G)).trans ?_
      exact ⟨fun ⟨M, hM, e⟩ => ⟨⟨M, hM⟩, e⟩, fun ⟨c, e⟩ => ⟨c, c.2, e⟩⟩

include hα hR hP hQ hx₀ hΓ in
/-- **The boxes `(1, 2 l + 1)`** are the invariant matrices on the functions `Fin (l + 1) → Fin n`
that vanish unless the first and the last values agree. -/
theorem nonempty_algEquiv_box_odd (l : ℕ) :
    Nonempty (Γ.alg 1 (2 * l + 1) ≃ₐ[ℂ]
      invariantBlocks G (fun f : Fin (l + 1) → Fin n => (f 0, f (Fin.last l)))) :=
  nonempty_algEquiv_alg_one (ρ := permAut.comp (MulAction.toPermHom G (Fin n)))
    (d := fun x => siteUnit (n := n) 0 x x) hα hR hP hQ hx₀ isAlgebraicJonesTower_kernel
    (fun _ _ hφ k _ hy hy0 => exists_pos_ampTr_kernelLevel hφ k hy hy0)
    (fun g k _ hy => permAut_comp_mem_kernelLevel g k hy) permAut_comp_kernelJones
    tr_permAut_comp permAut_point kernelLevel_zero point_mem_kernelLevel_one
    (fun _ hz => exists_eq_sum_point hz) point_mul_point point_ne_zero (sum_siteUnit_diag 0)
    star_point card_smul_sum_point hΓ
    ((levelHom n (l + 1)).toAlgHom.comp (Subalgebra.val _))
    ((levelHom_injective (l + 1)).comp Subtype.val_injective) fun z => by
      refine Iff.trans ?_ ((fixed_mem_kernelLevel_odd_iff (G := G) (l := l) (x := z)).trans
        ⟨fun ⟨M, hM, e⟩ => ⟨⟨M, hM⟩, e⟩, fun ⟨c, e⟩ => ⟨c, c.2, e⟩⟩)
      rw [forall_commute_kernelLevel_one_iff]
      exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩

end SmallIndexSubfactors
