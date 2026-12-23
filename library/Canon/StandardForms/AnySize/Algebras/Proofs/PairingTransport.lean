import Canon.CobordismGeneral.Algebras.Proofs.DualBasisAdjoint
import Canon.StandardForms.AnySize.Algebras.Proofs.Vertex
import Canon.StandardForms.AnySize.Algebras.Proofs.Zigzag

/-!
# Pairings of bimodules as pairings in chains

A chain on three vertices whose algebras and steps are those of a bimodule and a partner, with
the outer algebras both that on the right of the bimodule, turns an adjoint pairing of the two
bimodules into a pairing in the chain.

## Main results

* `StandardForms.AnySize.Algebras.Chain.nonempty_pairingData`
-/

universe u

open CategoryTheory MulOpposite Morita

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

namespace Chain

variable {k : Type u} [Field k] {A B : Alg2.{u} k} {M : A ⟶ B} {N : B ⟶ A}

/-- Identifications of the algebras and steps of a chain on three vertices with `B`, `N`, `A`,
`M`, `B`, semilinear for the actions, carry an adjoint pairing of `M` and `N` to a pairing in the
chain. -/
theorem nonempty_pairingData (P : AdjointPairing M N) (t : Chain k 2)
    (a₀ : (t.vertexAlg 0).carrier ≃ₐ[k] B.carrier) (a₁ : (t.vertexAlg 1).carrier ≃ₐ[k] A.carrier)
    (a₂ : (t.vertexAlg 2).carrier ≃ₐ[k] B.carrier)
    (eN : t.car 0 1 (by decide) ≃ₗ[k] N.carrier) (eM : t.car 1 2 (by decide) ≃ₗ[k] M.carrier)
    (hN₀ : ∀ a n, eN (t.comp le_rfl (by decide) a n) = N.str.lsmul (a₀ a) (eN n))
    (hN₁ : ∀ n a, eN (t.comp (by decide) le_rfl n a) = N.str.rsmul (op (a₁ a)) (eN n))
    (hM₁ : ∀ a m, eM (t.comp le_rfl (by decide) a m) = M.str.lsmul (a₁ a) (eM m))
    (hM₂ : ∀ m b, eM (t.comp (by decide) le_rfl m b) = M.str.rsmul (op (a₂ b)) (eM m)) :
    ∃ φ : t.car 2 2 le_rfl ≃ₗ[k] t.car 0 0 le_rfl,
      (∀ b, φ b = a₀.symm (a₂ b)) ∧ Nonempty (PairingData t φ) := by
  let b₀ : t.car 0 0 le_rfl ≃ₗ[k] B.carrier := a₀.toLinearEquiv
  let b₂ : t.car 2 2 le_rfl ≃ₗ[k] B.carrier := a₂.toLinearEquiv
  have b₀_eq : ∀ a, b₀ a = a₀ a := fun _ => rfl
  have b₂_eq : ∀ a, b₂ a = a₂ a := fun _ => rfl
  have b₂_mul : ∀ x y, t.comp (le_refl (2 : Fin 3)) le_rfl (b₂.symm x) (b₂.symm y) =
      b₂.symm (x * y) := fun x y => (map_mul a₂.symm x y).symm
  let φ : t.car 2 2 le_rfl ≃ₗ[k] t.car 0 0 le_rfl := b₂.trans b₀.symm
  have bal := t.balanced (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
  let f : t.car 0 1 (by decide) →ₗ[k] t.car 1 2 (by decide) →ₗ[k] t.car 2 2 le_rfl :=
    (P.pair.compl₁₂ eN.toLinearMap eM.toLinearMap).compr₂ b₂.symm.toLinearMap
  have hf : ∀ n a m, f (t.comp (by decide) le_rfl n a) m = f n (t.comp le_rfl (by decide) a m) :=
    fun n a m => congrArg b₂.symm (by simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
      hN₁, hM₁, P.pair_balanced])
  have hpair : ∀ n m, bal.lift f hf (t.comp _ _ n m) =
      b₂.symm (P.pair (eN n) (eM m)) := fun n m => by
    rw [bal.lift_apply]
    rfl
  let g : t.car 0 2 (by decide) →ₗ[k] t.car 2 2 le_rfl :=
    bal.lift (Z := t.car 2 2 le_rfl) f hf
  have hg : ∀ n m, g (t.comp (show (0 : Fin 3) ≤ 1 by decide)
      (show (1 : Fin 3) ≤ 2 by decide) n m) =
      b₂.symm (P.pair (eN n) (eM m)) := hpair
  refine ⟨φ, fun b => rfl, ⟨{
    pair := g
    pair_left := fun a z => ?_
    pair_right := fun z b => ?_
    r := P.r
    x := fun i => eM.symm (P.x i)
    y := fun i => eN.symm (P.y i)
    sum_second := fun m => ?_
    sum_first := fun m => ?_ }⟩⟩
  · induction z using bal.induction_on with
    | zero => simp
    | tmul n m =>
      rw [← t.assoc, hg, hg, hN₀, P.pair_lsmul]
      refine (b₂_mul _ _).symm.trans (congrArg (fun w => t.comp le_rfl le_rfl w _) ?_)
      exact congrArg b₂.symm (b₀_eq a).symm
    | add z w hz hw => simp only [map_add, hz, hw]
  · induction z using bal.induction_on with
    | zero => simp
    | tmul n m =>
      rw [t.assoc, hg, hg, hM₂, P.pair_rsmul]
      refine (b₂_mul _ _).symm.trans (congrArg (t.comp le_rfl le_rfl _) ?_)
      rw [← b₂_eq, LinearEquiv.symm_apply_apply]
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  · refine eM.injective ?_
    rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (P.sum_rsmul (eM m))
    rw [hM₂, hg]
    simp [← b₂_eq]
  · refine eN.injective ?_
    rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (P.sum_lsmul (eN m))
    rw [hN₀, hg]
    simp [φ, ← b₀_eq]

end Chain

end StandardForms.AnySize.Algebras
