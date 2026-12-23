import Canon.Published3.Hopf.Cotrace
import Canon.Hopf.Integral
import Canon.Hopf.Representation
import Canon.Lemmas.HandleCalculus.TripletBracket.Cotraces
import Canon.Lemmas.Hopf.Antipode
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the cotrace and averages over integrals

For a finite group the cotrace of the group algebra is the sum of the elements, and averages are
means over the group. The cotrace is the character of the regular representation of the dual
algebra; for an involutory Hopf algebra it is an integral, and the average over it, divided by the
dimension, is a projection onto the intertwiners.
-/

namespace Published3.Sanity

universe u

open Coalgebra HopfAlgebra TensorProduct WithConv

/-! ### The cotrace -/

section Cotrace

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Module.Free k H] [Module.Finite k H]

/-- The cotrace is the character of the regular representation of the dual algebra, whose product is
the convolution of linear forms. -/
theorem apply_cotrace (φ : WithConv (H →ₗ[k] k)) :
    φ (cotrace k H) = LinearMap.trace k _ (LinearMap.mulLeft k φ) := by
  have h : (WithConv.linearEquiv k (H →ₗ[k] k)).conj (LinearMap.mulLeft k φ) =
      Module.Dual.transpose (Hopf.evalLeft φ.ofConv) := by
    ext ψ a
    rw [LinearEquiv.conj_apply_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
      Hopf.evalLeft_eq_sum _ _ _ _ (ℛ k a).eq]
    simp [(ℛ k a).convMul_apply]
  rw [← LinearMap.trace_conj' _ (WithConv.linearEquiv k (H →ₗ[k] k)), h,
    LinearMap.trace_transpose']
  exact Hopf.apply_regularElement φ.ofConv

/-- The counit of the cotrace is the dimension. -/
theorem counit_cotrace : counit (R := k) (cotrace k H) = (Module.finrank k H : k) := by
  refine (Hopf.apply_regularElement (counit : H →ₗ[k] k)).trans ?_
  rw [Hopf.evalLeft_counit, LinearMap.trace_id]

end Cotrace

/-- The cotrace of the group algebra of a finite group is the sum of the elements of the group. -/
theorem cotrace_monoidAlgebra (k G : Type*) [CommRing k] [Group G] [Fintype G] :
    cotrace k (MonoidAlgebra k G) = ∑ g : G, MonoidAlgebra.of k G g := by
  classical
  refine Hopf.eq_of_forall_dual_apply_eq fun φ => (Hopf.apply_regularElement φ).trans ?_
  rw [LinearMap.trace_eq_matrix_trace k (MonoidAlgebra.basis G k), map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp [Hopf.evalLeft_apply, MonoidAlgebra.basis]

section Involutory

variable {k H : Type u} [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The cotrace of an involutory Hopf algebra is a left integral. -/
theorem isLeftIntegral_cotrace (hS : Hopf.IsInvolutory k H) :
    Hopf.IsLeftIntegral k (cotrace k H) :=
  (HandleCalculus.isCotrace_regularElement hS).left

/-- The cotrace of an involutory Hopf algebra is a right integral. -/
theorem isRightIntegral_cotrace (hS : Hopf.IsInvolutory k H) :
    Hopf.IsRightIntegral k (cotrace k H) :=
  (HandleCalculus.isCotrace_regularElement hS).right

/-- For an involutory Hopf algebra the cotrace can be made by closing up the first factor of the
coproduct as well. -/
theorem apply_cotrace_eq_trace_rid (hS : Hopf.IsInvolutory k H) (φ : H →ₗ[k] k) :
    φ (cotrace k H) =
      LinearMap.trace k H ((TensorProduct.rid k H).toLinearMap ∘ₗ φ.lTensor H ∘ₗ comul) := by
  let e : H ≃ₗ[k] H := LinearEquiv.ofInvolutive (antipode k) hS
  have he (x : H) : e x = antipode k x := rfl
  have h : e.conj (Hopf.evalLeft (φ ∘ₗ antipode k)) =
      (TensorProduct.rid k H).toLinearMap ∘ₗ φ.lTensor H ∘ₗ comul := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply,
      Hopf.evalLeft_eq_sum _ _ _ _ (ℛ k y).eq, LinearMap.comp_apply, LinearMap.comp_apply]
    change _ = TensorProduct.rid k H (φ.lTensor H (comul (antipode k y)))
    rw [Hopf.comul_antipode, ← (ℛ k y).eq]
    simp [he]
  rw [← h, LinearMap.trace_conj', ← Hopf.apply_regularElement, LinearMap.comp_apply,
    (HandleCalculus.isCotrace_regularElement hS).antipode_eq]
  rfl

end Involutory

/-! ### Averages -/

section Average

variable {k H V W : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)

/-- The average for a chosen expression of the coproduct. -/
theorem integralAverage_eq_sum (f : V →ₗ[k] W) {Λ : H} {ι : Type*} (s : Finset ι) (l r : ι → H)
    (h : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul Λ) :
    integralAverage ρ σ Λ f = ∑ i ∈ s, σ (l i) ∘ₗ f ∘ₗ ρ (antipode k (r i)) := by
  rw [integralAverage, ← h, map_sum]
  rfl

/-- Averages of intertwiners are multiples of them. -/
theorem integralAverage_of_isRepHom {f : V →ₗ[k] W} (hf : Hopf.IsRepHom ρ σ f) (Λ : H) :
    integralAverage ρ σ Λ f = counit (R := k) Λ • f := by
  rw [integralAverage_eq_sum ρ σ f _ _ _ (ℛ k Λ).eq]
  have h : ∀ i ∈ (ℛ k Λ).index, σ ((ℛ k Λ).left i) ∘ₗ f ∘ₗ ρ (antipode k ((ℛ k Λ).right i)) =
      f ∘ₗ ρ ((ℛ k Λ).left i * antipode k ((ℛ k Λ).right i)) := fun i _ => by
    rw [map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hf]
  rw [Finset.sum_congr rfl h]
  refine (map_sum (LinearMap.llcomp k V V W f ∘ₗ ρ.toLinearMap) _ _).symm.trans ?_
  rw [sum_mul_antipode_eq_algebraMap_counit, Algebra.algebraMap_eq_smul_one, map_smul]
  congr 1
  ext v
  simp

/-- The average over a left integral is an intertwiner. -/
theorem isRepHom_integralAverage {Λ : H} (hΛ : Hopf.IsLeftIntegral k Λ) (f : V →ₗ[k] W) :
    Hopf.IsRepHom ρ σ (integralAverage ρ σ Λ f) := by
  let Φ : H ⊗[k] H →ₗ[k] V →ₗ[k] W := TensorProduct.lift
    ((LinearMap.llcomp k V W W).compl₁₂ σ.toLinearMap (LinearMap.llcomp k V V W f ∘ₗ ρ.toLinearMap))
  have hΦ : integralAverage ρ σ Λ f = Φ ((antipode k).lTensor H (comul Λ)) := by
    have h : TensorProduct.lift ((LinearMap.llcomp k V W W).compl₁₂ σ.toLinearMap
        (LinearMap.llcomp k V V W f ∘ₗ ρ.toLinearMap ∘ₗ antipode k)) =
          Φ ∘ₗ (antipode k).lTensor H := TensorProduct.ext' fun _ _ => rfl
    rw [integralAverage, h, LinearMap.comp_apply]
  have h1 (a : H) (w : H ⊗[k] H) : Φ ((a ⊗ₜ[k] 1) * w) = σ a ∘ₗ Φ w := by
    induction w with
    | zero => simp
    | tmul x y =>
      ext v
      simp [Φ]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, LinearMap.comp_add]
  have h2 (a : H) (w : H ⊗[k] H) : Φ (w * (1 ⊗ₜ[k] a)) = Φ w ∘ₗ ρ a := by
    induction w with
    | zero => simp
    | tmul x y =>
      ext v
      simp [Φ]
    | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, LinearMap.add_comp]
  intro a
  rw [hΦ, ← h1, ← h2, Hopf.tmul_one_mul_lTensor_antipode_comul hΛ]

end Average

/-- For a finite group and the sum of its elements the average is the sum of the maps
`σ(g) ∘ f ∘ ρ(g⁻¹)`. -/
theorem integralAverage_monoidAlgebra {k G V W : Type*} [CommRing k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : MonoidAlgebra k G →ₐ[k] Module.End k V) (σ : MonoidAlgebra k G →ₐ[k] Module.End k W)
    (f : V →ₗ[k] W) : integralAverage ρ σ (∑ g : G, MonoidAlgebra.of k G g) f =
      ∑ g : G, σ (MonoidAlgebra.of k G g) ∘ₗ f ∘ₗ ρ (MonoidAlgebra.of k G g⁻¹) := by
  rw [integralAverage_eq_sum ρ σ f Finset.univ (fun g => MonoidAlgebra.of k G g)
    (fun g => MonoidAlgebra.of k G g) (by simp [MonoidAlgebra.of_apply])]
  simp [MonoidAlgebra.of_apply]

/-- For an involutory Hopf algebra the average over the cotrace, divided by the dimension, projects
the linear maps between two representations onto the intertwiners. -/
theorem isRepHom_iff_integralAverage_eq {k H V W : Type u} [Field k] [CharZero k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (hS : Hopf.IsInvolutory k H) (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) (f : V →ₗ[k] W) : Hopf.IsRepHom ρ σ f ↔
      integralAverage ρ σ ((Module.finrank k H : k)⁻¹ • cotrace k H) f = f := by
  constructor
  · intro hf
    have h0 : (Module.finrank k H : k) ≠ 0 := by
      have := Bialgebra.nontrivial (R := k) (A := H)
      exact Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    rw [integralAverage_of_isRepHom ρ σ hf, map_smul, counit_cotrace, smul_eq_mul,
      inv_mul_cancel₀ h0, one_smul]
  · intro h
    rw [← h]
    exact isRepHom_integralAverage ρ σ (fun x => by
      rw [mul_smul_comm, isLeftIntegral_cotrace hS, smul_comm]) f

end Published3.Sanity
