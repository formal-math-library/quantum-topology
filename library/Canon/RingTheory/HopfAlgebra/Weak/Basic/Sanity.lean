import Canon.RingTheory.HopfAlgebra.Weak.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Coalgebra.Convolution

open Coalgebra TensorProduct WithConv WeakHopfAlgebra

namespace WeakHopfAlgebra.Sanity

/-- `ℚ × ℚ` (discrete groupoid on two objects) is a weak Hopf algebra with `S = id`. -/
instance instProd : WeakHopfAlgebra ℚ (ℚ × ℚ) where
  comul_mul a b := by
    obtain ⟨a₁, a₂⟩ := a; obtain ⟨b₁, b₂⟩ := b
    simp [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_zero_zero]
  rTensor_comul_comul_one := by
    simp [add_mul, mul_add, add_tmul, tmul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Prod.mk_zero_zero]
  rTensor_comul_comul_one' := by
    simp [add_mul, mul_add, add_tmul, tmul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Prod.mk_zero_zero]
  counit_mul_mul f g h := by
    obtain ⟨f₁, f₂⟩ := f; obtain ⟨g₁, g₂⟩ := g; obtain ⟨h₁, h₂⟩ := h
    simp
    ring
  counit_mul_mul' f g h := by
    obtain ⟨f₁, f₂⟩ := f; obtain ⟨g₁, g₂⟩ := g; obtain ⟨h₁, h₂⟩ := h
    simp
    ring
  antipode := LinearMap.id
  mul_antipode_lTensor_comul h := by
    obtain ⟨h₁, h₂⟩ := h
    simp [targetCounitalMap, add_mul, Algebra.TensorProduct.tmul_mul_tmul]
  mul_antipode_rTensor_comul h := by
    obtain ⟨h₁, h₂⟩ := h
    simp [sourceCounitalMap, mul_add, Algebra.TensorProduct.tmul_mul_tmul]
  antipode_mul_antipode h := by
    obtain ⟨h₁, h₂⟩ := h
    simp

/-- The trivial Hopf algebra `ℚ` is a weak Hopf algebra with `S = id`. -/
instance instRat : WeakHopfAlgebra ℚ ℚ where
  comul_mul a b := by simp [Algebra.TensorProduct.tmul_mul_tmul]
  rTensor_comul_comul_one := by simp [Algebra.TensorProduct.tmul_mul_tmul]
  rTensor_comul_comul_one' := by simp [Algebra.TensorProduct.tmul_mul_tmul]
  counit_mul_mul f g h := by simp; ring
  counit_mul_mul' f g h := by simp; ring
  antipode := LinearMap.id
  mul_antipode_lTensor_comul h := by simp [targetCounitalMap]
  mul_antipode_rTensor_comul h := by simp [sourceCounitalMap]
  antipode_mul_antipode h := by simp

/-- The example is genuinely weak: `Δ(1) ≠ 1 ⊗ 1` in `ℚ × ℚ`. -/
theorem prod_comul_one_ne_one : comul (R := ℚ) (1 : ℚ × ℚ) ≠ 1 := by
  intro h
  have := congrArg (fun t => LinearMap.mul' ℚ ℚ
    (TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) t)) h
  simp [Algebra.TensorProduct.one_def] at this

/-- In the example the counit is not unital: `ε(1) = 2`. -/
theorem prod_counit_one : counit (R := ℚ) (1 : ℚ × ℚ) = 2 := by
  norm_num

section Bialg
variable {R : Type*} {A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- For a (Mathlib) bialgebra, `ε_t(h) = ε(h) 1`. -/
theorem targetCounitalMap_of_bialgebra (h : A) :
    targetCounitalMap R A h = algebraMap R A (counit h) := by
  simp [targetCounitalMap, Algebra.algebraMap_eq_smul_one]

/-- For a (Mathlib) bialgebra, `ε_s(h) = ε(h) 1`. -/
theorem sourceCounitalMap_of_bialgebra (h : A) :
    sourceCounitalMap R A h = algebraMap R A (counit h) := by
  simp [sourceCounitalMap, Algebra.algebraMap_eq_smul_one]

/-- For a (Mathlib) bialgebra, `A_min = k 1`. -/
theorem minimalSubalgebra_of_bialgebra : minimalSubalgebra R A = ⊥ := by
  refine le_antisymm (Algebra.adjoin_le ?_) bot_le
  rintro _ (⟨h, rfl⟩ | ⟨h, rfl⟩)
  · rw [targetCounitalMap_of_bialgebra]; exact Algebra.mem_bot.2 ⟨_, rfl⟩
  · rw [sourceCounitalMap_of_bialgebra]; exact Algebra.mem_bot.2 ⟨_, rfl⟩

/-- For a (Mathlib) bialgebra, left integrals are the `ℓ` with `hℓ = ε(h)ℓ`. -/
theorem isLeftIntegral_iff_of_bialgebra (l : A) :
    IsLeftIntegral R l ↔ ∀ h : A, h * l = algebraMap R A (counit h) * l := by
  simp only [IsLeftIntegral, targetCounitalMap_of_bialgebra]

/-- For a (Mathlib) bialgebra, right integrals are the `r` with `rh = ε(h)r`. -/
theorem isRightIntegral_iff_of_bialgebra (r : A) :
    IsRightIntegral R r ↔ ∀ h : A, r * h = r * algebraMap R A (counit h) := by
  simp only [IsRightIntegral, sourceCounitalMap_of_bialgebra]

end Bialg

/-- In `ℚ × ℚ`, `ε_t = id` (it is not `h ↦ ε(h) 1`). -/
theorem targetCounitalMap_prod (x : ℚ × ℚ) : targetCounitalMap ℚ (ℚ × ℚ) x = x := by
  obtain ⟨a, b⟩ := x
  simp [targetCounitalMap, add_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- In `ℚ × ℚ`, `ε_s = id`. -/
theorem sourceCounitalMap_prod (x : ℚ × ℚ) : sourceCounitalMap ℚ (ℚ × ℚ) x = x := by
  obtain ⟨a, b⟩ := x
  simp [sourceCounitalMap, mul_add, Algebra.TensorProduct.tmul_mul_tmul]

section Arrows
variable {R : Type*} {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- `⇀` is a left action: `(h h') ⇀ φ = h ⇀ (h' ⇀ φ)`. -/
theorem harpoonLeft_mul (h h' : A) (φ : Module.Dual R A) : (h * h') ⇀ φ = h ⇀ (h' ⇀ φ) :=
  LinearMap.ext fun g => by simp [harpoonLeft, mul_assoc]

/-- `↼` is a right action: `φ ↼ (h h') = (φ ↼ h) ↼ h'`. -/
theorem harpoonRight_mul (h h' : A) (φ : Module.Dual R A) : φ ↼ (h * h') = (φ ↼ h) ↼ h' :=
  LinearMap.ext fun g => by simp [harpoonRight]

end Arrows

/-- `ε ⇀ h = h` (the counit acts trivially). -/
theorem counit_dualHarpoonLeft {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Coalgebra R A] (h : A) : dualHarpoonLeft (counit : Module.Dual R A) h = h := by
  simp [dualHarpoonLeft, Coalgebra.lTensor_counit_comul]

/-- In `ℚ × ℚ`, `pr₁ ⇀ (a, b) = (a, 0)`. -/
theorem fst_dualHarpoonLeft_prod (a b : ℚ) :
    dualHarpoonLeft (LinearMap.fst ℚ ℚ ℚ) ((a, b) : ℚ × ℚ) = (a, 0) := by
  simp [dualHarpoonLeft]

/-- The coproduct of `A*` is the transpose of the product: `Δ(φ)(g ⊗ h) = φ(gh)`. -/
theorem dualDistribEquiv_comul {R A : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]
    [Module.Free R A] [Module.Finite R A] (φ : WithConv (Module.Dual R A)) :
    TensorProduct.dualDistribEquiv R A A
      (TensorProduct.congr (WithConv.linearEquiv R _) (WithConv.linearEquiv R _) (comul (R := R) φ))
      = (LinearMap.mul' R A).dualMap φ.ofConv := by
  have h : comul (R := R) φ =
      (TensorProduct.congr (WithConv.linearEquiv R _) (WithConv.linearEquiv R _)).symm
        ((TensorProduct.dualDistribEquiv R A A).symm ((LinearMap.mul' R A).dualMap φ.ofConv)) :=
    rfl
  rw [h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Helper unfolding: the counit of `A*` is evaluation at `1`. -/
theorem dual_counit_apply {R A : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]
    [Module.Free R A] [Module.Finite R A] (φ : WithConv (Module.Dual R A)) :
    counit (R := R) φ = φ.ofConv 1 := rfl

/-- In `(ℚ × ℚ)*`, the counit of the unit `ε` is `ε(1) = 2`. -/
theorem dual_counit_one_prod :
    counit (R := ℚ) (1 : WithConv (Module.Dual ℚ (ℚ × ℚ))) = 2 := by
  norm_num [dual_counit_apply, LinearMap.convOne_def]

/-- In `(ℚ × ℚ)*`, `Δ(ε) = δ₁ ⊗ δ₁ + δ₂ ⊗ δ₂`. -/
theorem dual_comul_one_prod :
    comul (R := ℚ) (1 : WithConv (Module.Dual ℚ (ℚ × ℚ))) =
      toConv (LinearMap.fst ℚ ℚ ℚ) ⊗ₜ[ℚ] toConv (LinearMap.fst ℚ ℚ ℚ) +
        toConv (LinearMap.snd ℚ ℚ ℚ) ⊗ₜ[ℚ] toConv (LinearMap.snd ℚ ℚ ℚ) := by
  apply (TensorProduct.congr (WithConv.linearEquiv ℚ _) (WithConv.linearEquiv ℚ _)).injective
  apply (TensorProduct.dualDistribEquiv ℚ (ℚ × ℚ) (ℚ × ℚ)).injective
  rw [dualDistribEquiv_comul]
  refine TensorProduct.ext' fun x y => ?_
  simp [LinearMap.convOne_def, TensorProduct.dualDistribEquiv,
    TensorProduct.dualDistribEquivOfBasis, TensorProduct.dualDistrib_apply]

/-- In `(ℚ × ℚ)*`, `ε_t = id`. -/
theorem dual_targetCounitalMap_prod (ψ : WithConv (Module.Dual ℚ (ℚ × ℚ))) :
    targetCounitalMap ℚ (WithConv (Module.Dual ℚ (ℚ × ℚ))) ψ = ψ := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  obtain ⟨a, b⟩ := x
  have hx : ((a, b) : ℚ × ℚ) = a • (1, 0) + b • (0, 1) := by simp
  conv_rhs => rw [hx, map_add, map_smul, map_smul]
  simp [targetCounitalMap, dual_comul_one_prod, dual_counit_apply, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul]
  ring

/-- `pr₁ : ℚ × ℚ → ℚ` is an algebra map compatible with `Δ` and `S`, but not with `ε`: it is not
a morphism of weak Hopf algebras. -/
theorem not_exists_weakHopfAlgHom_fst :
    ¬ ∃ F : WeakHopfAlgHom ℚ (ℚ × ℚ) ℚ, ∀ x, F.toBialgHom x = x.1 := by
  rintro ⟨F, hF⟩
  have h := CoalgHomClass.counit_comp_apply (R := ℚ) F.toBialgHom ((0 : ℚ), (1 : ℚ))
  rw [hF] at h
  simp at h

/-- The identity of `ℚ × ℚ` is a morphism of weak Hopf algebras. -/
theorem nonempty_weakHopfAlgHom_self : Nonempty (WeakHopfAlgHom ℚ (ℚ × ℚ) (ℚ × ℚ)) :=
  ⟨{ BialgHom.id ℚ (ℚ × ℚ) with map_antipode := fun _ => rfl }⟩

/-- In `ℚ × ℚ`, `(1, 0)` is a left integral (it is not one for `hℓ = ε(h)ℓ`). -/
theorem isLeftIntegral_prod : IsLeftIntegral ℚ ((1, 0) : ℚ × ℚ) :=
  fun h => by rw [targetCounitalMap_prod]

/-- In `ℚ × ℚ`, `(1, 0)` is a right integral (it is not one for `rh = rε(h)`). -/
theorem isRightIntegral_prod : IsRightIntegral ℚ ((1, 0) : ℚ × ℚ) :=
  fun h => by rw [sourceCounitalMap_prod]

/-- In `ℚ × ℚ`, the counit is a non-degenerate functional. -/
theorem isNonDegenerateFunctional_counit_prod :
    IsNonDegenerateFunctional ℚ (counit : Module.Dual ℚ (ℚ × ℚ)) := by
  intro h h' e
  have e₁ := LinearMap.congr_fun e ((1, 0) : ℚ × ℚ)
  have e₂ := LinearMap.congr_fun e ((0, 1) : ℚ × ℚ)
  simp [harpoonLeft] at e₁ e₂
  exact Prod.ext e₁ e₂

/-- In `ℚ × ℚ`, the non-zero functional `pr₁` is degenerate: `(0, 1) ⇀ pr₁ = 0`. -/
theorem not_isNonDegenerateFunctional_fst :
    ¬ IsNonDegenerateFunctional ℚ (LinearMap.fst ℚ ℚ ℚ) := by
  intro hinj
  have := @hinj ((0, 1) : ℚ × ℚ) 0 (LinearMap.ext fun g => by simp [harpoonLeft])
  simp at this

/-- In `ℚ × ℚ`, `1` is a non-degenerate element. -/
theorem isNonDegenerateElem_one_prod : IsNonDegenerateElem ℚ (1 : ℚ × ℚ) := by
  intro ψ ψ' e
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  simp [dualHarpoonLeft] at e₁ e₂
  refine LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_)
  · simpa using e₁
  · simpa using e₂

/-- In `ℚ × ℚ`, the non-zero element `(1, 0)` is degenerate: `pr₂ ⇀ (1, 0) = 0`. -/
theorem not_isNonDegenerateElem_prod : ¬ IsNonDegenerateElem ℚ ((1, 0) : ℚ × ℚ) := by
  intro hinj
  have := @hinj (LinearMap.snd ℚ ℚ ℚ) 0 (by simp [dualHarpoonLeft])
  have h := LinearMap.congr_fun this ((0, 1) : ℚ × ℚ)
  simp at h

/-- In `ℚ × ℚ`, `1` is a normalized integral (although `ε(1) = 2`). -/
theorem isNormalizedIntegral_one_prod : IsNormalizedIntegral ℚ (1 : ℚ × ℚ) :=
  ⟨fun h => by rw [targetCounitalMap_prod], by rw [targetCounitalMap_prod]⟩

/-- In `ℚ × ℚ`, the left integral `(1, 0)` is not normalized. -/
theorem not_isNormalizedIntegral_prod : ¬ IsNormalizedIntegral ℚ ((1, 0) : ℚ × ℚ) := by
  rintro ⟨-, h⟩
  rw [targetCounitalMap_prod] at h
  simp [Prod.ext_iff] at h

/-- `(1, ε)` is a pair of dual integrals for `ℚ × ℚ`. -/
theorem isDualIntegralPair_one_prod :
    IsDualIntegralPair (1 : ℚ × ℚ) (1 : WithConv (Module.Dual ℚ (ℚ × ℚ))) := by
  have hε : (1 : WithConv (Module.Dual ℚ (ℚ × ℚ))).ofConv = counit := by
    ext <;> simp [LinearMap.convOne_def]
  refine ⟨fun h => by rw [targetCounitalMap_prod], isNonDegenerateElem_one_prod,
    fun ψ => by rw [dual_targetCounitalMap_prod], ?_, ?_, ?_⟩
  · rw [hε]; exact isNonDegenerateFunctional_counit_prod
  · rw [hε]; ext <;> simp [dualHarpoonLeft]
  · rw [hε]; ext <;> simp [harpoonLeft]

/-- `(1, 0)` is not the `ℓ` of any pair of dual integrals (`λ ⇀ (1, 0) ≠ 1`). -/
theorem not_isDualIntegralPair_prod (lam : WithConv (Module.Dual ℚ (ℚ × ℚ))) :
    ¬ IsDualIntegralPair ((1, 0) : ℚ × ℚ) lam := by
  rintro ⟨-, -, -, -, h, -⟩
  have := congrArg Prod.snd h
  simp [dualHarpoonLeft] at this

/-- The unit is group-like in any algebra with a coalgebra structure. -/
theorem isGroupLike_one {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CoalgebraStruct R A] : IsGroupLike R (1 : A) :=
  ⟨isUnit_one, by simp [← Algebra.TensorProduct.one_def],
    by simp [← Algebra.TensorProduct.one_def]⟩

/-- `0` is not group-like (group-likes are invertible). -/
theorem not_isGroupLike_zero : ¬ IsGroupLike ℚ (0 : ℚ × ℚ) := fun h => not_isUnit_zero h.1

/-- The unit `(2, 1)` of `ℚ × ℚ`. -/
def twoOne : (ℚ × ℚ)ˣ := ⟨(2, 1), (1 / 2, 1), by ext <;> norm_num, by ext <;> norm_num⟩

/-- The unit `(2, 1)` is not in `G(ℚ × ℚ)`: `Δ(2, 1) ≠ ((2, 1) ⊗ (2, 1))Δ(1)`. -/
theorem twoOne_not_mem_groupLike : twoOne ∉ groupLike ℚ (ℚ × ℚ) := by
  intro h
  have := congrArg (fun t => LinearMap.mul' ℚ ℚ
    (TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) t)) h.1
  norm_num [twoOne, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul] at this

/-- `(ℓ, λ, α, a) = (1, ε, ε, 1)` satisfies the distinguished group-like relations in `ℚ × ℚ`. -/
theorem isDistinguishedGroupLike_one_prod :
    IsDistinguishedGroupLike (1 : ℚ × ℚ) (1 : WithConv (Module.Dual ℚ (ℚ × ℚ))) 1 1 := by
  have hS : ∀ x : ℚ × ℚ, antipode ℚ x = x := fun _ => rfl
  refine ⟨isDualIntegralPair_one_prod, isGroupLike_one, isGroupLike_one, ?_, ?_⟩
  · rw [hS]; exact isDualIntegralPair_one_prod.2.2.2.2.1.symm
  · refine WithConv.ext (LinearMap.ext fun x => ?_)
    simp [dualAntipode, harpoonLeft, hS]

/-- No quadruple with `a = 0` is distinguished (`a` must be group-like). -/
theorem not_isDistinguishedGroupLike_zero (l : ℚ × ℚ) (lam α : WithConv (Module.Dual ℚ (ℚ × ℚ))) :
    ¬ IsDistinguishedGroupLike l lam α 0 := by
  rintro ⟨-, -, h, -, -⟩
  exact not_isGroupLike_zero h

/-- `A_min = ℚ × ℚ` in the example (`ε_t = id`). -/
theorem minimalSubalgebra_prod : minimalSubalgebra ℚ (ℚ × ℚ) = ⊤ :=
  eq_top_iff.2 fun x _ => Algebra.subset_adjoin (Or.inl ⟨x, targetCounitalMap_prod x⟩)

/-- In `ℚ × ℚ`, where `A_min = A`, every group-like is trivial: `G₀ = G`. -/
theorem trivialGroupLike_prod : trivialGroupLike ℚ (ℚ × ℚ) = groupLike ℚ (ℚ × ℚ) := by
  refine inf_eq_left.2 fun u _ => ?_
  rw [minimalSubalgebra_prod]
  exact ⟨show (u : ℚ × ℚ) ∈ (⊤ : Subalgebra ℚ (ℚ × ℚ)) from Algebra.mem_top,
    show ((u⁻¹ : (ℚ × ℚ)ˣ) : ℚ × ℚ) ∈ (⊤ : Subalgebra ℚ (ℚ × ℚ)) from Algebra.mem_top⟩

/-- In `ℚ × ℚ`, `G₀ = G`, so the reduced group `G(A)~` is trivial. -/
theorem subsingleton_reducedGroupLike_prod : Subsingleton (ReducedGroupLike ℚ (ℚ × ℚ)) := by
  refine ⟨fun a b => Quotient.inductionOn₂' a b fun x y => QuotientGroup.eq.2 ?_⟩
  rw [Subgroup.mem_subgroupOf, trivialGroupLike_prod]
  exact (x⁻¹ * y).2

section OfHopf
variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- A (Mathlib) Hopf algebra is a weak Hopf algebra with the same antipode. -/
noncomputable abbrev ofHopf : WeakHopfAlgebra R A where
  comul_mul := Bialgebra.comul_mul
  rTensor_comul_comul_one := by simp [Algebra.TensorProduct.one_def]
  rTensor_comul_comul_one' := by simp [Algebra.TensorProduct.one_def]
  counit_mul_mul f g h := by
    have key : ∀ t : A ⊗[R] A, LinearMap.mul' R R (TensorProduct.map
        (counit ∘ₗ LinearMap.mulLeft R f) (counit ∘ₗ LinearMap.mulRight R h) t) =
        counit f * counit h * counit (TensorProduct.lid R A (counit.rTensor A t)) := by
      intro t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy, mul_add]
      | tmul a b => simp [Bialgebra.counit_mul]; ring
    rw [key, Coalgebra.rTensor_counit_comul]
    simp [Bialgebra.counit_mul]; ring
  counit_mul_mul' f g h := by
    have key : ∀ t : A ⊗[R] A, LinearMap.mul' R R (TensorProduct.map
        (counit ∘ₗ LinearMap.mulRight R h) (counit ∘ₗ LinearMap.mulLeft R f) t) =
        counit f * counit h * counit (TensorProduct.lid R A (counit.rTensor A t)) := by
      intro t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy, mul_add]
      | tmul a b => simp [Bialgebra.counit_mul]; ring
    rw [key, Coalgebra.rTensor_counit_comul]
    simp [Bialgebra.counit_mul]; ring
  antipode := HopfAlgebraStruct.antipode R
  mul_antipode_lTensor_comul h := by
    rw [HopfAlgebra.mul_antipode_lTensor_comul_apply, targetCounitalMap_of_bialgebra]
  mul_antipode_rTensor_comul h := by
    rw [HopfAlgebra.mul_antipode_rTensor_comul_apply, sourceCounitalMap_of_bialgebra]
  antipode_mul_antipode h := by
    have key : ∀ t : A ⊗[R] A, LinearMap.mul' R A (TensorProduct.map
        (LinearMap.mul' R A ∘ₗ (HopfAlgebraStruct.antipode R).rTensor A)
        (HopfAlgebraStruct.antipode R) ((comul (R := R) (A := A)).rTensor A t)) =
        HopfAlgebraStruct.antipode R (TensorProduct.lid R A (counit.rTensor A t)) := by
      intro t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        simp [HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.smul_def]
        rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]
    rw [key, Coalgebra.rTensor_counit_comul]
    simp

end OfHopf

/-- `ℚ[C₂]` is a weak Hopf algebra through its Hopf algebra structure. -/
noncomputable instance instC2 : WeakHopfAlgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
  ofHopf

/-- `ℚ[C₃]` is a weak Hopf algebra through its Hopf algebra structure. -/
noncomputable instance instC3 : WeakHopfAlgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) :=
  ofHopf

/-- The generator `g` of `C₂`, a unit of `ℚ[C₂]` with `g⁻¹ = g`. -/
noncomputable def genC2 : (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))ˣ :=
  ⟨MonoidAlgebra.single (Multiplicative.ofAdd 1) 1, MonoidAlgebra.single (Multiplicative.ofAdd 1) 1,
    by rw [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.one_def]; rfl,
    by rw [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.one_def]; rfl⟩

/-- In `ℚ[C₂]` the generator is group-like: `Δ(g) = g ⊗ g` and `Δ(1) = 1 ⊗ 1`. -/
theorem genC2_mem_groupLike : genC2 ∈ groupLike ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := by
  constructor <;> simp [genC2]

/-- In `ℚ[C₂]` the generator is not a trivial group-like (`A_min = ℚ 1`), so `G₀ ≠ G`. -/
theorem genC2_not_mem_trivialGroupLike :
    genC2 ∉ trivialGroupLike ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := by
  intro h
  have h' := h.2.1
  rw [minimalSubalgebra_of_bialgebra] at h'
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 h'
  have := congrArg (fun x => x.coeff (Multiplicative.ofAdd (1 : ZMod 2))) hr
  simp [genC2, Finsupp.single_apply,
    show (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 by decide] at this

/-- In `ℚ[C₃]*`, with `δ` the coefficient of `g`, `S(δ)(g) = δ(g⁻¹) = 0` although `δ(g) = 1`:
the dual antipode is not the identity. -/
theorem dualAntipode_coeff_C3 :
    (dualAntipode ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) (toConv
      (Finsupp.lapply (Multiplicative.ofAdd (1 : ZMod 3)) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap))).ofConv
      (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) = 0 := by
  change ((MonoidAlgebra.coeffLinearEquiv ℚ) (HopfAlgebraStruct.antipode ℚ
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ℚ)))) _ = 0
  rw [MonoidAlgebra.antipode_single]
  simp [MonoidAlgebra.coeffLinearEquiv, Finsupp.single_apply]
  decide

local notation "C2" => MonoidAlgebra ℚ (Multiplicative (ZMod 2))
local notation "DC2" => WithConv (Module.Dual ℚ C2)

/-- The two elements of `C₂`. -/
theorem c2_cases (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  have : ∀ a : ZMod 2,
      Multiplicative.ofAdd a = 1 ∨ Multiplicative.ofAdd a = Multiplicative.ofAdd 1 := by
    decide
  exact this (Multiplicative.toAdd x)

/-- `g² = 1` in `C₂`. -/
theorem genC2_mul_self :
    (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide

/-- `1 ≠ g` in `C₂`. -/
theorem one_ne_genC2 : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by decide

/-- `ℚ[C₂]` is finite-dimensional, so `ℚ[C₂]*` is a weak Hopf algebra. -/
instance instFiniteC2 : Module.Finite ℚ C2 :=
  have : Finite (Multiplicative (ZMod 2)) := inferInstanceAs (Finite (ZMod 2))
  Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv ℚ).symm

/-- The coefficient functional `δ_x` on `ℚ[C₂]`. -/
noncomputable def deltaC2 (x : Multiplicative (ZMod 2)) : Module.Dual ℚ C2 :=
  Finsupp.lapply x ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- Helper unfolding: `δ_x(z)` is the coefficient of `x` in `z`. -/
theorem deltaC2_apply (x : Multiplicative (ZMod 2)) (z : C2) : deltaC2 x z = z.coeff x := rfl

/-- `δ_x(y) = [y = x]` on group elements. -/
theorem deltaC2_single (x y : Multiplicative (ZMod 2)) (r : ℚ) :
    deltaC2 x (MonoidAlgebra.single y r) = if y = x then r else 0 := by
  simp [deltaC2, MonoidAlgebra.coeffLinearEquiv, Finsupp.single_apply]

/-- Functionals on `ℚ[C₂]` agree if they agree on the group elements. -/
theorem dual_ext_C2 {ψ ψ' : Module.Dual ℚ C2}
    (h : ∀ x, ψ (MonoidAlgebra.single x 1) = ψ' (MonoidAlgebra.single x 1)) : ψ = ψ' :=
  MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring (h x)

/-- The integral `ℓ = 1 + g` of `ℚ[C₂]`. -/
noncomputable def intC2 : C2 := 1 + (genC2 : C2)

/-- Helper unfolding: `ℓ = e + g`. -/
theorem intC2_eq :
    intC2 = MonoidAlgebra.single 1 1 + MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 :=
  rfl

/-- The sign character `χ = δ_e - δ_g` of `C₂`, a group-like of `ℚ[C₂]*`. -/
noncomputable def signC2 : DC2 :=
  toConv (deltaC2 1 - deltaC2 (Multiplicative.ofAdd 1))

/-- Helper unfolding: the value of `genC2`. -/
theorem genC2_val : (genC2 : C2) = MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 := rfl

/-- In `ℚ[C₂]`, `S(x) = x⁻¹ = x` on group elements. -/
theorem antipode_single_C2 (x : Multiplicative (ZMod 2)) (r : ℚ) :
    antipode ℚ (MonoidAlgebra.single x r : C2) = MonoidAlgebra.single x r := by
  change HopfAlgebraStruct.antipode ℚ (MonoidAlgebra.single x r : C2) = _
  rw [MonoidAlgebra.antipode_single]
  rcases c2_cases x with rfl | rfl
  · simp
  · simp; rfl

/-- The unit of `ℚ[C₂]*` is the counit. -/
theorem dual_one_ofConv_C2 : (1 : DC2).ofConv = counit := by
  ext x; simp [LinearMap.convOne_def]

/-- `Δ(ε) = ε ⊗ ε` in `ℚ[C₂]*`. -/
theorem dual_comul_one_C2 : comul (R := ℚ) (1 : DC2) = 1 := by
  apply (TensorProduct.congr (WithConv.linearEquiv ℚ _) (WithConv.linearEquiv ℚ _)).injective
  apply (TensorProduct.dualDistribEquiv ℚ C2 C2).injective
  rw [dualDistribEquiv_comul]
  refine TensorProduct.ext' fun x y => ?_
  simp [Algebra.TensorProduct.one_def, dual_one_ofConv_C2, TensorProduct.dualDistribEquiv,
    TensorProduct.dualDistribEquivOfBasis, TensorProduct.dualDistrib_apply, Bialgebra.counit_mul]

/-- In `ℚ[C₂]*`, `ε_t(ψ) = ψ(1) ε`. -/
theorem dual_targetCounitalMap_C2 (ψ : DC2) :
    targetCounitalMap ℚ DC2 ψ = ψ.ofConv 1 • 1 := by
  simp [targetCounitalMap, dual_comul_one_C2, Algebra.TensorProduct.one_def, dual_counit_apply]

/-- `ℓ = 1 + g` is a left integral of `ℚ[C₂]`. -/
theorem isLeftIntegral_intC2 : IsLeftIntegral ℚ intC2 := by
  intro h
  rw [targetCounitalMap_of_bialgebra]
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, hx, hy]
  | single x r =>
    rcases c2_cases x with rfl | rfl <;>
      simp [intC2_eq, mul_add, MonoidAlgebra.single_mul_single, Algebra.algebraMap_eq_smul_one,
        MonoidAlgebra.one_def, genC2_mul_self, add_comm]

/-- `ψ ⇀ ℓ = ψ(e) e + ψ(g) g`. -/
theorem dualHarpoonLeft_intC2 (ψ : Module.Dual ℚ C2) : dualHarpoonLeft ψ intC2 =
    ψ (MonoidAlgebra.single 1 1) • MonoidAlgebra.single 1 1 +
      ψ (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) •
        MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 := by
  simp [dualHarpoonLeft, intC2_eq]

/-- `ℓ = 1 + g` is non-degenerate as a functional on `ℚ[C₂]*`. -/
theorem isNonDegenerateElem_intC2 : IsNonDegenerateElem ℚ intC2 := by
  intro ψ ψ' e
  simp only [dualHarpoonLeft_intC2] at e
  have e₁ := congrArg (deltaC2 1) e
  have e₂ := congrArg (deltaC2 (Multiplicative.ofAdd 1)) e
  simp [deltaC2_single, one_ne_genC2, one_ne_genC2.symm] at e₁ e₂
  refine dual_ext_C2 fun x => ?_
  rcases c2_cases x with rfl | rfl
  · exact e₁
  · exact e₂

/-- In `ℚ[C₂]`, the left integral `ℓ = 1 + g` is a non-degenerate integral. -/
theorem isNonDegenerateIntegral_intC2 : IsNonDegenerateIntegral ℚ intC2 :=
  ⟨Or.inl isLeftIntegral_intC2, isNonDegenerateElem_intC2⟩

/-- In `ℚ × ℚ`, `1` is a non-degenerate integral. Here `ε_t = ε_s = id`, so every element is a
left and a right integral; the integral clause is vacuous at this model, and this example tests
non-degeneracy only. -/
theorem isNonDegenerateIntegral_one_prod : IsNonDegenerateIntegral ℚ (1 : ℚ × ℚ) :=
  ⟨Or.inr fun h => by rw [sourceCounitalMap_prod], isNonDegenerateElem_one_prod⟩

/-- In `ℚ × ℚ`, the two-sided integral `(1, 0)` is not a non-degenerate integral: it is a
degenerate element. -/
theorem not_isNonDegenerateIntegral_prod : ¬ IsNonDegenerateIntegral ℚ ((1, 0) : ℚ × ℚ) :=
  fun h => not_isNonDegenerateElem_prod h.2

/-- In `ℚ[C₂]`, `ℓ = e + 2g` is a non-degenerate element (`ψ ⇀ ℓ = ψ(e) e + 2 ψ(g) g`) and not a
non-degenerate integral: `g ℓ = 2e + g` differs from `ε_t(g) ℓ = ℓ = e + 2g`, and `ℓ g = 2e + g`
from `ℓ ε_s(g) = e + 2g`, so `ℓ` is neither a left nor a right integral. -/
theorem isNonDegenerateElem_and_not_isNonDegenerateIntegral_C2 :
    IsNonDegenerateElem ℚ
        (MonoidAlgebra.single 1 1 + MonoidAlgebra.single (Multiplicative.ofAdd 1) 2 :
          MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∧
      ¬ IsNonDegenerateIntegral ℚ
        (MonoidAlgebra.single 1 1 + MonoidAlgebra.single (Multiplicative.ofAdd 1) 2 :
          MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := by
  refine ⟨fun ψ ψ' e => ?_, fun h => ?_⟩
  · have e₁ := congrArg (deltaC2 1) e
    have e₂ := congrArg (deltaC2 (Multiplicative.ofAdd 1)) e
    simp [dualHarpoonLeft, deltaC2_single, one_ne_genC2, one_ne_genC2.symm] at e₁ e₂
    refine dual_ext_C2 fun x => ?_
    rcases c2_cases x with rfl | rfl
    · exact e₁
    · rw [show (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (2 : ℚ) : C2) =
          (2 : ℚ) • MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 by
          rw [MonoidAlgebra.smul_single', mul_one], map_smul, map_smul,
        smul_eq_mul, smul_eq_mul] at e₂
      exact mul_left_cancel₀ two_ne_zero e₂
  · rcases h.1 with hl | hr
    · have := congrArg (deltaC2 1) (hl (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1))
      rw [targetCounitalMap_of_bialgebra] at this
      simp [mul_add, MonoidAlgebra.single_mul_single, genC2_mul_self, deltaC2_single,
        one_ne_genC2.symm, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def] at this
    · have := congrArg (deltaC2 1) (hr (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1))
      rw [sourceCounitalMap_of_bialgebra] at this
      simp [add_mul, MonoidAlgebra.single_mul_single, genC2_mul_self, deltaC2_single,
        one_ne_genC2.symm, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def] at this

/-- For `ℓ ∈ A` and `χ, ψ ∈ A*`, `(χ ⇀ ev_ℓ)(ψ) = (ψ χ)(ℓ) = ψ(χ ⇀ ℓ)`. -/
theorem harpoonLeft_eval_dual {k A : Type*} [Field k] [Ring A] [WeakHopfAlgebra k A]
    [FiniteDimensional k A] (l : A) (χ ψ : WithConv (Module.Dual k A)) :
    (χ ⇀ (Module.Dual.eval k A l ∘ₗ (WithConv.linearEquiv k (Module.Dual k A)).toLinearMap)) ψ =
      ψ.ofConv (dualHarpoonLeft χ.ofConv l) := by
  simp only [harpoonLeft, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
    LinearEquiv.coe_coe, linearEquiv_apply, Module.Dual.eval_apply, LinearMap.convMul_apply,
    dualHarpoonLeft]
  induction comul (R := k) l with
  | zero => simp only [map_zero]
  | add s s' hs hs' => simp only [map_add, hs, hs']
  | tmul a b => simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, map_smul, smul_eq_mul, mul_comm]

/-- Over a field, `ℓ ∈ A` is a non-degenerate element iff evaluation at `ℓ` is a non-degenerate
functional on `A*` with the convolution product. -/
theorem isNonDegenerateElem_iff_isNonDegenerateFunctional_eval {k A : Type*} [Field k] [Ring A]
    [WeakHopfAlgebra k A] [FiniteDimensional k A] (l : A) :
    IsNonDegenerateElem k l ↔ IsNonDegenerateFunctional k
      (Module.Dual.eval k A l ∘ₗ (WithConv.linearEquiv k (Module.Dual k A)).toLinearMap) := by
  constructor
  · intro h χ χ' e
    refine WithConv.ext (h (Module.eval_apply_injective k (LinearMap.ext fun ψ => ?_)))
    have := LinearMap.congr_fun e (toConv ψ)
    rwa [harpoonLeft_eval_dual, harpoonLeft_eval_dual] at this
  · intro h ψ ψ' e
    refine toConv_injective (h (LinearMap.ext fun χ => ?_))
    rw [harpoonLeft_eval_dual, harpoonLeft_eval_dual]
    exact congrArg χ.ofConv e

/-- In `ℚ[C₂]`, evaluation at the non-degenerate integral `ℓ = 1 + g` is a non-degenerate
functional on `ℚ[C₂]*`. -/
theorem isNonDegenerateFunctional_eval_intC2 : IsNonDegenerateFunctional ℚ
    (Module.Dual.eval ℚ C2 intC2 ∘ₗ (WithConv.linearEquiv ℚ (Module.Dual ℚ C2)).toLinearMap) :=
  (isNonDegenerateElem_iff_isNonDegenerateFunctional_eval intC2).1 isNonDegenerateElem_intC2

/-- `δ_e` is a left integral of `ℚ[C₂]*`. -/
theorem isLeftIntegral_deltaC2 : IsLeftIntegral ℚ (toConv (deltaC2 1) : DC2) := by
  intro ψ
  rw [dual_targetCounitalMap_C2]
  refine WithConv.ext (dual_ext_C2 fun x => ?_)
  rcases c2_cases x with rfl | rfl <;>
    simp [LinearMap.convMul_apply, deltaC2_single, LinearMap.convOne_def, MonoidAlgebra.one_def,
      show (1 : ZMod 2) ≠ 0 by decide]

/-- `δ_e` is a non-degenerate functional on `ℚ[C₂]`. -/
theorem isNonDegenerateFunctional_deltaC2 : IsNonDegenerateFunctional ℚ (deltaC2 1) := by
  intro h h' e
  refine MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  have := LinearMap.congr_fun e (MonoidAlgebra.single x⁻¹ 1)
  simpa [harpoonLeft, deltaC2_apply, MonoidAlgebra.coeff_single_mul_apply] using this

/-- `(ℓ, λ) = (1 + g, δ_e)` is a pair of dual integrals for `ℚ[C₂]`. -/
theorem isDualIntegralPair_C2 : IsDualIntegralPair intC2 (toConv (deltaC2 1)) := by
  refine ⟨isLeftIntegral_intC2, isNonDegenerateElem_intC2, isLeftIntegral_deltaC2,
    isNonDegenerateFunctional_deltaC2, ?_, ?_⟩
  · simp [dualHarpoonLeft_intC2, deltaC2_single, one_ne_genC2.symm, MonoidAlgebra.one_def]
  · refine dual_ext_C2 fun x => ?_
    rcases c2_cases x with rfl | rfl <;>
      simp [harpoonLeft, intC2_eq, mul_add, MonoidAlgebra.single_mul_single, deltaC2_single,
        genC2_mul_self, one_ne_genC2.symm]

/-- `(ℓ, δ_e, ε, 1)` is distinguished in `ℚ[C₂]`: `S(ℓ) = ℓ = ε ⇀ ℓ` and
`S(δ_e) = δ_e = 1 ⇀ δ_e`. -/
theorem isDistinguishedGroupLike_C2 :
    IsDistinguishedGroupLike intC2 (toConv (deltaC2 1)) 1 (1 : C2) := by
  refine ⟨isDualIntegralPair_C2, isGroupLike_one, isGroupLike_one, ?_, ?_⟩
  · rw [dual_one_ofConv_C2, counit_dualHarpoonLeft, intC2_eq, map_add, antipode_single_C2,
      antipode_single_C2]
  · refine WithConv.ext (dual_ext_C2 fun x => ?_)
    change deltaC2 1 (antipode ℚ (MonoidAlgebra.single x 1 : C2)) = _
    rw [antipode_single_C2]
    simp [harpoonLeft]

/-- `g ⇀ δ_e = δ_g ≠ δ_e = S(δ_e)`: `(ℓ, δ_e, ε, g)` is not distinguished, although `g` is
group-like (the relation `S(λ) = a ⇀ λ` fails). -/
theorem not_isDistinguishedGroupLike_genC2 :
    ¬ IsDistinguishedGroupLike intC2 (toConv (deltaC2 1)) 1 (genC2 : C2) := by
  rintro ⟨-, -, -, -, h⟩
  have := LinearMap.congr_fun (congrArg ofConv h) (MonoidAlgebra.single 1 1)
  change deltaC2 1 (antipode ℚ (MonoidAlgebra.single 1 1 : C2)) =
    deltaC2 1 (MonoidAlgebra.single 1 1 * (genC2 : C2)) at this
  rw [antipode_single_C2, genC2_val, MonoidAlgebra.single_mul_single] at this
  simp [deltaC2_single] at this
  exact absurd this (by decide)

/-- `χ ⇀ ℓ = 1 - g ≠ 1 + g = S(ℓ)`: `(ℓ, δ_e, χ, 1)` is not distinguished, although `χ` is
group-like in `ℚ[C₂]*` (the relation `S(ℓ) = α ⇀ ℓ` fails). -/
theorem not_isDistinguishedGroupLike_signC2 :
    ¬ IsDistinguishedGroupLike intC2 (toConv (deltaC2 1)) signC2 (1 : C2) := by
  rintro ⟨-, -, -, h, -⟩
  have := congrArg (deltaC2 (Multiplicative.ofAdd 1)) h
  simp [intC2, genC2_val, dualHarpoonLeft, signC2, MonoidAlgebra.one_def, antipode_single_C2,
    deltaC2_single, one_ne_genC2, show (1 : ZMod 2) ≠ 0 by decide] at this
  norm_num at this

/-- In `ℚ[C₂]`, the class of `g` in `G(A)~` is not the class of `1` (`g ∉ G₀`). -/
theorem mk_genC2_ne_mk_one :
    (QuotientGroup.mk ⟨genC2, genC2_mem_groupLike⟩ : ReducedGroupLike ℚ C2) ≠
      QuotientGroup.mk 1 := by
  intro h
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mul_one, Subgroup.coe_inv, inv_mem_iff] at h
  exact genC2_not_mem_trivialGroupLike h

section Unimodular
variable {R A : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]

/-- Agreement with the Hopf notion: when `Δ 1 = 1 ⊗ 1`, `A` is unimodular iff some non-degenerate
`ℓ` has `hℓ = ε(h)ℓ = ℓh` for every `h`. -/
theorem isUnimodular_iff_of_comul_one (h1 : comul (R := R) (1 : A) = 1) :
    IsUnimodular R A ↔ ∃ l : A, IsNonDegenerateElem R l ∧
      ∀ h : A, h * l = counit (R := R) h • l ∧ l * h = counit (R := R) h • l := by
  have ht : ∀ h : A, targetCounitalMap R A h = algebraMap R A (counit h) := fun h => by
    simp [targetCounitalMap, h1, Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one]
  have hs : ∀ h : A, sourceCounitalMap R A h = algebraMap R A (counit h) := fun h => by
    simp [sourceCounitalMap, h1, Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one]
  constructor
  · rintro ⟨l, hl, hr, hn⟩
    exact ⟨l, hn, fun h => ⟨by rw [hl h, ht, Algebra.smul_def],
      by rw [hr h, hs, Algebra.smul_def, Algebra.commutes]⟩⟩
  · rintro ⟨l, hn, H⟩
    exact ⟨l, fun h => by rw [(H h).1, ht, Algebra.smul_def],
      fun h => by rw [(H h).2, hs, Algebra.smul_def, Algebra.commutes], hn⟩

end Unimodular

/-- `ℚ × ℚ` is unimodular, with non-degenerate two-sided integral `1`. -/
theorem isUnimodular_prod : IsUnimodular ℚ (ℚ × ℚ) :=
  ⟨1, fun h => by rw [targetCounitalMap_prod], fun h => by rw [sourceCounitalMap_prod],
    isNonDegenerateElem_one_prod⟩

/-- `(a, b) ↦ (b, a)` on `ℚ × ℚ` is a coalgebra map: it permutes the group-like basis
`e₁, e₂` (the two objects of the discrete groupoid). -/
def swapCoalgHom : (ℚ × ℚ) →ₗc[ℚ] (ℚ × ℚ) where
  toLinearMap := (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap
  counit_comp := LinearMap.ext fun x => by simp [add_comm]
  map_comp_comul := LinearMap.ext fun x => by simp [add_comm]

/-- The swap as a bialgebra map (`1 ↦ 1`, multiplicative). -/
def swapBialgHom : (ℚ × ℚ) →ₐc[ℚ] (ℚ × ℚ) where
  toCoalgHom := swapCoalgHom
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The automorphism of `ℚ × ℚ` induced by swapping the two objects of the discrete groupoid is a
morphism of weak Hopf algebras (`S = id`); it is not the identity (`swapHom_ne_id`). -/
def swapHom : WeakHopfAlgHom ℚ (ℚ × ℚ) (ℚ × ℚ) where
  toBialgHom := swapBialgHom
  map_antipode _ := rfl

theorem swapHom_apply (x : ℚ × ℚ) : swapHom.toBialgHom x = x.swap := rfl

/-- The morphism is not the identity: `e₁ ↦ e₂`. -/
theorem swapHom_ne_id : swapHom.toBialgHom ((1, 0) : ℚ × ℚ) ≠ (1, 0) := by
  rw [swapHom_apply]
  simp

end WeakHopfAlgebra.Sanity

open Coalgebra TensorProduct WithConv WeakHopfAlgebra

namespace QT.Witnesses.RingTheory.HopfAlgebra.Weak.Basic

section Pair

variable (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [CommSemiring R]

/-- The coalgebra on `Matrix n n R` in which every matrix unit is group-like: Mathlib's coalgebra
on `n → n → R`. -/
@[instance_reducible]
noncomputable def pairCoalgebra : Coalgebra R (Matrix n n R) :=
  inferInstanceAs (Coalgebra R (n → n → R))

/-- The transpose of matrices, as a linear map. -/
noncomputable def pairAntipode : Matrix n n R →ₗ[R] Matrix n n R :=
  (Matrix.transposeLinearEquiv n n R R).toLinearMap

attribute [local instance] pairCoalgebra

variable {n R}

/-- `Δ(x e_ij) = e_ij ⊗ x e_ij`. -/
theorem pair_comul_single (i j : n) (x : R) :
    comul (R := R) (Matrix.single i j x) = Matrix.single i j 1 ⊗ₜ[R] Matrix.single i j x := by
  rw [Matrix.single_eq_of_single_single, Matrix.single_eq_of_single_single]
  show comul (R := R) (Pi.single i (Pi.single j x) : n → n → R) = _
  simp only [Pi.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
    LinearMap.coe_single]
  rfl

/-- `ε(x e_ij) = x`. -/
theorem pair_counit_single (i j : n) (x : R) : counit (R := R) (Matrix.single i j x) = x := by
  rw [Matrix.single_eq_of_single_single]
  show counit (R := R) (Pi.single i (Pi.single j x) : n → n → R) = x
  simp only [Pi.counit_single, CommSemiring.counit_apply]

/-- `Δ(1) = ∑ᵢ e_ii ⊗ e_ii`. -/
theorem pair_comul_one :
    comul (R := R) (1 : Matrix n n R) = ∑ i, Matrix.single i i 1 ⊗ₜ[R] Matrix.single i i 1 := by
  rw [← Matrix.sum_single_one, map_sum]
  simp only [pair_comul_single]

omit [Fintype n] in
/-- The transpose sends `x e_ij` to `x e_ji`. -/
theorem pairAntipode_single (i j : n) (x : R) :
    pairAntipode n R (Matrix.single i j x) = Matrix.single j i x :=
  Matrix.transpose_single i j x

/-- Products of matrix units: `e_ij e_kl = δ_jk e_il`. -/
theorem pair_single_mul_single (i j k l : n) (x y : R) :
    Matrix.single i j x * Matrix.single k l y =
      if j = k then Matrix.single i l (x * y) else 0 := by
  split_ifs with h
  · rw [h, Matrix.single_mul_single_same]
  · rw [Matrix.single_mul_single_of_ne (h := h)]

/-- Reindexing along a permutation sends `e_ij` to `e_{σi σj}`. -/
theorem pair_reindex_single (σ : Equiv.Perm n) (i j : n) (x : R) :
    Matrix.reindexAlgEquiv R R σ (Matrix.single i j x) = Matrix.single (σ i) (σ j) x := by
  simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_single_equiv,
    Equiv.symm_symm]

/-- `ε_t(x e_ij) = x e_ii`: the target of the arrow `i ← j`. -/
theorem pair_targetCounitalMap_single (i j : n) (x : R) :
    targetCounitalMap R (Matrix n n R) (Matrix.single i j x) = Matrix.single i i x := by
  simp only [targetCounitalMap, pair_comul_one, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearMap.flip_apply, mk_apply, LinearMap.mulLeft_apply, Finset.sum_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_sum, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, Matrix.smul_single, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.single_mul_single_same, one_mul, pair_counit_single]
  · intro k _ hki
    rw [pair_single_mul_single, if_neg hki, map_zero, Matrix.single_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `ε_s(x e_ij) = x e_jj`: the source of the arrow `i ← j`. -/
theorem pair_sourceCounitalMap_single (i j : n) (x : R) :
    sourceCounitalMap R (Matrix n n R) (Matrix.single i j x) = Matrix.single j j x := by
  simp only [sourceCounitalMap, pair_comul_one, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, mk_apply, LinearMap.mulRight_apply, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_sum, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.single_mul_single_same, mul_one, pair_counit_single]
  · intro k _ hkj
    rw [pair_single_mul_single, if_neg (Ne.symm hkj), map_zero, Matrix.single_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

variable (n R) in
/-- The groupoid algebra of the pair groupoid on `n`: `Matrix n n R` with `Δ(e_ij) = e_ij ⊗ e_ij`,
`ε(e_ij) = 1` and the transpose as antipode. -/
@[instance_reducible]
noncomputable def pairWeakHopfAlgebra : WeakHopfAlgebra R (Matrix n n R) where
  toAlgebra := Matrix.instAlgebra
  toCoalgebra := pairCoalgebra n R
  comul_mul a b := by
    induction a using Matrix.induction_on' with
    | h_zero => simp only [zero_mul, map_zero]
    | h_add p q hp hq => simp only [add_mul, map_add, hp, hq]
    | h_std_basis i j x =>
      induction b using Matrix.induction_on' with
      | h_zero => simp only [mul_zero, map_zero]
      | h_add p q hp hq => simp only [mul_add, map_add, hp, hq]
      | h_std_basis k l y =>
        rw [pair_comul_single, pair_comul_single, Algebra.TensorProduct.tmul_mul_tmul,
          pair_single_mul_single, pair_single_mul_single]
        split_ifs
        · rw [pair_comul_single, mul_one]
        · rw [map_zero, zero_tmul]
  rTensor_comul_comul_one := by
    simp only [pair_comul_one, map_sum, LinearMap.rTensor_tmul, pair_comul_single, sum_tmul,
      tmul_sum, TensorProduct.assoc_symm_tmul, Finset.mul_sum, Finset.sum_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, pair_single_mul_single, tmul_ite, one_mul,
      ite_tmul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rTensor_comul_comul_one' := by
    simp only [pair_comul_one, map_sum, LinearMap.rTensor_tmul, pair_comul_single, tmul_sum,
      TensorProduct.assoc_symm_tmul, sum_tmul, Finset.mul_sum, Finset.sum_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, pair_single_mul_single, mul_one, tmul_ite,
      ite_tmul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  counit_mul_mul f g h := by
    induction g using Matrix.induction_on' with
    | h_zero => simp only [mul_zero, zero_mul, map_zero]
    | h_add a b ha hb => simp only [mul_add, add_mul, map_add, ha, hb]
    | h_std_basis k l y =>
      rw [pair_comul_single, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      induction f using Matrix.induction_on' with
      | h_zero => simp only [zero_mul, map_zero]
      | h_add a b ha hb => simp only [add_mul, map_add, ha, hb]
      | h_std_basis i j x =>
        induction h using Matrix.induction_on' with
        | h_zero => simp only [mul_zero, map_zero]
        | h_add a b ha hb => simp only [mul_add, map_add, ha, hb]
        | h_std_basis p q z =>
          simp only [pair_single_mul_single, ite_mul, zero_mul]
          split_ifs <;> simp only [pair_counit_single, map_zero, zero_mul, mul_zero]
          ring
  counit_mul_mul' f g h := by
    induction g using Matrix.induction_on' with
    | h_zero => simp only [mul_zero, zero_mul, map_zero]
    | h_add a b ha hb => simp only [mul_add, add_mul, map_add, ha, hb]
    | h_std_basis k l y =>
      rw [pair_comul_single, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      induction f using Matrix.induction_on' with
      | h_zero => simp only [zero_mul, mul_zero, map_zero]
      | h_add a b ha hb => simp only [add_mul, mul_add, map_add, ha, hb]
      | h_std_basis i j x =>
        induction h using Matrix.induction_on' with
        | h_zero => simp only [mul_zero, zero_mul, map_zero]
        | h_add a b ha hb => simp only [mul_add, add_mul, map_add, ha, hb]
        | h_std_basis p q z =>
          simp only [pair_single_mul_single, ite_mul, zero_mul]
          split_ifs <;> simp only [pair_counit_single, map_zero, zero_mul, mul_zero]
          ring
  antipode := pairAntipode n R
  mul_antipode_lTensor_comul h := by
    induction h using Matrix.induction_on' with
    | h_zero => simp only [map_zero]
    | h_add a b ha hb => simp only [map_add, ha, hb]
    | h_std_basis i j x =>
      simp only [pair_comul_single, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        pairAntipode_single, Matrix.single_mul_single_same, one_mul,
        pair_targetCounitalMap_single]
  mul_antipode_rTensor_comul h := by
    induction h using Matrix.induction_on' with
    | h_zero => simp only [map_zero]
    | h_add a b ha hb => simp only [map_add, ha, hb]
    | h_std_basis i j x =>
      simp only [pair_comul_single, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        pairAntipode_single, Matrix.single_mul_single_same, one_mul,
        pair_sourceCounitalMap_single]
  antipode_mul_antipode h := by
    induction h using Matrix.induction_on' with
    | h_zero => simp only [map_zero]
    | h_add a b ha hb => simp only [map_add, ha, hb]
    | h_std_basis i j x =>
      simp only [pair_comul_single, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
        LinearMap.comp_apply, LinearMap.mul'_apply, pairAntipode_single,
        Matrix.single_mul_single_same, one_mul, mul_one]

attribute [local instance] pairWeakHopfAlgebra

/-- A permutation `σ` of the objects of the pair groupoid induces the morphism of weak Hopf
algebras `e_ij ↦ e_{σi σj}` (Mathlib's `Matrix.reindexAlgEquiv`). -/
noncomputable def pairReindexHom (σ : Equiv.Perm n) :
    WeakHopfAlgHom R (Matrix n n R) (Matrix n n R) where
  toLinearMap := (Matrix.reindexAlgEquiv R R σ).toLinearMap
  map_one' := map_one (Matrix.reindexAlgEquiv R R σ)
  map_mul' := map_mul (Matrix.reindexAlgEquiv R R σ)
  counit_comp := Matrix.ext_linearMap R fun i j => LinearMap.ext fun x => by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Matrix.toLinearEquiv_reindexAlgEquiv,
      Matrix.coe_reindexLinearEquiv, Function.comp_apply, Matrix.singleLinearMap_apply,
      Matrix.reindex_apply, Matrix.submatrix_single_equiv, Equiv.symm_symm, pair_counit_single]
  map_comp_comul := Matrix.ext_linearMap R fun i j => LinearMap.ext fun x => by
    simp only [LinearMap.coe_comp, Function.comp_apply, Matrix.singleLinearMap_apply,
      pair_comul_single, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, pair_reindex_single,
      LinearEquiv.coe_coe, Matrix.toLinearEquiv_reindexAlgEquiv, Matrix.coe_reindexLinearEquiv,
      Matrix.reindex_apply, Matrix.submatrix_single_equiv, Equiv.symm_symm]
  map_antipode _ := Matrix.ext fun _ _ => rfl

end Pair

section Redundancy

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [WeakHopfAlgebra R A]
  [WeakHopfAlgebra R B]

/-- `id * S = ε_t` in the convolution algebra `End(A)`. -/
theorem conv_id_antipode :
    toConv (LinearMap.id : A →ₗ[R] A) * toConv (antipode R) = toConv (targetCounitalMap R A) :=
  WithConv.ext (LinearMap.ext fun h => mul_antipode_lTensor_comul h)

/-- `S * id = ε_s` in the convolution algebra `End(A)`. -/
theorem conv_antipode_id :
    toConv (antipode R) * toConv (LinearMap.id : A →ₗ[R] A) = toConv (sourceCounitalMap R A) :=
  WithConv.ext (LinearMap.ext fun h => mul_antipode_rTensor_comul h)

/-- `S * id * S = S` in the convolution algebra `End(A)`. -/
theorem conv_antipode_id_antipode :
    toConv (antipode R) * toConv (LinearMap.id : A →ₗ[R] A) * toConv (antipode R) =
      toConv (antipode R (A := A)) :=
  WithConv.ext (LinearMap.ext fun h => by
    rw [← antipode_mul_antipode h, show comul.rTensor A (comul h) =
      TensorProduct.map comul LinearMap.id (comul (R := R) h) from rfl, TensorProduct.map_map]
    rfl)

variable (φ : A →ₐc[R] B)

/-- An algebra map carries convolution products. -/
theorem bialgHom_comp_convMul (f g : A →ₗ[R] A) :
    toConv ((φ : A →ₗ[R] B) ∘ₗ (toConv f * toConv g).ofConv) =
      toConv ((φ : A →ₗ[R] B) ∘ₗ f) * toConv ((φ : A →ₗ[R] B) ∘ₗ g) :=
  WithConv.ext (LinearMap.ext fun h => by
    show φ (LinearMap.mul' R A (TensorProduct.map f g (comul h))) =
      LinearMap.mul' R B (TensorProduct.map (φ ∘ₗ f) (φ ∘ₗ g) (comul h))
    induction comul (R := R) h using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, map_mul,
        LinearMap.coe_comp, Function.comp_apply, BialgHom.coe_toLinearMap]
    | add x y hx hy => simp only [map_add, hx, hy])

/-- A coalgebra map carries convolution products. -/
theorem convMul_comp_bialgHom (f g : B →ₗ[R] B) :
    toConv ((toConv f * toConv g).ofConv ∘ₗ (φ : A →ₗ[R] B)) =
      toConv (f ∘ₗ (φ : A →ₗ[R] B)) * toConv (g ∘ₗ (φ : A →ₗ[R] B)) :=
  WithConv.ext (LinearMap.convMul_comp_coalgHom_distrib (toConv f) (toConv g)
    (φ : A →ₗc[R] B))

/-- A unital algebra and counital coalgebra map commutes with `ε_t`. -/
theorem comp_targetCounitalMap :
    (φ : A →ₗ[R] B) ∘ₗ targetCounitalMap R A = targetCounitalMap R B ∘ₗ (φ : A →ₗ[R] B) := by
  have h1 : comul (R := R) (1 : B) = TensorProduct.map (φ : A →ₗ[R] B) φ (comul (1 : A)) := by
    rw [CoalgHomClass.map_comp_comul_apply, map_one φ]
  refine LinearMap.ext fun h => ?_
  simp only [targetCounitalMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.mulLeft_apply, h1]
  induction comul (R := R) (1 : A) using TensorProduct.induction_on with
  | zero => simp only [zero_mul, map_zero]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, BialgHom.coe_toLinearMap, map_smul]
    rw [← map_mul, CoalgHomClass.counit_comp_apply]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]

/-- A unital algebra and counital coalgebra map commutes with `ε_s`. -/
theorem comp_sourceCounitalMap :
    (φ : A →ₗ[R] B) ∘ₗ sourceCounitalMap R A = sourceCounitalMap R B ∘ₗ (φ : A →ₗ[R] B) := by
  have h1 : comul (R := R) (1 : B) = TensorProduct.map (φ : A →ₗ[R] B) φ (comul (1 : A)) := by
    rw [CoalgHomClass.map_comp_comul_apply, map_one φ]
  refine LinearMap.ext fun h => ?_
  simp only [sourceCounitalMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.mk_apply, LinearMap.mulRight_apply, h1]
  induction comul (R := R) (1 : A) using TensorProduct.induction_on with
  | zero => simp only [mul_zero, map_zero]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, BialgHom.coe_toLinearMap, map_smul]
    rw [← map_mul, CoalgHomClass.counit_comp_apply]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

/-- A unital algebra and counital coalgebra map of weak Hopf algebras commutes with the
antipodes: `φ S = φ S * φ * φ S = S φ * φ * S φ = S φ` in the convolution algebra. -/
theorem map_antipode_of_bialgHom (a : A) : φ (antipode R a) = antipode R (φ a) := by
  have hFP := bialgHom_comp_convMul φ LinearMap.id (antipode R)
  rw [conv_id_antipode, ofConv_toConv, LinearMap.comp_id] at hFP
  have hPF := bialgHom_comp_convMul φ (antipode R) LinearMap.id
  rw [conv_antipode_id, ofConv_toConv, LinearMap.comp_id] at hPF
  have hPFP := bialgHom_comp_convMul φ
    (toConv (antipode R) * toConv (LinearMap.id : A →ₗ[R] A)).ofConv
    (antipode R)
  rw [toConv_ofConv, conv_antipode_id_antipode, ofConv_toConv, conv_antipode_id, ofConv_toConv,
    hPF] at hPFP
  have hFQ := convMul_comp_bialgHom φ LinearMap.id (antipode R)
  rw [conv_id_antipode, ofConv_toConv, LinearMap.id_comp] at hFQ
  have hQF := convMul_comp_bialgHom φ (antipode R) LinearMap.id
  rw [conv_antipode_id, ofConv_toConv, LinearMap.id_comp] at hQF
  have hQFQ := convMul_comp_bialgHom φ
    (toConv (antipode R) * toConv (LinearMap.id : B →ₗ[R] B)).ofConv
    (antipode R)
  rw [toConv_ofConv, conv_antipode_id_antipode, ofConv_toConv, conv_antipode_id, ofConv_toConv,
    hQF] at hQFQ
  have key : toConv ((φ : A →ₗ[R] B) ∘ₗ antipode R) = toConv (antipode R ∘ₗ (φ : A →ₗ[R] B)) :=
    calc _ = toConv ((φ : A →ₗ[R] B) ∘ₗ antipode R) * toConv (φ : A →ₗ[R] B) *
          toConv ((φ : A →ₗ[R] B) ∘ₗ antipode R) := hPFP
      _ = toConv ((φ : A →ₗ[R] B) ∘ₗ antipode R) *
          toConv ((φ : A →ₗ[R] B) ∘ₗ targetCounitalMap R A) := by rw [mul_assoc, hFP]
      _ = toConv ((φ : A →ₗ[R] B) ∘ₗ antipode R) * toConv (φ : A →ₗ[R] B) *
          toConv (antipode R ∘ₗ (φ : A →ₗ[R] B)) := by
        rw [comp_targetCounitalMap, hFQ, mul_assoc]
      _ = toConv (sourceCounitalMap R B ∘ₗ (φ : A →ₗ[R] B)) *
          toConv (antipode R ∘ₗ (φ : A →ₗ[R] B)) := by
        rw [← hPF, comp_sourceCounitalMap]
      _ = _ := by rw [hQF, ← hQFQ]
  exact LinearMap.congr_fun (congrArg ofConv key) a

end Redundancy

local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℚ

/-- `M₂(ℚ)`, the groupoid algebra of the connected groupoid on two objects (four arrows `e_ij`,
`Δ(e_ij) = e_ij ⊗ e_ij`, `ε(e_ij) = 1`, `S(e_ij) = e_ji`), as a weak Hopf algebra over `ℚ`.
This gives an instance of the setting of EGNO, Exercise 7.23.13 (printed p. 188, pdf p. 205).
The following are our own and are argued but not formalized: the choice `R = ℚ × ℚ`, the
identification `End_k F = End_ℚ(R) = M₂(ℚ)`, and the reading as a groupoid algebra (EGNO §7.23
names no groupoid). Also our own: the separability idempotent `Δ(1) = e₁₁ ⊗ e₁₁ + e₂₂ ⊗ e₂₂`
and the formulas for `Δ`, `ε`, `S` (the source prints none). The coalgebra is cocommutative and
`S² = id`. -/
@[instance_reducible]
noncomputable def instWeakHopfAlgebra : WeakHopfAlgebra ℚ 𝕄 :=
  pairWeakHopfAlgebra (Fin 2) ℚ

attribute [local instance] instWeakHopfAlgebra

/-- The antipode of `M₂(ℚ)` on matrix units: `S(x e_ij) = x e_ji`. -/
theorem instWeakHopfAlgebra_antipode_single (i j : Fin 2) (x : ℚ) :
    antipode ℚ (Matrix.single i j x : 𝕄) = Matrix.single j i x :=
  pairAntipode_single i j x

/-- Value row: `M₂(ℚ)` is genuinely weak, `Δ(1) ≠ 1 ⊗ 1`. -/
theorem instWeakHopfAlgebra_comul_one_ne :
    comul (R := ℚ) (1 : 𝕄) ≠ (1 : 𝕄) ⊗ₜ[ℚ] (1 : 𝕄) := by
  intro h
  have h' := congrArg (fun t => (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map
    (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2))
    (Matrix.entryLinearMap ℚ ℚ (1 : Fin 2) (1 : Fin 2))) t) h
  norm_num [pair_comul_one, Fin.sum_univ_two] at h'

/-- EGNO, Exercise 7.23.14 (printed p. 188, pdf p. 205), at `M₂(ℚ)`: we check that `Δ(1)` is
fixed by the flip `TensorProduct.comm` and that `S²` is the identity on `A_min`. Here
`Δ(1) = e₁₁ ⊗ e₁₁ + e₂₂ ⊗ e₂₂` is symmetric and `S²` is the identity on `A_min` (regularity is
EGNO (7.94), p. 188: `S²|A_min = id`). Here `S` is the transpose, so `S² = id` on all of
`M₂(ℚ)`: membership in `A_min` is not used and the exercise's implication is not exercised.
That `M₂(ℚ)` is the exercise's `End_k F` is our own identification and is not formalized. -/
theorem instWeakHopfAlgebra_regular :
    TensorProduct.comm ℚ 𝕄 𝕄 (comul (R := ℚ) (1 : 𝕄)) = comul (R := ℚ) (1 : 𝕄) ∧
      ∀ x ∈ minimalSubalgebra ℚ 𝕄, antipode ℚ (antipode ℚ x) = x := by
  refine ⟨?_, fun x _ => Matrix.transpose_transpose x⟩
  simp only [pair_comul_one, map_sum, TensorProduct.comm_tmul]

/-- At `M₂(ℚ)`, `A_min ≠ ℚ·1`, since it contains `e₁₁ = ε_t(e₁₁)` (cf. EGNO §7.23, printed
p. 188, pdf p. 205). For a Mathlib bialgebra `A_min = ⊥` (`minimalSubalgebra_of_bialgebra`). -/
theorem instWeakHopfAlgebra_minimalSubalgebra_ne_bot : minimalSubalgebra ℚ 𝕄 ≠ ⊥ := by
  intro h
  have hmem : Matrix.single (0 : Fin 2) 0 (1 : ℚ) ∈ minimalSubalgebra ℚ 𝕄 :=
    Algebra.subset_adjoin (Or.inl ⟨_, pair_targetCounitalMap_single 0 0 1⟩)
  rw [h, Algebra.mem_bot] at hmem
  obtain ⟨r, hr⟩ := hmem
  have h00 := congrArg (fun M : 𝕄 => M 0 0) hr
  have h11 := congrArg (fun M : 𝕄 => M 1 1) hr
  norm_num [Matrix.algebraMap_matrix_apply] at h00 h11
  rw [h00] at h11
  exact one_ne_zero h11

/-- The comultiplication `Δ' = Δ + D` on `M₂(ℚ)`, `D(x) = (x₁₁ - x₂₂) e₁₂ ⊗ e₁₂`. -/
noncomputable def skewComul : 𝕄 →ₗ[ℚ] 𝕄 ⊗[ℚ] 𝕄 :=
  comul + (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2) -
    Matrix.entryLinearMap ℚ ℚ (1 : Fin 2) (1 : Fin 2)).smulRight
      (Matrix.single 0 1 1 ⊗ₜ[ℚ] Matrix.single 0 1 1)

/-- `Δ'(1) = Δ(1)` for the skewed comultiplication. -/
theorem skewComul_one : skewComul 1 = comul (R := ℚ) (1 : 𝕄) := by
  simp only [skewComul, LinearMap.add_apply, LinearMap.coe_smulRight, LinearMap.sub_apply,
    Matrix.entryLinearMap_apply, Matrix.one_apply_eq, sub_self, zero_smul, add_zero]

/-- `(Δ' ⊗ id)Δ(1) ≠ (Δ ⊗ id)Δ(1)`: their coefficients of `e₁₂ ⊗ e₁₂ ⊗ e₁₁` are `1` and `0`. -/
theorem skewComul_rTensor_comul_one_ne :
    skewComul.rTensor 𝕄 (comul (R := ℚ) (1 : 𝕄)) ≠
      comul.rTensor 𝕄 (comul (R := ℚ) (1 : 𝕄)) := by
  intro h
  have h' := congrArg (fun t => (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map
    (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2))
      (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2)))
    (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2))) t) h
  norm_num [skewComul, pair_comul_one, Fin.sum_univ_two, pair_comul_single] at h'

/-- With `Δ` replaced by `2Δ`, multiplicativity of `Δ` fails at `(e₁₁, e₁₁)`. -/
theorem not_comul_mul_two_comul :
    ¬ ∀ a b : 𝕄, (2 : ℚ) • comul (R := ℚ) (a * b) =
      ((2 : ℚ) • comul (R := ℚ) a) * ((2 : ℚ) • comul (R := ℚ) b) := by
  intro hΔ
  have h := congrArg (fun t => (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map
    (counit (R := ℚ) (A := 𝕄)) (counit (R := ℚ) (A := 𝕄))) t)
    (hΔ (Matrix.single 0 0 1) (Matrix.single 0 0 1))
  norm_num [smul_mul_smul_comm, pair_comul_single, pair_counit_single] at h

/-- With `Δ` replaced by `skewComul`, the first unit axiom fails. -/
theorem not_rTensor_skewComul_one :
    ¬ skewComul.rTensor 𝕄 (skewComul 1) = skewComul 1 ⊗ₜ[ℚ] (1 : 𝕄) *
      (TensorProduct.assoc ℚ 𝕄 𝕄 𝕄).symm ((1 : 𝕄) ⊗ₜ skewComul 1) := by
  rw [skewComul_one, ← rTensor_comul_comul_one]
  exact skewComul_rTensor_comul_one_ne

/-- With `Δ` replaced by `skewComul`, the second unit axiom fails. -/
theorem not_rTensor_skewComul_one' :
    ¬ skewComul.rTensor 𝕄 (skewComul 1) =
      (TensorProduct.assoc ℚ 𝕄 𝕄 𝕄).symm ((1 : 𝕄) ⊗ₜ skewComul 1) *
        skewComul 1 ⊗ₜ[ℚ] (1 : 𝕄) := by
  rw [skewComul_one, ← rTensor_comul_comul_one']
  exact skewComul_rTensor_comul_one_ne

/-- With `ε` replaced by the trace, `ε(fgh) = ε(fg₁)ε(g₂h)` fails at `(e₂₁, e₁₂, 1)`. -/
theorem not_counit_mul_mul_trace :
    ¬ ∀ f g h : 𝕄, Matrix.trace (f * g * h) = LinearMap.mul' ℚ ℚ
      (TensorProduct.map (Matrix.traceLinearMap (Fin 2) ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ f)
        (Matrix.traceLinearMap (Fin 2) ℚ ℚ ∘ₗ LinearMap.mulRight ℚ h) (comul g)) := by
  intro hε
  have h := hε (Matrix.single 1 0 1) (Matrix.single 0 1 1) 1
  norm_num [pair_comul_single, Matrix.trace_single_eq_of_ne] at h

/-- With `ε` replaced by the trace, `ε(fgh) = ε(fg₂)ε(g₁h)` fails at `(e₂₁, e₁₂, 1)`. -/
theorem not_counit_mul_mul_trace' :
    ¬ ∀ f g h : 𝕄, Matrix.trace (f * g * h) = LinearMap.mul' ℚ ℚ
      (TensorProduct.map (Matrix.traceLinearMap (Fin 2) ℚ ℚ ∘ₗ LinearMap.mulRight ℚ h)
        (Matrix.traceLinearMap (Fin 2) ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ f) (comul g)) := by
  intro hε
  have h := hε (Matrix.single 1 0 1) (Matrix.single 0 1 1) 1
  norm_num [pair_comul_single, Matrix.trace_single_eq_of_ne] at h

/-- With `S` replaced by the identity (the antipode of `ℚ × ℚ`), `m(id ⊗ S)Δ = ε_t` fails at
`e₁₂`. -/
theorem not_mul_lTensor_comul_id :
    ¬ ∀ h : 𝕄, LinearMap.mul' ℚ 𝕄 ((LinearMap.id : 𝕄 →ₗ[ℚ] 𝕄).lTensor 𝕄 (comul h)) =
      targetCounitalMap ℚ 𝕄 h := by
  intro hS
  have h := congrArg (fun M : 𝕄 => M 0 0) (hS (Matrix.single 0 1 1))
  norm_num [pair_comul_single, pair_targetCounitalMap_single] at h

/-- With `S` replaced by the identity, `m(S ⊗ id)Δ = ε_s` fails at `e₁₂`. -/
theorem not_mul_rTensor_comul_id :
    ¬ ∀ h : 𝕄, LinearMap.mul' ℚ 𝕄 ((LinearMap.id : 𝕄 →ₗ[ℚ] 𝕄).rTensor 𝕄 (comul h)) =
      sourceCounitalMap ℚ 𝕄 h := by
  intro hS
  have h := congrArg (fun M : 𝕄 => M 1 1) (hS (Matrix.single 0 1 1))
  norm_num [pair_comul_single, pair_sourceCounitalMap_single] at h

/-- With `S` replaced by the identity, `S(h₁)h₂S(h₃) = S(h)` fails at `e₁₂`. -/
theorem not_antipode_mul_antipode_id :
    ¬ ∀ h : 𝕄, LinearMap.mul' ℚ 𝕄 (TensorProduct.map
      (LinearMap.mul' ℚ 𝕄 ∘ₗ (LinearMap.id : 𝕄 →ₗ[ℚ] 𝕄).rTensor 𝕄) LinearMap.id
        (comul.rTensor 𝕄 (comul h))) = h := by
  intro hS
  have h := congrArg (fun M : 𝕄 => M 0 1) (hS (Matrix.single 0 1 1))
  norm_num [pair_comul_single] at h

/-- With `ε` replaced by `2ε`, the counit law `(ε ⊗ id)Δ = 1 ⊗ ·` fails at `e₁₁`. -/
theorem not_rTensor_two_counit_comp_comul :
    ¬ ((2 : ℚ) • counit (R := ℚ) (A := 𝕄)).rTensor 𝕄 ∘ₗ comul = TensorProduct.mk ℚ ℚ 𝕄 1 := by
  intro hε
  have h := congrArg (fun t => TensorProduct.lid ℚ 𝕄 t 0 0)
    (LinearMap.congr_fun hε (Matrix.single 0 0 1))
  norm_num [pair_comul_single, pair_counit_single] at h

/-- With `ε` replaced by `2ε`, the counit law `(id ⊗ ε)Δ = · ⊗ 1` fails at `e₁₁`. -/
theorem not_lTensor_two_counit_comp_comul :
    ¬ ((2 : ℚ) • counit (R := ℚ) (A := 𝕄)).lTensor 𝕄 ∘ₗ comul =
      (TensorProduct.mk ℚ 𝕄 ℚ).flip 1 := by
  intro hε
  have h := congrArg (fun t => TensorProduct.rid ℚ 𝕄 t 0 0)
    (LinearMap.congr_fun hε (Matrix.single 0 0 1))
  norm_num [pair_comul_single, pair_counit_single] at h

/-- With `Δ` replaced by `Δ ∘ S` (`e_ij ↦ e_ji ⊗ e_ji`), coassociativity fails at `e₁₂`. -/
theorem not_coassoc_comul_comp_antipode :
    ¬ TensorProduct.assoc ℚ 𝕄 𝕄 𝕄 ∘ₗ (comul ∘ₗ pairAntipode (Fin 2) ℚ).rTensor 𝕄 ∘ₗ
        (comul ∘ₗ pairAntipode (Fin 2) ℚ) =
      (comul ∘ₗ pairAntipode (Fin 2) ℚ).lTensor 𝕄 ∘ₗ (comul ∘ₗ pairAntipode (Fin 2) ℚ) := by
  intro hΔ
  have h := congrArg (fun t => (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map
    (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2))
    (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (counit (R := ℚ) (A := 𝕄))
      (counit (R := ℚ) (A := 𝕄)))) t)
    (LinearMap.congr_fun hΔ (Matrix.single 0 1 1))
  norm_num [pair_comul_single, pairAntipode_single, pair_counit_single] at h

/-- The automorphism of `M₂(ℚ)` induced by the automorphism of the pair groupoid swapping its two
objects: `e_ij ↦ e_{σi σj}`, `σ = (1 2)`. It is a morphism of weak Hopf algebras in the sense
of ENO §4.1 (p. 14), where no example is printed; the example is our own. `map_antipode` holds
here by `rfl` (reindexing commutes with transposition); it is not an identity of all linear maps
(`not_map_antipode_mulLeft`). It follows from the other clauses for every unital algebra and
counital coalgebra map of weak Hopf algebras (`map_antipode_of_bialgHom`), so no competitor fails
it alone. -/
noncomputable def pairSwapHom : WeakHopfAlgHom ℚ 𝕄 𝕄 :=
  pairReindexHom (Equiv.swap 0 1)

/-- The range of `pairSwapHom` contains `1` and is closed under `Δ` (into the range of
`φ ⊗ φ`) and `S`. The proof uses only `map_one`, `map_comp_comul` and `map_antipode`, so the same
holds of every `WeakHopfAlgHom`; the swap is bijective, so its range is all of `M₂(ℚ)`. No weak
Hopf algebra structure on the range is constructed. Compare the discussion in ENO §4.1
(p. 14). -/
theorem pairSwapHom_image :
    (1 : 𝕄) ∈ Set.range pairSwapHom.toBialgHom ∧
      ∀ y ∈ Set.range pairSwapHom.toBialgHom,
        comul (R := ℚ) y ∈ Set.range (TensorProduct.map pairSwapHom.toLinearMap
          pairSwapHom.toLinearMap) ∧ antipode ℚ y ∈ Set.range pairSwapHom.toBialgHom := by
  refine ⟨⟨1, map_one pairSwapHom.toBialgHom⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨comul x, LinearMap.congr_fun pairSwapHom.map_comp_comul x⟩,
    ⟨antipode ℚ x, pairSwapHom.map_antipode x⟩⟩

/-- Value row: the swap is not the identity, `e₁₁ ↦ e₂₂`. -/
theorem pairSwapHom_single :
    pairSwapHom.toBialgHom (Matrix.single 0 0 1) = Matrix.single 1 1 1 := by
  show Matrix.reindexAlgEquiv ℚ ℚ (Equiv.swap (0 : Fin 2) 1) (Matrix.single 0 0 1) = _
  rw [pair_reindex_single, Equiv.swap_apply_left]

/-- Left multiplication by `e₁₁` in place of the swap: it does not preserve `1`. -/
theorem not_map_one_mulLeft : LinearMap.mulLeft ℚ (Matrix.single 0 0 1 : 𝕄) 1 ≠ 1 := by
  intro h
  have h' := congrArg (fun M : 𝕄 => M 1 1) h
  norm_num at h'

/-- The transpose in place of the swap: it is not multiplicative (`(e₁₂ e₂₁)ᵀ ≠ e₁₂ᵀ e₂₁ᵀ`). -/
theorem not_map_mul_transpose :
    pairAntipode (Fin 2) ℚ (Matrix.single 0 1 1 * Matrix.single 1 0 1) ≠
      pairAntipode (Fin 2) ℚ (Matrix.single 0 1 1) *
        pairAntipode (Fin 2) ℚ (Matrix.single 1 0 1) := by
  intro h
  have h' := congrArg (fun M : 𝕄 => M 0 0) h
  norm_num [pairAntipode_single] at h'

/-- The zero map in place of the swap: it does not preserve `ε`. -/
theorem not_counit_comp_zero : counit (R := ℚ) (A := 𝕄) ∘ₗ (0 : 𝕄 →ₗ[ℚ] 𝕄) ≠ counit := by
  intro h
  have h' := LinearMap.congr_fun h (Matrix.single 0 0 1)
  norm_num [pair_counit_single] at h'

/-- Twice the identity in place of the swap: it does not preserve `Δ`. -/
theorem not_map_comp_comul_two :
    TensorProduct.map ((2 : ℚ) • LinearMap.id) ((2 : ℚ) • LinearMap.id) ∘ₗ comul ≠
      comul ∘ₗ ((2 : ℚ) • LinearMap.id : 𝕄 →ₗ[ℚ] 𝕄) := by
  intro hΔ
  have h := congrArg (fun t => (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map
    (counit (R := ℚ) (A := 𝕄)) (counit (R := ℚ) (A := 𝕄))) t)
    (LinearMap.congr_fun hΔ (Matrix.single 0 0 1))
  norm_num [pair_comul_single, pair_counit_single] at h

/-- Left multiplication by `e₁₁` in place of the swap: it does not commute with `S` (at `e₁₂`). -/
theorem not_map_antipode_mulLeft :
    LinearMap.mulLeft ℚ (Matrix.single 0 0 1 : 𝕄) (antipode ℚ (Matrix.single 0 1 1)) ≠
      antipode ℚ (LinearMap.mulLeft ℚ (Matrix.single 0 0 1 : 𝕄) (Matrix.single 0 1 1)) := by
  intro h
  have h' := congrArg (fun M : 𝕄 => M 1 0) h
  norm_num [instWeakHopfAlgebra_antipode_single] at h'

/-- The linear map `ℚ × ℚ → M₂(ℚ)`, `(a, b) ↦ a e₁₁ + b e₂₂`. -/
noncomputable def diagLinearMap : ℚ × ℚ →ₗ[ℚ] 𝕄 :=
  Matrix.singleLinearMap ℚ 0 0 ∘ₗ LinearMap.fst ℚ ℚ ℚ +
    Matrix.singleLinearMap ℚ 1 1 ∘ₗ LinearMap.snd ℚ ℚ ℚ

/-- `diagLinearMap (a, b) = a e₁₁ + b e₂₂`. -/
theorem diagLinearMap_apply (x : ℚ × ℚ) :
    diagLinearMap x = Matrix.single 0 0 x.1 + Matrix.single 1 1 x.2 := rfl

/-- The morphism from `ℚ × ℚ` (`WeakHopfAlgebra.Sanity.instProd`, the discrete groupoid on two
objects, `S = id`) to `M₂(ℚ)` (the pair groupoid, `S` = transpose) induced by the inclusion of
groupoids: `(a, b) ↦ a e₁₁ + b e₂₂`. ENO §4.1 (p. 14) prints the definition and no example; the
model is ours. Unlike `pairSwapHom` it is not surjective. Its source antipode is the identity and
the transpose fixes its range, so `map_antipode` moves no element here; the clause follows from the
other clauses (`map_antipode_of_bialgHom`).
Witness: uncited. -/
noncomputable def diagHom : WeakHopfAlgHom ℚ (ℚ × ℚ) 𝕄 where
  toLinearMap := diagLinearMap
  map_one' := by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, diagLinearMap_apply, Prod.fst_one,
      Prod.snd_one]
    rw [← Matrix.sum_single_one, Fin.sum_univ_two]
  map_mul' x y := by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, diagLinearMap_apply, Prod.fst_mul,
      Prod.snd_mul, mul_add, add_mul, Matrix.single_mul_single_same, ne_eq, one_ne_zero,
      not_false_eq_true, Matrix.single_mul_single_of_ne, add_zero, zero_ne_one, zero_add]
  counit_comp := LinearMap.ext fun x => by
    simp only [LinearMap.coe_comp, Function.comp_apply, diagLinearMap_apply, map_add,
      pair_counit_single, Prod.counit_apply, CommSemiring.counit_apply]
  map_comp_comul := LinearMap.ext fun x => by
    simp only [LinearMap.coe_comp, Function.comp_apply, Prod.comul_apply, CommSemiring.comul_apply,
      TensorProduct.map_tmul, LinearMap.coe_inl, LinearMap.coe_inr, map_add, diagLinearMap_apply,
      Matrix.single_zero, add_zero, zero_add, pair_comul_single]
  map_antipode x := by
    show diagLinearMap x = antipode ℚ (diagLinearMap x)
    rw [diagLinearMap_apply, map_add, instWeakHopfAlgebra_antipode_single,
      instWeakHopfAlgebra_antipode_single]

/-- Value row. The range of `diagHom` contains `1` and is closed under `Δ` (into the range of
`φ ⊗ φ`) and `S`; it is a proper subspace (`e₁₂` is not in it). The first two clauses hold of every
`WeakHopfAlgHom`; only the last is particular to `diagHom`. No weak Hopf algebra structure on the
range is constructed. -/
theorem diagHom_image :
    (1 : 𝕄) ∈ Set.range diagHom.toBialgHom ∧
      (∀ y ∈ Set.range diagHom.toBialgHom,
        comul (R := ℚ) y ∈ Set.range (TensorProduct.map diagHom.toLinearMap
          diagHom.toLinearMap) ∧ antipode ℚ y ∈ Set.range diagHom.toBialgHom) ∧
      Matrix.single 0 1 1 ∉ Set.range diagHom.toBialgHom := by
  refine ⟨⟨1, map_one diagHom.toBialgHom⟩, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨comul x, LinearMap.congr_fun diagHom.map_comp_comul x⟩,
      ⟨antipode ℚ x, diagHom.map_antipode x⟩⟩
  · rintro ⟨x, hx⟩
    have hx' : diagLinearMap x = Matrix.single 0 1 1 := hx
    have h := congrArg (fun M : 𝕄 => M 0 1) hx'
    norm_num [diagLinearMap_apply] at h

/-- `x e_ii` lies in the range of `diagHom`. -/
theorem single_mem_range_diagHom (i : Fin 2) (x : ℚ) :
    Matrix.single i i x ∈ Set.range diagHom.toBialgHom := by
  match i with
  | 0 => exact ⟨(x, 0), by
      show diagLinearMap (x, 0) = _
      rw [diagLinearMap_apply, Matrix.single_zero, add_zero]⟩
  | 1 => exact ⟨(0, x), by
      show diagLinearMap (0, x) = _
      rw [diagLinearMap_apply, Matrix.single_zero, zero_add]⟩

/-- The range of `diagHom` is `A_min` of `M₂(ℚ)`, the subalgebra generated by `A_t` and `A_s`.
Cf. ENO §4.1 (p. 15). That `A_min` is a weak Hopf subalgebra is not formalized here. -/
theorem range_diagHom :
    Set.range diagHom.toBialgHom = (minimalSubalgebra ℚ 𝕄 : Set 𝕄) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    show diagLinearMap x ∈ minimalSubalgebra ℚ 𝕄
    rw [diagLinearMap_apply, ← pair_targetCounitalMap_single (0 : Fin 2) 0 x.1,
      ← pair_targetCounitalMap_single (1 : Fin 2) 1 x.2]
    exact add_mem (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩))
      (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩))
  · have hle : minimalSubalgebra ℚ 𝕄 ≤ (diagHom.toBialgHom : ℚ × ℚ →ₐ[ℚ] 𝕄).range := by
      refine Algebra.adjoin_le ?_
      rintro _ (⟨M, rfl⟩ | ⟨M, rfl⟩)
      · induction M using Matrix.induction_on' with
        | h_zero => rw [map_zero]; exact zero_mem _
        | h_add p q hp hq => rw [map_add]; exact add_mem hp hq
        | h_std_basis i j x =>
          rw [pair_targetCounitalMap_single]
          obtain ⟨y, hy⟩ := single_mem_range_diagHom i x
          exact ⟨y, hy⟩
      · induction M using Matrix.induction_on' with
        | h_zero => rw [map_zero]; exact zero_mem _
        | h_add p q hp hq => rw [map_add]; exact add_mem hp hq
        | h_std_basis i j x =>
          rw [pair_sourceCounitalMap_single]
          obtain ⟨y, hy⟩ := single_mem_range_diagHom j x
          exact ⟨y, hy⟩
    intro y hy
    obtain ⟨x, hx⟩ := hle hy
    exact ⟨x, hx⟩

/-- At `M₂(ℚ)`, `e₁₂ ∉ A_min`, so `A_min ≠ A`. Thus `M₂(ℚ)` does not belong to the class of
weak Hopf algebras with `A_min = A` considered in ENO §4.1 (p. 15). -/
theorem instWeakHopfAlgebra_single_not_mem_minimalSubalgebra :
    (Matrix.single 0 1 1 : 𝕄) ∉ minimalSubalgebra ℚ 𝕄 := by
  rw [← SetLike.mem_coe, ← range_diagHom]
  exact diagHom_image.2.2

end QT.Witnesses.RingTheory.HopfAlgebra.Weak.Basic

namespace WeakHopfAlgebra.ClassSanity

open Coalgebra TensorProduct WeakHopfAlgebra.Sanity QT.Witnesses.RingTheory.HopfAlgebra.Weak.Basic

/-- A weak Hopf algebra need not have `Δ(1) = 1 ⊗ 1`: the algebra `ℚ × ℚ` of functions on two
points, with `Δ(1) = e₁ ⊗ e₁ + e₂ ⊗ e₂`, is one where it fails. -/
theorem exists_comul_one_ne_one :
    ∃ (A : Type) (_ : Semiring A) (_ : WeakHopfAlgebra ℚ A), comul (R := ℚ) (1 : A) ≠ 1 :=
  ⟨ℚ × ℚ, inferInstance, instProd, prod_comul_one_ne_one⟩

/-- The source's example: the matrix algebra `M₂(ℚ)`, with its usual algebra structure and the
weak Hopf algebra structure `pairWeakHopfAlgebra` of the pair groupoid on two points, has
`Δ(1) = e₁₁ ⊗ e₁₁ + e₂₂ ⊗ e₂₂`, which is not `1 ⊗ 1`. -/
theorem comul_one_matrix_two :
    letI : WeakHopfAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) := pairWeakHopfAlgebra (Fin 2) ℚ
    comul (R := ℚ) (1 : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.single 0 0 1 ⊗ₜ[ℚ] Matrix.single 0 0 1 +
        Matrix.single 1 1 1 ⊗ₜ[ℚ] Matrix.single 1 1 1 := by
  have h := pair_comul_one (n := Fin 2) (R := ℚ)
  rw [Fin.sum_univ_two] at h
  exact h

end WeakHopfAlgebra.ClassSanity

namespace WeakHopfAlgebra.Sanity

section Unit

/-- There is a weak Hopf algebra over `ℚ` whose counit does not preserve the unit:
`ε(1) = 2` in `ℚ × ℚ`. -/
theorem exists_counit_one_eq_two :
    ∃ (A : Type) (_ : Semiring A) (_ : WeakHopfAlgebra ℚ A), counit (R := ℚ) (1 : A) = 2 :=
  ⟨ℚ × ℚ, inferInstance, instProd, prod_counit_one⟩

open QT.Witnesses.RingTheory.HopfAlgebra.Weak.Basic in
/-- There is a weak Hopf algebra over `ℚ` with a system of `2 × 2` matrix units `e i j`,
`e₀₀ + e₁₁ = 1`, each sent by the coproduct to `e i j ⊗ e i j`: the algebra `M₂(ℚ)` of the pair
groupoid on two objects, with `Δ(1) = e₀₀ ⊗ e₀₀ + e₁₁ ⊗ e₁₁`. -/
theorem exists_weakHopfAlgebra_matrixUnits :
    ∃ (A : Type) (_ : Semiring A) (_ : WeakHopfAlgebra ℚ A) (e : Fin 2 → Fin 2 → A),
      e 0 1 ≠ 0 ∧ e 0 0 + e 1 1 = 1 ∧
      (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧
      ∀ i j, comul (R := ℚ) (e i j) = e i j ⊗ₜ[ℚ] e i j := by
  refine ⟨Matrix (Fin 2) (Fin 2) ℚ, inferInstance, pairWeakHopfAlgebra (Fin 2) ℚ,
    fun i j => Matrix.single i j 1, ?_, ?_, ?_, fun i j => pair_comul_single i j 1⟩
  · intro h
    have := congrFun (congrFun h 0) 1
    simp at this
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro i j k l
    rw [pair_single_mul_single, mul_one]

end Unit

section GroupLike

/-- A unit lies in the group `G(A)` exactly when its value is a group-like element. -/
theorem mem_groupLike_iff_isGroupLike {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] (u : Aˣ) : u ∈ groupLike R A ↔ IsGroupLike R (u : A) :=
  ⟨fun h => ⟨u.isUnit, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩

/-- Group-like elements of a weak Hopf algebra are closed under products. -/
theorem isGroupLike_mul {R A : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]
    {g h : A} (hg : IsGroupLike R g) (hh : IsGroupLike R h) : IsGroupLike R (g * h) := by
  have := (groupLike R A).mul_mem ((mem_groupLike_iff_isGroupLike hg.1.unit).2 (by simpa using hg))
    ((mem_groupLike_iff_isGroupLike hh.1.unit).2 (by simpa using hh))
  simpa using (mem_groupLike_iff_isGroupLike _).1 this

/-- The inverse of a group-like unit is group-like. -/
theorem isGroupLike_inv {R A : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]
    {u : Aˣ} (hu : IsGroupLike R (u : A)) : IsGroupLike R ((u⁻¹ : Aˣ) : A) :=
  (mem_groupLike_iff_isGroupLike _).1
    ((groupLike R A).inv_mem ((mem_groupLike_iff_isGroupLike u).2 hu))

/-- When `Δ(1) = 1 ⊗ 1`, as in a Hopf algebra, the group-like elements are the invertible `g`
with `Δ(g) = g ⊗ g`. -/
theorem isGroupLike_iff_of_comul_one {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CoalgebraStruct R A] (h1 : comul (R := R) (1 : A) = 1) (g : A) :
    IsGroupLike R g ↔ IsUnit g ∧ comul (R := R) g = g ⊗ₜ[R] g := by
  simp only [IsGroupLike, h1, mul_one, one_mul, and_self]

/-- The idempotent `(1, 0)` of `ℚ × ℚ` satisfies both coproduct identities of a group-like
element but is not invertible, so it is not group-like. -/
theorem not_isGroupLike_fst : ¬ IsGroupLike ℚ ((1, 0) : ℚ × ℚ) := fun h => by
  have := h.1
  rw [Prod.isUnit_iff] at this
  exact not_isUnit_zero this.2

/-- The unit of `ℚ × ℚ` is group-like although `Δ(1) ≠ 1 ⊗ 1`. -/
theorem isGroupLike_one_prod : IsGroupLike ℚ (1 : ℚ × ℚ) :=
  isGroupLike_one

/-- A weak Hopf algebra structure on `ℚ × ℚ` whose group of group-like elements is trivial. -/
theorem exists_groupLike_prod_eq_bot :
    ∃ (_ : WeakHopfAlgebra ℚ (ℚ × ℚ)), groupLike ℚ (ℚ × ℚ) = ⊥ := by
  refine ⟨instProd, ?_⟩
  rw [eq_bot_iff]
  intro u hu
  obtain ⟨h1, -⟩ := hu
  have h11 := congrArg (fun t => LinearMap.mul' ℚ ℚ
    (TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) t)) h1
  have h22 := congrArg (fun t => LinearMap.mul' ℚ ℚ
    (TensorProduct.map (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) t)) h1
  have hu1 : (u : ℚ × ℚ).1 ≠ 0 := (Prod.isUnit_iff.1 u.isUnit).1.ne_zero
  have hu2 : (u : ℚ × ℚ).2 ≠ 0 := (Prod.isUnit_iff.1 u.isUnit).2.ne_zero
  simp [mul_add, Algebra.TensorProduct.tmul_mul_tmul] at h11 h22
  rw [Subgroup.mem_bot]
  ext
  · exact mul_left_cancel₀ hu1 (h11.symm.trans (mul_one _).symm)
  · exact mul_left_cancel₀ hu2 (h22.symm.trans (mul_one _).symm)

end GroupLike

section PairGroupLike

variable [CoalgebraStruct ℚ (Matrix (Fin 2) (Fin 2) ℚ)]

/-- For every coalgebra structure on `M₂(ℚ)` with `Δ(e_ij) = e_ij ⊗ e_ij`, as in the algebra of the
pair groupoid on two objects, the permutation matrix `e₀₁ + e₁₀` is group-like, although it is not
sent to its own tensor square. -/
theorem isGroupLike_swap_of_comul_single
    (hΔ : ∀ i j : Fin 2, comul (R := ℚ) (Matrix.single i j (1 : ℚ)) =
      Matrix.single i j 1 ⊗ₜ[ℚ] Matrix.single i j 1) :
    IsGroupLike ℚ (Matrix.single 0 1 1 + Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  have h1 : comul (R := ℚ) (1 : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.single 0 0 1 ⊗ₜ[ℚ] Matrix.single 0 0 1 +
        Matrix.single 1 1 1 ⊗ₜ[ℚ] Matrix.single 1 1 1 := by
    rw [← hΔ, ← hΔ, ← map_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨IsUnit.of_mul_eq_one (Matrix.single 0 1 1 + Matrix.single 1 0 1) ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single_apply]
  · rw [h1, map_add, hΔ, hΔ]
    simp only [add_tmul, tmul_add, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul]
    simp
    abel
  · rw [h1, map_add, hΔ, hΔ]
    simp only [add_tmul, tmul_add, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul]
    simp

/-- For every coalgebra structure on `M₂(ℚ)` with `Δ(e_ij) = e_ij ⊗ e_ij` the invertible diagonal
matrix `2 e₀₀ + e₁₁` is not group-like. -/
theorem not_isGroupLike_diag_of_comul_single
    (hΔ : ∀ i j : Fin 2, comul (R := ℚ) (Matrix.single i j (1 : ℚ)) =
      Matrix.single i j 1 ⊗ₜ[ℚ] Matrix.single i j 1) :
    ¬ IsGroupLike ℚ (Matrix.single 0 0 2 + Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rintro ⟨-, h, -⟩
  have h1 : comul (R := ℚ) (1 : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.single 0 0 1 ⊗ₜ[ℚ] Matrix.single 0 0 1 +
        Matrix.single 1 1 1 ⊗ₜ[ℚ] Matrix.single 1 1 1 := by
    rw [← hΔ, ← hΔ, ← map_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h2 : (Matrix.single 0 0 2 : Matrix (Fin 2) (Fin 2) ℚ) = (2 : ℚ) • Matrix.single 0 0 1 := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_add, hΔ, h2, map_smul, hΔ] at h
  have h' := congrArg (fun t => LinearMap.mul' ℚ ℚ (TensorProduct.map
    (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2))
    (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2)) t)) h
  simp [add_tmul, tmul_add, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
    TensorProduct.smul_tmul'] at h'

end PairGroupLike

section CounitalValues

/-- The value of the target counital map on the arrow `e₀₁` of `M₂(ℚ)`, for every coalgebra
structure with `Δ(1) = e₀₀ ⊗ e₀₀ + e₁₁ ⊗ e₁₁` and `ε(e_ij) = 1`: the target object, `e₀₀`. -/
theorem targetCounitalMap_single_of_comul_one [CoalgebraStruct ℚ (Matrix (Fin 2) (Fin 2) ℚ)]
    (hΔ : comul (R := ℚ) (1 : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.single 0 0 1 ⊗ₜ[ℚ] Matrix.single 0 0 1 + Matrix.single 1 1 1 ⊗ₜ[ℚ] Matrix.single 1 1 1)
    (hε : ∀ i j : Fin 2, counit (R := ℚ) (Matrix.single i j (1 : ℚ)) = 1) :
    targetCounitalMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix.single 0 1 1) = Matrix.single 0 0 1 := by
  simp only [targetCounitalMap, hΔ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.flip_apply, mk_apply, LinearMap.mulLeft_apply, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_add, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul]
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (h := by decide), mul_one, hε,
    map_zero, one_smul, zero_smul, add_zero]

/-- The value of the source counital map on the arrow `e₀₁` of `M₂(ℚ)`, for every coalgebra
structure with `Δ(1) = e₀₀ ⊗ e₀₀ + e₁₁ ⊗ e₁₁` and `ε(e_ij) = 1`: the source object, `e₁₁`. -/
theorem sourceCounitalMap_single_of_comul_one [CoalgebraStruct ℚ (Matrix (Fin 2) (Fin 2) ℚ)]
    (hΔ : comul (R := ℚ) (1 : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.single 0 0 1 ⊗ₜ[ℚ] Matrix.single 0 0 1 + Matrix.single 1 1 1 ⊗ₜ[ℚ] Matrix.single 1 1 1)
    (hε : ∀ i j : Fin 2, counit (R := ℚ) (Matrix.single i j (1 : ℚ)) = 1) :
    sourceCounitalMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix.single 0 1 1) = Matrix.single 1 1 1 := by
  simp only [sourceCounitalMap, hΔ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    mk_apply, LinearMap.mulRight_apply, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul]
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (h := by decide), mul_one, hε,
    map_zero, one_smul, zero_smul, zero_add]

end CounitalValues

section CounitalBases


variable {R : Type*} {A : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]

/-- The target counital map fixes the unit: `ε_t(1) = 1`. -/
theorem targetCounitalMap_one : targetCounitalMap R A 1 = 1 := by
  simp only [targetCounitalMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.flip_apply, mk_apply, LinearMap.mulLeft_apply, ← Algebra.TensorProduct.one_def,
    mul_one, rTensor_counit_comul]
  rw [Algebra.TensorProduct.one_def, TensorProduct.lid_tmul, one_smul]

/-- The source counital map fixes the unit: `ε_s(1) = 1`. -/
theorem sourceCounitalMap_one : sourceCounitalMap R A 1 = 1 := by
  simp only [sourceCounitalMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    mk_apply, LinearMap.mulRight_apply, ← Algebra.TensorProduct.one_def,
    one_mul, lTensor_counit_comul]
  rw [Algebra.TensorProduct.one_def, TensorProduct.rid_tmul, one_smul]

/-- An element with `Δ(x) = Δ(1)(x ⊗ 1)` is fixed by the target counital map. -/
theorem targetCounitalMap_eq_self_of_comul {x : A}
    (hx : comul (R := R) x = comul 1 * (x ⊗ₜ[R] 1)) : targetCounitalMap R A x = x := by
  simp only [targetCounitalMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.flip_apply, mk_apply, LinearMap.mulLeft_apply, ← hx, rTensor_counit_comul,
    TensorProduct.lid_tmul, one_smul]

/-- An element with `Δ(x) = (1 ⊗ x)Δ(1)` is fixed by the source counital map. -/
theorem sourceCounitalMap_eq_self_of_comul {x : A}
    (hx : comul (R := R) x = (1 ⊗ₜ[R] x) * comul 1) : sourceCounitalMap R A x = x := by
  simp only [sourceCounitalMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    mk_apply, LinearMap.mulRight_apply, ← hx, lTensor_counit_comul,
    TensorProduct.rid_tmul, one_smul]

/-- The coproduct of a value of the target counital map: `Δ(ε_t(h)) = Δ(1)(ε_t(h) ⊗ 1)`. -/
theorem comul_targetCounitalMap (h : A) :
    comul (R := R) (targetCounitalMap R A h) = comul 1 * (targetCounitalMap R A h ⊗ₜ[R] 1) := by
  have h0 : ∀ t : A ⊗[R] A, TensorProduct.lid R A ((counit (R := R) (A := A)).rTensor A
      (t * (h ⊗ₜ[R] (1 : A)))) = TensorProduct.lid R A
        ((counit (R := R) (A := A) ∘ₗ LinearMap.mulRight R h).rTensor A t) := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  have h1 : ∀ t : A ⊗[R] A, comul (R := R) (TensorProduct.lid R A
      ((counit (R := R) (A := A) ∘ₗ LinearMap.mulRight R h).rTensor A t)) =
      TensorProduct.lid R (A ⊗[R] A)
        ((counit (R := R) (A := A) ∘ₗ LinearMap.mulRight R h).rTensor (A ⊗[R] A)
          ((comul (R := R) (A := A)).lTensor A t)) := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  have h2 : ∀ s t : A ⊗[R] A, TensorProduct.lid R (A ⊗[R] A)
      ((counit (R := R) (A := A) ∘ₗ LinearMap.mulRight R h).rTensor (A ⊗[R] A)
        (TensorProduct.assoc R A A A ((TensorProduct.assoc R A A A).symm ((1 : A) ⊗ₜ[R] t) *
          s ⊗ₜ[R] (1 : A)))) = t * (TensorProduct.lid R A
            ((counit (R := R) (A := A) ∘ₗ LinearMap.mulRight R h).rTensor A s) ⊗ₜ[R] (1 : A)) := by
    intro s t
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, mul_add, map_add, hx, hy]
    | tmul a b =>
      induction t with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, add_mul, hx, hy]
      | tmul c d =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul']
  have e : targetCounitalMap R A h = TensorProduct.lid R A
      ((counit (R := R) (A := A) ∘ₗ LinearMap.mulRight R h).rTensor A (comul (R := R) (1 : A))) :=
    h0 _
  rw [e, h1, ← Coalgebra.coassoc_apply, WeakHopfAlgebra.rTensor_comul_comul_one', h2]

/-- The coproduct of a value of the source counital map: `Δ(ε_s(h)) = (1 ⊗ ε_s(h))Δ(1)`. -/
theorem comul_sourceCounitalMap (h : A) :
    comul (R := R) (sourceCounitalMap R A h) =
      ((1 : A) ⊗ₜ[R] sourceCounitalMap R A h) * comul 1 := by
  have h0 : ∀ t : A ⊗[R] A, TensorProduct.rid R A ((counit (R := R) (A := A)).lTensor A
      (((1 : A) ⊗ₜ[R] h) * t)) = TensorProduct.rid R A
        ((counit (R := R) (A := A) ∘ₗ LinearMap.mulLeft R h).lTensor A t) := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  have h1 : ∀ t : A ⊗[R] A, comul (R := R) (TensorProduct.rid R A
      ((counit (R := R) (A := A) ∘ₗ LinearMap.mulLeft R h).lTensor A t)) =
      TensorProduct.rid R (A ⊗[R] A)
        ((counit (R := R) (A := A) ∘ₗ LinearMap.mulLeft R h).lTensor (A ⊗[R] A)
          ((comul (R := R) (A := A)).rTensor A t)) := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  have h2 : ∀ s t : A ⊗[R] A, TensorProduct.rid R (A ⊗[R] A)
      ((counit (R := R) (A := A) ∘ₗ LinearMap.mulLeft R h).lTensor (A ⊗[R] A)
        ((TensorProduct.assoc R A A A).symm ((1 : A) ⊗ₜ[R] t) * s ⊗ₜ[R] (1 : A))) =
      ((1 : A) ⊗ₜ[R] TensorProduct.rid R A
        ((counit (R := R) (A := A) ∘ₗ LinearMap.mulLeft R h).lTensor A t)) * s := by
    intro s t
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, mul_add, map_add, hx, hy]
    | tmul a b =>
      induction t with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, add_mul, hx, hy]
      | tmul c d =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul']
  have e : sourceCounitalMap R A h = TensorProduct.rid R A
      ((counit (R := R) (A := A) ∘ₗ LinearMap.mulLeft R h).lTensor A (comul (R := R) (1 : A))) :=
    h0 _
  rw [e, h1, WeakHopfAlgebra.rTensor_comul_comul_one', h2]

/-- The condition `Δ(x) = Δ(1)(x ⊗ 1)` is closed under products. -/
theorem comul_mul_eq_of_comul_eq {x y : A} (hx : comul (R := R) x = comul 1 * (x ⊗ₜ[R] 1))
    (hy : comul (R := R) y = comul 1 * (y ⊗ₜ[R] 1)) :
    comul (R := R) (x * y) = comul 1 * ((x * y) ⊗ₜ[R] 1) := by
  calc comul (R := R) (x * y) = comul x * (comul 1 * (y ⊗ₜ[R] 1)) := by rw [comul_mul, ← hy]
    _ = comul x * (y ⊗ₜ[R] 1) := by rw [← mul_assoc, ← comul_mul, mul_one]
    _ = comul 1 * ((x * y) ⊗ₜ[R] 1) := by
      rw [hx, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The condition `Δ(x) = (1 ⊗ x)Δ(1)` is closed under products. -/
theorem comul_mul_eq_of_comul_eq' {x y : A} (hx : comul (R := R) x = (1 ⊗ₜ[R] x) * comul 1)
    (hy : comul (R := R) y = (1 ⊗ₜ[R] y) * comul 1) :
    comul (R := R) (x * y) = (1 ⊗ₜ[R] (x * y)) * comul 1 := by
  calc comul (R := R) (x * y) = (1 ⊗ₜ[R] x) * comul 1 * comul y := by rw [comul_mul, ← hx]
    _ = (1 ⊗ₜ[R] x) * comul y := by rw [mul_assoc, ← comul_mul, one_mul]
    _ = (1 ⊗ₜ[R] (x * y)) * comul 1 := by
      rw [hy, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The target base `A_t = ε_t(A)` consists of the `x` with `Δ(x) = Δ(1)(x ⊗ 1)`. -/
theorem mem_range_targetCounitalMap_iff (x : A) :
    x ∈ LinearMap.range (targetCounitalMap R A) ↔ comul (R := R) x = comul 1 * (x ⊗ₜ[R] 1) :=
  ⟨fun ⟨h, hh⟩ => hh ▸ comul_targetCounitalMap h,
    fun hx => ⟨x, targetCounitalMap_eq_self_of_comul hx⟩⟩

/-- The source base `A_s = ε_s(A)` consists of the `x` with `Δ(x) = (1 ⊗ x)Δ(1)`. -/
theorem mem_range_sourceCounitalMap_iff (x : A) :
    x ∈ LinearMap.range (sourceCounitalMap R A) ↔ comul (R := R) x = (1 ⊗ₜ[R] x) * comul 1 :=
  ⟨fun ⟨h, hh⟩ => hh ▸ comul_sourceCounitalMap h,
    fun hx => ⟨x, sourceCounitalMap_eq_self_of_comul hx⟩⟩

/-- The target counital map is idempotent: `ε_t(ε_t(h)) = ε_t(h)`. -/
theorem targetCounitalMap_targetCounitalMap (h : A) :
    targetCounitalMap R A (targetCounitalMap R A h) = targetCounitalMap R A h :=
  targetCounitalMap_eq_self_of_comul (comul_targetCounitalMap h)

/-- The source counital map is idempotent: `ε_s(ε_s(h)) = ε_s(h)`. -/
theorem sourceCounitalMap_sourceCounitalMap (h : A) :
    sourceCounitalMap R A (sourceCounitalMap R A h) = sourceCounitalMap R A h :=
  sourceCounitalMap_eq_self_of_comul (comul_sourceCounitalMap h)

/-- The target counital map fixes products of its values: `A_t` is closed under products. -/
theorem targetCounitalMap_mul_targetCounitalMap (h g : A) :
    targetCounitalMap R A (targetCounitalMap R A h * targetCounitalMap R A g) =
      targetCounitalMap R A h * targetCounitalMap R A g :=
  targetCounitalMap_eq_self_of_comul
    (comul_mul_eq_of_comul_eq (comul_targetCounitalMap h) (comul_targetCounitalMap g))

/-- The source counital map fixes products of its values: `A_s` is closed under products. -/
theorem sourceCounitalMap_mul_sourceCounitalMap (h g : A) :
    sourceCounitalMap R A (sourceCounitalMap R A h * sourceCounitalMap R A g) =
      sourceCounitalMap R A h * sourceCounitalMap R A g :=
  sourceCounitalMap_eq_self_of_comul
    (comul_mul_eq_of_comul_eq' (comul_sourceCounitalMap h) (comul_sourceCounitalMap g))

/-- The target base `A_t = ε_t(A)` is a unital subalgebra of `A`. -/
theorem exists_subalgebra_eq_range_targetCounitalMap :
    ∃ S : Subalgebra R A, (S : Set A) = Set.range (targetCounitalMap R A) :=
  ⟨{ carrier := Set.range (targetCounitalMap R A)
     mul_mem' := by
       rintro _ _ ⟨h, rfl⟩ ⟨g, rfl⟩
       exact ⟨_, targetCounitalMap_mul_targetCounitalMap h g⟩
     one_mem' := ⟨1, targetCounitalMap_one⟩
     add_mem' := by
       rintro _ _ ⟨h, rfl⟩ ⟨g, rfl⟩
       exact ⟨h + g, map_add _ h g⟩
     zero_mem' := ⟨0, map_zero _⟩
     algebraMap_mem' := fun r => ⟨r • 1, by
       rw [map_smul, targetCounitalMap_one, Algebra.algebraMap_eq_smul_one]⟩ }, rfl⟩

/-- The source base `A_s = ε_s(A)` is a unital subalgebra of `A`. -/
theorem exists_subalgebra_eq_range_sourceCounitalMap :
    ∃ S : Subalgebra R A, (S : Set A) = Set.range (sourceCounitalMap R A) :=
  ⟨{ carrier := Set.range (sourceCounitalMap R A)
     mul_mem' := by
       rintro _ _ ⟨h, rfl⟩ ⟨g, rfl⟩
       exact ⟨_, sourceCounitalMap_mul_sourceCounitalMap h g⟩
     one_mem' := ⟨1, sourceCounitalMap_one⟩
     add_mem' := by
       rintro _ _ ⟨h, rfl⟩ ⟨g, rfl⟩
       exact ⟨h + g, map_add _ h g⟩
     zero_mem' := ⟨0, map_zero _⟩
     algebraMap_mem' := fun r => ⟨r • 1, by
       rw [map_smul, sourceCounitalMap_one, Algebra.algebraMap_eq_smul_one]⟩ }, rfl⟩

/-- The target and source bases commute: `ε_t(h) ε_s(g) = ε_s(g) ε_t(h)`. -/
theorem targetCounitalMap_mul_sourceCounitalMap_comm (h g : A) :
    targetCounitalMap R A h * sourceCounitalMap R A g =
      sourceCounitalMap R A g * targetCounitalMap R A h := by
  have ht : ∀ t : A ⊗[R] A, TensorProduct.lid R A ((counit (R := R) (A := A)).rTensor A
      (t * (h ⊗ₜ[R] (1 : A)))) = TensorProduct.lid R A
        ((counit (R := R) (A := A) ∘ₗ LinearMap.mulRight R h).rTensor A t) := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hs : ∀ t : A ⊗[R] A, TensorProduct.rid R A ((counit (R := R) (A := A)).lTensor A
      (((1 : A) ⊗ₜ[R] g) * t)) = TensorProduct.rid R A
        ((counit (R := R) (A := A) ∘ₗ LinearMap.mulLeft R g).lTensor A t) := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  have h1 : ∀ s t : A ⊗[R] A, TensorProduct.lid R A (TensorProduct.map
      (counit (R := R) (A := A) ∘ₗ LinearMap.mulRight R h)
      ((TensorProduct.rid R A).toLinearMap ∘ₗ
        (counit (R := R) (A := A) ∘ₗ LinearMap.mulLeft R g).lTensor A)
      (TensorProduct.assoc R A A A (s ⊗ₜ[R] (1 : A) *
        (TensorProduct.assoc R A A A).symm ((1 : A) ⊗ₜ[R] t)))) =
      TensorProduct.lid R A ((counit (R := R) (A := A) ∘ₗ LinearMap.mulRight R h).rTensor A s) *
        TensorProduct.rid R A
          ((counit (R := R) (A := A) ∘ₗ LinearMap.mulLeft R g).lTensor A t) := by
    intro s t
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, add_mul, map_add, hx, hy]
    | tmul a b =>
      induction t with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, mul_add, hx, hy]
      | tmul c d =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, smul_smul]
  have h2 : ∀ s t : A ⊗[R] A, TensorProduct.lid R A (TensorProduct.map
      (counit (R := R) (A := A) ∘ₗ LinearMap.mulRight R h)
      ((TensorProduct.rid R A).toLinearMap ∘ₗ
        (counit (R := R) (A := A) ∘ₗ LinearMap.mulLeft R g).lTensor A)
      (TensorProduct.assoc R A A A ((TensorProduct.assoc R A A A).symm ((1 : A) ⊗ₜ[R] t) *
        s ⊗ₜ[R] (1 : A)))) =
      TensorProduct.rid R A ((counit (R := R) (A := A) ∘ₗ LinearMap.mulLeft R g).lTensor A t) *
        TensorProduct.lid R A
          ((counit (R := R) (A := A) ∘ₗ LinearMap.mulRight R h).rTensor A s) := by
    intro s t
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, mul_add, map_add, hx, hy]
    | tmul a b =>
      induction t with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, add_mul, hx, hy]
      | tmul c d =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, smul_smul, mul_comm]
  have et : targetCounitalMap R A h = TensorProduct.lid R A
      ((counit (R := R) (A := A) ∘ₗ LinearMap.mulRight R h).rTensor A (comul (R := R) (1 : A))) :=
    ht _
  have es : sourceCounitalMap R A g = TensorProduct.rid R A
      ((counit (R := R) (A := A) ∘ₗ LinearMap.mulLeft R g).lTensor A (comul (R := R) (1 : A))) :=
    hs _
  rw [et, es, ← h1, ← h2, ← WeakHopfAlgebra.rTensor_comul_comul_one,
    ← WeakHopfAlgebra.rTensor_comul_comul_one']

end CounitalBases

end WeakHopfAlgebra.Sanity
