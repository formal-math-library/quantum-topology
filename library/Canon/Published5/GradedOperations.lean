import Canon.Lemmas.Published5.GradedTensor

/-!
# The operations of the associated graded algebra and coalgebra

The operations of a filtered algebra or coalgebra `A` pass to the associated graded space `gr A`.

## Main definitions

* `Published5.IsFilteredAlgebra.grMul`: the product of `gr A`, a bilinear map.
* `Published5.IsFilteredCoalgebra.grComul`: the coproduct of `gr A`.
* `Published5.HasFilteredCounit.grCounit`: the counit of `gr A`.
-/

noncomputable section

open TensorProduct

universe u v

namespace Published5

variable {K : Type u} {A : Type v} [Field K]

namespace IsFilteredAlgebra

variable [Ring A] [Algebra K A] {F : VectorSpaceFiltration K A}

/-- The product, as a linear map on `A ⊗ A`, respects the filtrations. -/
theorem mul'_mem_step (hF : IsFilteredAlgebra F) (n : ℕ) (x : A ⊗[K] A)
    (hx : x ∈ step (tensorSquare F) n) : LinearMap.mul' K A x ∈ step F n := by
  rw [step_tensorSquare] at hx
  refine (iSup₂_le fun pq hpq => Submodule.map₂_le.2 fun a ha b hb => ?_ :
    Submodule.tensorAntidiagonal (step F) n ≤ (step F n).comap (LinearMap.mul' K A)) hx
  obtain rfl := hpq
  exact hF.mul_le _ _ (Submodule.mul_mem_mul ha hb)

theorem mul'_mem_nextStep (hF : IsFilteredAlgebra F) (n : ℕ) (x : A ⊗[K] A)
    (hx : x ∈ nextStep (tensorSquare F) n) : LinearMap.mul' K A x ∈ nextStep F n := by
  cases F with
  | decreasing F => exact hF.mul'_mem_step (n + 1) x hx
  | increasing F =>
    cases n with
    | zero =>
      obtain rfl : x = 0 := hx
      rw [map_zero]
      exact zero_mem _
    | succ n => exact hF.mul'_mem_step n x hx

/-- The **product of the associated graded algebra** of a filtered algebra `A`, as a bilinear map:
the class of `a` in degree `p` times the class of `b` in degree `q` is the class of `a * b` in
degree `p + q`.

See more: cdm-vassiliev-book p.477 ; cdm-vassiliev-book p.478 -/
def grMul (hF : IsFilteredAlgebra F) : F.AssocGraded →ₗ[K] F.AssocGraded →ₗ[K] F.AssocGraded :=
  TensorProduct.curry (gradedMap (tensorSquare F) F (LinearMap.mul' K A) hF.mul'_mem_step
    hF.mul'_mem_nextStep ∘ₗ gradedTensor F)

end IsFilteredAlgebra

variable [AddCommGroup A] [Module K A] [Coalgebra K A] {F : VectorSpaceFiltration K A}

namespace IsFilteredCoalgebra

/-- The coproduct respects the filtrations. -/
theorem comul_mem_step (hF : IsFilteredCoalgebra F) (n : ℕ) (a : A) (ha : a ∈ step F n) :
    Coalgebra.comul (R := K) a ∈ step (tensorSquare F) n := by
  rw [step_tensorSquare]
  exact hF.comul_mem n a ha

theorem comul_mem_nextStep (hF : IsFilteredCoalgebra F) (n : ℕ) (a : A) (ha : a ∈ nextStep F n) :
    Coalgebra.comul (R := K) a ∈ nextStep (tensorSquare F) n := by
  cases F with
  | decreasing F => exact hF.comul_mem (n + 1) a ha
  | increasing F =>
    cases n with
    | zero =>
      obtain rfl : a = 0 := ha
      rw [map_zero]
      exact zero_mem _
    | succ n => exact hF.comul_mem n a ha

/-- The **coproduct of the associated graded coalgebra** of a filtered coalgebra `A`: the class in
degree `n` of an element of `A` goes to the class in degree `n` of its coproduct, under the
identification of the associated graded space of `A ⊗ A` with the tensor square of the one of `A`.

See more: cdm-vassiliev-book p.477 ; cdm-vassiliev-book p.478 -/
def grComul (hF : IsFilteredCoalgebra F) : F.AssocGraded →ₗ[K] F.AssocGraded ⊗[K] F.AssocGraded :=
  (LinearEquiv.ofBijective (gradedTensor F) (gradedTensor_bijective F)).symm.toLinearMap ∘ₗ
    gradedMap F (tensorSquare F) (Coalgebra.comul (R := K)) hF.comul_mem_step hF.comul_mem_nextStep

end IsFilteredCoalgebra

/-- The counit of the coalgebra `A` respects the filtration `F`: it vanishes on what the factor of
index `0` divides out. That is `F 1` if the filtration decreases; if it increases, it is zero, and
every counit respects it. -/
def HasFilteredCounit (F : VectorSpaceFiltration K A) : Prop :=
  ∀ a ∈ nextStep F 0, Coalgebra.counit (R := K) a = 0

instance (F : IncreasingFiltration K A) : Fact (HasFilteredCounit (.increasing F)) :=
  ⟨fun a ha => by rw [(Submodule.mem_bot K).1 ha, map_zero]⟩

/-- The **counit of the associated graded coalgebra** of a filtered coalgebra: it takes the value of
the counit on the classes in degree `0`, and vanishes in all other degrees.

See more: cdm-vassiliev-book p.477 ; cdm-vassiliev-book p.478
Convention: for a decreasing filtration `F` the counit is asked to vanish on `F 1`; otherwise it has no value on the classes in degree `0`. -/
def HasFilteredCounit.grCounit (hF : HasFilteredCounit F) : F.AssocGraded →ₗ[K] K :=
  liftSymbol F
    (fun
      | 0 => Coalgebra.counit (R := K) ∘ₗ (step F 0).subtype
      | _ + 1 => 0)
    (fun
      | 0, a, ha => hF a ha
      | _ + 1, _, _ => rfl)

end Published5
