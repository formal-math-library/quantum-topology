import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Moves.Basic

/-!
# Bigons and stabilisation of circle contractions

Two crossings of opposite signs that follow one another on both circles cancel; a new upper and a
new lower circle that meet once and nothing else multiply the contraction by the dimension.
-/

open Module Coalgebra Function

namespace Canon.Kuperberg

noncomputable section

open InvolutoryHopf

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  [IsInvolutoryHopf k H] {ι : Type*} [Fintype ι] (b : Basis ι k H) {g g' n n₁ : ℕ}

/-- The tensor of a bigon is the pair of units, whichever crossing is positive and in whichever
order the lower circle meets them. -/
theorem sum_bigon (φ : H →ₗ[k] k) (ψ : DualHopf k H →ₗ[k] k) (σ swap : Bool) :
    ∑ a : ι, ∑ c : ι, φ (signedElement k H σ (b a) * signedElement k H (!σ) (b c)) *
        ψ (bif swap then DualHopf.toDual.symm (b.coord c) * DualHopf.toDual.symm (b.coord a)
          else DualHopf.toDual.symm (b.coord a) * DualHopf.toDual.symm (b.coord c)) =
      φ 1 * ψ 1 := by
  obtain ⟨z, hz⟩ : ∃ z : H, ∀ ξ, ψ ξ = DualHopf.toDual ξ z :=
    ⟨(Module.evalEquiv k H).symm (ψ ∘ₗ DualHopf.toDual.symm.toLinearMap), fun ξ => by
      rw [Module.apply_evalEquiv_symm_apply]
      simp⟩
  have hexp : ∀ (T T' : H →ₗ[k] H) (x y : H), φ (T x * T' y) =
      ∑ a, ∑ c, φ (T (b a) * T' (b c)) * (b.coord a x * b.coord c y) := fun T T' x y => by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y, map_sum, map_sum, Finset.sum_mul_sum]
    simp only [map_sum, map_smul, smul_mul_smul_comm, smul_eq_mul, Basis.coord_apply]
    exact Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun c => mul_comm _ _
  have hconv : ∑ i ∈ (ℛ k z).index, φ (signedElement k H σ
      (bif swap then (ℛ k z).right i else (ℛ k z).left i) * signedElement k H (!σ)
      (bif swap then (ℛ k z).left i else (ℛ k z).right i)) = counit (R := k) z • φ 1 := by
    rw [← map_sum, ← map_smul]
    congr 1
    have h₁ := HopfAlgebra.sum_mul_antipode_eq_smul (R := k) (ℛ k z)
    have h₂ := HopfAlgebra.sum_antipode_mul_eq_smul (R := k) (ℛ k z)
    cases σ <;> cases swap <;>
      simp only [signedElement, Bool.not_true, Bool.not_false, cond_true, cond_false,
        LinearMap.id_apply]
    · exact h₂
    · have h := congrArg (HopfAlgebra.antipode k) h₂
      simpa [map_sum, HopfAlgebra.antipode_mul_antidistrib, IsInvolutoryHopf.antipode_antipode,
        HopfAlgebra.antipode_one] using h
    · exact h₁
    · have h := congrArg (HopfAlgebra.antipode k) h₁
      simpa [map_sum, HopfAlgebra.antipode_mul_antidistrib, IsInvolutoryHopf.antipode_antipode,
        HopfAlgebra.antipode_one] using h
  rw [hz 1, DualHopf.toDual_one, mul_comm, ← smul_eq_mul, ← hconv]
  conv_rhs =>
    rw [Finset.sum_congr rfl fun i _ => hexp _ _ _ _, Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun a => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun c => ?_
  rw [← Finset.mul_sum, hz]
  congr 1
  cases swap <;>
    simp [DualHopf.toDual_mul _ _ (ℛ k z).eq, mul_comm]

/-- Two crossings of opposite signs that follow one another on both circles can be deleted. -/
theorem circleContraction_bigon {upper : Fin g → List (Fin n)} {lower : Fin g' → List (Fin n)}
    {s : Fin n → Bool} {upper₁ : Fin g → List (Fin n₁)} {lower₁ : Fin g' → List (Fin n₁)}
    {s₁ : Fin n₁ → Bool} (old : Fin n → Fin n₁) (p q : Fin n₁)
    (hbij : Bijective (Sum.elim old ![p, q])) (i : Fin g) (j : Fin g') {u v u' v' : List (Fin n)}
    (hi : upper i = u ++ v) (hj : lower j = u' ++ v')
    (hupper_i : upper₁ i = u.map old ++ ([p, q] ++ v.map old))
    (hlower_j : lower₁ j = u'.map old ++ ([p, q] ++ v'.map old) ∨
      lower₁ j = u'.map old ++ ([q, p] ++ v'.map old))
    (hupper : ∀ i₁, i₁ ≠ i → upper₁ i₁ = (upper i₁).map old)
    (hlower : ∀ j₁, j₁ ≠ j → lower₁ j₁ = (lower j₁).map old)
    (hs_old : ∀ r, s₁ (old r) = s r) (hs : s₁ q = !s₁ p) :
    circleContraction k H b upper₁ lower₁ s₁ = circleContraction k H b upper lower s := by
  classical
  obtain ⟨swap, hswap⟩ : ∃ swap : Bool,
      lower₁ j = u'.map old ++ ((bif swap then [q, p] else [p, q]) ++ v'.map old) :=
    hlower_j.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  let E := Equiv.ofBijective _ hbij
  let D : ι → DualHopf k H := fun a => DualHopf.toDual.symm (b.coord a)
  rw [circleContraction, circleContraction, ← (E.arrowCongr (Equiv.refl ι)).sum_comp,
    ← (Equiv.sumArrowEquivProdArrow _ _ ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun f => ?_
  let A := fun l : List (Fin n) => (l.map fun r => signedElement k H (s r) (b (f r))).prod
  let B := fun l : List (Fin n) => (l.map fun r => D (f r)).prod
  let c₁ := ∏ i₁ ∈ ({i}ᶜ : Finset (Fin g)), regularTrace k H (A (upper i₁))
  let c₂ := ∏ j₁ ∈ ({j}ᶜ : Finset (Fin g')), regularTrace k (DualHopf k H) (B (lower j₁))
  let φ : H →ₗ[k] k :=
    regularTrace k H ∘ₗ LinearMap.mulLeft k (A u) ∘ₗ LinearMap.mulRight k (A v)
  let ψ : DualHopf k H →ₗ[k] k :=
    regularTrace k (DualHopf k H) ∘ₗ LinearMap.mulLeft k (B u') ∘ₗ LinearMap.mulRight k (B v')
  have hval : ∀ h : Fin 2 → ι,
      (∏ i₁, regularTrace k H ((upper₁ i₁).map fun r => signedElement k H (s₁ r)
        (b (E.arrowCongr (Equiv.refl ι)
          ((Equiv.sumArrowEquivProdArrow _ _ ι).symm (f, h)) r))).prod) *
        ∏ j₁, regularTrace k (DualHopf k H) ((lower₁ j₁).map fun r => DualHopf.toDual.symm
          (b.coord (E.arrowCongr (Equiv.refl ι)
            ((Equiv.sumArrowEquivProdArrow _ _ ι).symm (f, h)) r))).prod =
      c₁ * c₂ * (φ (signedElement k H (s₁ p) (b (h 0)) * signedElement k H (!s₁ p) (b (h 1))) *
        ψ (bif swap then D (h 1) * D (h 0) else D (h 0) * D (h 1))) := fun h => by
    set f₁ := E.arrowCongr (Equiv.refl ι) ((Equiv.sumArrowEquivProdArrow _ _ ι).symm (f, h))
    have hf : ∀ r, f₁ (old r) = f r := fun r => by
      simp [f₁, show old r = E (Sum.inl r) from rfl, Equiv.arrowCongr]
    have hp : f₁ p = h 0 := by
      simp [f₁, show p = E (Sum.inr 0) from rfl, Equiv.arrowCongr]
    have hq : f₁ q = h 1 := by
      simp [f₁, show q = E (Sum.inr 1) from rfl, Equiv.arrowCongr]
    rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl j, hupper_i, hswap]
    have h₁ : ∀ i₁ ∈ ({i}ᶜ : Finset (Fin g)), regularTrace k H
        ((upper₁ i₁).map fun r => signedElement k H (s₁ r) (b (f₁ r))).prod =
          regularTrace k H (A (upper i₁)) := fun i₁ hi₁ => by
      rw [hupper i₁ (by simpa using hi₁)]
      simp [A, Function.comp_def, hf, hs_old]
    have h₂ : ∀ j₁ ∈ ({j}ᶜ : Finset (Fin g')), regularTrace k (DualHopf k H)
        ((lower₁ j₁).map fun r => DualHopf.toDual.symm (b.coord (f₁ r))).prod =
          regularTrace k (DualHopf k H) (B (lower j₁)) := fun j₁ hj₁ => by
      rw [hlower j₁ (by simpa using hj₁)]
      simp [B, D, Function.comp_def, hf]
    rw [Finset.prod_congr rfl h₁, Finset.prod_congr rfl h₂]
    cases swap <;>
      simp [c₁, c₂, φ, ψ, A, B, D, Function.comp_def, hf, hp, hq, hs, hs_old, mul_assoc] <;>
      ring
  simp only [hval, ← Finset.mul_sum]
  rw [← (piFinTwoEquiv fun _ => ι).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, D]
  rw [sum_bigon, Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl j, hi, hj]
  simp [c₁, c₂, φ, ψ, A, B, D]
  ring

variable [NeZero (finrank k H : k)]

/-- An upper and a lower circle that cross once and meet nothing else multiply the contraction by
the dimension, whatever the sign of their crossing. -/
theorem circleContraction_stab (upper : Fin g → List (Fin n)) (lower : Fin g' → List (Fin n))
    (s : Fin n → Bool) (σ : Bool) :
    circleContraction k H b (Fin.cons [Fin.last n] fun i => (upper i).map Fin.castSucc)
        (Fin.cons [Fin.last n] fun j => (lower j).map Fin.castSucc) (Fin.snoc s σ) =
      (finrank k H : k) * circleContraction k H b upper lower s := by
  classical
  have hΛ : ∑ a, regularTrace k H (signedElement k H σ (b a)) *
      regularTrace k (DualHopf k H) (DualHopf.toDual.symm (b.coord a)) = (finrank k H : k) := by
    have hT : regularTrace k H (signedElement k H σ (characterIntegral k H)) =
        (finrank k H : k) := by
      cases σ <;> simp [signedElement, regularTrace_antipode, regularTrace_characterIntegral,
        -apply_characterIntegral]
    rw [← hT]
    conv_rhs => rw [← b.sum_repr (characterIntegral k H), map_sum, map_sum]
    simp [regularTrace_dualHopf, mul_comm, -apply_characterIntegral]
  rw [circleContraction, circleContraction, ← (Fin.snocEquiv fun _ => ι).sum_comp,
    Fintype.sum_prod_type, ← hΛ, Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun f => ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil, List.prod_singleton, Fin.snocEquiv_apply, Fin.snoc_castSucc,
    Fin.snoc_last]
  ring

end

end Canon.Kuperberg
