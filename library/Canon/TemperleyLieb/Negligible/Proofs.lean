/-
Proofs of the statements on the negligible morphisms of the Temperley–Lieb category at a root
of unity.
-/
import Canon.TemperleyLieb.Negligible.Statements
import Canon.Lemmas.TemperleyLieb.NegligibleGenerated

namespace TemperleyLiebB

open CategoryTheory

/-- Route: the steps of Goodman and Wenzl, with other tools in (2) and (3). The quantum integers are
the Chebyshev values, `[n + 1] = S_n (q + q⁻¹)` (`eval_S_eq_qInt`), which vanish exactly when `m`
divides `n + 1` (`QuantumInteger.eval_S_ne_zero_of_lt`, `QuantumInteger.eval_S_pred_eq_zero`). (1)
The Markov trace of the Jones–Wenzl element is computed by Wenzl's recursion and the Markov property
of the partial trace (`markovTrace_jonesWenzl`, from `ptrace_jonesWenzl` and `markovTrace_ptrace`).
(2) The negligible morphisms form a tensor ideal (`negligibleTensorIdeal`; closure under
juxtaposition on the right is the Markov property, on the left it is transported by the left-right
reflection), which contains `f_(m-1)` because `f_(m-1)` absorbs products and has trace zero
(`isNegligible_jonesWenzl`). Conversely, Wenzl's recursion resolves every identity, modulo a tensor
ideal containing `f_(m-1)`, into morphisms through the `f_j` with `j < m - 1`
(`id_mem_span_of_wenzl`); these are orthogonal for composition and have nonzero trace, so a
negligible morphism lies in the ideal (`TensorIdeal.mem_of_isNegligible`,
`TensorIdeal.mem_closure_sandwiches_of_isNegligible`). (3) A nonzero tensor ideal contains
`f_(m-1)`, by the non-degeneracy of the Gram form of the monic diagrams out of `m - 1` points
(`TensorIdeal.generatedBy_jonesWenzl_le`, from `det_gram_ne_zero`), and a tensor ideal with a
morphism that is not negligible contains the identity of the object `0`
(`TensorIdeal.eq_top_of_not_isNegligible`). The assembly is `negligible_at_root_of_unity`.
Departure: Goodman and Wenzl read (2) and (3) off path idempotents and their earlier theorem on the
structure of the Temperley–Lieb algebras at a root of unity, which are not used here. The sandwiches
have strands on both sides, with the left ones added first. -/
theorem negligible_eq_generatedBy_jonesWenzl_proved (m : ℕ) (hm : 2 ≤ m) (q : ℂˣ)
    (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) m) (δ : ℂ) (hδ : δ = (q : ℂ) + (q : ℂ)⁻¹) :
    (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → QuantumGroup.qInt q (j : ℤ) ≠ (0 : ℂ)) ∧
    markovTrace ℂ δ (m - 1) (jonesWenzl ℂ δ (m - 1)) = QuantumGroup.qInt q (m : ℤ) ∧
    QuantumGroup.qInt q (m : ℤ) = (0 : ℂ) ∧
    (∀ (a b : TLCat ℂ δ) (x : a ⟶ b),
      IsNegligible ℂ δ x ↔ x ∈ (TensorIdeal.generatedBy (jonesWenzl ℂ δ (m - 1))).hom a b) ∧
    (∀ (a b : TLCat ℂ δ) (x : a ⟶ b),
      IsNegligible ℂ δ x ↔
        x ∈ AddSubmonoid.closure (TensorIdeal.sandwiches (jonesWenzl ℂ δ (m - 1)) a b)) ∧
    (∀ I : TensorIdeal ℂ δ,
      I = ⊥ ∨ I = ⊤ ∨ I = TensorIdeal.generatedBy (jonesWenzl ℂ δ (m - 1))) ∧
    TensorIdeal.generatedBy (jonesWenzl ℂ δ (m - 1)) ≠ ⊥ ∧
    TensorIdeal.generatedBy (jonesWenzl ℂ δ (m - 1)) ≠ ⊤ := by
  subst hδ
  have h : (q : ℂ) * (q : ℂ)⁻¹ = 1 := mul_inv_cancel₀ q.ne_zero
  have hS : ∀ n : ℕ, (Polynomial.Chebyshev.S ℂ n).eval ((q : ℂ) + (q : ℂ)⁻¹) =
      QuantumGroup.qInt q ((n : ℤ) + 1) := fun n => by
    have h1 := eval_S_eq_qInt q n
    rwa [Units.val_inv_eq_inv_val] at h1
  have hm1 : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := negligible_at_root_of_unity h hq hm
    (negligibleTensorIdeal ℂ ((q : ℂ) + (q : ℂ)⁻¹)) fun a b x => mem_negligibleTensorIdeal x
  rw [hS, hm1] at h1 h2
  refine ⟨fun j hj1 hj2 => ?_, h1, h2, h3, h4, h5, h6, h7⟩
  have h8 := eval_S_ne_zero_of_lt_pred h hq hm (j - 1) (by omega)
  have hj : ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) := by omega
  rwa [hS, hj] at h8

/-- Route: the quotient is governed by the Jones–Wenzl elements `f_j`, `j ≤ m - 2`. The
quantum integers are the Chebyshev values, `[j + 1] = S_j (q + q⁻¹)` (`eval_S_eq_qInt`). At
`δ = 2 cos (π / m)` the Chebyshev values `Δ_j = S_j (δ)` are not zero for `j ≤ m - 2` and
`Δ_(m-1) = 0` (`ChebyshevValues.eval_S_complex_ne_zero`, `eval_S_two_mul_cos_pi_div_eq_zero`),
so `f_0, …, f_(m-1)` exist and are unique (`isJonesWenzlIdempotent_jonesWenzl`,
`IsInternalClasp.eq`) and `f_(m-1)` is negligible (`isNegligible_jonesWenzl`). The negligible
morphisms form the tensor ideal `negligibleTensorIdeal`. Wenzl's
recursion resolves every identity, modulo negligible morphisms, into a finite sum of morphisms
`u ≫ f_j ≫ v` with `j ≤ m - 2` (`exists_resolution_modulo_negligible`, from
`id_mem_span_of_wenzl` and the closure of the negligible morphisms under adding a strand). The
`f_j` are orthogonal for composition, `f_j ≫ x ≫ f_j` is a multiple of `f_j`, and `f_j` has
nonzero trace, so it is not negligible. Hence for the full functor from the Temperley–Lieb
category to the Karoubi envelope of its quotient, whose kernel is the negligible morphisms, the
images of the `f_j` split into a Hom-orthogonal family of nonzero objects with scalar
endomorphisms, and every object is a finite direct sum of them
(`schur_of_negligible_kernel`, from `CategoryTheory.Semisimple.schur_of_full`). Such a family
consists of the simple objects of a semisimple category
(`CategoryTheory.Semisimple.isSemisimple_of_forall_decomposition`), and the endomorphism ring
of the image of the object `n`, which is the quotient of the Temperley–Lieb algebra by its
negligible ideal, is a finite product of matrix rings
(`CategoryTheory.Semisimple.Decomposition.isSemisimpleRing_end`,
`isSemisimpleRing_quotient_negligibleIdeal`); this ideal is the two-sided ideal spanned by the
negligible elements (`span_setOf_isNegligible`). The assembly is
`semisimple_karoubi_quotient_negligible_and_exists_bicone`. -/
theorem semisimple_quotient_by_negligible_proved (m : ℕ) (hm : 2 ≤ m) (δ : ℂ)
    (hδ : δ = ((2 * Real.cos (Real.pi / m) : ℝ) : ℂ)) :
    (∃ I : TensorIdeal ℂ δ,
      ∀ (a b : TLCat ℂ δ) (x : a ⟶ b), x ∈ I.hom a b ↔ IsNegligible ℂ δ x) ∧
    (∀ q : ℂˣ, (q : ℂ) + (q : ℂ)⁻¹ = δ →
      ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → QuantumGroup.qInt q (j : ℤ) ≠ (0 : ℂ)) ∧
    (∀ j : ℕ, j ≤ m - 1 → ∃! f : TL ℂ δ j, IsJonesWenzlIdempotent f) ∧
    (∀ n : ℕ,
      (∀ x : TL ℂ δ n,
        x ∈ TwoSidedIdeal.span {y : TL ℂ δ n | IsNegligible ℂ δ (a := n) (b := n) y} ↔
          IsNegligible ℂ δ (a := n) (b := n) x) ∧
      IsSemisimpleRing (TL ℂ δ n ⧸
        (TwoSidedIdeal.span {y : TL ℂ δ n | IsNegligible ℂ δ (a := n) (b := n) y}).asIdeal)) ∧
    TensorCat.IsSemisimple (Idempotents.Karoubi (Quotient (negligibleRel ℂ δ))) ∧
    (∀ X : Idempotents.Karoubi (Quotient (negligibleRel ℂ δ)),
      ∃ (n : ℕ) (S : Fin n → Idempotents.Karoubi (Quotient (negligibleRel ℂ δ)))
        (b : Limits.Bicone S),
        (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) ∧
    (∀ j : ℕ, j ≤ m - 2 →
      Simple (((Idempotents.functorExtension₂ _ _).obj
        (Quotient.functor (negligibleRel ℂ δ))).obj (jwKaroubi ℂ δ j))) ∧
    (∀ i j : ℕ, i ≤ m - 2 → j ≤ m - 2 →
      Nonempty (((Idempotents.functorExtension₂ _ _).obj
          (Quotient.functor (negligibleRel ℂ δ))).obj (jwKaroubi ℂ δ i) ≅
        ((Idempotents.functorExtension₂ _ _).obj
          (Quotient.functor (negligibleRel ℂ δ))).obj (jwKaroubi ℂ δ j)) → i = j) ∧
    (∀ S : Idempotents.Karoubi (Quotient (negligibleRel ℂ δ)), Simple S →
      ∃ j : ℕ, j ≤ m - 2 ∧ Nonempty (S ≅ ((Idempotents.functorExtension₂ _ _).obj
        (Quotient.functor (negligibleRel ℂ δ))).obj (jwKaroubi ℂ δ j))) := by
  subst hδ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    semisimple_karoubi_quotient_negligible_and_exists_bicone ℂ _ (m - 1)
      (fun l hl => ChebyshevValues.eval_S_complex_ne_zero m l (by omega))
      (eval_S_two_mul_cos_pi_div_eq_zero m hm)
  refine ⟨⟨negligibleTensorIdeal ℂ _, fun a b x => mem_negligibleTensorIdeal x⟩,
    fun q hq j hj1 hj2 => ?_, fun j hj => ?_,
    fun n => ⟨mem_span_setOf_isNegligible_iff ℂ _ n, ?_⟩, h2, h6,
    fun j hj => h3 ⟨j, by omega⟩, fun i j hi hj h => ?_, fun S hS => ?_⟩
  · have h8 := ChebyshevValues.eval_S_complex_ne_zero m (j - 1) (by omega)
    have h9 := eval_S_eq_qInt q (j - 1)
    have hj : ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) := by omega
    rw [Units.val_inv_eq_inv_val, hq, hj] at h9
    rwa [← h9]
  · have hu : ∀ l : ℕ, l < j →
        IsUnit ((Polynomial.Chebyshev.S ℂ l).eval ((2 * Real.cos (Real.pi / m) : ℝ) : ℂ)) :=
      fun l hl => (ChebyshevValues.eval_S_complex_ne_zero m l (by omega)).isUnit
    exact ⟨_, isJonesWenzlIdempotent_jonesWenzl hu, fun f hf =>
      (((isInternalClasp_iff_isJonesWenzlIdempotent f).2 hf).eq
        ((isInternalClasp_iff_isJonesWenzlIdempotent _).2
          (isJonesWenzlIdempotent_jonesWenzl hu))).symm⟩
  · have h := h1 n
    rw [← span_setOf_isNegligible] at h
    exact h
  · exact congrArg Fin.val (h4 ⟨i, by omega⟩ ⟨j, by omega⟩ h)
  · obtain ⟨i, hi⟩ := h5 S hS
    exact ⟨i, by omega, hi⟩

end TemperleyLiebB
