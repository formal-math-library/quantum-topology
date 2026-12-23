/-
Proof of the fusion rules of SU(2) at level `k` for the semisimple quotient of the
Temperley–Lieb category.
-/
import Canon.TemperleyLieb.Fusion.Statements
import Canon.Lemmas.TemperleyLieb.FusionFunctor
import Canon.Lemmas.TemperleyLieb.NegligibleGenerated
import Canon.Lemmas.TemperleyLieb.VerlindeCorrespondence

namespace TemperleyLiebB

open CategoryTheory MonoidalCategory

/-- **The fusion rules of `SU(2)` at level `k`** for the semisimple quotient of the Temperley–Lieb
category.

Route: the source gives the example without proof. The loop value is `2 cos (π / m)` with
`m = k + 2`, where the Chebyshev values
`Δ 0, …, Δ k` are not zero and `Δ (k + 1)` vanishes
(`ChebyshevValues.eval_S_complex_ne_zero`, `eval_S_two_mul_cos_pi_div_eq_zero`).
Semisimplicity and the simple objects: Wenzl's recursion resolves every identity, modulo the
negligible morphisms, into morphisms through the Jones–Wenzl idempotents `f_0, …, f_k`, which
are orthogonal for composition, absorb endomorphisms up to scalars and have nonzero trace
(`karoubiQuotient_schur`, `semisimple_karoubiQuotient`), while `f_(k + 1)` is negligible
(`isZero_functor_obj_jwKaroubi`). Fusion rules: Wenzl's recursion splits `f_(t + 1) ⊗ f_1` into
`f_(t + 2)` and a summand isomorphic to the idempotent of index `t` by a cup and a cap
(`exists_biproduct_karoubiTensor_strand`), juxtaposition with a fixed object is an additive
functor on the quotient (`fusionLeft`, `fusionRight`) and is associative for one strand
(`karoubiTensor_karoubiTensor_strand`), so the multiplicities of the idempotent of index `c`
in `f_a ⊗ f_b` satisfy the recursion in `b` of the truncated Clebsch–Gordan rule
(`CategoryTheory.Semisimple.finrank_hom_of_pieri`); the assembly is `fusion_rules_of_schur`.
The spaces of morphisms from `f_c` are finite-dimensional
(`CategoryTheory.Semisimple.Decomposition.finite_hom`), so that the dimension as a cardinal is
this finite rank (`Module.finrank_eq_rank`).
The correspondence with the Verlinde category (`exists_functor_verlindeCat`): there the images
`V_0, …, V_k` of the Weyl modules are such a family too, of which every object is a finite direct
sum (`QuantumSl2.VerlindeCat.nonempty_decomposition_weylSeq`), so that matrices of components in
chosen decompositions give a full and faithful linear functor with `f_a ↦ V_a`
(`CategoryTheory.Semisimple.exists_fullyFaithful_of_families`); the rule
`V_1 ⊗ V_(n + 1) ≅ V_(n + 2) ⊕ V_n` with `V_(k + 1) = 0` gives the `V_a` the same fusion rules
by the same recursion (`QuantumSl2.VerlindeCat.finrank_hom_weylSeq_tensor`), an object of the
Verlinde category is determined up to isomorphism by its multiplicities
(`CategoryTheory.Semisimple.nonempty_map_iso_of_finrank_hom_eq`), and the tensor products are
additive in each variable (`CategoryTheory.Semisimple.Decomposition.nonempty_iso_tensor`).
Departure: the direct sum is a bilimit bicone with vertex isomorphic to `f_a ⊗ f_b`; the
correspondence of `f_a` with `V_a` is a full and faithful linear functor that respects the tensor
products of objects up to isomorphism, and no compatibility with the associativity constraints
is claimed. -/
theorem su2_level_k_fusion_rules_proved (k : ℕ) (hk : 1 ≤ k) (δ : ℂ)
    (hδ : δ = ((2 * Real.cos (Real.pi / ((k : ℝ) + 2)) : ℝ) : ℂ)) :
    TensorCat.IsSemisimple (Quotient (karoubiNegligibleRel ℂ δ)) ∧
    (∀ c : ℕ, c ≤ k →
      Simple ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c))) ∧
    (∀ c d : ℕ, c ≤ k → d ≤ k →
      Nonempty ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c) ≅
        (Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ d)) → c = d) ∧
    (∀ S : Quotient (karoubiNegligibleRel ℂ δ), Simple S →
      ∃ c : ℕ, c ≤ k ∧
        Nonempty (S ≅ (Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c))) ∧
    (∀ s : ℂˣ, (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((k : ℂ) + 2)) →
      ∃ (F : Quotient (karoubiNegligibleRel ℂ δ) ⥤ QuantumSl2.VerlindeCat s) (_ : F.Additive),
        F.Linear ℂ ∧ F.Full ∧ F.Faithful ∧
        (∀ a : ℕ, a ≤ k →
          ∃ h : ∀ j : ℕ, 1 ≤ j → j ≤ a → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0,
            Nonempty
              (F.obj ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ a)) ≅
                QuantumSl2.VerlindeCat.weyl s a h)) ∧
        ∀ P P' : Idempotents.Karoubi (TLCat ℂ δ),
          Nonempty (F.obj ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (karoubiTensor P P')) ≅
            F.obj ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj P) ⊗
              F.obj ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj P'))) ∧
    ∀ a b : ℕ, a ≤ k → b ≤ k →
      (∃ B : Limits.Bicone
          (fun c : {c : ℕ // |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
              (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (k : ℤ) - (a : ℤ) - (b : ℤ)) ∧
              (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2]} =>
            (Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c.1)),
        Nonempty B.IsBilimit ∧
          Nonempty ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj
            (karoubiTensor (jwKaroubi ℂ δ a) (jwKaroubi ℂ δ b)) ≅ B.pt)) ∧
      ∀ c : ℕ, c ≤ k →
        Module.rank ℂ
          ((Quotient.functor (karoubiNegligibleRel ℂ δ)).obj (jwKaroubi ℂ δ c) ⟶
            (Quotient.functor (karoubiNegligibleRel ℂ δ)).obj
              (karoubiTensor (jwKaroubi ℂ δ a) (jwKaroubi ℂ δ b))) =
          if |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
              (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (k : ℤ) - (a : ℤ) - (b : ℤ)) ∧
              (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2] then 1 else 0 := by
  have hcast : (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast] at hδ
  subst hδ
  have hΔ : ∀ l : ℕ, l < k + 1 → (Polynomial.Chebyshev.S ℂ l).eval
      ((2 * Real.cos (Real.pi / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := fun l hl =>
    ChebyshevValues.eval_S_complex_ne_zero (k + 2) l (by omega)
  have hs : (Polynomial.Chebyshev.S ℂ ((k + 1 : ℕ) : ℤ)).eval
      ((2 * Real.cos (Real.pi / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) = 0 :=
    eval_S_two_mul_cos_pi_div_eq_zero (k + 2) (by omega)
  obtain ⟨h1, h2, h3, h4⟩ := semisimple_karoubiQuotient ℂ _ (k + 1) hΔ hs
  obtain ⟨o, hsc, h0, hdec⟩ := karoubiQuotient_schur ℂ _ (k + 1) hΔ hs
  have hzero := isZero_functor_obj_jwKaroubi ℂ _ (k + 1) hΔ hs
  refine ⟨h1, fun c hc => h2 ⟨c, by omega⟩, fun c d hc hd h => ?_, fun S hS => ?_,
    fun s hsq => exists_functor_verlindeCat k hk s hsq, fun a b ha hb => ?_⟩
  · exact congrArg Fin.val (h3 ⟨c, by omega⟩ ⟨d, by omega⟩ h)
  · obtain ⟨i, hi⟩ := h4 S hS
    exact ⟨i, by omega, hi⟩
  · obtain ⟨hB, hrank⟩ := fusion_rules_of_schur k hk hΔ o hsc h0 hdec hzero a b ha hb
    refine ⟨hB, fun c hc => ?_⟩
    have : Module.Finite ℂ
        ((Quotient.functor (karoubiNegligibleRel ℂ _)).obj (jwKaroubi ℂ _ c) ⟶
          (Quotient.functor (karoubiNegligibleRel ℂ _)).obj
            (karoubiTensor (jwKaroubi ℂ _ a) (jwKaroubi ℂ _ b))) :=
      (hdec _).some.finite_hom o hsc h0 ⟨c, by omega⟩
    rw [← Module.finrank_eq_rank, hrank c hc]
    split_ifs <;> simp

end TemperleyLiebB
