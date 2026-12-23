/-
Tests for the subalgebra `AU̇` of `U̇`.
-/
import Canon.QuantumGroup.IdempotentedIntegralAlgebra
import Canon.Lemmas.QuantumGroup.Idempotented

/-!
# Tests for the subalgebra `AU̇` of `U̇`

The subalgebra is the direct sum of the weight spaces `AUdot.Hom`, it is stable under the Laurent
polynomials, it contains the idempotents and the generators, and in rank one it does not contain
half of an idempotent, so it is not all of `U̇`.
-/

namespace QuantumGroup.AUdot

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] [DecidableEq X]
  (α : I → X) (h : I → X →+ ℤ)

/-- An element of `U̇` lies in the subalgebra exactly when its component in each weight space
lies in `1_mu (AU̇) 1_lam`. -/
theorem mem_integralSubalgebra_iff (x : Udot.Total C α h) :
    x ∈ integralSubalgebra C α h ↔
      ∀ lam mu : X, ∃ y : Hom C α h lam mu, x (lam, mu) = y.1 := by
  classical
  let S : ∀ p : X × X, Submodule (LaurentPolynomial ℤ) (Udot.Hom C α h p.1 p.2) := fun p =>
    AUdotOver.homSubmodule C α h (RatFunc ℚ) Udot.indeterminate p.1 p.2
  have key : x ∈ integralSubalgebra C α h ↔ ∀ p, x p ∈ S p := by
    constructor
    · intro hx
      induction hx using NonUnitalSubring.closure_induction with
      | mem z hz =>
        obtain ⟨c, w, lam, mu, hw, rfl⟩ := hz
        intro p
        rw [DirectSum.smul_apply]
        refine (S p).smul_mem c ?_
        by_cases hp : (lam, mu) = p
        · subst hp
          have e := DirectSum.of_eq_same (β := fun p : X × X => Udot.Hom C α h p.1 p.2) (lam, mu)
            ((divWord C α h w lam mu hw).1 : Udot.Hom C α h lam mu)
          have hv : (divWord C α h w lam mu hw).1 ∈
              AUdotOver.homSubmodule C α h (RatFunc ℚ) Udot.indeterminate lam mu :=
            (divWord C α h w lam mu hw).2
          exact e.symm ▸ hv
        · have e := DirectSum.of_eq_of_ne (β := fun p : X × X => Udot.Hom C α h p.1 p.2) (lam, mu) p
            ((divWord C α h w lam mu hw).1 : Udot.Hom C α h lam mu) (Ne.symm hp)
          exact e.symm ▸ (S p).zero_mem
      | zero => exact fun p => (S p).zero_mem
      | add a b _ _ ha hb => exact fun p => (S p).add_mem (ha p) (hb p)
      | neg a _ ha => exact fun p => (S p).neg_mem (ha p)
      | mul a b _ _ ha hb =>
        intro p
        rw [← DirectSum.sum_support_of a, ← DirectSum.sum_support_of b, Finset.sum_mul,
          DFinsupp.finsetSum_apply]
        refine (S p).sum_mem fun u _ => ?_
        rw [Finset.mul_sum, DFinsupp.finsetSum_apply]
        refine (S p).sum_mem fun v _ => ?_
        obtain ⟨mu, nu⟩ := u
        obtain ⟨lam, mu'⟩ := v
        by_cases hmu : mu' = mu
        · subst hmu
          have e := HomSum.mul_of_of_same (RatFunc ℚ) (Udot.comp C α h) lam mu' nu
            (a (mu', nu)) (b (lam, mu'))
          rw [show DirectSum.of (fun p : X × X => Udot.Hom C α h p.1 p.2) (mu', nu) (a (mu', nu)) *
            DirectSum.of (fun p : X × X => Udot.Hom C α h p.1 p.2) (lam, mu') (b (lam, mu')) = _ from e]
          by_cases hp : (lam, nu) = p
          · subst hp
            rw [DirectSum.of_eq_same]
            exact AUdotOver.comp_mem C α h (RatFunc ℚ) Udot.indeterminate lam mu' nu
              (ha (mu', nu)) (hb (lam, mu'))
          · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hp)]
            exact (S p).zero_mem
        · have e := HomSum.mul_of_of_ne (RatFunc ℚ) (Udot.comp C α h) lam mu mu' nu hmu
            (a (mu, nu)) (b (lam, mu'))
          rw [show DirectSum.of (fun p : X × X => Udot.Hom C α h p.1 p.2) (mu, nu) (a (mu, nu)) *
            DirectSum.of (fun p : X × X => Udot.Hom C α h p.1 p.2) (lam, mu') (b (lam, mu')) = _ from e]
          exact (S p).zero_mem
    · intro hx
      rw [← DirectSum.sum_support_of x]
      refine sum_mem fun p _ => ?_
      suffices H : ∀ (z : Udot.Hom C α h p.1 p.2) (hz : z ∈ S p) (c : LaurentPolynomial ℤ),
          c • DirectSum.of (fun p : X × X => Udot.Hom C α h p.1 p.2) p z ∈
            integralSubalgebra C α h by
        simpa using H _ (hx p) 1
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨w, hw, rfl⟩ := hz
        exact fun c => NonUnitalSubring.subset_closure ⟨c, w, p.1, p.2, hw, rfl⟩
      | zero => intro c; simp
      | add a b _ _ ha hb => intro c; rw [map_add, smul_add]; exact add_mem (ha c) (hb c)
      | smul d a _ ha =>
        intro c
        rw [← DirectSum.lof_eq_of (LaurentPolynomial ℤ), map_smul, smul_smul,
          DirectSum.lof_eq_of]
        exact ha (c * d)
  rw [key]
  exact ⟨fun hx lam mu => ⟨⟨_, hx (lam, mu)⟩, rfl⟩,
    fun hx p => by obtain ⟨y, hy⟩ := hx p.1 p.2; exact hy ▸ y.2⟩

/-- The subalgebra is stable under multiplication by Laurent polynomials. -/
theorem smul_mem_integralSubalgebra (c : LaurentPolynomial ℤ) {x : Udot.Total C α h}
    (hx : x ∈ integralSubalgebra C α h) : c • x ∈ integralSubalgebra C α h := by
  rw [mem_integralSubalgebra_iff] at hx ⊢
  intro lam mu
  obtain ⟨y, hy⟩ := hx lam mu
  exact ⟨c • y, (congrArg (c • ·) hy :)⟩

/-- Every product of divided powers, the idempotents among them, lies in the subalgebra. -/
theorem divWord_mem_integralSubalgebra (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + Udot.wtDiv α w = mu) :
    DirectSum.of (fun p : X × X => Udot.Hom C α h p.1 p.2) (lam, mu)
      (divWord C α h w lam mu hw).1 ∈ integralSubalgebra C α h :=
  NonUnitalSubring.subset_closure ⟨1, w, lam, mu, hw, (one_smul _ _).symm⟩

/-- In rank one `E 1_0` lies in the subalgebra and half of `1_1` does not. -/
theorem sl2_integralSubalgebra (C : CartanDatum (Fin 1))
    (hw : (0 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 1)] = 2) :
    DirectSum.of (fun p : ℤ × ℤ => Udot.Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        p.1 p.2) (0, 2) (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          [((1 : ℤˣ), (0 : Fin 1), 1)] 0 2 hw).1 ∈
      integralSubalgebra C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) ∧
    DirectSum.of (fun p : ℤ × ℤ => Udot.Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        p.1 p.2) (1, 1) ((2 : RatFunc ℚ)⁻¹ •
          (one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1).1) ∉
      integralSubalgebra C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) := by
  refine ⟨divWord_mem_integralSubalgebra C _ _ _ 0 2 hw, fun hx => ?_⟩
  obtain ⟨y, hy⟩ := (mem_integralSubalgebra_iff C _ _ _).1 hx 1 1
  replace hy := (DirectSum.of_eq_same (β := fun p : ℤ × ℤ =>
    Udot.Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) p.1 p.2) (1, 1) _).symm.trans hy
  obtain ⟨f, hf⟩ := (AUdotOver.sl2_smul_one_mem_iff (RatFunc ℚ) Udot.indeterminate C _).1
    ⟨y, hy.symm⟩
  exact UdotOver.ratFunc_laurentEval_ne_half f hf

end QuantumGroup.AUdot
