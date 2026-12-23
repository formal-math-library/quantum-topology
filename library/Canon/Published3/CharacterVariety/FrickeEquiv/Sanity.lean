import Canon.Published3.CharacterVariety.FrickeEquiv
import Canon.Published3.CharacterVariety.FrickePolynomial
import Canon.Published3.CharacterVariety.SkeinCharRing
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the trace coordinates of the free group of rank two

At a representation in `SL₂` the isomorphisms evaluate a polynomial at three traces. In the skein
algebra the class of `a b⁻¹` is `t₁ t₃ - t₂` and that of the commutator is the Fricke polynomial;
the class of `a b` is no polynomial in those of `a` and `b`. Every triple of complex numbers
consists of the traces of `a`, `b` and `a b` in some representation, so the polynomial that the
second isomorphism attaches to a word is the only one that gives its trace in all representations.
It is computed for two words of Le and Tran.
-/

namespace Published3.GroupSkein.FrickeSanity

open CharacterVariety MvPolynomial Matrix

section Skein

variable (R : Type*) [CommRing R]

/-- Property. At a representation of the free group in `SL₂(B)` the image of a polynomial has the
value of the polynomial at the traces of `a`, `a b` and `b`. -/
theorem traceHom_frickeEquiv {B : Type*} [CommRing B] [Algebra R B]
    (ρ : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) B) (p : MvPolynomial (Fin 3) R) :
    GroupSkeinAlgebra.traceHom (R := R) ρ (frickeEquiv R p)
      = aeval ![(ρ (FreeGroup.of 0)).1.trace, (ρ (FreeGroup.of 0 * FreeGroup.of 1)).1.trace,
          (ρ (FreeGroup.of 1)).1.trace] p := by
  have h : (GroupSkeinAlgebra.traceHom (R := R) ρ).comp (frickeEquiv R).toAlgHom
      = aeval ![(ρ (FreeGroup.of 0)).1.trace, (ρ (FreeGroup.of 0 * FreeGroup.of 1)).1.trace,
          (ρ (FreeGroup.of 1)).1.trace] := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp [frickeEquiv, GroupSkeinAlgebra.traceHom_of]
  exact DFunLike.congr_fun h p

variable {R} in
/-- The class of a commutator in the skein algebra of a group. -/
private theorem class_commutator {G : Type*} [Group G] (a b : G) :
    GroupSkeinAlgebra.of R (a * b * a⁻¹ * b⁻¹) = GroupSkeinAlgebra.of R a ^ 2
      + GroupSkeinAlgebra.of R b ^ 2 + GroupSkeinAlgebra.of R (a * b) ^ 2 - 2
      - GroupSkeinAlgebra.of R a * GroupSkeinAlgebra.of R b * GroupSkeinAlgebra.of R (a * b) := by
  have e1 := GroupSkeinAlgebra.of_mul_of (R := R) (a * b * a⁻¹) b
  have e2 := GroupSkeinAlgebra.of_mul_of (R := R) (a * b) (a⁻¹ * b)
  have e3 := GroupSkeinAlgebra.of_mul_of (R := R) b a
  have e4 := GroupSkeinAlgebra.of_mul_of (R := R) a a
  rw [GroupSkeinAlgebra.of_conj, show a * b * a⁻¹ * b = a * b * (a⁻¹ * b) by group] at e1
  rw [show a * b * (a⁻¹ * b)⁻¹ = a * a by group] at e2
  rw [GroupSkeinAlgebra.of_mul_comm b a, GroupSkeinAlgebra.of_mul_comm b a⁻¹] at e3
  rw [mul_inv_cancel, GroupSkeinAlgebra.of_one] at e4
  linear_combination -e1 + e2 - e4 + GroupSkeinAlgebra.of R (a * b) * e3

/-- The images of the three variables. -/
private theorem frickeEquiv_X : frickeEquiv R (X 0) = GroupSkeinAlgebra.of R (FreeGroup.of 0) ∧
    frickeEquiv R (X 1) = GroupSkeinAlgebra.of R (FreeGroup.of 0 * FreeGroup.of 1) ∧
    frickeEquiv R (X 2) = GroupSkeinAlgebra.of R (FreeGroup.of 1) := by
  simp [frickeEquiv]

/-- Value. The class of `a b⁻¹` corresponds to the polynomial `t₁ t₃ - t₂`. -/
theorem frickeEquiv_symm_mul_inv :
    (frickeEquiv R).symm (GroupSkeinAlgebra.of R (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹))
      = X 0 * X 2 - X 1 := by
  obtain ⟨h0, h1, h2⟩ := frickeEquiv_X R
  rw [AlgEquiv.symm_apply_eq, map_sub, map_mul, h0, h1, h2, GroupSkeinAlgebra.of_mul_of]
  ring

/-- Value. The class of the commutator `a b a⁻¹ b⁻¹` corresponds to the Fricke polynomial, which is
symmetric in its variables. -/
theorem frickeEquiv_symm_commutator :
    (frickeEquiv R).symm (GroupSkeinAlgebra.of R
        (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹))
      = frickePolynomial R := by
  obtain ⟨h0, h1, h2⟩ := frickeEquiv_X R
  rw [AlgEquiv.symm_apply_eq]
  simp only [frickePolynomial, map_sub, map_add, map_mul, map_pow, map_ofNat, h0, h1, h2]
  rw [class_commutator]
  ring

/-- Non-example. The classes of `a` and `b` alone do not generate the skein algebra: that of `a b`
is no polynomial in them. -/
theorem class_mul_notMem_adjoin [Nontrivial R] :
    GroupSkeinAlgebra.of R (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) ∉
      Algebra.adjoin R {GroupSkeinAlgebra.of R (FreeGroup.of (0 : Fin 2)),
        GroupSkeinAlgebra.of R (FreeGroup.of 1)} := by
  intro h
  obtain ⟨h0, h1, h2⟩ := frickeEquiv_X R
  let f : ℤ → GroupSkeinAlgebra R (FreeGroup (Fin 2)) →ₐ[R] R := fun n =>
    (aeval ![0, (n : R), 0]).comp (frickeEquiv R).symm.toAlgHom
  have hf : Algebra.adjoin R {GroupSkeinAlgebra.of R (FreeGroup.of (0 : Fin 2)),
      GroupSkeinAlgebra.of R (FreeGroup.of 1)} ≤ AlgHom.equalizer (f 0) (f 1) := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl)
    · simp [f, ← h0]
    · simp [f, ← h2]
  have := hf h
  simp [f, ← h1] at this

/-- Property. Over a domain the skein algebra of the free group is a domain. -/
theorem isDomain [IsDomain R] : IsDomain (GroupSkeinAlgebra R (FreeGroup (Fin 2))) :=
  (frickeEquiv R).symm.toMulEquiv.isDomain (MvPolynomial (Fin 3) R)

/-- Property. The isomorphism of the lemmas on skein algebras of groups, over a domain, is the
inverse of this one with the last two variables exchanged. -/
theorem frickeEquiv_eq_lemma [IsDomain R] :
    frickeEquiv R = (renameEquiv R (Equiv.swap (1 : Fin 3) 2)).trans
      (GroupSkeinAlgebra.frickeEquiv R).symm := by
  obtain ⟨h0, h1, h2⟩ := frickeEquiv_X R
  have s0 := (AlgEquiv.symm_apply_eq _).2 (GroupSkeinAlgebra.frickeEquiv_of_zero R).symm
  have s1 := (AlgEquiv.symm_apply_eq _).2 (GroupSkeinAlgebra.frickeEquiv_of_one R).symm
  have s2 := (AlgEquiv.symm_apply_eq _).2 (GroupSkeinAlgebra.frickeEquiv_of_mul R).symm
  refine AlgEquiv.coe_toAlgHom_injective (algHom_ext fun i => ?_)
  fin_cases i
  · simp [h0, s0, Equiv.swap_apply_of_ne_of_ne]
  · simp [h1, s2]
  · simp [h2, s1]

end Skein

section CharRing

variable (k : Type*) [Field k] [CharZero k]

/-- Property. The isomorphism is that of the skein algebra followed by the isomorphism of the skein
algebra with the universal character ring; the two sources exchange the last two variables. -/
theorem frickeVogtEquiv_eq : frickeVogtEquiv k = ((renameEquiv k (Equiv.swap (1 : Fin 3) 2)).trans
    (frickeEquiv k)).trans (equivCharRing k (FreeGroup (Fin 2))) := by
  refine AlgEquiv.coe_toAlgHom_injective (algHom_ext fun i => ?_)
  obtain ⟨h0, h1, h2⟩ := frickeEquiv_X k
  fin_cases i
  · simp [frickeVogtEquiv, h0, Equiv.swap_apply_of_ne_of_ne, equivCharRing, toCharRing,
      GroupSkeinAlgebra.lift_of]
  · simp [frickeVogtEquiv, h2, equivCharRing, toCharRing, GroupSkeinAlgebra.lift_of]
  · simp [frickeVogtEquiv, h1, equivCharRing, toCharRing, GroupSkeinAlgebra.lift_of]

variable {k}

/-- Property. At the point of the universal representation ring given by a representation in
`SL₂(B)` the image of a polynomial has the value of the polynomial at the traces of `a`, `b` and
`a b`. -/
theorem liftHom_frickeVogtEquiv {B : Type*} [CommRing B] [Algebra k B]
    (ρ : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) B) (p : MvPolynomial (Fin 3) k) :
    RepRing.liftHom ρ (frickeVogtEquiv k p : RepRing k (FreeGroup (Fin 2)))
      = aeval ![(ρ (FreeGroup.of 0)).1.trace, (ρ (FreeGroup.of 1)).1.trace,
          (ρ (FreeGroup.of 0 * FreeGroup.of 1)).1.trace] p := by
  have h : ((RepRing.liftHom (k := k) ρ).comp (CharRing k (FreeGroup (Fin 2))).val).comp
      (frickeVogtEquiv k).toAlgHom
      = aeval ![(ρ (FreeGroup.of 0)).1.trace, (ρ (FreeGroup.of 1)).1.trace,
          (ρ (FreeGroup.of 0 * FreeGroup.of 1)).1.trace] := by
    refine algHom_ext fun i => ?_
    rw [aeval_X]
    refine Eq.trans (congrArg (fun x : CharRing k (FreeGroup (Fin 2)) =>
      RepRing.liftHom (k := k) ρ (x : RepRing k (FreeGroup (Fin 2)))) (aeval_X _ i)) ?_
    fin_cases i <;> exact RepRing.liftHom_trace_univMatrix ρ _
  exact DFunLike.congr_fun h p

end CharRing

section Complex

/-- Example. Every triple of complex numbers consists of the traces of `a`, `b` and `a b` in some
representation of the free group, so the characters of the free group form the affine space `ℂ³`. -/
theorem exists_traces (x y z : ℂ) : ∃ ρ : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) ℂ,
    (ρ (FreeGroup.of 0)).1.trace = x ∧ (ρ (FreeGroup.of 1)).1.trace = y ∧
      (ρ (FreeGroup.of 0 * FreeGroup.of 1)).1.trace = z := by
  obtain ⟨u, hu⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -(y + z)) (c := y * z - x + 2)
    one_ne_zero (IsAlgClosed.exists_eq_mul_self _)
  obtain ⟨B, hB⟩ : ∃ B : SpecialLinearGroup (Fin 2) ℂ, B.1 = !![y, -1; 1, 0] :=
    ⟨⟨_, by simp [det_fin_two]⟩, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : SpecialLinearGroup (Fin 2) ℂ, C.1 = !![u, u * (z - u) - 1; 1, z - u] :=
    ⟨⟨_, by rw [det_fin_two_of]; ring⟩, rfl⟩
  refine ⟨FreeGroup.lift ![C * B⁻¹, B], ?_, ?_, ?_⟩
  · rw [FreeGroup.lift_apply_of, cons_val_zero, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_inv, hB, hC, adjugate_fin_two_of, mul_fin_two, trace_fin_two_of]
    linear_combination hu
  · rw [FreeGroup.lift_apply_of, cons_val_one, cons_val_fin_one, hB, trace_fin_two_of, add_zero]
  · rw [map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, cons_val_zero, cons_val_one,
      cons_val_fin_one, inv_mul_cancel_right, hC, trace_fin_two_of]
    ring

/-- Property. For every word `γ` the isomorphism gives the only polynomial `P` in three variables
with `tr ρ(γ) = P(tr ρ(a), tr ρ(b), tr ρ(a b))` for all representations `ρ` of the free group in
`SL₂(ℂ)`. -/
theorem eq_symm_tr_iff (γ : FreeGroup (Fin 2)) (P : MvPolynomial (Fin 3) ℂ) :
    P = (frickeVogtEquiv ℂ).symm (CharRing.tr ℂ _ γ) ↔
      ∀ ρ : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) ℂ, (ρ γ).1.trace
        = aeval ![(ρ (FreeGroup.of 0)).1.trace, (ρ (FreeGroup.of 1)).1.trace,
            (ρ (FreeGroup.of 0 * FreeGroup.of 1)).1.trace] P := by
  have h (ρ : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) ℂ) : (ρ γ).1.trace
      = aeval ![(ρ (FreeGroup.of 0)).1.trace, (ρ (FreeGroup.of 1)).1.trace,
          (ρ (FreeGroup.of 0 * FreeGroup.of 1)).1.trace]
        ((frickeVogtEquiv ℂ).symm (CharRing.tr ℂ _ γ)) := by
    rw [← liftHom_frickeVogtEquiv, AlgEquiv.apply_symm_apply]
    exact (RepRing.liftHom_trace_univMatrix ρ γ).symm
  refine ⟨fun hP => hP ▸ h, fun hP => funext fun v => ?_⟩
  obtain ⟨ρ, h0, h1, h2⟩ := exists_traces (v 0) (v 1) (v 2)
  have hv : v = ![(ρ (FreeGroup.of 0)).1.trace, (ρ (FreeGroup.of 1)).1.trace,
      (ρ (FreeGroup.of 0 * FreeGroup.of 1)).1.trace] := by
    ext i
    fin_cases i
    exacts [h0.symm, h1.symm, h2.symm]
  have h3 := (hP ρ).symm.trans (h ρ)
  rwa [← hv, aeval_eq_eval] at h3

/-- The difference of two classes in the skein algebra of a group. -/
private theorem class_pretzel {R : Type*} [CommRing R] {G : Type*} [Group G] (a w : G) :
    GroupSkeinAlgebra.of R (a * w * a⁻¹ * w⁻¹ * a⁻¹)
        - GroupSkeinAlgebra.of R (a⁻¹ * w⁻¹ * a * w * a * w⁻¹)
      = GroupSkeinAlgebra.of R a - GroupSkeinAlgebra.of R a * GroupSkeinAlgebra.of R w
        + (-3 + GroupSkeinAlgebra.of R a ^ 2 + GroupSkeinAlgebra.of R w ^ 2)
          * GroupSkeinAlgebra.of R (a * w)
        - GroupSkeinAlgebra.of R a * GroupSkeinAlgebra.of R w * GroupSkeinAlgebra.of R (a * w) ^ 2
        + GroupSkeinAlgebra.of R (a * w) ^ 3 := by
  have e1 := GroupSkeinAlgebra.of_mul_of (R := R) (a⁻¹ * w⁻¹ * a⁻¹⁻¹) (w * a * w⁻¹)
  have e2 := GroupSkeinAlgebra.of_mul_of (R := R) (a⁻¹ * w⁻¹ * a * w) (a⁻¹ * w⁻¹)
  have e3 := class_commutator (R := R) a⁻¹ w⁻¹
  have e4 : GroupSkeinAlgebra.of R (a⁻¹ * w⁻¹) = GroupSkeinAlgebra.of R (a * w) := by
    rw [← _root_.mul_inv_rev, GroupSkeinAlgebra.of_inv, GroupSkeinAlgebra.of_mul_comm]
  have e5 : GroupSkeinAlgebra.of R (a * w * a⁻¹ * w⁻¹ * a⁻¹) = GroupSkeinAlgebra.of R a := by
    rw [show a * w * a⁻¹ * w⁻¹ * a⁻¹ = (a * w) * a⁻¹ * (a * w)⁻¹ by group,
      GroupSkeinAlgebra.of_conj, GroupSkeinAlgebra.of_inv]
  have e6 : GroupSkeinAlgebra.of R (a⁻¹ * w⁻¹ * a * w * (a⁻¹ * w⁻¹)⁻¹)
      = GroupSkeinAlgebra.of R (a * w) := by
    rw [GroupSkeinAlgebra.of_mul_comm]
    rw [show (a⁻¹ * w⁻¹)⁻¹ * (a⁻¹ * w⁻¹ * a * w) = a * w by group]
  rw [GroupSkeinAlgebra.of_conj, GroupSkeinAlgebra.of_conj, GroupSkeinAlgebra.of_inv,
    show a⁻¹ * w⁻¹ * a⁻¹⁻¹ * (w * a * w⁻¹) = a⁻¹ * w⁻¹ * a * w * a * w⁻¹ by group,
    show a⁻¹ * w⁻¹ * a⁻¹⁻¹ * (w * a * w⁻¹)⁻¹ = a⁻¹ * w⁻¹ * a * w * (a⁻¹ * w⁻¹) by group] at e1
  rw [e4, e6] at e2
  rw [e4, inv_inv, inv_inv, GroupSkeinAlgebra.of_inv, GroupSkeinAlgebra.of_inv] at e3
  rw [e5]
  linear_combination e1 - e2 + GroupSkeinAlgebra.of R (a * w) * e3

/-- Value. In the free group on `a` and `w` the difference of the traces of `a w a⁻¹ w⁻¹ a⁻¹` and
`a⁻¹ w⁻¹ a w a w⁻¹` corresponds to the polynomial that Le and Tran give for it. -/
theorem pretzel (a w : FreeGroup (Fin 2)) (ha : a = FreeGroup.of 0) (hw : w = FreeGroup.of 1) :
    (frickeVogtEquiv ℂ).symm (CharRing.tr ℂ _ (a * w * a⁻¹ * w⁻¹ * a⁻¹)
        - CharRing.tr ℂ _ (a⁻¹ * w⁻¹ * a * w * a * w⁻¹))
      = X 0 - X 0 * X 1 + (-3 + X 0 ^ 2 + X 1 ^ 2) * X 2 - X 0 * X 1 * X 2 ^ 2 + X 2 ^ 3 := by
  have h := congrArg (toCharRing ℂ (FreeGroup (Fin 2))) (class_pretzel (R := ℂ) a w)
  have ht (γ : FreeGroup (Fin 2)) :
      toCharRing ℂ (FreeGroup (Fin 2)) (GroupSkeinAlgebra.of ℂ γ) = CharRing.tr ℂ _ γ :=
    GroupSkeinAlgebra.lift_of _ _ _ _ γ
  have h0 : frickeVogtEquiv ℂ (X 0) = CharRing.tr ℂ _ a := by simp [frickeVogtEquiv, ha]
  have h1 : frickeVogtEquiv ℂ (X 1) = CharRing.tr ℂ _ w := by simp [frickeVogtEquiv, hw]
  have h2 : frickeVogtEquiv ℂ (X 2) = CharRing.tr ℂ _ (a * w) := by
    simp [frickeVogtEquiv, ha, hw]
  rw [AlgEquiv.symm_apply_eq]
  simpa only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, h0, h1, h2, ht] using h

end Complex

end Published3.GroupSkein.FrickeSanity
