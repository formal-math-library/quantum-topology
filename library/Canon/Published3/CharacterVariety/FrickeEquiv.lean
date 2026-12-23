import Canon.Lemmas.CharacterVariety.SkeinFreeTwo

/-!
# Trace coordinates for the free group of rank two

Let `a` and `b` be the generators of the free group `F₂`. Every class in its skein algebra is a
polynomial in the classes of `a`, `a b` and `b`, and in one way only. Over a field of characteristic
zero the same is true of the traces of the universal representation of `F₂` in `SL₂`; this is the
theorem of Fricke, Klein and Vogt. Each isomorphism lists the three elements in the order of its
source.

## Main definitions

* `Published3.GroupSkein.frickeEquiv R`: the isomorphism of the polynomial ring in three variables
  with the skein algebra of `F₂`.
* `Published3.GroupSkein.frickeVogtEquiv k`: the isomorphism of the polynomial ring in three
  variables with the universal character ring of `F₂`.
-/

namespace Published3.GroupSkein

open CharacterVariety MvPolynomial

/-- The classes of `a`, `b` and `a b` are algebraically independent over every commutative ring: in
the Fricke representation the trace of `a` is a monic polynomial of degree two. -/
private theorem frickeHom_injective (R : Type*) [CommRing R] :
    Function.Injective (GroupSkeinAlgebra.frickeHom R) := by
  nontriviality R
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h := GroupSkeinAlgebra.traceHom_frickeRep_frickeHom R p
  rw [hp, map_zero] at h
  have hd := GroupSkeinAlgebra.natDegree_frickePoly R
  have hm : (GroupSkeinAlgebra.frickePoly R).Monic := by
    rw [GroupSkeinAlgebra.frickePoly]
    refine Polynomial.Monic.add_of_left
      ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)) ?_
    rw [(Polynomial.monic_X_sub_C _).degree_mul, Polynomial.degree_X_sub_C,
      Polynomial.degree_X_sub_C]
    exact Polynomial.degree_C_le.trans_lt (by decide)
  have hc := Polynomial.coeff_comp_degree_mul_degree (p := finSuccEquiv R 2 p)
    (q := GroupSkeinAlgebra.frickePoly R) (by rw [hd]; decide)
  rw [← h, Polynomial.coeff_zero, hm.leadingCoeff, one_pow, mul_one] at hc
  exact (map_eq_zero_iff _ (finSuccEquiv R 2).injective).1
    (Polynomial.leadingCoeff_eq_zero.1 hc.symm)

/-- The classes of `a`, `a b` and `b` generate the skein algebra of the free group on `a` and `b`
and are algebraically independent. -/
private theorem bijective_aeval_class (R : Type*) [CommRing R] :
    Function.Bijective (aeval (R := R) ![GroupSkeinAlgebra.of R (FreeGroup.of (0 : Fin 2)),
      GroupSkeinAlgebra.of R (FreeGroup.of 0 * FreeGroup.of 1),
      GroupSkeinAlgebra.of R (FreeGroup.of 1)]) := by
  have h : aeval (R := R) ![GroupSkeinAlgebra.of R (FreeGroup.of (0 : Fin 2)),
      GroupSkeinAlgebra.of R (FreeGroup.of 0 * FreeGroup.of 1),
      GroupSkeinAlgebra.of R (FreeGroup.of 1)]
      = (GroupSkeinAlgebra.frickeHom R).comp (rename (Equiv.swap (1 : Fin 3) 2)) := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp [GroupSkeinAlgebra.frickeHom, Equiv.swap_apply_of_ne_of_ne]
  rw [h, AlgHom.coe_comp]
  exact Function.Bijective.comp
    ⟨frickeHom_injective R, GroupSkeinAlgebra.frickeHom_surjective R⟩
    (renameEquiv R (Equiv.swap (1 : Fin 3) 2)).bijective

/-- **The isomorphism of Przytycki and Sikora** between the polynomial ring in three variables and
the skein algebra of the free group on `a` and `b`. It sends the three variables to the classes of
`a`, `a b` and `b`, in this order.

See more: przytycki-sikora p.15 -/
noncomputable def frickeEquiv (R : Type*) [CommRing R] :
    MvPolynomial (Fin 3) R ≃ₐ[R] GroupSkeinAlgebra R (FreeGroup (Fin 2)) :=
  AlgEquiv.ofBijective (aeval ![GroupSkeinAlgebra.of R (FreeGroup.of 0),
    GroupSkeinAlgebra.of R (FreeGroup.of 0 * FreeGroup.of 1),
    GroupSkeinAlgebra.of R (FreeGroup.of 1)]) (bijective_aeval_class R)

/-- The traces of the universal representation at `a`, `b` and `a b` generate the universal
character ring of the free group on `a` and `b` and are algebraically independent. -/
private theorem bijective_aeval_trace (k : Type*) [Field k] [CharZero k] :
    Function.Bijective (aeval (R := k) ![CharRing.tr k _ (FreeGroup.of (0 : Fin 2)),
      CharRing.tr k _ (FreeGroup.of 1), CharRing.tr k _ (FreeGroup.of 0 * FreeGroup.of 1)]) := by
  have h : aeval (R := k) ![CharRing.tr k _ (FreeGroup.of (0 : Fin 2)),
      CharRing.tr k _ (FreeGroup.of 1), CharRing.tr k _ (FreeGroup.of 0 * FreeGroup.of 1)]
      = (CharRing.frickeEquiv k).symm.toAlgHom := by
    refine algHom_ext fun i => ?_
    rw [aeval_X]
    refine (AlgEquiv.symm_apply_eq _).2 ?_ |>.symm
    fin_cases i
    · exact (CharRing.frickeEquiv_tr_of_zero k).symm
    · exact (CharRing.frickeEquiv_tr_of_one k).symm
    · exact (CharRing.frickeEquiv_tr_mul k).symm
  rw [h]
  exact (CharRing.frickeEquiv k).symm.bijective

/-- **The isomorphism of Fricke, Klein and Vogt** between the polynomial ring in three variables
`x`, `y`, `z` and the universal `SL₂` character ring of the free group on `a` and `b`. It sends `x`,
`y` and `z` to the traces of the universal representation at `a`, `b` and `a b`.

See more: le-tran-aj-conjecture p.20
Convention: the coefficients form any field of characteristic zero; the source takes the complex numbers. -/
noncomputable def frickeVogtEquiv (k : Type*) [Field k] [CharZero k] :
    MvPolynomial (Fin 3) k ≃ₐ[k] CharRing k (FreeGroup (Fin 2)) :=
  AlgEquiv.ofBijective (aeval ![CharRing.tr k _ (FreeGroup.of 0), CharRing.tr k _ (FreeGroup.of 1),
    CharRing.tr k _ (FreeGroup.of 0 * FreeGroup.of 1)]) (bijective_aeval_trace k)

end Published3.GroupSkein
