import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterExpansion
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Functionals on the group ring of the weights that vanish on Weyl characters

An invariant element of the group ring with exponents in the root lattice is a combination of the
characters of the dominant weights in the root lattice, so a functional that vanishes on these
characters vanishes on the sum over an orbit of every element with such exponents. If it does not
change under the Weyl group modulo its kernel, it vanishes up to the order of the group.

## Main results

* `Canon.CartanDatum.IsFiniteType.exists_eq_sum_weylCharacter_of_root`
* `Canon.CartanDatum.IsFiniteType.card_nsmul_eq_zero`: the symmetrisation argument.
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- The Weyl group moves a weight by an element of the root lattice. -/
lemma sub_weylGroup_apply_mem {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hg : g ∈ D.weightLattice.weylGroup)
    (μ : I → ℤ) : μ - g μ ∈ LinearMap.range D.weightLattice.rootHom := by
  induction hg using Subgroup.closure_induction generalizing μ with
  | mem g h =>
    obtain ⟨i, rfl⟩ := h
    rw [RootDatum.reflection_apply, sub_sub_cancel]
    exact Submodule.smul_mem _ _ ⟨single i 1, by rw [RootDatum.rootHom_single, one_smul]⟩
  | one => simp
  | mul a b _ _ ha hb =>
    rw [LinearEquiv.mul_apply, ← sub_add_sub_cancel μ (b μ)]
    exact add_mem (hb μ) (ha (b μ))
  | inv a _ ha =>
    have e := ha (a.symm μ)
    rw [a.apply_symm_apply] at e
    simpa using neg_mem e

/-- An invariant element with exponents in the root lattice is a combination of the characters of
dominant weights in the root lattice. -/
theorem IsFiniteType.exists_eq_sum_weylCharacter_of_root (h : D.IsFiniteType)
    {f : AddMonoidAlgebra ℤ (I → ℤ)}
    (hf : ∀ i, weightTransport (D.weightLattice.reflection i) f = f)
    (hsupp : ∀ μ ∈ f.coeff.support, μ ∈ LinearMap.range D.weightLattice.rootHom) :
    ∃ c : (I → ℤ) →₀ ℤ, (∀ κ ∈ c.support, D.weightLattice.IsDominant κ ∧
        κ ∈ LinearMap.range D.weightLattice.rootHom) ∧
      f = c.sum fun κ n => n • D.weylCharacter κ := by
  classical
  obtain ⟨c, hc, e⟩ := h.exists_eq_sum_weylCharacter hf
  refine ⟨c, fun κ hκ => ⟨hc κ hκ, ?_⟩, e⟩
  have hne := mem_support_iff.1 hκ
  rw [← h.coeff_sum_weylCharacter_mul hc (hc κ hκ), ← e] at hne
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.1
    (AddMonoidAlgebra.support_coeff_mul_subset _ _ (mem_support_iff.2 hne))
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  rw [show D.alternatingSum D.weylVector = _ from finsum_eq_sum_of_fintype _,
    AddMonoidAlgebra.coeff_sum] at hb
  obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hb)
  rw [AddMonoidAlgebra.coeff_single] at hw
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hw)
  rw [show κ = a - (D.weylVector - w.1 D.weylVector) by rw [eq_sub_of_add_eq hab.symm]; abel]
  exact sub_mem (hsupp a ha) (sub_weylGroup_apply_mem w.2 _)

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

variable (R) in
/-- The algebra endomorphism of the group ring over `R` induced by an automorphism of the
weights. -/
def scalarTransport (g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) :
    AddMonoidAlgebra R (I → ℤ) →ₐ[R] AddMonoidAlgebra R (I → ℤ) :=
  AddMonoidAlgebra.mapDomainAlgHom R R g.toAddMonoidHom

lemma scalarTransport_single (g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (μ : I → ℤ) (r : R) :
    scalarTransport R g (AddMonoidAlgebra.single μ r) = AddMonoidAlgebra.single (g μ) r :=
  AddMonoidAlgebra.mapDomain_single

variable (h : D.IsFiniteType) [Fintype D.weightLattice.weylGroup]
  (Δ : AddMonoidAlgebra R (I → ℤ) →ₗ[R] M)
  (hchar : ∀ κ, D.weightLattice.IsDominant κ → κ ∈ LinearMap.range D.weightLattice.rootHom →
    Δ (AddMonoidAlgebra.mapRingHom (I → ℤ) (Int.castRingHom R) (D.weylCharacter κ)) = 0)

include h hchar

/-- A functional that vanishes on the characters vanishes on the orbit sum of a weight in the root
lattice. -/
theorem IsFiniteType.apply_orbitSum_eq_zero {μ : I → ℤ}
    (hμ : μ ∈ LinearMap.range D.weightLattice.rootHom) :
    Δ (∑ w : D.weightLattice.weylGroup, AddMonoidAlgebra.single (w.1 μ) 1) = 0 := by
  classical
  set m : AddMonoidAlgebra ℤ (I → ℤ) :=
    ∑ w : D.weightLattice.weylGroup, AddMonoidAlgebra.single (w.1 μ) 1 with hm
  have hinv : ∀ i, weightTransport (D.weightLattice.reflection i) m = m := fun i => by
    rw [hm, map_sum]
    exact Fintype.sum_equiv
      (Equiv.mulLeft ⟨_, Subgroup.subset_closure ⟨i, rfl⟩⟩) _ _ fun w => by
        exact AddMonoidAlgebra.mapDomain_single
  have hsupp : ∀ ν ∈ m.coeff.support, ν ∈ LinearMap.range D.weightLattice.rootHom := fun ν hν => by
    rw [hm, AddMonoidAlgebra.coeff_sum] at hν
    obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hν)
    rw [AddMonoidAlgebra.coeff_single] at hw
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hw)
    simpa using sub_mem hμ (sub_weylGroup_apply_mem w.2 μ)
  obtain ⟨c, hc, e⟩ := h.exists_eq_sum_weylCharacter_of_root hinv hsupp
  have e' := congrArg (fun x => Δ (AddMonoidAlgebra.mapRingHom (I → ℤ) (Int.castRingHom R) x)) e
  simp only [hm, map_sum, AddMonoidAlgebra.mapRingHom_single, map_one, Finsupp.sum, map_zsmul,
    Finset.sum_congr rfl fun κ hκ => congrArg (c κ • ·) (hchar κ (hc κ hκ).1 (hc κ hκ).2),
    smul_zero, Finset.sum_const_zero] at e'
  rwa [map_sum]

/-- A functional that vanishes on the characters vanishes on the sum of the images under the Weyl
group of an element with exponents in the root lattice. -/
theorem IsFiniteType.apply_symmetrisation_eq_zero {f : AddMonoidAlgebra R (I → ℤ)}
    (hf : ∀ μ ∈ f.coeff.support, μ ∈ LinearMap.range D.weightLattice.rootHom) :
    Δ (∑ w : D.weightLattice.weylGroup, scalarTransport R w.1 f) = 0 := by
  classical
  have e : ∀ (w : D.weightLattice.weylGroup), scalarTransport R w.1 f =
      ∑ μ ∈ f.coeff.support, f.coeff μ • AddMonoidAlgebra.single (w.1 μ) (1 : R) := fun w => by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
    simp only [Finsupp.sum, map_sum, scalarTransport_single, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  simp only [e]
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  rw [← Finset.smul_sum, map_smul, h.apply_orbitSum_eq_zero Δ hchar (hf μ hμ), smul_zero]

/-- A functional that vanishes on the characters and does not change when the Weyl group moves an
element kills it up to the order of the group. -/
theorem IsFiniteType.card_nsmul_eq_zero {f : AddMonoidAlgebra R (I → ℤ)}
    (hf : ∀ μ ∈ f.coeff.support, μ ∈ LinearMap.range D.weightLattice.rootHom)
    (hfix : ∀ g ∈ D.weightLattice.weylGroup, Δ (scalarTransport R g f) = Δ f) :
    Fintype.card D.weightLattice.weylGroup • Δ f = 0 := by
  have e := h.apply_symmetrisation_eq_zero Δ hchar hf
  rw [map_sum, Finset.sum_congr rfl fun w _ => hfix w.1 w.2, Finset.sum_const,
    Finset.card_univ] at e
  exact e

omit hchar Δ

/-- The sum of the images under the Weyl group of an element with exponents in the root lattice is
a combination, over the scalars, of characters of dominant weights in the root lattice. -/
theorem IsFiniteType.symmetrisation_mem_span {f : AddMonoidAlgebra R (I → ℤ)}
    (hf : ∀ μ ∈ f.coeff.support, μ ∈ LinearMap.range D.weightLattice.rootHom) :
    ∑ w : D.weightLattice.weylGroup, scalarTransport R w.1 f ∈
      Submodule.span R ((fun κ => AddMonoidAlgebra.mapRingHom (I → ℤ) (Int.castRingHom R)
        (D.weylCharacter κ)) '' {κ | D.weightLattice.IsDominant κ ∧
          κ ∈ LinearMap.range D.weightLattice.rootHom}) := by
  set B : Set (AddMonoidAlgebra R (I → ℤ)) := (fun κ =>
    AddMonoidAlgebra.mapRingHom (I → ℤ) (Int.castRingHom R) (D.weylCharacter κ)) ''
      {κ | D.weightLattice.IsDominant κ ∧ κ ∈ LinearMap.range D.weightLattice.rootHom} with hB
  refine (Submodule.Quotient.mk_eq_zero (Submodule.span R B)).1
    (h.apply_symmetrisation_eq_zero (Submodule.span R B).mkQ (fun κ hκ hκ' => ?_) hf)
  have hmem : κ ∈ {κ | D.weightLattice.IsDominant κ ∧
      κ ∈ LinearMap.range D.weightLattice.rootHom} := ⟨hκ, hκ'⟩
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨κ, hmem, rfl⟩)

end Canon.CartanDatum

end
