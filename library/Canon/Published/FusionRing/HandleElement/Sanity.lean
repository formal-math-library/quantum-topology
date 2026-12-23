/-
Tests for the handle element of a based ring.
-/
import Canon.Published.FusionRing.HandleElement
import Canon.Frobenius.Handle
import Canon.Lemmas.Frobenius.Handle
import Canon.Lemmas.Grothendieck.RetractDecomposition
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.ZPlusRing.Basic
import Canon.Lemmas.ZPlusRing.Examples
import Canon.RingTheory.ZPlusRing.Basic.Sanity
import Canon.ReshetikhinTuraev.StateSpace
import Canon.TensorCat.GrothendieckBasis

/-!
# Tests for the handle element of a based ring

* The handle element is central, and its trace `τ` is the rank of the ring.
* It is the handle element `μ (Δ 1)` of the Frobenius algebra with counit `τ`.
* In the Grothendieck ring of a fusion category it is the class of the object `⨁ V ⊗ V*`.
* Values: the order of the group in a group ring, `2 + X` in the Yang–Lee ring, and `3 + χ + V` in
  the representation ring of the symmetric group on three letters.
-/

namespace Published.FusionRing

namespace HandleElementSanity

universe w v u

open Module

section General

variable {ι A : Type*} [Fintype ι] [Ring A] (R : BasedRing ι A)

omit [Fintype ι] in
/-- The trace of `bⱼ* bⱼ` is one. -/
theorem tau_dual_mul (j : ι) : ZPlusRingB.tau R.basis (R.basis (R.dual j) * R.basis j) = 1 := by
  have h := R.tau_mul_dual (R.dual j)
  rwa [R.dual_involutive j] at h

/-- Value. The multiplicity of `bₖ` in the handle element is the sum of the structure constants
`cᵢᵢ*ᵏ`. -/
theorem repr_handleElement (k : ι) :
    R.basis.repr (handleElement R) k =
      ∑ i, R.basis.repr (R.basis i * R.basis (R.dual i)) k := by
  simp [handleElement]

/-- Property. The handle element is central. -/
theorem mul_handleElement_comm (x : A) : x * handleElement R = handleElement R * x := by
  have h := ZPlusRingB.sum_basis_mul_mul_star_comm R.dual_involutive (tau_dual_mul R)
    R.tau_mul_of_ne 1 x
  simpa [handleElement] using h

/-- Property. The trace `τ` of the handle element is the rank of the ring. -/
theorem tau_handleElement : R.tau (handleElement R) = Fintype.card ι := by
  simp [handleElement, R.tau_mul_dual]

/-- Property. For a Frobenius algebra over `ℤ` whose counit is the map `τ` of a based ring, the
handle element `μ (Δ 1)` of the Frobenius algebra is that of the based ring. -/
theorem frobeniusAlgebra_handleElement [Coalgebra ℤ A] [FrobeniusAlgebra ℤ A]
    (h : (Coalgebra.counit : A →ₗ[ℤ] ℤ) = R.tau) :
    FrobeniusAlgebra.handleElement ℤ A = handleElement R := by
  classical
  refine FrobeniusAlgebra.mul'_comul_one_eq_sum_mul Finset.univ R.basis
    (fun i => R.basis (R.dual i)) fun a => ?_
  rw [h]
  have key : ∑ i, (R.tau ∘ₗ LinearMap.mulRight ℤ (R.basis i)).smulRight (R.basis (R.dual i)) =
      LinearMap.id := by
    refine R.basis.ext fun j => ?_
    rw [LinearMap.sum_apply, Finset.sum_eq_single (R.dual j)]
    · have := R.tau_mul_dual j
      simp [this, R.dual_involutive j]
    · intro i _ hi
      have := R.tau_mul_of_ne j i fun hj => hi (by rw [hj, R.dual_involutive])
      simp [this]
    · simp
  simpa using LinearMap.congr_fun key a

end General

/-! ### Examples -/

/-- Example. In the group ring of a finite group the handle element is the order of the group. -/
theorem exists_handleElement_groupRing (G : Type*) [Group G] [Fintype G] :
    ∃ R : BasedRing G (MonoidAlgebra ℤ G), R.basis = MonoidAlgebra.basis G ℤ ∧
      handleElement R = Fintype.card G • 1 := by
  obtain ⟨R, hR, hd⟩ := ZPlusRingBasicSanity.exists_basedRing_groupRing G
  refine ⟨R, hR, ?_⟩
  have h (g : G) : R.basis g * R.basis (R.dual g) = 1 := by
    rw [hR, hd, MonoidAlgebra.basis_mul_basis, mul_inv_cancel, MonoidAlgebra.basis_one]
  simp [handleElement, h]

/-- Example. In the group ring of the cyclic group of order three the handle element is `3`. -/
theorem exists_handleElement_cyclic_three :
    ∃ R : BasedRing (Multiplicative (ZMod 3)) (MonoidAlgebra ℤ (Multiplicative (ZMod 3))),
      R.basis = MonoidAlgebra.basis (Multiplicative (ZMod 3)) ℤ ∧ handleElement R = 3 := by
  obtain ⟨R, hR, h⟩ := exists_handleElement_groupRing (Multiplicative (ZMod 3))
  exact ⟨R, hR, h.trans (by simp)⟩

/-- Example. In the Yang–Lee ring, with basis `1, X` and `X² = 1 + X`, the handle element is
`2 + X`. -/
theorem exists_handleElement_yangLee :
    ∃ R : BasedRing (Fin 2) (QuadraticAlgebra ℤ 1 1), R.basis = QuadraticAlgebra.basis 1 1 ∧
      handleElement R = 2 + R.basis 1 := by
  obtain ⟨R, hR, hd, -⟩ := ZPlusRingBasicSanity.exists_fusionRing_yangLee
  refine ⟨R.toBasedRing, hR, ?_⟩
  have h2 : (2 : QuadraticAlgebra ℤ 1 1) = 1 + 1 := one_add_one_eq_two.symm
  rw [handleElement, Fin.sum_univ_two, hd, id, id, hR, QuadraticAlgebra.basis_one_mul_basis_one,
    QuadraticAlgebra.basis_zero_eq_one, h2]
  simp [add_assoc]

/-- Example. In the representation ring of the symmetric group on three letters, with basis
`1, χ, V` and `V² = 1 + χ + V`, the handle element is `3 + χ + V`. -/
theorem exists_handleElement_repS3 :
    ∃ R : BasedRing (Fin 3) StructureConstants.repS3.Carrier,
      R.basis = StructureConstants.repS3.basis ∧
        handleElement R = 3 + R.basis 1 + R.basis 2 := by
  obtain ⟨R, hR⟩ := (ZPlusRingBasicSanity.exists_basedRing_iff StructureConstants.repS3.basis).2
    (StructureConstants.repS3.isBasedRing_basis id (by decide) (by decide) (by decide)
      (by decide) (by decide))
  have hd (i : Fin 3) : R.dual i = i := by
    by_contra h
    have h0 := R.tau_mul_of_ne i i (Ne.symm h)
    rw [ZPlusRingBasicSanity.tau_eq, hR, StructureConstants.tau_basis_mul_basis] at h0
    revert h0
    fin_cases i <;> decide
  have h3 : (3 : StructureConstants.repS3.Carrier) = 1 + 1 + 1 := by norm_num
  refine ⟨R, hR, ?_⟩
  rw [handleElement, Fin.sum_univ_three, hd, hd, hd, hR, StructureConstants.repS3_basis_zero,
    StructureConstants.repS3_chi_mul_chi, StructureConstants.repS3_V_mul_V, mul_one, h3]
  abel

/-! ### Fusion categories -/

section Category

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [HasFiniteBiproducts C] [IsFusion k C]
  [Fintype (SimpleClass C)]

/-- Property. In the Grothendieck ring of a fusion category, with the basis of the classes of the
simple objects, the handle element is the class of the object `⨁ V ⊗ V*`. -/
theorem handleElement_grothendieckRing (R : BasedRing (SimpleClass C) (GrothendieckRing C))
    (hR : R.basis = (GrothendieckRing.basedRing k C).1) :
    handleElement R = GrothendieckRing.mk (ReshetikhinTuraev.handleObject C) := by
  classical
  let := IsLocallyFinite.toAbelian k C
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have hb : ∀ a, R.basis a = GrothendieckRing.mk a.out :=
    hR ▸ (GrothendieckRing.basedRing k C).2.2.1
  have hdual (a : SimpleClass C) : R.basis (R.dual a) = GrothendieckRing.mk (a.out)ᘁ := by
    have := simple_of_exactPairing_left k a.out (a.out)ᘁ
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (a.out)ᘁ
    have h1 : R.tau (R.basis a * R.basis (SimpleClass.mk (a.out)ᘁ)) = 1 := by
      refine (GrothendieckRing.tau_basis_mul_basis_eq_finrank k R.basis
        (fun a => inferInstanceAs (Simple a.out)) hb a _ (a.out)ᘁ).trans ?_
      rw [(Linear.homCongr k (Iso.refl (a.out)ᘁ) e).finrank_eq,
        finrank_endomorphism_simple_eq_one k, Nat.cast_one]
    have h : a = R.dual (SimpleClass.mk (a.out)ᘁ) := by
      by_contra hne
      rw [R.tau_mul_of_ne a _ hne] at h1
      exact zero_ne_one h1
    rw [← GrothendieckRing.mk_eq_of_iso e, ← hb]
    exact congrArg R.basis ((congrArg R.dual h).trans (R.dual_involutive _))
  rw [ReshetikhinTuraev.handleObject, GrothendieckRing.mk_eq_sum_of_orthogonal_total
    (fun a : SimpleClass C => a.out ⊗ (a.out)ᘁ) (biproduct.π _) (biproduct.ι _)
    (fun a => biproduct.ι_π_self _ a) (fun a b h => biproduct.ι_π_ne _ h)
    (IsBilimit.total (biproduct.isBilimit _)), handleElement]
  exact Finset.sum_congr rfl fun a _ => by rw [hb, hdual, GrothendieckRing.mk_tensor]

end Category

end HandleElementSanity

end Published.FusionRing
