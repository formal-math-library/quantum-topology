/-
Tests of the canonical bases of the Weyl modules.
-/
import Canon.Published3.QuantumGroup.WeylCanonicalBasis
import Canon.Lemmas.Tilting.Character.WeylBasis
import Canon.Lemmas.Tilting.General.LowestWeight
import Canon.Lemmas.StandardForms.CanonicalBasis.Presented
import Canon.Lemmas.QuantumGroup.IntegrableFormString
import Canon.Lemmas.QuantumGroup.LusztigOperators
import Canon.QuantumGroup.LusztigCanonicalBasis.Sanity
import Canon.Tilting.WeylModule.Sanity
import Canon.Tilting.WeylModuleAtRoot.Sanity

/-!
# The canonical basis of a Weyl module, tested

For a Cartan datum of finite type and a dominant weight the set is a basis of the Weyl module at
every unit of every commutative ring, roots of unity included.  At the generic parameter it is the
set of the nonzero vectors `b v` of the simple module.  In rank one it consists of the vectors
`F^(k) v`, `k ≤ n`; in every rank it contains `v`, the `F_i^(k) v` with `k ≤ x i`, and never zero.
-/

namespace Published3.QuantumGroup.WeylCanonicalBasisSanity

open _root_.QuantumGroup StandardForms.CanonicalBasis Tilting IntegrableModule TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-- The image in the negative part of an element of the algebra `f` acts on `V(n)` as that
element. -/
theorem toNeg_smul (n : I → ℕ) (b : LusztigAlgebraB C) (z : IntegrableModule.RootForm C n) :
    CrystalPresentation.toNeg (RootDatum.rootLattice C) b • z = b • z := by
  have h : (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C n)).comp
      (CrystalPresentation.toNeg (RootDatum.rootLattice C)) = actionHom C n := by
    refine LusztigAlgebraB.algHom_ext C fun i => ?_
    rw [AlgHom.comp_apply, CrystalPresentation.toNeg_theta, RootForm.lsmul_F]
    rfl
  exact LinearMap.congr_fun (AlgHom.congr_fun h b) z

/-- The canonical basis of the negative part lies in Lusztig's integral form. -/
theorem mem_lusztigForm {b : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    (hb : b ∈ negCanonicalBasis (RootDatum.rootLattice C)) :
    b ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) := by
  have hN := CrystalPresentation.toNeg_theta (RootDatum.rootLattice C)
  rw [negCanonicalBasis_eq_image _ hN] at hb
  obtain ⟨P, hP, rfl⟩ := hb
  have h : CrystalPresentation.toNeg (RootDatum.rootLattice C) P ∈
      Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) := by
    rw [← SetLike.mem_coe, ← image_integralForm _ hN]
    exact ⟨P, LusztigCanonicalBasisSanity.mem_integralForm_of_mem_canonicalBasis C hP, rfl⟩
  exact (Algebra.adjoin_mono fun x hx => Or.inl (Or.inr hx) :
    Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ≤
      Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) h

section FiniteType

variable [Fintype I] (hC : C.IsFiniteType) (n : I → ℕ)

include hC

/-- For a Cartan datum of finite type and a dominant weight the canonical basis is a basis of the
Weyl module, at every unit of every commutative ring.  It is indexed by the elements of the
canonical basis of the negative part that do not kill the highest weight vector of `V(n)`. -/
theorem exists_basis (B : Type*) [CommRing B] (ζ : Bˣ) :
    ∃ b : Module.Basis {b : LusztigAlgebraB C //
        b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0} B
        (WeylModule C B ζ fun i => (n i : ℤ)),
      Set.range b = weylCanonicalBasis C B ζ fun i => (n i : ℤ) := by
  obtain ⟨e, φ, he, hφ⟩ := exists_integralForm_linearEquiv C n hC
  obtain ⟨Bc, hBc⟩ := RootForm.exists_basis_integralForm C n
  have hN := CrystalPresentation.toNeg_theta (RootDatum.rootLattice C)
  have hb : ∀ j, ((Bc.map φ.symm) j).1 = e ((j : LusztigAlgebraB C) • RootForm.vector C n) := by
    intro j
    rw [Module.Basis.map_apply, ← hφ, LinearEquiv.apply_symm_apply, hBc]
  have hv : ∀ b : LusztigAlgebraB C, CrystalPresentation.toNeg (RootDatum.rootLattice C) b •
      WeylModule.genericVector C (fun i => (n i : ℤ)) = e (b • RootForm.vector C n) := fun b => by
    rw [← he, ← map_smul, toNeg_smul]
  have hu : ∀ (j) (u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)),
      u.1 = CrystalPresentation.toNeg (RootDatum.rootLattice C) j.1 →
      WeylModule.latticeBasis C B ζ (fun i => (n i : ℤ)) (Bc.map φ.symm) j =
        RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ u •
          WeylModule.highestWeightVector C B ζ fun i => (n i : ℤ) := by
    intro j u hu
    rw [WeylModuleSanity.smul_eq_action, WeylModule.action_ofLusztigForm_highestWeightVector]
    have h1 : u • WeylModule.latticeVector C (fun i => (n i : ℤ)) = (Bc.map φ.symm) j := by
      apply Subtype.ext
      rw [hb, ← hv, ← hu]
      rfl
    rw [h1]
    let _ := specializationAlgebra B ζ
    exact Algebra.TensorProduct.basis_apply (Bc.map φ.symm) j
  refine ⟨WeylModule.latticeBasis C B ζ (fun i => (n i : ℤ)) (Bc.map φ.symm), ?_⟩
  ext w
  constructor
  · rintro ⟨j, rfl⟩
    have hj : CrystalPresentation.toNeg (RootDatum.rootLattice C) j.1 ∈
        negCanonicalBasis (RootDatum.rootLattice C) := by
      rw [negCanonicalBasis_eq_image _ hN]
      exact ⟨j.1, j.2.1, rfl⟩
    refine ⟨⟨_, mem_lusztigForm C hj⟩, hj, ?_, hu j _ rfl⟩
    change CrystalPresentation.toNeg (RootDatum.rootLattice C) j.1 • _ ≠ _
    rw [hv]
    exact fun h => j.2.2 (e.map_eq_zero_iff.mp h)
  · rintro ⟨u, h1, h2, rfl⟩
    rw [negCanonicalBasis_eq_image _ hN] at h1
    obtain ⟨b, hb1, hb2⟩ := h1
    refine ⟨⟨b, hb1, fun h => h2 ?_⟩, hu _ u hb2.symm⟩
    rw [← hb2, hv, h, map_zero]

/-- At the generic parameter, where the Weyl module is the simple module of the quantum group over
`ℚ(q)`, the canonical basis consists of the nonzero vectors `b v` with `b` in the canonical basis of
the negative part. -/
theorem generic :
    ∃ e : WeylModule C (RatFunc ℚ) (genericParameter ℚ) (fun i => (n i : ℤ)) ≃ₗ[RatFunc ℚ]
        SimpleModule (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight fun i => (n i : ℤ)),
      e '' weylCanonicalBasis C (RatFunc ℚ) (genericParameter ℚ) (fun i => (n i : ℤ)) =
        {w | w ≠ 0 ∧ ∃ b ∈ negCanonicalBasis (RootDatum.rootLattice C),
          w = b • WeylModule.genericVector C (fun i => (n i : ℤ))} := by
  obtain ⟨e, he, heu⟩ := RestrictedUq.WeylModuleAtRootSanity.exists_linearEquiv_simpleModule_of_eq
    C hC n (genericParameter ℚ) rfl
  refine ⟨e, ?_⟩
  ext w
  constructor
  · rintro ⟨_, ⟨b, h1, h2, rfl⟩, rfl⟩
    rw [heu, he]
    exact ⟨h2, b.1, h1, rfl⟩
  · rintro ⟨h0, b, hb, rfl⟩
    refine ⟨_, ⟨⟨b, mem_lusztigForm C hb⟩, hb, h0, rfl⟩, ?_⟩
    rw [heu, he]

/-- The vectors `F_i^(k) v` with `k ≤ n i`, the highest weight vector `v` among them, lie in the
canonical basis. -/
theorem F_smul_mem (B : Type*) [CommRing B] (ζ : Bˣ) (i : I) {k : ℕ} (hk : k ≤ n i) :
    RestrictedUq.F (RootDatum.rootLattice C) B ζ i k •
        WeylModule.highestWeightVector C B ζ (fun i => (n i : ℤ)) ∈
      weylCanonicalBasis C B ζ fun i => (n i : ℤ) := by
  obtain ⟨e, he⟩ := exists_equiv_simpleModule_vector C n hC
  have hN := CrystalPresentation.toNeg_theta (RootDatum.rootLattice C)
  have hF := negHom_dividedPower _ hN i k
  have hb := LusztigCanonicalBasisSanity.dividedPower_theta_mem_canonicalBasis C i k
  refine ⟨_, ?_, fun h => ?_, rfl⟩
  · rw [negCanonicalBasis_eq_image _ hN]
    exact ⟨_, hb, hF⟩
  · refine RootForm.dividedPower_smul_vector_ne_zero C n i hk (e.map_eq_zero_iff.mp ?_)
    rw [← toNeg_smul, map_smul, he]
    exact (congrArg (fun u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) =>
      u • WeylModule.genericVector C fun i => (n i : ℤ)) hF).trans h

/-- Zero is not in the canonical basis, over a nontrivial ring. -/
theorem zero_notMem (B : Type*) [CommRing B] [Nontrivial B] (ζ : Bˣ) :
    0 ∉ weylCanonicalBasis C B ζ fun i => (n i : ℤ) := by
  obtain ⟨b, hb⟩ := exists_basis C hC n B ζ
  rw [← hb]
  rintro ⟨j, hj⟩
  exact b.ne_zero j hj

end FiniteType

/-- In rank one the canonical basis of the Weyl module of highest weight `n` consists of the vectors
`F^(k) v` with `k ≤ n`. -/
theorem rankOne (C : CartanDatum (Fin 1)) (n : ℕ) (B : Type*) [CommRing B] (ζ : Bˣ) :
    weylCanonicalBasis C B ζ (fun _ => (n : ℤ)) =
      Set.range fun k : Fin (n + 1) => RestrictedUq.F (RootDatum.rootLattice C) B ζ 0 k •
        WeylModule.highestWeightVector C B ζ fun _ => (n : ℤ) := by
  have hC := CartanDatum.isFiniteType_of_fin_one C
  obtain ⟨b, -⟩ := exists_basis C hC (fun _ => n) (RatFunc ℚ) (genericParameter ℚ)
  have hcard := Module.finrank_eq_nat_card_basis b
  rw [WeylModuleSanity.finrank_eq C (RatFunc ℚ) (genericParameter ℚ) (fun _ => (n : ℤ)) n rfl]
    at hcard
  let f : Fin (n + 1) → {b : LusztigAlgebraB C //
      b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C (fun _ => n) ≠ 0} := fun k =>
    ⟨_, LusztigCanonicalBasisSanity.dividedPower_theta_mem_canonicalBasis C 0 k,
      RootForm.dividedPower_smul_vector_ne_zero C (fun _ => n) 0 (Nat.lt_succ_iff.mp k.2)⟩
  have hf : Function.Injective f := fun k l h =>
    (RootForm.linearIndependent_dividedPower_smul_vector C (fun _ => n) 0).injective
      (congrArg (fun b : LusztigAlgebraB C => b • RootForm.vector C fun _ => n)
        (congrArg Subtype.val h))
  have := RootForm.finite_canonicalBasis_smul_vector_ne_zero C (fun _ => n) hC
  have hfs : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, by rw [Nat.card_fin, hcard]⟩).2
  obtain ⟨e, he⟩ := exists_equiv_simpleModule_vector C (fun _ => n) hC
  have hN := CrystalPresentation.toNeg_theta (RootDatum.rootLattice C)
  ext w
  constructor
  · rintro ⟨u, h1, h2, rfl⟩
    rw [negCanonicalBasis_eq_image _ hN] at h1
    obtain ⟨P, hP, hPu⟩ := h1
    have hP0 : P • RootForm.vector C (fun _ => n) ≠ 0 := fun h => h2 (by
      rw [← he, ← hPu, ← map_smul, toNeg_smul, h, map_zero])
    obtain ⟨k, hk⟩ := hfs ⟨P, hP, hP0⟩
    refine ⟨k, ?_⟩
    have hu : u.1 = dividedPowerB (genericParameter ℚ ^ C.d 0)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) 0) k := by
      rw [← negHom_dividedPower _ hN, ← hPu]
      exact congrArg _ (congrArg Subtype.val hk).symm
    exact congrArg (fun u => RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ u •
      WeylModule.highestWeightVector C B ζ fun _ => (n : ℤ)) (Subtype.ext hu).symm
  · rintro ⟨k, rfl⟩
    exact F_smul_mem C hC (fun _ => n) B ζ 0 (Nat.lt_succ_iff.mp k.2)

end Published3.QuantumGroup.WeylCanonicalBasisSanity
