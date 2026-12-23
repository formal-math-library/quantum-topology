import Canon.Algebra.Homology.MatrixFactorization.Graded
import Canon.Topology.Knot.KhovanovRozansky.Basic

universe u

open CategoryTheory MvPolynomial

namespace KhovanovRozansky

variable (k : Type u) [CommRing k] (E : Type) (n : ℕ)

abbrev KwAll (w : MvPolynomial E k) : Type _ :=
  _root_.HomotopyCategory (GradedMatrixFactorization.HomotopyCategory.{u}
    (positiveGrading k fun _ : E => 2) ((n : ℤ) + 1) w) (ComplexShape.up ℤ)

abbrev Kw (w : MvPolynomial E k) (hw : w ∈ positiveGrading k (fun _ : E => 2) (2 * ((n : ℤ) + 1))) :
    Type _ :=
  (ObjectProperty.strictMap (fun K : CochainComplex
      (GradedMatrixFactorization.FiniteCohomologyHomotopyCategory.{u, u, u}
        (𝒜 := positiveGrading k fun _ : E => 2) (δ := (n : ℤ) + 1)
        (constantCoeff : MvPolynomial E k →+* k) ((congrFun constantCoeff_eq w).trans
          (IsWeightedHomogeneous.coeff_eq_zero hw 0 (by rw [map_zero]; omega)))) ℤ =>
      ∃ a c : ℤ, K.IsStrictlyGE a ∧ K.IsStrictlyLE c)
    (_root_.HomotopyCategory.quotient _ _)).FullSubcategory

noncomputable def Kw.toAll (w : MvPolynomial E k)
    (hw : w ∈ positiveGrading k (fun _ : E => 2) (2 * ((n : ℤ) + 1))) :
    Kw k E n w hw ⥤ _root_.HomotopyCategory (GradedMatrixFactorization.HomotopyCategory.{u}
      (positiveGrading k fun _ : E => 2) ((n : ℤ) + 1) w) (ComplexShape.up ℤ) :=
  ObjectProperty.ι _ ⋙ (ObjectProperty.ι _).mapHomotopyCategory (ComplexShape.up ℤ)

end KhovanovRozansky

namespace MvPolynomial

variable {k : Type u} [CommRing k] {E M : Type} (b : E ↪ M)

noncomputable def rangeComplAlgEquiv :
    MvPolynomial M k ≃ₐ[k] MvPolynomial {m // m ∉ Set.range b} (MvPolynomial E k) :=
  (renameEquiv k ((Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.ofInjective b b.injective)
    (Equiv.refl _)).trans (@Equiv.sumCompl M (· ∈ Set.range b) (Classical.decPred _))))).symm.trans
    (sumAlgEquiv k _ E)

end MvPolynomial

namespace FactorizationComplex

variable {k : Type u} [CommRing k] {E M : Type} {n : ℕ} {b : E ↪ M} {w : MvPolynomial E k}
  (C : FactorizationComplex (weightedHomogeneousSubmodule k fun _ : M => (2 : ℤ)) ((n : ℤ) + 1)
    (rename b w))

noncomputable def restrictDeg (p : ℤ) (e : ZMod 2)
    (x : ULift.{u} ({j // C.hdeg j = p ∧ C.parity j = e} × ({m // m ∉ Set.range b} →₀ ℕ))) : ℤ :=
  C.deg x.down.1.1 + Finsupp.weight (fun _ => (2 : ℤ)) x.down.2

noncomputable def restrictBasis (p : ℤ) (e : ZMod 2) :
    Module.Basis (ULift.{u} ({j // C.hdeg j = p ∧ C.parity j = e} × ({m // m ∉ Set.range b} →₀ ℕ)))
      (MvPolynomial E k)
      ({j // C.hdeg j = p ∧ C.parity j = e} →
        MvPolynomial {m // m ∉ Set.range b} (MvPolynomial E k)) :=
  (Pi.basis fun _ => basisMonomials _ _).reindex ((Equiv.sigmaEquivProd _ _).trans Equiv.ulift.symm)

noncomputable def restrictBlock (A : Matrix C.ι C.ι (MvPolynomial M k)) (c : ℤ)
    (hA : ∀ i j, A i j ∈
      weightedHomogeneousSubmodule k (fun _ : M => (2 : ℤ)) (C.deg j - C.deg i + c))
    (p q : ℤ) (e e' : ZMod 2) :
    {f : ({j // C.hdeg j = p ∧ C.parity j = e} →
          MvPolynomial {m // m ∉ Set.range b} (MvPolynomial E k))
        →ₗ[MvPolynomial E k]
        ({i // C.hdeg i = q ∧ C.parity i = e'} →
          MvPolynomial {m // m ∉ Set.range b} (MvPolynomial E k)) //
      f.IsHomogeneous (positiveGrading k fun _ : E => 2) (C.restrictBasis p e) (C.restrictDeg p e)
        (C.restrictBasis q e') (C.restrictDeg q e') c} :=
  ⟨(((A.map (rangeComplAlgEquiv b)).submatrix Subtype.val Subtype.val).mulVecLin).restrictScalars _,
    fun m x hx y => by
      classical
      have cid : ∀ (r : MvPolynomial ({m // m ∉ Set.range b} ⊕ E) k) α β,
          coeff β (coeff α (sumAlgEquiv k _ E r)) = coeff (Finsupp.sumElim α β) r := by
        intro r α β
        simp only [coeff, sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv,
          AddMonoidAlgebra.curryRingEquiv, AddMonoidAlgebra.curryAddEquiv, AddEquiv.toEquiv_eq_coe,
          RingEquiv.toEquiv_eq_coe, AlgEquiv.trans_apply, AlgEquiv.coe_mk, EquivLike.coe_coe,
          RingEquiv.coe_mk, AddEquiv.trans_apply, AddMonoidAlgebra.coeffAddEquiv_apply,
          Finsupp.coe_curryAddEquiv, Finsupp.mapRange.addEquiv_apply,
          AddMonoidAlgebra.coeffAddEquiv_symm_apply, Finsupp.mapRange_apply, Finsupp.curry_apply,
          AddMonoidAlgebra.coeff_domCongr, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_apply]
      have tr : ∀ (a : MvPolynomial M k) (l : ℤ),
          a ∈ weightedHomogeneousSubmodule k (fun _ : M => (2 : ℤ)) l → ∀ α,
            coeff α (rangeComplAlgEquiv b a) ∈
              positiveGrading k (fun _ : E => 2) (l - Finsupp.weight (fun _ => (2 : ℤ)) α) := by
        intro a l ha α
        rw [mem_weightedHomogeneousSubmodule]
        intro β hβ
        simp only [rangeComplAlgEquiv, AlgEquiv.trans_apply, renameEquiv_symm, renameEquiv_apply,
          cid] at hβ
        have h := isWeightedHomogeneous_rename ((mem_weightedHomogeneousSubmodule ..).1 ha) hβ
        simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.sumElim_support, Finset.sum_disjSum,
          Finsupp.coe_sumElim, Sum.elim_inl, Sum.elim_inr] at h ⊢
        simp only [PNat.val_ofNat, Nat.cast_ofNat]
        linarith
      obtain ⟨⟨i, β⟩⟩ := y
      have hrepr : ∀ (t : ℤ) (s : ZMod 2) (z : {j // C.hdeg j = t ∧ C.parity j = s} →
          MvPolynomial {m // m ∉ Set.range b} (MvPolynomial E k)) j γ,
          (C.restrictBasis t s).repr z ⟨(j, γ)⟩ = coeff γ (z j) := fun _ _ _ _ _ => rfl
      rw [hrepr]
      simp only [LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Matrix.submatrix_apply, Matrix.map_apply, coeff_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [coeff_mul]
      refine Submodule.sum_mem _ fun γ hγ => ?_
      have h2 := hx ⟨(j, γ.2)⟩
      rw [hrepr] at h2
      convert SetLike.GradedMul.mul_mem (tr _ _ (hA i j) γ.1) h2 using 2
      rw [Finset.mem_antidiagonal] at hγ
      simp only [restrictDeg, ← hγ, map_add]
      ring⟩

noncomputable def restrictTerm (p : ℤ) :
    GradedMatrixFactorization.{u} (positiveGrading k fun _ : E => 2) ((n : ℤ) + 1) w :=
  have blk : ∀ (A B : Matrix C.ι C.ι (MvPolynomial {m // m ∉ Set.range b} (MvPolynomial E k)))
      (t s r : ℤ) (e₁ e₂ e₃ : ZMod 2),
      (∀ i j l, (C.hdeg i = r ∧ C.parity i = e₃) → (C.hdeg j = t ∧ C.parity j = e₁) →
        ¬(C.hdeg l = s ∧ C.parity l = e₂) → A i l * B l j = 0) →
      A.submatrix (Subtype.val : {i // C.hdeg i = r ∧ C.parity i = e₃} → C.ι)
          (Subtype.val : {l // C.hdeg l = s ∧ C.parity l = e₂} → C.ι) *
        B.submatrix Subtype.val (Subtype.val : {j // C.hdeg j = t ∧ C.parity j = e₁} → C.ι) =
        (A * B).submatrix Subtype.val Subtype.val := by
    intro A B t s r e₁ e₂ e₃ h
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => C.hdeg l = s ∧ C.parity l = e₂),
      Finset.sum_eq_zero fun (l : {l // ¬(C.hdeg l = s ∧ C.parity l = e₂)}) _ =>
        h _ _ _ i.2 j.2 l.2, add_zero]
  have key : ∀ (f : {m // m ∉ Set.range b} ⊕ E ≃ M), (∀ x, f (Sum.inr x) = b x) →
      ∀ r : MvPolynomial E k,
        sumAlgEquiv k _ E (rename f.symm (rename b r)) = MvPolynomial.C r := by
    intro f hf r
    rw [rename_rename, show ⇑f.symm ∘ ⇑b = Sum.inr from
      funext fun x => (Equiv.symm_apply_eq _).2 (hf x).symm]
    simpa only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      IsScalarTower.coe_toAlgHom', algebraMap_eq] using
      DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr (R := k)
        (S₁ := {m // m ∉ Set.range b}) (S₂ := E)) r
  have van : ∀ e e' : ZMod 2, e' = e + 1 → ∀ i j l, (C.hdeg i = p ∧ C.parity i = e) →
      (C.hdeg j = p ∧ C.parity j = e) → ¬(C.hdeg l = p ∧ C.parity l = e') →
      (C.d.map (rangeComplAlgEquiv b)) i l * (C.d.map (rangeComplAlgEquiv b)) l j = 0 := by
    intro e e' he i j l _ hj hl
    simp only [Matrix.map_apply]
    rw [show C.d l j = 0 by
      by_cases h : C.hdeg l = C.hdeg j
      · exact C.d_odd l j fun h' => hl ⟨h.trans hj.1, h'.trans (by rw [hj.2, he])⟩
      · exact C.d_hdeg l j h, map_zero, mul_zero]
  have hsq : ∀ e e' : ZMod 2, e' = e + 1 →
      (C.restrictBlock C.d _ C.d_mem p p e' e).1 ∘ₗ (C.restrictBlock C.d _ C.d_mem p p e e').1 =
        w • LinearMap.id := by
    intro e e' he
    refine LinearMap.ext fun x => ?_
    show Matrix.mulVec ((C.d.map (rangeComplAlgEquiv b)).submatrix
        (Subtype.val : {i // C.hdeg i = p ∧ C.parity i = e} → C.ι) Subtype.val)
      (Matrix.mulVec ((C.d.map (rangeComplAlgEquiv b)).submatrix
        (Subtype.val : {i // C.hdeg i = p ∧ C.parity i = e'} → C.ι)
        (Subtype.val : {i // C.hdeg i = p ∧ C.parity i = e} → C.ι)) x) = w • x
    rw [Matrix.mulVec_mulVec, blk _ _ p p p e e' e (van e e' he), ← Matrix.map_mul, C.d_mul_d,
      Matrix.map_smul' _ _ _ fun a a' => map_mul _ a a',
      Matrix.map_one (⇑(rangeComplAlgEquiv b)) (map_zero _) (map_one _),
      show ∀ c : MvPolynomial {m // m ∉ Set.range b} (MvPolynomial E k),
          (c • 1 : Matrix C.ι C.ι _).submatrix
            (Subtype.val : {i // C.hdeg i = p ∧ C.parity i = e} → C.ι) Subtype.val = c • 1
        from fun c => by
        rw [← Matrix.submatrix_one (Subtype.val : {i // C.hdeg i = p ∧ C.parity i = e} → C.ι)
          Subtype.val_injective]; rfl,
      Matrix.smul_mulVec, Matrix.one_mulVec,
      ← algebraMap_smul (MvPolynomial {m // m ∉ Set.range b} (MvPolynomial E k)) w x]
    congr 1
    simp only [rangeComplAlgEquiv, AlgEquiv.trans_apply, renameEquiv_symm, renameEquiv_apply,
      algebraMap_eq]
    exact key _ (fun x => by simp) w
  { X₀ := ModuleCat.of _
      ({j // C.hdeg j = p ∧ C.parity j = 0} →
        MvPolynomial {m // m ∉ Set.range b} (MvPolynomial E k))
    X₁ := ModuleCat.of _
      ({j // C.hdeg j = p ∧ C.parity j = 1} →
        MvPolynomial {m // m ∉ Set.range b} (MvPolynomial E k))
    d₀ := (C.restrictBlock C.d _ C.d_mem p p 0 1).1
    d₁ := (C.restrictBlock C.d _ C.d_mem p p 1 0).1
    d₁_comp_d₀ := hsq 0 1 (zero_add 1).symm
    d₀_comp_d₁ := hsq 1 0 (by decide)
    ι₀ := _
    ι₁ := _
    basis₀ := C.restrictBasis p 0
    basis₁ := C.restrictBasis p 1
    deg₀ := C.restrictDeg p 0
    deg₁ := C.restrictDeg p 1
    d₀_isHomogeneous := (C.restrictBlock C.d _ C.d_mem p p 0 1).2
    d₁_isHomogeneous := (C.restrictBlock C.d _ C.d_mem p p 1 0).2 }

noncomputable def toGraded : CochainComplex
    (GradedMatrixFactorization.{u} (positiveGrading k fun _ : E => 2) ((n : ℤ) + 1) w) ℤ :=
  have hD : ∀ i j, C.D i j ∈
      weightedHomogeneousSubmodule k (fun _ : M => (2 : ℤ)) (C.deg j - C.deg i + 0) :=
    fun i j => by rw [add_zero]; exact C.D_mem i j
  have blk : ∀ (A B : Matrix C.ι C.ι (MvPolynomial {m // m ∉ Set.range b} (MvPolynomial E k)))
      (t s r : ℤ) (e₁ e₂ e₃ : ZMod 2),
      (∀ i j l, (C.hdeg i = r ∧ C.parity i = e₃) → (C.hdeg j = t ∧ C.parity j = e₁) →
        ¬(C.hdeg l = s ∧ C.parity l = e₂) → A i l * B l j = 0) →
      A.submatrix (Subtype.val : {i // C.hdeg i = r ∧ C.parity i = e₃} → C.ι)
          (Subtype.val : {l // C.hdeg l = s ∧ C.parity l = e₂} → C.ι) *
        B.submatrix Subtype.val (Subtype.val : {j // C.hdeg j = t ∧ C.parity j = e₁} → C.ι) =
        (A * B).submatrix Subtype.val Subtype.val := by
    intro A B t s r e₁ e₂ e₃ h
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => C.hdeg l = s ∧ C.parity l = e₂),
      Finset.sum_eq_zero fun (l : {l // ¬(C.hdeg l = s ∧ C.parity l = e₂)}) _ =>
        h _ _ _ i.2 j.2 l.2, add_zero]
  have comm : ∀ (p q : ℤ) (e e' : ZMod 2), e' = e + 1 →
      (C.restrictBlock C.D 0 hD p q e' e').1 ∘ₗ (C.restrictBlock C.d _ C.d_mem p p e e').1 =
        (C.restrictBlock C.d _ C.d_mem q q e e').1 ∘ₗ (C.restrictBlock C.D 0 hD p q e e).1 := by
    intro p q e e' he
    refine LinearMap.ext fun x => ?_
    show Matrix.mulVec ((C.D.map (rangeComplAlgEquiv b)).submatrix
        (Subtype.val : {i // C.hdeg i = q ∧ C.parity i = e'} → C.ι)
        (Subtype.val : {i // C.hdeg i = p ∧ C.parity i = e'} → C.ι))
      (Matrix.mulVec ((C.d.map (rangeComplAlgEquiv b)).submatrix
        (Subtype.val : {i // C.hdeg i = p ∧ C.parity i = e'} → C.ι)
        (Subtype.val : {i // C.hdeg i = p ∧ C.parity i = e} → C.ι)) x) =
      Matrix.mulVec ((C.d.map (rangeComplAlgEquiv b)).submatrix
        (Subtype.val : {i // C.hdeg i = q ∧ C.parity i = e'} → C.ι)
        (Subtype.val : {i // C.hdeg i = q ∧ C.parity i = e} → C.ι))
      (Matrix.mulVec ((C.D.map (rangeComplAlgEquiv b)).submatrix
        (Subtype.val : {i // C.hdeg i = q ∧ C.parity i = e} → C.ι)
        (Subtype.val : {i // C.hdeg i = p ∧ C.parity i = e} → C.ι)) x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, blk _ _ p p q e e' e' fun i j l _ hj hl => by
        simp only [Matrix.map_apply]
        rw [show C.d l j = 0 by
          by_cases h : C.hdeg l = C.hdeg j
          · exact C.d_odd l j fun h' => hl ⟨h.trans hj.1, h'.trans (by rw [hj.2, he])⟩
          · exact C.d_hdeg l j h, map_zero, mul_zero],
      blk _ _ p q q e e e' fun i j l hi hj hl => by
        simp only [Matrix.map_apply]
        by_cases h : C.hdeg l = q
        · rw [C.D_eq_zero l j (Or.inr fun h' => hl ⟨h, h'.trans hj.2⟩), map_zero, mul_zero]
        · rw [C.d_hdeg i l fun h' => h (h'.symm.trans hi.1), map_zero, zero_mul],
      ← Matrix.map_mul, ← Matrix.map_mul, C.D_mul_d]
  have hz : ∀ p q : ℤ, ¬ (ComplexShape.up ℤ).Rel p q → ∀ e : ZMod 2,
      (C.restrictBlock C.D 0 hD p q e e).1 = 0 := by
    intro p q hpq e
    refine LinearMap.ext fun x => funext fun i => ?_
    show Matrix.mulVec ((C.D.map (rangeComplAlgEquiv b)).submatrix
        (Subtype.val : {i // C.hdeg i = q ∧ C.parity i = e} → C.ι)
        (Subtype.val : {i // C.hdeg i = p ∧ C.parity i = e} → C.ι)) x i = 0
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.map_apply]
    exact Finset.sum_eq_zero fun j _ => by
      rw [C.D_eq_zero _ _ (Or.inl fun h => hpq (show p + 1 = q by
        have h1 := i.2.1; have h2 := j.2.1; omega)), map_zero, zero_mul]
  have hdd : ∀ p q r : ℤ, (ComplexShape.up ℤ).Rel p q → ∀ e : ZMod 2,
      (C.restrictBlock C.D 0 hD q r e e).1 ∘ₗ (C.restrictBlock C.D 0 hD p q e e).1 = 0 := by
    intro p q r hpq e
    refine LinearMap.ext fun x => ?_
    show Matrix.mulVec ((C.D.map (rangeComplAlgEquiv b)).submatrix
        (Subtype.val : {i // C.hdeg i = r ∧ C.parity i = e} → C.ι)
        (Subtype.val : {i // C.hdeg i = q ∧ C.parity i = e} → C.ι))
      (Matrix.mulVec ((C.D.map (rangeComplAlgEquiv b)).submatrix
        (Subtype.val : {i // C.hdeg i = q ∧ C.parity i = e} → C.ι)
        (Subtype.val : {i // C.hdeg i = p ∧ C.parity i = e} → C.ι)) x) = 0
    rw [Matrix.mulVec_mulVec, blk _ _ p q r e e e fun i j l _ hj hl => by
        simp only [Matrix.map_apply]
        by_cases h : C.hdeg l = q
        · rw [C.D_eq_zero l j (Or.inr fun h' => hl ⟨h, h'.trans hj.2⟩), map_zero, mul_zero]
        · rw [C.D_eq_zero l j (Or.inl fun h' => h (h'.trans (by rw [hj.1]; exact hpq))),
            map_zero, mul_zero],
      ← Matrix.map_mul, C.D_mul_D]
    funext i
    simp only [Matrix.mulVec, dotProduct, map_zero, Matrix.map_zero, Matrix.submatrix_apply,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, Pi.zero_apply]
  { X := C.restrictTerm
    d p q := ⟨⟨(C.restrictBlock C.D 0 hD p q 0 0).1, (C.restrictBlock C.D 0 hD p q 1 1).1,
        comm p q 0 1 (zero_add 1).symm, comm p q 1 0 (by decide)⟩,
      (C.restrictBlock C.D 0 hD p q 0 0).2, (C.restrictBlock C.D 0 hD p q 1 1).2⟩
    shape p q hpq := Subtype.ext (Duplex.Hom.ext (hz p q hpq 0) (hz p q hpq 1))
    d_comp_d' p q r hpq _ := Subtype.ext (Duplex.Hom.ext (hdd p q r hpq 0) (hdd p q r hpq 1)) }

noncomputable def toKwAll : _root_.HomotopyCategory (GradedMatrixFactorization.HomotopyCategory.{u}
    (positiveGrading k fun _ : E => 2) ((n : ℤ) + 1) w) (ComplexShape.up ℤ) :=
  haveI : (CategoryTheory.Quotient.functor (GradedMatrixFactorization.homotopic.{u}
      (𝒜 := positiveGrading k fun _ : E => 2) (δ := (n : ℤ) + 1)
      (w := w))).PreservesZeroMorphisms :=
    ⟨fun _ _ => rfl⟩
  (_root_.HomotopyCategory.quotient _ _).obj
    (((CategoryTheory.Quotient.functor _).mapHomologicalComplex _).obj C.toGraded)

end FactorizationComplex
