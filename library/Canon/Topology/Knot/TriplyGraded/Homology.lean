import Canon.RepresentationTheory.Soergel.PolynomialRing
import Canon.RepresentationTheory.Soergel.GradedRing
import Canon.RingTheory.Koszul.Endomorphism
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat


noncomputable section

open CategoryTheory TensorProduct

open scoped GradedBimodule

namespace TriplyGraded

variable (n : ℕ)

abbrev Bim : Type 1 :=
  GradedBimodule.{0, 0} (SymmetricAlgebra.doubledIntGrading ℚ (Fin n → ℚ))

variable {n}

def gen (i : Fin n) : SymmetricAlgebra ℚ (Fin n → ℚ) :=
  SymmetricAlgebra.ι ℚ (Fin n → ℚ) (Pi.single i 1)

theorem gen_mem (i : Fin n) : gen i ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin n → ℚ) 2 :=
  Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem (by norm_num) <| by
    rw [pow_one]
    exact LinearMap.mem_range_self _ _

def koszulEnd (M : Bim n) (i : Fin n) : Module.End ℚ M.bimod :=
  (LinearMap.lsmul (SymmetricAlgebra ℚ (Fin n → ℚ) ⊗[ℚ] (SymmetricAlgebra ℚ (Fin n → ℚ))ᵐᵒᵖ)
    M.bimod (gen i ⊗ₜ 1 - 1 ⊗ₜ MulOpposite.op (gen i))).restrictScalars ℚ

theorem koszulEnd_commute (M : Bim n) (i j : Fin n) :
    Commute (koszulEnd M i) (koszulEnd M j) := by
  refine LinearMap.ext fun m => ?_
  simp only [koszulEnd, Module.End.mul_apply, LinearMap.restrictScalars_apply,
    LinearMap.lsmul_apply, smul_smul, mul_comm]

theorem koszulEnd_mem (M : Bim n) (i : Fin n) {j : ℤ} {m : M.bimod} (hm : m ∈ M.grading j) :
    koszulEnd M i m ∈ M.grading (j + 2) := by
  have hl := M.isGrading.left_mem (gen_mem i) hm
  have hr := M.isGrading.right_mem (gen_mem i) hm
  rw [add_comm] at hl
  simp only [koszulEnd, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, sub_smul]
  exact sub_mem hl hr

def koszulPiece (M : Bim n) (p : ℕ) (e : ℤ) :
    Submodule ℚ (⋀[ℚ]^p (Fin n → ℚ) ⊗[ℚ] M.bimod) :=
  Submodule.span ℚ {t | ∃ ω m, m ∈ M.grading (e + 2 * p) ∧ t = ω ⊗ₜ m}

instance koszulPiece.addCommGroup (M : Bim n) (p : ℕ) (e : ℤ) :
    AddCommGroup (koszulPiece M p e) :=
  @Submodule.addCommGroup ℚ (⋀[ℚ]^p (Fin n → ℚ) ⊗[ℚ] M.bimod) _ TensorProduct.addCommGroup _ _

theorem koszulDifferential_mem (M : Bim n) (p : ℕ) (e : ℤ) {x}
    (hx : x ∈ koszulPiece M p e) :
    Module.End.koszulDifferential (koszulEnd M) p x ∈ koszulPiece M (p + 1) e := by
  refine (Submodule.span_le (p := (koszulPiece M (p + 1) e).comap _)).2 ?_ hx
  rintro _ ⟨ω, m, hm, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, Module.End.koszulDifferential,
    LinearMap.sum_apply, TensorProduct.map_tmul]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, _, ?_, rfl⟩
  have h := koszulEnd_mem M i hm
  have he : e + 2 * (p : ℤ) + 2 = e + 2 * ((p + 1 : ℕ) : ℤ) := by push_cast; ring
  rwa [he] at h

theorem koszulDifferential_comp (M : Bim n) (p : ℕ) (x : ⋀[ℚ]^p (Fin n → ℚ) ⊗[ℚ] M.bimod) :
    Module.End.koszulDifferential (koszulEnd M) (p + 1)
      (Module.End.koszulDifferential (koszulEnd M) p x) = 0 := by
  exact LinearMap.congr_fun
    (Module.End.koszulDifferential_comp_koszulDifferential (koszulEnd M) (koszulEnd_commute M) p) x

def koszulGraded (M : Bim n) (e : ℤ) : CochainComplex (ModuleCat.{0} ℚ) ℕ :=
  CochainComplex.of (fun p => ModuleCat.of ℚ (koszulPiece M p e))
    (fun p => ModuleCat.ofHom ((Module.End.koszulDifferential (koszulEnd M) p).restrict
      fun _ hx => koszulDifferential_mem M p e hx))
    fun p => by
      ext ⟨x, hx⟩
      exact koszulDifferential_comp M p x

theorem lTensor_mem {M N : Bim n} (g : M ⟶ N) (p : ℕ) (e : ℤ) {x}
    (hx : x ∈ koszulPiece M p e) :
    (g.hom.hom.restrictScalars ℚ).lTensor (⋀[ℚ]^p (Fin n → ℚ)) x ∈ koszulPiece N p e := by
  refine (Submodule.span_le (p := (koszulPiece N p e).comap _)).2 ?_ hx
  rintro _ ⟨ω, m, hm, rfl⟩
  exact Submodule.subset_span ⟨ω, _, g.map_mem hm, rfl⟩

theorem lTensor_koszulDifferential {M N : Bim n} (g : M ⟶ N) (p : ℕ)
    (x : ⋀[ℚ]^p (Fin n → ℚ) ⊗[ℚ] M.bimod) :
    (g.hom.hom.restrictScalars ℚ).lTensor _ (Module.End.koszulDifferential (koszulEnd M) p x) =
      Module.End.koszulDifferential (koszulEnd N) p
        ((g.hom.hom.restrictScalars ℚ).lTensor _ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul ω m =>
    simp only [Module.End.koszulDifferential, LinearMap.sum_apply, map_sum,
      TensorProduct.map_tmul, LinearMap.lTensor_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [koszulEnd, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply]
    exact g.hom.hom.map_smul _ m
  | add x y hx hy => simp only [map_add, hx, hy]

def koszulGradedMap {M N : Bim n} (g : M ⟶ N) (e : ℤ) : koszulGraded M e ⟶ koszulGraded N e :=
  CochainComplex.ofHom
    (fun p => ModuleCat.ofHom (((g.hom.hom.restrictScalars ℚ).lTensor _).restrict
      fun _ hx => lTensor_mem g p e hx))
    fun p => by
      ext ⟨x, hx⟩
      simp only [koszulGraded, CochainComplex.of_d]
      apply Subtype.ext
      exact (lTensor_koszulDifferential g p x).symm

theorem koszulGradedMap_comp {L M N : Bim n} (f : L ⟶ M) (g : M ⟶ N) (e : ℤ) :
    koszulGradedMap (f ≫ g) e = koszulGradedMap f e ≫ koszulGradedMap g e := by
  ext p ⟨x, hx⟩
  refine Subtype.ext ?_
  change (((f.hom ≫ g.hom).hom.restrictScalars ℚ).lTensor _) x =
    ((g.hom.hom.restrictScalars ℚ).lTensor _) (((f.hom.hom.restrictScalars ℚ).lTensor _) x)
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  rfl

theorem koszulGradedMap_zero (M N : Bim n) (e : ℤ) :
    koszulGradedMap (0 : M ⟶ N) e = 0 := by
  ext p ⟨x, hx⟩
  refine Subtype.ext ?_
  change (((0 : M ⟶ N).hom.hom.restrictScalars ℚ).lTensor _) x = 0
  have h0 : ((0 : M ⟶ N).hom.hom.restrictScalars ℚ) = 0 := rfl
  rw [h0, LinearMap.lTensor_zero, LinearMap.zero_apply]

variable (n)

def HH (C : CochainComplex (Bim n) ℤ) (a b : ℤ) [C.IsStrictlyGE a] [C.IsStrictlyLE b]
    (k : ℕ) (e : ℤ) : CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X j := (koszulGraded (C.X j) e).homology k
  d j j' := HomologicalComplex.homologyMap (koszulGradedMap (C.d j j') e) k
  shape j j' h := by
    rw [C.shape j j' h, koszulGradedMap_zero, HomologicalComplex.homologyMap_zero]
  d_comp_d' i j l _ _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← koszulGradedMap_comp, C.d_comp_d,
      koszulGradedMap_zero, HomologicalComplex.homologyMap_zero]

end TriplyGraded
