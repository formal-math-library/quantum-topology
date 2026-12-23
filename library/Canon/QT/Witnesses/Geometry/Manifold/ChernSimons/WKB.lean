import Canon.Geometry.Manifold.ChernSimons.WKB
import Canon.Geometry.Manifold.ChernSimons.WKB.Sanity

open Set MulOpposite Bundle
open scoped Manifold ContDiff Real

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.ChernSimons.WKB

open _root_.Symplectic _root_.PrincipalBundle _root_.ChernSimons _root_.ChernSimons.WKBSanity

theorem isLagrangianImmersion_zeroSection_two :
    IsLagrangianImmersion 𝓘(ℝ, Fin 2 → ℝ) (extDeriv (liouvilleForm 2))
      (fun q ↦ (q, (0 : Fin 2 → ℝ))) :=
  (isExactLagrangianImmersion_zeroSection 2).1


def prodTrivialization :
    Trivialization (GL (Fin 2) ℝ) (Prod.fst : ℂ × GL (Fin 2) ℝ → ℂ) where
  toOpenPartialHomeomorph := (Homeomorph.refl _).toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := Set.univ_prod_univ.symm
  proj_toFun _ _ := rfl

instance rightAction : MulAction (GL (Fin 2) ℝ)ᵐᵒᵖ (ℂ × GL (Fin 2) ℝ) where
  smul g p := (p.1, p.2 * g.unop)
  one_smul p := Prod.ext rfl (mul_one p.2)
  mul_smul g h p := Prod.ext rfl (mul_assoc p.2 h.unop g.unop).symm

def frameBundleC : PrincipalBundle.{0} (GL (Fin 2) ℝ) ℂ where
  E := ℂ × GL (Fin 2) ℝ
  continuousSMul := ⟨continuous_snd.fst.prodMk (continuous_snd.snd.mul
    (MulOpposite.continuous_unop.comp continuous_fst))⟩
  proj := Prod.fst
  proj_smul _ _ := rfl
  exists_trivialization _ := ⟨prodTrivialization, Set.mem_univ _, fun _ _ _ ↦ rfl⟩

def lebesgueHalf : C(frameBundleC.E, ℂ) :=
  ⟨fun p : ℂ × GL (Fin 2) ℝ ↦
      ((|((p.2 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((continuous_abs.comp (Continuous.matrix_det
      (Units.continuous_val.comp (continuous_snd (X := ℂ))))).rpow_const
      fun _ ↦ Or.inr (by norm_num))⟩

theorem lebesgueHalf_mem : lebesgueHalf ∈ frameBundleC.halfDensities := by
  rw [halfDensities, mem_densities]
  rintro g ⟨x, h⟩
  change ((|((h * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ) = _
  rw [Units.val_mul, Matrix.det_mul, abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Complex.ofReal_mul, mul_comm]
  rfl

theorem lebesgueHalf_one (x : ℂ) : lebesgueHalf (show frameBundleC.E from (x, 1)) = 1 := by
  show ((|((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1
  simp

def unknotWKB : WKBAnsatz 𝓘(ℝ, ℂ) ℂ Complex.finrank_real_complex (fun _ ↦ omega 1 1)
    (canonicalOneForm 1 1) Unit :=
  oneBranch Complex.finrank_real_complex 1 1
    ⟨TwoSheetModel.lebesgueHalfT, TwoSheetModel.lebesgueHalfT_mem⟩ 0 2

theorem unknotWKB_waveFunction (ħ : ℝ) (p : (Bundle.frameBundle ℂ
    (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type) Complex.finrank_real_complex).E) :
    unknotWKB.waveFunction ħ p = Complex.I * TwoSheetModel.lebesgueHalfT p := by
  rw [unknotWKB, waveFunction_oneBranch]
  simp


end QT.Witnesses.Geometry.Manifold.ChernSimons.WKB
