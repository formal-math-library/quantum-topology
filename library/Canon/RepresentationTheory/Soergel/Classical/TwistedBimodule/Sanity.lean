import Canon.Lemmas.ComplementaryLemmas.Soergel.TwistedSimple
import Canon.RepresentationTheory.Soergel.Classical.TwistedBimodule

/-!
# Tests of the twisted graded bimodules
-/

namespace ComplementaryLemmas.TwistedBimodule

universe u v

open CategoryTheory Module TensorProduct
open scoped GradedBimodule

section Twist

variable {k : Type*} {R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (σ : R →ₐ[k] R) (hσ : ∀ {i r}, r ∈ 𝒜 i → σ r ∈ 𝒜 i)

/-- Left and right multiplication by `r` and `r'` on `M^♯` are those by `σ r` and `σ r'` on `M`. -/
theorem twist_smul (M : GradedBimodule.{u, v} 𝒜) (r r' : R) (m : M.bimod) :
    ((r ⊗ₜ[k] MulOpposite.op r' : R ⊗[k] Rᵐᵒᵖ) • (show ((twist σ hσ).obj M).bimod from m)) =
      ((σ r ⊗ₜ[k] MulOpposite.op (σ r') : R ⊗[k] Rᵐᵒᵖ) • m) := rfl

/-- Without the grading `M^♯` is the twist `Bimodule.twist` of `R ⊗ R`-modules. -/
theorem exists_iso_twist (M : GradedBimodule.{u, v} 𝒜) :
    ∃ F : (ModuleCat.restrictScalars (Algebra.TensorProduct.map (AlgHom.id k R)
        (AlgEquiv.toOpposite k R).toAlgHom).toRingHom).obj ((twist σ hσ).obj M).bimod ≅
      (Bimodule.twist σ).obj ((ModuleCat.restrictScalars (Algebra.TensorProduct.map (AlgHom.id k R)
        (AlgEquiv.toOpposite k R).toAlgHom).toRingHom).obj M.bimod),
      ∀ m : M.bimod, F.hom.hom m = m := by
  let e := Algebra.TensorProduct.map (AlgHom.id k R) (AlgEquiv.toOpposite k R).toAlgHom
  let f := Algebra.TensorProduct.map σ (AlgHom.op σ)
  have h : f.comp e = e.comp (Algebra.TensorProduct.map σ σ) :=
    Algebra.TensorProduct.ext' fun _ _ ↦ rfl
  exact ⟨(ModuleCat.restrictScalarsComp'App e.toRingHom f.toRingHom (f.comp e).toRingHom rfl
      M.bimod).symm ≪≫ ModuleCat.restrictScalarsComp'App (Algebra.TensorProduct.map σ σ).toRingHom
        e.toRingHom (f.comp e).toRingHom (congrArg _ h) M.bimod, fun _ ↦ rfl⟩

end Twist

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [Field k] [AddCommGroup h]
  [Module k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*}
  [Group W] {cs : CoxeterSystem M W} (ι : P.TwistDatum)

/-- The isomorphism `f_x[i]` of graded bimodules is `f_x`, as a map of `R`. -/
theorem standardMap_apply {x : W}
    (hx : ∀ r, ι.aut.symm (P.polyAction cs x (ι.aut r)) = P.polyAction cs x r) (i : ℤ)
    (r : SymPol k h) :
    (standardMap ι hx i).hom.hom r =
      (CoxeterMatrix.Realization.standardTwist ι.aut hx).hom r := rfl

/-- Above degree one each map from `B_s` to `R_s` lies in `H R_{>0}`. -/
theorem positivePart_eq_top (s : B) {i : ℤ} (hi : 1 < i) :
    positivePart P cs (cs.simple s) i (gradedBottSamelson P cs [s]) = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ Submodule.subset_span ?_
  have hf : ∃ f : gradedBottSamelson P cs [s] ⟶
      P.gradedStandardBimodule cs (cs.simple s) (i - (i - 1)),
      f.hom.hom (one P cs s) = (1 : SymPol k h) := by
    rw [sub_sub_cancel]
    exact exists_toStandard s
  obtain ⟨f, hf⟩ := hf
  let r : SymPol k h := g.hom.hom (one P cs s)
  have hs : (P.polyAction cs (cs.simple s)).comp (P.polyAction cs (cs.simple s)) =
      AlgHom.id k (SymPol k h) := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ ?_)
    change P.polyAction cs _ (P.polyAction cs _ (SymmetricAlgebra.ι k _ ξ)) = _
    simp only [CoxeterMatrix.Realization.polyAction, SymmetricAlgebra.lift_ι_apply,
      LinearMap.comp_apply, cs.inv_simple]
    refine congrArg _ (LinearMap.ext fun v ↦ ?_)
    rw [LinearMap.dualMap_apply, LinearMap.dualMap_apply, ← End.mul_apply, ← map_mul,
      cs.simple_mul_simple_self, map_one, End.one_apply]
  refine ⟨i - 1, P.polyAction cs (cs.simple s) r, f, by omega, ?_, fun m ↦ ?_⟩
  · have h : r ∈ SymmetricAlgebra.evenGrading k (Dual k h) (-1 + i) := g.map_mem (one_mem s)
    rw [neg_add_eq_sub] at h
    exact lift_mem_evenGrading _ h
  · obtain ⟨t, rfl⟩ := exists_smul_one m
    rw [smul_smul, mul_comm, ← smul_smul, map_smul, map_smul, map_smul, hf]
    refine congrArg (t • ·) (((standard_smul _ _ 1 _ 1).trans ?_).symm)
    rw [one_mul, mul_one]
    exact DFunLike.congr_fun hs r

/-- So `ε^s_i(B_s, φ) = 0` for `i > 1`, while `ε^s_1(B_s, φ) = 1` when `φ` fixes the 1-tensor. -/
theorem trace_values {s : B} (hx : ∀ r, ι.aut.symm (P.polyAction cs (cs.simple s) (ι.aut r)) =
      P.polyAction cs (cs.simple s) r)
    {φ : (sharp ι).functor.obj (gradedBottSamelson P cs [s]) ⟶ gradedBottSamelson P cs [s]}
    (hφ : (sharp ι).IsTwisted ⟨_, φ⟩) :
    (∀ i : ℤ, 1 < i → standardTrace ι hx i ⟨⟨_, φ⟩, hφ⟩ = 0) ∧
      (φ.hom.hom (one P cs s) = one P cs s → standardTrace ι hx 1 ⟨⟨_, φ⟩, hφ⟩ = 1) := by
  refine ⟨fun i hi ↦ ?_, trace_simple ι hx rfl hφ⟩
  let N := positivePart P cs (cs.simple s) i (gradedBottSamelson P cs [s])
  let b : (gradedBottSamelson P cs [s] ⟶ P.gradedStandardBimodule cs (cs.simple s) i) →ₗ[k]
      (gradedBottSamelson P cs [s] ⟶ P.gradedStandardBimodule cs (cs.simple s) i) :=
    (sharp ι).bang k ⟨_, hφ⟩ (standard ι hx i)
  have : Subsingleton (_ ⧸ N) :=
    Submodule.Quotient.subsingleton_iff.2 (positivePart_eq_top s hi)
  have hT : N.mapQ N b (positivePart_le ι hx i ⟨_, hφ⟩) = 0 := Subsingleton.elim _ _
  exact (congrArg (LinearMap.trace k (_ ⧸ N)) hT).trans (map_zero _)

end ComplementaryLemmas.TwistedBimodule
