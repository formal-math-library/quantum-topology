import Canon.RepresentationTheory.GeometricLanglands.ConformalBlocks
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit
import Mathlib.CategoryTheory.PUnit
import Mathlib.LinearAlgebra.Basis.VectorSpace

open CategoryTheory Limits TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ConformalBlocksTest

/-- The standard character of the abelian Lie algebra `ℚ` on the line `ℚ`: `a · v = a v`. -/
noncomputable def stdAct : ℚ →ₗ⁅ℚ⁆ Module.End ℚ ℚ := (Algebra.ofId ℚ (Module.End ℚ ℚ)).toLieHom

/-- Negation, a Lie algebra automorphism of the abelian Lie algebra `ℚ`. -/
def negLie : ℚ →ₗ⁅ℚ⁆ ℚ :=
  { (-LinearMap.id : ℚ →ₗ[ℚ] ℚ) with
    map_lie' := by intro a b; simp [Ring.lie_def, mul_comm] }

/-- `a` acts on the line by `a`. -/
lemma stdAct_apply (a v : ℚ) : stdAct a v = a * v := by
  simp [stdAct, AlgHom.toLieHom_apply, Algebra.ofId_apply, Module.algebraMap_end_apply]

/-- Negation on `ℚ`. -/
lemma negLie_apply (a : ℚ) : negLie a = -a := rfl

/-- Two points: the standard line at the first, the dual line at the second. -/
noncomputable def stdDualAct (i : Fin 2) : ℚ →ₗ⁅ℚ⁆ Module.End ℚ ℚ :=
  if i = 0 then stdAct else stdAct.comp negLie

/-- The pairing `v₁ ⊗ v₂ ↦ v₁ v₂` on the tensor product of two lines. -/
noncomputable def pairing : (⨂[ℚ] _ : Fin 2, ℚ) →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ)

lemma pairing_tprod (v : Fin 2 → ℚ) : pairing (PiTensorProduct.tprod ℚ v) = v 0 * v 1 := by
  simp [pairing, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two]

end ConformalBlocksTest

open ConformalBlocksTest

/-- With no marked points the Ward identities are empty: every functional on `⨂_∅ = k` is a
block. -/
theorem conformalBlocks_fin_zero :
    LieModule.conformalBlocks ℚ ℚ (L := fun _ : Fin 0 => Module.End ℚ ℚ) (fun i => i.elim0)
      (fun _ => ℚ) = ⊤ := by
  ext φ; simp

/-- One point carrying a nontrivial character: there are no nonzero conformal blocks. -/
theorem conformalBlocks_character_eq_bot :
    LieModule.conformalBlocks ℚ ℚ (L := fun _ : Fin 1 => Module.End ℚ ℚ) (fun _ => stdAct)
      (fun _ => ℚ) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  apply PiTensorProduct.ext
  refine MultilinearMap.ext fun v => ?_
  have h := hφ 1 v
  simp only [Fin.sum_univ_one, Module.End.lie_apply, stdAct_apply, one_mul,
    Function.update_eq_self] at h
  simpa using h

/-- The invariant pairing of the standard line with its dual is a nonzero conformal block. -/
theorem pairing_mem_conformalBlocks :
    pairing ∈ LieModule.conformalBlocks ℚ ℚ (L := fun _ : Fin 2 => Module.End ℚ ℚ) stdDualAct
      (fun _ => ℚ) ∧ pairing ≠ 0 := by
  refine ⟨fun ξ v => ?_, fun h => ?_⟩
  · simp only [Fin.sum_univ_two, pairing_tprod, stdDualAct]
    simp [stdAct_apply, negLie_apply]
    ring
  · have := congrArg (fun φ => φ (PiTensorProduct.tprod ℚ (fun _ => (1 : ℚ)))) h
    simp [pairing_tprod] at this

namespace TopCat.FramedLoop

variable {S : TopCat.{0}} (γ : FramedLoop S)

/-- The incoming and outgoing copies `S × {0}` and `S × {1}` of the surface are disjoint. -/
theorem bottom_ne_top (s s' : S) : γ.bottom s ≠ γ.top s' := by
  intro h
  have : ((0 : unitInterval) : ℝ) = ((1 : unitInterval) : ℝ) :=
    congrArg (fun m : γ.complement => ((m.1.2 : unitInterval) : ℝ)) h
  norm_num at this

/-- The loop `γ × {1/2}` itself is removed: the modification happens along `γ`. -/
theorem loop_not_mem_complement (θ : Real.Angle) (m : γ.complement)
    (h : m.1.1 = γ.tube (θ, 0)) : ((m.1.2 : unitInterval) : ℝ) ≠ 1 / 2 := by
  intro h2
  exact m.2 ⟨θ, 0, h.symm, by rw [h2]; norm_num⟩

/-- The boundary torus lies strictly between the two copies of `S` (its height is in
`[1/4, 3/4]`). -/
theorem torus_height_mem (p : Real.Angle × Real.Angle) :
    (((γ.torus p).1.2 : unitInterval) : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  have := Real.Angle.cos_sq_add_sin_sq p.2
  have e : (((γ.torus p).1.2 : unitInterval) : ℝ) = 1 / 2 + Real.Angle.sin p.2 / 4 := rfl
  rw [e]
  constructor <;> nlinarith [sq_nonneg (Real.Angle.cos p.2)]

/-- The boundary torus is embedded in the complement: `γ.torus` is injective. -/
theorem torus_injective : Function.Injective γ.torus := by
  rintro ⟨θ, φ⟩ ⟨θ', φ'⟩ h
  have h1 : γ.tube (θ, Real.Angle.cos φ / 4) = γ.tube (θ', Real.Angle.cos φ' / 4) :=
    congrArg (fun m : γ.complement => m.1.1) h
  have h2 : (1 / 2 + Real.Angle.sin φ / 4 : ℝ) = 1 / 2 + Real.Angle.sin φ' / 4 :=
    congrArg (fun m : γ.complement => ((m.1.2 : unitInterval) : ℝ)) h
  obtain ⟨rfl, hc⟩ := Prod.ext_iff.1 (γ.isOpenEmbedding.injective h1)
  have hc' : Real.Angle.cos φ = Real.Angle.cos φ' := by
    have := congrArg (· * 4) hc
    simpa only [div_mul_cancel₀ _ (four_ne_zero' ℝ)] using this
  have hs : Real.Angle.sin φ = Real.Angle.sin φ' := by linarith
  rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.1 hc' with e | e
  · exact Prod.ext rfl e
  · rcases Real.Angle.sin_eq_iff_eq_or_add_eq_pi.1 hs with e' | e'
    · exact Prod.ext rfl e'
    · rw [e, neg_add_cancel] at e'
      exact absurd e'.symm Real.Angle.pi_ne_zero

section Correspondence

open AlgebraicGeometry CartesianMonoidalCategory

variable {C : Type*} [Category C] (G : C ⥤ GrpCat.{0})

/-- The outgoing leg of the correspondence is restriction to the top copy `S × {1}`. -/
theorem verlindeLoopCorrespondence_snd :
    γ.verlindeLoopCorrespondence G ≫ snd _ _ = bettiLocalSystems.restrict G γ.top :=
  lift_snd _ _

/-- The incoming legs of the correspondence are restriction to the boundary torus and to the
bottom copy `S × {0}`. -/
theorem verlindeLoopCorrespondence_fst_snd :
    γ.verlindeLoopCorrespondence G ≫ fst _ _ ≫ snd _ _ =
      bettiLocalSystems.restrict G γ.bottom := by
  rw [TopCat.FramedLoop.verlindeLoopCorrespondence, lift_fst_assoc, lift_snd]

end Correspondence

end TopCat.FramedLoop

namespace AlgebraicGeometry.bettiLocalSystems

variable {C : Type*} [Category C] (G : C ⥤ GrpCat.{0})

/-- Restriction is functorial: restricting along `g ∘ f` is restricting along `g`, then `f`. -/
theorem restrict_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    restrict G (g.comp f) = restrict G g ≫ restrict G f := by
  ext c : 2
  exact Cat.Hom.ext (by
    change (Functor.whiskeringLeft _ _ _).obj (FundamentalGroupoid.map (g.comp f)) = _
    rw [FundamentalGroupoid.map_comp]
    rfl)

/-- Local systems on a point: the groupoid of `c`-points of `Loc_Ǧ(pt)` is the classifying
groupoid `BǦ(c) = pt // Ǧ(c)`. -/
theorem nonempty_punit_equiv (c : C) :
    Nonempty ((bettiLocalSystems G PUnit.{1}).obj c ≌ ActionCategory (G.obj c) PUnit.{1}) :=
  ⟨(Equivalence.congrLeft FundamentalGroupoid.punitEquivDiscretePUnit.{0, 0}).trans Functor.equiv⟩

end AlgebraicGeometry.bettiLocalSystems

namespace CategoryTheory.Abelian

open ZeroObject

/-- A zero object is never very unstable (both summands must be nonzero). -/
theorem not_isVeryUnstable_of_isZero {C : Type*} [Category C] [Abelian C] {M : C} (hM : IsZero M) :
    ¬ IsVeryUnstable M := by
  rintro ⟨M₁, M₂, h₁, -, ⟨e⟩, -⟩
  apply h₁
  rw [IsZero.iff_id_eq_zero, ← biprod.inl_fst (X := M₁) (Y := M₂),
    (hM.of_iso e.symm).eq_of_tgt biprod.inl 0, zero_comp]

/-- The zero `𝒪_X`-module is not very unstable. -/
theorem not_isVeryUnstable_zero_modules (X : AlgebraicGeometry.Scheme.{0}) :
    ¬ IsVeryUnstable (0 : X.Modules) :=
  not_isVeryUnstable_of_isZero (isZero_zero _)

/-- Over `Spec ℚ` (vector spaces) `ℚ ⊕ ℚ` is very unstable: every extension of `ℚ` by `ℚ` splits. -/
theorem isVeryUnstable_rat_biprod :
    IsVeryUnstable (ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ) := by
  have hnz : ¬ IsZero (ModuleCat.of ℚ ℚ) := by
    rw [ModuleCat.isZero_of_iff_subsingleton]; exact not_subsingleton ℚ
  refine ⟨_, _, hnz, hnz, ⟨Iso.refl _⟩, fun S hS _ _ => ?_⟩
  have hinj : Function.Injective S.f := (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective S.f.hom (LinearMap.ker_eq_bot.2 hinj)
  exact ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact (ModuleCat.ofHom g)
    (by ext x; simpa using LinearMap.congr_fun hg x) hS.epi_g⟩

/-- A line (an indecomposable object) is not very unstable. -/
theorem not_isVeryUnstable_rat : ¬ IsVeryUnstable (ModuleCat.of ℚ ℚ) := by
  rintro ⟨M₁, M₂, h₁, h₂, ⟨e⟩, -⟩
  rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at h₁ h₂
  obtain ⟨a, ha⟩ := exists_ne (0 : M₁)
  obtain ⟨b, hb⟩ := exists_ne (0 : M₂)
  let L : ℚ ≃ₗ[ℚ] M₁ × M₂ := (e ≪≫ ModuleCat.biprodIsoProd M₁ M₂).toLinearEquiv
  have hx : L.symm (a, 0) ≠ 0 := by
    intro h; apply ha; simpa using congrArg (fun z => (L z).1) h
  have key : (L.symm (0, b) / L.symm (a, 0)) • L.symm (a, 0) = L.symm (0, b) := by
    rw [smul_eq_mul, div_mul_cancel₀ _ hx]
  have := congrArg (fun z => (L z).2) key
  simp only [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, Prod.smul_mk, smul_zero] at this
  exact hb this.symm

end CategoryTheory.Abelian

