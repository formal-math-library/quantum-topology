import Canon.RepresentationTheory.Lie.Localization.BeilinsonBernstein
import Canon.RepresentationTheory.Modular.Localization
import Canon.RepresentationTheory.Modular.Localization.Crystalline
import Canon.Geometry.Manifold.VectorBundle.Connection
import Canon.Geometry.Manifold.VectorBundle.Connection.LeviCivita
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.Topology.VectorBundle.Riemannian


noncomputable section

universe u w

open Bundle CategoryTheory
open scoped Manifold ContDiff TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section Bundles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

variable (I F V) in
def Bundle.verticalSpace (p : TotalSpace F V) : Submodule ℝ (TangentSpace (I.prod 𝓘(ℝ, F)) p) :=
  LinearMap.ker (mfderiv (I.prod 𝓘(ℝ, F)) I (TotalSpace.proj : TotalSpace F V → M) p).toLinearMap

namespace CovariantDerivative

def flatSections [VectorBundle ℝ F V] (cov : CovariantDerivative I F V) :
    Submodule ℝ (Π x : M, V x) where
  carrier := {σ | CMDiff ∞ (T% σ) ∧ cov σ = 0}
  zero_mem' := ⟨contMDiff_zeroSection ℝ V, cov.zero⟩
  add_mem' {σ τ} hσ hτ := ⟨hσ.1.add_section hτ.1, funext fun x => by
    rw [cov.isCovariantDerivativeOnUniv.add
      (hσ.1.mdifferentiableAt (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero,
        not_false_eq_true]))
      (hτ.1.mdifferentiableAt (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero,
        not_false_eq_true]))]
    simp only [hσ.2, Pi.zero_apply, hτ.2, add_zero]⟩
  smul_mem' c σ hσ := ⟨hσ.1.const_smul_section, funext fun x => by
    rw [cov.isCovariantDerivativeOnUniv.smul_const c
      (hσ.1.mdifferentiableAt (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero,
        not_false_eq_true]))]
    simp only [hσ.2, Pi.zero_apply, smul_zero]⟩

def horizontalSpace (cov : CovariantDerivative I F V) (p : TotalSpace F V) :
    Submodule ℝ (TangentSpace (I.prod 𝓘(ℝ, F)) p) :=
  Submodule.span ℝ {w | ∃ (σ : Π x : M, V x) (v : TangentSpace I p.proj), σ p.proj = p.2 ∧
    MDiffAt (T% σ) p.proj ∧ cov σ p.proj = 0 ∧
      mfderiv I (I.prod 𝓘(ℝ, F)) (fun y => TotalSpace.mk' F y (σ y)) p.proj v = w}

end CovariantDerivative

end Bundles

section Cotangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

def CovariantDerivative.cotangentJ0
    (cov : CovariantDerivative I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x))
    (p : TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)) :
    cov.horizontalSpace p →ₗ[ℝ] verticalSpace I (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x) p :=
  let ξ : E →L[ℝ] ℝ := p.2
  let ι : (E →L[ℝ] ℝ) → TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x) :=
    fun η => ⟨p.proj, η⟩
  let dπ := mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj p
  let dι := mfderiv 𝓘(ℝ, E →L[ℝ] ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ι ξ
  let T : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)
      p.proj).continuousLinearMapAt ℝ p.proj
  have hι : MDiffAt ι ξ := (mdifferentiableAt_totalSpace (f := ι) ..).2 ⟨mdifferentiableAt_const,
    T.mdifferentiableAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η =>
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)
        p.proj).continuousLinearMapAt_apply_of_mem ℝ (mem_baseSet_trivializationAt _ _ _) η).symm)⟩
  have hc : mfderiv 𝓘(ℝ, E →L[ℝ] ℝ) I (TotalSpace.proj ∘ ι) ξ = 0 := by
    rw [show TotalSpace.proj ∘ ι = fun _ => p.proj from rfl]
    exact mfderiv_const
  have key (a) : dπ (dι a) = 0 := congrArg (fun f => f a)
    ((mfderiv_comp (x := ξ) (Bundle.mdifferentiableAt_proj _) hι).symm.trans hc)
  { toFun := fun w => ⟨dι (innerSL ℝ (dπ w.1)), LinearMap.mem_ker.2 (key _)⟩
    map_add' := fun a b => Subtype.ext <| (congrArg (fun v => dι (innerSL ℝ v))
      (map_add dπ a.1 b.1)).trans ((congrArg dι (map_add (innerSL ℝ) _ _)).trans (map_add dι _ _))
    map_smul' := fun c a => Subtype.ext <| (congrArg (fun v => dι (innerSL ℝ v))
      (map_smul dπ c a.1)).trans ((congrArg dι ((map_smulₛₗ (innerSL ℝ) c _).trans
        (by rw [conj_trivial]; rfl))).trans (map_smul dι c _)) }

end Cotangent

namespace LieAlgebra

section CharFree

variable {k A L : Type u} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A] [LieRing L]
  [LieAlgebra k L] (α : L →ₗ⁅k⁆ Derivation k A A)
  (η : abstractCartan k L →ₗ[k] A ⊗[k] L) (l : Module.Dual k (abstractCartan k L))

instance : Ring (CartanDiffOp α) := @RingQuot.instRing (ActionEnveloping α) _ _

def envelopingToCartanDiffOp : UniversalEnvelopingAlgebra k L →ₐ[k] CartanDiffOp α :=
  UniversalEnvelopingAlgebra.lift k
    (((RingQuot.mkAlgHom k _ : ActionEnveloping α →ₐ[k] CartanDiffOp α).toLieHom).comp
      (ActionEnveloping.ofLieHom α))

abbrev cartanDiffOpLocalization :
    ModuleCat.{u} (UniversalEnvelopingAlgebra k L) ⥤ ModuleCat.{u} (CartanDiffOp α) :=
  ModuleCat.tensorInduction (envelopingToCartanDiffOp α).toRingHom

def cartanShift (h : abstractCartan k L) : CartanDiffOp α :=
  RingQuot.mkAlgHom k _ (ActionEnveloping.ofSection α (η h)) - algebraMap k (CartanDiffOp α) (l h)

abbrev CartanDiffOpAt : Type u :=
  RingQuot fun x y : CartanDiffOp α => ∃ h, x = RingQuot.mkAlgHom k _
    (ActionEnveloping.ofSection α (η h)) ∧ y = algebraMap k (CartanDiffOp α) (l h)

instance : Ring (CartanDiffOpAt α η l) := @RingQuot.instRing (CartanDiffOp α) _ _

section FixedCharacter

variable {Z G : Type*} [CommRing Z] [Algebra k Z] {Ad : G → L →ₗ⁅k⁆ L}
  (ι : Z →ₐ[k] UniversalEnvelopingAlgebra.harishChandraPart Ad) (ζ : Z →ₐ[k] k)
  (hζ : ∀ z ∈ RingHom.ker ζ, (RingQuot.mkAlgHom k _ : CartanDiffOp α →ₐ[k] CartanDiffOpAt α η l)
    (envelopingToCartanDiffOp α ((UniversalEnvelopingAlgebra.harishChandraPart Ad).val (ι z))) = 0)

def specializationToCartanDiffOpAt :
    Algebra.Specialization ((UniversalEnvelopingAlgebra.harishChandraPart Ad).val.comp ι) ζ →ₐ[k]
      CartanDiffOpAt α η l :=
  RingQuot.liftAlgHom k ⟨(RingQuot.mkAlgHom k _).comp (envelopingToCartanDiffOp α), by
    rintro _ _ ⟨z, hz, rfl, rfl⟩
    rw [pow_one] at hz
    rw [map_zero]
    exact hζ z hz⟩

abbrev fixedCharLocalization :
    ModuleCat.{u} (Algebra.Specialization
        ((UniversalEnvelopingAlgebra.harishChandraPart Ad).val.comp ι) ζ) ⥤
      ModuleCat.{u} (CartanDiffOpAt α η l) :=
  ModuleCat.tensorInduction (specializationToCartanDiffOpAt α η l ι ζ hζ).toRingHom

def fixedCharLocalizationLeftDerived
    [((fixedCharLocalization α η l ι ζ hζ).mapMinus ⋙ (CochainComplex.Minus.quasiIso
      (ModuleCat.{u} (CartanDiffOpAt α η l))).Q).HasLeftDerivedFunctor
        (CochainComplex.Minus.quasiIso (ModuleCat.{u} (Algebra.Specialization
          ((UniversalEnvelopingAlgebra.harishChandraPart Ad).val.comp ι) ζ)))] :
    (CochainComplex.Minus.quasiIso (ModuleCat.{u} (Algebra.Specialization
        ((UniversalEnvelopingAlgebra.harishChandraPart Ad).val.comp ι) ζ))).Localization ⥤
      (CochainComplex.Minus.quasiIso (ModuleCat.{u} (CartanDiffOpAt α η l))).Localization :=
  ((fixedCharLocalization α η l ι ζ hζ).mapMinus ⋙
    (CochainComplex.Minus.quasiIso _).Q).totalLeftDerived (CochainComplex.Minus.quasiIso _).Q
      (CochainComplex.Minus.quasiIso _)

end FixedCharacter

def genCharSubmodule (N : ModuleCat.{u} (CartanDiffOp α)) : Submodule (CartanDiffOp α) N where
  carrier := {n | ∀ (d : CartanDiffOp α) (h : abstractCartan k L), ∃ j : ℕ,
    cartanShift α η l h ^ j • d • n = 0}
  zero_mem' := by intro d h; exact ⟨0, by rw [smul_zero, smul_zero]⟩
  add_mem' {a b} ha hb := by
    intro d h
    obtain ⟨i, hi⟩ := ha d h
    obtain ⟨j, hj⟩ := hb d h
    refine ⟨i + j, ?_⟩
    have e (m n : ℕ) (c : N) : cartanShift α η l h ^ (m + n) • c =
        cartanShift α η l h ^ m • cartanShift α η l h ^ n • c := by rw [pow_add, mul_smul]
    rw [smul_add, smul_add, add_comm i j, e j i, hi, add_comm j i, e i j, hj, smul_zero, smul_zero,
      add_zero]
  smul_mem' c {n} hn := by
    intro d h
    simpa only [mul_smul] using hn (d * c) h

def genCharFunctor : ModuleCat.{u} (CartanDiffOp α) ⥤ ModuleCat.{u} (CartanDiffOp α) where
  obj N := ModuleCat.of _ (genCharSubmodule α η l N)
  map {N _} f := ModuleCat.ofHom <| LinearMap.codRestrict _
    (f.hom ∘ₗ (genCharSubmodule α η l N).subtype) fun n => by
      intro d h
      obtain ⟨j, hj⟩ := n.2 d h
      refine ⟨j, ?_⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype]
      rw [← map_smul, ← map_smul, hj, map_zero]
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

instance : (genCharFunctor α η l).Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

variable [HasDerivedCategory.{w} (ModuleCat.{u} (CartanDiffOp α))]

def genCharRightDerived :
    DerivedCategory.Plus (ModuleCat.{u} (CartanDiffOp α)) ⥤
      DerivedCategory.Plus (ModuleCat.{u} (CartanDiffOp α)) :=
  (genCharFunctor α η l).rightDerivedFunctorPlus

variable [(cartanDiffOpLocalization α).mapMinusQ.HasLeftDerivedFunctor
  (CochainComplex.Minus.quasiIso (ModuleCat.{u} (UniversalEnvelopingAlgebra k L)))]

def cartanDiffOpLocalizationLeftDerived :
    (CochainComplex.Minus.quasiIso (ModuleCat.{u} (UniversalEnvelopingAlgebra k L))).Localization ⥤
      DerivedCategory (ModuleCat.{u} (CartanDiffOp α)) :=
  (cartanDiffOpLocalization α).mapMinusQ.totalLeftDerived (CochainComplex.Minus.quasiIso _).Q
    (CochainComplex.Minus.quasiIso _)

def genCharLocalization :
    (DerivedCategory.TStructure.t.plus.inverseImage
        (cartanDiffOpLocalizationLeftDerived α)).FullSubcategory ⥤
      DerivedCategory.Plus (ModuleCat.{u} (CartanDiffOp α)) :=
  DerivedCategory.TStructure.t.plus.lift
    (ObjectProperty.ι _ ⋙ cartanDiffOpLocalizationLeftDerived α) (fun M => M.2) ⋙
    genCharRightDerived α η l

end CharFree

end LieAlgebra
