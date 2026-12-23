import Canon.Other.Proofs.Lemmas.Category.Pointed.Invertible
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Simple weight modules

A simple weight module has only scalar endomorphisms, the modules `V_α` for `α` outside the
integers are simple, and so are the products of simple modules with the periodicity objects.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {X Y : UnrolledWeightModule r}

/-- The weight submodule on a stable subspace. -/
def kerModule (f : X ⟶ Y) : UnrolledWeightModule r :=
  ⟨subModule (LinearMap.ker (linearMap f)) (action_mem_ker f),
    isWeightModule_subModule _ _ X.property⟩

/-- The inclusion of the kernel. -/
def kerInclusion (f : X ⟶ Y) : kerModule f ⟶ X :=
  ObjectProperty.homMk ⟨FGModuleCat.ofHom (LinearMap.ker (linearMap f)).subtype, fun _ => rfl⟩

lemma kerInclusion_comp (f : X ⟶ Y) : kerInclusion f ≫ f = 0 :=
  eq_of_linearMap_eq (LinearMap.ext fun x => x.2)

lemma injective_of_mono (f : X ⟶ Y) [Mono f] : Function.Injective (linearMap f) := by
  have h : kerInclusion f = 0 := (cancel_mono f).1 ((kerInclusion_comp f).trans zero_comp.symm)
  refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
  exact congrArg (fun g => linearMap g (⟨x, hx⟩ : LinearMap.ker (linearMap f))) h

lemma mono_of_injective {f : X ⟶ Y} (h : Function.Injective (linearMap f)) : Mono f :=
  ⟨fun _ _ e => eq_of_linearMap_eq (LinearMap.ext fun x =>
    h (LinearMap.congr_fun (congrArg linearMap e) x))⟩

/-- Schur's lemma: the endomorphisms of a simple weight module are scalars. -/
theorem hasScalarEnd_of_simple (X : UnrolledWeightModule r) [Simple X] : HasScalarEnd_o ℂ X := by
  have hX : Nontrivial X.obj := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact id_nonzero X (eq_of_linearMap_eq (LinearMap.ext fun x => Subsingleton.elim _ _))
  refine ⟨⟨fun a b hab => ?_, fun f => ?_⟩⟩
  · by_contra h
    refine id_nonzero X ((smul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 h))
    rw [sub_smul]
    exact sub_eq_zero.2 hab
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (linearMap f : Module.End ℂ X.obj)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  set g := f - c • 𝟙 X with hg
  have hgx : linearMap g x = 0 := by
    show linearMap f x - c • x = 0
    rw [hx.apply_eq_smul, sub_self]
  have : Mono (kerInclusion g) := mono_of_injective Subtype.val_injective
  have hne : kerInclusion g ≠ 0 := fun h => by
    have h1 := LinearMap.congr_fun (congrArg linearMap h)
      (⟨x, hgx⟩ : LinearMap.ker (linearMap g))
    exact hx.2 h1
  have := isIso_of_mono_of_nonzero hne
  have h0 : g = 0 := (cancel_epi (kerInclusion g)).1 ((kerInclusion_comp g).trans comp_zero.symm)
  exact (sub_eq_zero.1 (hg.symm.trans h0)).symm

/-- For `α` not an integer `V_α` is simple. -/
theorem simple_highestWeightModule {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    Simple (highestWeightModule r α) := by
  refine ⟨fun {Z} f _ => ⟨fun h h0 => ?_, fun hf => ?_⟩⟩
  · subst h0
    set e : Fin r → ℂ := Pi.single ⟨0, NeZero.pos r⟩ 1
    have hid : linearMap (inv (0 : Z ⟶ highestWeightModule r α) ≫
        (0 : Z ⟶ highestWeightModule r α)) e = e := by
      rw [IsIso.inv_hom_id]; rfl
    have h1 : (0 : Fin r → ℂ) = e := by
      rw [comp_zero] at hid
      exact hid
    simpa [e] using congrFun h1 ⟨0, NeZero.pos r⟩
  refine isIso_of_bijective ⟨injective_of_mono f, ?_⟩
  set p := LinearMap.range (linearMap f)
  let Q : UnrolledWeightModule r :=
    ⟨quotientModule p (action_mem_range f),
      isWeightModule_quotientModule p _ (highestWeightModule r α).property⟩
  let π : highestWeightModule r α ⟶ Q :=
    ObjectProperty.homMk ⟨FGModuleCat.ofHom p.mkQ, fun _ => rfl⟩
  by_cases hπ : π = 0
  · exact fun y => (Submodule.Quotient.mk_eq_zero p).1 (congrArg (fun g => linearMap g y) hπ)
  · refine absurd (eq_of_linearMap_eq (LinearMap.ext fun z => ?_)) hf
    refine injective_of_ne_zero (.inl hα) hπ ?_
    exact ((Submodule.Quotient.mk_eq_zero p).2 ⟨z, rfl⟩).trans (map_zero (linearMap π)).symm

/-- The product of a periodicity object with a simple module is simple. -/
theorem simple_periodicity_tensor (k : ℤ) (V : UnrolledWeightModule r) [Simple V] :
    Simple ((periodicity r).obj ⟨k⟩ ⊗ V) :=
  (isInvertibleObject_lineModule _).simple_tensor V

/-- The product of a periodicity object with a module with only scalar endomorphisms has only
scalar endomorphisms. -/
theorem hasScalarEnd_periodicity_tensor (k : ℤ) (V : UnrolledWeightModule r)
    [hV : HasScalarEnd_o ℂ V] :
    HasScalarEnd_o ℂ ((periodicity r).obj ⟨k⟩ ⊗ V) := by
  have h : IsInvertibleObject ((periodicity r).obj ⟨k⟩) := isInvertibleObject_lineModule _
  have e : ∀ c : ℂ, c • 𝟙 ((periodicity r).obj ⟨k⟩ ⊗ V) =
      (periodicity r).obj ⟨k⟩ ◁ (c • 𝟙 V) := fun c => by
    rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
  refine ⟨⟨fun a b hab => hV.bijective_smul_id.1 (h.whiskerLeft_injective ?_), fun f => ?_⟩⟩
  · simpa only [e] using hab
  · obtain ⟨g, rfl⟩ := h.exists_whiskerLeft_eq f
    obtain ⟨c, rfl⟩ := hV.bijective_smul_id.2 g
    exact ⟨c, e c⟩

end Canon.UnrolledWeightModule
