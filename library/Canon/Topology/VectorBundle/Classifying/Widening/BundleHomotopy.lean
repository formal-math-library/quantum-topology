import Canon.Topology.VectorBundle.Classifying
import Mathlib.Topology.Instances.ZMod


namespace BundleHomotopyWidening

open Bundle

def zmodPointMap (b : unitInterval) :
    BundleMap (ZMod 2) (ZMod 2) (Trivial Unit (ZMod 2)) (ZMod 2) (Trivial unitInterval (ZMod 2))
    where
  baseMap _ := b
  fiberEquiv _ := LinearEquiv.refl (ZMod 2) (ZMod 2)
  continuous_toFun := by
    refine (Trivial.isInducing_toProd unitInterval (ZMod 2)).continuous_iff.2 ?_
    show Continuous fun x : TotalSpace (ZMod 2) (Trivial Unit (ZMod 2)) => (b, x.snd)
    exact continuous_const.prodMk
      (continuous_snd.comp (Trivial.isInducing_toProd Unit (ZMod 2)).continuous)

theorem zmodPointMap_zero_homotopic_one :
    zmodPointMap 0 ≠ zmodPointMap 1 ∧ (zmodPointMap 0).Homotopic (zmodPointMap 1) := by
  refine ⟨fun h => ?_, ⟨⟨zmodPointMap, rfl, rfl, ?_⟩⟩⟩
  · have h' := congrArg (fun g : BundleMap (ZMod 2) (ZMod 2) (Trivial Unit (ZMod 2)) (ZMod 2)
      (Trivial unitInterval (ZMod 2)) => g.baseMap ()) h
    exact zero_ne_one (α := ℝ) (congrArg Subtype.val h')
  · refine (Trivial.isInducing_toProd unitInterval (ZMod 2)).continuous_iff.2 ?_
    show Continuous fun p : TotalSpace (ZMod 2) (Trivial Unit (ZMod 2)) × unitInterval =>
      (p.2, p.1.snd)
    exact continuous_snd.prodMk (continuous_snd.comp
      ((Trivial.isInducing_toProd Unit (ZMod 2)).continuous.comp continuous_fst))

theorem isEmpty_module_real_zmod_two : IsEmpty (Module ℝ (ZMod 2)) := by
  constructor
  intro inst
  have h2 : (2 : ℝ) • (1 : ZMod 2) = 0 := by
    rw [two_smul]
    decide
  have h1 : (1 : ZMod 2) = 0 := by
    calc (1 : ZMod 2) = ((2 : ℝ)⁻¹ * 2) • (1 : ZMod 2) := by
          rw [inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = 0 := by rw [mul_smul, h2, smul_zero]
  exact absurd h1 (by decide)

theorem isEmpty_module_real_target (b : unitInterval) :
    IsEmpty (Module ℝ (Trivial unitInterval (ZMod 2) b)) :=
  isEmpty_module_real_zmod_two

theorem homotopic_refl_tautological {B F : Type*} {E : B → Type*} [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)] {n : ℕ}
    (g : BundleMap ℝ F E (EuclideanSpace ℝ (Fin n)) (Grassmannian.Tautological ℝ RealInfinity n)) :
    g.Homotopic g :=
  ⟨⟨fun _ => g, rfl, rfl, g.continuous_toFun.comp continuous_fst⟩⟩

end BundleHomotopyWidening
