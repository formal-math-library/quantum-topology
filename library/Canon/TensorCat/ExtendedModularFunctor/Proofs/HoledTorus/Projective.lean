/-
Homeomorphisms of surfaces act projectively in a modular functor.
-/
import Canon.TensorCat.ExtendedModularFunctor

/-!
# The projective action of homeomorphisms

The morphism of integer `0` with a given homeomorphism in its class composes like the
homeomorphisms, up to a nonzero scalar which does not depend on the labels.

## Main results

* `StatementNotions.HoledTorus.map_weight`: the integer acts by a power of the anomaly.
* `StatementNotions.HoledTorus.exists_map_trans`: composites.
-/

open CategoryTheory MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface

universe v u

noncomputable section

namespace StatementNotions.HoledTorus

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (SimpleClass C)} (τ : ExtendedModularFunctor C θ hθ hC)
  {S T U : ParametrizedSurface}

/-- The integer of a morphism acts by a power of the anomaly. -/
theorem map_weight {σ : S.index ≃ T.index} (h : Quot (Isotopic (σ := σ))) (n : ℤ)
    (l : T.index → C) (x : (τ.space S).obj fun i => l (σ i)) :
    τ.map ⟨σ, h, n⟩ l x = ((τ.anomaly ^ n : ℂˣ) : ℂ) • τ.map ⟨σ, h, 0⟩ l x := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, one_smul]
  | succ n ih =>
    rw [zpow_add_one, mul_comm, Units.val_mul, mul_smul, ← ih]
    exact τ.map_addWeight ⟨σ, h, n⟩ l x
  | pred n ih =>
    have h1 := τ.map_addWeight ⟨σ, h, -n - 1⟩ l x
    rw [sub_add_cancel, ih] at h1
    rw [zpow_sub_one, mul_comm, Units.val_mul, mul_smul, h1, smul_smul, Units.inv_mul, one_smul]

/-- The morphism of integer `0` given by a homeomorphism. -/
abbrev ofHomeo {σ : S.index ≃ T.index} (h : DiscHomeo σ) : Morphism S T :=
  ⟨σ, Quot.mk _ h, 0⟩

/-- **Composites act as composites** up to a nonzero scalar. -/
theorem exists_map_trans {σ : S.index ≃ T.index} {ρ : T.index ≃ U.index} (h : DiscHomeo σ)
    (k : DiscHomeo ρ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ (l : U.index → C)
      (x : (τ.space S).obj fun i => l (ρ (σ i))),
      τ.map (ofHomeo ⟨h.1.trans k.1, h.2.trans k.2⟩) l x =
        c • τ.map (ofHomeo k) l (τ.map (ofHomeo h) (fun j => l (ρ j)) x) := by
  let a : ℂˣ := τ.anomaly ^ ((ofHomeo k).comp (ofHomeo h)).weight
  refine ⟨_, a⁻¹.ne_zero, fun l x => ?_⟩
  have h1 : τ.map ((ofHomeo k).comp (ofHomeo h)) l x =
      (a : ℂ) • τ.map (ofHomeo ⟨h.1.trans k.1, h.2.trans k.2⟩) l x :=
    map_weight τ (Quot.mk _ ⟨h.1.trans k.1, h.2.trans k.2⟩) _ l x
  have h2 := congrArg (((a⁻¹ : ℂˣ) : ℂ) • ·) ((τ.map_comp (ofHomeo k) (ofHomeo h) l x).symm.trans h1)
  exact (h2.trans ((smul_smul _ _ _).trans ((congrArg (· • _) a.inv_mul).trans (one_smul _ _)))).symm

/-- Homeomorphisms which correspond under a third one have actions which do, up to a nonzero
scalar. -/
theorem exists_map_conj {σ : S.index ≃ T.index} (k : DiscHomeo σ)
    (h : DiscHomeo (_root_.Equiv.refl S.index)) (h' : DiscHomeo (_root_.Equiv.refl T.index))
    (e : h.1.trans k.1 = k.1.trans h'.1) : ∃ c : ℂ, c ≠ 0 ∧ ∀ (l : T.index → C)
      (x : (τ.space S).obj fun i => l (σ i)), τ.map (ofHomeo k) l (τ.map (ofHomeo h) _ x) =
        c • τ.map (ofHomeo h') l (τ.map (ofHomeo k) l x) := by
  obtain ⟨c, hc, h1⟩ := exists_map_trans τ h k
  obtain ⟨d, hd, h2⟩ := exists_map_trans τ k h'
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, fun l x => ?_⟩
  have e' : (⟨h.1.trans k.1, h.2.trans k.2⟩ : DiscHomeo σ) = ⟨k.1.trans h'.1, k.2.trans h'.2⟩ :=
    Subtype.ext e
  have h3 : c • τ.map (ofHomeo k) l (τ.map (ofHomeo h) _ x) =
      d • τ.map (ofHomeo h') l (τ.map (ofHomeo k) l x) :=
    (h1 l x).symm.trans ((congrArg (fun m => τ.map (ofHomeo m) l x) e').trans (h2 l x))
  exact (inv_smul_smul₀ hc _).symm.trans ((congrArg (c⁻¹ • ·) h3).trans (smul_smul _ _ _))

end StatementNotions.HoledTorus

end
