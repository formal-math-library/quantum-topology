/-
The marked classes of a composite, and their parities.
-/
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.MarkedFamily

/-!
# Marked classes of composites

A map of marked surfaces followed by a map into a collared surface sends the marked classes to
combinations of those of the second map; a map of the collared surface carries the classes of a
map to those of the composite. So the parity of the pairing at a vector is carried along.

## Main results

* `StableMappingClass.exists_hom_markedSum_comp`: the classes of a composite, by a homomorphism
  of exponent vectors;
* `StableMappingClass.markedSum_pushClass`: the classes of a pushed map;
* `StableMappingClass.qval_markedForm`: the parity at a vector depends only on its class.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff

namespace StableMappingClass

open StableMappingClass.Torelli (HandleFree)

open BirmanCraggs
open Surface.Johnson (Homology expo)
open Path.Homotopic.Quotient (mk)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (i : C(Y, F)) (j : C(X, Y)) {x₀ : X} {y₀ : Y} {g n : ℕ}

/-- The class of a loop under a composite is that of its image, joined to a base point. -/
theorem markedClass_comp (γ : Path y₀ (j x₀)) (p : Path x₀ x₀) :
    markedClass (i.comp j) x₀ (FundamentalGroup.fromPath (mk p)) =
      markedClass i y₀
        (FundamentalGroup.fromPath (mk ((γ.trans (p.map j.continuous)).trans γ.symm))) := by
  rw [markedClass_mk, markedClass_mk]
  refine congrArg Multiplicative.ofAdd (pathLatticeClass_ext fun k => ?_)
  rw [cast_pathLatticeClass, turnAlong_trans, turnAlong_trans, turnAlong_symm]
  have h : turnAlong (k.comp i) (p.map j.continuous) = turnAlong (k.comp (i.comp j)) p :=
    congrArg Canon.pathTurn (funext fun t => rfl)
  rw [h]
  ring

/-- The class of every loop of a composite is the class of a loop of the second map. -/
theorem exists_markedClass_comp [PathConnectedSpace Y] (a : FundamentalGroup X x₀) :
    ∃ b, markedClass (i.comp j) x₀ a = markedClass i y₀ b := by
  induction a using Quotient.inductionOn with | _ p =>
  exact ⟨_, markedClass_comp i j (PathConnectedSpace.somePath y₀ (j x₀)) p⟩

/-- The marked classes of a composite are combinations of those of the second map. -/
theorem exists_hom_markedSum_comp [PathConnectedSpace Y] (μ : FundamentalGroup X x₀ ≃* HandleFree g)
    (ν : FundamentalGroup Y y₀ ≃* HandleFree n) :
    ∃ P : Homology g →+ Homology n,
      ∀ v : Homology g, markedSum (i.comp j) μ ⇑v = markedSum i ν ⇑(P v) := by
  choose b hb using fun y => exists_markedClass_comp (y₀ := y₀) i j (μ.symm (FreeGroup.of y))
  refine ⟨(Finsupp.linearCombination ℤ fun y => expo (ν (b y))).toAddMonoidHom, fun v => ?_⟩
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [Finsupp.coe_add, hu, hw]
  | single y k =>
    rw [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, Finsupp.coe_smul,
      map_zsmul, ← markedClass_eq_sum, ← hb, ← Finsupp.smul_single_one, Finsupp.coe_smul,
      map_zsmul, Finsupp.single_eq_pi_single, markedSum_single]
    rfl

/-- A map of the collared surface carries the classes of a map to those of the composite. -/
theorem markedSum_pushClass (Φ : C(F, F)) (μ : FundamentalGroup Y y₀ ≃* HandleFree g)
    (v : Idx g → ℤ) : markedSum (Φ.comp i) μ v = pushClass Φ (markedSum i μ v) := by
  have h : ∀ a, Multiplicative.toAdd (markedClass (Φ.comp i) y₀ a) =
      pushClass Φ (Multiplicative.toAdd (markedClass i y₀ a)) := fun a => by
    induction a using Quotient.inductionOn with | _ p =>
    exact Subtype.ext (DFunLike.ext _ _ fun k => rfl)
  rw [markedSum_apply, markedSum_apply, map_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [map_zsmul, markedFamily, markedFamily, h]

variable [T2Space F] (c : Canon.LayerCollar F)

omit [T2Space F] in
/-- The parity of the pairing of a combination with itself. -/
theorem qval_markedForm (μ : FundamentalGroup Y y₀ ≃* HandleFree g) (v : Idx g → ℤ) :
    qval (markedForm i μ c) v = (levelPairing c (markedSum i μ v) (markedSum i μ v) : ZMod 2) := by
  rw [levelPairing_markedSum]
  rfl

end StableMappingClass
