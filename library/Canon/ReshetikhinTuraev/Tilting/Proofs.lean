import Canon.Bridge.Proofs.QuantumGroup.UnitaryModel
import Canon.Bridge.Proofs.ReshetikhinTuraev.LevelInvariant
import Canon.Bridge.Proofs.TensorCat.Unitary
import Canon.ReshetikhinTuraev.Tilting.Proofs.LevelQuotient
import Canon.ReshetikhinTuraev.Tilting.Statements

/-!
# The modular categories of quantum groups and their invariants of 3-manifolds: proof

## Main results

* `ReshetikhinTuraev.isModular_and_isInvariant_tilting_quotient_proved`
-/

open QuantumGroup CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace ReshetikhinTuraev

/-- **Modularity of the quantum group categories, and their invariants of 3-manifolds.**

Route: the source quotes each step from the literature.

* Braiding, twist, modularity and the classes of simple objects are
  `exists_isModular_levelQuotient`, which is `Tilting.isModular_quotient_negligible_proved`
  (Bruguières' criterion) with `Tilting.isFusion_quotient_negligible_proved`.
* Unitarity: the category is braided equivalent to the level category of the other part of the library, whose
  unitarity and positive dimensions it inherits (`Tilting.exists_equivalence_levelCategory`,
  `TensorCat.exists_unitaryModular_model_of_other`).
* The invariant of a modular category:
  `Canon.Modular.exists_forall_isReshetikhinTuraevValue_iff` on connected manifolds, and its
  product over the components in `exists_invariant_and_stateSum_of_unitaryModel`, reached through
  `exists_invariant_and_stateSum_levelQuotient`; the 3-sphere has `w^(-1/2)` by
  `ReshetikhinTuraev.isInvariant_sphere_inv`.
* Turaev's theorem that the state sum is the product of the invariants of a manifold and of its
  reverse is `Canon.stateSum_eq_mul_of_isOrientedTriangulation`; with unitarity the second factor
  is the complex conjugate of the first (`Canon.exists_norm_sq_eq_stateSum_of_unitaryModel`).
* Departures: the invariant and the state sum are computed in the other part of the library and carried over,
  and positivity of the dimensions is that of `Tilting.sinWeylDim_pos_of_mem_levelWeights`. -/
theorem isModular_and_isInvariant_tilting_quotient_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ) (_hk : 1 ≤ k) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.rootLengthRatio * (k + C.dualCoxeterNumber) * C.index)))
    (w₀ : List I) (hw : C.IsLongestWord w₀) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, Tilting.isTilting C (s ^ C.index) M → Tilting.isTilting C (s ^ C.index) Mᘁ))
      (_ : (Tilting.isTilting C (s ^ C.index)).IsMonoidal)
      (_ : BraidedCategory (Tilting.isTilting C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory),
      let N := TensorIdeal.negligible ℂ (Tilting.isTilting C (s ^ C.index)).FullSubcategory
      (∀ (X Y : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (t : (X.obj ⊗ Y.obj).V),
        (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w₀ t) ∧
      (∀ (X : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (v : X.obj.V),
        (θ.hom.app X).hom v = RestrictedUq.twist C s X.obj.ρ w₀ v) ∧
      TensorCat.IsModular ℂ (TensorIdeal.Quotient.natIsoId N θ) ∧
      (∃ (U : Type 1) (_ : Category.{0} U) (_ : Preadditive U) (_ : Linear ℂ U)
          (_ : MonoidalCategory U) (_ : BraidedCategory U) (_ : TensorCat.IsFusion ℂ U)
          (_ : TensorCat.DaggerCategory U) (F : U ⥤ N.Quotient) (_ : F.Braided),
        TensorCat.IsUnitaryModular U ∧ F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ) ∧
      (∃ e : C.levelWeights k ≃ TensorCat.SimpleClass N.Quotient,
        ∀ x : C.levelWeights k,
          ∃ T : (Tilting.isTilting C (s ^ C.index)).FullSubcategory,
          Tilting.IsIndecomposableTilting C (s ^ C.index) (x : I → ℤ) T.obj ∧
          Nonempty ((e x).out ≅ N.quotientMonoidalFunctor.1.obj T)) ∧
      ∃ w : ℝ, 0 < w ∧
        (w : ℂ) = TensorCat.premodularDim ℂ (TensorIdeal.Quotient.natIsoId N θ) ∧
        (∀ z : ℂ, IsInvariant ℂ (TensorIdeal.Quotient.natIsoId N θ)
            ((√w : ℝ) : ℂ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
            (Manifold.sphereOrientation 3) z ↔ z = (((√w)⁻¹ : ℝ) : ℂ)) ∧
        ∀ M : BordismB.ClosedOrientedManifold 3,
          ∃ τ : ℂ,
            (∀ z : ℂ, IsInvariant ℂ (TensorIdeal.Quotient.natIsoId N θ)
              ((√w : ℝ) : ℂ) M.carrier M.orientation z ↔ z = τ) ∧
            (∀ M' : BordismB.ClosedOrientedManifold 3,
              M.orientation.Diffeomorphic M'.orientation →
                ∀ z : ℂ, IsInvariant ℂ (TensorIdeal.Quotient.natIsoId N θ)
                  ((√w : ℝ) : ℂ) M'.carrier M'.orientation z ↔ z = τ) ∧
            ∀ z : ℂ, StateSum.IsManifoldInvariant ℂ N.Quotient M.carrier M.orientation z ↔
              z = ((‖τ‖ ^ 2 : ℝ) : ℂ) := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  obtain ⟨_, _, _, θ, hβ, hθ, -, hsph, hmod, -, he⟩ := exists_isModular_levelQuotient C hC k s hs
  have hrib : Tilting.IsRibbonStructure C s (fun X Y => β_ X Y) θ :=
    (Tilting.isRibbonStructure_iff_forall_isLongestWord C s).2 fun w hw' X Y =>
      ⟨hβ w hw' X Y, hθ w hw' X⟩
  obtain ⟨U, _, _, _, _, _, _, _, _, _, _, F, _, hU, hpU, _, _, _⟩ :=
    Tilting.exists_equivalence_levelCategory hC k hs hrib
  exact ⟨inferInstance, inferInstance, inferInstance, θ, hβ w₀ hw, hθ w₀ hw, hmod,
    TensorCat.exists_unitaryModular_model_of_other hU F, he,
    exists_invariant_and_stateSum_levelQuotient hC hs hw (hβ w₀ hw) (hθ w₀ hw) hmod he hpU hU F⟩

end ReshetikhinTuraev
