/-
A theory with the invariants of a level as closed values, from their positivity.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.TheoryExistence
import Canon.Bridge.Proofs.ReshetikhinTuraev.TimesCircle.Level
import Canon.Bridge.Proofs.TQFT.Reconstruction.Classification
import Canon.Bridge.Proofs.TQFT.Reconstruction.Generator
import Canon.Verlinde.ChernSimons.Proofs.NumberNat

/-!
# A theory with the invariants of a level as closed values

Once the numbers of closed classes of weighted bordisms of a unitary modular category with
positive dimensions are reflection positive, the category of a level gives a theory on extended
surfaces with its invariants as the numbers of closed bordisms of weight zero and numbers of the
same absolute values for all weights: self-dual surfaces of every genus exhaust all extended
surfaces and the values of their loops, the products with the circle, are the Verlinde numbers.

## Main results

* `Verlinde.exists_extendedTQFT_of_positive`: the theory.
-/

noncomputable section

open QuantumGroup CategoryTheory MonoidalCategory BordismB
open scoped Manifold ContDiff ComplexConjugate

namespace Verlinde

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ} {s : ℂˣ}
  [BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
  [RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
  [Limits.HasFiniteBiproducts (Tilting.quantumGroupCategory C (s ^ C.index))]
  [Finite (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)))]
  {θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
    𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))} {w : ℝ}

/-- **A theory with the invariants of a level as closed values.**  If in every unitary modular
category with positive dimensions the phased values of the closed classes are positive at every
extended surface, then the category of a level has a theory whose numbers of weight zero are the
invariants and whose absolute values do not depend on the weight. -/
theorem exists_extendedTQFT_of_positive (hC : C.IsSimple)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ) (hmod : TensorCat.IsModular ℂ θ)
    (hw0 : 0 < w) (hw : (w : ℂ) = TensorCat.premodularDim ℂ θ)
    (hpos : ∀ (U : Type 1) [Category.{0} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
      [MonoidalPreadditive U] [MonoidalLinear ℂ U] [RigidCategory U] [BraidedCategory U]
      [Canon.RibbonCategory U] [Canon.IsModularCategory ℂ U] [Finite (Canon.SimpleClass U)],
      Canon.IsUnitary U → Canon.HasPositiveDimensions U →
      ∀ (D : ℝ) (c : ℂ) (τ : (𝟙_ Canon.ExtendedSurface ⟶ 𝟙_ Canon.ExtendedSurface) → ℂ),
        0 < D → (D : ℂ) ^ 2 = Canon.sphericalDim ℂ U → c = (D : ℂ) / Canon.gaussSumInv ℂ U →
        c * conj c = 1 →
        (∀ (W : Canon.Bordism Canon.ExtendedSurface.empty.surface
              Canon.ExtendedSurface.empty.surface) (n : ℤ) (M : Canon.ClosedOrientedManifold 3)
            (κ : M.carrier ≃ₘ^∞⟮𝓡 3, Canon.collarModel 2⟯ W.carrier),
          Canon.IsOrientationPreserving M.orientation W.orientation κ → ∀ x,
            Canon.IsMultiplicativeReshetikhinTuraevValue ℂ U (D : ℂ) M x →
              τ ((⟨W, n⟩ : Canon.WeightedBordism Canon.ExtendedSurface.empty
                Canon.ExtendedSurface.empty).homMk) = c ^ n * x) →
        τ (𝟙 _) = 1 → (∀ f g, τ (f ≫ g) = τ f * τ g) →
        (∀ f, τ (Canon.ExtendedSurface.dag f) = conj (τ f)) →
        ∀ A, Canon.ExtendedSurface.reversal.IsPositive τ A) :
    ∃ (V : ExtendedSurface → ModuleCat.{0} ℂ) (Z : ExtendedTQFTB fun S => V S),
      (∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, X.weight = 0 →
        ReshetikhinTuraev.IsInvariant ℂ θ ((√w : ℝ) : ℂ) X.toBordismB.carrier
          X.toBordismB.orientation (Z.unit (Z.map X (Z.unit.symm 1)))) ∧
      ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty,
        ‖Z.unit (Z.map X (Z.unit.symm 1))‖ =
          ‖Z.unit (Z.map (⟨X.toBordismB, 0⟩ : ExtendedBordismB ExtendedSurface.empty
            ExtendedSurface.empty) (Z.unit.symm 1))‖ := by
  obtain ⟨U, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, i₁₁, c, τ, hU, hpU, hdim, hc, hcc, hval,
    hphase, hid, hcomp, hdag, hinv⟩ :=
    ReshetikhinTuraev.exists_closedClassValue_quantumGroupCategory C hC k s hs hθ hmod hw0 hw
  obtain ⟨X, cup, hX⟩ := Canon.ExtendedSurface.exists_generators
  choose hconn htype heuler hbraid hzig W hW0 hWclass hWprod using hX
  choose n hn using exists_natCast_eq_number hC hs hθ hmod
  refine ReshetikhinTuraev.exists_extendedTQFT_of_positive hcc τ hphase hid hcomp hdag hinv
    (hpos U hU hpU _ c τ (Real.sqrt_pos.2 hw0) hdim hc hcc hval hid hcomp hdag) X cup
    (fun g => ⟨hbraid g, hzig g⟩) (fun A => ?_) n fun g => ?_
  · obtain ⟨L, e, -⟩ := Canon.ExtendedSurface.exists_unitary_iso_nest X
      (fun g => ⟨hconn g, heuler g⟩) A
    exact ⟨L, ⟨e⟩⟩
  · rw [← hWclass g, hn g]
    exact eq_number_of_isInvariant_closedBordism hC hs hθ hw (hinv (W g) (hW0 g)) (htype g)
      (hWprod g)

end Verlinde

end
