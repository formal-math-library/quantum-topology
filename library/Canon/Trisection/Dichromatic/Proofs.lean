/-
Proof that trisection invariants of dichromatic Hopf triplets are dichromatic invariants.
-/
import Canon.Trisection.Dichromatic.Proofs.Assembly
import Canon.Trisection.Dichromatic.Statements
import Canon.Trisection.Proofs.EulerChar
import Canon.Trisection.Proofs.Move.Balanced

/-!
# Trisection invariants and dichromatic invariants: proof

## Main results

* `Trisection.invariantValue_doubleTriplet_eq_dichromatic_proved`
-/

open CategoryTheory HandleCalculus
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Trisection

/-- **Trisection invariants of dichromatic Hopf triplets are dichromatic invariants**, proved.

Route: a balanced diagram of every manifold is `HandleCalculus.exists_balanced_diagram` (a
trisection from a handle decomposition, stabilised in each type), in place of the citation of Gay
and Kirby.  The dichromatic invariant of Bärenz and Barrett is
`Dichromatic.existsUnique_isInvariant_proved`; it is the value of every node of a Morse function
(`HandleCalculus.hasNodeValue_restrictWeight_of_isInvariant`).  In place of the surgery link that
Gay and Kirby read from a trisection diagram, a diagram of the manifold gives a node whose level
carries its curves (`HandleCalculus.exists_node_of_isDiagramOf`); the bracket is read on a surgery
presentation of this level with the curves of the third colour
(`HandleCalculus.exists_levelPresentation`), and `HandleCalculus.bracket_eq_mul_of_nodeValue`
counts the handles.  The properties of the double and of its morphisms are
`HandleCalculus.double_restrictions`, `HandleCalculus.isPivotalFunctor_restrict_twistPivotal`,
`HandleCalculus.doubleTriplet_exists_pos` and `HandleCalculus.exists_quasitriangular_morphism`.
The two invariants are compared by `HandleCalculus.bracket_eq_mul_of_isInvariant` and
`HandleCalculus.dichromatic_comparison_of_bracket`. -/
theorem invariantValue_doubleTriplet_eq_dichromatic_proved {H : Type} [Ring H] [HopfAlgebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] :
    (∃! e : H, Hopf.IsLeftIntegral ℂ e ∧ Hopf.IsRightIntegral ℂ e ∧
      Coalgebra.counit (R := ℂ) e = 1) ∧
    (Hopf.IsLeftIntegralOn ℂ (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) ∧
      Hopf.IsRightIntegralOn ℂ (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H)) ∧
    ∀ e : H, Hopf.IsLeftIntegral ℂ e → Hopf.IsRightIntegral ℂ e →
      Coalgebra.counit (R := ℂ) e = 1 →
    let eD : Hopf.DrinfeldDouble ℂ H :=
      Hopf.DrinfeldDouble.dualInclusion ℂ H (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) *
        Hopf.DrinfeldDouble.inrBialgHom ℂ H e
    ∃ hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
        (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)),
      letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
        (Hopf.FDRep.ribbonCategory hv).1.1
      let θ : 𝟭 (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) ≅
          𝟭 (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := (Hopf.FDRep.ribbonCategory hv).1.2
      ∃ hD : TensorCat.IsPremodular ℂ θ,
      (∀ {K : Type} [Ring K] [HopfAlgebra ℂ K] [FiniteDimensional ℂ K] [IsSemisimpleRing K]
        (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K),
        (let φ₁ : Module.Dual ℂ H →ₗ[ℂ] K :=
            (φ : Hopf.DrinfeldDouble ℂ H →ₗ[ℂ] K) ∘ₗ Hopf.DrinfeldDouble.dualInclusion ℂ H
         (∀ l l' : Module.Dual ℂ H,
            φ₁ (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map l l' ∘ₗ Coalgebra.comul) =
              φ₁ l * φ₁ l') ∧
          φ₁ (Coalgebra.counit (R := ℂ) (A := H)) = 1 ∧
          (∀ (l : Module.Dual ℂ H) (t : Module.Dual ℂ H ⊗[ℂ] Module.Dual ℂ H),
            (∀ a b : H, TensorProduct.dualDistrib ℂ H H t (a ⊗ₜ[ℂ] b) = l (b * a)) →
              Coalgebra.comul (R := ℂ) (φ₁ l) = TensorProduct.map φ₁ φ₁ t) ∧
          (∀ l : Module.Dual ℂ H, Coalgebra.counit (R := ℂ) (φ₁ l) = l 1) ∧
          (∃ φ₂ : H →ₐc[ℂ] K, ∀ h, φ₂ h = φ (Hopf.DrinfeldDouble.inrBialgHom ℂ H h)) ∧
          ∀ (l : Module.Dual ℂ H) (h : H),
            φ (Hopf.DrinfeldDouble.dualInclusion ℂ H l *
                Hopf.DrinfeldDouble.inrBialgHom ℂ H h) =
              φ₁ l * φ (Hopf.DrinfeldDouble.inrBialgHom ℂ H h)) ∧
        (Hopf.IsLeftIntegralOn ℂ (LinearMap.trace ℂ K ∘ₗ LinearMap.mul ℂ K) ∧
          Hopf.IsRightIntegralOn ℂ (LinearMap.trace ℂ K ∘ₗ LinearMap.mul ℂ K)) ∧
        ∃ hK : Hopf.IsPivotalElem ℂ (1 : K),
          letI : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
          TensorCat.IsSphericalFusion ℂ (Hopf.FDRep ℂ K) ∧
          ∃ hM : (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K)).Monoidal,
          Hopf.FDRep.underlyingMap (Functor.LaxMonoidal.ε
              (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K))) = LinearMap.id ∧
          (∀ M N : Hopf.FDRep ℂ K, Hopf.FDRep.underlyingMap (Functor.LaxMonoidal.μ
              (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K)) M N) = LinearMap.id) ∧
          (letI : PivotalCategoryB (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
            TensorCat.twistPivotal θ hD.2.1;
           TensorCat.IsPivotalFunctor
              (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K))) ∧
          ∃ r : ℝ, 0 < r ∧
            (r : ℂ) = (Module.finrank ℂ H : ℂ) *
              LinearMap.trace ℂ K (LinearMap.mulLeft ℂ ((Module.finrank ℂ H : ℂ)⁻¹ • φ eD)) /
                (Module.finrank ℂ K : ℂ) ∧
            ∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
              ConnectedSpace X.carrier →
              (∃ T : Diagram, T.k 0 = T.k 1 ∧ T.k 1 = T.k 2 ∧ IsDiagramOf T X) ∧
              (∃ z : ℂ, Dichromatic.IsInvariant ℂ θ
                (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K))
                X.carrier X.orientation z) ∧
              ∀ T : Diagram, T.k 0 = T.k 1 → T.k 1 = T.k 2 → IsDiagramOf T X →
                (∃ z : ℂ, IsInvariantValue (Hopf.doubleTriplet φ).pairAB
                  (Hopf.doubleTriplet φ).pairBC (Hopf.doubleTriplet φ).pairCA T z) ∧
                ∀ z z' : ℂ, IsInvariantValue (Hopf.doubleTriplet φ).pairAB
                    (Hopf.doubleTriplet φ).pairBC (Hopf.doubleTriplet φ).pairCA T z →
                  Dichromatic.IsInvariant ℂ θ
                      (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K))
                      X.carrier X.orientation z' →
                    z = ((r ^ (((2 - AlgebraicTopology.eulerCharacteristic X.carrier : ℤ) : ℝ) / 3)
                      : ℝ) : ℂ) * z') ∧
      ∀ R : H ⊗[ℂ] H, Hopf.IsUniversalRMatrix ℂ R →
        ∃ hH : Hopf.IsPivotalElem ℂ (1 : H),
          letI : PivotalCategoryB (Hopf.FDRep ℂ H) := Hopf.FDRep.pivotalCategory hH
          ∃ (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] H)
            (hM : (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H)).Monoidal),
            Hopf.FDRep.underlyingMap (Functor.LaxMonoidal.ε
              (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H))) = LinearMap.id ∧
            (∀ M N : Hopf.FDRep ℂ H, Hopf.FDRep.underlyingMap (Functor.LaxMonoidal.μ
              (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H)) M N) = LinearMap.id) ∧
            (∀ (l : Module.Dual ℂ H) (h : H),
              φ (Hopf.DrinfeldDouble.dualInclusion ℂ H l *
                  Hopf.DrinfeldDouble.inrBialgHom ℂ H h) =
                TensorProduct.lid ℂ H (l.rTensor H R) * h) ∧
            LinearMap.trace ℂ H (LinearMap.mulLeft ℂ ((Module.finrank ℂ H : ℂ)⁻¹ • φ eD)) = 1 ∧
            ∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
              ConnectedSpace X.carrier →
              ∀ T : Diagram, T.k 0 = T.k 1 → T.k 1 = T.k 2 → IsDiagramOf T X → ∀ z z' : ℂ,
                IsInvariantValue (Hopf.doubleTriplet φ).pairAB
                  (Hopf.doubleTriplet φ).pairBC (Hopf.doubleTriplet φ).pairCA T z →
                Dichromatic.IsInvariant ℂ θ
                    (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H))
                    X.carrier X.orientation z' →
                  z = z' := by
  refine ⟨existsUnique_integral ℂ H, isIntegralOn_mulTrace ℂ H, fun e hl hr hε => ?_⟩
  intro eD
  have := isSemisimpleRing_double (k := ℂ) (H := H)
  have hv := isRibbonElement_drinfeldElement_of_isSemisimpleRing
    (Hopf.DrinfeldDouble.isUniversalRMatrix_rMatrix ℂ H)
  have hT : ∀ (X : Manifold.OrientedManifold.{0} (𝓡 4)) (T : Trisection.Diagram),
      Trisection.IsDiagramOf T X → T.k 0 ≤ T.genus ∧
        (∃ C : Trisection.Code T.genus, Trisection.IsCode T C) ∧
          AlgebraicTopology.eulerCharacteristic X.carrier =
            2 + (T.genus : ℤ) - T.k 0 - T.k 1 - T.k 2 := fun X T h =>
    ⟨k_le_genus T 0, exists_isCode T, eulerCharacteristic_of_isDiagramOf h⟩
  refine ⟨hv, isPremodular_ribbonTwist hv, ?_, ?_⟩
  · intro K _ _ _ _ φ
    obtain ⟨r, hr0, hrc⟩ := doubleTriplet_exists_pos φ hl hε
    exact ⟨double_restrictions φ, isIntegralOn_mulTrace ℂ K,
      isPivotalElem_one_of_isSemisimpleRing, isSphericalFusion_fdRep _,
      Hopf.FDRep.restrictMonoidal φ, rfl, fun _ _ => rfl,
      isPivotalFunctor_restrict_twistPivotal φ hv _, r, hr0, hrc,
      fun X hc hX => ⟨HandleCalculus.exists_balanced_diagram X, exists_isInvariant_restrict φ hv _
          X,
        fun T h01 h12 hTX =>
        dichromatic_comparison_of_bracket φ hv _ hl hr hε hrc X (hT X)
          (bracket_eq_mul_of_isInvariant φ hv _ hl hε hc) T h01 h12 hTX⟩⟩
  · intro R hR
    obtain ⟨φ, hφ, h1⟩ := exists_quasitriangular_morphism R hR
    refine ⟨isPivotalElem_one_of_isSemisimpleRing, φ, Hopf.FDRep.restrictMonoidal φ, rfl,
      fun _ _ => rfl, hφ, h1 e hl hr hε, fun X hc hX T h01 h12 hTX z z' hz hz' => ?_⟩
    obtain ⟨r, hr0, hrc⟩ := doubleTriplet_exists_pos φ hl hε
    have h := (dichromatic_comparison_of_bracket φ hv _ hl hr hε hrc X (hT X)
      (bracket_eq_mul_of_isInvariant φ hv _ hl hε hc) T h01 h12 hTX).2 z z' hz hz'
    rw [h1 e hl hr hε] at hrc
    rwa [rpow_eq_one_of_mulTrace_eq_one hrc, one_mul] at h

end Trisection

end
