import Canon.BraidedDualizability.BrTensExistence.Proofs
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.Markings
import Canon.PrTensor.FramedFieldTheory.Proofs.Assembly.Parts
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Main
import Canon.PrTensor.FramedFieldTheory.Proofs.Categorified.Marked
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Main
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.TensPart
import Canon.PrTensor.FramedFieldTheory.Proofs.Strict.BrTensStrict
import Canon.PrTensor.FramedFieldTheory.Proofs.Strict.TensStrict
import Canon.PrTensor.FramedFieldTheory.Statements

/-!
# Framed field theories from cp-rigid tensor categories: the proof

The duals of the parts of presented spaces on cp-rigid and braided fusion labels, with the
cobordism hypothesis, give the field theories, and every theory with values in a strict model is
categorified: closed manifolds of top dimension get vector spaces on which their mapping classes
act.

* `PrTensor.exists_framedFieldTheory_of_isCpRigid_proved`: the result.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherBord BraidedDualizability
open HigherCat.NUpleSimplicialSpace
open scoped Manifold

namespace PrTensor

/-- Cp-rigid tensor and braided tensor categories give categorified framed field theories in
dimensions 2 and 3, which extend to dimension 4 in the braided fusion case.

Route: the corollary combines the cobordism hypothesis with Theorems 1.8 to 1.10. The cobordism
hypothesis is `HigherBord.cobordism_hypothesis_framed_proved`, through
`FFTEngine.exists_extended_theory_over`, `FFTEngine.exists_theory_over` and
`FFTEngine.eq_of_evalPoint`; departures there: it is applied to small pure subdiagrams in the
lowest universe, and a theory into a target with one more dimension is one into its truncation.
Theorem 1.8 (Definition-Proposition 4.6 and Theorem 5.13) is `FFT.exists_tensPart`, with closure
by `PrTensorLemmas.isRigidTensOneCell_composite` and `PrTensorLemmas.isRigidTensOneCell_product`
and adjoints by `exists_left_adjoint_of_isCpRigid`; departure: Propositions 5.3 and 5.10 are
replaced by `BraidedDualizability.isBalancedDeligneKellyProduct_tensor`. Theorem 1.9
(Definition-Proposition 4.7 and Theorem 5.16) is `FFT.exists_rigidPart`, over
`PrTensorLemmas.isRigidBrTens_rigidBrTens`, with adjoints of 2-morphisms by
`RigidField.exists_adjunctions_two`. Theorem 1.10 (Definition-Proposition 4.8 and Theorem 5.21) is
`Closure.exists_isBrFus` and `FFT.exists_brFusPart`, with adjoints by
`FFT.exists_adjunctions_two_units_of_isBrFus` and `FunctorAdjoints.exists_adjoints_three`.
Departures there: the duals of objects and the adjoints of 1-morphisms of Theorems 5.13 (1) and
5.16 (1, 2), which the source cites from general results on algebras, are the reverses and
opposites themselves (`FramedPointing.exists_exactPairing_framedPart`,
`BrTensModel.Duals.exists_exactPairing`, `AdjointOne.exists_adjunctions_out` and
`AdjointOne.exists_adjunctions_in`), and closure for `BrFus` is proved on ind-completions.
The spaces are those of `exists_tens_and_isKDualizable_one_proved` and `exists_brTens_proved`,
built directly instead of by the general constructions the source cites.
Departure: as no model is fixed, a theory with values in a sub-category is one through a part of
pointed cells over the given space (`FFT.exists_framedFieldTheory_of_parts`), so the dualizability
of these sub-categories as spaces of their own is not used. Models strict at a unit, which the
source takes for granted, are `FFT.exists_strict_tens` and `FFT.exists_strict_brTens_of_exists` at
`exists_brTens_proved`, by relabelling along paths. The extension follows since a theory is
determined by its value at the point (`FFT.exists_extension_brFus`). That all theories are
categorified, which the source explains in words only, is `FFT.nonempty_marked` and the loops
`FramedBordism.nonempty_surfaceLoop`, `FramedBordism.nonempty_threeManifoldLoop`, with
`FFT.mappingClassAction_eq_monodromy_two` and `FFT.mappingClassAction_eq_monodromy_three`, and
`FFT.exists_linearEquiv_mappingClassAction_two` and
`FFT.exists_linearEquiv_mappingClassAction_three` for two embeddings, from the monodromy of mapping
loops (`FFT.exists_monoidHom_monodromy_two`, `FFT.exists_monoidHom_monodromy_three`). -/
theorem exists_framedFieldTheory_of_isCpRigid_proved (k : Type u) [Field k] :
    let U : NUpleSimplicialSpace.{0} 4 ⥤ NUpleSimplicialSpace.{u + 1} 4 :=
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}
    let B : ∀ n : ℕ, SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1) := fun n =>
      (PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}) ⋙
        NUpleSimplicialSpace.extensionFunctor n
    let B₄ : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4 := PBordFrGamma 4 4 ⋙ U
    ((∃ (T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3) (P : TensPresentation k T)
          (e : (T.obj (0 : ℕ)).Obj), IsSymmetricMonoidalComplete T ∧ P.IsStrictAtUnit e) ∧
        ∀ (T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3) (P : TensPresentation k T)
          (e : (T.obj (0 : ℕ)).Obj), IsSymmetricMonoidalComplete T →
          ∀ hP : P.IsStrictAtUnit e,
          (∀ C : TensCat k, IsCpRigid k C.carrier →
            ∃ Z : (symmMonoidalFun (B 2) T).Obj, P.HasRigidValues Z ∧
              IsEquivalentObj (T.obj (1 : ℕ))
                ((symmMonoidalFun.evalObj T (ULift.up (PBordFrGamma.point 2))).app (op ⦋0⦌) Z)
                (P.obj C)) ∧
          ∀ X : Manifold.ClosedTangentFramed (𝓡∂ 2), Nonempty (FramedBordism.Marked X) ∧
            (∀ (Z : (symmMonoidalFun (B 2) T).Obj) (m m' : FramedBordism.Marked X),
              ∃ φ : TensPresentation.stateSpace hP Z m ≃ₗ[k]
                  TensPresentation.stateSpace hP Z m',
                ∀ a x, φ (TensPresentation.mappingClassAction hP Z m a x) =
                  TensPresentation.mappingClassAction hP Z m' a (φ x)) ∧
            ∀ (m : FramedBordism.Marked X) (a : Manifold.FramedMCG X.isTangentFraming),
              Nonempty (FramedBordism.SurfaceLoop.{u} m a) ∧
              ∀ (Z : (symmMonoidalFun (B 2) T).Obj) (l : FramedBordism.SurfaceLoop.{u} m a),
                TensPresentation.mappingClassAction hP Z m a =
                  TensPresentation.monodromy hP Z l) ∧
      (∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4)
          (P : BrTensPresentation (⊤ : SubBrTens k) A) (e : (A.obj (0 : ℕ)).Obj),
          IsSymmetricMonoidalComplete A ∧ BrTensPresentation.IsStrictAtUnitTwo P e) ∧
      (∃ S : SubBrTens k, S.IsRigidBrTens) ∧
      ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4)
        (P : BrTensPresentation (⊤ : SubBrTens k) A) (e : (A.obj (0 : ℕ)).Obj),
        IsSymmetricMonoidalComplete A → ∀ hP : BrTensPresentation.IsStrictAtUnitTwo P e,
        (∀ X : Manifold.ClosedTangentFramed (𝓡∂ 3), Nonempty (FramedBordism.Marked X) ∧
          (∀ (Z : (symmMonoidalFun (B 3) A).Obj) (m m' : FramedBordism.Marked X),
            ∃ φ : BrTensPresentation.stateSpace hP Z m ≃ₗ[k]
                BrTensPresentation.stateSpace hP Z m',
              ∀ a x, φ (BrTensPresentation.mappingClassAction hP Z m a x) =
                BrTensPresentation.mappingClassAction hP Z m' a (φ x)) ∧
          ∀ (m : FramedBordism.Marked X) (a : Manifold.FramedMCG X.isTangentFraming),
            Nonempty (FramedBordism.ThreeManifoldLoop.{u} m a) ∧
            ∀ (Z : (symmMonoidalFun (B 3) A).Obj) (l : FramedBordism.ThreeManifoldLoop.{u} m a),
              BrTensPresentation.mappingClassAction hP Z m a =
                BrTensPresentation.monodromy hP Z l) ∧
        (∀ S : SubBrTens k, S.IsRigidBrTens →
          ∀ X : BrTensCat k, IsCpRigid k X.carrier →
            ∃ Z : (symmMonoidalFun (B 3) A).Obj, BrTensPresentation.HasValuesIn P S Z ∧
              IsEquivalentObj (A.obj (1 : ℕ))
                ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point 3))).app (op ⦋0⦌) Z)
                (P.obj ⟨X, trivial⟩)) ∧
        (CharZero k →
          (∃ S' : SubBrTens k, S'.IsBrFus) ∧
          ∀ S' : SubBrTens k, S'.IsBrFus → ∀ S : SubBrTens k, S.IsRigidBrTens →
          ∀ X : BrTensCat k, S'.obj X →
            (∃ Z : (symmMonoidalFun (B 3) A).Obj, BrTensPresentation.HasValuesIn P S Z ∧
              IsEquivalentObj (A.obj (1 : ℕ))
                ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point 3))).app (op ⦋0⦌) Z)
                (P.obj ⟨X, trivial⟩)) ∧
            ∀ Z : (symmMonoidalFun (B 3) A).Obj, BrTensPresentation.HasValuesIn P S Z →
              IsEquivalentObj (A.obj (1 : ℕ))
                ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point 3))).app (op ⦋0⦌) Z)
                (P.obj ⟨X, trivial⟩) →
              ∃ Z' : (symmMonoidalFun B₄ A).Obj, BrTensPresentation.HasValuesIn P S' Z' ∧
                IsEquivalentObj (A.obj (1 : ℕ))
                  ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point 4))).app (op ⦋0⦌) Z')
                  (P.obj ⟨X, trivial⟩) ∧
                PBordFrGamma.IsRestriction Z' Z) :=
  FFT.exists_framedFieldTheory_of_parts k
    (FFT.exists_strict_tens k)
    (FFT.exists_strict_brTens_of_exists k (exists_brTens_proved k))
    (fun {T} _ _ hP => ∀ X : Manifold.ClosedTangentFramed (𝓡∂ 2),
      Nonempty (FramedBordism.Marked X) ∧
      (∀ (Z : (symmMonoidalFun (framedBord.{u} 2) T).Obj) (m m' : FramedBordism.Marked X),
        ∃ φ : TensPresentation.stateSpace hP Z m ≃ₗ[k] TensPresentation.stateSpace hP Z m',
          ∀ a x, φ (TensPresentation.mappingClassAction hP Z m a x) =
            TensPresentation.mappingClassAction hP Z m' a (φ x)) ∧
      ∀ (m : FramedBordism.Marked X) (a : Manifold.FramedMCG X.isTangentFraming),
        Nonempty (FramedBordism.SurfaceLoop.{u} m a) ∧
        ∀ (Z : (symmMonoidalFun (framedBord.{u} 2) T).Obj)
          (l : FramedBordism.SurfaceLoop.{u} m a),
          TensPresentation.mappingClassAction hP Z m a = TensPresentation.monodromy hP Z l)
    (fun {A} _ _ hP => ∀ X : Manifold.ClosedTangentFramed (𝓡∂ 3),
      Nonempty (FramedBordism.Marked X) ∧
      (∀ (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) (m m' : FramedBordism.Marked X),
        ∃ φ : BrTensPresentation.stateSpace hP Z m ≃ₗ[k]
            BrTensPresentation.stateSpace hP Z m',
          ∀ a x, φ (BrTensPresentation.mappingClassAction hP Z m a x) =
            BrTensPresentation.mappingClassAction hP Z m' a (φ x)) ∧
      ∀ (m : FramedBordism.Marked X) (a : Manifold.FramedMCG X.isTangentFraming),
        Nonempty (FramedBordism.ThreeManifoldLoop.{u} m a) ∧
        ∀ (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj)
          (l : FramedBordism.ThreeManifoldLoop.{u} m a),
          BrTensPresentation.mappingClassAction hP Z m a = BrTensPresentation.monodromy hP Z l)
    (fun _ _ _ _ hP X => ⟨FFT.nonempty_marked (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) X,
      fun Z m m' => FFT.exists_linearEquiv_mappingClassAction_two hP Z m m',
      fun m a => ⟨FramedBordism.nonempty_surfaceLoop m a,
        fun Z => FFT.mappingClassAction_eq_monodromy_two hP Z m a⟩⟩)
    (fun _ _ _ _ hP X => ⟨FFT.nonempty_marked (fun i => by fin_cases i <;> rfl) X,
      fun Z m m' => FFT.exists_linearEquiv_mappingClassAction_three hP Z m m',
      fun m a => ⟨FramedBordism.nonempty_threeManifoldLoop m a,
        fun Z => FFT.mappingClassAction_eq_monodromy_three hP Z m a⟩⟩)
    (fun T P e _ _ X hX => FFT.exists_tensPart T P e X hX)
    FFT.exists_rigidPart FFT.exists_brFusPart

end PrTensor
