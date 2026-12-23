import Canon.Other.Proofs.Lemmas.StableHomotopy.EquatorLift
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableSpanPositiveLeg
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistClasses

/-!
# The sphere over the equator is a twisted class on the boundary

On the equator the class of the `n`-sphere, carried back to `Σⁿ MTHₙ^β`, is the twist of a class
`c` from the coordinate spectrum to `Σⁿ⁻¹ MTHₙ₋₁`, pushed along the first map of the splitting:
`c` is the collapse of a sphere orthogonal to the reflected coordinate, with the radius reversed.
Transitivity of the group of the other coordinates on that sphere needs time reversal if `n = 1`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

namespace StableSymmetryType

variable {P : StableSymmetryType} {n : ℕ}

namespace Splitting

variable (hn : 0 < n) (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

/-- On the equator the class of the sphere is the twist of a class of the coordinates on the
positive side, pushed into the bulk. -/
theorem exists_equatorSquare (h₁ : n = 1 → P.HasTimeReversal) :
    ∃ c : HomotopyClasses (coordinateSpectrum (equatorCoords n)) (σ.theorySpan hn).positive,
      (borelEquivalences TwoGroup).Q.map (σ.equatorUnit hn ≫ twistEval _) ≫
          ((borelEquivalences TwoGroup).Q.map (σ.sphereClass hn) ≫ (σ.sphereTargetIso hn).inv) =
        (borelEquivalences TwoGroup).Q.map (equatorLoop (equatorCoords n)) ≫
          gammaTwistClasses.map c ≫
          (Localization.Construction.wIso (σ.theorySpan hn).proj
            (σ.borelEquivalences_toPositive _ _)).inv ≫
          (borelEquivalences TwoGroup).Q.map (σ.theorySpan hn).incl := by
  let Q := (borelEquivalences TwoGroup).Q
  let S := P.equatorFibration hn h₁
  let pN := (P.plainNormalMap (range_erase_subset_equatorCoords n) (c := equatorNormal n)
    ((notMem_range_erase_iff hn _).2 rfl)).spectrumMap
  let iN := Localization.Construction.wIso (W := stableEquivalences) pN
    (P.stableEquivalences_equatorNormalMap hn h₁)
  let c : HomotopyClasses (coordinateSpectrum (equatorCoords n)) (σ.theorySpan hn).positive :=
    stableEquivalences.Q.map S.flippedCollapse ≫ iN.inv
  refine ⟨c, ?_⟩
  -- the base moves from the signs of the unit vector to the base point
  obtain ⟨h, h0, h1, -⟩ := UniversalSpace.exists_equivariant_homotopy
    (G := P.pullback (equatorCoords n)) (ContinuousMap.const _ UniversalSpace.point) ∅
    fun _ hg => absurd hg (Set.notMem_empty _)
  let e : ∀ k, C(UnitVector k, UniversalSpace (P.pullback (equatorCoords n))) := fun k =>
    ⟨fun v => UniversalSpace.map (fun _ => 1) (signJoin v),
      (UniversalSpace.continuous_map continuous_const).comp continuous_signJoin⟩
  let b : ∀ k, C(unitInterval × UnitVector k, UniversalSpace (P.pullback (equatorCoords n))) :=
    fun k => h.comp ((ContinuousMap.id _).prodMap (e k))
  have hb : Q.map (σ.equatorLift hn h₁ ≫ σ.equatorToTwist hn) =
      Q.map (equatorLoop (equatorCoords n) ≫ gammaTwistFunctor.map S.flippedCollapse) := by
    refine S.Q_map_eq_equatorLoop_comp b (fun k r v => ?_) (fun k r v => ?_) (fun k v => h1 _) _
      fun k x t => (σ.equatorLift_comp_equatorToTwist hn h₁ k x t).trans ?_
    · exact congrArg (fun J => h (r, UniversalSpace.map (fun _ => 1) J)) (signJoin_raise v)
    · refine congrArg (fun u => h (r, u))
        ((congrArg (UniversalSpace.map _) (signJoin_negate v)).trans ?_)
      refine Subtype.ext (funext fun i => ?_)
      change Cone.map (fun _ : ℤˣ => (1 : P.pullback (equatorCoords n)))
          (Cone.map (fun u : ℤˣ => (-1 : ℤˣ) * u) ((signJoin v).1 i)) =
        Cone.map (fun _ : ℤˣ => (1 : P.pullback (equatorCoords n))) ((signJoin v).1 i)
      induction (signJoin v).1 i using Quotient.inductionOn with | _ a => rfl
    · exact congrArg (fun u => (P.plainNormalDatum (equatorCoords n) (equatorNormal n)).auxClass _ _
        (S.sphereClass (S.baseClass u _))) (h0 _).symm
  have : IsIso (Q.map (σ.equatorToTwist hn)) :=
    MorphismProperty.Q_inverts _ _ (σ.borelEquivalences_equatorToTwist hn)
  have hlift : Q.map (σ.equatorLift hn h₁) =
      Q.map (equatorLoop (equatorCoords n)) ≫ gammaTwistClasses.map c ≫
        (Localization.Construction.wIso (σ.theorySpan hn).proj
          (σ.borelEquivalences_toPositive _ _)).inv ≫ Q.map (σ.boundaryToEquator hn) := by
    refine (cancel_mono (Q.map (σ.equatorToTwist hn))).1 ?_
    refine (Q.map_comp _ _).symm.trans (hb.trans ?_)
    refine (Q.map_comp _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (Q.map (equatorLoop _) ≫ ·) ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (gammaTwistClasses.map c ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Q.map_comp _ _).symm.trans
        ((congrArg Q.map (σ.boundaryToEquator_comp_equatorToTwist hn)).trans
          (Q.map_comp _ _)))).trans ((Iso.inv_hom_id_assoc _ _).trans
            (gammaTwistClasses_map_Q pN).symm)))).symm
    refine Eq.trans ?_ (gammaTwistClasses.map_comp c (stableEquivalences.Q.map pN))
    refine (gammaTwistClasses_map_Q _).symm.trans (congrArg gammaTwistClasses.map ?_)
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) iN.inv_hom_id).trans
      (Category.comp_id _))).symm
  refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 ?_)
  refine (Q.map_comp _ _).symm.trans ?_
  refine (congrArg Q.map ((Category.assoc _ _ _).trans
    (σ.equatorLift_comp_equatorToTarget hn h₁).symm)).trans ?_
  refine (Q.map_comp _ _).trans ((congrArg (· ≫ _) hlift).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (Q.map (equatorLoop _) ≫ ·) ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (gammaTwistClasses.map c ≫ ·) ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  exact (Q.map_comp _ _).symm.trans ((congrArg Q.map
    (σ.boundaryToEquator_comp_equatorToTarget hn)).trans (Q.map_comp _ _))

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
