/-
Completing an object with duals over a target.
-/
import Canon.CobordismGeneral.DualPart.Proofs.Completion

/-!
# Completing an object with duals over a target, with its values

A map from a symmetric monoidal object with duals to a complete target factors up to paths
through a complete one with duals, which reaches exactly the components that the map reaches.

## Main results

* `BraidedDualizability.FFTEngine.exists_complete_over`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismGeneral.DualPart

namespace BraidedDualizability.FFTEngine

variable {n : ℕ}

/-- A map from a symmetric monoidal object with duals to a complete one reaches, level by level,
the same components as a map from a complete one with duals. -/
theorem exists_complete_over {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (hC : IsSymmetricMonoidalComplete C) {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (hB : IsSymmetricMonoidal B) (hd : HasDuals B) (F : B ⟶ C) :
    ∃ (B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (F' : B' ⟶ C),
      IsSymmetricMonoidalComplete B' ∧ HasDuals B' ∧
        (∀ m K (b : ((B.obj m).obj K) _⦋0⦌), ∃ b',
          SSet.π₀.mk (((F'.app m).app K).app (op ⦋0⦌) b') =
            SSet.π₀.mk (((F.app m).app K).app (op ⦋0⦌) b)) ∧
        ∀ m K (b' : ((B'.obj m).obj K) _⦋0⦌), ∃ b,
          SSet.π₀.mk (((F'.app m).app K).app (op ⦋0⦌) b') =
            SSet.π₀.mk (((F.app m).app K).app (op ⦋0⦌) b) := by
  obtain ⟨B₂, i, hi, hB₂⟩ := exists_isCompletion_isSymmetricMonoidalComplete hB
  have kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K) := fun m K => (hC.2 m).2.1 K.unop
  have kB : ∀ m K, SSet.KanComplex ((B₂.obj m).obj K) := fun m K => (hB₂.2 m).2.1 K.unop
  obtain ⟨T, s, hs, hT, kT⟩ := exists_isInjectivelyFibrant (symmMonoidalFun.resolution C)
    fun _ _ => inferInstance
  let r := symmMonoidalFun.resolutionUnit C ≫ s
  have hr : ∀ m K, IsWeakEquivalence ((r.app m).app K) :=
    fun m K => (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app C m K).comp (hs m K)
  obtain ⟨g, -, hg, -⟩ := exists_extension_of_isCompletion (𝟙 B) i
    (fun _ _ => isWeakEquivalence_of_isIso _) hi
    (fun m => (canon_isCompleteNFoldSegalSpace (hC.2 m)).of_levelwise (F := r.app m)
      (fun K => (isWeakEquivalence_iff _).2 (hr m K)) (kT m))
    hT (F ≫ r)
  let snd := CobordismLow.DimensionTwo.levelwiseHoPullback.snd r g
  let fst := CobordismLow.DimensionTwo.levelwiseHoPullback.fst r g
  have kD : ∀ m K, SSet.KanComplex
      (((CobordismLow.DimensionTwo.levelwiseHoPullback r g).obj m).obj K) := fun m K =>
    have := kB m K
    have := kC m K
    have := kT m K
    kanComplex_hoPullback _ _
  have hsnd : ∀ m K, IsWeakEquivalence ((snd.app m).app K) := fun m K =>
    have := kB m K
    have := kC m K
    have := kT m K
    isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence (hr m K) _
  have key : ∀ m K v (b : ((B.obj m).obj K) _⦋0⦌),
      SSet.π₀.mk (((snd.app m).app K).app (op ⦋0⦌) v) =
        SSet.π₀.mk (((i.app m).app K).app (op ⦋0⦌) b) →
      SSet.π₀.mk (((fst.app m).app K).app (op ⦋0⦌) v) =
        SSet.π₀.mk (((F.app m).app K).app (op ⦋0⦌) b) := fun m K v b h => by
    have := kC m K
    refine (hr m K).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine (π₀_mk_app_fst_eq _ _ v).trans ?_
    refine ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ ((g.app m).app K)) h).trans
      (SSet.mapπ₀_mk _ _))).trans ?_
    exact Canon.IsHomotopic.π₀_mk_eq (hg m K) b
  refine ⟨_, fst, ⟨(isSymmetricMonoidal_iff_of_levelwise snd kD kB hsnd).2 hB₂.1, fun m =>
      (isCompleteNFoldSegal_iff_of_levelwise (snd.app m) (kD m) (kB m) (hsnd m)).2 (hB₂.2 m)⟩,
    ((hasDualCells_iff_of_isWeakEquivalence snd kD kB hsnd).2
      (hasDualCells_of_isCompletion i hi hd)).hasDuals kD, fun m K b => ?_, fun m K b' => ?_⟩
  · obtain ⟨c, hc⟩ := (hsnd m K).bijective_mapπ₀.2
      (SSet.π₀.mk (((i.app m).app K).app (op ⦋0⦌) b))
    obtain ⟨v, rfl⟩ := c.mk_surjective
    exact ⟨v, key m K v b ((SSet.mapπ₀_mk _ v).symm.trans hc)⟩
  · obtain ⟨c, hc⟩ := (hi m).surjective_mapπ₀ K.unop
      (SSet.π₀.mk (((snd.app m).app K).app (op ⦋0⦌) b'))
    obtain ⟨b, rfl⟩ := c.mk_surjective
    exact ⟨b, key m K b' b ((SSet.mapπ₀_mk _ b).symm.trans hc).symm⟩

end BraidedDualizability.FFTEngine
