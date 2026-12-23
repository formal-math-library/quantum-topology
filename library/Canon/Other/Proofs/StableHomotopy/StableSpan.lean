import Canon.Other.Proofs.StableHomotopy.SymmetrySpan
import Canon.Other.Proofs.StableHomotopy.BorelColimitInclusion

/-!
# The stable bordism spectra and the stable span

`MTH` is the colimit of the spectra `Σᵐ MTHₘ`. For a splitting at the last spacetime coordinate
`n - 1` with auxiliary coordinates `n, n + 1, n + 2`, the sets `{0, …, n - 1} ∪ {n + 3, …, n + 2 +
j}` exhaust the coordinates other than the auxiliary ones, and the colimit along them of the spans
of the splitting is the stable span, with bulk `MTH^β`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

namespace StableSymmetryType

variable (P : StableSymmetryType)

/-- The sequence of the spectra `Σᵐ MTHₘ` and their stabilisation maps. -/
def bordismSequence : ℕ ⥤ Spectrum where
  obj m := P.bordismSpectrum (Finset.range m)
  map h := P.bordismMap (Finset.range_mono (leOfHom h))
  map_id _ := P.bordismMap_refl _
  map_comp _ _ := (P.bordismMap_comp _ _).symm

/-- The stable Madsen–Tillmann spectrum `MTH` of a stable symmetry type: the colimit of the
spectra `Σᵐ MTHₘ`.

-/
def stableBordismSpectrum : Spectrum := Spectrum.sequentialColimit P.bordismSequence

theorem subset_range_bound (S : Finset ℕ) : S ⊆ Finset.range (bound S) :=
  fun _ hi => Finset.mem_range.2 (lt_bound hi)

/-- The map to `MTH` of the spectrum of any finite set of coordinates. -/
def toStable (S : Finset ℕ) : P.bordismSpectrum S ⟶ P.stableBordismSpectrum :=
  P.bordismMap (subset_range_bound S) ≫
    Spectrum.colimitInclusion P.bordismSequence (bound S)

theorem bordismMap_toStable {S T : Finset ℕ} (h : S ⊆ T) :
    P.bordismMap h ≫ P.toStable T = P.toStable S := by
  have hc : P.bordismSequence.map (homOfLE (bound_mono h)) ≫
      Spectrum.colimitInclusion P.bordismSequence (bound T) =
        Spectrum.colimitInclusion P.bordismSequence (bound S) :=
    Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => Quotient.sound
      ⟨bound T, le_rfl, bound_mono h, Spectrum.transition_refl _ _ q _⟩)
  change P.bordismMap h ≫ P.bordismMap _ ≫ _ = P.bordismMap _ ≫ _
  rw [← hc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  change P.bordismMap h ≫ P.bordismMap _ = P.bordismMap _ ≫ P.bordismMap _
  rw [P.bordismMap_comp, P.bordismMap_comp]

/-- The coordinates of the `j`th stage: the first `n` and the `j` after the auxiliary ones. -/
def stageCoords (n j : ℕ) : Finset ℕ := Finset.range n ∪ Finset.Ico (n + 3) (n + 3 + j)

theorem disjoint_range_auxiliary (n : ℕ) : Disjoint (Finset.range n) (auxiliary n) :=
  Finset.disjoint_left.2 fun i hi h => by
    simp only [Finset.mem_range] at hi
    simp only [auxiliary, Finset.mem_insert, Finset.mem_singleton] at h
    omega

theorem disjoint_stageCoords (n j : ℕ) : Disjoint (stageCoords n j) (auxiliary n) :=
  Finset.disjoint_left.2 fun i hi h => by
    simp only [stageCoords, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi
    simp only [auxiliary, Finset.mem_insert, Finset.mem_singleton] at h
    omega

theorem range_subset_stageCoords (n j : ℕ) : Finset.range n ⊆ stageCoords n j :=
  Finset.subset_union_left

theorem stageCoords_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) : stageCoords n i ⊆ stageCoords n j :=
  Finset.union_subset_union_right (Finset.Ico_subset_Ico le_rfl (by omega))

theorem disjoint_last_auxiliary {n : ℕ} (hn : 0 < n) : Disjoint {n - 1} (auxiliary n) :=
  Finset.disjoint_singleton_left.2 (by
    simp only [auxiliary, Finset.mem_insert, Finset.mem_singleton]
    omega)

theorem last_mem_range {n : ℕ} (hn : 0 < n) : n - 1 ∈ Finset.range n :=
  Finset.mem_range.2 (by omega)

theorem last_mem_stageCoords {n : ℕ} (hn : 0 < n) (j : ℕ) : n - 1 ∈ stageCoords n j :=
  range_subset_stageCoords n j (last_mem_range hn)

/-- The sequence of the bulk spectra of the stages. -/
def bulkSequence {n : ℕ} (hn : 0 < n) : ℕ ⥤ BorelSpectrum TwoGroup where
  obj j := P.reflectionSpectrum (disjoint_stageCoords n j) (last_mem_stageCoords hn j)
  map h := P.reflectionMap _ _ _ _ (stageCoords_mono n (leOfHom h))
  map_id j := Action.Hom.ext (ThomDatum.Map.spectrumMap_id _ (fun _ => Subtype.ext rfl)
    (fun _ => Subtype.ext (Prod.ext rfl (P.incl_refl _ _))))
  map_comp h h' := Action.Hom.ext (ThomDatum.Map.spectrumMap_comp _ _ _ (fun _ => Subtype.ext rfl)
    (fun g => (P.extendedMap_comp n (stageCoords_mono n (leOfHom h))
      (stageCoords_mono n (leOfHom h')) g).symm)).symm

/-- `MTH^β`: the colimit of `Σᵐ MTH(S)^β` along the stages.


-/
def stableReflectionSpectrum {n : ℕ} (hn : 0 < n) : BorelSpectrum TwoGroup :=
  borelColimit (P.bulkSequence hn)

/-- The stabilisation `Σⁿ MTHₙ^β → MTH^β` of spectra with reflection structure: the inclusion of
the spectrum of dimension `n` into the colimit of the equivariant lift of the sequence of the
`Σᵐ MTHₘ`.

-/
def reflectionStabilisation {n : ℕ} (hn : 0 < n) :
    P.reflectionSpectrum (disjoint_range_auxiliary n) (last_mem_range hn) ⟶
      P.stableReflectionSpectrum hn :=
  P.reflectionMap (disjoint_range_auxiliary n) (disjoint_stageCoords n 0)
    (last_mem_range hn) (last_mem_stageCoords hn 0) (range_subset_stageCoords n 0) ≫
    borelColimitInclusion (P.bulkSequence hn) 0

variable {P} {n : ℕ} (hn : 0 < n) (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

namespace Splitting

/-- The restriction from dimension `n` to dimension `n - 1` along which theories with reflection
structure become Hermitian: the first map `Σⁿ⁻¹ MTHₙ₋₁ ∧ S^(1-σ) → Σⁿ MTHₙ^β` of the splitting
alone, as a span on the coordinates `0, …, n - 1`. Its source is a model of the `γ`-twist of
`Σⁿ⁻¹ MTHₙ₋₁`, which comes with the leg to that twist. The maps onward to the stable spectra are
`stabilisation`.


-/
def theorySpan : RestrictionData :=
  σ.span (S := Finset.range n) (disjoint_range_auxiliary n) (last_mem_range hn)

/-- The sequence of the boundary spectra of the stages. -/
def boundarySequence : ℕ ⥤ BorelSpectrum TwoGroup where
  obj j := σ.boundarySpectrum (disjoint_stageCoords n j) (last_mem_stageCoords hn j)
  map h := σ.boundaryMap _ _ _ _ (stageCoords_mono n (leOfHom h))
  map_id j := Action.Hom.ext (ThomDatum.Map.spectrumMap_id _ (fun _ => Subtype.ext rfl)
    (fun _ => Prod.ext (Subtype.ext (P.incl_refl _ _)) rfl))
  map_comp h h' := Action.Hom.ext (ThomDatum.Map.spectrumMap_comp _ _ _ (fun _ => Subtype.ext rfl)
    (fun g => by
      refine Prod.ext ?_ rfl
      exact (P.pullbackMap_comp (Finset.erase_subset_erase (n - 1) (stageCoords_mono n (leOfHom h)))
        (Finset.erase_subset_erase (n - 1) (stageCoords_mono n (leOfHom h'))) _).symm)).symm

theorem stage_toPositive_comm {i j : ℕ} (h : i ≤ j) :
    (σ.boundarySequence hn).map (homOfLE h) ≫
        (σ.toPositive (disjoint_stageCoords n j) (last_mem_stageCoords hn j) ≫
          gammaTwistFunctor.map (P.toStable _)) =
      σ.toPositive (disjoint_stageCoords n i) (last_mem_stageCoords hn i) ≫
        gammaTwistFunctor.map (P.toStable _) := by
  have e := (σ.spanMap (disjoint_stageCoords n i) (disjoint_stageCoords n j)
    (last_mem_stageCoords hn i) (last_mem_stageCoords hn j) (stageCoords_mono n h)).proj_comm
  change σ.boundaryMap _ _ _ _ _ ≫ _ = _
  rw [← P.bordismMap_toStable (Finset.erase_subset_erase (n - 1) (stageCoords_mono n h))]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)))

/-- The leg of the stable span into `γ MTH`. -/
def stableToPositive :
    borelColimit (σ.boundarySequence hn) ⟶ gammaTwistFunctor.obj P.stableBordismSpectrum where
  hom := Spectrum.colimitDesc _ _
    (fun j => (σ.toPositive (disjoint_stageCoords n j) (last_mem_stageCoords hn j) ≫
      gammaTwistFunctor.map (P.toStable _)).hom)
    fun i j h => congrArg Action.Hom.hom (σ.stage_toPositive_comm hn h)
  comm g := Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => by
    induction x using Quotient.inductionOn with
    | _ a =>
      exact congrArg (fun ψ => Spectrum.Hom.app ψ q a.2)
        ((σ.toPositive (disjoint_stageCoords n a.1) (last_mem_stageCoords hn a.1) ≫
          gammaTwistFunctor.map (P.toStable _)).comm g))

/-- The map of sequences given by the legs into the bulk. -/
def stageToBulk :
    σ.boundarySequence hn ⋙ Action.forget Spectrum TwoGroup ⟶
      P.bulkSequence hn ⋙ Action.forget Spectrum TwoGroup where
  app j := (σ.toBulk (disjoint_stageCoords n j) (last_mem_stageCoords hn j)).hom
  naturality i j h := congrArg Action.Hom.hom (σ.spanMap (disjoint_stageCoords n i)
    (disjoint_stageCoords n j) (last_mem_stageCoords hn i) (last_mem_stageCoords hn j)
    (stageCoords_mono n (leOfHom h))).incl_comm.symm

/-- The stable span `MTH^β ⟵ boundary ⟶ γ MTH`: the colimit along the stages of the spans of the
splitting. Both legs are equivalences, by `stableSpan_incl_mem_borelEquivalences` and
`stableSpan_proj_mem_borelEquivalences`, which is the stable splitting of `MTH^β` as `γ MTH`. -/
def stableSpan : RestrictionData where
  bulk := borelColimit (P.bulkSequence hn)
  boundary := borelColimit (σ.boundarySequence hn)
  positive := P.stableBordismSpectrum
  incl :=
    { hom := Spectrum.colimitMap (σ.stageToBulk hn)
      comm := fun g => Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => by
        induction x using Quotient.inductionOn with
        | _ a =>
          exact congrArg (fun z => (Quotient.mk _ ⟨a.1, z⟩ :
              Spectrum.ColimitSpace (P.bulkSequence hn ⋙ Action.forget Spectrum TwoGroup) q))
            (congrArg (fun ψ => Spectrum.Hom.app ψ q a.2)
              ((σ.toBulk (disjoint_stageCoords n a.1) (last_mem_stageCoords hn a.1)).comm g))) }
  proj := σ.stableToPositive hn

/-- The map of the data in dimension `n` into the stable span: the inclusions of `Σⁿ MTHₙ^β`, of
the model of the twist and of `Σⁿ⁻¹ MTHₙ₋₁` into their colimits, commuting with the legs. Followed
by the inverse of the leg into `MTH^β` and the leg into `γ MTH`, its bulk component is the map
`Σⁿ MTHₙ^β → γ MTH` of the splitting. -/
def stabilisation : σ.theorySpan hn ⟶ σ.stableSpan hn where
  bulk := P.reflectionStabilisation hn
  boundary := σ.boundaryMap (disjoint_range_auxiliary n) (disjoint_stageCoords n 0)
    (last_mem_range hn) (last_mem_stageCoords hn 0) (range_subset_stageCoords n 0) ≫
    borelColimitInclusion (σ.boundarySequence hn) 0
  positive := P.toStable _
  incl_comm := by
    have e := (σ.spanMap (disjoint_range_auxiliary n) (disjoint_stageCoords n 0)
      (last_mem_range hn) (last_mem_stageCoords hn 0) (range_subset_stageCoords n 0)).incl_comm
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) e).trans ?_
    exact Action.Hom.ext (Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun _ => rfl))
  proj_comm := by
    have e := (σ.spanMap (disjoint_range_auxiliary n) (disjoint_stageCoords n 0)
      (last_mem_range hn) (last_mem_stageCoords hn 0) (range_subset_stageCoords n 0)).proj_comm
    rw [← P.bordismMap_toStable (Finset.erase_subset_erase (n - 1) (range_subset_stageCoords n 0))]
    refine (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ gammaTwistFunctor.map (P.toStable _)) e).trans ?_
    exact Action.Hom.ext (Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun _ => rfl))

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
