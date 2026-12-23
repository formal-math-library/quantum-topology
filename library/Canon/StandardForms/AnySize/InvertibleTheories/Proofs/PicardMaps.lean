import Canon.CobordismProgram.SpectrumMaps
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.PicardPieces
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Unions

/-!
# Maps of spectra to the Picard spectrum of a target of any size

For a small spectrum the space of maps to the spectrum of the maximal Picard subgroupoid of a
target is decided on small pieces of the target: each step of its construction keeps unions along
the filter of the pieces above small subdiagrams.

## Main definitions

* `StandardForms.AnySize.pieceFilter X`: the events that hold for all pieces above some small
  subdiagram.

## Main results

* `StandardForms.AnySize.hasPieceSupport_spectrumMaps`
* `StandardForms.AnySize.kanComplex_spectrumMaps`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

/-- What holds for all the retracting subdiagrams above some small subdiagram. -/
def pieceFilter {D : Type} [SmallCategory D] (X : D ⥤ SSet.{w}) :
    Filter {Y : SubDiagram X // RetractsCountable Y} where
  sets := {s | ∃ T : SubDiagram X, T.IsSmall ∧ ∀ Y, T ≤ Y.1 → Y ∈ s}
  univ_sets := by
    obtain ⟨T, hT, -⟩ := exists_small_subDiagram_mem (X := X) (ι := Empty) (fun i => i.elim)
      fun i => i.elim
    exact ⟨T, hT, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨T, hT, h⟩ hs => ⟨T, hT, fun Y hY => hs (h Y hY)⟩
  inter_sets := fun ⟨T, hT, h⟩ ⟨T', hT', h'⟩ => ⟨T ⊔ T', hT.sup hT', fun Y hY =>
    ⟨h Y (le_sup_left.trans hY), h' Y (le_sup_right.trans hY)⟩⟩

/-- Small intersections of events on pieces are events. -/
theorem isSmallComplete_pieceFilter {D : Type} [SmallCategory D] (X : D ⥤ SSet.{w}) :
    IsSmallComplete (pieceFilter X) := fun _ _ h => by
  choose T hT h using h
  exact ⟨⨆ a, T a, isSmall_iSup hT, fun Y hY a => h a Y ((le_iSup T a).trans hY)⟩

variable {n : ℕ}

/-- The maximal Picard subgroupoid of a target is the union of those of its pieces. -/
theorem isUnionOf_picardGammaSpace (C : Target.{w} n) (m : SegalGamma) :
    IsUnionOf (pieceFilter (Functor.uncurry.obj C.obj)) fun Y =>
      ((picardGammaSpace n).map (pieceIncl C Y.1 Y.2)).app m := by
  refine ⟨fun Y => ?_, fun k x => ?_⟩
  · refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun k =>
      (mono_iff_injective _).2 fun a b h => ?_
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Y.1.curriedIncl_injective m (op (zeroIndex n)) k h')
  · obtain ⟨T, hT, h⟩ := exists_small_subDiagram_mem (X := Functor.uncurry.obj C.obj) (ι := Unit)
      (fun _ => ((m, op (zeroIndex n)), k)) fun _ => x.1
    refine ⟨T, hT, fun Y hY => ?_⟩
    let y : ((Y.1.curried.obj m).obj (op (zeroIndex n))).obj k := ⟨x.1, hY _ (h ())⟩
    exact ⟨⟨y, mem_picardLevel_of_curriedIncl C.property Y.2 x.2⟩, rfl⟩

/-- **Maps from a small spectrum to the Picard spectrum have piece support.** -/
theorem hasPieceSupport_spectrumMaps (T : SequentialSpectrum.{w})
    [∀ m k, Small.{0} (((singularSpectrum.obj T).X m).obj k)] :
    HasPieceSupport
      (picardGammaSpace n ⋙ deloopingSpectrum ⋙ spectrumMapsFunctor.obj (op T)) := by
  have key : ∀ C : Target.{w} n, IsUnionOf (pieceFilter (Functor.uncurry.obj C.obj)) fun Y =>
      (picardGammaSpace n ⋙ deloopingSpectrum ⋙ spectrumMapsFunctor.obj (op T)).map
        (pieceIncl C Y.1 Y.2) := fun C => by
    have hl := isSmallComplete_pieceFilter (Functor.uncurry.obj C.obj)
    exact IsUnionOf.coherentMaps hl (IsUnionOf.stabilisation hl fun m =>
      (IsUnionOf.delooping (isUnionOf_picardGammaSpace C) m).realisation hl)
      (singularSpectrum.obj T)
  exact ⟨fun C Y hY l => (key C).injective ⟨Y, hY⟩ l, fun C l x => by
    obtain ⟨S, hS, h⟩ := (key C).eventually_mem_range l x
    exact ⟨S, hS, fun Y hY hSY => h ⟨Y, hY⟩ hSY⟩⟩

/-- The space of maps between two spectra is a Kan complex. -/
theorem kanComplex_spectrumMaps (X Y : SequentialSpectrum.{w}) :
    SSet.KanComplex (spectrumMaps X Y) :=
  coherentMapsSpace.kanComplex
    (SimplicialStabilisation.kanComplex _ fun _ => TopCat.kanComplex_toSSet_obj _) _

end StandardForms.AnySize
