import Canon.Published5.CollapseLadder
import Canon.Published5.CollapseMap
import Canon.Published5.ManifoldGamma.Sanity
import Canon.Published5.SpectrumCollapse.Sanity

/-!
# Tests for the collapse map of Γ-spaces

* While a loop in the wedge of `m` copies of the Thom space is in the copy `i`, its image has affine
  planes as the entries `i` and no other entries.
* At `⟨1⟩` the map is the limit of the collapse maps of the spaces of `q`-fold loops.
* Examples: the centres of the discs go to the planes of the tangential structure, and the other
  vectors move these planes to their side.
-/

namespace Published5.CollapseMapSanity

open CategoryTheory CobordismProgram CobordismProgram.MadsenTillmann HigherCat
open ManifoldGammaSanity SequentialSpectrum

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) (k : ℕ)
  {q m : ℕ} {L : SimplexCategoryᵒᵖ}

/-- The families of loops in the wedges of `m` copies of the Thom spaces. -/
abbrev WedgeLoops (q m : ℕ) (L : SimplexCategoryᵒᵖ) : Type :=
  LoopFamily ((spectrumShift (madsenTillmann θ) k).smash (Fin (m + 1)) 0) q L

open scoped Classical in
/-- **The collapse map on loops.** While a loop is at the point `p` of the copy `i`, its image is at
the tuple with the affine plane of `p` as the entry `i` and with no other entries. -/
theorem exists_app_loopClass_eq (γ : WedgeLoops θ k q m L) :
    ∃ δ : TupleLoops (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d k q m L,
      ((collapseMap θ k).app m).app L (loopClass γ) = loopClass δ ∧
        ∀ s t p i, (γ s).1 t = smashMk _ _ _ _ (p, i) → ∀ j : Fin m, ((δ s).1 t).part {j} =
          if i = j.succ then (spectrumCollapse θ).app (k + q) p else .empty := by
  refine ⟨(loopStageMap (wedgeToTuple (spectrumShiftMap (spectrumCollapse θ) k) m) q).hom.comp γ,
    map_loopClass _ fun _ _ => rfl, fun s t p i h j => ?_⟩
  refine (congrArg (fun z => ((wedgeToTuple (spectrumShiftMap (spectrumCollapse θ) k) m).app q
    z).part {j}) h).trans (if_congr ?_ rfl rfl)
  rw [Set.image_singleton, Set.mem_singleton_iff]

/-- **At `⟨1⟩` the collapse map** is the limit of the collapse maps of the spaces of `q`-fold
loops. -/
theorem app_one : (collapseMap θ k).app (1 : ℕ) ≫ entryLoop _ _ d k (0 : Fin 1) =
    infiniteLoop.map (InfiniteLoopSanity.oneHom _) ≫ Limits.colimMap (collapseLadder θ k) := by
  refine (infiniteLoop.map_comp _ _).symm.trans (Eq.trans (congrArg _ (hom_ext fun N =>
    Quot.ind fun ⟨p, i⟩ => ?_)) (infiniteLoop.map_comp _ _))
  fin_cases i
  · exact (DisjointManifolds.part_single_eq_empty (.inr rfl) _).trans
      ((spectrumCollapse θ).app_base (k + N)).symm
  · exact if_pos ⟨0, rfl, rfl⟩

/-- The simplex of the infinite loop space given by a point of the first space of the spectrum, as
a constant family of `0`-fold loops. -/
noncomputable def pointClass {B : SequentialSpectrum.{0}} (x : B.space 0) :
    (infiniteLoop.obj B).obj L :=
  (Limits.colimit.ι (loopSystem B) 0).app L ((TopCat.toSSetObjEquiv _ L).symm
    (.const _ ⟨.const _ x, fun _ ⟨i, _⟩ => i.elim0⟩))

/-- A point `z` of the copy `i` goes to the tuple with the affine plane of `z` as the entry `i` and
with no other entries. -/
theorem exists_app_pointClass_eq (i : Fin m) (z : ThomSpace θ k) :
    ∃ M : (tupleSpectrum (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d m).space k,
      M.part {i} = (spectrumCollapse θ).app k z ∧ (∀ j ≠ i, M.part {j} = .empty) ∧
        ((collapseMap θ k).app m).app L (pointClass (smashMk (spectrumShift (madsenTillmann θ) k)
          (Fin (m + 1)) 0 0 (z, i.succ))) =
            pointClass (B := spectrumShift (tupleSpectrum _ _ d m) k) M := by
  refine ⟨.single i.succ ((spectrumCollapse θ).app k z), if_pos ⟨i, rfl, rfl⟩,
    fun j hj => if_neg ?_, map_loopClass _ fun _ _ => rfl⟩
  rintro ⟨_, rfl, h⟩
  exact hj (Fin.succ_injective m h)

/-- **Example.** The centre of the disc of `x` in the copy `i` goes to the tuple with the plane
`θ x` as the entry `i` and with no other entries. -/
theorem exists_app_centre_eq (i : Fin m) (x : stage θ k) :
    ∃ M : (tupleSpectrum (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d m).space k,
      M.part {i} = planeManifold θ k x ∧ (∀ j ≠ i, M.part {j} = .empty) ∧
        ((collapseMap θ k).app m).app L (pointClass (smashMk (spectrumShift (madsenTillmann θ) k)
          (Fin (m + 1)) 0 0 (ThomSpace.mk θ ⟨(x, 0), x.2, by simp, by simp⟩, i.succ))) =
            pointClass (B := spectrumShift (tupleSpectrum _ _ d m) k) M := by
  obtain ⟨M, h, hM⟩ := exists_app_pointClass_eq θ k i _
  exact ⟨M, h.trans (SpectrumCollapseSanity.app_zero θ x), hM⟩

/-- **Example.** In the open disc of `x` a vector other than zero moves the plane `θ x` to its own
side. -/
theorem exists_app_vector_eq (i : Fin m) {p : Disc θ k} (hp : ‖p.1.2‖ < 1) (h0 : p.1.2 ≠ 0) :
    ∃ (c : EuclideanSpace ℝ (Fin k))
      (M : (tupleSpectrum (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d m).space k),
      0 < inner ℝ c p.1.2 ∧ M.part {i} = (planeManifold θ k ⟨p.1.1, p.2.1⟩).translate c ∧
        (∀ j ≠ i, M.part {j} = .empty) ∧
          ((collapseMap θ k).app m).app L (pointClass (smashMk (spectrumShift (madsenTillmann θ) k)
            (Fin (m + 1)) 0 0 (ThomSpace.mk θ p, i.succ))) =
              pointClass (B := spectrumShift (tupleSpectrum _ _ d m) k) M := by
  obtain ⟨c, hc, h⟩ := SpectrumCollapseSanity.exists_app_eq_translate θ hp h0
  obtain ⟨M, hi, hM⟩ := exists_app_pointClass_eq θ k i _
  exact ⟨c, M, hc, hi.trans h, hM⟩

end Published5.CollapseMapSanity
