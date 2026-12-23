import Canon.Published2.JacobiDiagram.Resolution
import Canon.Published3.Jacobi.ChordExpansion.Sanity
import Canon.Jacobi.Primitive.Sanity
import Canon.Lemmas.Jacobi.TwoChords

/-!
# Tests for the resolution of closed Jacobi diagrams into chord diagrams

The map leaves chord diagrams as they are, which determines it, obeys the STU relation, is inverse
to the map from chord diagrams to closed diagrams, and resolves the tripod on a circle into the
difference of the two chord diagrams with two chords, which is not zero. If a closed diagram expands
by STU relations to a sum of chord diagrams, then its resolution is this sum.
-/

namespace Published2.JacobiDiagram.ResolutionSanity

open Jacobi Jacobi.TangleSpace Jacobi.SmallDiagram ChordDiagram

variable (k : Type*) [CommRing k]

/-- Resolving a closed diagram that comes from chord diagrams gives these chord diagrams back. -/
theorem resolveChords_ofChordSpace (x : ChordDiagram.Space k 1) :
    resolveChords k (ofChordSpace k x) = x :=
  (LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)).symm_apply_apply x

/-- The chord diagrams into which a closed diagram is resolved have the class of this diagram. -/
theorem ofChordSpace_resolveChords (x : ClosedSpace k) :
    ofChordSpace k (resolveChords k x) = x :=
  (LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)).apply_symm_apply x

/-- A closed diagram without trivalent vertices is resolved into the chord diagram that it is. -/
theorem resolveChords_of_ofChordDiagram (D : OnCircles 1) :
    resolveChords k (of k _ (ofChordDiagram D)) = ChordDiagram.Space.of k D := by
  rw [← ofChordSpace_of, resolveChords_ofChordSpace]

/-- The resolution is the only linear map that leaves chord diagrams as they are. -/
theorem eq_resolveChords (f : ClosedSpace k →ₗ[k] ChordDiagram.Space k 1)
    (hf : ∀ D : OnCircles 1, f (of k _ (ofChordDiagram D)) = ChordDiagram.Space.of k D) :
    f = resolveChords k := by
  have h : f ∘ₗ ofChordSpace k = LinearMap.id := ChordDiagram.Space.hom_ext fun D => by
    rw [LinearMap.comp_apply, ofChordSpace_of, hf, LinearMap.id_apply]
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (ofChordSpace_bijective k).2 x
  exact (LinearMap.congr_fun h y).trans (resolveChords_ofChordSpace k y).symm

/-- The STU relation: a diagram in which two neighbouring legs `p`, `q` have been merged at a new
trivalent vertex is resolved into the diagram with `p` before `q` minus that with `q` before
`p`. -/
theorem resolveChords_fuse (D : TangleDiagram Unit) {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (h : D.legs () = l₁ ++ p :: q :: l₂) :
    resolveChords k (of k _ (D.fuse p q hpq)) =
      resolveChords k (of k _ D) - resolveChords k (of k _ (D.permLegs (Equiv.swap p q))) := by
  rw [of_stu D hpq (Or.inr rfl) h, map_sub]

/-- The value on a diagram is the class that the library obtains by resolving all its trivalent
vertices one after the other. -/
theorem resolveChords_of (D : TangleDiagram Unit) :
    resolveChords k (of k _ D) = TangleDiagram.chordClass k D := by
  have hex : ∃ ρ : ClosedSpace k →ₗ[k] ChordDiagram.Space k 1,
      ∀ D : TangleDiagram Unit, ρ (of k _ D) = TangleDiagram.chordClass k D :=
    ⟨TangleSpace.lift (TangleDiagram.chordClass k)
      (fun _ _ h => TangleDiagram.chordClass_iso h)
      (fun D v _ _ hij => TangleDiagram.chordClass_swapSlots D v hij)
      (fun D _ _ hD hvw => TangleDiagram.chordClass_ihx D hD hvw)
      (fun D _ _ _ _ _ hpq _ hl => TangleDiagram.chordClass_fuse D hpq hl)
      (fun _ _ _ hs _ => absurd hs (by simp)), fun D => TangleSpace.lift_of _ _ _ _ _ _ D⟩
  obtain ⟨ρ, hρ⟩ := hex
  rw [← hρ]
  refine LinearMap.congr_fun (f := (resolveChords k).toLinearMap) (g := ρ) ?_ _
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (ofChordSpace_bijective k).2 x
  rw [LinearEquiv.coe_coe, resolveChords_ofChordSpace]
  refine (LinearMap.congr_fun (f := ρ.comp (ofChordSpace k)) (g := LinearMap.id) ?_ y).symm
  refine ChordDiagram.Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [LinearMap.comp_apply, LinearMap.id_apply, ofChordSpace_of_mk, hρ,
    TangleDiagram.chordClass_chordTangle, ← ChordDiagram.Space.ofWords_of_isCode k hw]
  congr 1
  funext c
  rw [Subsingleton.elim c 0]

/-- The difference of two chords side by side and two crossing chords stays as it is. -/
theorem resolveChords_sub :
    resolveChords k (of k _ parallelChords - of k _ crossedChords) =
      ChordDiagram.Space.of k (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) -
        ChordDiagram.Space.of k (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [map_sub, ← resolveChords_of_ofChordDiagram, ← resolveChords_of_ofChordDiagram,
    of_iso PrimitiveSanity.iso_parallelChords_ofChordDiagram,
    of_iso PrimitiveSanity.iso_crossedChords_ofChordDiagram]

/-- The tripod on a circle is resolved into two chords side by side minus two crossing chords. -/
theorem resolveChords_tripod :
    resolveChords k (of k _ tripod) =
      ChordDiagram.Space.of k (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) -
        ChordDiagram.Space.of k (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [of_tripod_eq_sub, resolveChords_sub]

/-- The resolution of the tripod is not zero. -/
theorem resolveChords_tripod_ne_zero : resolveChords ℤ (of ℤ _ tripod) ≠ 0 := by
  rw [(resolveChords ℤ).map_ne_zero_iff, of_tripod_eq_sub]
  exact of_parallelChords_sub_of_crossedChords_ne_zero ℤ

/-- The wheel with two spokes, a diagram with two trivalent vertices, is resolved into twice the
difference of two chords side by side and two crossing chords. -/
theorem resolveChords_wheel :
    resolveChords ℤ (of ℤ _ (wheelDiagram 2)) =
      2 • (ChordDiagram.Space.of ℤ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) -
        ChordDiagram.Space.of ℤ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) := by
  rw [of_wheelDiagram_two, map_nsmul, resolveChords_sub]

/-- If a closed diagram expands by STU relations to a sum of chord diagrams, then its resolution is
this sum. -/
theorem resolveChords_of_isChordExpansion {D : TangleDiagram Unit} {x : TangleDiagram Unit →₀ ℤ}
    (h : Published3.Jacobi.IsChordExpansion (fun _ => true) D x) :
    resolveChords ℤ (of ℤ _ D) = x.sum fun E c => c • resolveChords ℤ (of ℤ _ E) := by
  have hx : TangleSpace.mk ℤ (fun _ : Unit => SiteKind.circle) x =
      x.sum fun E c => c • of ℤ _ E := by
    conv_lhs => rw [← x.sum_single, map_finsuppSum]
    exact Finset.sum_congr rfl fun E _ =>
      (congrArg _ (Finsupp.smul_single_one E (x E)).symm).trans (map_smul _ _ _)
  rw [Published3.Jacobi.ChordExpansionSanity.of_eq_mk_circle h]
  change resolveChords ℤ (TangleSpace.mk ℤ (fun _ : Unit => SiteKind.circle) x) = _
  rw [hx, map_finsuppSum]
  exact Finset.sum_congr rfl fun E _ => map_smul (resolveChords ℤ) _ _

end Published2.JacobiDiagram.ResolutionSanity
