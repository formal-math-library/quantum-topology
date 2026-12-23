import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FinitePoints
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SideAction
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.PunctureIsotopy
import Canon.Other.Proofs.Lemmas.Skein.ThreadedSkein
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalSlice
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ChordSections
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleCut

/-!
# The side of the chord acts on the slice of a coloured point

The skeins of the standard surface without its point furthest to the left, carried right of the
chord of the next surface, commute with the two curves that define a slice, and the loops round
the missing point act on the slice of colour `j` as the meridian of that colour.

## Main results

* `Canon.BHMVPlanar.sideRepresentation_mem_petalSlice`: the slice is invariant;
* `Canon.BHMVPlanar.sideRepresentation_flatLift_of_isPeripheralAt`: the value of a loop round the
  missing point.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F' : Type*}
  [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold J ∞ F']
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation J F'}
  {R : Type*} [CommRing R] {A : Rˣ} {f : F → F'}

/-- The skeins carried by a map commute with the curves off its image. -/
theorem commute_inducedMap_mk_flatLift (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) {γ : SimpleClosedCurve J F'}
    (h : Disjoint (range f) γ.range) (y : SkeinAlgebra o R A) :
    Commute (inducedMap R A hf hinj ho y) (mk o' R A γ.flatLift) := by
  induction y using induction_on with
  | h0 => rw [map_zero]; exact Commute.zero_left _
  | hadd p q hp hq => rw [map_add]; exact hp.add_left hq
  | hmk r L =>
    rw [map_smul, inducedMap_mk]
    refine Commute.smul_left ?_ r
    rw [commute_iff_eq, mk_mul_mk, mk_mul_mk]
    refine mk_eq_of_isIsotopic o' R A (FramedLink.stack_comm_of_disjoint _ _ (h.mono ?_
      γ.fst_image_flatLift.subset))
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hp
    exact mem_range_self _

end SkeinAlgebra

namespace SimpleClosedCurve

/-- Loops round one point of a closed oriented surface are isotopic. -/
theorem IsPeripheralAt.isIsotopic {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
    {U : TopologicalSpace.Opens S.carrier} {γ δ : SimpleClosedCurve (𝓡 2) U} {v : S.carrier}
    (hγ : γ.IsPeripheralAt v) (hδ : δ.IsPeripheralAt v) : γ.IsIsotopic δ := by
  obtain ⟨e, he, h⟩ := hδ.exists_loop_isIsotopic
  exact (hγ.isIsotopic_loop he one_pos).trans h.symm

end SimpleClosedCurve

namespace BHMVPlanar

open StandardSurface QuantumRep HandlebodyProfile RegularFunction
open Skein.Encircling (loopEigen)

variable {R : Type*} [CommRing R] {A : Rˣ} {g j : ℕ}

/-- The skeins right of the chord keep the slice. -/
theorem sideRepresentation_mem_petalSlice (hg : 0 < g)
    (y : SkeinAlgebra
      ((StandardCollar.orientation g).restrict (puncturedOpens ({base g} : Finset (Surface g))))
      R A) {v : bhmvStateSpace R A [g + 1]} (hv : v ∈ petalSlice A g j) :
    sideRepresentation (G := StandardCollar.surface (g + 1)) R A
      (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding hg)
      (injective_sideEmbedding hg) (isOrientationPreserving_sideEmbedding hg) y v ∈
        petalSlice A g j := by
  set ρ := sideRepresentation (G := StandardCollar.surface (g + 1)) R A
    (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding hg)
    (injective_sideEmbedding hg) (isOrientationPreserving_sideEmbedding hg)
  set π := bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1))
  have key : ∀ γ : SimpleClosedCurve (𝓡 2) (Surface (g + 1)),
      (∀ p ∈ γ.range, incl p 0 ≤ 9 / 2) → ∀ c : R,
        π (SkeinAlgebra.mk _ R A γ.flatLift) v = c • v →
          π (SkeinAlgebra.mk _ R A γ.flatLift) (ρ y v) = c • ρ y v := fun γ hγ c hc => by
    have h := (SkeinAlgebra.commute_inducedMap_mk_flatLift (R := R) (A := A)
      (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
      (isOrientationPreserving_sideEmbedding hg) (γ := γ) (by
        rw [range_sideEmbedding hg]
        exact disjoint_left.2 fun p hp hp' => absurd hp (not_lt.2 (hγ p hp'))) y).map π
    calc _ = ρ y (π (SkeinAlgebra.mk _ R A γ.flatLift) v) := (LinearMap.congr_fun h.eq v).symm
      _ = _ := by rw [hc, map_smul]
  rw [mem_petalSlice] at hv ⊢
  refine ⟨key _ (fun p hp => ?_) _ hv.1, key _ (fun p hp => ?_) _ hv.2⟩
  · rw [range_chordCurve, chordAbscissa_zero] at hp
    exact (hp : incl p 0 = 9 / 2).le
  · have h : incl p 0 = holeAbscissa 0 :=
      ((range_arcBand_zero g.succ_pos true).subset hp).1
    rw [h]
    norm_num [holeAbscissa]

/-- A loop round the missing point multiplies the slice by the eigenvalue of the colour. -/
theorem sideRepresentation_flatLift_of_isPeripheralAt (hg : 0 < g)
    {γ : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g)))}
    (hγ : γ.IsPeripheralAt (base g)) {v : bhmvStateSpace R A [g + 1]}
    (hv : v ∈ petalSlice A g j) :
    sideRepresentation (G := StandardCollar.surface (g + 1)) R A
      (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding hg)
      (injective_sideEmbedding hg) (isOrientationPreserving_sideEmbedding hg)
      (SkeinAlgebra.mk _ R A γ.flatLift) v = meridianEigenvalue A j • v := by
  obtain ⟨δ, κ, hδ, hκ, hiso⟩ := exists_isPeripheralAt_sideEmbedding hg
  have hγδ : γ.IsIsotopic δ :=
    @SimpleClosedCurve.IsPeripheralAt.isIsotopic (StandardCollar.surface g)
      (inferInstance : ConnectedSpace (Surface g)) _ γ δ (base g) hγ hδ
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ R A hγδ.flatLift]
  show bhmvRepresentation R A _ (SkeinAlgebra.inducedMap R A (contMDiff_sideEmbedding hg)
    (injective_sideEmbedding hg) (isOrientationPreserving_sideEmbedding hg) _) v = _
  rw [SkeinAlgebra.map_mk_flatLift R A _ _ _ δ κ fun t => (hκ t).symm,
    SkeinAlgebra.mk_eq_of_isIsotopic _ R A hiso.flatLift, (mem_petalSlice.1 hv).1]
  congr 1

end BHMVPlanar

end Canon

end
