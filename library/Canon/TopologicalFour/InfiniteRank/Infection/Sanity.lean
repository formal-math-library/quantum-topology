/-
Tests for infection.
-/
import Canon.TopologicalFour.InfiniteRank.Infection
import Canon.Knot.SatelliteLink.Sanity
import Canon.Lemmas.Knot.FoldedTrefoil
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.TopologicalFour.InfiniteRank.Infection.IsInfection
import Canon.Lemmas.TopologicalFour.InfiniteRank.Infection.Pieces
import Canon.Lemmas.TopologicalFour.InfiniteRank.StrandsMeridian

/-!
# Tests for infection

* Infection of the positive Hopf link by `J` is `J`.
* Infection by an unknot gives back the link without the infection curve; in particular infection
  of the Hopf link by an unknot is no trefoil.
* The linking numbers of an infection by an unknot are those of the link.
* Strands through a disc, twisted `f` times, become parallel copies of `J` with framing `f`.
* Every link of a knot and the axis `z = 0` has an infection by every knot.
* The result is fixed up to isotopy for given data, and depends on `J` only up to isotopy.
-/

noncomputable section

namespace TopologicalFour

open scoped Manifold ContDiff
open Metric (sphere)
open Knot

variable {n : ℕ} {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {R : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
  {J J' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- An unknot with the meridian of an oriented zero-framed tube, infected by `J`, becomes `J`. -/
theorem isInfection_meridianPair
    {u : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hu : u.IsotopicB unknot.toSphere) (U : Tube u) (hz : U.IsZeroFramed)
    (ho : U.PreservesOrientation o) :
    IsInfection o (U.meridianPair 0) J J := by
  refine ⟨fun _ s => (s, 0), u, U, U.meridianPair 0, hu, hz, ho, fun i s => ?_, fun s => ?_,
    Link.IsotopicB.refl _, ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (U.core 0 s).symm
  · rfl
  · have e : (fun _ => 0 : Fin 1 → Fin 1) = id := funext fun i => Subsingleton.elim _ _
    rw [e]
    exact (isSatelliteLink_cores_iff J).2 (Link.IsotopicB.refl _)

/-- The curve of infection of this example is a positive meridian: it links the knot once. -/
theorem exists_isInfection_linkingNumber_one :
    ∃ R : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      R.sphereLinkingNumber 0 1 = 1 ∧
        ∀ K, IsInfection (Manifold.sphereOrientation 3) R K K := by
  obtain ⟨U, hf, ho⟩ :=
    Tube.exists_hasFraming_preservesOrientation (Manifold.sphereOrientation 3) unknot.toSphere 0
  refine ⟨U.meridianPair 0, ?_, fun K => isInfection_meridianPair (Link.IsotopicB.refl _) U
    (U.isZeroFramed_iff_forall_hasFraming_zero.2 hf) ho⟩
  exact (U.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair).1 ho 0

/-- Infection by an unknot gives back the link without the curve of infection. -/
theorem IsInfection.isotopicB_sublink (h : IsInfection o R J L)
    (hJ : J.IsotopicB unknot.toSphere) : L.IsotopicB (R.sublink Fin.castSuccEmb) := by
  obtain ⟨P, u, U, R', hu, hz, ho, hP, -, hR, hL⟩ := h
  have hL' : IsSatelliteLink o u 0 (fun _ => 0) P L :=
    hL.of_isotopic_companion (hJ.trans hu.symm)
  have hR' : IsSatelliteLink o u 0 (fun _ => 0) P (R'.sublink Fin.castSuccEmb) :=
    isSatelliteLink_knot_iff.2
      ⟨hL.1, hL.2.1, U, hz, ho, R'.sublink Fin.castSuccEmb, fun i s => hP i s,
        Link.IsotopicB.refl _⟩
  exact (hL'.isotopicB hR').trans (hR.sublink _).symm

/-- So infection by an unknot keeps the linking numbers of the other components. -/
theorem IsInfection.sphereLinkingNumber_eq (h : IsInfection o R J L)
    (hJ : J.IsotopicB unknot.toSphere) (i j : Fin n) :
    L.sphereLinkingNumber i j = R.sphereLinkingNumber i.castSucc j.castSucc := by
  rw [(h.isotopicB_sublink hJ).sphereLinkingNumber_eq i j, Link.sphereLinkingNumber_sublink]
  rfl

/-- A knot isotopic to an unknot infects the positive Hopf link to no trefoil. -/
theorem not_isInfection_foldedTrefoil
    {u : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hu : u.IsotopicB unknot.toSphere) (U : Tube u) (hJ : J.IsotopicB unknot.toSphere) :
    ¬ IsInfection o (U.meridianPair 0) J foldedTrefoil.toSphere := by
  intro h
  refine not_isotopic_foldedTrefoil_toSphere_unknot ((h.isotopicB_sublink hJ).trans ?_)
  have e : (U.meridianPair 0).sublink Fin.castSuccEmb = u := Link.ext fun i s => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  rwa [e]

/-- The infection depends on `J` only through its isotopy class. -/
theorem IsInfection.of_isotopic_knot (h : IsInfection o R J L) (hJ : J.IsotopicB J') :
    IsInfection o R J' L := by
  obtain ⟨P, u, U, R', hu, hz, ho, hP, hm, hR, hL⟩ := h
  exact ⟨P, u, U, R', hu, hz, ho, hP, hm, hR, hL.of_isotopic_companion hJ⟩

/-- The infection is a class of links up to isotopy. -/
theorem IsInfection.of_isotopic (h : IsInfection o R J L) (hL : L'.IsotopicB L) :
    IsInfection o R J L' := by
  obtain ⟨P, u, U, R', hu, hz, ho, hP, hm, hR, hS⟩ := h
  exact ⟨P, u, U, R', hu, hz, ho, hP, hm, hR, hS.of_isotopic hL⟩

/-- Strands through a disc bounded by the curve of infection are tied into `J` with no twisting:
with the twist `f` they become parallel copies of `J` with framing `f`. -/
theorem isInfection_strandsMeridian {k : ℕ} {f : ℤ}
    {u : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hu : u.IsotopicB unknot.toSphere) (U : Tube u) (hz : U.IsZeroFramed)
    (ho : U.PreservesOrientation o)
    {D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    (hD : ∀ i t, D i.castSucc t = U 0 (parallelPattern k f i t))
    (hm : ∀ t, D (Fin.last k) t = U.meridian 0 0 t)
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} (hL : IsParallelLink o f J L) :
    IsInfection o D J L :=
  ⟨parallelPattern k f, u, U, D, hu, hz, ho, hD, hm, Link.IsotopicB.refl _, hL⟩

open InfiniteRank.Infection in
/-- Every link formed by a knot and the axis has an infection by every knot: the winding number of
the knot about the axis is arbitrary, zero included. -/
theorem exists_isInfection_axis
    (Rη : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h1 : ∀ t, Rη 1 t = CappedTube.linkPoint (Circle.exp t) 0)
    (J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ L, IsInfection (Manifold.sphereOrientation 3) Rη J L := by
  set K := Rη.sublink Fin.castSuccEmb
  have hK : ∀ t, K 0 t = Rη 0 t := fun t => rfl
  have hR : ∀ t, SphereTube.zCoord (K 0 t).1 ≠ 0 := fun t hz => by
    have hw : SphereTube.wCoord (K 0 t).1 ≠ 0 := fun hw => by
      have h := CappedTube.norm_sq_zCoord_add (K 0 t)
      simp [hz, hw] at h
    obtain ⟨φ, hφ⟩ := CappedTube.exists_eq_linkPoint hw
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp s = φ := ⟨_, Circle.exp_arg φ⟩
    rw [hz, smul_zero, ← h1, hK] at hφ
    exact absurd (Rη.injective hφ).1 (by decide)
  obtain ⟨T, hT, -, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ
    (Set.subset_univ _)
  obtain ⟨T₂, hz₂, ho₂, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere J isOpen_univ
    (Set.subset_univ _)
  obtain ⟨r, T₁, hr, -, h⟩ := exists_isNarrow T hT hR
  refine ⟨_, isInfection_infectLink hr T₂ hz₂ ho₂ hR (fun t => ?_) Rη (fun t => (hK t).symm) h1⟩
  have h0 := h (t, 0)
  rw [T₁.core] at h0
  nlinarith [norm_pos_iff.2 (hR t)]

end TopologicalFour

end
