import Canon.Bridge.Proofs.Diagram.ConnectSumLink
import Canon.Knot.CrossingNumber
import Canon.Knot.PrimeLink
import Canon.Lemmas.Diagram.ConnectSumSplit
import Canon.Lemmas.Diagram.DualState
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.LinkSumCard
import Canon.Lemmas.Knot.Menasco.UnknotSummand

/-!
# Minimal diagrams of prime knots

* `VolumeConjecture.Expansion.crossingNumber_le`: a code bounds the crossing number.
* `VolumeConjecture.Expansion.isPrime_of_minimal`: a code of a prime knot with as many crossings
  as the crossing number is a prime code.
* `VolumeConjecture.Expansion.HasPrimeLeastDiagrams`: all codes of a knot with as many crossings as
  the crossing number are prime.
-/

open scoped Manifold

namespace VolumeConjecture.Expansion

open Knot Diagram

variable {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : PD} {o : P.Orientation}

/-- The crossings of a code of a knot are at least as many as the crossing number. -/
theorem crossingNumber_le (h : P.IsDiagramOf o L) : crossingNumber L ≤ P.numCrossings :=
  Nat.sInf_le h.exists_crossingNumber_eq

/-- A knot that is another one up to orientation has no larger crossing number. -/
theorem crossingNumber_le_of_unorientedEquivalent (h : L.UnorientedEquivalent L') :
    crossingNumber L' ≤ crossingNumber L := by
  obtain ⟨σ, ε, h⟩ := h
  obtain rfl : σ = 1 := Subsingleton.elim _ _
  rw [Link.reindex_one] at h
  obtain ⟨P, o, hP, hc⟩ := PD.exists_isDiagramOf_numCrossings_eq L
  obtain ⟨D, hD, hn⟩ := hP.exists_crossingNumber_eq
  refine hc ▸ Nat.sInf_le ⟨D.reorient ε, (hD.reorient ε).of_isotopic h, ?_⟩
  rw [PlaneDiagram.crossingNumber_reorient, hn]

/-- **A minimal code of a prime knot is prime.** -/
theorem isPrime_of_minimal (hK : L.toSphere.IsPrime) (hP : P.IsDiagramOf o L)
    (hmin : P.numCrossings = crossingNumber L) : P.IsPrime := by
  by_contra hp
  obtain ⟨A, B, a, b, hA, -, hA0, hB0, hi⟩ := PD.exists_iso_connectSum_of_not_isPrime
    (PD.isConnected_of_numComponents_eq_one _ hP.numComponents_eq) hp
  obtain ⟨n₁, n₂, oA, oB, l₁, l₂, L', hlA, hlB, hsum, heq⟩ :=
    PD.exists_isConnectedSum_of_iso_connectSum hA hi hP
  have hnum : A.numCrossings + B.numCrossings = P.numCrossings := hi.numCrossings_eq
  have hle := crossingNumber_le_of_unorientedEquivalent heq
  have hcard := hsum.card_eq
  rcases hK.2 n₁ n₂ l₁ l₂ L' (Link.unorientedEquivalent_toSphere_iff.2 heq) hsum with
    ⟨rfl, hu⟩ | ⟨rfl, hu⟩
  · obtain rfl : n₂ = 1 := by omega
    obtain ⟨σ, hσ⟩ := hsum.exists_isotopicB_sublink_of_unknot_left
      (Link.isotopicB_unknot_of_unorientedEquivalent hu)
    obtain rfl : σ = Equiv.refl _ := Subsingleton.elim _ _
    have := crossingNumber_le (hlB.of_isotopic (L' := L') hσ.symm)
    omega
  · obtain rfl : n₁ = 1 := by omega
    obtain ⟨σ, hσ⟩ := hsum.comm_links.exists_isotopicB_sublink_of_unknot_left
      (Link.isotopicB_unknot_of_unorientedEquivalent hu)
    obtain rfl : σ = Equiv.refl _ := Subsingleton.elim _ _
    have := crossingNumber_le (hlA.of_isotopic (L' := L') hσ.symm)
    omega

/-- A knot that is a prime knot up to its direction is prime. -/
theorem isPrime_of_unorientedEquivalent {n : ℕ}
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : K.UnorientedEquivalent K') (hK : K.IsPrime) : K'.IsPrime :=
  ⟨fun ⟨h1, h2, h3⟩ => hK.1 ⟨h1, h2, h.trans h3⟩,
    fun n₁ n₂ L₁ L₂ l hl hsum => hK.2 n₁ n₂ L₁ L₂ l (hl.trans h.symm) hsum⟩

/-- Every diagram of the knot `K`, with either direction, is prime if it has as many crossings as
the crossing number: a circle that meets it in two points has an arc without crossings on one
side. -/
def HasPrimeLeastDiagrams (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Prop :=
  ∀ ⦃L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1⦄ ⦃P : PD⦄ ⦃o : P.Orientation⦄,
    L.toSphere.UnorientedEquivalent K → P.IsDiagramOf o L → P.numCrossings = crossingNumber L →
      P.IsPrime

/-- Prime knots have prime least diagrams. -/
theorem hasPrimeLeastDiagrams_of_isPrime
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : K.IsPrime) :
    HasPrimeLeastDiagrams K :=
  fun _ _ _ hL hP hmin => isPrime_of_minimal (isPrime_of_unorientedEquivalent hL.symm hK) hP hmin

end VolumeConjecture.Expansion
