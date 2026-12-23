import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscBundle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.MeridianPosition
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.MeridianStraighten
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy

/-!
# A meridian as a circle round a bundle of one strand

A meridian of a strand, with the graph, is isotopic to the horizontal unit circle with a bundle
over its disc that consists of one upward strand of the same colour.

## Main results

* `Canon.SpaceRibbonGraph.exists_meridian_bundle`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo]

/-- A loop at the points `c` round a strand in a positive copy of space becomes the loop `c` round
a bundle of that one strand, the framing number being kept. -/
theorem exists_meridian_bundle (R : SpaceRibbonGraph r) (e : R.1.Strand) (K : SpatialFramedLink)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (haxis : ∀ x, φ x ∈ R.1.image ↔ x 0 = 0 ∧ x 1 = 0)
    {s : ℝ → ℝ} (hs : StrictMono s) (hsc : Continuous s)
    (hsd : ∀ z, s z ∈ R.1.domain e) (hrun : ∀ z, φ !₂[0, 0, z] = R.1.curve e (s z))
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hcurve : ∀ i t, K.curve i t = φ (c t))
    (hcn : ∀ t, ‖c t‖ ≤ 4 ∧ ¬(c t 0 = 0 ∧ c t 1 = 0))
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    ∃ (R' : SpaceRibbonGraph r) (K' : SpatialFramedLink)
      (eK : Fin K.numComponents ≃ Fin K'.numComponents)
      (hd' : Disjoint K'.toFramedLink.image R'.1.image),
      R'.1.IsDiscBundle 2 [(R.1.strandColour e, true)] ∧
      (∀ i, K'.framingNumber (eK i) = K.framingNumber i) ∧
      (∀ i t, K'.curve i t = c t) ∧
      R.IsIsotopic R' ∧
      ∀ V : UnrolledWeightModule r, (R.withLoops K.toFramedLink (fun _ => V) hd).IsIsotopic
        (R'.withLoops K'.toFramedLink (fun _ => V) hd') := by
  set B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 4
  have haxisNorm : ∀ z : ℝ, ‖(!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3))‖ = |z| := fun z => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.sqrt_sq_eq_abs]
  obtain ⟨h, hs', hi, hm, K', eK, hd₁, hfr, hc, hhφ, haxis', hiso, hloops⟩ :=
    R.exists_standard_meridian hφ hinj ho haxis K hcurve hd
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4) fun t =>
        ⟨mem_closedBall_zero_iff.2 (hcn t).1, (hcn t).2⟩
  set R₁ := ClosedEmbeddedRibbonGraph.map R hs' hi hm
  have hrun₁ : ∀ z, |z| ≤ (4 : ℝ) → R₁.1.curve e (s z) = !₂[0, 0, z] := fun z hz => by
    refine (R.1.curve_map hs' hi hm e (s z)).trans ?_
    rw [← hrun z]
    exact hhφ _ (mem_closedBall_zero_iff.2 ((haxisNorm z).trans_le hz))
  obtain ⟨R', e', him, hcol, hcoupon, hstrand, hiso', hunion⟩ :=
    exists_straight_strand R₁ e (a := 3) (ρ := 4) (by norm_num) (by norm_num)
      (fun x hx hxR => (haxis' x (mem_closedBall_zero_iff.2 hx)).1 hxR) hs hsc
      (fun z => by rcases e with i | i <;> exact hsd z) hrun₁
  have hd' : Disjoint K'.toFramedLink.image R'.1.image := by
    rw [him]
    exact hd₁
  have hcyl : ∀ x ∈ bundleCylinder 2, ‖x‖ ≤ 3 := fun x hx => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := sq_le_sq' (abs_le.1 hx.2).1 (abs_le.1 hx.2).2
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [hx.1]
  have hcol' : R'.1.strandColour e' = R.1.strandColour e :=
    hcol.trans (by rcases e with i | i <;> rfl)
  have hlane : ∀ j : Fin [(R.1.strandColour e, true)].length,
      Skein.lanePlace [(R.1.strandColour e, true)].length j = 0 := fun j => by
    simp [Skein.lanePlace]
    norm_num
  refine ⟨R', K', eK, hd', ⟨one_lt_two, fun c p hp hpC => ?_, fun a u hu huC => ?_,
    fun j z hz => ?_⟩, hfr, hc,
    hiso.trans _ _ _ (isIsotopic_of_isCarriedBy_id hiso'), fun V => ?_⟩
  · exact absurd (hcyl _ hpC) (not_le.2 (hcoupon c p hp))
  · obtain ⟨rfl, ⟨z, hz⟩, -, ⟨v, hv, hvel⟩, hband⟩ := hstrand a u hu (hcyl _ huC)
    refine ⟨⟨0, Nat.zero_lt_one⟩, ?_, ?_, hcol', v, -1, by linarith, hv, hvel, hband⟩
    · rw [hlane, hz]; simp
    · rw [hz]; simp
  · have hz2 : |z| ≤ 2 := abs_le.2 hz
    have hx : (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3)) ∈ R'.1.image := by
      rw [him]
      exact (haxis' _ (mem_closedBall_zero_iff.2 ((haxisNorm z).trans_le (by linarith)))).2
        ⟨by simp, by simp⟩
    rw [hlane]
    rcases hx with hx | hx
    · obtain ⟨a, u, hu, hau⟩ := mem_iUnion.1 hx
      exact ⟨a, u, hu, hau⟩
    · obtain ⟨c, p, hp, hcp⟩ := mem_iUnion.1 hx
      have := hcoupon c p hp
      rw [hcp, haxisNorm] at this
      linarith
  · -- the loops come first in the union
    set C : SpaceRibbonGraph r := K'.toFramedLink.toRibbonGraph fun _ => V
    have hC : C.1.image = K'.toFramedLink.image := FramedLink.image_toRibbonGraph _ _
    have h₁ : Disjoint R₁.1.image C.1.image := hC.symm ▸ hd₁.symm
    have h' : Disjoint R'.1.image C.1.image := hC.symm ▸ hd'.symm
    have first : ClosedEmbeddedRibbonGraph.IsIsotopic
        (SpaceRibbonGraph.withLoops R₁ K'.toFramedLink (fun _ => V) hd₁) (R₁.union C h₁) :=
      .rel _ _ (.of_hasPieces (EmbeddedRibbonGraph.hasPieces_union_comm C.1 R₁.1 h₁.symm))
    have last : ClosedEmbeddedRibbonGraph.IsIsotopic (R'.union C h')
        (R'.withLoops K'.toFramedLink (fun _ => V) hd') :=
      .rel _ _ (.of_hasPieces (EmbeddedRibbonGraph.hasPieces_union_comm R'.1 C.1 h'))
    exact (hloops V).trans _ _ _ (first.trans _ _ _ ((hunion C h₁ h').trans _ _ _ last))

end Canon.SpaceRibbonGraph

end
