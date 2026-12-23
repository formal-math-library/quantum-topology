import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LocalRelations.States
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.BoundaryChart

/-!
# The relations of stated skein algebras off the cuts

If values on the tangles of the pieces satisfy a skein or boundary relation in each piece, then so
do their state sums, for tangles that differ in a column off the cuts.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {R : Type*} [CommRing R]
  {B : Fin G.numPieces → Type*} [∀ k, AddCommMonoid (B k)] [∀ k, Module R (B k)]
  {v : ∀ k, StatedTangle (G.piece k).punctured → B k}
  (hv : ∀ k a b, StatedTangle.IsIsotopic a b → v k a = v k b)

/-- A point of a positive plane chart is interior. -/
lemma isInteriorPoint_of_planeChart {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured}
    (hψ : IsPositivePlaneChart S.puncturedOrientation ψ) (p : EuclideanSpace ℝ (Fin 2)) :
    (𝓡∂ 2).IsInteriorPoint (ψ p) :=
  (hψ.2.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (StatedCharacter.bijective_of_isPositiveFrame (hψ.2.2 p)).surjective
    BoundarylessManifold.isInteriorPoint

include hv

variable {c r : ℝ} {K : Set (FramedPoint S.punctured)} {E : Set ((S.punctured × ℝ) × ℤˣ)}

/-- The crossing relation of the pieces holds for state sums off the cuts. -/
theorem stateValue_kauffmanTriple {x y : R}
    (hrel : ∀ k a aA aB, IsStatedKauffmanTriple (G.piece k).puncturedOrientation a aA aB →
      v k a = x • v k aA + y • v k aB)
    {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured}
    (hψ : IsPositivePlaneChart S.puncturedOrientation ψ) (hoff : ∀ p, ψ p ∈ G.offCut)
    (hcol : IsColumn (ψ ∘ planePoint) modelBox c r K) {α αA αB : StatedTangle S.punctured}
    (h : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E crossingModel ∅ α)
    (hA : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E smoothingModelA ∅ αA)
    (hB : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E smoothingModelB ∅ αB)
    {β βA βB : ∀ k, Tangle (G.piece k).punctured} (hβ : G.IsPreimage α.toTangle β)
    (hβA : G.IsPreimage αA.toTangle βA) (hβB : G.IsPreimage αB.toTangle βB) :
    G.stateValue R v α β = x • G.stateValue R v αA βA + y • G.stateValue R v αB βB := by
  classical
  obtain ⟨k₀, ψ', hψ', hp⟩ := G.exists_isPositivePlaneChart_lift hψ hoff
  have hπ : ∀ p, G.proj k₀ ((ψ' ∘ planePoint) p) = (ψ ∘ planePoint) p := fun p => hp _
  have hint : ∀ p ∈ smoothingModelA ∩ modelBox, (𝓡∂ 2).IsInteriorPoint ((ψ ∘ planePoint) p) :=
    fun p _ => isInteriorPoint_of_planeChart hψ _
  have he : ∀ q ∈ (∅ : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)), q.1 ∈ modelBox :=
    fun q hq => hq.elim
  obtain ⟨t, ht, ev⟩ := exists_stateValue_eq_sum (R := R) hv hπ (fun p => hoff _) hcol hint he
    hA h hβA hβ
  obtain ⟨tA, htA, evA⟩ := exists_stateValue_eq_sum (R := R) hv hπ (fun p => hoff _) hcol hint he
    hA hA hβA hβA
  obtain ⟨tB, htB, evB⟩ := exists_stateValue_eq_sum (R := R) hv hπ (fun p => hoff _) hcol hint he
    hA hB hβA hβB
  rw [ev, evA, evB, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hrel k₀ _ _ _ ⟨ψ', c, r, _, _, hψ', isColumn_preimage hπ hcol, ht s hs, htA s hs, htB s hs⟩,
    MultilinearMap.map_update_add, MultilinearMap.map_update_smul, MultilinearMap.map_update_smul]

/-- The value of a trivial loop off the cuts splits off from state sums. -/
theorem stateValue_trivialLoop {d : R}
    (hrel : ∀ k b a, IsStatedTrivialLoop (G.piece k).puncturedOrientation b a → v k a = d • v k b)
    {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured}
    (hψ : IsPositivePlaneChart S.puncturedOrientation ψ) (hoff : ∀ p, ψ p ∈ G.offCut)
    {γ α : StatedTangle S.punctured} (hcol : IsColumn (ψ ∘ planePoint) modelBox c r γ.support)
    (h : AgreesInColumn (ψ ∘ planePoint) modelBox c r γ.support γ.statedEnds unknotModel ∅ α)
    {β δ : ∀ k, Tangle (G.piece k).punctured} (hβ : G.IsPreimage α.toTangle β)
    (hδ : G.IsPreimage γ.toTangle δ) :
    G.stateValue R v α β = d • G.stateValue R v γ δ := by
  classical
  obtain ⟨k₀, ψ', hψ', hp⟩ := G.exists_isPositivePlaneChart_lift hψ hoff
  have hπ : ∀ p, G.proj k₀ ((ψ' ∘ planePoint) p) = (ψ ∘ planePoint) p := fun p => hp _
  have hγ : AgreesInColumn (ψ ∘ planePoint) modelBox c r γ.support γ.statedEnds ∅ ∅ γ := by
    simp [AgreesInColumn, columnPiece, columnEnds]
  obtain ⟨t, ht, ev⟩ := exists_stateValue_eq_sum (R := R) hv hπ (fun p => hoff _) hcol
    (fun p hp => hp.1.elim) (fun q hq => hq.elim) hγ h hδ hβ
  rw [ev, stateValue, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hK : G.framedProj k₀ ⁻¹' γ.support =
      (⟨δ k₀, s k₀⟩ : StatedTangle (G.piece k₀).punctured).support := (hδ k₀).symm
  rw [hrel k₀ ⟨δ k₀, s k₀⟩ _ ⟨ψ', c, r, hψ', hK ▸ isColumn_preimage hπ hcol, hK ▸ ht s hs⟩,
    MultilinearMap.map_update_smul, update_eq_self]

/-- The value of a cap at a boundary edge off the cuts splits off from state sums. -/
theorem stateValue_capExtension {ε ε' : ℤˣ} {x : R}
    (hrel : ∀ k b a, IsCapExtension (G.piece k).puncturedOrientation ε ε' b a →
      v k a = x • v k b)
    {ψ : EuclideanHalfSpace 2 → S.punctured}
    (hψ : IsPositiveHalfPlaneChart S.puncturedOrientation ψ) (hoff : ∀ p, ψ p ∈ G.offCut)
    {γ α : StatedTangle S.punctured} (hcol : IsColumn (ψ ∘ halfPlanePoint) halfBox c r γ.support)
    (hgap : IsHeightGap (ψ (halfPlanePoint 0)) c r γ.support)
    (h : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r γ.support γ.statedEnds capModel
      {(capHighEnd, ε), (capLowEnd, ε')} α)
    {β δ : ∀ k, Tangle (G.piece k).punctured} (hβ : G.IsPreimage α.toTangle β)
    (hδ : G.IsPreimage γ.toTangle δ) :
    G.stateValue R v α β = x • G.stateValue R v γ δ := by
  classical
  obtain ⟨k₀, ψ', hψ', hp⟩ := G.exists_isPositiveHalfPlaneChart_lift hψ hoff
  have hπ : ∀ p, G.proj k₀ ((ψ' ∘ halfPlanePoint) p) = (ψ ∘ halfPlanePoint) p := fun p => hp _
  have hγ : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r γ.support γ.statedEnds ∅ ∅ γ := by
    simp [AgreesInColumn, columnPiece, columnEnds]
  have he : ∀ q ∈ ({(capHighEnd, ε), (capLowEnd, ε')} : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)),
      q.1 ∈ halfBox := by
    rintro q (rfl | rfl) <;> refine ⟨by simp [capHighEnd, capLowEnd], fun i => ?_⟩ <;>
      fin_cases i <;> simp [capHighEnd, capLowEnd, abs_lt] <;> norm_num
  obtain ⟨t, ht, ev⟩ := exists_stateValue_eq_sum (R := R) hv hπ (fun p => hoff _) hcol
    (fun p hp => hp.1.elim) he hγ h hδ hβ
  rw [ev, stateValue, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hK : G.framedProj k₀ ⁻¹' γ.support =
      (⟨δ k₀, s k₀⟩ : StatedTangle (G.piece k₀).punctured).support := (hδ k₀).symm
  have hg : IsHeightGap (ψ' (halfPlanePoint 0)) c r (G.framedProj k₀ ⁻¹' γ.support) :=
    isHeightGap_preimage (by rw [hp]; exact hoff _) (by rw [hp]; exact hgap)
  rw [hrel k₀ ⟨δ k₀, s k₀⟩ _
      ⟨ψ', c, r, hψ', hK ▸ isColumn_preimage hπ hcol, hK ▸ hg, hK ▸ ht s hs⟩,
    MultilinearMap.map_update_smul, update_eq_self]

/-- The relation of boundary triples holds for state sums off the cuts. -/
theorem stateValue_boundaryTriple {x y : R}
    (hrel : ∀ k a a' b, IsBoundaryTriple (G.piece k).puncturedOrientation a a' b →
      v k a = x • v k a' + y • v k b)
    {ψ : EuclideanHalfSpace 2 → S.punctured}
    (hψ : IsPositiveHalfPlaneChart S.puncturedOrientation ψ) (hoff : ∀ p, ψ p ∈ G.offCut)
    (hcol : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hgap : IsHeightGap (ψ (halfPlanePoint 0)) c r K) {α α' γ : StatedTangle S.punctured}
    (h : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E strandsModel
      {(strandHighEnd, -1), (strandLowEnd, 1)} α)
    (h' : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E strandsModel
      {(strandHighEnd, 1), (strandLowEnd, -1)} α')
    (hγ : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E turnbackModel ∅ γ)
    {β β' δ : ∀ k, Tangle (G.piece k).punctured} (hβ : G.IsPreimage α.toTangle β)
    (hβ' : G.IsPreimage α'.toTangle β') (hδ : G.IsPreimage γ.toTangle δ) :
    G.stateValue R v α β = x • G.stateValue R v α' β' + y • G.stateValue R v γ δ := by
  classical
  obtain ⟨k₀, ψ', hψ', hp⟩ := G.exists_isPositiveHalfPlaneChart_lift hψ hoff
  have hπ : ∀ p, G.proj k₀ ((ψ' ∘ halfPlanePoint) p) = (ψ ∘ halfPlanePoint) p := fun p => hp _
  have hint : ∀ p ∈ turnbackModel ∩ halfBox,
      (𝓡∂ 2).IsInteriorPoint ((ψ ∘ halfPlanePoint) p) := fun p hp => by
    refine (hψ.2.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (StatedCharacter.bijective_of_isPositiveFrame (hψ.2.2 _)).surjective ?_
    rw [isInteriorPoint_halfPlane, val_halfPlanePoint (hp.2.1)]
    have := le_of_mem_turnbackModel hp.1
    simp
    linarith
  have he : ∀ ε ε', ∀ q ∈ ({(strandHighEnd, ε), (strandLowEnd, ε')} :
      Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)), q.1 ∈ halfBox := by
    rintro ε ε' q (rfl | rfl) <;> refine ⟨by simp [strandHighEnd, strandLowEnd], fun i => ?_⟩ <;>
      fin_cases i <;> simp [strandHighEnd, strandLowEnd, abs_lt] <;> norm_num
  obtain ⟨t, ht, ev⟩ := exists_stateValue_eq_sum (R := R) hv hπ (fun p => hoff _) hcol hint
    (he _ _) hγ h hδ hβ
  obtain ⟨t', ht', ev'⟩ := exists_stateValue_eq_sum (R := R) hv hπ (fun p => hoff _) hcol hint
    (he _ _) hγ h' hδ hβ'
  obtain ⟨t'', ht'', ev''⟩ := exists_stateValue_eq_sum (R := R) hv hπ (fun p => hoff _) hcol hint
    (fun q hq => hq.elim) hγ hγ hδ hδ
  rw [ev, ev', ev'', Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hg : IsHeightGap (ψ' (halfPlanePoint 0)) c r (G.framedProj k₀ ⁻¹' K) :=
    isHeightGap_preimage (by rw [hp]; exact hoff _) (by rw [hp]; exact hgap)
  rw [hrel k₀ _ _ _ ⟨ψ', c, r, _, _, hψ', isColumn_preimage hπ hcol, hg, ht s hs, ht' s hs,
      ht'' s hs⟩,
    MultilinearMap.map_update_add, MultilinearMap.map_update_smul, MultilinearMap.map_update_smul]

end Canon.SurfaceGluing

end
