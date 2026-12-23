import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.TrivialLoops
import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.AlgebraMap
import Canon.Other.Proofs.Lemmas.Skein.Stated.Relators
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Vertical
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.GeneralPosition
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.PositivePosition

/-!
# Crossing-free diagrams span the algebra of Bonahon and Wong

A tangle with regular shadow is resolved crossing by crossing, and a trivial loop of an embedded
diagram is split off as a scalar. Neither step changes the signed ends, and both use only the
Kauffman bracket relations.

## Main results

* `Canon.Skein.BWStatedSkein.mk_mem_span_loopFreeClasses`
* `Canon.Skein.BWStatedSkein.mk_mem_span_crossingFree`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.BWStatedSkein

section Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {R : Type*} [CommRing R]

/-- The classes of the embedded diagrams with given signed ends. -/
def embeddedClasses (o : ManifoldOrientation (𝓡∂ 2) F) (A : Rˣ)
    (E : Set ((F × ℝ) × ℤˣ)) : Set (BWStatedSkein o A) :=
  {x | ∃ β : StatedTangle F,
    β.toTangle.IsEmbeddedDiagram ∧ β.statedEnds = E ∧ x = mk o A β}

/-- A stated tangle with regular shadow is a combination of embedded diagrams with its signed
ends. -/
theorem mk_mem_span_embeddedClasses [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F) (A : Rˣ)
    {α : StatedTangle F} (hα : α.toTangle.IsRegular) :
    mk o A α ∈ Submodule.span R (embeddedClasses o A α.statedEnds) := by
  induction hn : α.toTangle.shadowCrossings.ncard using Nat.strong_induction_on generalizing α with
  | _ n ih =>
  rcases eq_empty_or_nonempty α.toTangle.shadowCrossings with h0 | ⟨x, hx⟩
  · exact Submodule.subset_span
      ⟨α, Tangle.isEmbeddedDiagram_of_shadowCrossings_eq_empty hα.isVertical h0, rfl, rfl⟩
  obtain ⟨α', αA, αB, hiso, ht, hE, hrA, hrB, hcA, hcB, hEA, hEB⟩ := exists_resolution o hα hx
  have hlt : (α.toTangle.shadowCrossings \ {x}).ncard < n :=
    hn ▸ ncard_sdiff_singleton_lt_of_mem hx hα.finite
  rw [mk_congr hiso, mk_kauffman ht]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · rw [← hE, ← hEA]
    exact ih _ hlt hrA (by rw [hcA])
  · rw [← hE, ← hEB]
    exact ih _ hlt hrB (by rw [hcB])

end Surface

variable {S : MarkedSurface} {R : Type*} [CommRing R] (A : Rˣ)

/-- The classes of the embedded diagrams without trivial loops with given signed ends. -/
def loopFreeClasses (E : Set ((S.punctured × ℝ) × ℤˣ)) :
    Set (BWStatedSkein S.puncturedOrientation A) :=
  {x | ∃ β : StatedTangle S.punctured, β.toTangle.IsEmbeddedDiagram ∧
    (∀ i, ¬β.toTangle.IsTrivialLoop i) ∧ β.statedEnds = E ∧
      x = mk S.puncturedOrientation A β}

/-- An embedded diagram is a combination of embedded diagrams without trivial loops with its
signed ends. -/
theorem mk_mem_span_loopFreeClasses_of_isEmbeddedDiagram {α : StatedTangle S.punctured}
    (hd : α.toTangle.IsEmbeddedDiagram) :
    mk S.puncturedOrientation A α ∈ Submodule.span R (loopFreeClasses A α.statedEnds) := by
  induction hn : α.numLoops using Nat.strong_induction_on generalizing α with
  | _ m ih =>
  by_cases ht : ∀ i, ¬α.toTangle.IsTrivialLoop i
  · exact Submodule.subset_span ⟨α, hd, ht, rfl, rfl⟩
  push Not at ht
  obtain ⟨i, f, hf, hrim⟩ := ht
  obtain ⟨γ, β, k, h0, h1, hγd, hk, hβd, hlt, hends, -, -, hiso⟩ := exists_loopSplit hd i
  obtain ⟨n, hn'⟩ := MarkedSurface.exists_smul_one_of_isTrivialLoop R A h0 h1 hγd (k := k)
    ⟨f, hf, by rw [hk]; exact hrim⟩
  obtain ⟨θ, hθ⟩ := exists_algHom_skeinAlgebra_bwStated S.puncturedOrientation A
  have h := hθ _ γ (Tangle.isClosedLinkOf_loopsLink h0)
  rw [hn', MulOpposite.op_smul, MulOpposite.op_one, map_smul, map_one] at h
  rw [mk_congr hiso, ← mk_mul_mk, ← h, mul_smul_comm, mul_one, ← hends]
  exact Submodule.smul_mem _ _ (ih _ (hn ▸ hlt) hβd rfl)

/-- A stated tangle with regular shadow is a combination of embedded diagrams without trivial
loops with its signed ends. -/
theorem mk_mem_span_loopFreeClasses {α : StatedTangle S.punctured} (hα : α.toTangle.IsRegular) :
    mk S.puncturedOrientation A α ∈ Submodule.span R (loopFreeClasses A α.statedEnds) := by
  refine Submodule.span_le.2 ?_ (mk_mem_span_embeddedClasses S.puncturedOrientation A hα)
  rintro _ ⟨β, hβd, hE, rfl⟩
  rw [SetLike.mem_coe, ← hE]
  exact mk_mem_span_loopFreeClasses_of_isEmbeddedDiagram A hβd

/-- A stated tangle whose ends lie at distinct points is a combination of embedded diagrams
without trivial loops with its signed ends. -/
theorem mk_mem_span_loopFreeClasses_of_injective {α : StatedTangle S.punctured}
    (hα : Injective fun p : α.End => (α.endPoint p).proj.1) :
    mk S.puncturedOrientation A α ∈ Submodule.span R (loopFreeClasses A α.statedEnds) := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) := (𝓡∂ 2).secondCountableTopology
  have : LocallyCompactSpace (EuclideanHalfSpace 2) := (𝓡∂ 2).locallyCompactSpace
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  have : SecondCountableTopology S.punctured :=
    (Topology.IsInducing.subtypeVal).secondCountableTopology
  have : LocallyCompactSpace S.punctured := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2)
      _
  obtain ⟨β, hαβ, hends, himm, hfin, htr⟩ := α.exists_isIsotopic_general_position hα
  obtain ⟨γ, hβγ, hreg, hγ⟩ :=
    himm.exists_isRegular_isIsotopic S.puncturedOrientation hfin htr β.state
  rw [mk_congr hαβ, mk_congr (α := β) hβγ,
    show α.statedEnds = γ.statedEnds from (hγ.trans hends).symm]
  exact mk_mem_span_loopFreeClasses A hreg

/-- With a marked point on every boundary circle the algebra of Bonahon and Wong is spanned by the
stated tangles without crossing and without trivial loop. -/
theorem mk_mem_span_crossingFree
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (α : StatedTangle S.punctured) :
    mk S.puncturedOrientation A α ∈ Submodule.span R
      (mk S.puncturedOrientation A '' {β : StatedTangle S.punctured |
        β.toTangle.IsEmbeddedDiagram ∧ ∀ i, ¬β.toTangle.IsTrivialLoop i}) := by
  obtain ⟨α₁, hiso, -, hinj⟩ := exists_isotopic_positive_ends hb α
  rw [mk_congr hiso]
  refine Submodule.span_mono ?_ (mk_mem_span_loopFreeClasses_of_injective A hinj)
  rintro _ ⟨β, hd, hl, -, rfl⟩
  exact ⟨β, ⟨hd, hl⟩, rfl⟩

end Canon.Skein.BWStatedSkein

end
