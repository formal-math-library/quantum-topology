import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramIndices
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CircleEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.Juxtaposition
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SplitKirby

/-!
# Labelled diagrams of blow-ups

A blow-up is drawn by a labelled diagram of the link with a kinked circle of a new label above it,
and the weighted sum is then that of the link times one of the two Gauss sums.

## Main results

* `Canon.colouringSum_kinkCircleDiagram`: a kinked circle has one of the Gauss sums as weighted sum.
* `Canon.SpatialFramedLink.IsUnitCircleAdded.exists_stackLabelled`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

namespace SlicedTangle

/-- The kinked circle with its only label is labelled by its component. -/
theorem isComponentLabelled_kinkCircleDiagram :
    ∀ o, (kinkCircleDiagram (0 : Fin 1) o).IsComponentLabelled := by
  unfold IsComponentLabelled; decide +kernel

/-- The code of a circle with a kink is the curl of the sign of the kink. -/
theorem linkDiagram_kinkCircleDiagram_isIso : ∀ o,
    (kinkCircleDiagram (0 : Fin 1) o).linkDiagram.IsIso
      (if o then LinkDiagram.curl else LinkDiagram.curl.mirror) := by
  intro o
  cases o <;> exact ⟨rfl, Equiv.refl _, by decide +kernel, by decide +kernel⟩

end SlicedTangle

section Sums

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [HasScalarEnd_o k (𝟙_ C)] [Finite (SimpleClass C)]

/-- The weighted sum of a kinked circle is the Gauss sum of the sign of the kink. -/
theorem colouringSum_kinkCircleDiagram (o : Bool)
    (ho : (SlicedTangle.kinkCircleDiagram (0 : Fin 1) o).IsComponentLabelled) :
    colouringSum k C (SlicedTangle.kinkCircleDiagram (0 : Fin 1) o) ho =
      if o then gaussSum k C else gaussSumInv k C := by
  have hinv : ∀ X : C, [HasScalarEnd_o k X] →
      endScalar k (catTrace (RibbonCategory.twist X).inv) =
        (twistScalar k X)⁻¹ * qdim k X := fun X _ => by
    have h1 : endScalar k (RibbonCategory.twist X).inv = (twistScalar k X)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        rw [twistScalar, ← endScalar_comp, Iso.inv_hom_id, endScalar_id])
    conv_lhs => rw [← endScalar_smul_id (k := k) (RibbonCategory.twist X).inv, catTrace_smul,
      endScalar_smul, catTrace_id, h1]
    rfl
  rw [colouringSum]
  cases o <;>
    simp only [Fin.prod_univ_one, SlicedTangle.eval_kinkCircleDiagram_true,
      SlicedTangle.eval_kinkCircleDiagram_false, endScalar_catTrace_twist, hinv, gaussSum,
      gaussSumInv, if_true, Bool.false_eq_true, if_false] <;>
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (SimpleClass C)) _ _ fun f => ?_ <;>
    simp [Equiv.funUnique] <;> ring

end Sums

namespace SpatialFramedLink

variable {A B : SpatialFramedLink}

/-- A blow-up of a link with a labelled diagram is drawn, up to isotopy and reversal of
components, by the diagram with a kinked circle above it, whose sign is counted by the numbers
of positive and negative eigenvalues. -/
theorem IsUnitCircleAdded.exists_stackLabelled (h : A.IsUnitCircleAdded B) {m : ℕ}
    {d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] []}
    (hd : d.linkDiagram.RepresentsFramed A) :
    ∃ (o : Bool) (B' : SpatialFramedLink),
      B.IsIsotopicUnoriented B' ∧
      (d.stackLabelled (SlicedTangle.kinkCircleDiagram (0 : Fin 1) o)).linkDiagram.RepresentsFramed
        B' ∧
      B'.sigmaPos = A.sigmaPos + (if o then 1 else 0) ∧
      B'.sigmaNeg = A.sigmaNeg + if o then 0 else 1 := by
  obtain ⟨C, B', hC, hBB, hU⟩ := h.exists_split_of_representsFramed hd
  obtain ⟨o, rfl⟩ :
      ∃ o : Bool, C = if o then LinkDiagram.curl else LinkDiagram.curl.mirror := by
    rcases hC with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  have hiso := (SlicedTangle.linkDiagram_stackLabelled_isIso d
    (SlicedTangle.kinkCircleDiagram (0 : Fin 1) o)).trans
    ((LinkDiagram.isIso_refl d.linkDiagram).disjointUnion
      (SlicedTangle.linkDiagram_kinkCircleDiagram_isIso o))
  refine ⟨o, B', hBB, LinkDiagram.RepresentsFramed.of_isIso hU hiso.symm, ?_⟩
  obtain ⟨κ, hl, hr⟩ := (LinkDiagram.Split.disjointUnion d.linkDiagram
    (if o then LinkDiagram.curl else LinkDiagram.curl.mirror)).exists_componentEquiv
  obtain ⟨hp, hn⟩ := (LinkDiagram.Split.disjointUnion d.linkDiagram
    (if o then LinkDiagram.curl else LinkDiagram.curl.mirror)).index_eq hl hr
  rw [hU.indices_eq_inertia.1, hd.indices_eq_inertia.1] at hp
  rw [hU.indices_eq_inertia.2, hd.indices_eq_inertia.2] at hn
  cases o
  · exact ⟨hp.trans (congrArg _ LinkDiagram.indices_curl_mirror.1),
      hn.trans (congrArg _ LinkDiagram.indices_curl_mirror.2)⟩
  · exact ⟨hp.trans (congrArg _ LinkDiagram.indices_curl.1),
      hn.trans (congrArg _ LinkDiagram.indices_curl.2)⟩

end SpatialFramedLink

end Canon

end
