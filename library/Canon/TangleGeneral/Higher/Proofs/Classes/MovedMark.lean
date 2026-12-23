import Canon.TangleGeneral.Higher.Proofs.Members.Points

/-!
# Framed tangles with moving marks

A framed tangle over an extended simplex with a mark which moves with the parameter is a marked
tangle.  It commutes with selecting intervals, at parameters where the mark is constant it is the
tangle with that mark, and it lies in a class when its data with the mark of each parameter do.

## Main definitions

* `TangleGeneral.Continuous.moveMark`: the tangle with the moving mark.

## Main results

* `TangleGeneral.Continuous.moveMark_spatial`: restricting to where the mark is constant.
* `TangleGeneral.Higher.Member.tangle_moveMark_mem_of_data`: membership in a class.
-/

open CategoryTheory Opposite Set Canon.Bordism HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap pathHomotopy ofTangSimplex)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] (μ : C(I, V))

/-- **A framed tangle with a moving mark.** -/
def moveMark {K : Fin (k + n) → ℕ} {l : ℕ} (u : C(ExtSimplex l, I))
    (τ : TangSimplex 0 k n K l) :
    LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k n) V)) K l :=
  LabelledSimplex.move (pathHomotopy (π := baseMap 0 k n) (π' := markProj (baseMap 0 k n) V)
      ⟨fun w ↦ (w.2, μ w.1), continuous_snd.prodMk (μ.continuous.comp continuous_fst)⟩
      fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) u (ofTangSimplex τ)

/-- Selecting intervals. -/
theorem moveMark_reindex {K K' : Fin (k + n) → ℕ} {l : ℕ} (u : C(ExtSimplex l, I))
    (τ : TangSimplex 0 k n K l) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    (moveMark μ u τ).reindex g = moveMark μ u (τ.reindex g) :=
  LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl

/-- **Where the mark is constant** it is the tangle with that mark. -/
theorem moveMark_spatial {d : (Fin (k + n) → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}
    (u : C(ExtSimplex L.unop.len, I)) (τ : TangSimplex 0 k n (fun i ↦ (d.unop i).len) L.unop.len)
    (f : Fin (L'.unop.len + 1) → Fin (L.unop.len + 1)) {b : I}
    (hb : ∀ s, u (ExtSimplex.map f s) = b) :
    (moveMark μ u τ).spatial f =
      ((constMark k n (μ b)).app d).app L' (τ.spatial f) :=
  LabelledSimplex.ext_label rfl fun q _ _ ↦
    Subtype.ext (Prod.ext (Prod.ext rfl (congrArg μ (hb q.2))) rfl)

end TangleGeneral.Continuous

namespace TangleGeneral.Higher.Member

open TangleGeneral.Continuous

variable {k n : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {M : Member k n L.unop.len} {K : ∀ i, IntSimplex (d.unop i).len L.unop.len}
  (hK : M.sheet.IsPlaced K) (μ : C(I, Mark k n)) (u : C(ExtSimplex L.unop.len, I))
  {Q : CriticalData (n + 1) → Prop} (hQ : IsScaleInvariant Q)

/-- **A member with a moving mark is in a class** when so are its data at all critical points in
the boxes, read with the mark of the parameter. -/
theorem tangle_moveMark_mem_of_data
    (h : ∀ (s : ExtSimplex L.unop.len) (S : Set (Canon.Bordism.Ambient (n + 1)))
      (x : Canon.Bordism.Ambient (n + 1)) (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1))
      (c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)),
      (∀ y ∈ S, ∃ τ, coordVector (k := k) y = M.point (τ, s.1)) →
      (coordVector (k := k) x, s) ∈ boxFamily K → IsOrthoFrame (μ (u s)).2.1 f →
      IsFrameChart S x f c → fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 →
      Q (criticalData c (readLabels (μ (u s)) f))) :
    (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).Mem (K := d) (l := L)
      (moveMark μ u (M.sheet.tangle hK)) := by
  intro s e z hz f hf c hc hcrit
  have he := (isTangFamily_simplexMembers _).mem_union hz
  rw [label_simplexMembers_of_mem _ he] at hz
  have hval : z.1.1.2 = μ (u s) := by
    rw [← Option.some_injective _ hz]
    rfl
  rw [hval] at hf ⊢
  refine h s _ _ f c ?_ ?_ hf hc hcrit
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨-, τ, hτ⟩ := (Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 hq).2
    exact ⟨τ, (congrArg Prod.snd ((prependTimesEquiv k (n + 1)).symm_apply_apply q)).trans hτ⟩
  · rw [coordVector, ContinuousLinearEquiv.symm_apply_apply]
    exact ((Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 he).2).1

end TangleGeneral.Higher.Member
