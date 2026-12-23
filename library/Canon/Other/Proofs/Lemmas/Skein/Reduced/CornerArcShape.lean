import Canon.Other.Proofs.Skein.Stated.Reduced
import Canon.Other.Proofs.Lemmas.Skein.HalfPlanePoint
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.Criterion

/-!
# The shape of corner arcs

A corner arc is one arc without double points, and its two ends carry the two signs.

## Main results

* `Canon.Skein.IsCornerArc.numLoops_eq_zero_and_numArcs_eq_one`
* `Canon.Skein.IsCornerArc.isEmbeddedDiagram`
* `Canon.Skein.IsCornerArc.exists_state_eq`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

variable {S : MarkedSurface} {p : S.carrier} {ε ε' : ℤˣ} {α : StatedTangle S.punctured}

/-- A corner arc has no loop and one arc. -/
theorem IsCornerArc.numLoops_eq_zero_and_numArcs_eq_one (h : IsCornerArc S p ε ε' α) :
    α.numLoops = 0 ∧ α.numArcs = 1 := by
  obtain ⟨-, ψ, -, -, -, hsupp, hE⟩ := h
  let A : (S.carrier × ℝ) × ℤˣ := ((ψ (halfPlanePoint !₂[0, -(1 / 2), 0]), 1 / 4), ε)
  let B : (S.carrier × ℝ) × ℤˣ := ((ψ (halfPlanePoint !₂[0, 1 / 2, 0]), 3 / 4), ε')
  have hm : ∀ q : α.End, ((((α.endPoint q).proj.1 : S.carrier), (α.endPoint q).proj.2),
      α.state q) ∈ ({A, B} : Set _) :=
    fun q => hE.le ⟨((α.endPoint q).proj, α.state q), ⟨q, rfl⟩, rfl⟩
  have hge : ∀ e ∈ ({A, B} : Set ((S.carrier × ℝ) × ℤˣ)), ∃ q : α.End,
      ((((α.endPoint q).proj.1 : S.carrier), (α.endPoint q).proj.2), α.state q) = e := fun e he =>
          by
    obtain ⟨-, ⟨q, rfl⟩, rfl⟩ := hE.ge he
    exact ⟨q, rfl⟩
  have hAB : A ≠ B := fun e => by norm_num [A, B] at e
  have hinj : Function.Injective fun q : α.End =>
      ((((α.endPoint q).proj.1 : S.carrier), (α.endPoint q).proj.2), α.state q) := fun q q' e =>
    α.endPoint_proj_inj (Prod.ext (Subtype.ext (congrArg (fun x => x.1.1) e))
      (congrArg (fun x => x.1.2) e))
  have hn : α.numArcs = 1 := by
    have hr : (Set.range fun q : α.End =>
        ((((α.endPoint q).proj.1 : S.carrier), (α.endPoint q).proj.2), α.state q)) = {A, B} :=
      Set.Subset.antisymm (Set.range_subset_iff.2 hm) hge
    have hc := congrArg Set.ncard hr
    rw [Set.ncard_range_of_injective hinj, Set.ncard_pair hAB, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
    omega
  refine ⟨Nat.eq_zero_of_not_pos fun hl => ?_, hn⟩
  have hpt : ∀ x ∈ α.support, ∃ q ∈ cornerModel,
      ((x.proj.1 : S.carrier), x.proj.2) = (ψ (halfPlanePoint q), q 2) := fun x hx => by
    obtain ⟨q, hq, e⟩ := hsupp.le (mem_image_of_mem _ hx)
    exact ⟨q, hq, (congrArg Prod.fst e).symm⟩
  have hmodel : ∀ q ∈ cornerModel, ∀ q' ∈ cornerModel, q 2 = q' 2 → q = q' := by
    rintro q ⟨h0, h1, h2⟩ q' ⟨h0', h1', h2'⟩ e
    have e1 : q 1 = q' 1 := by linarith
    have e0 : q 0 = q' 0 := by
      rw [e1] at h1
      exact (sq_eq_sq₀ h0 h0').1 (by linarith)
    ext j; fin_cases j
    exacts [e0, e1, e]
  set i : Fin α.numArcs := ⟨0, by omega⟩
  have hends : ∀ c ∈ ({1 / 4, 3 / 4} : Set ℝ), ∃ b, (α.arc i (endTime b)).height = c := by
    have hq : ∀ q : α.End, q.1 = i := fun q => Fin.ext (by have := q.1.isLt; simp [i]; omega)
    intro c hc
    obtain ⟨q, e⟩ := hge (if c = 1 / 4 then A else B) (by split_ifs <;> simp)
    refine ⟨q.2, ?_⟩
    have e2 := congrArg (fun x => x.1.2) e
    rw [← hq q]
    rcases hc with rfl | rfl <;> norm_num [A, B, FramedPoint.height, Tangle.endPoint] at e2 ⊢ <;>
      exact e2
  let z := α.loop ⟨0, hl⟩ 0
  obtain ⟨q, hq, eq⟩ := hpt z (Or.inl (mem_iUnion.2 ⟨_, 0, rfl⟩))
  have hz : z.height ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    obtain ⟨h0, h1, h2⟩ := hq
    rw [show z.height = q 2 from congrArg Prod.snd eq, h2]
    constructor <;> nlinarith [sq_nonneg (q 0), sq_nonneg (q 1 - 1 / 2), sq_nonneg (q 1 + 1 / 2)]
  have hc : ContinuousOn (fun t => (α.arc i t).height) (Icc 0 1) :=
    continuous_snd.comp_continuousOn ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel (M := S.punctured × ℝ))).comp_continuousOn
        (α.isTangleBand.smooth i).continuousOn)
  obtain ⟨b₁, e₁⟩ := hends (1 / 4) (by simp)
  obtain ⟨b₂, e₂⟩ := hends (3 / 4) (by simp)
  have hbt : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  obtain ⟨t, ht, et⟩ := isPreconnected_Icc.intermediate_value (hbt b₁) (hbt b₂) hc
    (show z.height ∈ Icc _ _ by rw [e₁, e₂]; exact hz)
  obtain ⟨q', hq', eq'⟩ := hpt (α.arc i t) (Or.inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
  obtain rfl := hmodel q hq q' hq' ((congrArg Prod.snd eq).symm.trans
    (et.symm.trans (congrArg Prod.snd eq')))
  have e' := eq.trans eq'.symm
  exact α.isTangleBand.disjoint ⟨0, hl⟩ i 0 t ht
    (Prod.ext (Subtype.ext (congrArg Prod.fst e')) (congrArg Prod.snd e' :))

/-- A corner arc has no double point and is vertical. -/
theorem IsCornerArc.isEmbeddedDiagram (h : IsCornerArc S p ε ε' α) :
    α.toTangle.IsEmbeddedDiagram := by
  obtain ⟨hl, -⟩ := h.numLoops_eq_zero_and_numArcs_eq_one
  obtain ⟨-, ψ, hψ, -, -, hsupp, -⟩ := h
  have hpt : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ cornerModel,
      framedPointInSurface S (α.arc i t) =
        ((ψ (halfPlanePoint q), q 2), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) := fun i t ht => by
    obtain ⟨q, hq, e⟩ :=
      hsupp.le (mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)))
    exact ⟨q, hq, e.symm⟩
  refine ⟨fun i => absurd i.isLt (by omega), fun i t ht => ?_, fun i => absurd i.isLt (by omega),
    fun i => absurd i.isLt (by omega), fun i j s hs t ht e => ?_⟩
  · obtain ⟨q, -, e⟩ := hpt i t ht
    exact ⟨1, one_pos, congrArg Prod.snd e⟩
  · obtain ⟨q, hq, eq⟩ := hpt i s hs
    obtain ⟨q', hq', eq'⟩ := hpt j t ht
    have eψ : ψ (halfPlanePoint q) = ψ (halfPlanePoint q') :=
      ((congrArg (fun x => x.1.1) eq).symm.trans (congrArg Subtype.val e)).trans
        (congrArg (fun x => x.1.1) eq')
    obtain ⟨-, e1⟩ := halfPlanePoint_inj hq.1 hq'.1 (hψ.1.injective eψ)
    refine α.isTangleBand.injective i j s hs t ht (Prod.ext e ?_)
    refine (congrArg (fun x => x.1.2) eq).trans ((?_ : q 2 = q' 2).trans
      (congrArg (fun x => x.1.2) eq').symm)
    rw [hq.2.2, hq'.2.2, e1]

/-- The ends of a corner arc carry its two signs. -/
theorem IsCornerArc.exists_state_eq (h : IsCornerArc S p ε ε' α) (i : Fin α.numArcs) :
    ∃ b, α.state (i, b) = ε ∧ α.state (i, !b) = ε' := by
  obtain ⟨-, hn⟩ := h.numLoops_eq_zero_and_numArcs_eq_one
  obtain ⟨-, ψ, -, -, -, -, hE⟩ := h
  have hq : ∀ q : α.End, q.1 = i := fun q => Fin.ext (by have := q.1.isLt; omega)
  obtain ⟨-, ⟨q, rfl⟩, e⟩ := hE.ge (mem_insert _ _)
  obtain ⟨-, ⟨q', rfl⟩, e'⟩ := hE.ge (mem_insert_of_mem _ rfl)
  have hb : q'.2 = !q.2 := by
    refine Bool.eq_not.2 fun hb => ?_
    obtain rfl : q' = q := Prod.ext ((hq q').trans (hq q).symm) hb
    have := (congrArg (fun x => x.1.2) e).symm.trans (congrArg (fun x => x.1.2) e')
    norm_num at this
  refine ⟨q.2, ?_, ?_⟩
  · rw [← hq q]
    exact congrArg Prod.snd e
  · rw [← hb, ← hq q']
    exact congrArg Prod.snd e'

end Canon.Skein

end
