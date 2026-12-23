import Canon.Other.Proofs.Lemmas.Skein.EndColumn.Column
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.Exchange

/-!
# Exchanging two consecutive ends

Two ends with consecutive heights on one boundary edge, the higher `-` and the lower `+`, can be
exchanged up to a tangle with fewer ends, and with other pairs of signs their heights can be
exchanged at the cost of a unit. So diagrams with increasing states span with no further
hypothesis.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace Tangle

/-- Tangles with corresponding ends have equally many arcs. -/
lemma numArcs_eq_of_endEquiv {T T' : Tangle F} (f : T.End ≃ T'.End) : T'.numArcs = T.numArcs := by
  have := Fintype.card_congr f
  simp only [Tangle.End, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
  omega

/-- In a column the two ends not outside are the ends of the model. -/
lemma endPoint_mem_pair_iff {T : Tangle F} {a b : T.End} {σ : T.End → ℤˣ} {P Q : F × ℝ}
    {x y : ℤˣ} (h : (⟨T, σ⟩ : StatedTangle F).statedEnds =
      ((fun z => ((T.endPoint z).proj, σ z)) '' {z | z ≠ a ∧ z ≠ b}) ∪ {(P, x), (Q, y)})
    (hab : a ≠ b) (z : T.End) : (T.endPoint z).proj ∈ ({P, Q} : Set (F × ℝ)) ↔ z = a ∨ z = b := by
  have key : ∀ z, z = a ∨ z = b → (T.endPoint z).proj ∈ ({P, Q} : Set (F × ℝ)) := fun z hz => by
    rcases h.subset ⟨z, rfl⟩ with ⟨w, hw, e⟩ | e | e
    · obtain rfl := T.endPoint_injective (congrArg Prod.fst e)
      exact absurd hz (not_or.2 hw)
    exacts [.inl (congrArg Prod.fst e :), .inr (congrArg Prod.fst e :)]
  refine ⟨fun hz => ?_, key z⟩
  have hn : (T.endPoint a).proj ≠ (T.endPoint b).proj := fun e => hab (T.endPoint_injective e)
  rcases key a (.inl rfl) with ha | ha <;> rcases key b (.inr rfl) with hb | hb <;>
    rcases hz with hz | hz <;>
    first
    | exact .inl (T.endPoint_injective ((show _ = _ from hz).trans (show _ = _ from ha).symm))
    | exact .inr (T.endPoint_injective ((show _ = _ from hz).trans (show _ = _ from hb).symm))
    | exact absurd ((show _ = _ from ha).trans (show _ = _ from hb).symm) hn

end Tangle

variable [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F) {R : Type*} [CommRing R] (u : Rˣ)

namespace StatedSkeinAlgebra

/-- Two consecutive ends, the higher `-` and the lower `+`: the tangle with the two signs
exchanged and a tangle whose ends correspond to the other ends, with the same edges and signs. -/
theorem exists_mk_swap_of_consecutive (α : StatedTangle F) (p q : α.End)
    (hpq : α.toTangle.IsAbove p q) (hp : α.state p = 1) (hq : α.state q = -1)
    (hgap : ∀ r, α.toTangle.IsAbove p r → ¬α.toTangle.IsAbove r q) :
    ∃ (β : StatedTangle F) (g : β.End → α.End), Injective g ∧
      (∀ z, g z ≠ p ∧ g z ≠ q ∧
        SameBoundaryEdge (α.endPoint (g z)).proj.1 (β.endPoint z).proj.1 ∧
        β.state z = α.state (g z)) ∧
      β.numArcs + 1 = α.numArcs ∧
      mk o u α = (u : R) ^ 4 • mk o u ⟨α.toTangle, α.state ∘ Equiv.swap p q⟩ +
        (↑u⁻¹ : R) • mk o u β := by
  obtain ⟨T, f, ψ, c, r, K, hψ, hc, hg, hedge, hiso, hagree⟩ :=
    α.toTangle.exists_agreesInColumn_of_consecutive o hpq hgap (.inl rfl)
  have hne : f p ≠ f q := f.injective.ne fun e => lt_irrefl _ (e ▸ hpq.2)
  set σ : T.End → ℤˣ := α.state ∘ f.symm with hσ
  have hA := hagree σ
  rw [orientedStrands_one, orientedHighEnd_one, orientedLowEnd_one] at hA
  have hσp : σ (f p) = 1 := by simp [hσ, hp]
  have hσq : σ (f q) = -1 := by simp [hσ, hq]
  rw [hσp, hσq] at hA
  obtain ⟨st, β, hst, hn, hβ, hmk⟩ := exists_mk_swap_of_strands (u := u) hψ hc hg hA
  have hends := hA.2
  rw [columnEnds, image_pair] at hends
  have hiff := Tangle.endPoint_mem_pair_iff hends hne
  have hst' : ∀ x, st (f x) = (α.state ∘ Equiv.swap p q) x := fun x => by
    by_cases hx : x = p ∨ x = q
    · rw [(hst (f x)).1 ((hiff _).2 (hx.imp (congrArg f) (congrArg f)))]
      rcases hx with rfl | rfl
      · simp [hσp, hq]
      · simp [hσq, hp]
    · rw [(hst (f x)).2 fun h =>
        hx (((hiff _).1 h).imp (fun e => f.injective e) fun e => f.injective e)]
      rw [not_or] at hx
      simp [hσ, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  have h₁ : mk o u α = mk o u ⟨T, σ⟩ := by
    have := mk_congr (o := o) (u := u) (hiso σ)
    simpa [hσ] using this
  have h₂ : mk o u (⟨T, st⟩ : StatedTangle F) =
      mk o u ⟨α.toTangle, α.state ∘ Equiv.swap p q⟩ := by
    have := mk_congr (o := o) (u := u) (hiso st)
    rw [funext hst'] at this
    exact this.symm
  have hmem : ∀ z : β.End, ∃ w : T.End, (T.endPoint w).proj = (β.endPoint z).proj ∧
      σ w = β.state z ∧ w ≠ f p ∧ w ≠ f q := fun z => by
    obtain ⟨⟨w, e⟩, hw⟩ := hβ.subset ⟨z, rfl⟩
    have e' : (T.endPoint w).proj = (β.endPoint z).proj := congrArg Prod.fst e
    have hm : ¬(w = f p ∨ w = f q) := fun h => hw (show (β.endPoint z).proj ∈ _ by
      rw [← e']
      exact (hiff w).2 h)
    exact ⟨w, e', congrArg Prod.snd e, (not_or.1 hm).1, (not_or.1 hm).2⟩
  choose g hg₁ hg₂ hgp hgq using hmem
  refine ⟨β, fun z => f.symm (g z), fun z z' e => β.endPoint_injective
      ((hg₁ z).symm.trans ((congrArg (fun w => (T.endPoint w).proj)
        (f.symm.injective e)).trans (hg₁ z'))),
    fun z => ⟨fun e => hgp z (by rw [← e, f.apply_symm_apply]),
      fun e => hgq z (by rw [← e, f.apply_symm_apply]), ?_, (hg₂ z).symm⟩, ?_,
    by rw [h₁, hmk, h₂]⟩
  · have := hedge (f.symm (g z))
    rw [f.apply_symm_apply] at this
    rw [← hg₁ z]
    exact this
  · have : T.numArcs = α.numArcs := Tangle.numArcs_eq_of_endEquiv f
    have hn' : β.numArcs + 1 = T.numArcs := hn
    omega

/-- Two consecutive ends, the higher `-` and the lower `+`, are exchanged up to tangles with fewer
ends. -/
theorem mk_mem_span_swap (α : StatedTangle F) (p q : α.End) (hpq : α.toTangle.IsAbove p q)
    (hp : α.state p = 1) (hq : α.state q = -1)
    (hgap : ∀ r, α.toTangle.IsAbove p r → ¬α.toTangle.IsAbove r q) :
    mk o u α ∈ Submodule.span R (insert (mk o u ⟨α.toTangle, α.state ∘ Equiv.swap p q⟩)
      {x | ∃ β : StatedTangle F, (∀ y, β.endsOn y ≤ α.endsOn y) ∧ β.numArcs < α.numArcs ∧
        x = mk o u β}) := by
  obtain ⟨β, g, hg, hgz, hn, hmk⟩ := exists_mk_swap_of_consecutive o u α p q hpq hp hq hgap
  rw [hmk]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨β, fun y => ?_, by omega, rfl⟩)))
  refine Nat.card_le_card_of_injective
    (fun z => (⟨g z.1, ?_⟩ : {w : α.End // SameBoundaryEdge y (α.endPoint w).proj.1}))
    fun z z' e => Subtype.ext (hg (congrArg Subtype.val e))
  have h := (hgz z.1).2.2.1
  refine z.2.trans ?_
  unfold SameBoundaryEdge at h ⊢
  rw [← connectedComponentIn_eq h]
  exact α.toTangle.sameBoundaryEdge_endPoint _

/-- If the tangles of a family span, keeping bounds on the ends, then their members with
increasing states span with the same bounds. -/
theorem mk_mem_span_increasing_of_span (P : Tangle F → Prop)
    (hspan : ∀ α : StatedTangle F, mk o u α ∈ Submodule.span R {x | ∃ β : StatedTangle F,
      P β.toTangle ∧ (∀ y, β.endsOn y ≤ α.endsOn y) ∧ β.numArcs ≤ α.numArcs ∧ x = mk o u β})
    (α : StatedTangle F) :
    mk o u α ∈ Submodule.span R {x | ∃ β : StatedTangle F, P β.toTangle ∧ β.IsIncreasing ∧
      (∀ y, β.endsOn y ≤ α.endsOn y) ∧ β.numArcs ≤ α.numArcs ∧ x = mk o u β} :=
  mk_mem_span_increasing o u P hspan
    (fun α p q h hp hq hgap => mk_mem_span_swap o u α p q h hp hq hgap) α

end StatedSkeinAlgebra

end Canon.Skein

end
