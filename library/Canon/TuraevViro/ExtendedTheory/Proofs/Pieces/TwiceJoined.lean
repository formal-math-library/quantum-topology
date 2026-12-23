/-
Spines joined from three parts.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamJoined

/-!
# Spines joined from three parts

A surface is made up of a middle part and two further parts, which meet it along a circle each.
Its spine is joined from those of the parts: first one of the two is joined to the middle part,
then the other one to the result.  The intermediate surface is any with the right circle, and the
spine does not depend on it.

## Main definitions

* `IsTwiceJoined`: a spine joined from those of three parts.

## Main results

* `IsTwiceJoined.unique`: **the three spines determine the joined one.**
-/

noncomputable section

namespace ShortProofs.TuraevViroExtended

open PreAbstractSimplicialComplex CombinatorialMapB Set Function

variable {n na nb n₃ : ℕ} {ι ιa ιb ι₃ : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {Ka : PreAbstractSimplicialComplex (Fin na)} {Pa : Set (Fin 3 → Fin na)} {va : ιa → Fin na}
  {Kb : PreAbstractSimplicialComplex (Fin nb)} {Pb : Set (Fin 3 → Fin nb)} {vb : ιb → Fin nb}
  {K₃ : PreAbstractSimplicialComplex (Fin n₃)} {P₃ : Set (Fin 3 → Fin n₃)} {v₃ : ι₃ → Fin n₃}

/-- The spine `Γ` of `S` is joined from that of `U₃`, that of `Ua` along the circles of `aA` and
`cA`, and that of `Ub` along the circles of `bB` and `cB`. -/
def IsTwiceJoined (S : _root_.TuraevViro.DiscClosure K P v) (Γ : Set K.OrdEdge)
    (Ua : _root_.TuraevViro.DiscClosure Ka Pa va) (Γa : Set Ka.OrdEdge) (aA : ιa)
    (ea : Fin na → Fin n) (Ub : _root_.TuraevViro.DiscClosure Kb Pb vb) (Γb : Set Kb.OrdEdge)
    (bB : ιb) (eb : Fin nb → Fin n) (U₃ : _root_.TuraevViro.DiscClosure K₃ P₃ v₃)
    (Γ₃ : Set K₃.OrdEdge) (cA cB : ι₃) (e₃ : Fin n₃ → Fin n) : Prop :=
  ∃ (n₁ : ℕ) (ι₁ : Type) (K₁ : PreAbstractSimplicialComplex (Fin n₁))
    (P₁ : Set (Fin 3 → Fin n₁)) (v₁ : ι₁ → Fin n₁) (T₁ : _root_.TuraevViro.DiscClosure K₁ P₁ v₁)
    (i : Fin n₁ → Fin n) (c : ι₁) (Γ₁ : Set K₁.OrdEdge),
    IsJoinedSpine T₁ Γ₁ i Ua Γa aA ea U₃ Γ₃ cA e₃ ∧
    IsJoinedSpine S Γ id Ub Γb bB eb T₁ Γ₁ c i ∧
    i (v₁ c) = e₃ (v₃ cB) ∧
    (∀ x, T₁.toMap.face x = Sum.inr c →
      ∃ z, U₃.toMap.face z = Sum.inr cB ∧ Prod.map i i x.1 = Prod.map e₃ e₃ z.1) ∧
    ∀ x z, U₃.toMap.face z = Sum.inr cB → Prod.map i i x.1 = Prod.map e₃ e₃ z.1 →
      T₁.toMap.face x = Sum.inr c

variable {S : _root_.TuraevViro.DiscClosure K P v} {Ua : _root_.TuraevViro.DiscClosure Ka Pa va}
  {Ub : _root_.TuraevViro.DiscClosure Kb Pb vb} {U₃ : _root_.TuraevViro.DiscClosure K₃ P₃ v₃}
  {Γ Γ' : Set K.OrdEdge} {Γa : Set Ka.OrdEdge} {Γb : Set Kb.OrdEdge} {Γ₃ : Set K₃.OrdEdge}
  {ea : Fin na → Fin n} {eb : Fin nb → Fin n} {e₃ : Fin n₃ → Fin n} {aA : ιa} {bB : ιb}
  {cA cB : ι₃}

/-- **The spines of the parts determine the joined one.** -/
theorem IsTwiceJoined.unique (h : IsTwiceJoined S Γ Ua Γa aA ea Ub Γb bB eb U₃ Γ₃ cA cB e₃)
    (h' : IsTwiceJoined S Γ' Ua Γa aA ea Ub Γb bB eb U₃ Γ₃ cA cB e₃)
    (f₃ : IsTurnPart S U₃ e₃) (fa : IsTurnPart S Ua ea) (fb : IsTurnPart S Ub eb) : Γ = Γ' := by
  obtain ⟨n₁, ι₁, K₁, P₁, v₁, T₁, i, c, Γ₁, h₁, h₂, hm, hside, hface⟩ := h
  obtain ⟨n₁', ι₁', K₁', P₁', v₁', T₁', i', c', Γ₁', h₁', h₂', hm', hside', hface'⟩ := h'
  obtain ⟨y, hy⟩ := h₁.exists_cut
  obtain ⟨u₁, hu₁⟩ := h₂.exists_right y
  obtain ⟨u₂, hu₂⟩ := h₂.exists_cut
  have e₂ : u₂.swap.1 = (e₃ (v₃ cB), eb (vb bB)) :=
    congrArg Prod.swap (hu₂.trans (congrArg (Prod.mk _) hm))
  have key : ∀ x : K.Dart, S.toMap.edge x ∈ Γ ↔ S.toMap.edge x ∈ Γ' := fun x =>
    (h₁.edge_mem_iff_parts h₂ f₃ fa fb hside hface hm (u₁ := u₁.swap) (u₂ := u₂.swap)
      (congrArg Prod.swap (hu₁.trans hy)) e₂ x).trans
      (h₁'.edge_mem_iff_parts h₂' f₃ fa fb hside' hface' hm' (u₁ := u₁.swap) (u₂ := u₂.swap)
        (congrArg Prod.swap (hu₁.trans hy)) e₂ x).symm
  ext e
  obtain ⟨x, rfl⟩ : ∃ x, S.toMap.edge x = e := S.toMap.edge_surjective e
  exact key x

end ShortProofs.TuraevViroExtended
