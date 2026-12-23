import Canon.TangleGeneral.Generation.Proofs.CentredStep

/-!
# Classes of families with one new point in each member

Let a property of families be kept by pulling back and, for families with one new point in each
member, by smaller boxes unless they lose the point.  The allowed marked curves which are old, or
have one new point in each member, continuously, and the property, form a subdiagram and a
centred step over the old curves.  The steps of the filtration by horizontal points use for the
property that each member is one arc through its new point.

## Main definitions

* `TangleGeneral.Generation.HasCentre`: one new point in each member, continuously.
* `TangleGeneral.Generation.IsMemberCondition`: the properties.
* `TangleGeneral.Generation.onePointSub`: the class of a property.

## Main results

* `TangleGeneral.Generation.isCentredStep_onePointSub`: it is a centred step.
* `TangleGeneral.Generation.onePointSub_le`: it lies in the allowed curves.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {P₀ Q : PointCondition k}

/-- In each member the family has one new point, continuously in the parameter. -/
def HasCentre (P₀ : PointCondition k) {kk : Fin (k + 1) → ℕ} {l : ℕ}
    (σ : MarkedSimplex kk l) : Prop :=
  ∃ c : ExtSimplex l → Fin (k + 1) → ℝ, Continuous c ∧
    ∀ x, IsNewPoint P₀ σ x ↔ x.2.1 = c x.2.2

/-- Centres pull back. -/
theorem HasCentre.spatial (hP₀ : IsExactCondition P₀) {kk : Fin (k + 1) → ℕ} {l m : ℕ}
    {σ : MarkedSimplex kk l} (h : HasCentre P₀ σ) (f : Fin (m + 1) → Fin (l + 1)) :
    HasCentre P₀ (σ.spatial f) :=
  let ⟨c, hc, hiff⟩ := h
  ⟨c ∘ ExtSimplex.map f, hc.comp (ExtSimplex.continuous_map f),
    fun x ↦ (isNewPoint_spatial_iff hP₀ σ f x).trans (hiff (Total.map f x))⟩

/-- The slot of a moving centre is constant. -/
theorem slotAt_centre {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {l : ℕ}
    {σ : MarkedSimplex (fun i ↦ (K.unop i).len) l} {c : ExtSimplex l → Fin (k + 1) → ℝ}
    (hc : Continuous c) (hiff : ∀ x, IsNewPoint P₀ σ x ↔ x.2.1 = c x.2.2) (s s' : ExtSimplex l) :
    slotAt σ.I s (c s) = slotAt σ.I s' (c s') :=
  slotAt_eq_of_continuous hc (fun s ↦ ((hiff ((0 : Fin 0 → ℝ), c s, s)).2 rfl).isBetween) s s'

/-- In selected intervals a family with one new point in each member is old or has one. -/
theorem HasCentre.reindex (hP₀ : IsExactCondition P₀)
    {K K' : (Fin (k + 1) → SimplexCategory)ᵒᵖ} (g : K ⟶ K') {l : ℕ}
    {σ : MarkedSimplex (fun i ↦ (K.unop i).len) l} (h : HasCentre P₀ σ) :
    MarkedSimplex.HasPoints (σ.reindex fun i ↦ (g.unop i).toOrderHom) P₀ ∨
      HasCentre P₀ (σ.reindex fun i ↦ (g.unop i).toOrderHom) := by
  obtain ⟨c, hc, hiff⟩ := h
  refine or_iff_not_imp_left.2 fun hold ↦ ?_
  obtain ⟨x, hx⟩ := not_forall_not.1 fun hn ↦ hold ((hasPoints_iff _).2 hn)
  obtain ⟨hxb, hxσ⟩ := (isNewPoint_reindex_iff hP₀ σ _ x).1 hx
  refine ⟨c, hc, fun y ↦ ((isNewPoint_reindex_iff hP₀ σ _ y).trans
    (and_iff_right_of_imp fun hy ↦ ?_)).trans (hiff y)⟩
  refine (mem_boxFamily_reindex_iff hy.isBetween g).2 ?_
  rw [(hiff y).1 hy, slotAt_centre hc hiff y.2.2 x.2.2, ← (hiff x).1 hxσ]
  exact (mem_boxFamily_reindex_iff hxσ.isBetween g).1 hxb

/-- A property of marked families. -/
abbrev MemberCondition (k : ℕ) : Type :=
  ∀ {kk : Fin (k + 1) → ℕ} {l : ℕ}, MarkedSimplex kk l → Prop

/-- A property which pulling back keeps, and which a smaller box keeps unless the new point is
lost. -/
structure IsMemberCondition (P₀ : PointCondition k) (R : MemberCondition k) : Prop where
  /-- It is kept by pulling back. -/
  spatial : ∀ {kk : Fin (k + 1) → ℕ} {l m : ℕ} (σ : MarkedSimplex kk l)
    (f : Fin (m + 1) → Fin (l + 1)), HasCentre P₀ σ → R σ → R (σ.spatial f)
  /-- It is kept by smaller boxes which keep the new point. -/
  reindex : ∀ {kk kk' : Fin (k + 1) → ℕ} {l : ℕ} (σ : MarkedSimplex kk l)
    (g : ∀ i : Fin (k + 1), Fin (kk' i + 1) →o Fin (kk i + 1)), HasCentre P₀ σ → R σ →
      HasCentre P₀ (σ.reindex g) → R (σ.reindex g)

variable {R : MemberCondition k}

/-- **The allowed curves which are old or have one new point in each member and the property.** -/
def onePointSub (hP₀ : IsExactCondition P₀) (hQ : IsLocalCondition Q)
    (hR : IsMemberCondition P₀ R) : Sub (Marked k) :=
  Sub.ofMem (fun σ ↦ MarkedSimplex.HasPoints σ Q ∧
      (MarkedSimplex.HasPoints σ P₀ ∨ HasCentre P₀ σ ∧ R σ))
    (fun f _ h ↦ ⟨h.1.spatial hQ f.unop.toOrderHom,
      h.2.imp (fun h ↦ h.spatial hP₀.isLocalCondition f.unop.toOrderHom)
        fun h ↦ ⟨h.1.spatial hP₀ f.unop.toOrderHom, hR.spatial _ f.unop.toOrderHom h.1 h.2⟩⟩)
    fun a _ _ h ↦ ⟨h.1.reindex hQ fun i ↦ (a.unop i).toOrderHom,
      h.2.elim (fun h ↦ Or.inl (h.reindex hP₀.isLocalCondition fun i ↦ (a.unop i).toOrderHom))
        fun h ↦ (h.1.reindex hP₀ a).imp_right fun hc ↦ ⟨hc, hR.reindex _ _ h.1 h.2 hc⟩⟩

/-- The class lies in the allowed curves. -/
theorem onePointSub_le (hP₀ : IsExactCondition P₀) (hQ : IsLocalCondition Q)
    (hR : IsMemberCondition P₀ R) : onePointSub hP₀ hQ hR ≤ pointsSub Q hQ :=
  fun _ _ _ h ↦ h.1

/-- **The class is a centred step over the old curves.** -/
theorem isCentredStep_onePointSub (hP₀ : IsExactCondition P₀) (hQ : IsLocalCondition Q)
    (hR : IsMemberCondition P₀ R) (hPQ : pointsSub P₀ hP₀.isLocalCondition ≤ pointsSub Q hQ) :
    IsCentredStep hP₀ (onePointSub hP₀ hQ hR) where
  le _ _ z hz := ⟨hPQ z hz, Or.inl hz⟩
  exists_centre _ x hz hx :=
    (hz.2.resolve_left fun h ↦ (hasPoints_iff _).1 h x hx).1

end TangleGeneral.Generation
