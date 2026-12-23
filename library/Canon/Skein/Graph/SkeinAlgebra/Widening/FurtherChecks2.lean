import Canon.Skein.Graph.SkeinAlgebra

universe u v

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

variable {X : Type u} [TopologicalSpace X]

/-- For `Skein.RelSkeinFamily`: the joining `couponJoins n τ` of the module is the opposite joining
taken at `τ⁻¹`, the end numbered `τ⁻¹(i)` at `v` joined to the beginning numbered `i` at `w`.
Catalogue: qt-con-family-of-skein-related-graphs-at-a-point. -/
theorem RelSkeinFamily.couponJoins_eq_oppositeJoins_inv {n : ℕ} {x₀ : X}
    (base : RelGraphRep X x₀ n) (w v : base.graph.V) (τ : Equiv.Perm (Fin n)) :
    (ofMap base.graph base.map).couponJoins n τ w v = fun e e' ↦
      base.graph.tgt e = v ∧ base.graph.src e' = w ∧
        ∃ i : Fin n, base.graph.incidenceIndex (e, true) = τ⁻¹ i + 1 ∧
          base.graph.incidenceIndex (e', false) = i + 1 :=
  funext fun e ↦ funext fun e' ↦ propext <| and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨i, hi, hi'⟩ ↦
        ⟨τ i, by rw [show τ⁻¹ (τ i) = i from τ.symm_apply_apply i]; exact hi, hi'⟩,
      fun ⟨j, hj, hj'⟩ ↦
        ⟨τ⁻¹ j, hj, by rw [show τ (τ⁻¹ j) = j from τ.apply_symm_apply j]; exact hj'⟩⟩

/-- For `Skein.RelSkeinFamily`: relative graphs `term' τ` that are the regluings of `base` at the
source `w` and the sink `v` for the opposite joining (the end numbered `τ(i)` at `v` joined to the
beginning numbered `i` at `w`) give, as `τ ↦ term' τ⁻¹`, a relative skein related family on the
same base, source and sink.
Catalogue: qt-con-family-of-skein-related-graphs-at-a-point. -/
theorem RelSkeinFamily.exists_of_isRegluing_opposite {n : ℕ} {x₀ : X}
    (base : RelGraphRep X x₀ n) (w v : base.graph.V) (ne : w ≠ v)
    (isSource : base.graph.IsSource n w) (isSink : base.graph.IsSink n v)
    (map_eq : base.map (base.graph.vertex w) = base.map (base.graph.vertex v))
    (term' : Equiv.Perm (Fin n) → RelGraphRep X x₀ n)
    (h : ∀ τ, (ofMap base.graph base.map).IsRegluing {w, v}
      (fun e e' ↦ base.graph.tgt e = v ∧ base.graph.src e' = w ∧
        ∃ i : Fin n, base.graph.incidenceIndex (e, true) = τ i + 1 ∧
          base.graph.incidenceIndex (e', false) = i + 1)
      (term' τ).graph (term' τ).map) :
    ∃ F : RelSkeinFamily X x₀ n, F.base = base ∧ HEq F.w w ∧ HEq F.v v ∧
      ∀ τ, F.term τ = term' τ⁻¹ :=
  ⟨⟨base, w, v, ne, isSource, isSink, map_eq, fun τ ↦ term' τ⁻¹, fun τ ↦
      RelSkeinFamily.couponJoins_eq_oppositeJoins_inv base w v τ ▸ h τ⁻¹⟩,
    rfl, HEq.rfl, HEq.rfl, fun _ ↦ rfl⟩

/-- For `Skein.relSkeinRel`: relative graphs `term' τ` that are the regluings of `base` for the
opposite joining give the relation `[base] = Σ_τ ε(τ) [term' τ]` of `relSkeinRel`, with the signs
of `term'` itself: the relation does not depend on the direction of the coupon.
Catalogue: qt-con-family-of-skein-related-graphs-at-a-point. -/
theorem RelSkeinFamily.relSkeinRel_of_isRegluing_opposite (R : Type v) [CommRing R] {n : ℕ}
    {x₀ : X} (base : RelGraphRep X x₀ n) (w v : base.graph.V) (ne : w ≠ v)
    (isSource : base.graph.IsSource n w) (isSink : base.graph.IsSink n v)
    (map_eq : base.map (base.graph.vertex w) = base.map (base.graph.vertex v))
    (term' : Equiv.Perm (Fin n) → RelGraphRep X x₀ n)
    (h : ∀ τ, (ofMap base.graph base.map).IsRegluing {w, v}
      (fun e e' ↦ base.graph.tgt e = v ∧ base.graph.src e' = w ∧
        ∃ i : Fin n, base.graph.incidenceIndex (e, true) = τ i + 1 ∧
          base.graph.incidenceIndex (e', false) = i + 1)
      (term' τ).graph (term' τ).map) :
    relSkeinRel X R n x₀ (RelGraphAlgebra.of X R n x₀ (Quot.mk _ base))
      (∑ τ, (Equiv.Perm.sign τ : ℤ) • RelGraphAlgebra.of X R n x₀ (Quot.mk _ (term' τ))) :=
  Or.inl ⟨⟨base, w, v, ne, isSource, isSink, map_eq, fun τ ↦ term' τ⁻¹, fun τ ↦
      RelSkeinFamily.couponJoins_eq_oppositeJoins_inv base w v τ ▸ h τ⁻¹⟩, rfl,
    (Fintype.sum_equiv (Equiv.inv _) _ _ fun τ ↦ by
      rw [Equiv.inv_apply, Equiv.Perm.sign_inv]).symm⟩

/-- For `Skein.RelGraphSkeinAlgebra`: relative graphs `term' τ` that are the regluings of `base`
for the opposite joining satisfy `[base] = Σ_τ ε(τ) [term' τ]` in `A_n(X, x₀)`.
Catalogue: qt-con-family-of-skein-related-graphs-at-a-point. -/
theorem RelSkeinFamily.relGraphSkeinAlgebra_base_eq_sum_of_isRegluing_opposite (R : Type v)
    [CommRing R] {n : ℕ} {x₀ : X} (base : RelGraphRep X x₀ n) (w v : base.graph.V) (ne : w ≠ v)
    (isSource : base.graph.IsSource n w) (isSink : base.graph.IsSink n v)
    (map_eq : base.map (base.graph.vertex w) = base.map (base.graph.vertex v))
    (term' : Equiv.Perm (Fin n) → RelGraphRep X x₀ n)
    (h : ∀ τ, (ofMap base.graph base.map).IsRegluing {w, v}
      (fun e e' ↦ base.graph.tgt e = v ∧ base.graph.src e' = w ∧
        ∃ i : Fin n, base.graph.incidenceIndex (e, true) = τ i + 1 ∧
          base.graph.incidenceIndex (e', false) = i + 1)
      (term' τ).graph (term' τ).map) :
    RelGraphSkeinAlgebra.of X R n x₀ (Quot.mk _ base) =
      ∑ τ, (Equiv.Perm.sign τ : ℤ) • RelGraphSkeinAlgebra.of X R n x₀ (Quot.mk _ (term' τ)) := by
  have hr := RingQuot.mkAlgHom_rel R (s := relSkeinRel X R n x₀)
    (RelSkeinFamily.relSkeinRel_of_isRegluing_opposite R base w v ne isSource isSink map_eq
      term' h)
  rw [map_sum] at hr
  exact hr.trans (Finset.sum_congr rfl fun τ _ ↦ by rw [map_zsmul]; rfl)

end Skein

end
