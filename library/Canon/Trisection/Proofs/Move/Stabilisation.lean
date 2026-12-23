/-
The contraction of a stabilised diagram is a product.
-/
import Canon.Lemmas.HandleCalculus.DiagramMoves
import Canon.Trisection.Proofs.Loose.Diagram
import Canon.Trisection.Proofs.Loose.Sum
import Canon.Trisection.Proofs.Move.Slide
import Canon.Trisection.Proofs.Move.SumDiagram

/-!
# Connected sums of diagrams

The curves of a connected sum are those of the two summands, carried by orientation preserving
maps with no common point, so the contraction is the product of the two contractions.

## Main results

* `HandleCalculus.contraction_eq_mul_of_isSumMaps`,
  `HandleCalculus.contraction_eq_mul_of_isStabilisation`.
-/

open Set Metric Function Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

universe u

variable {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k}
  {ΛA : A} {ΛB : B} {ΛC : C}

/-- The contraction of a connected sum of diagrams is the product of their contractions. -/
theorem contraction_eq_mul_of_isSumMaps (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    {T T₀ T' : Trisection.Diagram} {e : ℂ → T.surface.carrier} {e₀ : ℂ → T₀.surface.carrier}
    {f : T.surface.carrier → T'.surface.carrier} {f₀ : T₀.surface.carrier → T'.surface.carrier}
    (h : IsSumMaps T T₀ T' e e₀ f f₀) {D : Trisection.Code T.genus}
    {D₀ : Trisection.Code T₀.genus} {D' : Trisection.Code T'.genus} (hD : Trisection.IsCode T D)
    (hD₀ : Trisection.IsCode T₀ D₀) (hD' : Trisection.IsCode T' D') :
    D'.stateSum P Q R ΛA ΛB ΛC =
      D.stateSum P Q R ΛA ΛB ΛC * D₀.stateSum P Q R ΛA ΛB ΛC := by
  obtain ⟨-, -, -, -, he, he₀, hf, hf₀, hp, hp₀, hi, hi₀, -, -, hov, hsys⟩ := h
  have hball : closedBall (0 : ℂ) (1 / 2) ⊆ closedBall 0 2 :=
    closedBall_subset_closedBall (by norm_num)
  have hU : ∀ p, (diagramCurve T p).range ⊆ (e '' closedBall 0 (1 / 2))ᶜ := fun p x hx hxe =>
    disjoint_left.1 (he p.1) (image_mono hball hxe)
      (mem_iUnion.2 ⟨p.2, range_diagramCurve _ p ▸ hx⟩)
  have hU₀ : ∀ p, (diagramCurve T₀ p).range ⊆ (e₀ '' closedBall 0 (1 / 2))ᶜ := fun p x hx hxe =>
    disjoint_left.1 (he₀ p.1) (image_mono hball hxe)
      (mem_iUnion.2 ⟨p.2, range_diagramCurve _ p ▸ hx⟩)
  choose γ hγ using fun p => exists_curve_map hf hi (diagramCurve T p) (hU p)
  choose γ₀ hγ₀ using fun p => exists_curve_map hf₀ hi₀ (diagramCurve T₀ p) (hU₀ p)
  have hr : ∀ p, (γ p).range = f '' (diagramCurve T p).range := fun p => by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg Set.range (funext (hγ p))
  have hr₀ : ∀ p, (γ₀ p).range = f₀ '' (diagramCurve T₀ p).range := fun p => by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg Set.range (funext (hγ₀ p))
  have hmix : ∀ p p₀, Disjoint (γ p).range (γ₀ p₀).range := fun p p₀ => by
    rw [hr, hr₀, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨z, -, hz2, rfl, -⟩ := hov x (hU p hx) y (hU₀ p₀ hy) hxy.symm
    exact disjoint_left.1 (he p.1) (mem_image_of_mem e (mem_closedBall_zero_iff.2 hz2.le))
      (mem_iUnion.2 ⟨p.2, range_diagramCurve _ p ▸ hx⟩)
  have hz := ((hasLooseValue_diagramCurve hD P Q R ΛA ΛB ΛC).of_map
      (o' := T'.surface.orientation.toOther) hU hf hi
      (fun x hx => (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 (hp x hx)) hγ).union hmix
    ((hasLooseValue_diagramCurve hD₀ P Q R ΛA ΛB ΛC).of_map
      (o' := T'.surface.orientation.toOther) hU₀ hf₀ hi₀
      (fun x hx => (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 (hp₀ x hx)) hγ₀)
  -- the curves of each colour of the sum are those of the summands
  have hcurve : ∀ {F : Type} [TopologicalSpace F] [T2Space F]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] (δ : SimpleClosedCurve (𝓡 2) F),
      IsClosed δ.range ∧ IsConnected δ.range := fun δ =>
    ⟨δ.isCompact_range.isClosed, isConnected_range δ.contMDiff_toFun.continuous⟩
  have hper : ∀ c, ∃ σ : Fin T.genus ⊕ Fin T₀.genus ≃ Fin T'.genus, ∀ l,
      range (T'.curve c (σ l)) =
        Sum.elim (fun i => (γ ⟨c, i⟩).range) (fun i => (γ₀ ⟨c, i⟩).range) l := fun c => by
    refine exists_equiv_eq_of_iUnion_eq (fun l => ?_)
      (DiagramMoves.isClosed_isConnected_curve T' c) ?_
      (T'.disjoint c) ?_
    · rcases l with i | i
      exacts [hcurve _, hcurve _]
    · rintro (i | i) (i' | i') hne
      · simp only [onFun, Sum.elim_inl, hr, range_diagramCurve]
        exact Disjoint.image (T.disjoint c fun e => hne (by rw [e])) hi
          (range_diagramCurve _ (⟨c, i⟩ : Σ _ : Fin 3, _) ▸ hU _)
          (range_diagramCurve _ (⟨c, i'⟩ : Σ _ : Fin 3, _) ▸ hU _)
      · exact hmix _ _
      · exact (hmix _ _).symm
      · simp only [onFun, Sum.elim_inr, hr₀, range_diagramCurve]
        exact Disjoint.image (T₀.disjoint c fun e => hne (by rw [e])) hi₀
          (range_diagramCurve _ (⟨c, i⟩ : Σ _ : Fin 3, _) ▸ hU₀ _)
          (range_diagramCurve _ (⟨c, i'⟩ : Σ _ : Fin 3, _) ▸ hU₀ _)
    · refine Eq.trans ?_ (hsys c).symm
      simp only [iUnion_sum, Sum.elim_inl, Sum.elim_inr, hr, hr₀, range_diagramCurve,
        Trisection.Diagram.system, image_iUnion]
  choose σ hσ using hper
  let E : (Σ _ : Fin 3, Fin T.genus) ⊕ (Σ _ : Fin 3, Fin T₀.genus) ≃ Σ _ : Fin 3, Fin T'.genus :=
    (Equiv.sigmaSumDistrib _ _).symm.trans (Equiv.sigmaCongrRight σ)
  have hcol : ∀ l, (E l).1 = Sum.elim Sigma.fst Sigma.fst l := by
    rintro (l | l) <;> rfl
  have hrange : ∀ l, (diagramCurve T' (E l)).range = (Sum.elim γ γ₀ l).range := by
    rintro (⟨c, i⟩ | ⟨c, i⟩) <;> rw [range_diagramCurve]
    exacts [hσ c (.inl i), hσ c (.inr i)]
  have hl : IsLooseSystem (Sum.elim Sigma.fst Sigma.fst) (diagramCurve T' ∘ E) :=
    (isLooseSystem_diagramCurve T').comp E.injective hcol fun _ => rfl
  exact (HasLooseValue.unique hb (isLooseSystem_diagramCurve T')
    ((hz.congr_range hb (hl.of_range_eq fun l => (hrange l).symm) hrange).comp_equiv E hcol
      fun _ => rfl) (hasLooseValue_diagramCurve hD' P Q R ΛA ΛB ΛC)).symm

/-- The contraction of a stabilised diagram is that of the diagram times that of a standard
stabilising one. -/
theorem contraction_eq_mul_of_isStabilisation (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    {T T' : Trisection.Diagram} (h : Trisection.IsStabilisation T T')
    {D : Trisection.Code T.genus} {D' : Trisection.Code T'.genus} (hD : Trisection.IsCode T D)
    (hD' : Trisection.IsCode T' D') :
    ∃ (T₀ : Trisection.Diagram) (D₀ : Trisection.Code T₀.genus),
      Trisection.IsStandardStabilising T₀ ∧ Trisection.IsCode T₀ D₀ ∧
        D'.stateSum P Q R ΛA ΛB ΛC =
          D.stateSum P Q R ΛA ΛB ΛC * D₀.stateSum P Q R ΛA ΛB ΛC := by
  obtain ⟨T₀, e, e₀, f, f₀, hT₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16⟩ := h
  obtain ⟨D₀, hD₀⟩ := exists_isCode T₀
  exact ⟨T₀, D₀, hT₀, hD₀, contraction_eq_mul_of_isSumMaps hb
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ hD hD₀ hD'⟩

end HandleCalculus

end
