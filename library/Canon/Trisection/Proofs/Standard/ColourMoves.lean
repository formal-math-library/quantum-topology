/-
Loose systems joined colour by colour.
-/
import Canon.Trisection.Proofs.Loose.SlideNeutral
import Canon.Trisection.Proofs.Standard.StageValue

/-!
# Loose systems joined colour by colour

Two loose systems with two cut systems and further curves have one value when the cut systems of
either colour are joined by neutral steps and an isotopy carries the further curves of the one to
those of the other.  Each colour is in turn moved into general position to both systems at once.

## Main results

* `HandleCalculus.Standard.hasLooseValue_of_chains`.
-/

open Set Function Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Standard

open Canon Canon.CodeValue

universe u v

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F]
  {o : ManifoldOrientation (𝓡 2) F} {I : Type v} [Finite I] {col : I → Fin 3}
  {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k}
  {ΛA : A} {ΛB : B} {ΛC : C}

/-- One colour of two loose systems, whose cut systems are joined by neutral steps, is replaced in
both by one system in general position, the first value passing on and the second back. -/
theorem exists_colourStep (hb : IsBracketInput P Q R ΛA ΛB ΛC) {c : Fin 3}
    (hf : colourFactor (k := k) ΛA ΛB ΛC c ≠ 0) {g : ℕ} (e : Fin g ≃ {i // col i = c})
    {γ₀ γ₁ : I → SimpleClosedCurve (𝓡 2) F} (h₀ : IsLooseSystem col γ₀)
    (h₁ : IsLooseSystem col γ₁) {x₀ x₁ : CutVertex g F}
    (hx₀ : ∀ a, (γ₀ (e a)).range = (x₀.curve a).range)
    (hx₁ : ∀ a, (γ₁ (e a)).range = (x₁.curve a).range) (hch : x₀.IsNeutralChain x₁) :
    ∃ δ₀ δ₁ : I → SimpleClosedCurve (𝓡 2) F, IsLooseSystem col δ₀ ∧ IsLooseSystem col δ₁ ∧
      (∀ i, col i ≠ c → δ₀ i = γ₀ i ∧ δ₁ i = γ₁ i) ∧ (∀ i, col i = c → δ₀ i = δ₁ i) ∧
      ∀ z, (HasLooseValue P Q R ΛA ΛB ΛC o col γ₀ z → HasLooseValue P Q R ΛA ΛB ΛC o col δ₀ z) ∧
        (HasLooseValue P Q R ΛA ΛB ΛC o col δ₁ z → HasLooseValue P Q R ΛA ΛB ΛC o col γ₁ z) := by
  classical
  obtain ⟨φ, hφ, hgen⟩ := exists_isotopy_transverse o (Sum.elim γ₀ γ₁)
    ((h₀.finite_crossingSet o).union (h₁.finite_crossingSet o)) (g := x₁.curve)
    fun i j hij => x₁.isCutSystem.1 hij
  let y := x₁.map φ
  let fill : (I → SimpleClosedCurve (𝓡 2) F) → I → SimpleClosedCurve (𝓡 2) F := fun γ i =>
    if h : col i = c then y.curve (e.symm ⟨i, h⟩) else γ i
  have hfill : ∀ γ a, fill γ (e a) = y.curve a := fun γ a => by simp [fill, (e a).2]
  have hfillne : ∀ γ i, col i ≠ c → fill γ i = γ i := fun γ i hi => dif_neg hi
  have hmem : ∀ i, col i = c → ∃ a, (e a).1 = i := fun i hi => ⟨e.symm ⟨i, hi⟩, by simp⟩
  have hy : ∀ a, (y.curve a).range = ((x₁.curve a).mapDiffeomorph φ).range := fun a => by
    rw [CutVertex.range_map_curve, SimpleClosedCurve.range_mapDiffeomorph]
  have hloose : ∀ γ, IsLooseSystem col γ → (∀ i, ∃ j, Sum.elim γ₀ γ₁ j = γ i) →
      crossingSet col γ ⊆ crossingSet col γ₀ ∪ crossingSet col γ₁ →
      IsLooseSystem col (fill γ) := fun γ hl hsub hS => by
    refine hl.of_colour (c := c) (hfillne γ) (fun i j hi hj hij => ?_) (fun i j hi _ => ?_)
      fun i hi => ?_
    · obtain ⟨a, rfl⟩ := hmem i hi
      obtain ⟨b, rfl⟩ := hmem j hj
      rw [hfill, hfill]
      exact y.isCutSystem.1 fun h => hij (h ▸ rfl)
    · obtain ⟨a, rfl⟩ := hmem i hi
      obtain ⟨l, hl'⟩ := hsub j
      rw [hfill, ← hl']
      exact ((hgen a).1 l).of_range_eq (hy a) rfl
    · obtain ⟨a, rfl⟩ := hmem i hi
      rw [hfill, hy]
      exact (hgen a).2.mono_right fun p ⟨q, r, _, _, hqr, hq, hr⟩ => hS ⟨q, r, hqr, hq, hr⟩
  have hl₀ := hloose γ₀ h₀ (fun i => ⟨.inl i, rfl⟩) subset_union_left
  have hl₁ := hloose γ₁ h₁ (fun i => ⟨.inr i, rfl⟩) subset_union_right
  have hstep : x₁.IsNeutralStep y :=
    .inl ⟨φ, Equiv.refl _, hφ, fun a => (CutVertex.range_map_curve x₁ φ a).symm⟩
  refine ⟨fill γ₀, fill γ₁, hl₀, hl₁, fun i hi => ⟨hfillne _ i hi, hfillne _ i hi⟩,
    fun i hi => ?_, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := hmem i hi
    rw [hfill, hfill]
  · exact hz.of_isNeutralChain hb hf (Relation.ReflTransGen.tail hch hstep) e h₀ hl₀ hx₀
      (fun a => by rw [hfill]) fun i hi => by rw [hfillne _ i hi]
  · exact hz.of_isNeutralChain hb hf
      (CutVertex.IsNeutralChain.symm (Relation.ReflTransGen.single hstep)) e hl₁ h₁
      (fun a => by rw [hfill]) hx₁ fun i hi => by rw [hfillne _ i hi]

/-- Two loose systems of two cut systems and further curves have one value when the cut systems are
joined by neutral steps and an isotopy carries the further curves over. -/
theorem hasLooseValue_of_chains (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    (hA : colourFactor (k := k) ΛA ΛB ΛC 0 ≠ 0) (hB : colourFactor (k := k) ΛA ΛB ΛC 1 ≠ 0)
    {g m : ℕ} {γ₀ γ₁ : Fin g ⊕ Fin g ⊕ Fin m → SimpleClosedCurve (𝓡 2) F}
    (h₀ : IsLooseSystem (stageCol g m) γ₀) (h₁ : IsLooseSystem (stageCol g m) γ₁)
    {r₀ r₁ l₀ l₁ : CutVertex g F} (hr₀ : ∀ a, (γ₀ (.inl a)).range = (r₀.curve a).range)
    (hr₁ : ∀ a, (γ₁ (.inl a)).range = (r₁.curve a).range) (hr : r₀.IsNeutralChain r₁)
    (hl₀ : ∀ a, (γ₀ (.inr (.inl a))).range = (l₀.curve a).range)
    (hl₁ : ∀ a, (γ₁ (.inr (.inl a))).range = (l₁.curve a).range) (hl : l₀.IsNeutralChain l₁)
    {φ : F → F} (hφ : IsCompactlyIsotopicToId (𝓡 2) φ)
    (hcurve : ∀ j, (γ₁ (.inr (.inr j))).range = φ '' (γ₀ (.inr (.inr j))).range) {z : k}
    (hz : HasLooseValue P Q R ΛA ΛB ΛC o (stageCol g m) γ₀ z) :
    HasLooseValue P Q R ΛA ΛB ΛC o (stageCol g m) γ₁ z := by
  let e₀ : Fin g ≃ {i // stageCol g m i = 0} :=
    { toFun := fun a => ⟨.inl a, rfl⟩
      invFun := fun i => match i with
        | ⟨.inl a, _⟩ => a
        | ⟨.inr (.inl _), h⟩ => absurd h (by simp [stageCol])
        | ⟨.inr (.inr _), h⟩ => absurd h (by simp [stageCol])
      left_inv := fun a => rfl
      right_inv := by rintro ⟨i | i | i, hi⟩ <;> simp [stageCol] at hi ⊢ }
  let e₁ : Fin g ≃ {i // stageCol g m i = 1} :=
    { toFun := fun a => ⟨.inr (.inl a), rfl⟩
      invFun := fun i => match i with
        | ⟨.inl _, h⟩ => absurd h (by simp [stageCol])
        | ⟨.inr (.inl a), _⟩ => a
        | ⟨.inr (.inr _), h⟩ => absurd h (by simp [stageCol])
      left_inv := fun a => rfl
      right_inv := by rintro ⟨i | i | i, hi⟩ <;> simp [stageCol] at hi ⊢ }
  obtain ⟨δ₀, δ₁, hd₀, hd₁, hkeep, heq, hval⟩ :=
    exists_colourStep (o := o) hb hA e₀ h₀ h₁ hr₀ hr₁ hr
  obtain ⟨ε₀, ε₁, he₀, he₁, hkeep', heq', hval'⟩ := exists_colourStep (o := o) hb hB e₁ hd₀ hd₁
    (fun a => by rw [(hkeep _ (by rw [(e₁ a).2]; decide)).1]; exact hl₀ a)
    (fun a => by rw [(hkeep _ (by rw [(e₁ a).2]; decide)).2]; exact hl₁ a) hl
  refine (hval z).2 ((hval' z).2 (((hval' z).1 ((hval z).1 hz)).of_isotopy hb he₀ he₁ hφ
    (c := 2) (fun i hi => ?_) fun i hi => ?_))
  · rw [(hkeep' i (by rw [hi]; decide)).1, (hkeep' i (by rw [hi]; decide)).2,
      (hkeep i (by rw [hi]; decide)).1, (hkeep i (by rw [hi]; decide)).2]
    rcases i with i | i | i <;> simp [stageCol] at hi
    exact hcurve i
  · rcases i with i | i | i
    · rw [(hkeep' (.inl i) (by simp [stageCol])).1, (hkeep' (.inl i) (by simp [stageCol])).2,
        heq (.inl i) rfl]
    · rw [heq' (.inr (.inl i)) rfl]
    · exact absurd rfl hi

end HandleCalculus.Standard

end
