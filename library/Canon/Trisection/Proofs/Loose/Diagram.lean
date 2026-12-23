/-
The contraction under diffeomorphisms and isotopies of diagrams.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Stable
import Canon.Trisection.Moves
import Canon.Trisection.Proofs.Loose.Code
import Canon.Trisection.Proofs.Loose.Family
import Canon.Trisection.Proofs.Loose.Redundant

/-!
# Diffeomorphic and isotopic diagrams

For a triplet of involutory Hopf algebras with cotraces the contraction of a datum is the same
for diffeomorphic diagrams and for isotopic ones.

## Main results

* `HandleCalculus.HasLooseValue.congr_union`: the value depends only on the union of each
  colour.
* `HandleCalculus.contraction_eq_of_isDiffeomorphic`,
  `HandleCalculus.contraction_eq_of_isIsotopic`.
-/

open Set Function Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

universe u

variable {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k}
  {ΛA : A} {ΛB : B} {ΛC : C}

section Surface

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {g g' : ℕ}

/-- Two numbered families of disjoint curves with one union have the same curves. -/
theorem exists_equiv_range_eq {γ : Fin g → SimpleClosedCurve (𝓡 2) F}
    {γ' : Fin g' → SimpleClosedCurve (𝓡 2) F}
    (hd : Pairwise fun i j => Disjoint (γ i).range (γ j).range)
    (hd' : Pairwise fun i j => Disjoint (γ' i).range (γ' j).range)
    (h : ⋃ i, (γ i).range = ⋃ i, (γ' i).range) :
    ∃ σ : Fin g ≃ Fin g', ∀ i, (γ' (σ i)).range = (γ i).range := by
  have hne : ∀ {m : ℕ} (δ : Fin m → SimpleClosedCurve (𝓡 2) F) i, (δ i).range.Nonempty :=
    fun δ i => ⟨_, mem_range_self 0⟩
  have hpre : ∀ {m : ℕ} (δ : Fin m → SimpleClosedCurve (𝓡 2) F) i, IsPreconnected (δ i).range :=
    fun δ i => isPreconnected_range (δ i).contMDiff_toFun.continuous
  choose f hf using fun i => exists_subset_range_of_isPreconnected γ' hd' (hpre γ i) (hne γ i)
    (h ▸ subset_iUnion (fun i => (γ i).range) i)
  choose f' hf' using fun i => exists_subset_range_of_isPreconnected γ hd (hpre γ' i) (hne γ' i)
    (h.symm ▸ subset_iUnion (fun i => (γ' i).range) i)
  have key : ∀ i, f' (f i) = i := fun i => by
    obtain ⟨z, hz⟩ := hne γ i
    by_contra hne'
    exact disjoint_left.1 (hd hne') (hf' _ (hf i hz)) hz
  have key' : ∀ i, f (f' i) = i := fun i => by
    obtain ⟨z, hz⟩ := hne γ' i
    by_contra hne'
    exact disjoint_left.1 (hd' hne') (hf _ (hf' i hz)) hz
  exact ⟨⟨f, f', key, key'⟩, fun i =>
    Subset.antisymm (by simpa [key i] using hf' (f i)) (hf i)⟩

variable [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F} {z : k}

/-- The value depends only on the union of the curves of each colour. -/
theorem HasLooseValue.congr_union {δ : (Σ _ : Fin 3, Fin g) → SimpleClosedCurve (𝓡 2) F}
    {δ' : (Σ _ : Fin 3, Fin g') → SimpleClosedCurve (𝓡 2) F}
    (hb : IsBracketInput P Q R ΛA ΛB ΛC) (hl : IsLooseSystem Sigma.fst δ)
    (hl' : IsLooseSystem Sigma.fst δ') (h : ∀ c, ⋃ i, (δ ⟨c, i⟩).range = ⋃ i, (δ' ⟨c, i⟩).range)
    (hz : HasLooseValue P Q R ΛA ΛB ΛC o Sigma.fst δ z) :
    HasLooseValue P Q R ΛA ΛB ΛC o Sigma.fst δ' z := by
  choose σ hσ using fun c => exists_equiv_range_eq
    (γ := fun i => δ ⟨c, i⟩) (γ' := fun i => δ' ⟨c, i⟩)
    (fun i j hij => hl.disjoint ⟨c, i⟩ ⟨c, j⟩ rfl (by simpa using hij))
    (fun i j hij => hl'.disjoint ⟨c, i⟩ ⟨c, j⟩ rfl (by simpa using hij)) (h c)
  exact (hz.congr_range (γ' := δ' ∘ Equiv.sigmaCongrRight σ) hb hl fun p => hσ p.1 p.2).comp_equiv
    (Equiv.sigmaCongrRight σ) (fun _ => rfl) fun _ => rfl

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A diffeomorphism that keeps the orientations keeps the value. -/
theorem HasLooseValue.mapDiffeomorph {I G : Type*} [Finite I] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G] [IsManifold (𝓡 2) ∞ G] [IsManifold (𝓡 2) ∞ F]
    {o : ManifoldOrientation (𝓡 2) F} {o' : ManifoldOrientation (𝓡 2) G}
    {col : I → Fin 3} {γ : I → SimpleClosedCurve (𝓡 2) F} (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ G)
    (hφ : IsOrientationPreserving o o' φ) (h : HasLooseValue P Q R ΛA ΛB ΛC o col γ z) :
    HasLooseValue P Q R ΛA ΛB ΛC o' col (fun i => (γ i).mapDiffeomorph φ) z := by
  obtain ⟨X, hX, M, pt, hM, rfl⟩ := h
  exact ⟨X, hX, M, _, hM.mapDiffeomorph φ hφ, rfl⟩

end Surface

/-- The union of the curves of one colour of a diagram. -/
theorem iUnion_range_diagramCurve (T : Trisection.Diagram) (c : Fin 3) :
    ⋃ i, (diagramCurve T ⟨c, i⟩).range = T.system c := by
  simp only [range_diagramCurve, Trisection.Diagram.system]

/-- Diffeomorphic diagrams have one contraction. -/
theorem contraction_eq_of_isDiffeomorphic (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    {T T' : Trisection.Diagram} (h : Trisection.IsDiffeomorphic T T')
    {D : Trisection.Code T.genus} {D' : Trisection.Code T'.genus} (hD : Trisection.IsCode T D)
    (hD' : Trisection.IsCode T' D') :
    D.stateSum P Q R ΛA ΛB ΛC = D'.stateSum P Q R ΛA ΛB ΛC := by
  obtain ⟨φ, hφ, hsys⟩ := h
  have h₁ := (hasLooseValue_diagramCurve hD P Q R ΛA ΛB ΛC).mapDiffeomorph φ
    ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hφ)
  refine HasLooseValue.unique hb (isLooseSystem_diagramCurve T')
    (h₁.congr_union hb ((isLooseSystem_diagramCurve T).mapDiffeomorph φ)
      (isLooseSystem_diagramCurve T') fun c => ?_) (hasLooseValue_diagramCurve hD' P Q R ΛA ΛB ΛC)
  simp only [SimpleClosedCurve.range_mapDiffeomorph, ← image_iUnion, iUnion_range_diagramCurve,
    hsys]

/-- Isotopic diagrams have one contraction. -/
theorem contraction_eq_of_isIsotopic (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    {T T' : Trisection.Diagram} (h : Trisection.IsIsotopic T T')
    {D : Trisection.Code T.genus} {D' : Trisection.Code T'.genus} (hD : Trisection.IsCode T D)
    (hD' : Trisection.IsCode T' D') :
    D.stateSum P Q R ΛA ΛB ΛC = D'.stateSum P Q R ΛA ΛB ΛC := by
  obtain ⟨⟨S', g', hg', k', curve', he', hn', hd', hT'⟩, htr', h3'⟩ := T'
  obtain ⟨hS, G, hG, hemb, hdis, h0, h1⟩ := h
  dsimp only at hS
  subst hS
  set T' : Trisection.Diagram :=
    ⟨⟨T.surface, g', hg', k', curve', he', hn', hd', hT'⟩, htr', h3'⟩
  have hu : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let W (s : ℝ) (p : Σ _ : Fin 3, Fin T.genus) : SimpleClosedCurve (𝓡 2) T.surface.carrier :=
    SimpleClosedCurve.ofCircle (G p.1 p.2 (Real.smoothTransition s)) (hemb p.1 p.2 _ (hu s))
  have hW : ∀ p, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun z : ℝ × ℝ => W z.1 p z.2 := fun p =>
    (hG p.1 p.2).comp (ContMDiff.prodMk
      (Real.smoothTransition.contDiff.comp contDiff_fst).contMDiff
      (contMDiff_circleExp.comp (contDiff_const.mul contDiff_snd).contMDiff))
  have hWd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q : Σ _ : Fin 3, Fin T.genus, p.1 = q.1 → p ≠ q →
      Disjoint (W s p).range (W s q).range := by
    rintro s - ⟨c, i⟩ ⟨c', j⟩ (rfl : c = c') hne
    simp only [W, SimpleClosedCurve.range_ofCircle]
    exact hdis c _ (hu s) (by simpa using hne)
  have hW0 : ∀ c, ⋃ i, (W 0 ⟨c, i⟩).range = T.system c := fun c => by
    simpa [W, Real.smoothTransition.zero] using h0 c
  have hW1 : ∀ c, ⋃ i, (W 1 ⟨c, i⟩).range = ⋃ i, (diagramCurve T' ⟨c, i⟩).range := fun c => by
    rw [iUnion_range_diagramCurve]
    simpa [W, Real.smoothTransition.one, Trisection.Diagram.systemOn] using h1 c
  have key : ∀ {m : ℕ} (δ : (Σ _ : Fin 3, Fin m) → SimpleClosedCurve (𝓡 2) T.surface.carrier),
      IsLooseSystem Sigma.fst δ → ∀ (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      (∀ c, ⋃ i, (W s ⟨c, i⟩).range = ⋃ i, (δ ⟨c, i⟩).range) →
      IsLooseSystem Sigma.fst (W s) := by
    intro m δ hl s hs hr
    choose σ hσ using fun c => exists_equiv_range_eq
      (γ := fun i => W s ⟨c, i⟩) (γ' := fun i => δ ⟨c, i⟩)
      (fun i j hij => hWd s hs ⟨c, i⟩ ⟨c, j⟩ rfl (by simpa using hij))
      (fun i j hij => hl.disjoint ⟨c, i⟩ ⟨c, j⟩ rfl (by simpa using hij)) (hr c)
    exact (hl.comp (δ := δ ∘ Equiv.sigmaCongrRight σ) (Equiv.sigmaCongrRight σ).injective
      (fun _ => rfl) fun _ => rfl).of_range_eq fun p => (hσ p.1 p.2).symm
  have hl₀ := key _ (isLooseSystem_diagramCurve T) 0 (left_mem_Icc.2 zero_le_one) fun c => by
    rw [hW0, iUnion_range_diagramCurve]
  have hl₁ := key _ (isLooseSystem_diagramCurve T') 1 (right_mem_Icc.2 zero_le_one) hW1
  have hz := (hasLooseValue_diagramCurve hD P Q R ΛA ΛB ΛC).congr_union hb
    (isLooseSystem_diagramCurve T) hl₀ fun c => by rw [iUnion_range_diagramCurve, hW0]
  exact HasLooseValue.unique hb (isLooseSystem_diagramCurve T')
    ((hz.of_families hb hl₀ hl₁ hW hWd (fun _ => rfl) fun _ => rfl).congr_union hb hl₁
      (isLooseSystem_diagramCurve T') hW1) (hasLooseValue_diagramCurve hD' P Q R ΛA ΛB ΛC)

end HandleCalculus

end
