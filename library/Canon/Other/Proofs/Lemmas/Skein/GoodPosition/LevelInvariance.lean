import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SlideSteps

/-!
# Invariance from levels

A value of stated tangles that are admissible at a vector of levels, constant along admissible
steps and equal at any two vectors of levels at which a tangle is admissible, extends to an
invariant of isotopy of all stated tangles. No general position of isotopies is needed: near each
time one slab system is good, and the slid tangles have a constant value.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} {n m : ℕ} {V : Type*}

/-- A value of tangles at levels: constant along admissible steps, and equal at two vectors of
levels at which the tangle is admissible. -/
structure IsLevelInvariant (b : ι → LevelBand F) (f : (ι → ℝ) → StatedTangle F → V) : Prop where
  eq_of_step : ∀ r α β, StatedTangle.IsAdmissibleStep b r α β → f r α = f r β
  eq_of_levels : ∀ r r' α, IsAdmissible b r α.strands → IsAdmissible b r' α.strands →
    f r α = f r' α

variable {b : ι → LevelBand F} (hb : Pairwise (Disjoint on fun e => (b e).range)) [Finite ι]
  {f : (ι → ℝ) → StatedTangle F → V} (hf : IsLevelInvariant b f)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The fraction one is a fraction. -/
lemma one_fraction_mem {κ : Type*} (k : κ) : (fun _ : κ => (1 : ℝ)) k ∈ Icc (0 : ℝ) 1 :=
  ⟨zero_le_one, le_rfl⟩

omit [Finite ι] in
/-- Slabs with vanishing fraction can be left out. -/
lemma isAdmissibleStep_slide_comp {κ κ' : Type*} [Finite κ] [Finite κ'] {D : κ → Slab F}
    {D' : κ' → Slab F} (hD : Pairwise (Disjoint on fun k => (D k).region))
    (hD' : Pairwise (Disjoint on fun k => (D' k).region)) {γ : Strands F n m} (hT : IsTangle γ)
    (hgood : ∀ k, (D k).IsGood γ) (hgood' : ∀ k, (D' k).IsGood γ) {g : κ' → κ} (hg : Injective g)
    (hDg : ∀ k, D (g k) = D' k) {l : κ → ℝ} {l' : κ' → ℝ} (hl : ∀ k, l k ∈ Icc (0 : ℝ) 1)
    (hl' : ∀ k, l' k ∈ Icc (0 : ℝ) 1) (hlg : ∀ k, l (g k) = l' k)
    (h0 : ∀ k ∉ range g, l k = 0) {r : ι → ℝ} {σ : Fin m × Bool → ℤˣ}
    (hadm : IsAdmissible b r (slideStrands D l γ)) :
    StatedTangle.IsAdmissibleStep b r (slideTangle hD hT hgood l hl σ)
      (slideTangle hD' hT hgood' l' hl' σ) := by
  obtain rfl : D' = D ∘ g := funext fun k => (hDg k).symm
  obtain rfl : l' = l ∘ g := funext fun k => (hlg k).symm
  exact StatedTangle.isAdmissibleStep_ofStrands _ _
    (fun c s hs => (slideStrands_comp hD hgood hg h0 hs).symm) hadm

/-- The value of strands slid in a good slab system, at its levels. -/
def slabValue (f : (ι → ℝ) → StatedTangle F → V) (S : SlabSystem b) {γ : Strands F n m}
    (hT : IsTangle γ) (hgood : ∀ e, (S.slab e).IsGood γ) (σ : Fin m × Bool → ℤˣ) : V :=
  f S.levels (slideTangle (S.disjoint_region hb) hT hgood (fun _ => 1) one_fraction_mem σ)

section

include hb

/-- Slid with fraction one, strands are admissible at the levels of the system. -/
lemma SlabSystem.isAdmissible_slide (S : SlabSystem b) {γ : Strands F n m} (hT : IsTangle γ)
    (hgood : ∀ e, (S.slab e).IsGood γ) {l : ι → ℝ} (hl : ∀ e, l e = 1) :
    IsAdmissible b S.levels (slideStrands S.slab l γ) := fun e =>
  S.band_eq e ▸ isAdmissibleAt_slide (S.disjoint_region hb) hT hgood (hl e)

variable {γ : Strands F n m} {σ : Fin m × Bool → ℤˣ}
include hf

/-- Two systems, one above the other, give the same value. -/
lemma slabValue_eq_of_above (S S' : SlabSystem b)
    (h : S'.Above fun e => (S.slab e).centre + (S.slab e).width) (hT : IsTangle γ)
    (hg : ∀ e, (S.slab e).IsGood γ) (hg' : ∀ e, (S'.slab e).IsGood γ) :
    slabValue hb f S hT hg σ = slabValue hb f S' hT hg' σ := by
  set D : ι ⊕ ι → Slab F := Sum.elim S.slab S'.slab
  have hD : Pairwise (Disjoint on fun k => (D k).region) := S.disjoint_union hb S' h
  have hgood : ∀ k, (D k).IsGood γ := fun k => by cases k <;> simp [D, hg, hg']
  have hmem : ∀ a c : ℝ, a ∈ Icc (0 : ℝ) 1 → c ∈ Icc (0 : ℝ) 1 →
      ∀ k, Sum.elim (fun _ : ι => a) (fun _ : ι => c) k ∈ Icc (0 : ℝ) 1 := fun a c ha hc k => by
    cases k <;> assumption
  have hadm : ∀ l : ι ⊕ ι → ℝ, (∀ e, l (.inl e) = 1) →
      IsAdmissible b S.levels (slideStrands D l γ) := fun l hl e =>
    S.band_eq e ▸ isAdmissibleAt_slide hD hT hgood (k := .inl e) (hl e)
  have hadm' : ∀ l : ι ⊕ ι → ℝ, (∀ e, l (.inr e) = 1) →
      IsAdmissible b S'.levels (slideStrands D l γ) := fun l hl e =>
    S'.band_eq e ▸ isAdmissibleAt_slide hD hT hgood (k := .inr e) (hl e)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e₁ : StatedTangle.IsAdmissibleStep b S.levels
      (slideTangle hD hT hgood _ (hmem 1 0 h1 h0) σ)
      (slideTangle hD hT hgood _ (hmem 1 1 h1 h1) σ) :=
    isAdmissibleStep_slide hD hT hgood _ _ fun τ _ => hadm _ fun e => by simp
  have e₂ : StatedTangle.IsAdmissibleStep b S'.levels
      (slideTangle hD hT hgood _ (hmem 0 1 h0 h1) σ)
      (slideTangle hD hT hgood _ (hmem 1 1 h1 h1) σ) :=
    isAdmissibleStep_slide hD hT hgood _ _ fun τ _ => hadm' _ fun e => by simp
  have e₃ : StatedTangle.IsAdmissibleStep b S.levels
      (slideTangle hD hT hgood _ (hmem 1 0 h1 h0) σ)
      (slideTangle (S.disjoint_region hb) hT hg (fun _ => 1) one_fraction_mem σ) :=
    isAdmissibleStep_slide_comp hD _ hT hgood _ (g := Sum.inl) Sum.inl_injective (fun _ => rfl)
      _ _ (fun _ => rfl) (fun k hk => by cases k <;> simp_all) (hadm _ fun e => rfl)
  have e₄ : StatedTangle.IsAdmissibleStep b S'.levels
      (slideTangle hD hT hgood _ (hmem 0 1 h0 h1) σ)
      (slideTangle (S'.disjoint_region hb) hT hg' (fun _ => 1) one_fraction_mem σ) :=
    isAdmissibleStep_slide_comp hD _ hT hgood _ (g := Sum.inr) Sum.inr_injective (fun _ => rfl)
      _ _ (fun _ => rfl) (fun k hk => by cases k <;> simp_all) (hadm' _ fun e => rfl)
  rw [slabValue, slabValue, ← hf.eq_of_step _ _ _ e₃, hf.eq_of_step _ _ _ e₁,
    ← hf.eq_of_step _ _ _ e₄, hf.eq_of_step _ _ _ e₂]
  refine hf.eq_of_levels _ _ _ ?_ ?_ <;> rw [slideTangle, StatedTangle.strands_ofStrands]
  exacts [hadm _ fun _ => rfl, hadm' _ fun _ => rfl]

/-- All good slab systems give the same value. -/
lemma slabValue_eq (S S' : SlabSystem b) (hT : IsTangle γ) (hg : ∀ e, (S.slab e).IsGood γ)
    (hg' : ∀ e, (S'.slab e).IsGood γ) : slabValue hb f S hT hg σ = slabValue hb f S' hT hg' σ := by
  obtain ⟨S'', habove, hgood⟩ := SlabSystem.exists_above (b := b) isOpen_univ
    (G := fun c (q : ℝ × ℝ) => γ c q.2) hT.contMDiffOn_family (fun _ _ => hT) (mem_univ (0 : ℝ))
    fun e => max ((S.slab e).centre + (S.slab e).width) ((S'.slab e).centre + (S'.slab e).width)
  have hg'' : ∀ e, (S''.slab e).IsGood γ := hgood.self_of_nhds
  rw [slabValue_eq_of_above hb hf S S'' (fun e => (le_max_left _ _).trans_lt (habove e)) hT hg hg'',
    slabValue_eq_of_above hb hf S' S'' (fun e => (le_max_right _ _).trans_lt (habove e)) hT hg'
      hg'']

end

omit hb in
/-- A tangle has a good slab system. -/
lemma exists_isGood {γ : Strands F n m} (hT : IsTangle γ) (M : ι → ℝ) :
    ∃ S : SlabSystem b, S.Above M ∧ ∀ e, (S.slab e).IsGood γ :=
  let ⟨S, h, hg⟩ := SlabSystem.exists_above (b := b) isOpen_univ
    (G := fun c (q : ℝ × ℝ) => γ c q.2) hT.contMDiffOn_family (fun _ _ => hT) (mem_univ (0 : ℝ)) M
  ⟨S, h, hg.self_of_nhds⟩

/-- The common value of strands. -/
def strandValue (f : (ι → ℝ) → StatedTangle F → V) {γ : Strands F n m} (hT : IsTangle γ)
    (σ : Fin m × Bool → ℤˣ) : V :=
  slabValue hb f (exists_isGood (b := b) hT fun _ => 0).choose hT
    (exists_isGood (b := b) hT fun _ => 0).choose_spec.2 σ

variable {γ : Strands F n m} {σ : Fin m × Bool → ℤˣ}
include hb hf

/-- Every good slab system gives the common value. -/
lemma slabValue_eq_strandValue (S : SlabSystem b) (hT : IsTangle γ)
    (hg : ∀ e, (S.slab e).IsGood γ) : slabValue hb f S hT hg σ = strandValue hb f hT σ :=
  slabValue_eq hb hf _ _ _ _ _

/-- At levels where the tangle is admissible its value is the common value. -/
lemma strandValue_eq (α : StatedTangle F) {r : ι → ℝ} (hr : IsAdmissible b r α.strands) :
    strandValue hb f α.isTangle_strands α.state = f r α := by
  obtain ⟨S, habove, hg⟩ := exists_isGood (b := b) α.isTangle_strands r
  rw [← slabValue_eq_strandValue hb hf S α.isTangle_strands hg, slabValue]
  have hD := S.disjoint_region hb
  have hl : ∀ a ∈ Icc (0 : ℝ) 1, ∀ e : ι, (fun _ => a) e ∈ Icc (0 : ℝ) 1 := fun a ha _ => ha
  have hadm : ∀ l, IsAdmissible b r (slideStrands S.slab l α.strands) := fun l e =>
    (hr e).slide hD α.isTangle_strands hg fun k _ => S.disjoint_line hb habove e k
  have e₀ : StatedTangle.IsAdmissibleStep b r α
      (slideTangle hD α.isTangle_strands hg _ (hl 0 ⟨le_rfl, zero_le_one⟩) α.state) :=
    StatedTangle.isAdmissibleStep_ofStrands α.isTangle_strands _
      (fun c s hs => slide_eq_self hD hg hs fun _ _ => rfl) hr
  have e₁ : StatedTangle.IsAdmissibleStep b r
      (slideTangle hD α.isTangle_strands hg _ (hl 0 ⟨le_rfl, zero_le_one⟩) α.state)
      (slideTangle hD α.isTangle_strands hg (fun _ => 1) one_fraction_mem α.state) :=
    isAdmissibleStep_slide hD α.isTangle_strands hg _ _ fun τ _ => hadm _
  rw [hf.eq_of_step _ _ _ e₀, hf.eq_of_step _ _ _ e₁]
  refine hf.eq_of_levels _ _ _ ?_ ?_ <;> rw [slideTangle, StatedTangle.strands_ofStrands]
  exacts [S.isAdmissible_slide hb α.isTangle_strands hg fun _ => rfl, hadm _]

/-- Renumbered strands have the same value. -/
lemma strandValue_renumber {n' m' : ℕ} {δ : Strands F n' m'} {σ' : Fin m' × Bool → ℤˣ}
    {a : Fin n ≃ Fin n'} {a' : Fin m ≃ Fin m'} {t : Fin n ⊕ Fin m → Bool}
    (hT : IsTangle γ) (hT' : IsTangle δ) (h : IsRenumbering a a' t γ δ)
    (hσ : ∀ i e, σ' (a' i, xor (t (.inr i)) e) = σ (i, e)) :
    strandValue hb f hT σ = strandValue hb f hT' σ' := by
  obtain ⟨S, -, hg⟩ := exists_isGood (b := b) hT fun _ => 0
  rw [← slabValue_eq_strandValue hb hf S hT hg,
    ← slabValue_eq_strandValue hb hf S hT' fun e => h.isGood hT (hg e)]
  exact hf.eq_of_step _ _ _ (isAdmissibleStep_renumber _ hT hT' h hσ hg _ _
    (S.isAdmissible_slide hb hT hg fun _ => rfl))

/-- The value is constant along a smooth family of tangles. -/
lemma strandValue_family {G : Fin n ⊕ Fin m → ℝ × ℝ → FramedPoint F}
    (hG : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (G c) (univ ×ˢ times c))
    (hT : ∀ x, IsTangle fun c u => G c (x, u)) (x y : ℝ) :
    strandValue hb f (hT x) σ = strandValue hb f (hT y) σ := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    ((IsLocallyConstant.iff_eventually_eq fun x => strandValue hb f (hT x) σ).2 fun x₀ => ?_) x y
  obtain ⟨S, -, hg⟩ := SlabSystem.exists_above (b := b) isOpen_univ hG (fun x _ => hT x)
    (mem_univ x₀) fun _ => 0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hg
  filter_upwards [Metric.ball_mem_nhds x₀ hε] with x hx
  have hx₀ : x₀ ∈ Metric.ball x₀ ε := Metric.mem_ball_self hε
  rw [← slabValue_eq_strandValue hb hf S (hT x) (hball x hx),
    ← slabValue_eq_strandValue hb hf S (hT x₀) (hball x₀ hx₀)]
  exact hf.eq_of_step _ _ _ (isAdmissibleStep_family _ (convex_ball x₀ ε)
    (fun c => (hG c).mono (prod_mono (subset_univ _) subset_rfl)) (fun x _ => hT x) hball _
    (fun x hx => S.isAdmissible_slide hb (hT x) (hball x hx) fun _ => rfl) hx hx₀)

/-- **Invariance from levels**: a value that is constant along admissible steps and independent of
the levels is that of a unique invariant on the classes of admissible tangles. -/
theorem exists_invariant_of_isLevelInvariant :
    ∃ g : TangleClass F → V, ∀ (r : ι → ℝ) (α : StatedTangle F),
      IsAdmissible b r α.strands → g (TangleClass.mk α) = f r α := by
  refine ⟨Quotient.lift (fun α : StatedTangle F => strandValue hb f α.isTangle_strands α.state)
    fun α β h => ?_, fun r α hr => strandValue_eq hb hf α hr⟩
  induction h with
  | rel α β h =>
    obtain ⟨a, a', t, G, hG, hT, h₀, h₁, hσ⟩ := StatedTangle.IsotopyStep.exists_family h
    calc strandValue hb f α.isTangle_strands α.state
        = strandValue hb f (hT 0) α.state := (strandValue_renumber hb hf (hT 0) α.isTangle_strands
          (IsRenumbering.of_eqOn (fun c s hs => (h₀ c s hs).symm))
          fun i e => congrArg (fun b => α.state (i, b)) (Bool.false_xor e)).symm
      _ = strandValue hb f (hT 1) α.state := strandValue_family hb hf hG hT 0 1
      _ = strandValue hb f β.isTangle_strands β.state :=
          strandValue_renumber hb hf (hT 1) β.isTangle_strands h₁ hσ
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit hb hf [Finite ι] in
/-- Sliding with any fractions gives an isotopic tangle. -/
theorem isIsotopic_slideTangle {κ : Type*} [Finite κ] {D : κ → Slab F}
    (hD : Pairwise (Disjoint on fun k => (D k).region)) (α : StatedTangle F)
    (hgood : ∀ k, (D k).IsGood α.strands) (l : κ → ℝ) (hl : ∀ k, l k ∈ Icc (0 : ℝ) 1) :
    α.IsIsotopic (slideTangle hD α.isTangle_strands hgood l hl α.state) := by
  have h0 : ∀ k : κ, (fun _ => (0 : ℝ)) k ∈ Icc (0 : ℝ) 1 := fun _ => ⟨le_rfl, zero_le_one⟩
  refine .trans _ (slideTangle hD α.isTangle_strands hgood _ h0 α.state) _ (.rel _ _ ?_)
    (.rel _ _ ?_)
  · exact (StatedTangle.isAdmissibleStep_ofStrands (b := Empty.elim) (r := Empty.elim)
      α.isTangle_strands _ (fun c s hs => slide_eq_self hD hgood hs fun _ _ => rfl)
      fun e => e.elim).isotopyStep
  · exact (isAdmissibleStep_slide (b := Empty.elim) (r := Empty.elim) hD α.isTangle_strands hgood
      _ _ fun τ _ e => e.elim).isotopyStep

omit hf in
/-- Every stated tangle is isotopic to one admissible at some levels above any given ones. -/
theorem exists_isIsotopic_isAdmissible (M : ι → ℝ) (α : StatedTangle F) :
    ∃ (β : StatedTangle F) (r : ι → ℝ),
      α.IsIsotopic β ∧ (∀ e, M e < r e) ∧ IsAdmissible b r β.strands := by
  obtain ⟨S, habove, hg⟩ := exists_isGood (b := b) α.isTangle_strands M
  refine ⟨slideTangle (S.disjoint_region hb) α.isTangle_strands hg (fun _ => 1) one_fraction_mem
    α.state, S.levels, isIsotopic_slideTangle _ α hg _ _, fun e => ?_, ?_⟩
  · have := habove e
    have := (S.slab e).width_pos
    simp only [SlabSystem.levels]
    linarith
  · rw [slideTangle, StatedTangle.strands_ofStrands]
    exact S.isAdmissible_slide hb α.isTangle_strands hg fun _ => rfl

end Canon.Skein
