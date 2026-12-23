import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.AdmissibleStep
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SlabExists
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Steps between slid tangles

Families of slid tangles give steps of isotopy: changing the fractions, following a family of
tangles good for the slabs, and renumbering. Slabs can be chosen in any far enough range of levels.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} {n m : ℕ}

/-- A system of slabs for bands: one slab at a level of each band. -/
structure SlabSystem (b : ι → LevelBand F) where
  /-- The slab of each band. -/
  slab : ι → Slab F
  band_eq : ∀ e, (slab e).band = b e

variable {b : ι → LevelBand F}

namespace SlabSystem

/-- The levels of a system. -/
def levels (S : SlabSystem b) (e : ι) : ℝ := (S.slab e).centre

/-- The system keeps above the levels `M`. -/
def Above (S : SlabSystem b) (M : ι → ℝ) : Prop :=
  ∀ e, M e < (S.slab e).centre - (S.slab e).width

variable (hb : Pairwise (Disjoint on fun e => (b e).range))
include hb

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The slabs of a system are disjoint. -/
lemma disjoint_region (S : SlabSystem b) :
    Pairwise (Disjoint on fun e => (S.slab e).region) := fun e f h =>
  Disjoint.mono (((S.slab e).band.strip_subset_range _ _).trans (by rw [S.band_eq e]))
    (((S.slab f).band.strip_subset_range _ _).trans (by rw [S.band_eq f])) (hb h)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A line of levels below a system avoids its slabs. -/
lemma disjoint_line (S : SlabSystem b) {M : ι → ℝ} (hS : S.Above M) (e f : ι) :
    Disjoint ((b e).strip (M e) (M e)) (S.slab f).region := by
  rw [Slab.region, S.band_eq f]
  by_cases h : e = f
  · subst h
    refine disjoint_left.2 fun x hx hx' => ?_
    have h₁ := ((b e).mem_strip.1 hx).2.2
    have h₂ := ((b e).mem_strip.1 hx').2.1
    linarith [hS e]
  · exact Disjoint.mono ((b e).strip_subset_range _ _) ((b f).strip_subset_range _ _) (hb h)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Two systems, one above the other, have disjoint slabs together. -/
lemma disjoint_union (S S' : SlabSystem b)
    (h : S'.Above fun e => (S.slab e).centre + (S.slab e).width) :
    Pairwise (Disjoint on fun k => (Sum.elim S.slab S'.slab k).region) := by
  have key : ∀ e f, Disjoint (S.slab e).region (S'.slab f).region := by
    intro e f
    rw [Slab.region, Slab.region, S.band_eq e, S'.band_eq f]
    by_cases hef : e = f
    · subst hef
      refine disjoint_left.2 fun x hx hx' => ?_
      have h₁ := ((b e).mem_strip.1 hx).2.2
      have h₂ := ((b e).mem_strip.1 hx').2.1
      linarith [h e]
    · exact Disjoint.mono ((b e).strip_subset_range _ _) ((b f).strip_subset_range _ _) (hb hef)
  rintro (e | e) (f | f) hne
  · exact S.disjoint_region hb fun h => hne (congrArg Sum.inl h)
  · exact key e f
  · exact (key f e).symm
  · exact S'.disjoint_region hb fun h => hne (congrArg Sum.inr h)

omit hb in
/-- For a member of a family there is a system above any levels that is good for it and all
members nearby. -/
lemma exists_above [Finite ι] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    (hU : IsOpen U) {G : Fin n ⊕ Fin m → X × ℝ → FramedPoint F}
    (hG : ∀ c, ContMDiffOn 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞ (G c) (U ×ˢ times c))
    (hT : ∀ x ∈ U, IsTangle fun c u => G c (x, u)) {x₀ : X} (h0 : x₀ ∈ U) (M : ι → ℝ) :
    ∃ S : SlabSystem b, S.Above M ∧ ∀ᶠ x in 𝓝 x₀, ∀ e, (S.slab e).IsGood fun c u => G c (x, u) := by
  choose r hr hrt using fun e => exists_isTransverseAt (hT x₀ h0) (b e)
    (isOpen_Ioi (a := M e + 1)) nonempty_Ioi
  choose D hband hcentre hwidth hgood using fun e =>
    exists_slab hU hG hT h0 (hrt e) (ε := 1 / 2) (by norm_num)
  exact ⟨⟨D, hband⟩, fun e => by linarith [hcentre e, hwidth e, mem_Ioi.1 (hr e)],
    eventually_all.2 hgood⟩

end SlabSystem

variable {κ : Type*} [Finite κ] {D : κ → Slab F}
  (hD : Pairwise (Disjoint on fun k => (D k).region)) {γ : Strands F n m}

/-- The stated tangle of slid strands. -/
def slideTangle (hT : IsTangle γ) (hgood : ∀ k, (D k).IsGood γ) (l : κ → ℝ)
    (hl : ∀ k, l k ∈ Icc (0 : ℝ) 1) (σ : Fin m × Bool → ℤˣ) : StatedTangle F :=
  StatedTangle.ofStrands (slideStrands D l γ) (isTangle_slide hD hT hgood hl) σ

variable {r : ι → ℝ} {σ : Fin m × Bool → ℤˣ}

/-- The strands of a slid tangle. -/
lemma strands_slideTangle (hT : IsTangle γ) (hgood : ∀ k, (D k).IsGood γ) (l : κ → ℝ)
    (hl : ∀ k, l k ∈ Icc (0 : ℝ) 1) (c : Fin n ⊕ Fin m) :
    (slideTangle hD hT hgood l hl σ).strands c = slideStrand D l (γ c) := by
  cases c <;> rfl

/-- Changing the fractions from `l` to `l'` is a step, admissible at levels where all fractions
between them give admissible strands. -/
theorem isAdmissibleStep_slide (hT : IsTangle γ) (hgood : ∀ k, (D k).IsGood γ) {l l' : κ → ℝ}
    (hl : ∀ k, l k ∈ Icc (0 : ℝ) 1) (hl' : ∀ k, l' k ∈ Icc (0 : ℝ) 1)
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, IsAdmissible b r (slideStrands D ((1 - τ) • l + τ • l') γ)) :
    StatedTangle.IsAdmissibleStep b r (slideTangle hD hT hgood l hl σ)
      (slideTangle hD hT hgood l' hl' σ) := by
  set τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ x, τ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  set L : ℝ → κ → ℝ := fun x => (1 - τ x) • l + τ x • l'
  have hL : ∀ x k, L x k ∈ Icc (0 : ℝ) 1 := fun x k =>
    convex_Icc 0 1 (hl k) (hl' k) (by linarith [(hτ x).2]) (hτ x).1 (by ring)
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ => false,
    fun c q => slideStrands D (L q.1) γ c q.2, fun c => ?_, fun x => ?_, fun x => ?_,
    fun c s _ => ?_,
    fun c s _ => ?_, fun i e => congrArg (fun b => σ (i, b)) (Bool.false_xor e)⟩
  · have hLs : ∀ k, ContDiffOn ℝ ∞ (fun x => L x k) univ := fun k => by
      have hst : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
      simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ((contDiff_const.sub hst).mul contDiff_const).add (hst.mul contDiff_const) |>.contDiffOn
    exact contMDiffOn_slide hD isOpen_univ (G := fun c (q : ℝ × ℝ) => γ c q.2)
      hT.contMDiffOn_family (fun _ _ => hT) (fun _ _ => hgood) (L := L) hLs c
  · dsimp only
    exact isTangle_slide (l := L x) hD hT hgood (hL x)
  · dsimp only
    exact h (τ x) (hτ x)
  · refine Eq.trans ?_ (congrFun (strands_slideTangle hD hT hgood l hl c) s).symm
    simp [slideStrands, L, τ, Real.smoothTransition.zero]
  · refine Eq.trans (congrFun (strands_slideTangle hD hT hgood l' hl'
      (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin m)) c)) _) ?_
    simp [slideStrands, L, τ, turnTime, Real.smoothTransition.one]
    rfl

/-- Renumbered tangles give slid tangles that differ by an admissible step. -/
theorem isAdmissibleStep_renumber {n' m' : ℕ} {δ : Strands F n' m'} {σ' : Fin m' × Bool → ℤˣ}
    {a : Fin n ≃ Fin n'} {a' : Fin m ≃ Fin m'} {t : Fin n ⊕ Fin m → Bool}
    (hT : IsTangle γ) (hT' : IsTangle δ) (h : IsRenumbering a a' t γ δ)
    (hσ : ∀ i e, σ' (a' i, xor (t (.inr i)) e) = σ (i, e)) (hgood : ∀ k, (D k).IsGood γ)
    (hgood' : ∀ k, (D k).IsGood δ) {l : κ → ℝ} (hl : ∀ k, l k ∈ Icc (0 : ℝ) 1)
    (hadm : IsAdmissible b r (slideStrands D l γ)) :
    StatedTangle.IsAdmissibleStep b r (slideTangle hD hT hgood l hl σ)
      (slideTangle hD hT' hgood' l hl σ') := by
  refine StatedTangle.isAdmissibleStep_of_isRenumbering (a := a) (a' := a') (t := t)
    (fun c s hs => ?_) hσ (by rwa [slideTangle, StatedTangle.strands_ofStrands])
  exact (congrFun (strands_slideTangle hD hT' hgood' l hl _) _).trans
    ((h.slide hT hD hgood l c s hs).trans
      (congrFun (strands_slideTangle hD hT hgood l hl c) s).symm)

/-- The members of a family near one of them, slid, differ by admissible steps. -/
theorem isAdmissibleStep_family {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    (hconv : Convex ℝ U) {G : Fin n ⊕ Fin m → X × ℝ → FramedPoint F}
    (hG : ∀ c, ContMDiffOn 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞ (G c) (U ×ˢ times c))
    (hT : ∀ x ∈ U, IsTangle fun c u => G c (x, u))
    (hgood : ∀ x ∈ U, ∀ k, (D k).IsGood fun c u => G c (x, u)) {l : κ → ℝ}
    (hl : ∀ k, l k ∈ Icc (0 : ℝ) 1)
    (hadm : ∀ x ∈ U, IsAdmissible b r (slideStrands D l fun c u => G c (x, u))) {x y : X}
    (hx : x ∈ U) (hy : y ∈ U) :
    StatedTangle.IsAdmissibleStep b r (slideTangle hD (hT x hx) (hgood x hx) l hl σ)
      (slideTangle hD (hT y hy) (hgood y hy) l hl σ) := by
  set p : ℝ → X := fun u => (1 - Real.smoothTransition u) • x + Real.smoothTransition u • y
  have hp : ∀ u, p u ∈ U := fun u => hconv hx hy
    (by linarith [Real.smoothTransition.le_one u]) (Real.smoothTransition.nonneg u) (by ring)
  have hps : ContDiff ℝ ∞ p := ((contDiff_const.sub Real.smoothTransition.contDiff).smul
    contDiff_const).add (Real.smoothTransition.contDiff.smul contDiff_const)
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ => false,
    fun c q => slideStrands D l (fun c u => G c (p q.1, u)) c q.2, fun c => ?_,
    fun u => ?_, fun u => ?_,
    fun c s _ => ?_, fun c s _ => ?_, fun i e => congrArg (fun b => σ (i, b)) (Bool.false_xor e)⟩
  · exact contMDiffOn_slide hD isOpen_univ (G := fun c (q : ℝ × ℝ) => G c (p q.1, q.2))
      (fun c => (hG c).comp ((hps.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
        fun q hq => ⟨hp q.1, hq.2⟩)
      (fun u _ => hT _ (hp u)) (fun u _ => hgood _ (hp u)) (L := fun _ => l)
      (fun _ => contDiffOn_const) c
  · dsimp only
    exact isTangle_slide hD (hT (p u) (hp u)) (hgood (p u) (hp u)) hl
  · dsimp only
    exact hadm (p u) (hp u)
  · refine Eq.trans ?_ (congrFun (strands_slideTangle hD (hT x hx) (hgood x hx) l hl c) s).symm
    simp [slideStrands, p, Real.smoothTransition.zero]
  · refine Eq.trans (congrFun (strands_slideTangle hD (hT y hy) (hgood y hy) l hl
      (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin m)) c)) _) ?_
    simp [slideStrands, p, turnTime, Real.smoothTransition.one]
    rfl

end Canon.Skein
