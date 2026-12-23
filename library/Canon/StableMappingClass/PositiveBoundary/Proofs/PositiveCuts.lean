import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.SmoothCuts
import Canon.Lemmas.StableMappingClass.PositiveBoundary.LevelUnion
import Canon.StableMappingClass.PositiveBoundary.Proofs.Superlevel

/-!
# Chains of cuts with positive boundary

A chain of cuts on a long manifold is positive when each cut reaches the later ones.  Along a
continuous family this is an open and closed condition, so the families with positive chains are
unions of components in each degree, both continuous and smooth ones, and the smooth ones model
the continuous ones.

## Main definitions

* `StableMappingClass.PositiveBoundary.IsPositiveCuts`
* `StableMappingClass.PositiveBoundary.positiveCuts D d`,
  `StableMappingClass.PositiveBoundary.positiveSmoothCuts D d`

## Main results

* `StableMappingClass.PositiveBoundary.isClopen_setOf_isPositiveCuts`
* `StableMappingClass.PositiveBoundary.isWeakEquivalence_diag_restrictPositive`
-/

open CategoryTheory Opposite Simplicial Set Filter HigherBord CobordismProgram
  CobordismProgram.Submanifolds CobordismProgram.CutsResolution CobordismProgram.Bisimplicial
open Canon (TopologicalSimplex)
open scoped Topology

noncomputable section

namespace StableMappingClass.PositiveBoundary

variable {r d p : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))} {P : Type}
  [TopologicalSpace P]

/-- The height: the first coordinate. -/
abbrev height (r : ℕ) : EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- A chain of levels is positive on a member when each reaches the later ones. -/
def IsPositiveCuts (a : Fin (p + 1) → ℝ) (μ : Member D) : Prop :=
  ∀ i j, i ≤ j → Reaches (carrier μ) (height r) (a i) (a j)

/-- Selecting cuts keeps a chain positive. -/
theorem IsPositiveCuts.comp {a : Fin (p + 1) → ℝ} {μ : Member D} (h : IsPositiveCuts a μ)
    {p' : ℕ} (g : Fin (p' + 1) →o Fin (p + 1)) : IsPositiveCuts (a ∘ g) μ :=
  fun _ _ hij => h _ _ (g.monotone hij)

/-- A continuous family of long manifolds is proper over the parameter and the height. -/
theorem isProperFamily_of_confined {v : P → Member D} (hv : (confinedClass D d 1).IsMember v) :
    IsProperFamily d (familyGraph v) (height r) where
  isSubmanifold := hv.1.isSubmanifold
  isClosed := isClosed_of_closure_subset fun x hx => hv.1.isClosed x hx trivial
  isProperMap := by
    refine isProperMap_iff_ultrafilter.2 ⟨(continuous_snd.comp continuous_subtype_val).prodMk
      ((height r).continuous.comp (continuous_fst.comp continuous_subtype_val)), ?_⟩
    rintro 𝒰 ⟨s₀, t₀⟩ hlim
    obtain ⟨C, hC⟩ := hv.2 s₀ (|t₀| + 1)
    let B : Set (EuclideanSpace ℝ (Fin (r + 1))) :=
      {e | ∀ i, |e i| ≤ max (|t₀| + 1) C}
    have hB : IsCompact B := by
      have h : B = (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm ''
          univ.pi (fun _ => Icc (-max (|t₀| + 1) C) (max (|t₀| + 1) C)) := by
        ext e
        refine ⟨fun he => ⟨EuclideanSpace.equiv (Fin (r + 1)) ℝ e, fun i _ => abs_le.1 (he i),
          (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm_apply_apply e⟩, ?_⟩
        rintro ⟨f, hf, rfl⟩ i
        exact abs_le.2 (hf i trivial)
      rw [h]
      exact (isCompact_univ_pi fun _ => isCompact_Icc).image (ContinuousLinearEquiv.continuous _)
    have hev : ∀ᶠ q : familyGraph v in 𝒰, q.1.1 ∈ B := by
      have h₁ : ∀ᶠ z : P × ℝ in 𝓝 (s₀, t₀), (∀ e ∈ carrier (v z.1), InWindow 1 (|t₀| + 1) e →
          ∀ i : Fin (r + 1), 1 ≤ (i : ℕ) → |e i| ≤ C) ∧ |z.2| < |t₀| + 1 :=
        ((continuous_fst.continuousAt (x := (s₀, t₀))).eventually hC).and
          ((continuous_snd.abs.continuousAt (x := (s₀, t₀))).eventually
            (gt_mem_nhds (lt_add_one _)))
      refine (hlim.eventually h₁).mono fun q hq i => ?_
      have hw : InWindow 1 (|t₀| + 1) q.1.1 := fun j hj => by
        obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 hj)
        exact hq.2.le
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
      · exact (hw i (hi ▸ one_pos)).trans (le_max_left _ _)
      · exact (hq.1 q.1.1 q.2 hw i hi).trans (le_max_right _ _)
    obtain ⟨e₀, -, he₀⟩ :=
      hB.ultrafilter_le_nhds (𝒰.map fun q : familyGraph v => q.1.1) (le_principal_iff.2 hev)
    have hto : Tendsto (Subtype.val : familyGraph v → _) 𝒰 (𝓝 (e₀, s₀)) :=
      (show Tendsto (fun q : familyGraph v => q.1.1) 𝒰 (𝓝 e₀) from he₀).prodMk_nhds
        (hlim.fst_nhds)
    have hmem : (e₀, s₀) ∈ familyGraph v :=
      hv.1.isClosed _ (mem_closure_of_tendsto hto (Eventually.of_forall fun q => q.2)) trivial
    refine ⟨⟨(e₀, s₀), hmem⟩, Prod.ext rfl (tendsto_nhds_unique
      (((height r).continuous.tendsto e₀).comp he₀) hlim.snd_nhds), ?_⟩
    exact tendsto_subtype_rng.2 hto

/-- **Positivity is open and closed** along families with regular cuts. -/
theorem isClopen_setOf_isPositiveCuts {v : P → (Fin (p + 1) → ℝ) × Member D}
    (hv : (cutsClass (confinedClass D d 1) HasRegularLevel p).IsMember v) :
    IsClopen {s | IsPositiveCuts (v s).1 (v s).2} := by
  simp only [IsPositiveCuts, ofPred_forall]
  refine isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
    isClopen_iInter_of_finite fun hij => ?_
  obtain ⟨hcont, -, hcuts, hfam⟩ := hv
  have h := isProperFamily_of_confined hfam
  have hreg : ∀ s k, IsRegularHeight (familyGraph fun s => (v s).2) (height r) s ((v s).1 k) :=
    fun s k => (hasRegularLevel_iff (fun s => (v s).2) s _).1 ((hcuts s).2 k)
  have hc : Continuous fun s => (s, (v s).1 i, (v s).1 j) :=
    continuous_id.prodMk (((continuous_apply i).comp hcont).prodMk
      ((continuous_apply j).comp hcont))
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun s hs => ?_),
    isOpen_iff_eventually.2 fun s hs => ?_⟩
  · exact (hc.continuousAt (x := s)).eventually (h.eventually_not_reaches (hreg s i) hs)
  · exact (hc.continuousAt (x := s)).eventually
      (h.eventually_reaches (hreg s i) (hreg s j) ((hcuts s).1 hij) hs)

/-- Along a connected family positivity is constant. -/
theorem isPositiveCuts_iff [PreconnectedSpace P] {v : P → (Fin (p + 1) → ℝ) × Member D}
    (hv : (cutsClass (confinedClass D d 1) HasRegularLevel p).IsMember v) (s t : P) :
    IsPositiveCuts (v s).1 (v s).2 ↔ IsPositiveCuts (v t).1 (v t).2 := by
  rcases isClopen_iff.1 (isClopen_setOf_isPositiveCuts hv) with e | e
  · exact iff_of_false (fun hs => (e.subset hs).elim) fun ht => (e.subset ht).elim
  · exact iff_of_true (e.superset trivial) (e.superset trivial)

/-- The continuous families with positive chains of cuts. -/
def positiveCuts (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d : ℕ) :
    LevelSub (cutsSpaces (confinedClass D d 1) HasRegularLevel) where
  obj _ :=
    { obj := fun _ => {v | ∀ s, IsPositiveCuts (v.1 s).1 (v.1 s).2}
      map := fun _ _ hv _ => hv _ }
  map_le g _ _ hv s := (hv s).comp g.unop.toOrderHom

/-- The smooth families with positive chains of cuts. -/
def positiveSmoothCuts (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d : ℕ) :
    LevelSub (smoothCuts D d) :=
  (positiveCuts D d).preimage (restrictCuts D d)

/-- In each degree the positive families are unions of components. -/
theorem isComponentUnion_positiveCuts (Q : SimplexCategoryᵒᵖ) :
    IsComponentUnion ((positiveCuts D d).obj Q) := fun _ _ σ hσ s =>
  (isPositiveCuts_iff σ.2 s _).2 (hσ (stdSimplex.vertex 0))

/-- **Smooth families with positive chains model the continuous ones.** -/
theorem isWeakEquivalence_diag_restrictPositive :
    HigherCat.IsWeakEquivalence (diag.map ((positiveCuts D d).restrict (restrictCuts D d))) :=
  (positiveCuts D d).isWeakEquivalence_diag_restrict isComponentUnion_positiveCuts _ fun Q =>
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_restrictCuts D d Q)

/-- A smooth family is positive on the simplex exactly when it is on the extended simplex. -/
theorem mem_positiveSmoothCuts_iff {Q L : SimplexCategoryᵒᵖ}
    (σ : ((smoothCuts D d).obj Q).obj L) :
    σ ∈ ((positiveSmoothCuts D d).obj Q).obj L ↔ ∀ s, IsPositiveCuts (σ.1 s).1 (σ.1 s).2 := by
  have : PreconnectedSpace (ExtSimplex L.unop.len) :=
    (ExtSimplex.chart _).symm.surjective.denseRange.preconnectedSpace
      (ExtSimplex.chart _).symm.continuous
  exact ⟨fun h s => (isPositiveCuts_iff σ.2.1 s _).2 (h (stdSimplex.vertex 0)),
    fun h _ => h _⟩

end StableMappingClass.PositiveBoundary
