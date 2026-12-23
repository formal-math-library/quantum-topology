/-
Values of lifted curve systems in a surface times the circle at one level.
-/
import Canon.CyclicExpansion.Proofs.Existence.Assembly
import Canon.CyclicExpansion.Proofs.Existence.RuleAssembly

/-!
# Values of lifts of curve systems

At a level `r ≥ 3` the functional of `X × S¹` takes on a lift of a curve system one constant times
the coloured sum of the graph of its regions, each region with its Euler characteristic, and on
the empty link the same constant times the sum of the powers `2 - 2g` of the quantum dimensions.

## Main results

* `ConjectureProofs.SymplecticVolume.exists_liftValues`: the values.
-/

noncomputable section

open Set Filter Topology Canon
open scoped Manifold ContDiff

namespace ConjectureProofs.SymplecticVolume

/-- A constant, other than zero, gives the values of all lifts of curve systems and of the empty
link at the level `r`. -/
theorem exists_liftValues {X : ClosedOrientedManifold 2} [ConnectedSpace X.carrier]
    {g : ℕ} (hX : IsSurfaceOfType g 0 X.carrier)
    {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    (e : (X.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : IsOrientationPreserving (X.orientation.prod TQFT.circleOrientation) N.orientation e)
    {r : ℕ} (hr : 3 ≤ r) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    (Φ : SkeinModule N.orientation ℂ A →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue (2 * r) A K v →
      v = Φ (SkeinModule.mk N.orientation ℂ A K)) :
    ∃ K : ℂ, K ≠ 0 ∧
      Φ (SkeinModule.mk N.orientation ℂ A (FramedLink.emptyLink _ _)) =
        K * ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), quantumDim A s ^ (2 - 2 * (g : ℤ)) ∧
      ∀ (C : CurveSystem X.carrier) [Fintype C.regions]
        (l rt : Fin C.numCurves → C.regions),
        (∀ σ, C.IsColouring σ → ∀ i, ∀ x ∈ (l i : Set X.carrier), ∀ y ∈ (rt i : Set X.carrier),
          C.IsSideColours X.orientation σ i (σ x) (σ y) ∧ |σ x - σ y| = 1) →
        (∀ σ : X.carrier → ℤ,
          (∀ x ∉ C.support, ∀ y ∈ connectedComponentIn C.supportᶜ x, σ y = σ x) →
          (∀ i, ∀ x ∈ (l i : Set X.carrier), ∀ y ∈ (rt i : Set X.carrier), |σ x - σ y| = 1) →
          C.IsColouring σ) →
        ∀ (n : Set X.carrier → ℤ), (∀ V ∈ C.regions, HasEulerChar V (n V)) →
        ∀ (b : Fin C.numCurves → ℤ)
          (L : FramedLink ((𝓡 2).prod (𝓡 1)) (X.carrier × Circle)), C.IsLift b L →
          Φ (SkeinModule.mk N.orientation ℂ A (L.map e.contMDiff e.injective
              fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective)) =
            K * graphSum l rt b (fun V : C.regions => n V) A r := by
  classical
  obtain ⟨val, hrule, hzero, hlift⟩ := exists_colourRule X.orientation N e he hr hA Φ hΦ
  obtain ⟨K, hK⟩ := CurveSystem.exists_hasIndexValue X.orientation hX hr hA hrule
  -- the value of a colouring is a product over the regions
  have hprod : ∀ (C : CurveSystem X.carrier) (n : Set X.carrier → ℤ),
      (∀ V ∈ C.regions, HasEulerChar V (n V)) → ∀ σ ∈ C.colourings r, ∀ col : Set X.carrier → ℤ,
      (∀ x ∉ C.support, col (connectedComponentIn C.supportᶜ x) = σ x) →
      val C σ = K * ∏ᶠ V ∈ C.regions, quantumDim A (col V) ^ n V := by
    intro C n hn σ hσ col hcol
    have hfin := C.finite_regions X.orientation
    have hrange : ∀ y ∉ C.support, σ y ∈ Finset.Icc (1 : ℤ) (r - 1) := fun y hy => by
      obtain ⟨h1, h2⟩ := hσ.2.2 y hy
      exact Finset.mem_Icc.2 ⟨h1, by omega⟩
    have hcolV : ∀ V ∈ C.regions, ∀ y ∈ V, col V = σ y := by
      rintro _ ⟨x, hx, rfl⟩ y hy
      rw [hcol x hx]
      exact hσ.1.eqOn_region (CurveSystem.connectedComponentIn_mem_regions hx)
        (mem_connectedComponentIn hx) hy
    rw [hK C σ hσ.1 hrange _ fun c =>
        CurveSystem.hasEulerChar_levelSet hσ.1 hfin hn c,
      finprod_mem_eq_finite_toFinset_prod _ hfin,
      ← Finset.prod_fiberwise_of_maps_to (g := col) (t := Finset.Icc (1 : ℤ) (r - 1))
        fun V hV => ?_]
    · refine congrArg _ (Finset.prod_congr rfl fun c hc => ?_)
      have hne := CurveSystem.quantumDim_ne_zero_of_mem hr hA hc
      have hfilter : hfin.toFinset.filter (fun V => V ⊆ σ ⁻¹' {c}) =
          hfin.toFinset.filter (fun V => col V = c) := Finset.filter_congr fun V hV => by
        rw [hfin.mem_toFinset] at hV
        obtain ⟨y, hy⟩ := (CurveSystem.isConnected_region hV).1.nonempty
        exact ⟨fun h => (hcolV V hV y hy).trans (h hy),
          fun h z hz => (hcolV V hV z hz).symm.trans h⟩
      rw [hfilter, Finset.prod_congr rfl (g := fun V => quantumDim A c ^ n V)
        fun V hV => by rw [(Finset.mem_filter.1 hV).2]]
      induction hfin.toFinset.filter (fun V => col V = c) using Finset.induction with
      | empty => simp
      | @insert V F hV ih => rw [Finset.sum_insert hV, Finset.prod_insert hV, zpow_add₀ hne, ih]
    · rw [hfin.mem_toFinset] at hV
      obtain ⟨y, hy⟩ := (CurveSystem.isConnected_region hV).1.nonempty
      exact hcolV V hV y hy ▸ hrange y ((CurveSystem.isConnected_region hV).2 hy)
  -- the empty system
  have hempty : Φ (SkeinModule.mk N.orientation ℂ A (FramedLink.emptyLink _ _)) =
      K * ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), quantumDim A s ^ (2 - 2 * (g : ℤ)) := by
    let C₀ : CurveSystem X.carrier := ⟨0, fun i => i.elim0, fun i => i.elim0⟩
    have hsupp : C₀.support = ∅ := iUnion_of_empty _
    have hreg : C₀.regions = {univ} := by
      rw [CurveSystem.regions, hsupp, compl_empty]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, -, rfl⟩
        exact eq_univ_of_univ_subset
          (isPreconnected_univ.subset_connectedComponentIn (mem_univ y) Subset.rfl)
      · rintro _ rfl
        exact ⟨Classical.arbitrary _, mem_univ _, eq_univ_of_univ_subset
          (isPreconnected_univ.subset_connectedComponentIn (mem_univ _) Subset.rfl)⟩
    choose! n hn using fun V (hV : V ∈ C₀.regions) =>
      CurveSystem.exists_hasEulerChar_region X.orientation C₀ hV
    have hn0 : n univ = 2 - 2 * (g : ℤ) := by
      have h := C₀.finsum_regions_eq X.orientation hX fun V hV => (hn V hV).1
      rwa [hreg, finsum_mem_singleton] at h
    rw [← hzero C₀ rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_Icc.1 hs
    rw [hprod C₀ n (fun V hV => (hn V hV).1) _ ⟨⟨fun y _ => Eventually.of_forall fun _ => rfl,
        fun y hy => absurd hy (by rw [hsupp]; exact notMem_empty y)⟩, fun y hy => absurd hy
        (by rw [hsupp]; exact notMem_empty y), fun y _ => ⟨hs'.1, by omega⟩⟩ (fun _ => s)
        fun _ _ => rfl, hreg, finprod_mem_singleton, hn0]
  refine ⟨K, fun h0 => ?_, hempty, fun C _ l rt hsides hcol n hn b L hL => ?_⟩
  · exact TraceClosure.apply_empty_ne_zero e he (p := 2 * r) (by omega)
      (by rw [← mul_assoc]; exact hA) Φ hΦ (by rw [hempty, h0, zero_mul])
  rw [hlift C b L hL
    (fun σ i => σ (CurveSystem.exists_mem_region (l i)).choose)
    (fun σ i => σ (CurveSystem.exists_mem_region (rt i)).choose) fun σ hσ i =>
      (hsides σ hσ.1 i _ (CurveSystem.exists_mem_region _).choose_spec _
        (CurveSystem.exists_mem_region _).choose_spec).1]
  exact CurveSystem.finsum_colourings_eq_graphSum X.orientation C hsides hcol b n
    (hprod C n hn) (fun _ _ => rfl) (fun _ _ => rfl)

end ConjectureProofs.SymplecticVolume
