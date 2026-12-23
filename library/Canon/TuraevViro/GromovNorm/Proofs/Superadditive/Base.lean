/-
Cell cocycles of the summands.
-/
import Canon.Manifold3.GromovNorm.Proofs.Additivity.RelativeVolume
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Irreducible
import Canon.TuraevViro.GromovNorm.Proofs.Superadditive.CellCocycle

/-!
# Cell cocycles of the summands

The zero cocycle has every value at most zero.  An irreducible manifold bounded by tori with an
infinite fundamental group has cell cocycles of every value below its simplicial volume, by
duality and straightening.

## Main results

* `TuraevViro.Superadditive.hasCellCocycle_of_nonpos`: the zero cocycle.
* `TuraevViro.Superadditive.hasCellCocycle_of_isIrreducible`: irreducible manifolds.
-/

open Set Topology Function TopManifold SingularSubdivision Finsupp
open Manifold3.Additivity
open scoped Manifold ContDiff

noncomputable section

namespace TuraevViro.Superadditive

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] {t : ℝ}

/-- **The zero cocycle.** -/
theorem hasCellCocycle_of_nonpos (hM : IsTopologicalManifold (2 + 1) M) (ht : t ≤ 0) :
    HasCellCocycle M t := by
  have := hM.t2Space
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace hM
  let _ := cs
  have : IsManifold (𝓡∂ 3) ∞ M := hcs
  obtain ⟨E, _, p, hp, hs, hsc, hlpc, -, -⟩ := exists_universalCover (M := M)
  exact ⟨E, inferInstance, ⟨p, hp.continuous⟩, 0, fun _ => 0, hp, hs, hsc, hlpc,
    IsCellCocycle.zero, fun _ => rfl, fun _ _ _ _ => ht.trans (abs_nonneg _)⟩

/-- **Irreducible manifolds with infinite fundamental group.** -/
theorem hasCellCocycle_of_isIrreducible (h : Assembly.IsToralManifold M)
    (hirr : Manifold3.IsIrreducible M) (x : M) (hinf : Infinite (FundamentalGroup M x))
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ) (ht : t < simplicialVolume μ) :
    HasCellCocycle M t := by
  by_cases ht0 : t ≤ 0
  · exact hasCellCocycle_of_nonpos h.manifold ht0
  have := h.t2Space
  have := h.manifold.1
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace h.manifold
  let _ := cs
  have : IsManifold (𝓡∂ 3) ∞ M := hcs
  have : IsManifold (𝓡∂ 3) 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨E, _, p, hp, hsc, hlpc, -⟩ := exists_normCover
    (Assembly.isOrientableB_of_rOrientation μ) hirr h.tori (S := (∅ : Set M))
    (fun y hy => hy.elim) x hinf
  have hlt : ENNReal.ofReal t < smallBoundaryVolume μ := by
    rw [smallBoundaryVolume_eq_ofReal_simplicialVolume h.manifold h.tori hp μ]
    exact (ENNReal.ofReal_lt_ofReal_iff ((not_le.1 ht0).trans ht)).2 ht
  obtain ⟨z, hz, hμ⟩ := exists_fundamental_chain (n := 2) h.manifold μ
  obtain ⟨f, hf1, hf, hdual⟩ := exists_cocycle_of_lt h.manifold hz hμ
    (Manifold3.SmallBoundary.smallBoundaryVolume_ne_top h.manifold h.tori μ) hlt
  have hAc : IsClosed (manifoldBoundary (2 + 1) M) :=
    isClosed_boundary_of_forall_exists_chart fun y => h.manifold.exists_halfSpace_chart y
  have hs : Surjective p := fun y => by
    obtain ⟨τ, hτ⟩ := hp.exists_lift (ContinuousMap.const (Splx 0) y)
    exact ⟨_, DFunLike.congr_fun hτ (stdSimplex.vertex 0)⟩
  have : Nonempty E := ⟨(hs x).choose⟩
  obtain ⟨c, hc⟩ : ∃ c : (∅ : Set M) × ℝ → M, IsOpenEmbedding c :=
    ⟨fun q => q.1.2.elim, IsOpenEmbedding.of_isEmpty _⟩
  have hempty : c '' {q | q.2 ∈ Icc (-1 : ℝ) 1} = ∅ :=
    image_eq_empty.2 (eq_empty_iff_forall_notMem.2 fun q => q.1.2.elim)
  obtain ⟨Φ, hΦ1, hΦ, hΦinv, hΦcongr, hΦdeg, b, hb, hfb⟩ := exists_cell_cocycle hp hc
    (fun s => s.2.elim) (by rw [hempty]; exact isClosed_empty) rfl
    (by rw [range_eq_empty c]; exact disjoint_empty _) hAc hf hf1
    (D := manifoldBoundary (2 + 1) M) (by rw [hempty, union_empty])
  have hcell : IsCellCocycle p (manifoldBoundary (2 + 1) M) Φ :=
    ⟨hΦ1, hΦ, hΦinv, hΦcongr, hΦdeg⟩
  obtain ⟨F, hF, -⟩ := exists_cochain_vertexTuple hp.isCoveringMap hs Φ hΦinv
  have hF0 : ∀ σ : C(Splx 3, M), range σ ⊆ manifoldBoundary (2 + 1) M → F σ = 0 := fun σ hσ =>
    hcell.cochain_eq_zero_of_subset hp.isCoveringMap hs hF hAc hσ
  have hle : t ≤ linearCombination ℤ F z := hdual F b hb (fun σ => by
    obtain ⟨τ, rfl⟩ := hp.exists_lift σ
    rw [hF]
    exact hfb τ) hF0
  refine ⟨E, inferInstance, p, Φ, F, hp.isCoveringMap, hs, hsc, hlpc, hcell, hF,
    fun μ' z' hz' hμ' => hle.trans ((le_abs_self _).trans (le_of_eq ?_))⟩
  exact abs_linearCombination_eq h.manifold hz hμ hz' hμ'
    (hcell.cobdry_cochain hp.isCoveringMap hs hF) hF0

end TuraevViro.Superadditive
