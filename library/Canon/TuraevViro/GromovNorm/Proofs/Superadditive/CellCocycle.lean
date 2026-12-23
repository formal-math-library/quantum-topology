/-
Bounded cocycles that read only cells on a covering, with a lower bound on fundamental chains.
-/
import Canon.Manifold3.GromovNorm.Proofs.Additivity.LowerBound
import Canon.TuraevViro.GromovNorm.Proofs.Superadditive.Degree

/-!
# Cocycles at cells

A cocycle at the cells of a covering `p : E → M` for `A ⊆ M` is an invariant cocycle of norm one on
the quadruples of points of `E` that depends only on the cells of the points for `p ⁻¹' A`: a point
off this set, or its component in it.  It is zero when two cells are equal, so the cochain it gives
on `M` at the vertices of lifts is a relative cocycle of norm one.  A manifold has a cell cocycle
of value `t` when such a cocycle on its universal covering, for the boundary, has absolute value
at least `t` on the fundamental chains.  Then `t` is at most the simplicial volume.

## Main definitions

* `TuraevViro.Superadditive.IsCellCocycle`, `TuraevViro.Superadditive.HasCellCocycle`.

## Main results

* `TuraevViro.Superadditive.HasCellCocycle.le_simplicialVolume`: the bound.
* `TuraevViro.Superadditive.HasCellCocycle.of_homeomorph`: invariance under homeomorphisms.
-/

open Set Topology Function TopManifold SingularSubdivision TupleCochain Finsupp
open Manifold3.Additivity
open Manifold3.CutSides (cell)
open scoped Pointwise

noncomputable section

universe u

namespace TuraevViro.Superadditive

variable {E M N : Type u} [TopologicalSpace E] [TopologicalSpace M] [TopologicalSpace N]

/-- An invariant cocycle of norm one at the cells of the points of a covering for `A`, zero when
two cells are equal. -/
structure IsCellCocycle (p : C(E, M)) (A : Set M) (Φ : (Fin 4 → E) → ℝ) : Prop where
  abs_le : ∀ v, |Φ v| ≤ 1
  coboundary_eq : coboundary E 3 Φ = 0
  invariant : ∀ (g : deckTransformations p) v, Φ (fun i => g • v i) = Φ v
  congr : ∀ v u, (∀ i, cell (p ⁻¹' A) (v i) = cell (p ⁻¹' A) (u i)) → Φ v = Φ u
  degenerate : ∀ v i j, i ≠ j → cell (p ⁻¹' A) (v i) = cell (p ⁻¹' A) (v j) → Φ v = 0

variable {p : C(E, M)} {A : Set M} {Φ : (Fin 4 → E) → ℝ}

/-- The negative of a cell cocycle is one. -/
theorem IsCellCocycle.neg (h : IsCellCocycle p A Φ) : IsCellCocycle p A (-Φ) where
  abs_le v := by rw [Pi.neg_apply, abs_neg]; exact h.abs_le v
  coboundary_eq := by rw [map_neg, h.coboundary_eq, neg_zero]
  invariant g v := congrArg Neg.neg (h.invariant g v)
  congr v u hvu := congrArg Neg.neg (h.congr v u hvu)
  degenerate v i j hne hvv := by rw [Pi.neg_apply, h.degenerate v i j hne hvv, neg_zero]

/-- The zero cocycle. -/
theorem IsCellCocycle.zero : IsCellCocycle p A 0 where
  abs_le _ := by simp
  coboundary_eq := map_zero _
  invariant _ _ := rfl
  congr _ _ _ := rfl
  degenerate _ _ _ _ _ := rfl

/-- Every simplex of the base of a surjective covering lifts. -/
theorem exists_comp_eq (hp : IsCoveringMap p) (hs : Surjective p) {k : ℕ} (σ : C(Splx k, M)) :
    ∃ τ : C(Splx k, E), p.comp τ = σ := by
  obtain ⟨e, he⟩ := hs (σ (stdSimplex.vertex 0))
  obtain ⟨τ, -, hτ⟩ := hp.exists_lift_simplex σ (stdSimplex.vertex 0) he
  exact ⟨τ, ContinuousMap.ext hτ⟩

/-- A connected set over a closed set and one further point lies in one cell. -/
theorem cell_eq_of_image_subset_insert [T1Space M] (hp : IsCoveringMap p) (hA : IsClosed A)
    {a : M} {K : Set E} (hK : IsPreconnected K) (hKA : ∀ e ∈ K, p e ∈ insert a A) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) : cell (p ⁻¹' A) x = cell (p ⁻¹' A) y := by
  by_cases ha : a ∈ A
  · rw [insert_eq_of_mem ha] at hKA
    exact Manifold3.CutSides.cell_eq_of_isPreconnected hK hKA hx hy
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 (hK.image p p.continuous.continuousOn)
    {a} A isClosed_singleton hA (by rintro _ ⟨e, he, rfl⟩; exact insert_eq a A ▸ hKA e he)
    (by rw [singleton_inter_eq_empty.2 ha, inter_empty]) with h | h
  · have : DiscreteTopology ↥(p ⁻¹' {a}) := (hp a).1
    have hsub : K ⊆ p ⁻¹' {a} := fun e he => h ⟨e, he, rfl⟩
    have hK' : IsPreconnected (Subtype.val ⁻¹' K : Set ↥(p ⁻¹' {a})) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image,
        image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
      exact hK
    exact congrArg (cell (p ⁻¹' A)) (congrArg Subtype.val
      (hK'.subsingleton (x := ⟨x, hsub hx⟩) hx (y := ⟨y, hsub hy⟩) hy))
  · exact Manifold3.CutSides.cell_eq_of_isPreconnected hK (fun e he => h ⟨e, he, rfl⟩) hx hy

namespace IsCellCocycle

variable (h : IsCellCocycle p A Φ) (hp : IsCoveringMap p) (hs : Surjective p)
  {F : C(Splx 3, M) → ℝ} (hF : ∀ τ, F (p.comp τ) = Φ (vertexTuple τ))
include h hp hs hF

/-- The cochain at the vertices of lifts has norm one. -/
theorem abs_cochain_le (σ : C(Splx 3, M)) : |F σ| ≤ 1 := by
  obtain ⟨τ, rfl⟩ := exists_comp_eq hp hs σ
  rw [hF]
  exact h.abs_le _

/-- The cochain at the vertices of lifts is a cocycle. -/
theorem cobdry_cochain (σ : C(Splx 4, M)) : cobdry M 3 F σ = 0 := by
  obtain ⟨τ, rfl⟩ := exists_comp_eq hp hs σ
  refine Eq.trans ?_ (congrFun h.coboundary_eq (vertexTuple τ))
  rw [coboundary_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ContinuousMap.comp_assoc, hF, vertexTuple_comp_face]

/-- The cochain at the vertices of lifts is zero on the simplices in `A` and one further
point. -/
theorem cochain_eq_zero [T1Space M] (hA : IsClosed A) {a : M} {σ : C(Splx 3, M)}
    (hσ : range σ ⊆ insert a A) : F σ = 0 := by
  obtain ⟨τ, rfl⟩ := exists_comp_eq hp hs σ
  rw [hF]
  have : PreconnectedSpace (Splx 3) := by
    exact Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 4)).isPreconnected
  refine h.degenerate _ 0 1 (by decide) ?_
  exact cell_eq_of_image_subset_insert hp hA (isPreconnected_range τ.continuous)
    (by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩) (mem_range_self _) (mem_range_self _)

/-- The cochain at the vertices of lifts is zero on the simplices in `A`. -/
theorem cochain_eq_zero_of_subset [T1Space M] (hA : IsClosed A) {σ : C(Splx 3, M)}
    (hσ : range σ ⊆ A) : F σ = 0 :=
  cochain_eq_zero h hp hs hF hA (a := σ (stdSimplex.vertex 0)) (hσ.trans (subset_insert _ _))

end IsCellCocycle

/-- A cocycle at cells on the universal covering, for the boundary, has absolute value at least
`t` on the fundamental chains. -/
def HasCellCocycle (M : Type u) [TopologicalSpace M] (t : ℝ) : Prop :=
  ∃ (E : Type u) (_ : TopologicalSpace E) (p : C(E, M)) (Φ : (Fin 4 → E) → ℝ)
    (F : C(Splx 3, M) → ℝ), IsCoveringMap p ∧ Surjective p ∧ SimplyConnectedSpace E ∧
    LocallyPathConnectedSpace E ∧ IsCellCocycle p (manifoldBoundary (2 + 1) M) Φ ∧
    (∀ τ, F (p.comp τ) = Φ (vertexTuple τ)) ∧
    ∀ (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ) (z : SChain M (2 + 1)),
      (∀ τ ∈ (sbdry M 2 z).support, range τ ⊆ manifoldBoundary (2 + 1) M) →
      IsRelativeFundamentalClass μ (relativeClass (manifoldBoundary (2 + 1) M) z) →
      t ≤ |linearCombination ℤ F z|

variable [CompactSpace M] [ConnectedSpace M] {t : ℝ}

/-- **The value is at most the simplicial volume.** -/
theorem HasCellCocycle.le_simplicialVolume (h : HasCellCocycle M t)
    (hM : IsTopologicalManifold (2 + 1) M)
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ) : t ≤ simplicialVolume μ := by
  obtain ⟨E, _, p, Φ, F, hp, hs, _, _, hΦ, hF, ht⟩ := h
  have := hM.t2Space
  have hAc : IsClosed (manifoldBoundary (2 + 1) M) :=
    isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x
  obtain ⟨z, hz, hμ⟩ := exists_fundamental_chain hM μ
  have hb : ∀ {Φ' : (Fin 4 → E) → ℝ} {F' : C(Splx 3, M) → ℝ},
      IsCellCocycle p (manifoldBoundary (2 + 1) M) Φ' →
      (∀ τ, F' (p.comp τ) = Φ' (vertexTuple τ)) →
      linearCombination ℤ F' z ≤ simplicialVolume μ := fun h' hF' =>
    linearCombination_le_simplicialVolume hM hz hμ (h'.cobdry_cochain hp hs hF')
      (h'.abs_cochain_le hp hs hF') fun σ hσ => h'.cochain_eq_zero_of_subset hp hs hF' hAc hσ
  refine (ht μ z hz hμ).trans (abs_le'.2 ⟨hb hΦ hF, ?_⟩)
  refine le_of_eq_of_le ?_ (hb hΦ.neg (F' := fun σ => -F σ) fun τ => congrArg Neg.neg (hF τ))
  simp [linearCombination_apply, Finsupp.sum]

/-- **Invariance under homeomorphisms.** -/
theorem HasCellCocycle.of_homeomorph [T2Space N] (h : HasCellCocycle M t)
    (hM : IsTopologicalManifold (2 + 1) M) (e : M ≃ₜ N) : HasCellCocycle N t := by
  obtain ⟨E, _, p, Φ, F, hp, hs, hsc, hlpc, hΦ, hF, ht⟩ := h
  have := hM.t2Space
  let f : C(M, N) := ⟨e, e.continuous⟩
  let f' : C(N, M) := ⟨e.symm, e.symm.continuous⟩
  have hdeck : deckTransformations (f.comp p) = deckTransformations p := by
    ext g
    exact ⟨fun h => funext fun x => e.injective (congrFun h x),
      fun h => funext fun x => congrArg e (congrFun h x)⟩
  have : CompactSpace N := e.compactSpace
  have he : ∀ x, e x ∈ manifoldBoundary (2 + 1) N ↔ x ∈ manifoldBoundary (2 + 1) M := fun x =>
    mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding x
  have hpre : (f.comp p) ⁻¹' manifoldBoundary (2 + 1) N = p ⁻¹' manifoldBoundary (2 + 1) M :=
    Set.ext fun x => he (p x)
  refine ⟨E, inferInstance, f.comp p, Φ, fun σ => F (f'.comp σ), hp.homeomorph_comp e,
    e.surjective.comp hs, hsc, hlpc, ⟨hΦ.abs_le, hΦ.coboundary_eq, fun g v => ?_,
      by rw [hpre]; exact hΦ.congr, by rw [hpre]; exact hΦ.degenerate⟩, fun τ => ?_,
    fun μ z hz hμ => ?_⟩
  · exact hΦ.invariant ⟨g.1, hdeck.le g.2⟩ v
  · refine Eq.trans (congrArg F ?_) (hF τ)
    exact ContinuousMap.ext fun s => e.symm_apply_apply (p (τ s))
  have hz' : ∀ τ ∈ (sbdry M 2 (push f' (2 + 1) z)).support,
      range τ ⊆ manifoldBoundary (2 + 1) M := by
    intro τ hτ
    rw [← push_sbdry] at hτ
    classical
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    rintro _ ⟨s, rfl⟩
    refine (he _).1 ?_
    show e (e.symm (σ s)) ∈ _
    rw [e.apply_symm_apply]
    exact hz σ hσ ⟨s, rfl⟩
  obtain ⟨ν⟩ : Nonempty (ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ) :=
    ⟨(ROrientation.exists_map_eq
      (e.subtype (p := fun x => x ∈ (manifoldBoundary (2 + 1) M)ᶜ)
        (q := fun x => x ∈ (manifoldBoundary (2 + 1) N)ᶜ) fun x => not_congr (he x).symm)
      (Homeomorph.isOpenEmbedding _) μ).choose⟩
  obtain ⟨zM, hzM, hν⟩ := exists_fundamental_chain hM ν
  obtain ⟨G, -, hG, -⟩ := exists_push_off_boundary (n := 2 + 1) hM
  obtain ⟨a⟩ := (inferInstance : Nonempty M)
  have hint : IsOpen (manifoldBoundary (2 + 1) N)ᶜ := by
    refine IsClosed.isOpen_compl (self := ?_)
    rw [← e.isClosed_preimage, show e ⁻¹' manifoldBoundary (2 + 1) N = _ from Set.ext he]
    exact isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x
  refine le_of_le_of_eq (ht ν zM hzM hν)
    (Eq.trans (b := |linearCombination ℤ F (push f' (2 + 1) z)|) ?_ (congrArg abs ?_))
  · exact (abs_linearCombination_push hM f' hz hμ hzM hν hz' hint subset_rfl
      (e.symm.isOpenEmbedding.comp hint.isOpenEmbedding_subtypeVal) (x := e (G (a, 1)))
      (fun h => hG a ((he _).1 h))
      (fun x' h => e.symm.injective h) (hΦ.cobdry_cochain hp hs hF)
      fun σ hσ => hΦ.cochain_eq_zero_of_subset hp hs hF (isClosed_boundary_of_forall_exists_chart
        fun x => hM.exists_halfSpace_chart x) hσ).symm
  · rw [push, lmapDomain_apply, linearCombination_mapDomain]
    rfl

end TuraevViro.Superadditive
