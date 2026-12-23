/-
Two cell cocycles give one on a manifold that collapses to both.
-/
import Canon.Manifold3.GromovNorm.Proofs.Additivity.CutCycle
import Canon.Manifold3.GromovNorm.Proofs.Additivity.NormCover
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas
import Canon.TuraevViro.GromovNorm.Proofs.Superadditive.CellCocycle

/-!
# The cocycle of a sum

Let `P` be cut along a two-sided surface into two connected pieces and let a map to `A` collapse
the band and the second piece to a point, a map to `B` the band and the first piece, each sending
the boundary to the boundary or the point and simple over one interior point.  Seen from a lift
`W` of the first piece every point of the universal covering has a label that meets `W`, and the
lifted collapse to `A` takes the whole of this part of the label into one cell.  So a cell cocycle
of `A` gives one at the labels of each lift, the sum over the lifts of the two pieces is a cell
cocycle on `P`, and its value on a fundamental chain is the sum of the two values.

Route: Gromov's superadditivity by bounded cocycles on the tree of the lifts of the pieces.

## Main definitions

* `TuraevViro.Superadditive.IsCollapse`: collapses of one part to a point.

## Main results

* `TuraevViro.Superadditive.exists_side_cocycle`: the cocycle seen from one lift.
* `TuraevViro.Superadditive.hasCellCocycle_sum`: the cocycle of the sum.
-/

open Set Topology Function TopManifold SingularSubdivision TupleCochain Finsupp
open Manifold3.Additivity
open Manifold3.CutSides (cell sideLabel)
open scoped Pointwise Manifold ContDiff

noncomputable section

universe u

namespace TuraevViro.Superadditive

variable {E P A B EA : Type u} [TopologicalSpace E] [TopologicalSpace P] [TopologicalSpace A]
  [TopologicalSpace B] [TopologicalSpace EA]

/-- A map that collapses `K` to an interior point `a`, keeps the boundary in the boundary and
`a`, and is an open embedding near an interior point that is alone over its image. -/
structure IsCollapse (f : C(P, A)) (a : A) (K : Set P) : Prop where
  const : ∀ x ∈ K, f x = a
  notMem_boundary : a ∉ manifoldBoundary (2 + 1) A
  boundary : MapsTo f (manifoldBoundary (2 + 1) P) (insert a (manifoldBoundary (2 + 1) A))
  exists_simple_point : ∃ (U : Set P) (x : P), IsOpen U ∧ U ⊆ (manifoldBoundary (2 + 1) P)ᶜ ∧
    IsOpenEmbedding (U.domRestrict f) ∧ x ∈ U ∧ ∀ x', f x' = f x → x' = x

/-- **A cell cocycle with a value of the right sign on the collapsed chain.** -/
theorem exists_cellCocycle_le [T2Space P] [CompactSpace A] [ConnectedSpace A]
    (hA : IsTopologicalManifold (2 + 1) A)
    (hν : Nonempty (ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) A)ᶜ))
    {μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) P)ᶜ} {z : SChain P (2 + 1)}
    (hz : ∀ τ ∈ (sbdry P 2 z).support, range τ ⊆ manifoldBoundary (2 + 1) P)
    (hμ : IsRelativeFundamentalClass μ (relativeClass (manifoldBoundary (2 + 1) P) z))
    {f : C(P, A)} {a : A} {K : Set P} (hf : IsCollapse f a K) {t : ℝ} (h : HasCellCocycle A t) :
    ∃ (EA : Type u) (_ : TopologicalSpace EA) (q : C(EA, A)) (Φ : (Fin 4 → EA) → ℝ)
      (F : C(Splx 3, A) → ℝ), IsCoveringMap q ∧ Surjective q ∧ SimplyConnectedSpace EA ∧
      LocallyPathConnectedSpace EA ∧ IsCellCocycle q (manifoldBoundary (2 + 1) A) Φ ∧
      (∀ τ, F (q.comp τ) = Φ (vertexTuple τ)) ∧
      t ≤ linearCombination ℤ F (push f (2 + 1) z) := by
  classical
  obtain ⟨EA, _, q, Φ, F, hq, hqs, hsc, hlpc, hΦ, hF, ht⟩ := h
  have := hA.t2Space
  obtain ⟨ν⟩ := hν
  obtain ⟨zA, hzA, hνA⟩ := exists_fundamental_chain hA ν
  obtain ⟨U, x, hU, hUP, hfU, hx, hfib⟩ := hf.exists_simple_point
  have hAc : IsClosed (manifoldBoundary (2 + 1) A) :=
    isClosed_boundary_of_forall_exists_chart fun y => hA.exists_halfSpace_chart y
  have hfz : ∀ τ ∈ (sbdry A 2 (push f (2 + 1) z)).support,
      range τ ⊆ manifoldBoundary (2 + 1) A :=
    range_subset_boundary_of_subset_insert hAc hf.notMem_boundary fun τ hτ => by
      rw [← push_sbdry] at hτ
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
      rintro _ ⟨s, rfl⟩
      exact hf.boundary (hz σ hσ ⟨s, rfl⟩)
  have habs : t ≤ |linearCombination ℤ F (push f (2 + 1) z)| :=
    (ht ν zA hzA hνA).trans_eq (abs_linearCombination_push hA f hz hμ hzA hνA hfz hU hUP hfU hx
      hfib (hΦ.cobdry_cochain hq hqs hF)
      fun σ hσ => hΦ.cochain_eq_zero_of_subset hq hqs hF hAc hσ).symm
  by_cases h0 : 0 ≤ linearCombination ℤ F (push f (2 + 1) z)
  · exact ⟨EA, _, q, Φ, F, hq, hqs, hsc, hlpc, hΦ, hF, habs.trans_eq (abs_of_nonneg h0)⟩
  · refine ⟨EA, _, q, -Φ, fun σ => -F σ, hq, hqs, hsc, hlpc, hΦ.neg,
      fun τ => congrArg Neg.neg (hF τ), habs.trans_eq ((abs_of_neg (not_le.1 h0)).trans ?_)⟩
    simp [linearCombination_apply, Finsupp.sum]

/-- **The lifted map** commutes with the deck transformations. -/
theorem exists_equivariant_lift [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [SimplyConnectedSpace EA] [LocallyPathConnectedSpace EA] (p : C(E, P)) {q : C(EA, A)}
    (hq : IsCoveringMap q) (hqs : Surjective q) (f : C(P, A)) :
    ∃ r : C(E, EA), (∀ x, q (r x) = f (p x)) ∧
      ∀ g : deckTransformations p, ∃ h : deckTransformations q, ∀ x, r (g • x) = h • r x := by
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨y₀, hy₀⟩ := hqs (f (p e₀))
  obtain ⟨r, ⟨-, hr⟩, -⟩ := hq.existsUnique_continuousMap_lifts (f.comp p) e₀ y₀ hy₀
  have hr' : ∀ x, q (r x) = f (p x) := congrFun hr
  refine ⟨r, hr', fun g => ?_⟩
  obtain ⟨h, hh, -⟩ := hq.existsUnique_deck (e := r e₀) (e' := r (g • e₀))
    ((hr' _).trans ((congrArg f (deck_apply p g e₀).symm).trans (hr' _).symm))
  exact ⟨h, fun x => congrFun (hq.eq_of_comp_eq (r.continuous.comp (g : E ≃ₜ E).continuous)
    ((h : EA ≃ₜ EA).continuous.comp r.continuous) (funext fun x =>
      (hr' _).trans ((congrArg f (deck_apply p g x)).trans
        ((hr' x).symm.trans (deck_apply q h (r x)).symm))) e₀ hh.symm) x⟩

variable {S N : Set P} {c : S × ℝ → P} (hc : IsOpenEmbedding c) (hc0 : ∀ s : S, c (s, 0) = s)
  (hcl : IsClosed (c '' {q | q.2 ∈ Icc (-1 : ℝ) 1}))
  (hN : N = (c '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
  (hband : Disjoint (manifoldBoundary (2 + 1) P) (range c))

include hc hc0 hcl hN hband in
/-- **The cocycle seen from a lift.**  The pullback of a cell cocycle along a collapse of the band
reads only the labels seen from a lift and agrees with the pullback in the lift. -/
theorem exists_side_cocycle [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [SimplyConnectedSpace EA] [LocallyPathConnectedSpace EA] [T1Space A] {p : C(E, P)}
    (hp : IsCoveringMap p) {q : C(EA, A)} (hq : IsCoveringMap q) (hqs : Surjective q)
    (hAc : IsClosed (manifoldBoundary (2 + 1) A)) {Φ : (Fin 4 → EA) → ℝ}
    (hΦ : IsCellCocycle q (manifoldBoundary (2 + 1) A) Φ) {F : C(Splx 3, A) → ℝ}
    (hF : ∀ τ, F (q.comp τ) = Φ (vertexTuple τ)) {f : C(P, A)} {a : A} {K : Set P}
    (hf : IsCollapse f a K) (hK : c '' {q | q.2 ∈ Icc (-1 : ℝ) 1} ⊆ K) {w : E} (hw : p w ∈ N) :
    ∃ Ψ : (Fin 4 → E) → ℝ, (∀ v, |Ψ v| ≤ 1) ∧ coboundary E 3 Ψ = 0 ∧
      (∀ g : deckTransformations p,
        g • connectedComponentIn (p ⁻¹' N) w = connectedComponentIn (p ⁻¹' N) w →
          ∀ v, Ψ (fun i => g • v i) = Ψ v) ∧
      (∀ v, ¬ Injective (fun i => sideLabel (p ⁻¹' manifoldBoundary (2 + 1) P)
        (connectedComponentIn (p ⁻¹' N) w) (v i)) → Ψ v = 0) ∧
      (∀ v u, (∀ i, sideLabel (p ⁻¹' manifoldBoundary (2 + 1) P)
          (connectedComponentIn (p ⁻¹' N) w) (v i) =
        sideLabel (p ⁻¹' manifoldBoundary (2 + 1) P)
          (connectedComponentIn (p ⁻¹' N) w) (u i)) → Ψ v = Ψ u) ∧
      ∀ τ : C(Splx 3, E), range τ ⊆ connectedComponentIn (p ⁻¹' N) w →
        Ψ (vertexTuple τ) = F (f.comp (p.comp τ)) := by
  classical
  set Z := p ⁻¹' manifoldBoundary (2 + 1) P with hZ
  set W := connectedComponentIn (p ⁻¹' N) w with hW
  obtain ⟨r, hr, hrg⟩ := exists_equivariant_lift p hq hqs f
  obtain ⟨b, hb, hbcl, hbN, hslab, -, hpb⟩ := exists_lift hp hc hc0 hcl hN
  have hZb : Disjoint Z (range b) := disjoint_range_lift hband hpb
  let lab : E → Set E := fun x => sideLabel Z W x
  have hne : ∀ x, (lab x ∩ W).Nonempty := fun x => by
    by_cases hxW : x ∈ W
    · exact ⟨x, Manifold3.CutSides.mem_sideLabel hb hbcl hbN hw Z x, hxW⟩
    · show (sideLabel Z W x ∩ W).Nonempty
      rw [hW, Manifold3.CutSides.sideLabel_eq_closure hb hbcl hbN hw Z hxW
        (subset_closure (mem_connectedComponentIn hxW))]
      exact Manifold3.CutSides.closure_component_inter_nonempty
        (Manifold3.CutSides.isClosed_piece hb hbN w) ⟨w, mem_connectedComponentIn hw⟩ hxW
  let cA : EA → Set EA := cell (q ⁻¹' manifoldBoundary (2 + 1) A)
  have hcell : ∀ x y y', y ∈ lab x ∩ W → y' ∈ lab x ∩ W → cA (r y) = cA (r y') := by
    intro x y y' hy hy'
    have main : ∀ K' : Set E, IsPreconnected K' →
        (∀ e ∈ K', f (p e) ∈ insert a (manifoldBoundary (2 + 1) A)) → y ∈ K' → y' ∈ K' →
        cA (r y) = cA (r y') := fun K' hK' hin h h' =>
      cell_eq_of_image_subset_insert hq hAc (hK'.image r r.continuous.continuousOn)
        (by rintro _ ⟨e, he, rfl⟩; rw [hr]; exact hin e he) ⟨y, h, rfl⟩ ⟨y', h', rfl⟩
    rcases Manifold3.CutSides.sideLabel_cases hb hbcl hbN hZb hw x with
      h | ⟨s, σ, hσ, -, hLW⟩ | ⟨-, h⟩
    · obtain rfl : y = x := h.le hy.1
      obtain rfl : y' = y := h.le hy'.1
      rfl
    · refine main _ (Manifold3.CutSides.isPreconnected_band hb.continuous s
        isPreconnected_singleton) ?_ (hLW.le hy) (hLW.le hy')
      rintro _ ⟨⟨s', t'⟩, ⟨-, ht'⟩, rfl⟩
      refine Or.inl (hf.const _ (hK ?_))
      rw [hpb]
      refine ⟨_, ?_, rfl⟩
      rw [mem_singleton_iff] at ht'
      subst ht'
      rcases hσ with rfl | rfl <;> simp
    · exact main _ isPreconnected_connectedComponentIn
        (fun e he => hf.boundary (connectedComponentIn_subset Z x he)) (h.le hy.1) (h.le hy'.1)
  let pick : Set E → E := fun L => if h : (L ∩ W).Nonempty then h.some else w
  have hpick : ∀ x, pick (lab x) ∈ lab x ∩ W := fun x => by
    simp only [pick, dif_pos (hne x)]
    exact (hne x).some_mem
  let ρ : E → EA := fun x => r (pick (lab x))
  refine ⟨fun v => Φ fun i => ρ (v i), fun v => hΦ.abs_le _, funext fun v => ?_, fun g hg v => ?_,
    fun v hv => ?_, fun v u h => congrArg Φ (funext fun i => congrArg (fun L => r (pick L)) (h i)),
    fun τ hτ => ?_⟩
  · exact (coboundary_comp ρ Φ v).symm.trans (congrFun hΦ.coboundary_eq (ρ ∘ v))
  · obtain ⟨k, hk⟩ := hrg g
    refine (hΦ.congr _ (fun i => k • ρ (v i)) fun i => ?_).trans (hΦ.invariant k _)
    show cA (r (pick (lab (g • v i)))) = cA (k • r (pick (lab (v i))))
    rw [← hk]
    refine hcell (g • v i) _ _ (hpick _) ?_
    have hgL : g • lab (v i) = lab (g • v i) := by
      show g • sideLabel Z W (v i) = sideLabel Z W (g • v i)
      rw [hW, smul_sideLabel hc hc0 hcl hN hp g hw, ← hW, hg]
    refine ⟨hgL ▸ Set.smul_mem_smul_set (hpick _).1, ?_⟩
    exact hg.le (Set.smul_mem_smul_set (hpick _).2)
  · simp only [Injective, not_forall] at hv
    obtain ⟨i, j, hij, hne'⟩ := hv
    exact hΦ.degenerate _ i j hne' (congrArg (fun L => cA (r (pick L))) hij)
  · refine (hΦ.congr _ (vertexTuple (r.comp τ)) fun i => ?_).trans ((hF _).symm.trans ?_)
    · exact hcell _ _ _ (hpick _)
        ⟨Manifold3.CutSides.mem_sideLabel hb hbcl hbN hw Z _, hτ (mem_range_self _)⟩
    · exact congrArg F (ContinuousMap.ext fun s => hr (τ s))

include hc hc0 hcl hN hband in
/-- **The sum.**  Cell cocycles of `A` and `B` give one of the sum of their values on a manifold
that collapses to both. -/
theorem hasCellCocycle_sum [T2Space P] [CompactSpace P] [ConnectedSpace P] [CompactSpace A]
    [ConnectedSpace A] [CompactSpace B] [ConnectedSpace B]
    (hP : IsTopologicalManifold (2 + 1) P) (hA : IsTopologicalManifold (2 + 1) A)
    (hB : IsTopologicalManifold (2 + 1) B)
    (hμ : Nonempty (ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) P)ᶜ))
    (hνA : Nonempty (ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) A)ᶜ))
    (hνB : Nonempty (ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) B)ᶜ))
    (hS : IsCompact S) [LocallyPathConnectedSpace N] {KA KB : Set P} (hKA : IsConnected KA)
    (hKB : IsConnected KB) (hKAc : IsClosed KA) (hKBc : IsClosed KB) (hd : Disjoint KA KB)
    (hNK : N = KA ∪ KB) {cA : C(P, A)} {a : A}
    (hcA : IsCollapse cA a (KB ∪ c '' {q | q.2 ∈ Icc (-1 : ℝ) 1})) {cB : C(P, B)} {b₀ : B}
    (hcB : IsCollapse cB b₀ (KA ∪ c '' {q | q.2 ∈ Icc (-1 : ℝ) 1})) {tA tB : ℝ}
    (hA' : HasCellCocycle A tA) (hB' : HasCellCocycle B tB) : HasCellCocycle P (tA + tB) := by
  classical
  obtain ⟨μ⟩ := hμ
  obtain ⟨z, hz, hzμ⟩ := exists_fundamental_chain hP μ
  obtain ⟨EA, _, qA, ΦA, FA, hqA, hqAs, _, _, hΦA, hFA, htA⟩ :=
    exists_cellCocycle_le hA hνA hz hzμ hcA hA'
  obtain ⟨EB, _, qB, ΦB, FB, hqB, hqBs, _, _, hΦB, hFB, htB⟩ :=
    exists_cellCocycle_le hB hνB hz hzμ hcB hB'
  have := hA.t2Space
  have := hB.t2Space
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace hP
  let _ := cs
  have : IsManifold (𝓡∂ 3) ∞ P := hcs
  obtain ⟨E, _, p, hp, hs, hsc, hlpc, -, -⟩ := exists_universalCover (M := P)
  let p' : C(E, P) := ⟨p, hp.continuous⟩
  set Y := manifoldBoundary (2 + 1) P with hY
  have hYc : IsClosed Y :=
    isClosed_boundary_of_forall_exists_chart fun y => hP.exists_halfSpace_chart y
  set slab := c '' {q : S × ℝ | q.2 ∈ Icc (-1 : ℝ) 1} with hslab
  have hAc : IsClosed (manifoldBoundary (2 + 1) A) :=
    isClosed_boundary_of_forall_exists_chart fun y => hA.exists_halfSpace_chart y
  have hBc : IsClosed (manifoldBoundary (2 + 1) B) :=
    isClosed_boundary_of_forall_exists_chart fun y => hB.exists_halfSpace_chart y
  -- the two pieces are the components
  have hcomp : ∀ {K K' : Set P}, IsConnected K → IsClosed K → IsClosed K' → Disjoint K K' →
      N = K ∪ K' → ∀ x ∈ K, connectedComponentIn N x = K :=
      fun {K K'} hK hKc hK'c hdK hNK' x hx => by
    refine Subset.antisymm ?_ (hK.isPreconnected.subset_connectedComponentIn hx
      (hNK' ▸ subset_union_left))
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn K K'
      hKc hK'c ((connectedComponentIn_subset N x).trans hNK'.le)
      (by rw [hdK.inter_eq, inter_empty]) with h | h
    · exact h
    · exact absurd (h (mem_connectedComponentIn (hNK' ▸ Or.inl hx))) (disjoint_left.1 hdK hx)
  obtain ⟨xA, hxA⟩ := hKA.nonempty
  obtain ⟨xB, hxB⟩ := hKB.nonempty
  obtain ⟨eA, heA⟩ := hs xA
  obtain ⟨eB, heB⟩ := hs xB
  have heAK : p' eA ∈ KA := (congrArg (· ∈ KA) heA).mpr hxA
  have heBK : p' eB ∈ KB := (congrArg (· ∈ KB) heB).mpr hxB
  have heAN : p' eA ∈ N := hNK ▸ Or.inl heAK
  have heBN : p' eB ∈ N := hNK ▸ Or.inr heBK
  have hKAe : connectedComponentIn N (p' eA) = KA :=
    hcomp hKA hKAc hKBc hd hNK _ heAK
  have hKBe : connectedComponentIn N (p' eB) = KB :=
    hcomp hKB hKBc hKAc hd.symm (hNK.trans (union_comm _ _)) _ heBK
  obtain ⟨ΨA, hA1, hA2, hA3, hA4, hA5, hA6⟩ := exists_side_cocycle hc hc0 hcl hN hband
    (p := p') hp hqA hqAs hAc hΦA hFA hcA subset_union_right heAN
  obtain ⟨ΨB, hB1, hB2, hB3, hB4, hB5, hB6⟩ := exists_side_cocycle hc hc0 hcl hN hband
    (p := p') hp hqB hqBs hBc hΦB hFB hcB subset_union_right heBN
  let w : Bool → E := fun i => cond i eA eB
  let Ψ : Bool → (Fin 4 → E) → ℝ := fun i => cond i ΨA ΨB
  have hw : ∀ i, p' (w i) ∈ N := Bool.forall_bool.2 ⟨heBN, heAN⟩
  have hinj : Injective fun i => connectedComponentIn N (p' (w i)) := by
    have hne : KA ≠ KB := fun h => disjoint_left.1 hd hxA (h ▸ hxA)
    intro i j h
    simp only [w] at h
    cases i <;> cases j
    · rfl
    · exact absurd (hKAe.symm.trans (h.symm.trans hKBe)) hne
    · exact absurd (hKAe.symm.trans (h.trans hKBe)) hne
    · rfl
  obtain ⟨Φ, hΦ1, hΦ, hΦinv, hΦP, hΦ0, hΦlab⟩ := exists_total_cocycle (A := Y) hc hc0 hcl hN
    (p := p') hp w hw hinj Ψ (Bool.forall_bool.2 ⟨hB1, hA1⟩) (Bool.forall_bool.2 ⟨hB2, hA2⟩)
    (Bool.forall_bool.2 ⟨hB3, hA3⟩) (Bool.forall_bool.2 ⟨hB4, hA4⟩)
  have hlabel : ∀ x y : E, cell (p' ⁻¹' Y) x = cell (p' ⁻¹' Y) y → ∀ e, p' e ∈ N →
      sideLabel (p' ⁻¹' Y) (connectedComponentIn (p' ⁻¹' N) e) x =
        sideLabel (p' ⁻¹' Y) (connectedComponentIn (p' ⁻¹' N) e) y := by
    intro x y h e he
    have hyx : y ∈ cell (p' ⁻¹' Y) x := h ▸ mem_insert y _
    by_cases hx : x ∈ p' ⁻¹' Y
    · rw [Manifold3.CutSides.cell_of_mem hx] at hyx
      exact sideLabel_eq_of_isPreconnected hp hc hc0 hcl hN hband hYc he
        isPreconnected_connectedComponentIn
        (fun v hv => Or.inl (connectedComponentIn_subset _ x hv)) (mem_connectedComponentIn hx) hyx
    · rw [Manifold3.CutSides.cell_of_notMem hx, mem_singleton_iff] at hyx
      rw [hyx]
  have hcellΦ : IsCellCocycle p' Y Φ := ⟨hΦ1, hΦ, hΦinv,
    fun v u h => hΦlab (Bool.forall_bool.2 ⟨hB5, hA5⟩) v u fun e he k => hlabel _ _ (h k) e he,
    fun v i j hne h => hΦ0 v i j hne fun e he => hlabel _ _ h e he⟩
  obtain ⟨F, hF, -⟩ := exists_cochain_vertexTuple hp hs Φ hΦinv
  refine ⟨E, inferInstance, p', Φ, F, hp, hs, hsc, hlpc, hcellΦ, hF, fun μ' z' hz' hμ' => ?_⟩
  rw [abs_linearCombination_eq hP hz' hμ' hz hzμ (hcellΦ.cobdry_cochain hp hs hF)
    fun σ hσ => hcellΦ.cochain_eq_zero_of_subset hp hs hF hYc hσ]
  refine le_trans ?_ (le_abs_self _)
  -- the sum of the two collapsed cocycles
  let G : C(Splx 3, P) → ℝ := fun σ => FA (cA.comp σ) + FB (cB.comp σ)
  have hG : ∀ σ, cobdry P 3 G σ = 0 := fun σ => by
    have h1 := hΦA.cobdry_cochain hqA hqAs hFA (cA.comp σ)
    have h2 := hΦB.cobdry_cochain hqB hqBs hFB (cB.comp σ)
    rw [cobdry] at h1 h2 ⊢
    simp only [ContinuousMap.comp_assoc] at h1 h2
    simp only [G, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
  have hGz : linearCombination ℤ G z =
      linearCombination ℤ FA (push cA (2 + 1) z) + linearCombination ℤ FB (push cB (2 + 1) z) := by
    rw [push, push, lmapDomain_apply, lmapDomain_apply, linearCombination_mapDomain,
      linearCombination_mapDomain]
    simp [linearCombination_apply, Finsupp.sum, G, Finset.sum_add_distrib]
  refine (add_le_add htA htB).trans (le_of_eq ?_)
  rw [← hGz]
  -- agreement on the simplices of a split chain
  have hzero : ∀ σ : C(Splx 3, P), range σ ⊆ Y ∨ range σ ⊆ slab → F σ = 0 ∧ G σ = 0 := by
    intro σ hσ
    have hFσ : F σ = 0 := by
      obtain ⟨τ, rfl⟩ := exists_comp_eq (p := p') hp hs σ
      rw [hF]
      have : PreconnectedSpace (Splx 3) := by
        exact Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 4)).isPreconnected
      refine hΦ0 _ 0 1 (by decide) fun e he => ?_
      exact sideLabel_eq_of_isPreconnected hp hc hc0 hcl hN hband hYc he
        (isPreconnected_range τ.continuous)
        (by rintro _ ⟨s, rfl⟩; exact hσ.imp (fun h => h ⟨s, rfl⟩) fun h => h ⟨s, rfl⟩)
        (mem_range_self _) (mem_range_self _)
    refine ⟨hFσ, ?_⟩
    have h1 : FA (cA.comp σ) = 0 := hΦA.cochain_eq_zero hqA hqAs hFA hAc (a := a) (by
      rintro _ ⟨s, rfl⟩
      exact hσ.elim (fun h => hcA.boundary (h ⟨s, rfl⟩))
        fun h => Or.inl (hcA.const _ (Or.inr (h ⟨s, rfl⟩))))
    have h2 : FB (cB.comp σ) = 0 := hΦB.cochain_eq_zero hqB hqBs hFB hBc (a := b₀) (by
      rintro _ ⟨s, rfl⟩
      exact hσ.elim (fun h => hcB.boundary (h ⟨s, rfl⟩))
        fun h => Or.inl (hcB.const _ (Or.inr (h ⟨s, rfl⟩))))
    simp only [G, h1, h2, add_zero]
  have hpiece : ∀ σ : C(Splx 3, P), range σ ⊆ KA ∨ range σ ⊆ KB → F σ = G σ := by
    have lift : ∀ {K : Set P} (e : E), p' e ∈ N → connectedComponentIn N (p' e) = K →
        ∀ σ : C(Splx 3, P), range σ ⊆ K → ∃ τ : C(Splx 3, E),
          range τ ⊆ connectedComponentIn (p' ⁻¹' N) e ∧ p'.comp τ = σ := by
      intro K e he hK σ hσ
      obtain ⟨τ, hτ, hτσ⟩ := exists_lift_piece hp he hK
        (⟨fun s => ⟨σ s, hσ ⟨s, rfl⟩⟩, σ.continuous.subtype_mk _⟩ : C(Splx 3, K))
      exact ⟨τ, hτ, ContinuousMap.ext hτσ⟩
    rintro σ (hσ | hσ)
    · obtain ⟨τ, hτ, rfl⟩ := lift eA heAN hKAe σ hσ
      rw [hF, hΦP true (vertexTuple τ) fun k => hτ (mem_range_self _)]
      have h2 : FB (cB.comp (p'.comp τ)) = 0 := hΦB.cochain_eq_zero hqB hqBs hFB hBc (a := b₀)
        (by rintro _ ⟨s, rfl⟩; exact Or.inl (hcB.const _ (Or.inl (hσ ⟨s, rfl⟩))))
      simp only [G, h2, add_zero]
      exact hA6 τ hτ
    · obtain ⟨τ, hτ, rfl⟩ := lift eB heBN hKBe σ hσ
      rw [hF, hΦP false (vertexTuple τ) fun k => hτ (mem_range_self _)]
      have h1 : FA (cA.comp (p'.comp τ)) = 0 := hΦA.cochain_eq_zero hqA hqAs hFA hAc (a := a)
        (by rintro _ ⟨s, rfl⟩; exact Or.inl (hcA.const _ (Or.inl (hσ ⟨s, rfl⟩))))
      simp only [G, h1, zero_add]
      exact hB6 τ hτ
  have hpieces : ∀ x ∈ N, connectedComponentIn N x = KA ∨ connectedComponentIn N x = KB :=
    fun x hx => (hNK.le hx).imp (hcomp hKA hKAc hKBc hd hNK x)
      (hcomp hKB hKBc hKAc hd.symm (hNK.trans (union_comm _ _)) x)
  have hfin : {Q : Set P | ∃ x ∈ N, Q = connectedComponentIn N x}.Finite :=
    ((finite_singleton KB).insert KA).subset fun Q ⟨x, hx, hQ⟩ => hQ ▸ hpieces x hx
  let _ : Fintype {Q : Set P | ∃ x ∈ N, Q = connectedComponentIn N x} := hfin.fintype
  obtain ⟨wc, v, d, heq, hv, -⟩ := exists_chain_split hS hc hN
    (fun q h => disjoint_left.1 hband h (mem_range_self q)) z hz
  have hkill : ∀ H : C(Splx 3, P) → ℝ, (∀ σ, cobdry P 3 H σ = 0) →
      (∀ σ : C(Splx 3, P), range σ ⊆ Y ∨ range σ ⊆ slab → H σ = 0) →
      linearCombination ℤ H z = ∑ Q : {Q : Set P | ∃ x ∈ N, Q = connectedComponentIn N x},
        linearCombination ℤ (fun σ => H ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(Q : Set P), P)).comp σ)) (wc Q) := by
    intro H hH hH0
    rw [heq, map_add, map_add, map_sum, ← linearCombination_cobdry,
      show cobdry P (2 + 1) H = 0 from funext hH, linearCombination_zero, LinearMap.zero_apply,
      add_zero]
    have hv0 : linearCombination ℤ H v = 0 := by
      rw [linearCombination_apply]
      refine Finset.sum_eq_zero fun σ hσ => ?_
      simp only [hH0 σ (hv σ hσ), smul_zero]
    rw [hv0, add_zero]
    exact Finset.sum_congr rfl fun Q _ => by
      rw [push, lmapDomain_apply, linearCombination_mapDomain]
      rfl
  rw [hkill F (hcellΦ.cobdry_cochain hp hs hF) fun σ hσ => (hzero σ hσ).1,
    hkill G hG fun σ hσ => (hzero σ hσ).2]
  refine Finset.sum_congr rfl fun Q _ => ?_
  congr 1
  obtain ⟨x, hx, hQ⟩ := Q.2
  refine congrArg (linearCombination ℤ) (funext fun σ => (hpiece _ ?_).symm)
  refine (hpieces x hx).imp (fun h => ?_) fun h => ?_ <;>
  · rintro _ ⟨s, rfl⟩
    exact (hQ.trans h).le (σ s).2

end TuraevViro.Superadditive
