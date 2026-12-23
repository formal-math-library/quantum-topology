/-
A compact manifold bounded by tori less open tubes inside it.
-/
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.Manifold3.LinkTubeExterior
import Canon.Lemmas.Manifold3.TopologicalBoundaryTori
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Manifold3.BoundaryTori
import Canon.TopManifold.ROrientation
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.Independence

/-!
# A manifold bounded by tori less tubes

Let `n` disjoint tubes lie inside a compact oriented 3-manifold bounded by tori.  Without the open
unit tubes the manifold is again compact, oriented and bounded by tori, the manifold is a Dehn
filling of it, and its interior is the interior of the manifold less the cores.

## Main results

* `TuraevViro.Drilled.exists_exterior`
* `TuraevViro.Drilled.connectedSpace_compl_cores`: removing the cores keeps a space connected.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold

namespace TuraevViro.Drilled

/-- A connected space less the cores of finitely many tubes is connected. -/
theorem connectedSpace_compl_cores {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    {n : ℕ}
    {ν : Fin n × (Circle × ℂ) → X} (hν : IsOpenEmbedding ν) :
    ConnectedSpace ↥(ν '' {p | p.2.2 = 0})ᶜ := by
  classical
  have hc : IsClosed (ν '' {p | p.2.2 = 0}) := by
    rw [show {p : Fin n × (Circle × ℂ) | p.2.2 = 0} = univ ×ˢ (univ ×ˢ {0}) by ext; simp]
    exact ((isCompact_univ.prod (isCompact_univ.prod isCompact_singleton)).image
      hν.continuous).isClosed
  have hne : Nonempty ↥(ν '' {p | p.2.2 = 0})ᶜ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    by_cases hx : x ∈ ν '' {p | p.2.2 = 0}
    · obtain ⟨⟨i, a, w⟩, -, -⟩ := hx
      exact ⟨⟨ν (i, (a, 1)), fun ⟨q, hq, e⟩ => by
        obtain rfl := hν.injective e
        exact one_ne_zero (α := ℂ) hq⟩⟩
    · exact ⟨⟨x, hx⟩⟩
  refine { toNonempty := hne, toPreconnectedSpace := preconnectedSpace_iff_clopen.2 fun s hs => ?_ }
  -- a clopen part extends across each core, a punctured tube being connected
  have hmem : ∀ p : Fin n × (Circle × ℂ), p.2.2 ≠ 0 → ν p ∈ (ν '' {p | p.2.2 = 0})ᶜ :=
    fun p hp ⟨q, hq, e⟩ => hp (hν.injective e ▸ hq)
  have hconn : ∀ i, IsPreconnected
      {x : ↥(ν '' {p | p.2.2 = 0})ᶜ | ∃ q : Circle × ℂ, q.2 ≠ 0 ∧ ν (i, q) = x} := fun i => by
    have h0 : IsConnected ({0}ᶜ : Set ℂ) :=
      (isPathConnected_compl_singleton_of_one_lt_rank (by simp) 0).isConnected
    have : PreconnectedSpace (↥({0}ᶜ : Set ℂ)) :=
      Subtype.preconnectedSpace h0.isPreconnected
    let F : Circle × ↥({0}ᶜ : Set ℂ) → ↥(ν '' {p | p.2.2 = 0})ᶜ :=
      fun q => ⟨ν (i, (q.1, (q.2 : ℂ))), hmem _ q.2.2⟩
    have hF : Continuous F := (hν.continuous.comp (by fun_prop)).subtype_mk _
    convert isPreconnected_range hF using 1
    ext x
    exact ⟨fun ⟨q, hq, e⟩ => ⟨(q.1, ⟨q.2, hq⟩), Subtype.ext e⟩,
      fun ⟨q, e⟩ => ⟨(q.1, (q.2 : ℂ)), q.2.2, congrArg Subtype.val e⟩⟩
  have hside : ∀ (i : Fin n) (a : Circle) (w : ℂ) (hw : w ≠ 0),
      ((⟨ν (i, (a, w)), hmem (i, (a, w)) hw⟩ : ↥(ν '' {p | p.2.2 = 0})ᶜ) ∈ s ↔
        (⟨ν (i, (1, 1)), hmem (i, (1, 1)) one_ne_zero⟩ : ↥(ν '' {p | p.2.2 = 0})ᶜ) ∈ s) := by
    intro i a w hw
    have hP := hconn i
    have h1 : (⟨ν (i, (1, 1)), hmem (i, (1, 1)) one_ne_zero⟩ : ↥(ν '' {p | p.2.2 = 0})ᶜ) ∈
        {x : ↥(ν '' {p | p.2.2 = 0})ᶜ | ∃ q : Circle × ℂ, q.2 ≠ 0 ∧ ν (i, q) = x} :=
      ⟨(1, 1), one_ne_zero, rfl⟩
    have ha : (⟨ν (i, (a, w)), hmem (i, (a, w)) hw⟩ : ↥(ν '' {p | p.2.2 = 0})ᶜ) ∈
        {x : ↥(ν '' {p | p.2.2 = 0})ᶜ | ∃ q : Circle × ℂ, q.2 ≠ 0 ∧ ν (i, q) = x} :=
      ⟨(a, w), hw, rfl⟩
    exact ⟨fun h => hP.subset_isClopen hs ⟨_, ha, h⟩ h1, fun h => hP.subset_isClopen hs ⟨_, h1, h⟩ ha⟩
  -- the extended part
  let S : Set X := {x | (∃ h : x ∈ (ν '' {p | p.2.2 = 0})ᶜ, (⟨x, h⟩ : ↥(ν '' {p | p.2.2 = 0})ᶜ) ∈ s) ∨
    ∃ p : Fin n × (Circle × ℂ), p.2.2 = 0 ∧ ν p = x ∧
      (⟨ν (p.1, (1, 1)), hmem (p.1, (1, 1)) one_ne_zero⟩ : ↥(ν '' {p | p.2.2 = 0})ᶜ) ∈ s}
  have hS : ∀ (x : X) (hx : x ∈ (ν '' {p | p.2.2 = 0})ᶜ), x ∈ S ↔ (⟨x, hx⟩ : ↥(ν '' {p | p.2.2 = 0})ᶜ) ∈ s :=
    fun x hx => ⟨fun h => h.elim (fun ⟨_, h⟩ => h) fun ⟨p, hp, e, _⟩ => absurd ⟨p, hp, e⟩ hx,
      fun h => .inl ⟨hx, h⟩⟩
  have hST : ∀ i q, ν (i, q) ∈ S ↔
      (⟨ν (i, (1, 1)), hmem (i, (1, 1)) one_ne_zero⟩ : ↥(ν '' {p | p.2.2 = 0})ᶜ) ∈ s := by
    intro i ⟨a, w⟩
    by_cases hw : w = 0
    · subst hw
      refine ⟨?_, fun h => .inr ⟨(i, (a, 0)), rfl, rfl, h⟩⟩
      rintro (⟨h, -⟩ | ⟨p, -, e, h⟩)
      · exact absurd ⟨(i, (a, 0)), rfl, rfl⟩ h
      · obtain rfl := hν.injective e
        exact h
    · exact (hS _ (hmem (i, (a, w)) hw)).trans (hside i a w hw)
  have hlc : IsLocallyConstant (· ∈ S) := by
    refine IsLocallyConstant.iff_exists_open _ |>.2 fun x => ?_
    by_cases hx : x ∈ range ν
    · obtain ⟨⟨i, q⟩, rfl⟩ := hx
      refine ⟨ν '' {p | p.1 = i}, hν.isOpenMap _ ((isOpen_discrete {i}).preimage continuous_fst),
        ⟨(i, q), rfl, rfl⟩, ?_⟩
      rintro _ ⟨⟨j, q'⟩, rfl, rfl⟩
      exact propext ((hST j q').trans (hST j q).symm)
    · have hxU : x ∈ (ν '' {p | p.2.2 = 0})ᶜ := fun ⟨p, _, e⟩ => hx ⟨p, e⟩
      obtain ⟨V, hV, hVs⟩ := isOpen_induced_iff.1 (hs.2 : IsOpen s)
      obtain ⟨V', hV', hVs'⟩ := isOpen_induced_iff.1 hs.1.isOpen_compl
      by_cases h : (⟨x, hxU⟩ : ↥(ν '' {p | p.2.2 = 0})ᶜ) ∈ s
      · refine ⟨(ν '' {p | p.2.2 = 0})ᶜ ∩ V, hc.isOpen_compl.inter hV, ⟨hxU, ?_⟩, fun y hy => propext ?_⟩
        · rw [← hVs] at h
          exact h
        · rw [hS y hy.1, hS x hxU]
          exact iff_of_true (hVs ▸ hy.2) h
      · refine ⟨(ν '' {p | p.2.2 = 0})ᶜ ∩ V', hc.isOpen_compl.inter hV', ⟨hxU, ?_⟩, fun y hy => propext ?_⟩
        · have : (⟨x, hxU⟩ : ↥(ν '' {p | p.2.2 = 0})ᶜ) ∈ sᶜ := h
          rw [← hVs'] at this
          exact this
        · rw [hS y hy.1, hS x hxU]
          refine iff_of_false ?_ h
          have : (⟨y, hy.1⟩ : ↥(ν '' {p | p.2.2 = 0})ᶜ) ∈ sᶜ := hVs' ▸ hy.2
          exact this
  have hclopen : IsClopen S := by
    convert hlc.isClopen_fiber True using 1
    ext y
    simp
  rcases isClopen_iff.1 hclopen with h | h
  · left
    refine eq_empty_iff_forall_notMem.2 fun ⟨x, hx⟩ hxs => ?_
    exact (h ▸ (hS x hx).2 hxs : x ∈ (∅ : Set X))
  · right
    exact eq_univ_of_forall fun ⟨x, hx⟩ => (hS x hx).1 (h ▸ mem_univ x)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {k n : ℕ}

/-- **Drilling out tubes.**  Tubes lie inside a compact oriented 3-manifold `M` bounded by tori.
What is left without the open unit tubes is compact, oriented and bounded by tori, has `M` as a
Dehn filling, and has as interior that of `M` less the cores. -/
theorem exists_exterior (B : Manifold3.BoundaryTori M k)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)
    {ν : Fin n × (Circle × ℂ) → ↥(TopManifold.boundary 3 M)ᶜ} (hν : IsOpenEmbedding ν) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanHalfSpace 3) N) (_ : Manifold3.BoundaryTori N (n + k))
      (_ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 N)ᶜ)
      (tori : Fin n → Set N) (slope : Fin n → Circle → N),
      Manifold3.IsDehnFilling N tori slope M ∧
        Nonempty (↥(TopManifold.boundary 3 N)ᶜ ≃ₜ ↥(ν '' {p | p.2.2 = 0})ᶜ) := by
  classical
  obtain ⟨_⟩ := GluedTetrahedra.nonempty_chartedSpace_of_isOpenEmbedding
    (f := (Subtype.val : ↥(TopManifold.boundary 3 M)ᶜ → M))
    GluedTetrahedra.isOpen_compl_boundary.isOpenEmbedding_subtypeVal
    (Subtype.range_coe.trans GluedTetrahedra.compl_boundary_eq).subset
  have hM := GluedTetrahedra.isTopologicalManifoldWithBoundary_of_compact (M := M)
  have := hM.secondCountable
  let ι : Fin n × (Circle × ℂ) → M := fun p => (ν p : M)
  have hι : IsOpenEmbedding ι :=
    GluedTetrahedra.isOpen_compl_boundary.isOpenEmbedding_subtypeVal.comp hν
  -- what is left, and its open part that misses the closed tubes
  let O : Set M := (ι '' {p | ‖p.2.2‖ < 1})ᶜ
  have hOc : IsClosed O :=
    (hι.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  have hCc : IsClosed (ι '' {p | ‖p.2.2‖ ≤ 1}) :=
    Manifold3.LinkTube.isClosed_image_tubes hι.continuous fun _ => 1
  have hUO : (ι '' {p | ‖p.2.2‖ ≤ 1})ᶜ ⊆ O :=
    compl_subset_compl.2 (image_mono fun p hp => show ‖p.2.2‖ ≤ 1 from le_of_lt hp)
  have : CompactSpace O := isCompact_iff_compactSpace.1 hOc.isCompact
  let g : ↥(ι '' {p | ‖p.2.2‖ ≤ 1})ᶜ → O := Set.inclusion hUO
  have hg : IsOpenEmbedding g :=
    IsOpenEmbedding.inclusion hUO (hCc.isOpen_compl.preimage continuous_subtype_val)
  have hcorner : ∀ x : O, (x : M) ∉ ι '' {p | ‖p.2.2‖ = 1} →
      (x : M) ∈ (ι '' {p | ‖p.2.2‖ ≤ 1})ᶜ := by
    rintro x hx ⟨p, hp, e⟩
    exact (show ‖p.2.2‖ ≤ 1 from hp).lt_or_eq.elim (fun h => x.2 ⟨p, h, e⟩)
      fun h => hx ⟨p, h, e⟩
  -- the part inside the interior
  let f : ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ → O :=
    fun y => ⟨(y.1 : M), fun ⟨p, hp, e⟩ => y.2 ⟨p, hp, Subtype.ext e⟩⟩
  have hf : IsOpenEmbedding f := by
    refine ⟨(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ fun y => (f y).2, ?_⟩
    rw [show range f = Subtype.val ⁻¹' (TopManifold.boundary 3 M)ᶜ from Set.ext fun x =>
      ⟨fun ⟨y, hy⟩ => hy ▸ y.1.2, fun hx => ⟨⟨⟨x, hx⟩, fun ⟨p, hp, e⟩ =>
        x.2 ⟨p, hp, congrArg Subtype.val e⟩⟩, rfl⟩⟩]
    exact GluedTetrahedra.isOpen_compl_boundary.preimage continuous_subtype_val
  have hbd : TopManifold.boundary 3 O =
      Subtype.val ⁻¹' (TopManifold.boundary 3 M ∪ ι '' {p | ‖p.2.2‖ = 1}) := by
    ext x
    by_cases hx : (x : M) ∈ ι '' {p | ‖p.2.2‖ = 1}
    · refine iff_of_true ?_ (.inr hx)
      obtain ⟨p, hp, e⟩ := hx
      have hy : ν p ∈ (ν '' {p | ‖p.2.2‖ < 1})ᶜ := fun ⟨q, hq, e'⟩ =>
        (show ‖q.2.2‖ < 1 from hq).ne (hν.injective e' ▸ hp)
      rw [show x = f ⟨ν p, hy⟩ from Subtype.ext e.symm,
        TopManifold.mem_boundary_iff_of_isOpenEmbedding hf,
        Manifold3.LinkTube.boundary_compl_tubes hν]
      exact ⟨p, hp, rfl⟩
    · rw [show x = g ⟨x, hcorner x hx⟩ from rfl,
        TopManifold.mem_boundary_iff_of_isOpenEmbedding hg,
        ← TopManifold.mem_boundary_iff_of_isOpenEmbedding hCc.isOpen_compl.isOpenEmbedding_subtypeVal]
      exact ⟨Or.inl, fun h => h.resolve_right hx⟩
  have hchart : ∀ x : O, ∃ Φ : OpenPartialHomeomorph O (EuclideanHalfSpace 3), x ∈ Φ.source := by
    intro x
    by_cases hx : (x : M) ∈ ι '' {p | ‖p.2.2‖ = 1}
    · obtain ⟨p, hp, e⟩ := hx
      obtain ⟨-, -, ⟨cs⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
        (Manifold3.LinkTube.isTopologicalManifold_compl_tubes hν)
      have hy : ν p ∈ (ν '' {p | ‖p.2.2‖ < 1})ᶜ := fun ⟨q, hq, e'⟩ =>
        (show ‖q.2.2‖ < 1 from hq).ne (hν.injective e' ▸ hp)
      have : Nonempty ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ := ⟨⟨_, hy⟩⟩
      refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans
        (cs.chartAt ⟨ν p, hy⟩), ?_⟩
      rw [show x = f ⟨ν p, hy⟩ from Subtype.ext e.symm]
      simp [hf.toOpenPartialHomeomorph_left_inv]
    · have : Nonempty ↥(ι '' {p | ‖p.2.2‖ ≤ 1})ᶜ := ⟨⟨x, hcorner x hx⟩⟩
      refine ⟨(hg.toOpenPartialHomeomorph g).symm.trans
        ((hCc.isOpen_compl.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans
          (chartAt (EuclideanHalfSpace 3) (x : M))), ?_⟩
      rw [show x = g ⟨x, hcorner x hx⟩ from rfl]
      simp [hg.toOpenPartialHomeomorph_left_inv]
      exact mem_chart_source _ (x : M)
  have hO : TopManifold.IsTopologicalManifold 3 O :=
    TopManifold.isTopologicalManifold_of_compactSpace hchart
  -- the tori
  have hmem : ∀ p : Fin n × (Circle × Circle),
      ι (p.1, (p.2.2, (p.2.1 : ℂ))) ∈ O := fun p ⟨q, hq, e⟩ => by
    obtain rfl := hι.injective e
    exact absurd p.2.1.norm_coe (show ‖(p.2.1 : ℂ)‖ < 1 from hq).ne
  have hout : ∀ (i : Fin k) (u : Circle × Circle), B.torus i u ∈ O := fun i u ⟨q, _, e⟩ => by
    have hb : B.torus i u ∈ TopManifold.boundary 3 M := by
      rw [← B.iUnion_range_eq_boundary]
      exact mem_iUnion.2 ⟨i, mem_range_self u⟩
    rw [← e] at hb
    exact (ν q).2 hb
  let t₁ : Fin n → Circle × Circle → O := fun i u => ⟨_, hmem (i, u)⟩
  let t₂ : Fin k → Circle × Circle → O := fun i u => ⟨B.torus i u, hout i u⟩
  have ht₁ : ∀ i, IsEmbedding (t₁ i) := fun i =>
    (hι.isEmbedding.comp ((isEmbedding_prodMkRight i).comp
      ((IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp
        (Homeomorph.prodComm Circle Circle).isEmbedding))).codRestrict O fun u => hmem (i, u)
  have ht₂ : ∀ i, IsEmbedding (t₂ i) := fun i => (B.isEmbedding i).codRestrict O (hout i)
  have hr₁ : ∀ i, range (t₁ i) =
      Subtype.val ⁻¹' (ι '' {p | p.1 = i ∧ ‖p.2.2‖ = 1}) := fun i => by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨rfl, u.1.norm_coe⟩, rfl⟩
    · rintro ⟨⟨j, a, w⟩, ⟨rfl, hw⟩, e⟩
      exact ⟨(⟨w, mem_sphere_zero_iff_norm.2 hw⟩, a), Subtype.ext e⟩
  have hb₁ : ∀ i, range (t₁ i) ⊆ TopManifold.boundary 3 O := fun i => by
    rw [hr₁, hbd]
    exact preimage_mono (subset_union_of_subset_right (image_mono fun p hp => hp.2) _)
  have h₁₂ : ∀ i j, Disjoint (range (t₁ i)) (range (t₂ j)) := fun i j => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, e⟩
    exact (ν (i, (u.2, (u.1 : ℂ)))).2 (B.iUnion_range_eq_boundary.subset
      (mem_iUnion.2 ⟨j, v, congrArg Subtype.val e⟩))
  let τ : Fin (n + k) → Circle × Circle → O := Fin.addCases t₁ t₂
  obtain ⟨cs, BT, -⟩ := Manifold3.exists_boundaryTori_of_isTopologicalManifold hO τ
    (fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [τ] using ht₁ i
      · simpa [τ] using ht₂ i)
    (fun i j hij => by
      revert hij
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij <;>
        simp only [Function.onFun, τ, Fin.addCases_left, Fin.addCases_right]
      · rw [hr₁, hr₁]
        refine (disjoint_image_of_injective hι.injective ?_).preimage _
        exact disjoint_left.2 fun p hp hp' => hij (congrArg _ (hp.1.symm.trans hp'.1))
      · exact h₁₂ i j
      · exact (h₁₂ j i).symm
      · refine disjoint_left.2 ?_
        rintro _ ⟨u, rfl⟩ ⟨v, e⟩
        exact disjoint_left.1 (B.disjoint fun e => hij (congrArg _ e)) ⟨u, rfl⟩
          ⟨v, congrArg Subtype.val e⟩)
    (by
      ext x
      rw [hbd, mem_iUnion, ← B.iUnion_range_eq_boundary]
      constructor
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> intro hi
        · simp only [τ, Fin.addCases_left, hr₁] at hi
          exact .inr (image_mono (fun p hp => hp.2) hi)
        · simp only [τ, Fin.addCases_right] at hi
          obtain ⟨u, rfl⟩ := hi
          exact .inl (mem_iUnion.2 ⟨i, u, rfl⟩)
      · rintro (hx | ⟨p, hp, e⟩)
        · obtain ⟨i, u, hu⟩ := mem_iUnion.1 hx
          exact ⟨Fin.natAdd n i, u, by simp only [τ, Fin.addCases_right]; exact Subtype.ext hu⟩
        · refine ⟨Fin.castAdd k p.1, ?_⟩
          simp only [τ, Fin.addCases_left, hr₁]
          exact ⟨p, ⟨rfl, hp⟩, e⟩)
  -- the orientation and the interior
  have hW : ∀ y : ↥(TopManifold.boundary 3 O)ᶜ, ((y : O) : M) ∈ (TopManifold.boundary 3 M)ᶜ :=
    fun y hy => y.2 ((Set.ext_iff.1 hbd y.1).2 (.inl hy))
  let q : ↥(TopManifold.boundary 3 O)ᶜ → ↥(TopManifold.boundary 3 M)ᶜ := fun y => ⟨_, hW y⟩
  have hqr : range q = (ν '' {p | ‖p.2.2‖ ≤ 1})ᶜ := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩ ⟨p, hp, e⟩
      have e' : ι p = ((y : O) : M) := congrArg Subtype.val e
      exact (show ‖p.2.2‖ ≤ 1 from hp).lt_or_eq.elim (fun h => (y : O).2 ⟨p, h, e'⟩)
        fun h => y.2 ((Set.ext_iff.1 hbd y.1).2 (.inr ⟨p, h, e'⟩))
    · intro hz
      refine ⟨⟨⟨z, fun ⟨p, hp, e⟩ => hz ⟨p, le_of_lt (show ‖p.2.2‖ < 1 from hp),
        Subtype.ext e⟩⟩, fun hb => ?_⟩, rfl⟩
      rw [hbd] at hb
      exact hb.elim z.2 fun ⟨p, hp, e⟩ => hz ⟨p, le_of_eq hp, Subtype.ext e⟩
  have hq : IsOpenEmbedding q :=
    ⟨(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ hW, by
      rw [hqr]
      exact (Manifold3.LinkTube.isClosed_image_tubes hν.continuous fun _ => 1).isOpen_compl⟩
  obtain ⟨μ', -⟩ := TopManifold.ROrientation.exists_map_eq q hq μ
  obtain ⟨c⟩ := Manifold3.LinkTube.nonempty_homeomorph_compl_cores hν
  -- the filling
  let G : Fin n → closedBall (0 : ℂ) 1 × Circle → M := fun i x => ι (i, (x.2, (x.1 : ℂ)))
  have hgl : Manifold3.IsDehnFillingGluing (Subtype.val : O → M) G (fun i => range (t₁ i))
      fun i u => t₁ i (u, 1) := by
    have hGc : ∀ i, IsClosedEmbedding (G i) := fun i =>
      (hι.continuous.comp (by fun_prop)).isClosedEmbedding fun x y e => by
        have e' := hι.injective e
        simp only [Prod.mk.injEq, true_and] at e'
        exact Prod.ext (Subtype.ext e'.2) e'.1
    refine ⟨hOc.isClosedEmbedding_subtypeVal, hGc, fun i j hij => ?_, ?_, fun i => ?_,
      fun i => ?_, fun i u => ?_⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, e⟩
      exact hij (congrArg Prod.fst (hι.injective e)).symm
    · refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ O
      · exact .inl ⟨⟨x, hx⟩, rfl⟩
      · obtain ⟨⟨i, a, w⟩, hw, e⟩ := not_not.1 hx
        exact .inr (mem_iUnion.2 ⟨i, (⟨w, mem_closedBall_zero_iff.2
          (show ‖w‖ < 1 from hw).le⟩, a), e⟩)
    · simp only [Subtype.range_coe, hr₁, Subtype.image_preimage_coe]
      ext x
      constructor
      · rintro ⟨hx, y, rfl⟩
        exact ⟨hx, _, ⟨rfl, le_antisymm (mem_closedBall_zero_iff.1 y.1.2)
          (not_lt.1 fun h => hx ⟨_, h, rfl⟩)⟩, rfl⟩
      · rintro ⟨hx, ⟨j, a, w⟩, ⟨rfl, hw⟩, rfl⟩
        exact ⟨hx, (⟨w, mem_closedBall_zero_iff.2 (le_of_eq hw)⟩, a), rfl⟩
    · simp only [← range_comp]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(⟨y.1.1, mem_sphere_zero_iff_norm.2 hy⟩, y.2), rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨(⟨(u.1 : ℂ), mem_closedBall_zero_iff.2 u.1.norm_coe.le⟩, u.2), u.1.norm_coe, rfl⟩
    · rfl
  exact ⟨O, inferInstance, inferInstance, inferInstance, cs, BT, μ', _, _,
    hgl.isDehnFilling_of_subset_boundary hO hb₁,
    ⟨((hq.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hqr)).trans c.symm⟩⟩

end TuraevViro.Drilled

end
