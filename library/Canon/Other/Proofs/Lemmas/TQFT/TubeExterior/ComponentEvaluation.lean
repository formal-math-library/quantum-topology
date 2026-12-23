import Canon.Other.Proofs.Lemmas.Manifold.Bordism.PieceInverse
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedConnected
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedHomology
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SkeinVectorKilling
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Relation

/-!
# The component of a closed test that holds tubes of a filling

A connected filling and a surgery on it along tubes in its interior lie, in the composites with
one test, in one component each, and the second component is the first surgered along those tubes.
The other components and their links agree, so the invariants of the two composites are one common
factor, and the powers of `κ` of the weights, times the invariants of these two components.

## Main results

* `Canon.WeightedBordism.exists_componentEvaluation`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

namespace WeightedBordism

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  {S : ExtendedSurface} {x x' : WeightedBordism ExtendedSurface.empty S}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {f : M → x.bordism.carrier}
  (hf : ContMDiff (𝓡 3) (collarModel 2) ∞ f) (hfi : Injective f)
  (hfo : IsOrientationPreserving o x.bordism.orientation f)
  {ι : Type*} {τ : ι → Circle × ℂ → x.bordism.carrier}
  {σ : ι → Circle × ℂ → x'.bordism.carrier} {ψ : x.bordism.carrier → x'.bordism.carrier}

include hf hfi hfo in
/-- For a surgery along tubes in a connected filling and a test, the components of the composites
that hold the filling and the surgered filling are joined by surgery along the tubes, and with one
factor their invariants give those of the composites with links in the fillings. -/
theorem exists_componentEvaluation [ConnectedSpace x.bordism.carrier]
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K))
    (h : x.bordism.IsSurgeryAlong x'.bordism τ σ ψ) (y : LinkedBordism S ExtendedSurface.empty)
    {ψ' : (x.bordism.comp y.bordism).carrier → (x'.bordism.comp y.bordism).carrier}
    (h' : (x.bordism.comp y.bordism).IsSurgeryAlong (x'.bordism.comp y.bordism)
      (x.bordism.compTubes y.bordism τ) (x'.bordism.compTubes y.bordism σ) ψ')
    (hinl : ∀ w ∈ coresExterior τ,
      ψ' ((x.bordism.gluing y.bordism).inl w) = (x'.bordism.gluing y.bordism).inl (ψ w))
    (hinr : ∀ v, ψ' ((x.bordism.gluing y.bordism).inr v) = (x'.bordism.gluing y.bordism).inr v) :
    ∃ (A A' : ClosedOrientedManifold 3) (_ : ConnectedSpace A.carrier)
      (_ : ConnectedSpace A'.carrier) (e : A.carrier → (x.bordism.comp y.bordism).carrier)
      (e' : A'.carrier → (x'.bordism.comp y.bordism).carrier)
      (T : ι → Circle × ℂ → A.carrier) (ρ : ι → Circle × ℂ → A'.carrier)
      (φ : A.carrier → A'.carrier) (g : M → A.carrier) (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g)
      (hgi : Injective g) (hgo : IsOrientationPreserving o A.orientation g)
      (K₀ : FramedLink (𝓡 3) A.carrier) (hK₀ : Disjoint K₀.image (range g)) (c : ℂ),
      (Injective e ∧ IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ e ∧
        IsOrientationPreserving A.orientation (x.bordism.comp y.bordism).orientation e) ∧
      (Injective e' ∧ IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ e' ∧
        IsOrientationPreserving A'.orientation (x'.bordism.comp y.bordism).orientation e') ∧
      IsFramedSurgeryGluing A.orientation A'.orientation T ρ φ ∧
      (∀ i, e ∘ T i = x.bordism.compTubes y.bordism τ i) ∧
      (∀ i, Disjoint K₀.image (range (T i))) ∧
      (∀ z ∈ coresExterior T, e' (φ z) = ψ' (e z)) ∧
      e ∘ g = (x.bordism.gluing y.bordism).inl ∘ f ∧
      (∀ Φ' : SkeinModule A'.orientation ℂ a →ₗ[ℂ] ℂ, (∀ (K : FramedLink (𝓡 3) A'.carrier) v,
          A'.IsPairValue p a K v → v = Φ' (SkeinModule.mk A'.orientation ℂ a K)) →
        ∀ L : FramedLink (𝓡 3) M, (∀ i t, f (L.band i t).proj ∈ coresExterior τ) →
        ∀ (L' : FramedLink (collarModel 2) x'.bordism.carrier) hL',
          L'.support = tangentMap (collarModel 2) (collarModel 2) ψ ''
            (tangentMap (𝓡 3) (collarModel 2) f '' L.support) →
        ∀ K' : FramedLink (𝓡 3) A'.carrier,
          K'.support = tangentMap (𝓡 3) (𝓡 3) φ ''
            (tangentMap (𝓡 3) (𝓡 3) g '' L.support ∪ K₀.support) →
          θ ((x'.withLink L' hL').comp y) = LinkDiagram.bhmvKappa p a ^
            (x'.comp y.toWeightedBordism).weight * c *
              Φ' (SkeinModule.mk A'.orientation ℂ a K')) ∧
      (∀ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, (∀ (K : FramedLink (𝓡 3) A.carrier) v,
          A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K)) →
        ∀ q : SkeinModule (I := collarModel 2) x.bordism.orientation ℂ a →ₗ[ℂ] bhmvSpace θ S,
        (∀ L hL, q (SkeinModule.mk (I := collarModel 2) x.bordism.orientation ℂ a L) =
          bhmvSpace.vector θ (x.withLink L hL)) → ∀ z,
          bhmvSpace.evaluate θ y (q (SkeinModule.map ℂ a hf hfi hfo z)) =
            LinkDiagram.bhmvKappa p a ^ (x.comp y.toWeightedBordism).weight * c *
              Φ (SkeinModule.unionMap ℂ a hg hgi hgo K₀ hK₀ z)) := by
  classical
  have := h.gluing.link.finite
  have := h.gluing.connectedSpace
  let G := x.bordism.gluing y.bordism
  let G' := x'.bordism.gluing y.bordism
  let left : x.bordism.carrier → (x.bordism.comp y.bordism).carrier := G.inl
  let right : y.bordism.carrier → (x.bordism.comp y.bordism).carrier := G.inr
  let left' : x'.bordism.carrier → (x'.bordism.comp y.bordism).carrier := G'.inl
  let right' : y.bordism.carrier → (x'.bordism.comp y.bordism).carrier := G'.inr
  have hlc : Continuous left := G.continuous_inl
  have hlc' : Continuous left' := G'.continuous_inl
  -- the decompositions of the two composites
  let E₀ : FramedLink (collarModel 2) x.bordism.carrier := FramedLink.emptyLink _ _
  let E₀' : FramedLink (collarModel 2) x'.bordism.carrier := FramedLink.emptyLink _ _
  let W₀ := (x.withLink E₀ fun i _ => (i : Fin 0).elim0).comp y
  let W₀' := (x'.withLink E₀' fun i _ => (i : Fin 0).elim0).comp y
  obtain ⟨n, A, e, hA, hAd, hAu⟩ : ∃ (n : ℕ) (A : Fin n → ClosedOrientedManifold 3)
      (e : ∀ l, (A l).carrier → (x.bordism.comp y.bordism).carrier),
      (∀ l, ConnectedSpace (A l).carrier ∧ Injective (e l) ∧
        IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (e l) ∧
        IsOrientationPreserving (A l).orientation (x.bordism.comp y.bordism).orientation (e l)) ∧
      Pairwise (onFun Disjoint fun l => range (e l)) ∧ (⋃ l, range (e l)) = univ := by
    obtain ⟨n, A, e, -, -, h1, h2, h3, -, -, -⟩ := hθ W₀
    exact ⟨n, A, e, h1, h2, h3⟩
  obtain ⟨K, -, hK, -, -⟩ := LinkedBordism.IsThetaValue.exists_links (W := W₀) (M := A) (f := e)
    hA hAd hAu (hθ W₀)
  obtain ⟨n', B, χ, hB, hBu⟩ : ∃ (n : ℕ) (B : Fin n → ClosedOrientedManifold 3)
      (χ : ∀ l, (B l).carrier → (x'.bordism.comp y.bordism).carrier),
      (∀ l, ConnectedSpace (B l).carrier ∧ Injective (χ l) ∧
        IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (χ l) ∧
        IsOrientationPreserving (B l).orientation (x'.bordism.comp y.bordism).orientation (χ l)) ∧
      (⋃ l, range (χ l)) = univ := by
    obtain ⟨n, B, χ, -, -, h1, -, h3, -, -, -⟩ := hθ W₀'
    exact ⟨n, B, χ, h1, h3⟩
  obtain ⟨w₀, hw₀⟩ : (coresExterior τ).Nonempty := (dense_compl_iUnion_coreCircle
    fun i => (h.gluing.link.tube i).isOpenEmbedding).nonempty
  obtain ⟨l₀, hl₀⟩ := mem_iUnion.1 (hAu.ge (mem_univ (left w₀)))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := l₀.2; omega⟩
  obtain ⟨l₁, hl₁⟩ := mem_iUnion.1 (hBu.ge (mem_univ (left' (ψ w₀))))
  have hclA : ∀ l, IsClopen (range (e l)) := fun l =>
    ⟨(isCompact_range (hA l).2.2.1.contMDiff.continuous).isClosed, (hA l).2.2.1.isOpen_range⟩
  have hclB : ∀ l, IsClopen (range (χ l)) := fun l =>
    ⟨(isCompact_range (hB l).2.2.1.contMDiff.continuous).isClosed, (hB l).2.2.1.isOpen_range⟩
  have hr : range left ⊆ range (e l₀) := (isPreconnected_range hlc).subset_isClopen (hclA l₀)
    ⟨_, mem_range_self w₀, hl₀⟩
  have hr' : range left' ⊆ range (χ l₁) := (isPreconnected_range hlc').subset_isClopen (hclB l₁)
    ⟨_, mem_range_self (ψ w₀), hl₁⟩
  obtain ⟨hAc, hei, hed, heo⟩ := hA l₀
  obtain ⟨hBc, hχi, hχd, hχo⟩ := hB l₁
  have hinv : ∀ w ∈ range (e l₀), _ := fun w hw =>
    isLocalDiffeomorphAt_and_preservesOrientationAt_invFun hei hed heo hw
  have hinv' : ∀ w ∈ range (χ l₁), _ := fun w hw =>
    isLocalDiffeomorphAt_and_preservesOrientationAt_invFun hχi hχd hχo hw
  -- the gluing map of the composites off the cores
  let U := coresExterior (x.bordism.compTubes y.bordism τ)
  have hUo : IsOpen U := h'.gluing.link.isEmbeddedTubeFamily.isOpen_coresExterior
  have hψs : ∀ w ∈ U, ContMDiffAt (collarModel 2) (collarModel 2) ∞ ψ' w := fun w hw =>
    h'.gluing.contMDiffOn.contMDiffAt (hUo.mem_nhds hw)
  have hψd : ∀ w ∈ U, MDifferentiableAt (collarModel 2) (collarModel 2) ψ' w := fun w hw =>
    (hψs w hw).mdifferentiableAt (by simp)
  have hψo : ∀ w ∈ U, PreservesOrientationAt (x.bordism.comp y.bordism).orientation
      (x'.bordism.comp y.bordism).orientation ψ' w := fun w hw =>
    h'.gluing.orientation w fun i hi => hw (mem_iUnion.2 ⟨i, hi⟩)
  have hleftU : ∀ {w : x.bordism.carrier}, w ∈ coresExterior τ → left w ∈ U := fun {w} hw hc => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
    exact hw (mem_iUnion.2 ⟨i, z, G.inl_injective hz⟩)
  have hrightU : ∀ v, right v ∈ U := fun v hc => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
    exact G.inl_ne_inr (x.bordism.tube_mem_away₁ h.range_subset y.bordism i (z, 0)) hz
  -- a point off the first component is a point of the test, carried off the second component
  have hout : ∀ w ∉ range left, w ∈ U ∧ ψ' w ∉ range left' := fun w hw => by
    obtain ⟨u, hu⟩ | ⟨v, hv⟩ := G.exists_inl_or_inr w
    · exact absurd ⟨u, hu⟩ hw
    · subst hv
      refine ⟨hrightU v, fun ⟨u, hu⟩ => hw ?_⟩
      obtain ⟨s, -, hv⟩ := G'.inl_eq_inr_iff.1 (hu.trans (hinr v))
      exact ⟨_, (G.inl_collar_zero s).trans (congrArg G.inr hv.symm)⟩
  have hother : ∀ j z, e (l₀.succAbove j) z ∉ range left := fun j z hz =>
    disjoint_left.1 (hAd (Fin.succAbove_ne l₀ j)) (mem_range_self z) (hr hz)
  have hBm : BoundarylessManifold (collarModel 2) (x'.bordism.comp y.bordism).carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty <|
      (x'.bordism.comp y.bordism).boundary_eq.trans
        (union_empty_iff.mpr ⟨eq_empty_of_forall_notMem fun _ ⟨s, _, _⟩ => isEmptyElim s.1,
          eq_empty_of_forall_notMem fun _ ⟨s, _, _⟩ => isEmptyElim s.1⟩)
  let k : ∀ j, (A (l₀.succAbove j)).carrier → (x'.bordism.comp y.bordism).carrier :=
    fun j => ψ' ∘ e (l₀.succAbove j)
  have hkU : ∀ j z, e (l₀.succAbove j) z ∈ U := fun j z => (hout _ (hother j z)).1
  have hk : ∀ j, ConnectedSpace (A (l₀.succAbove j)).carrier ∧ Injective (k j) ∧
      IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (k j) ∧
      IsOrientationPreserving (A (l₀.succAbove j)).orientation
        (x'.bordism.comp y.bordism).orientation (k j) := fun j => by
    obtain ⟨hc, hi, hd, ho⟩ := hA (l₀.succAbove j)
    have hki : Injective (k j) := fun z z' e' =>
      hi (h'.gluing.injOn (hkU j z) (hkU j z') e')
    have hko : IsOrientationPreserving (A (l₀.succAbove j)).orientation
        (x'.bordism.comp y.bordism).orientation (k j) := fun z =>
      (hψo _ (hkU j z)).comp (f := e (l₀.succAbove j)) (ho z) (hψd _ (hkU j z))
        (hd.mdifferentiable (by simp) z)
    have hks : ContMDiff (𝓡 3) (collarModel 2) ∞ (k j) := fun z =>
      (hψs _ (hkU j z)).comp z (hd.contMDiff z)
    exact ⟨hc, hki, fun z => isLocalDiffeomorphAt_of_injOn isOpen_univ hks.contMDiffOn
      hki.injOn (fun u _ => PreservesOrientation.bijective (E := EuclideanSpace ℝ (Fin 3))
        (F := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) (hko u)) (mem_univ z), hko⟩
  have hkd : ∀ j, Disjoint (range (χ l₁)) (range (k j)) := fun j => by
    refine disjoint_left.2 fun w hw hw' => ?_
    have := (hk j).1
    have hsub := (isPreconnected_range hχd.contMDiff.continuous).subset_isClopen
      ⟨(isCompact_range (hk j).2.2.1.contMDiff.continuous).isClosed,
        (hk j).2.2.1.isOpen_range⟩ ⟨w, hw, hw'⟩
    obtain ⟨z, hz⟩ := hsub hl₁
    exact (hout _ (hother j z)).2 ⟨ψ w₀, hz.symm⟩
  have hkk : ∀ {j j'}, j ≠ j' → Disjoint (range (k j)) (range (k j')) := fun {j j'} hne =>
    disjoint_left.2 fun w ⟨z, hz⟩ ⟨z', hz'⟩ =>
      disjoint_left.1 (hAd fun he => hne (Fin.succAbove_right_injective he)) (mem_range_self z)
        ⟨z', h'.gluing.injOn (hkU j' z') (hkU j z) (hz'.trans hz.symm)⟩
  -- the surgery between the two components
  let T : ι → Circle × ℂ → (A l₀).carrier := fun i =>
    invFun (e l₀) ∘ x.bordism.compTubes y.bordism τ i
  let ρ : ι → Circle × ℂ → (B l₁).carrier := fun i =>
    invFun (χ l₁) ∘ x'.bordism.compTubes y.bordism σ i
  have hTr : ∀ i, range (x.bordism.compTubes y.bordism τ i) ⊆ range (e l₀) := fun i =>
    (range_comp_subset_range _ _).trans hr
  have hρr : ∀ i, range (x'.bordism.compTubes y.bordism σ i) ⊆ range (χ l₁) := fun i =>
    (range_comp_subset_range _ _).trans hr'
  have heT : ∀ i, e l₀ ∘ T i = x.bordism.compTubes y.bordism τ i := fun i =>
    funext fun q => invFun_eq (hTr i (mem_range_self q))
  have hχρ : ∀ i q, χ l₁ (ρ i q) = x'.bordism.compTubes y.bordism σ i q := fun i q =>
    invFun_eq (hρr i (mem_range_self q))
  have hTU : ∀ {z}, z ∈ coresExterior T ↔ e l₀ z ∈ U := fun {z} => by
    refine not_congr ⟨fun hc => ?_, fun hc => ?_⟩
    all_goals obtain ⟨i, s, hs⟩ := mem_iUnion.1 hc
    all_goals refine mem_iUnion.2 ⟨i, s, ?_⟩
    · exact (congrFun (heT i) (s, 0)).symm.trans (congrArg (e l₀) hs)
    · exact hei ((congrFun (heT i) (s, 0)).trans hs)
  have hT : IsFramedLinkTubes (A l₀).orientation T := by
    refine ⟨fun i => (h'.gluing.link.tube i).comp_of_range_subset (hTr i)
      (fun u hu v hv huv => ?_) (fun u hu => (hinv u hu).1) (fun u hu => (hinv u hu).2),
      fun i j hij => disjoint_left.2 fun z ⟨q, hq⟩ ⟨q', hq'⟩ =>
        disjoint_left.1 (h'.gluing.link.disjoint hij)
          ⟨q, (congrFun (heT i) q).symm.trans (congrArg (e l₀) hq)⟩
          ⟨q', (congrFun (heT j) q').symm.trans (congrArg (e l₀) hq')⟩,
      h.gluing.link.finite⟩
    exact (invFun_eq hu).symm.trans ((congrArg (e l₀) huv).trans (invFun_eq hv))
  let φ : (A l₀).carrier → (B l₁).carrier := fun z => invFun (χ l₁) (ψ' (e l₀ z))
  have hUχ : ∀ z ∈ coresExterior T, ψ' (e l₀ z) ∈ range (χ l₁) := by
    obtain ⟨z₀, hz₀⟩ := hr (mem_range_self w₀)
    have hz₀T : z₀ ∈ coresExterior T := hTU.2 (hz₀ ▸ hleftU hw₀)
    intro z hz
    refine ((hT.isPathConnected_compl_cores hz₀T).isConnected.isPreconnected.image _
      (fun u hu => ((hψs _ (hTU.1 hu)).continuousAt.comp
        hed.contMDiff.continuous.continuousAt).continuousWithinAt)).subset_isClopen (hclB l₁)
        ⟨_, mem_image_of_mem _ hz₀T, ?_⟩ (mem_image_of_mem _ hz)
    show ψ' (e l₀ z₀) ∈ range (χ l₁)
    rw [hz₀]
    exact hr' ⟨ψ w₀, (hinl w₀ hw₀).symm⟩
  have hχφ : ∀ z ∈ coresExterior T, χ l₁ (φ z) = ψ' (e l₀ z) := fun z hz => invFun_eq (hUχ z hz)
  have hcases : ∀ w, w ∈ range (e l₀) ∨ ∃ j z, e (l₀.succAbove j) z = w := fun w => by
    obtain ⟨l, z, rfl⟩ := mem_iUnion.1 (hAu.ge (mem_univ w))
    rcases Fin.eq_self_or_eq_succAbove l₀ l with rfl | ⟨j, rfl⟩
    exacts [.inl (mem_range_self z), .inr ⟨j, z, rfl⟩]
  have hφs : ∀ z ∈ coresExterior T, ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ z := fun z hz =>
    ((hinv' _ (hUχ z hz)).1.contMDiffAt.comp z
      ((hψs _ (hTU.1 hz)).comp z (hed.contMDiff z)))
  have hψe : ∀ z ∈ coresExterior T, PreservesOrientationAt (A l₀).orientation
      (x'.bordism.comp y.bordism).orientation (ψ' ∘ e l₀) z := fun z hz =>
    (hψo _ (hTU.1 hz)).comp (heo z) (hψd _ (hTU.1 hz)) (hed.mdifferentiable (by simp) z)
  have hgl : IsFramedSurgeryGluing (A l₀).orientation (B l₁).orientation T ρ φ := by
    have hρd : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (ρ i) := fun i q =>
      (h'.gluing.newTube_isLocalDiffeomorph i q).comp _ _
        (hinv' _ (hρr i (mem_range_self q))).1
    refine { link := hT, newTube_isOpenEmbedding := fun i => ?_,
             newTube_isLocalDiffeomorph := hρd, newTube_disjoint := fun i j hij => ?_,
             contMDiffOn := fun z hz => (hφs z hz).contMDiffWithinAt, injOn := ?_,
             image_compl := ?_, orientation := fun z hz => ?_, gluing := fun i s u hu => ?_ }
    · exact .of_continuous_injective_isOpenMap (hρd i).contMDiff.continuous (fun q q' hq =>
        (h'.gluing.newTube_isOpenEmbedding i).injective
          ((hχρ i q).symm.trans ((congrArg (χ l₁) hq).trans (hχρ i q')))) (hρd i).isOpenMap
    · refine disjoint_left.2 fun z ⟨s, hs⟩ ⟨s', hs'⟩ =>
        absurd (show χ l₁ z ∈ coreCircle (x'.bordism.compTubes y.bordism σ j) from ⟨s', ?_⟩)
          (disjoint_left.1 (h'.gluing.newTube_disjoint hij)
            (show χ l₁ z ∈ coreCircle (x'.bordism.compTubes y.bordism σ i) from ⟨s, ?_⟩))
      · exact (hχρ j _).symm.trans (congrArg _ hs')
      · exact (hχρ i _).symm.trans (congrArg _ hs)
    · intro z hz z' hz' hzz'
      exact hei (h'.gluing.injOn (hTU.1 hz) (hTU.1 hz')
        (((hχφ z hz).symm.trans (congrArg _ hzz')).trans (hχφ z' hz')))
    · ext w
      refine ⟨?_, fun hw => ?_⟩
      · rintro ⟨z, hz, rfl⟩ hc
        obtain ⟨i, s, hs⟩ := mem_iUnion.1 hc
        refine h'.gluing.image_compl.subset (mem_image_of_mem ψ' (hTU.1 hz))
          (mem_iUnion.2 ⟨i, s, ?_⟩)
        exact (hχρ i _).symm.trans ((congrArg (χ l₁) hs).trans (hχφ z hz))
      · obtain ⟨u, hu, hu'⟩ := h'.gluing.image_compl.superset
          (show χ l₁ w ∈ coresExterior (x'.bordism.compTubes y.bordism σ) from fun hc => by
            obtain ⟨i, s, hs⟩ := mem_iUnion.1 hc
            exact hw (mem_iUnion.2 ⟨i, s, hχi ((hχρ i _).trans hs)⟩))
        rcases hcases u with ⟨z, rfl⟩ | ⟨j, z, rfl⟩
        · exact ⟨z, hTU.2 hu, hχi ((hχφ z (hTU.2 hu)).trans hu')⟩
        · exact (disjoint_left.1 (hkd j) (mem_range_self w) ⟨z, hu'⟩).elim
    · have hz' : z ∈ coresExterior T := fun hc =>
        let ⟨i, hi⟩ := mem_iUnion.1 hc; hz i hi
      exact (hinv' _ (hUχ z hz')).2.comp (f := ψ' ∘ e l₀) (hψe z hz')
        ((hinv' _ (hUχ z hz')).1.mdifferentiableAt (by simp))
        ((hψd _ (hTU.1 hz')).comp z (hed.mdifferentiable (by simp) z))
    · show invFun (χ l₁) (ψ' ((e l₀ ∘ T i) (s, u))) = _
      rw [heT i, h'.gluing.gluing i s u hu]
      rfl
  -- the first filling in its component, and the link of the test
  have hfint : ∀ z, (collarModel 2).IsInteriorPoint (f z) :=
    x.isInteriorPoint_of_embedding hf hfo
  have haway : ∀ z, f z ∈ G.away₁ := fun z =>
    (LinkedBordism.notMem_zeroSections x.bordism (hfint z)).2
  let g : M → (A l₀).carrier := fun z => invFun (e l₀) (left (f z))
  have heg : e l₀ ∘ g = left ∘ f := funext fun z => invFun_eq (hr (mem_range_self (f z)))
  have hlfs : ∀ z, ContMDiffAt (𝓡 3) (collarModel 2) ∞ (left ∘ f) z := fun z =>
    (G.isLocalDiffeomorphAt_inl (haway z)).contMDiffAt.comp z (hf z)
  have hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g := fun z =>
    (hinv _ (hr (mem_range_self (f z)))).1.contMDiffAt.comp z (hlfs z)
  have hgi : Injective g := fun z z' hz =>
    hfi (G.inl_injective ((congrFun heg z).symm.trans
      ((congrArg (e l₀) hz).trans (congrFun heg z'))))
  have hgo : IsOrientationPreserving o (A l₀).orientation g := fun z => by
    refine (hinv _ (hr (mem_range_self (f z)))).2.comp (f := left ∘ f) ?_
      ((hinv _ (hr (mem_range_self (f z)))).1.mdifferentiableAt (by simp))
      ((hlfs z).mdifferentiableAt (by simp))
    exact PreservesOrientationAt.comp (g := left) (f := f)
      (G.preservesOrientationAt_inl (hc₁ := x.bordism.isOrientationPreserving_gluing₁ y.bordism)
        (hc₂ := x.bordism.isOrientationReversing_gluing₂ y.bordism) (haway z)) (hfo z)
      ((G.isLocalDiffeomorphAt_inl (haway z)).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
  let Y : Set (TangentBundle (collarModel 2) (x.bordism.comp y.bordism).carrier) :=
    tangentMap (collarModel 2) (collarModel 2) right '' y.link.support
  let F : Set (TangentBundle (𝓡 3) M) →
      Set (TangentBundle (collarModel 2) (x.bordism.comp y.bordism).carrier) := fun R =>
    tangentMap (collarModel 2) (collarModel 2) left ''
      (tangentMap (𝓡 3) (collarModel 2) f '' R) ∪ Y
  have hK' : ∀ l, (K l).support = tangentMap (𝓡 3) (collarModel 2) (e l) ⁻¹' Y := fun l => by
    refine (hK l).trans (congrArg _ ((LinkedBordism.support_comp _ y).trans ?_))
    refine union_eq_right.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 hv
    exact Fin.elim0 i
  have hint_y : ∀ v ∈ y.link.support, (collarModel 2).IsInteriorPoint v.proj := fun v hv =>
    y.link_subset_interior ⟨v, hv, rfl⟩
  have hKimage : ∀ {l z}, z ∈ (K l).image → e l z ∈ range right := fun {l z} hz => by
    obtain ⟨w, hw, rfl⟩ := hz
    rw [hK' l] at hw
    obtain ⟨v, -, hv⟩ := hw
    exact ⟨v.proj, congrArg Bundle.TotalSpace.proj hv⟩
  have hK₀ : Disjoint (K l₀).image (range g) := disjoint_left.2 fun z hz ⟨u, hu⟩ => by
    obtain ⟨v, hv⟩ := hKimage hz
    exact G.inl_ne_inr (haway u)
      ((congrFun heg u).symm.trans ((congrArg (e l₀) hu).trans hv.symm))
  have hKT : ∀ i, Disjoint (K l₀).image (range (T i)) := fun i => disjoint_left.2
    fun z hz ⟨q, hq⟩ => by
      obtain ⟨v, hv⟩ := hKimage hz
      exact G.inl_ne_inr (x.bordism.tube_mem_away₁ h.range_subset y.bordism i q)
        (((congrFun (heT i) q).symm.trans (congrArg (e l₀) hq)).trans hv.symm)
  have heti : ∀ l, Injective (tangentMap (𝓡 3) (collarModel 2) (e l)) := fun l =>
    injective_tangentMap (hA l).2.1 fun z =>
      (PreservesOrientation.bijective ((hA l).2.2.2 z)).injective
  have hFpre₀ : ∀ R, tangentMap (𝓡 3) (collarModel 2) (e l₀) ⁻¹' F R =
      tangentMap (𝓡 3) (𝓡 3) g '' R ∪ (K l₀).support := fun R => by
    refine preimage_union.trans ?_
    rw [hK' l₀]
    refine congrArg (· ∪ _) ?_
    rw [image_image, show (fun r => tangentMap (collarModel 2) (collarModel 2) left
        (tangentMap (𝓡 3) (collarModel 2) f r)) = fun r =>
          tangentMap (𝓡 3) (collarModel 2) (e l₀) (tangentMap (𝓡 3) (𝓡 3) g r) from
      funext fun r => by
        have hld : MDifferentiableAt (collarModel 2) (collarModel 2) left (f r.proj) :=
          (G.isLocalDiffeomorphAt_inl (haway r.proj)).mdifferentiableAt (by simp)
        rw [← tangentMap_comp_at r hld (hf.mdifferentiableAt (by simp)),
          ← tangentMap_comp_at r (hed.mdifferentiable (by simp) _)
            (hg.mdifferentiableAt (by simp)), heg],
      ← image_image, preimage_image_eq _ (heti l₀)]
  have hFpre : ∀ R j, tangentMap (𝓡 3) (collarModel 2) (e (l₀.succAbove j)) ⁻¹' F R =
      (K (l₀.succAbove j)).support := fun R j => by
    refine preimage_union.trans ?_
    rw [hK', union_eq_right]
    rintro r ⟨u, -, hu⟩
    exact (hother j r.proj ⟨u.proj, congrArg Bundle.TotalSpace.proj hu⟩).elim
  choose Φ hΦ using fun j => hlin (A (l₀.succAbove j)) (hA _).1
  let c : ℂ := ∏ j, Φ j (SkeinModule.mk _ ℂ a (K (l₀.succAbove j)))
  refine ⟨A l₀, B l₁, hAc, hBc, e l₀, χ l₁, T, ρ, φ, g, hg, hgi, hgo, K l₀, hK₀, c,
    ⟨hei, hed, heo⟩, ⟨hχi, hχd, hχo⟩, hgl, heT, hKT, hχφ, heg, ?_, ?_⟩
  · intro Φ' hΦ' L hL L' hL' hLL' K' hK''
    let A'' : Fin (m + 1) → ClosedOrientedManifold 3 :=
      Fin.cons (B l₁) fun j => A (l₀.succAbove j)
    let e'' : ∀ l, (A'' l).carrier → (x'.bordism.comp y.bordism).carrier :=
      Fin.cases (motive := fun l => (A'' l).carrier → (x'.bordism.comp y.bordism).carrier)
        (χ l₁) k
    have hA'' : ∀ l, ConnectedSpace (A'' l).carrier ∧ Injective (e'' l) ∧
        IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (e'' l) ∧
        IsOrientationPreserving (A'' l).orientation (x'.bordism.comp y.bordism).orientation
          (e'' l) := Fin.cases ⟨hBc, hχi, hχd, hχo⟩ hk
    have hd'' : Pairwise (onFun Disjoint fun l => range (e'' l)) := by
      intro l l' hne
      induction l using Fin.cases with
      | zero =>
        induction l' using Fin.cases with
        | zero => exact absurd rfl hne
        | succ j => exact hkd j
      | succ j =>
        induction l' using Fin.cases with
        | zero => exact (hkd j).symm
        | succ j' => exact hkk fun he => hne (congrArg Fin.succ he)
    have hu'' : (⋃ l, range (e'' l)) = univ := eq_univ_of_forall fun w => by
      by_cases hw : ∃ u ∈ U, ψ' u = w
      · obtain ⟨u, hu, rfl⟩ := hw
        rcases hcases u with ⟨z, rfl⟩ | ⟨j, z, rfl⟩
        · exact mem_iUnion.2 ⟨0, hUχ z (hTU.2 hu)⟩
        · exact mem_iUnion.2 ⟨j.succ, z, rfl⟩
      · obtain ⟨i, s, hs⟩ := mem_iUnion.1 (not_not.1 fun hc =>
          hw (h'.gluing.image_compl.superset hc))
        exact mem_iUnion.2 ⟨0, hρr i ⟨(s, 0), hs⟩⟩
    set W := (x'.withLink L' hL').comp y
    obtain ⟨Kv, v, hKv, hv, hval⟩ := LinkedBordism.IsThetaValue.exists_links (W := W) (M := A'')
      (f := e'') hA'' hd'' hu'' (hθ W)
    -- the link of the composite is carried over
    have hxo : IsOpen (coresExterior τ) := h.gluing.link.isEmbeddedTubeFamily.isOpen_coresExterior
    have hLU : ∀ r ∈ L.support, f r.proj ∈ coresExterior τ := fun r hr => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hr
      exact hL i t
    have hFU : ∀ r ∈ F L.support, r.proj ∈ U := by
      rintro _ (⟨_, ⟨r, hr, rfl⟩, rfl⟩ | ⟨r, -, rfl⟩)
      exacts [hleftU (hLU r hr), hrightU _]
    have hW : W.link.support =
        tangentMap (collarModel 2) (collarModel 2) ψ' '' F L.support := by
      refine (LinkedBordism.support_comp _ y).trans ?_
      rw [image_union, image_image]
      refine congrArg₂ _ ?_ ?_
      · refine ((congrArg _ hLL').trans (image_image _ _ _)).trans ?_
        rw [image_image, image_image]
        refine image_congr fun r hr => ?_
        set w := tangentMap (𝓡 3) (collarModel 2) f r
        have hw : w.proj ∈ coresExterior τ := hLU r hr
        have hwi : (collarModel 2).IsInteriorPoint w.proj := hfint r.proj
        have hψw : (collarModel 2).IsInteriorPoint (ψ w.proj) := by
          have hm : tangentMap (collarModel 2) (collarModel 2) ψ w ∈ L'.support :=
            hLL'.ge ⟨w, ⟨r, hr, rfl⟩, rfl⟩
          obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
          have hp : (L'.band i t).proj = ψ w.proj := congrArg Bundle.TotalSpace.proj ht
          exact hp ▸ hL' i t
        show tangentMap (collarModel 2) (collarModel 2) left'
          (tangentMap (collarModel 2) (collarModel 2) ψ w) =
          tangentMap (collarModel 2) (collarModel 2) ψ'
            (tangentMap (collarModel 2) (collarModel 2) left w)
        have hd' : MDifferentiableAt (collarModel 2) (collarModel 2) left' (ψ w.proj) :=
          (LinkedBordism.isLocalDiffeomorphAt_inl x'.bordism y.bordism hψw).mdifferentiableAt
            (by simp)
        have hd : MDifferentiableAt (collarModel 2) (collarModel 2) left w.proj :=
          (LinkedBordism.isLocalDiffeomorphAt_inl x.bordism y.bordism hwi).mdifferentiableAt
            (by simp)
        rw [← tangentMap_comp_at w hd'
            ((h.gluing.contMDiffOn.contMDiffAt (hxo.mem_nhds hw)).mdifferentiableAt (by simp)),
          ← tangentMap_comp_at w (hψd _ (hleftU hw)) hd]
        refine tangentMap_eq_of_eventuallyEq ?_
        filter_upwards [hxo.mem_nhds hw] with u hu using (hinl u hu).symm
      · show tangentMap (collarModel 2) (collarModel 2) right' '' y.link.support =
          tangentMap (collarModel 2) (collarModel 2) ψ' '' Y
        rw [image_image]
        refine image_congr fun r hr => ?_
        rw [← tangentMap_comp_at r (hψd _ (hrightU _))
          ((LinkedBordism.isLocalDiffeomorphAt_inr x.bordism y.bordism
            (hint_y r hr)).mdifferentiableAt (by simp))]
        exact congrArg (fun F => tangentMap (collarModel 2) (collarModel 2) F r)
          (funext fun v => (hinr v).symm)
    have hχti : Injective (tangentMap (𝓡 3) (collarModel 2) (χ l₁)) :=
      injective_tangentMap hχi fun z => (PreservesOrientation.bijective (hχo z)).injective
    have hlift : ∀ z, z.proj ∈ coresExterior T →
        tangentMap (𝓡 3) (collarModel 2) (χ l₁) (tangentMap (𝓡 3) (𝓡 3) φ z) =
          tangentMap (collarModel 2) (collarModel 2) ψ'
            (tangentMap (𝓡 3) (collarModel 2) (e l₀) z) := fun z hz => by
      rw [← tangentMap_comp_at z (hχd.mdifferentiable (by simp) _)
          ((hφs _ hz).mdifferentiableAt (by simp)),
        ← tangentMap_comp_at z (hψd _ (hTU.1 hz)) (hed.mdifferentiable (by simp) _)]
      refine tangentMap_eq_of_eventuallyEq ?_
      filter_upwards [hT.isEmbeddedTubeFamily.isOpen_coresExterior.mem_nhds hz] with u hu
        using hχφ u hu
    -- the values of the components
    have h0 : v 0 = Φ' (SkeinModule.mk _ ℂ a K') := by
      refine (hΦ' (Kv 0) _ (hv 0)).trans (congrArg Φ' (SkeinModule.mk_eq_mk_of_isIsotopic
        (FramedLink.isIsotopic_of_support_eq ?_)))
      rw [hK'', ← hFpre₀]
      refine ((hKv 0).trans (congrArg _ hW)).trans ?_
      ext r
      constructor
      · rintro ⟨w, hw, hwr⟩
        rcases hcases w.proj with ⟨z, hz⟩ | ⟨j, z, hz⟩
        · obtain ⟨z', rfl⟩ : w ∈ range (tangentMap (𝓡 3) (collarModel 2) (e l₀)) := by
            obtain ⟨p, u⟩ := w
            obtain rfl : e l₀ z = p := hz
            obtain ⟨u', hu'⟩ := (PreservesOrientation.bijective (heo z)).surjective u
            exact ⟨⟨z, u'⟩, congrArg (Bundle.TotalSpace.mk _) hu'⟩
          refine ⟨z', hw, hχti ((hlift z' (hTU.2 ?_)).trans hwr)⟩
          exact hFU _ hw
        · exact (disjoint_left.1 (hkd j) ⟨r.proj, rfl⟩
            ⟨z, (congrArg ψ' hz).trans (congrArg Bundle.TotalSpace.proj hwr)⟩).elim
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, hz, (hlift z (hTU.2 (hFU _ hz))).symm⟩
    have hj : ∀ j, v (Fin.succ j) = Φ j (SkeinModule.mk _ ℂ a (K (l₀.succAbove j))) := fun j => by
      let Kj : FramedLink (𝓡 3) (A (l₀.succAbove j)).carrier := Kv (Fin.succ j)
      refine (hΦ j Kj (v (Fin.succ j)) (hv (Fin.succ j))).trans (congrArg (Φ j)
        (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)))
      rw [← hFpre L.support j]
      refine (show Kj.support = _ from hKv (Fin.succ j)).trans ?_
      show tangentMap (𝓡 3) (collarModel 2) (k j) ⁻¹' W.link.support = _
      rw [hW]
      ext r
      have hkr : tangentMap (𝓡 3) (collarModel 2) (k j) r =
          tangentMap (collarModel 2) (collarModel 2) ψ'
            (tangentMap (𝓡 3) (collarModel 2) (e (l₀.succAbove j)) r) :=
        tangentMap_comp_at r (hψd _ (hkU j r.proj)) ((hA _).2.2.1.mdifferentiable (by simp) _)
      refine ⟨fun ⟨w, hw, hwr⟩ => ?_, fun hr => ⟨_, hr, hkr.symm⟩⟩
      show tangentMap (𝓡 3) (collarModel 2) (e (l₀.succAbove j)) r ∈ F L.support
      have hwr' : tangentMap (collarModel 2) (collarModel 2) ψ' w = _ := hwr.trans hkr
      have hp : w.proj = e (l₀.succAbove j) r.proj := h'.gluing.injOn (hFU w hw) (hkU j r.proj)
        (congrArg Bundle.TotalSpace.proj hwr')
      convert hw using 1
      obtain ⟨p, u⟩ := w
      subst hp
      exact Bundle.TotalSpace.ext rfl (heq_of_eq ((PreservesOrientation.bijective
        (hψo _ (hkU j r.proj))).injective (eq_of_heq (Bundle.TotalSpace.mk.inj hwr').2)).symm)
    rw [hval, Fin.prod_univ_succ, h0, Finset.prod_congr rfl fun j _ => hj j,
      show W.weight = (x'.comp y.toWeightedBordism).weight from rfl]
    ring
  · intro Φ₀ hΦ₀ q hq z
    suffices key : (bhmvSpace.evaluate θ y).comp (q.comp (SkeinModule.map ℂ a hf hfi hfo)) =
        (LinkDiagram.bhmvKappa p a ^ (x.comp y.toWeightedBordism).weight * c) •
          Φ₀.comp (SkeinModule.unionMap ℂ a hg hgi hgo (K l₀) hK₀) from
      LinearMap.congr_fun key z
    refine SkeinModule.hom_ext fun Z => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, x.skeinVector_map_mk hf hfi hfo q hq,
      bhmvSpace.evaluate_vector, LinearMap.smul_apply, LinearMap.comp_apply,
      SkeinModule.unionMap_mk, smul_eq_mul]
    set W := (x.withLink (Z.map hf hfi hfo.injective_mfderiv)
      fun _ _ => x.isInteriorPoint_of_embedding hf hfo _).comp y
    obtain ⟨Kv, v, hKv, hv, hval⟩ := LinkedBordism.IsThetaValue.exists_links (W := W) (M := A)
      (f := e) hA hAd hAu (hθ W)
    have hW : W.link.support = F Z.support := (LinkedBordism.support_comp _ y).trans
      (congrArg (tangentMap (collarModel 2) (collarModel 2) left '' · ∪ Y)
        (FramedLink.support_map Z hf hfi hfo.injective_mfderiv))
    have hv₀ : v l₀ = Φ₀ (SkeinModule.mk _ ℂ a ((Z.map hg hgi hgo.injective_mfderiv).union (K l₀)
        (Z.disjoint_image_map hg hgi hgo.injective_mfderiv hK₀))) := by
      refine (hΦ₀ (Kv l₀) _ (hv l₀)).trans (congrArg Φ₀ (SkeinModule.mk_eq_mk_of_isIsotopic
        (FramedLink.isIsotopic_of_support_eq ?_)))
      rw [FramedLink.support_union, FramedLink.support_map, ← hFpre₀]
      exact (hKv l₀).trans (congrArg _ hW)
    have hj : ∀ j, v (l₀.succAbove j) = Φ j (SkeinModule.mk _ ℂ a (K (l₀.succAbove j))) :=
      fun j => (hΦ j _ _ (hv _)).trans (congrArg (Φ j) (SkeinModule.mk_eq_mk_of_isIsotopic
        (FramedLink.isIsotopic_of_support_eq
          (((hKv _).trans (congrArg _ hW)).trans (hFpre Z.support j)))))
    rw [hval, Fin.prod_univ_succAbove v l₀, hv₀, Finset.prod_congr rfl fun j _ => hj j,
      show W.weight = (x.comp y.toWeightedBordism).weight from rfl]
    ring

end WeightedBordism

end Canon

end
