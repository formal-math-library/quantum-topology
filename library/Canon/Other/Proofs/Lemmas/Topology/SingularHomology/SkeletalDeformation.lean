import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.DeformedChains
import Canon.Other.Proofs.Lemmas.Topology.SphereFilling

/-!
# Compatible families of simplices and the deformation of the skeleton

For a family of index sets with face maps, singular simplices or homotopies compatible with the
faces are built degree by degree from fillers of the boundary of one simplex. Such a family gives a
map to singular chains that commutes with the boundary, and homotopies give a chain homotopy. As
an application, when `π_p` vanishes for `0 < p < N` every singular simplex is deformed, compatibly
with faces, to one that is constant on all points with at most `N` non-zero weights.

## Main statements

* `Canon.exists_simplex_of_faces`, `Canon.exists_homotopy_between_of_faces`
* `Canon.exists_compatible_family`
* `Canon.singularBoundary_simplexLift`, `Canon.singularBoundary_sweptLift`
* `Canon.exists_skeletal_deformation`
-/

noncomputable section

open Finsupp Set
open scoped Topology Topology.Homotopy

namespace Canon

variable {X : Type} [TopologicalSpace X] {Z : Type*} [TopologicalSpace Z] {n : ℕ}

/-- Maps on the facets, with a parameter, agree where the facets meet. -/
def IsFaceCoherent (F : Fin (n + 2) → C(ClosedSimplex n × Z, X)) : Prop :=
  ∀ i j s s', facetInclusion i s = facetInclusion j s' → ∀ z, F i (s, z) = F j (s', z)

/-- Face maps on index sets satisfy the identities of the faces of simplices. -/
def IsFaceSystem {A : ℕ → Type*} (d : ∀ p, A (p + 1) → Fin (p + 2) → A p) : Prop :=
  ∀ p a i j k l, Fin.succAbove i ∘ Fin.succAbove k = Fin.succAbove j ∘ Fin.succAbove l →
    d p (d (p + 1) a i) k = d p (d (p + 1) a j) l

theorem facetInclusion_facetInclusion (i : Fin (n + 3)) (k : Fin (n + 2)) (s : ClosedSimplex n) :
    facetInclusion i (facetInclusion k s) = stdSimplex.map (i.succAbove ∘ k.succAbove) s :=
  stdSimplex.map_comp_apply ..

/-- The faces of singular simplices satisfy the identities of faces. -/
theorem isFaceSystem_face :
    IsFaceSystem (A := fun p => SingularSimplex X p) fun _ σ i => σ.face i :=
  fun p σ i j k l h => ContinuousMap.ext fun s => by
    show σ (facetInclusion i (facetInclusion k s)) = σ (facetInclusion j (facetInclusion l s))
    rw [facetInclusion_facetInclusion, facetInclusion_facetInclusion, h]

theorem succAbove_comp_eq {i j : Fin (n + 3)} {k l : Fin (n + 2)} (hk : i.succAbove k = j)
    (hl : j.succAbove l = i) : i.succAbove ∘ k.succAbove = j.succAbove ∘ l.succAbove := by
  refine ((i.strictMono_succAbove.comp k.strictMono_succAbove).range_inj
    (j.strictMono_succAbove.comp l.strictMono_succAbove)).1 ?_
  have hij : i ≠ j := fun h => Fin.succAbove_ne i k (hk.trans h.symm)
  ext v
  simp only [mem_range, Function.comp_apply]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq
      (show i.succAbove (k.succAbove a) ≠ j from
        hk ▸ fun h => Fin.succAbove_ne k a (Fin.succAbove_right_injective h))
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq
      (show b ≠ l from fun h => Fin.succAbove_ne i (k.succAbove a) (hb.symm.trans (h ▸ hl)))
    exact ⟨c, hb⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq
      (show j.succAbove (l.succAbove a) ≠ i from
        hl ▸ fun h => Fin.succAbove_ne l a (Fin.succAbove_right_injective h))
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq
      (show b ≠ k from fun h => Fin.succAbove_ne j (l.succAbove a) (hb.symm.trans (h ▸ hk)))
    exact ⟨c, hb⟩

/-- The two facets of an edge do not meet. -/
theorem isFaceCoherent_zero (F : Fin 2 → C(ClosedSimplex 0 × Z, X)) : IsFaceCoherent F := by
  intro i j s s' h z
  obtain rfl : i = j := by
    by_contra hij
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij
    have h1 := congrArg (fun t : ClosedSimplex 1 => t i) h
    simp only [facetInclusion_apply_self] at h1
    rw [← hl, facetInclusion_apply_succAbove, Subsingleton.elim l 0] at h1
    have h2 := stdSimplex.sum_eq_one s'
    rw [Fin.sum_univ_one] at h2
    exact zero_ne_one (h1.trans h2)
  rw [injective_facetInclusion i h]

/-- Maps on the facets that agree on their common facets are coherent. -/
theorem isFaceCoherent_of_face {F : Fin (n + 3) → C(ClosedSimplex (n + 1) × Z, X)}
    (h : ∀ i j k l, Fin.succAbove i ∘ Fin.succAbove k = Fin.succAbove j ∘ Fin.succAbove l →
      ∀ s z, F i (facetInclusion k s, z) = F j (facetInclusion l s, z)) :
    IsFaceCoherent F := by
  intro i j s s' e z
  rcases eq_or_ne i j with rfl | hij
  · rw [injective_facetInclusion i e]
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij
  obtain ⟨s₀, rfl⟩ := exists_facetInclusion_eq (t := s) (i := k)
    (by rw [← facetInclusion_apply_succAbove i, hk, e, facetInclusion_apply_self])
  obtain ⟨s₁, rfl⟩ := exists_facetInclusion_eq (t := s') (i := l)
    (by rw [← facetInclusion_apply_succAbove j, hl, ← e, facetInclusion_apply_self])
  have hc := succAbove_comp_eq hk hl
  have h01 :
      facetInclusion i (facetInclusion k s₀) = facetInclusion i (facetInclusion k s₁) := by
    rw [e, facetInclusion_facetInclusion, facetInclusion_facetInclusion, hc]
  rw [injective_facetInclusion k (injective_facetInclusion i h01)]
  exact h i j k l hc s₁ z

/-- Coherent maps on the facets are one map on the frontier. -/
theorem exists_frontier_map {F : Fin (n + 2) → C(ClosedSimplex n × Z, X)}
    (hF : IsFaceCoherent F) :
    ∃ f : C(simplexFrontier (n + 1) × Z, X), ∀ i s z,
      f (⟨facetInclusion i s, i, facetInclusion_apply_self i s⟩, z) = F i (s, z) := by
  classical
  have hex : ∀ t : simplexFrontier (n + 1), ∃ q : Fin (n + 2) × ClosedSimplex n,
      facetInclusion q.1 q.2 = t.1 := fun t =>
    let ⟨i, hi⟩ := t.2
    let ⟨s, hs⟩ := exists_facetInclusion_eq hi
    ⟨(i, s), hs⟩
  choose q hq using hex
  let Ψ : Fin (n + 2) → ClosedSimplex n × Z → simplexFrontier (n + 1) × Z := fun i =>
    Prod.map (fun s => ⟨facetInclusion i s, i, facetInclusion_apply_self i s⟩) id
  let f : simplexFrontier (n + 1) × Z → X := fun p => F (q p.1).1 ((q p.1).2, p.2)
  have hf : ∀ i p, f (Ψ i p) = F i p := fun i p => hF _ _ _ _ (hq _) p.2
  have hΨ : ∀ i, Topology.IsClosedEmbedding (Ψ i) := fun i =>
    ((Continuous.subtype_mk (map_continuous (facetInclusion i)) _).isClosedEmbedding
      fun s t h => injective_facetInclusion i (congrArg Subtype.val h)).prodMap .id
  refine ⟨⟨f, ?_⟩, fun i s z => hf i (s, z)⟩
  refine (locallyFinite_of_finite fun i => range (Ψ i)).continuous (eq_univ_of_forall fun p =>
    mem_iUnion.2 ⟨(q p.1).1, ((q p.1).2, p.2), Prod.ext (Subtype.ext (hq _)) rfl⟩)
    (fun i => (hΨ i).isClosed_range) fun i => ?_
  rw [← image_univ, (hΨ i).isInducing.continuousOn_image_iff, continuousOn_univ]
  exact (F i).continuous.congr fun p => (hf i p).symm

/-- Homotopies of the facets that start at the faces and agree where the facets meet extend to the
simplex. -/
theorem exists_homotopy_of_faces (σ : SingularSimplex X (n + 1))
    {F : Fin (n + 2) → C(ClosedSimplex n × unitInterval, X)} (hF : IsFaceCoherent F)
    (h₀ : ∀ i s, F i (s, 0) = σ.face i s) :
    ∃ G : C(ClosedSimplex (n + 1) × unitInterval, X),
      (∀ t, G (t, 0) = σ t) ∧ ∀ i s u, G (facetInclusion i s, u) = F i (s, u) := by
  obtain ⟨f, hf⟩ := exists_frontier_map hF
  classical
  exact exists_simplexHomotopy σ F
    (fun t u => if h : t ∈ simplexFrontier (n + 1) then f (⟨t, h⟩, u) else σ t) h₀
    fun i s _ u => by
      have h : facetInclusion i s ∈ simplexFrontier (n + 1) :=
        ⟨i, facetInclusion_apply_self i s⟩
      rw [dif_pos h]
      exact (hf i s u).symm

/-- The frontier of the simplex goes to the frontier of the corner simplex. -/
theorem mem_frontier_cornerSimplex_iff (x : ClosedSimplex (n + 1)) :
    (stdSimplexHomeomorphCorner x).1 ∈ frontier (cornerSimplex (n + 1)) ↔
      x ∈ simplexFrontier (n + 1) := by
  rw [isClosed_cornerSimplex.frontier_eq]
  have hsum : x.1 0 + ∑ i : Fin (n + 1), x.1 i.succ = 1 := by
    rw [← Fin.sum_univ_succ]
    exact x.2.2
  have hy : ∀ i : Fin (n + 1), (stdSimplexHomeomorphCorner x).1 i = x.1 i.succ := fun i => by
    simp [stdSimplexHomeomorphCorner]
  simp only [mem_sdiff, Subtype.coe_prop, true_and, mem_interior_cornerSimplex_iff, hy]
  constructor
  · intro h
    by_contra hne
    simp only [simplexFrontier, mem_ofPred_eq, not_exists] at hne
    exact h ⟨fun i => (x.2.1 _).lt_of_ne' (hne _), by
      have := (x.2.1 0).lt_of_ne' (hne 0); linarith⟩
  · rintro ⟨v, hv⟩ ⟨h1, h2⟩
    refine Fin.cases ?_ (fun i (hi : x.1 i.succ = 0) => (h1 i).ne' hi) v hv
    intro (h0 : x.1 0 = 0)
    linarith

/-- Coherent faces through a point at which `π_n` vanishes are the faces of a simplex. -/
theorem exists_simplex_of_faces [NeZero n] {x₀ : X} (hπ : Subsingleton (π_ n X x₀))
    (F : Fin (n + 2) → SingularSimplex X n)
    (hF : ∀ i j s s', facetInclusion i s = facetInclusion j s' → F i s = F j s')
    (hx : ∃ i s, F i s = x₀) : ∃ σ : SingularSimplex X (n + 1), ∀ i, σ.face i = F i := by
  obtain ⟨f, hf⟩ := exists_frontier_map (Z := PUnit.{1})
    (F := fun i => (F i).comp ContinuousMap.fst) fun i j s s' h _ => hF i j s s' h
  let e := stdSimplexHomeomorphCorner (n := n + 1)
  have hfr := isClosed_cornerSimplex.frontier_subset (s := cornerSimplex (n + 1))
  let g : C(frontier (cornerSimplex (n + 1)), X) :=
    f.comp ⟨fun v => (⟨e.symm ⟨v, hfr v.2⟩, (mem_frontier_cornerSimplex_iff _).1 (by
      rw [Homeomorph.apply_symm_apply]; exact v.2)⟩, PUnit.unit), by fun_prop⟩
  have hg : ∀ i s (h : (e (facetInclusion i s)).1 ∈ frontier (cornerSimplex (n + 1))),
      g ⟨_, h⟩ = F i s := fun i s h => by
    refine Eq.trans ?_ (hf i s PUnit.unit)
    refine congrArg f (Prod.ext (Subtype.ext ?_) rfl)
    exact e.symm_apply_apply _
  have hmem : ∀ i s, (e (facetInclusion i s)).1 ∈ frontier (cornerSimplex (n + 1)) := fun i s =>
    (mem_frontier_cornerSimplex_iff _).2 ⟨i, facetInclusion_apply_self i s⟩
  obtain ⟨G, hG⟩ := exists_extension_of_convex (n := n) (by simp) convex_cornerSimplex
    (Metric.isCompact_of_isClosed_isBounded isClosed_cornerSimplex isBounded_cornerSimplex)
    nonempty_interior_cornerSimplex hπ g
    (let ⟨i, s, h⟩ := hx; ⟨⟨_, hmem i s⟩, (hg i s _).trans h⟩)
  exact ⟨G.comp (e : C(_, _)), fun i => ContinuousMap.ext fun s =>
    (hG (e (facetInclusion i s)) (hmem i s)).trans (hg i s _)⟩

/-- Simplices whose faces are joined by coherent homotopies are joined by a homotopy extending
them, when the homotopy group of their dimension vanishes at a point of the second. -/
theorem exists_homotopy_between_of_faces {x₀ : X} (hπ : Subsingleton (π_ (n + 1) X x₀))
    (σ τ : SingularSimplex X (n + 1)) {F : Fin (n + 2) → C(ClosedSimplex n × unitInterval, X)}
    (hF : IsFaceCoherent F) (h₀ : ∀ i s, F i (s, 0) = σ.face i s)
    (h₁ : ∀ i s, F i (s, 1) = τ.face i s) (hx : x₀ ∈ range τ) :
    ∃ G : C(ClosedSimplex (n + 1) × unitInterval, X), (∀ t, G (t, 0) = σ t) ∧
       (∀ t, G (t, 1) = τ t) ∧
      ∀ i s u, G (facetInclusion i s, u) = F i (s, u) := by
  classical
  obtain ⟨f, hf⟩ := exists_frontier_map hF
  have hf₀ : ∀ t : simplexFrontier (n + 1), f (t, 0) = σ t.1 := fun t => by
    obtain ⟨i, hi⟩ := t.2
    obtain ⟨s, hs⟩ := exists_facetInclusion_eq hi
    rw [show t = ⟨facetInclusion i s, i, facetInclusion_apply_self i s⟩ from
        Subtype.ext hs.symm,
      hf, h₀]
    rfl
  have hf₁ : ∀ t : simplexFrontier (n + 1), f (t, 1) = τ t.1 := fun t => by
    obtain ⟨i, hi⟩ := t.2
    obtain ⟨s, hs⟩ := exists_facetInclusion_eq hi
    rw [show t = ⟨facetInclusion i s, i, facetInclusion_apply_self i s⟩ from
        Subtype.ext hs.symm,
      hf, h₁]
    rfl
  let e := stdSimplexHomeomorphCorner (n := n + 1)
  let C := cornerSimplex (n + 1)
  let K : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) := C ×ˢ Icc (0 : ℝ) 1
  have hKc : IsClosed K := isClosed_cornerSimplex.prod isClosed_Icc
  let pt : C(frontier K, ClosedSimplex (n + 1)) :=
    ⟨fun v => e.symm ⟨v.1.1, (hKc.frontier_subset v.2).1⟩, by fun_prop⟩
  let tm : C(frontier K, unitInterval) :=
    ⟨fun v => ⟨v.1.2, (hKc.frontier_subset v.2).2⟩, by fun_prop⟩
  let g : frontier K → X := fun v =>
    if tm v = 0 then σ (pt v) else if tm v = 1 then τ (pt v)
    else if h : pt v ∈ simplexFrontier (n + 1) then f (⟨pt v, h⟩, tm v) else x₀
  have hside : ∀ v, tm v = 0 ∨ tm v = 1 ∨ pt v ∈ simplexFrontier (n + 1) := fun v => by
    have hv := (Set.ext_iff.1 (frontier_prod_eq C (Icc (0 : ℝ) 1)) v.1).1 v.2
    rw [frontier_Icc zero_le_one] at hv
    rcases hv with ⟨-, h | h⟩ | ⟨h, -⟩
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · refine Or.inr (Or.inr ((mem_frontier_cornerSimplex_iff _).1 ?_))
      exact (congrArg Subtype.val (e.apply_symm_apply _)).symm ▸ h
  have hg : ∀ v, ∀ h : pt v ∈ simplexFrontier (n + 1),
      g v = f (⟨pt v, h⟩, tm v) := fun v h => by
    simp only [g]
    split_ifs with h0 h1
    · rw [h0]; exact (hf₀ ⟨pt v, h⟩).symm
    · rw [h1]; exact (hf₁ ⟨pt v, h⟩).symm
    · rfl
  have hgc : Continuous g := by
    rw [← continuousOn_univ]
    refine ContinuousOn.mono
      (s := (tm ⁻¹' {0} ∪ tm ⁻¹' {1}) ∪ pt ⁻¹' simplexFrontier (n + 1))
      ?_ fun v _ => ?_
    · have hF : IsClosed (simplexFrontier (n + 1)) := by
        simp only [simplexFrontier, Set.ofPred_exists]
        exact isClosed_iUnion_of_finite fun k =>
          isClosed_eq ((continuous_apply k).comp continuous_subtype_val) continuous_const
      refine (ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_singleton.preimage tm.continuous)
        (isClosed_singleton.preimage tm.continuous)).union_of_isClosed ?_
        ((isClosed_singleton.preimage tm.continuous).union
          (isClosed_singleton.preimage tm.continuous)) (hF.preimage pt.continuous)
      · exact (σ.continuous.comp pt.continuous).continuousOn.congr fun v (h : tm v = 0) =>
          if_pos h
      · refine (τ.continuous.comp pt.continuous).continuousOn.congr fun v (h : tm v = 1) => ?_
        simp [g, h]
      · rw [continuousOn_iff_continuous_domRestrict]
        refine (f.continuous.comp ((pt.continuous.comp continuous_subtype_val).subtype_mk
          (fun v => v.2) |>.prodMk (tm.continuous.comp continuous_subtype_val))).congr fun v => ?_
        exact (hg v.1 v.2).symm
    · rcases hside v with h | h | h
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
  have hfrK : ∀ (t : ClosedSimplex (n + 1)) (u : unitInterval),
      (u = 0 ∨ u = 1 ∨ t ∈ simplexFrontier (n + 1)) →
      ((e t).1, (u : ℝ)) ∈ frontier K := fun t u h => by
    rw [frontier_prod_eq, frontier_Icc zero_le_one, isClosed_cornerSimplex.closure_eq,
      isClosed_Icc.closure_eq]
    rcases h with rfl | rfl | h
    · exact Or.inl ⟨(e t).2, Or.inl rfl⟩
    · exact Or.inl ⟨(e t).2, Or.inr rfl⟩
    · exact Or.inr ⟨(mem_frontier_cornerSimplex_iff t).2 h, u.2⟩
  have hpt : ∀ t (u : unitInterval) h, pt ⟨((e t).1, (u : ℝ)), hfrK t u h⟩ = t :=
    fun t u h => e.symm_apply_apply t
  obtain ⟨t₀, ht₀⟩ := hx
  obtain ⟨G, hG⟩ := exists_extension_of_convex (n := n + 1)
    (K := K) (by simp) (convex_cornerSimplex.prod (convex_Icc 0 1))
    ((Metric.isCompact_of_isClosed_isBounded isClosed_cornerSimplex isBounded_cornerSimplex).prod
      isCompact_Icc)
    (by
      rw [interior_prod_eq]
      exact nonempty_interior_cornerSimplex.prod (by
        rw [interior_Icc]
        exact nonempty_Ioo.2 one_pos))
    hπ ⟨g, hgc⟩ ⟨⟨_, hfrK t₀ 1 (Or.inr (Or.inl rfl))⟩, by
      refine ((if_neg fun h => one_ne_zero (congrArg Subtype.val h)).trans (if_pos ?_)).trans
        ((congrArg τ (hpt t₀ 1 (Or.inr (Or.inl rfl)))).trans ht₀)
      exact Subtype.ext rfl⟩
  refine ⟨⟨fun p => G ⟨((e p.1).1, (p.2 : ℝ)), (e p.1).2, p.2.2⟩, by fun_prop⟩,
    fun t => ?_, fun t => ?_, fun i s u => ?_⟩
  · refine (hG _ (hfrK t 0 (Or.inl rfl))).trans ?_
    exact (if_pos (Subtype.ext rfl)).trans (congrArg σ (hpt t 0 (Or.inl rfl)))
  · refine (hG _ (hfrK t 1 (Or.inr (Or.inl rfl)))).trans ?_
    refine ((if_neg fun h => one_ne_zero (congrArg Subtype.val h)).trans (if_pos ?_)).trans
      (congrArg τ (hpt t 1 (Or.inr (Or.inl rfl))))
    exact Subtype.ext rfl
  · have hs : facetInclusion i s ∈ simplexFrontier (n + 1) :=
      ⟨i, facetInclusion_apply_self i s⟩
    refine (hG _ (hfrK _ u (Or.inr (Or.inr hs)))).trans ?_
    refine (hg _ ((hpt _ u (Or.inr (Or.inr hs))).symm ▸ hs)).trans (Eq.trans ?_ (hf i s u))
    exact congrArg f (Prod.ext (Subtype.ext (hpt _ u (Or.inr (Or.inr hs)))) (Subtype.ext rfl))

/-- Fillers of the boundary of one simplex give, degree by degree, a family compatible with the
faces. -/
theorem exists_compatible_family [Nonempty X] {A : ℕ → Type*}
    {d : ∀ p, A (p + 1) → Fin (p + 2) → A p} (hd : IsFaceSystem d) (m : ℕ)
    (P : ∀ p, A p → C(ClosedSimplex p × Z, X) → Prop) (zero : ∀ a, ∃ G, P 0 a G)
    (step : ∀ p < m, ∀ a (F : Fin (p + 2) → C(ClosedSimplex p × Z, X)),
      (∀ i, P p (d p a i) (F i)) → IsFaceCoherent F →
      ∃ G, P (p + 1) a G ∧ ∀ i s z, G (facetInclusion i s, z) = F i (s, z)) :
    ∃ G : ∀ p, A p → C(ClosedSimplex p × Z, X), (∀ p ≤ m, ∀ a, P p a (G p a)) ∧
      ∀ p < m, ∀ a i s z, G (p + 1) a (facetInclusion i s, z) = G p (d p a i) (s, z) := by
  induction m with
  | zero =>
    choose G₀ hG₀ using zero
    refine ⟨fun p => match p with
      | 0 => G₀
      | p + 1 => fun _ => ContinuousMap.const _ (Classical.arbitrary X), fun p hp a => ?_,
      fun p hp => absurd hp (Nat.not_lt_zero p)⟩
    obtain rfl := Nat.le_zero.1 hp
    exact hG₀ a
  | succ m ih =>
    obtain ⟨G, hP, hnat⟩ := ih fun p hp => step p (hp.trans m.lt_succ_self)
    have hcoh : ∀ a, IsFaceCoherent fun i => G m (d m a i) := by
      cases m with
      | zero => exact fun _ => isFaceCoherent_zero _
      | succ q =>
        refine fun a => isFaceCoherent_of_face fun i j k l h s z => ?_
        rw [hnat q q.lt_succ_self, hnat q q.lt_succ_self, hd q a i j k l h]
    choose G' hG' hnat' using fun a =>
      step m m.lt_succ_self a _ (fun i => hP m le_rfl (d m a i)) (hcoh a)
    refine ⟨Function.update G (m + 1) G', fun p hp a => ?_, fun p hp a i s z => ?_⟩
    · rcases Nat.le_succ_iff.1 hp with h | rfl
      · rw [Function.update_of_ne (by omega)]
        exact hP p h a
      · rw [Function.update_self]
        exact hG' a
    · rw [Function.update_of_ne (show p ≠ m + 1 by omega)]
      rcases (Nat.lt_succ_iff.1 hp).lt_or_eq with h | rfl
      · rw [Function.update_of_ne (by omega)]
        exact hnat p h a i s z
      · rw [Function.update_self]
        exact hnat' a i s z

/-- The points with at most `N` non-zero weights go to `x₀`. -/
def IsBasedBelow (x₀ : X) (N : ℕ) (σ : SingularSimplex X n) : Prop :=
  ∀ t : ClosedSimplex n, {k | t k ≠ 0}.ncard ≤ N → σ t = x₀

/-- A facet keeps the number of non-zero weights. -/
theorem ncard_support_facetInclusion (i : Fin (n + 2)) (s : ClosedSimplex n) :
    {k | facetInclusion i s k ≠ 0}.ncard = {k | s k ≠ 0}.ncard := by
  rw [← Set.ncard_image_of_injective _ (Fin.succAbove_right_injective (p := i))]
  congr 1
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp only [mem_ofPred_eq, facetInclusion_apply_self, ne_eq, not_true, false_iff]
    rintro ⟨j, -, hj⟩
    exact Fin.succAbove_ne k j hj
  · simp only [mem_ofPred_eq, facetInclusion_apply_succAbove,
      Fin.succAbove_right_injective.mem_set_image]

/-- When `π_p` vanishes for `0 < p < N` the simplices are deformed, compatibly with faces, to
simplices that send the points with at most `N` non-zero weights to the base point. -/
theorem exists_skeletal_deformation [PathConnectedSpace X] (x₀ : X) {N : ℕ}
    (hπ : ∀ p, 0 < p → p < N → Subsingleton (π_ p X x₀)) (m : ℕ) :
    ∃ G : ∀ p, SingularSimplex X p → C(ClosedSimplex p × unitInterval, X),
      (∀ p ≤ m, ∀ σ, (∀ t, G p σ (t, 0) = σ t) ∧
        IsBasedBelow x₀ N (endSimplex (G p σ))) ∧
      ∀ p < m, ∀ σ i s u, G (p + 1) σ (facetInclusion i s, u) = G p (σ.face i) (s, u) := by
  have : Nonempty X := ⟨x₀⟩
  refine exists_compatible_family (A := fun p => SingularSimplex X p) isFaceSystem_face m
    (fun p σ G => (∀ t, G (t, 0) = σ t) ∧ IsBasedBelow x₀ N (endSimplex G)) (fun σ => ?_)
    fun p _ σ F hF hcoh => ?_
  · obtain ⟨γ⟩ := PathConnectedSpace.joined (σ (simplexVertex 0)) x₀
    exact ⟨(γ : C(unitInterval, X)).comp ContinuousMap.snd,
      fun t => γ.source.trans (congrArg σ (Subsingleton.elim _ _)), fun _ _ => γ.target⟩
  rcases lt_or_ge (p + 1) N with hp | hp
  · obtain ⟨G, h₀, h₁, hG⟩ :=
      exists_homotopy_between_of_faces (hπ (p + 1) p.succ_pos hp) σ
      (ContinuousMap.const _ x₀) hcoh (fun i => (hF i).1)
      (fun i s => (hF i).2 s (le_trans (Set.ncard_le_card _) (by simpa using hp.le)))
      ⟨simplexVertex 0, rfl⟩
    exact ⟨G, ⟨h₀, fun t _ => h₁ t⟩, hG⟩
  · obtain ⟨G, h₀, hG⟩ := exists_homotopy_of_faces σ hcoh fun i => (hF i).1
    refine ⟨G, ⟨h₀, fun t ht => ?_⟩, hG⟩
    obtain ⟨i, hi⟩ : ∃ i, t i = 0 := by
      by_contra h
      simp only [not_exists] at h
      rw [Set.eq_univ_of_forall (s := {k | t k ≠ 0}) h, Set.ncard_univ, Nat.card_fin] at ht
      omega
    obtain ⟨s, rfl⟩ := exists_facetInclusion_eq hi
    rw [endSimplex_apply, hG]
    exact (hF i).2 s (ncard_support_facetInclusion i s ▸ ht)

/-- The chain of a combination of indexed simplices. -/
def simplexLift {A : Type*} (φ : A → SingularSimplex X n) :
    (A →₀ ℤ) →+ singularChains X n :=
  Finsupp.liftAddHom fun a => zmultiplesHom _ (φ a).toChain

theorem simplexLift_single {A : Type*} (φ : A → SingularSimplex X n) (a : A) (r : ℤ) :
    simplexLift φ (single a r) = r • (φ a).toChain := by
  simp [simplexLift]

private theorem zsmul_sum_comm {M ι : Type*} [AddCommGroup M] [Fintype ι]
    (r : ℤ) (e : ι → ℤ)
    (x : ι → M) : r • ∑ i, e i • x i = ∑ i, e i • r • x i := by
  rw [Finset.smul_sum]
  simp only [smul_comm r]

/-- Simplices compatible with the faces give a map to chains that commutes with the boundary. -/
theorem singularBoundary_simplexLift {A B : Type*} (d : A → Fin (n + 2) → B)
    (φ : A → SingularSimplex X (n + 1)) (ψ : B → SingularSimplex X n)
    (h : ∀ a i, (φ a).face i = ψ (d a i)) (c : A →₀ ℤ) :
    singularBoundary X n (simplexLift φ c) = simplexLift ψ
      ((∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.mapDomain.addMonoidHom (fun a => d a i)) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single a r =>
    simp only [simplexLift_single, map_zsmul, singularBoundary_toChain, h,
      AddMonoidHom.finsetSum_apply,
      AddMonoidHom.smul_apply, mapDomain.addMonoidHom_apply, mapDomain_single, map_sum]
    exact zsmul_sum_comm r _ _

/-- The chain swept out by a homotopy of a simplex, with integer coefficients. -/
def sweptSimplexChain (G : C(ClosedSimplex n × unitInterval, X)) : singularChains X (n + 1) :=
  pushChain (G.comp (ContinuousMap.fst.prodMk
      ((⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩ : C(ℝ, unitInterval)).comp
        ContinuousMap.snd)))
    (n + 1) (prismChain (ClosedSimplex n) 1 n
      (SingularSimplex.toChain (ContinuousMap.id (ClosedSimplex n))))

/-- The boundary of the chain swept out by a homotopy. -/
theorem singularBoundary_sweptSimplexChain (G : C(ClosedSimplex (n + 1) × unitInterval, X))
    {σ : SingularSimplex X (n + 1)} (h₀ : ∀ t, G (t, 0) = σ t)
    (F : Fin (n + 2) → C(ClosedSimplex n × unitInterval, X))
    (hF : ∀ i s u, G (facetInclusion i s, u) = F i (s, u)) :
    singularBoundary X (n + 1) (sweptSimplexChain G) = (endSimplex G).toChain - σ.toChain -
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • sweptSimplexChain (F i) := by
  set P : C(ℝ, unitInterval) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
  set H := G.comp (ContinuousMap.fst.prodMk (P.comp ContinuousMap.snd)) with hH
  have hend : H.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (1 : ℝ))) =
      endSimplex G := ContinuousMap.ext fun t => by
    show G (t, projIcc 0 1 zero_le_one 1) = _
    rw [projIcc_right]; rfl
  have hstart : H.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (0 : ℝ))) = σ :=
    ContinuousMap.ext fun t => by
      show G (t, projIcc 0 1 zero_le_one 0) = _
      rw [projIcc_left]; exact h₀ t
  rw [sweptSimplexChain, ← hH, ← pushChain_singularBoundary, singularBoundary_prismChain,
    singularBoundary_toChain]
  simp only [map_sub, map_sum, map_zsmul, pushChain_toChain, ContinuousMap.comp_id, hend, hstart]
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [show SingularSimplex.face (ContinuousMap.id (ClosedSimplex (n + 1))) i =
    (facetInclusion i).comp (ContinuousMap.id _) from rfl, ← pushChain_toChain,
    ← pushChain_prismChain, ← pushChain_comp, sweptSimplexChain]
  congr 1
  exact congrArg (fun K => pushChain K (n + 1)) (ContinuousMap.ext fun p => hF i p.1 _)

/-- Homotopies compatible with the faces give a chain homotopy between their two ends. -/
theorem singularBoundary_sweptLift {A B : Type*} (d : A → Fin (n + 2) → B)
    (σ : A → SingularSimplex X (n + 1)) (G : A → C(ClosedSimplex (n + 1) × unitInterval, X))
    (F : B → C(ClosedSimplex n × unitInterval, X)) (h₀ : ∀ a t, G a (t, 0) = σ a t)
    (hnat : ∀ a i s u, G a (facetInclusion i s, u) = F (d a i) (s, u)) (c : A →₀ ℤ) :
    singularBoundary X (n + 1)
        (Finsupp.liftAddHom (fun a => zmultiplesHom _ (sweptSimplexChain (G a))) c) =
      simplexLift (fun a => endSimplex (G a)) c - simplexLift σ c -
        Finsupp.liftAddHom (fun b => zmultiplesHom _ (sweptSimplexChain (F b)))
          ((∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
            Finsupp.mapDomain.addMonoidHom (fun a => d a i)) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single a r =>
    simp only [simplexLift_single, liftAddHom_apply_single, zmultiplesHom_apply, map_zsmul,
      singularBoundary_sweptSimplexChain (G a) (h₀ a) (fun i => F (d a i)) (hnat a),
      AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, mapDomain.addMonoidHom_apply,
      mapDomain_single, map_sum]
    exact (zsmul_sub _ _ _).trans (congrArg₂ (· - ·) (zsmul_sub _ _ _) (zsmul_sum_comm r _ _))

/-- Homotopies of all simplices of two degrees, compatible with the faces, carry a cycle to a
homologous one. -/
theorem exists_boundary_eq_evalChain_end_sub
    (G : SingularSimplex X (n + 1) → C(ClosedSimplex (n + 1) × unitInterval, X))
    (F : SingularSimplex X n → C(ClosedSimplex n × unitInterval, X))
    (h₀ : ∀ σ t, G σ (t, 0) = σ t)
    (hnat : ∀ σ i s u, G σ (facetInclusion i s, u) = F (σ.face i) (s, u))
    {c : singularChains X (n + 1)} (hc : singularBoundary X n c = 0) :
    ∃ w, singularBoundary X (n + 1) w =
      evalChain (fun σ => (endSimplex (G σ)).toChain) c - c := by
  refine ⟨evalChain (fun σ => sweptSimplexChain (G σ)) c, ?_⟩
  have key := DFunLike.congr_fun (singularChains_addHom_ext
    (f := (singularBoundary X (n + 1)).comp (evalChain fun σ => sweptSimplexChain (G σ)))
    (g := evalChain (fun σ => (endSimplex (G σ)).toChain) - AddMonoidHom.id _ -
      (evalChain fun σ => sweptSimplexChain (F σ)).comp (singularBoundary X n)) fun σ => ?_) c
  · simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, hc,
      map_zero,
      sub_zero] at key
    exact key
  · simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      evalChain_toChain, singularBoundary_toChain, map_sum, map_zsmul]
    exact singularBoundary_sweptSimplexChain (G σ) (h₀ σ) _ (hnat σ)

end Canon

end
