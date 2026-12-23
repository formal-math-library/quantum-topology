/-
Tests for simplicial fans.
-/
import Canon.Lemmas.Links3.Geometry.Orthant
import Canon.Lemmas.Links3.Geometry.SimplicialFan
import Canon.Lemmas.Triangulation.CompleteFan
import Canon.Published3.Geometry.SimplicialFan

/-!
# Tests for simplicial fans

* The support is closed under positive multiples and does not contain the origin.
* Each vector of the support lies in a smallest cone of the fan.
* A cone of the fan that lies in another is a face of it.
* If the support is open, every vector of it lies in a cone of the fan that is spanned by a basis;
  so a fan that fills an open cone of `ℝ³` consists of the cones on triples of linearly independent
  vectors and of their faces.
* The eight octants of `ℝ³` and their faces form a simplicial fan.
* A fan in the plane contains the cone `{0}` but not the whole plane, nor two cones of which one is
  a half of the other.
-/

namespace Published3

open Module PointedCone Topology

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {Δ : Set (PointedCone ℝ E)} {U : Set E}

/-- The support does not contain the origin. -/
theorem IsSimplicialFan.zero_notMem (h : IsSimplicialFan Δ U) : (0 : E) ∉ U :=
  fun h0 => ((h.mem_iff 0).1 h0).1 rfl

/-- The support is a cone. -/
theorem IsSimplicialFan.smul_mem (h : IsSimplicialFan Δ U) {x : E} (hx : x ∈ U) {c : ℝ}
    (hc : 0 < c) : c • x ∈ U := by
  obtain ⟨hx0, σ, hσ, hxσ⟩ := (h.mem_iff x).1 hx
  exact (h.mem_iff _).2 ⟨smul_ne_zero hc.ne' hx0, σ, hσ, σ.smul_mem hc.le hxσ⟩

/-- A cone of the fan that lies in another one is a face of it. -/
theorem IsSimplicialFan.isFaceOf_of_le (h : IsSimplicialFan Δ U) {σ τ : PointedCone ℝ E}
    (hσ : σ ∈ Δ) (hτ : τ ∈ Δ) (hle : σ ≤ τ) : σ.IsFaceOf τ := by
  have := h.isFaceOf_inf τ hτ σ hσ
  rwa [inf_eq_right.2 hle] at this

/-- Each vector of the support lies in a smallest cone of the fan. -/
theorem IsSimplicialFan.exists_least (h : IsSimplicialFan Δ U) {x : E} (hx : x ∈ U) :
    ∃ σ ∈ Δ, x ∈ σ ∧ ∀ τ ∈ Δ, x ∈ τ → σ ≤ τ := by
  obtain ⟨-, σ, hσ, hxσ⟩ := (h.mem_iff x).1 hx
  obtain ⟨s, hs, hind, rfl⟩ := h.isSimplicial σ hσ
  obtain ⟨c, hcs, hc, rfl⟩ := mem_hull_set.1 hxσ
  refine ⟨hull ℝ c.support, h.mem_of_isFaceOf _ hσ _ (isFaceOf_hull hind hcs),
    mem_hull_set.2 ⟨c, subset_rfl, hc, rfl⟩, fun τ hτ hxτ => Submodule.span_le.2 fun v hv => ?_⟩
  have hsum : ∑ v : c.support, c v • (v : E) ∈ hull ℝ s ⊓ τ := by
    rw [Finset.sum_coe_sort c.support fun v => c v • v]
    exact ⟨hxσ, hxτ⟩
  exact ((h.isFaceOf_inf _ hσ τ hτ).mem_of_sum_smul_mem (f := fun v : c.support => (v : E))
    (c := fun v => c v) (fun v => subset_hull (hcs v.2)) (fun v => hc v) hsum ⟨v, hv⟩
    (lt_of_le_of_ne (hc v) (Finsupp.mem_support_iff.1 hv).symm)).2

end General

/-- The cone spanned by a basis of a finite-dimensional space is closed. -/
theorem isClosed_hull_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) :
    IsClosed (hull ℝ (Set.range b) : Set E) := by
  have h : (hull ℝ (Set.range b) : Set E) = ⋂ i, {x | 0 ≤ b.coord i x} := by
    ext x
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun, Set.mem_iInter]
    constructor
    · rintro ⟨c, rfl⟩ i
      change 0 ≤ b.repr (∑ j, (c j : ℝ) • b j) i
      rw [b.repr_sum_self]
      exact (c i).2
    · exact fun hx => ⟨fun i => ⟨b.coord i x, hx i⟩, b.sum_repr x⟩
  rw [h]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const (b.coord i).continuous_of_finiteDimensional

/-- If the support is open, every vector of it lies in a cone of the fan that is spanned by a basis
of the space. -/
theorem IsSimplicialFan.exists_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Δ : Set (PointedCone ℝ E)} {U : Set E} (h : IsSimplicialFan Δ U)
    (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, hull ℝ (Set.range b) ∈ Δ ∧
      x ∈ hull ℝ (Set.range b) := by
  by_contra! hcon
  obtain ⟨V, hV, hfin⟩ := h.locallyFinite x hx
  obtain ⟨W, hWV, hW, hxW⟩ := mem_nhds_iff.1 hV
  -- the cones near `x` that are spanned by a basis
  set F := {σ ∈ Δ | ((σ : Set E) ∩ V).Nonempty} with hF
  set B := {σ ∈ F | ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, σ = hull ℝ (Set.range b)} with hB
  have hclosed : IsClosed (⋃ σ ∈ B, (σ : Set E)) :=
    (hfin.subset fun σ hσ => hσ.1).isClosed_biUnion fun σ ⟨_, b, hb⟩ => hb ▸ isClosed_hull_range b
  have hopen : IsOpen (W ∩ U ∩ (⋃ σ ∈ B, (σ : Set E))ᶜ) := (hW.inter hU).inter hclosed.isOpen_compl
  have hmem : x ∈ W ∩ U ∩ (⋃ σ ∈ B, (σ : Set E))ᶜ := by
    refine ⟨⟨hxW, hx⟩, fun hxB => ?_⟩
    obtain ⟨σ, ⟨⟨hσ, -⟩, b, rfl⟩, hxσ⟩ := Set.mem_iUnion₂.1 hxB
    exact hcon b hσ hxσ
  -- the other cones near `x` lie in proper subspaces
  have hFB : (F \ B).Finite := hfin.subset Set.sdiff_subset
  have hproper : ∀ σ ∈ hFB.toFinset, Submodule.span ℝ (σ : Set E) ≠ ⊤ := by
    intro σ hσ htop
    obtain ⟨hσF, hσB⟩ := hFB.mem_toFinset.1 hσ
    obtain ⟨s, hs, hind, rfl⟩ := h.isSimplicial σ hσF.1
    refine hσB ⟨hσF, ?_⟩
    have hspan : Submodule.span ℝ s = ⊤ := by
      rw [← htop]
      exact le_antisymm (Submodule.span_mono subset_hull)
        (Submodule.span_le.2 (hull_le_span ℝ s))
    have := hs.fintype
    have hli : LinearIndependent ℝ ((↑) : s → E) := hind
    obtain ⟨b, hb⟩ : ∃ b : Basis s ℝ E, Set.range b = s :=
      ⟨.mk hli (by rw [Subtype.range_coe, hspan]), by rw [Basis.coe_mk, Subtype.range_coe]⟩
    refine ⟨b.reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm), ?_⟩
    rw [b.range_reindex, hb]
  obtain ⟨y, ⟨⟨hyW, hyU⟩, hyB⟩, hy⟩ :=
    LinearMap.nonempty_open_not_subset_biUnion hFB.toFinset _ hproper hopen ⟨x, hmem⟩
  obtain ⟨-, σ, hσ, hyσ⟩ := (h.mem_iff y).1 hyU
  exact hy σ (hFB.mem_toFinset.2 ⟨⟨hσ, y, hyσ, hWV hyW⟩, fun hσB =>
    hyB (Set.mem_biUnion hσB hyσ)⟩) (Submodule.subset_span hyσ)

/-- The eight octants of `ℝ³` and their faces form a simplicial fan, whose support consists of all
vectors. -/
theorem isSimplicialFan_octants :
    IsSimplicialFan {σ | ∃ ε : Fin 3 → ℤˣ, ∃ t ⊆ orthant ε, σ = hull ℝ t}
      {x : Fin 3 → ℝ | x ≠ 0} := by
  have h := isSimplicialFan_of_hull_inf_hull (T := Set.range (orthant (ι := Fin 3)))
    (U := {x : Fin 3 → ℝ | x ≠ 0}) (by rintro _ ⟨ε, rfl⟩; exact Set.finite_range _)
    (by rintro _ ⟨ε, rfl⟩; exact linearIndepOn_orthant ε)
    (by rintro _ ⟨ε, rfl⟩ _ ⟨δ, rfl⟩; exact hull_orthant_inf_hull_orthant ε δ)
    (fun x => ⟨fun hx => ⟨hx, by simpa using exists_mem_hull_orthant x⟩, fun hx => hx.1⟩)
    (fun x _ => ⟨Set.univ, Filter.univ_mem, (Set.finite_range _).subset fun s hs => hs.1⟩)
  simpa only [Set.exists_range_iff] using h

section Plane

/-- Every fan with a cone contains the cone `{0}`. -/
theorem bot_mem_of_isSimplicialFan (Δ : Set (PointedCone ℝ (Fin 2 → ℝ))) (U : Set (Fin 2 → ℝ))
    (h : IsSimplicialFan Δ U) (hne : Δ.Nonempty) : ⊥ ∈ Δ := by
  obtain ⟨σ, hσ⟩ := hne
  obtain ⟨s, -, hind, rfl⟩ := h.isSimplicial σ hσ
  refine h.mem_of_isFaceOf _ hσ _ ((isFaceOf_hull_iff hind).2 ⟨∅, s.empty_subset, ?_⟩)
  exact Submodule.span_empty.symm

/-- The whole plane is not a cone of a fan: it is not spanned by linearly independent vectors. -/
theorem top_notMem_of_isSimplicialFan (Δ : Set (PointedCone ℝ (Fin 2 → ℝ)))
    (U : Set (Fin 2 → ℝ)) (h : IsSimplicialFan Δ U) : ⊤ ∉ Δ := by
  intro htop
  have hbot := h.isFaceOf_of_le (bot_mem_of_isSimplicialFan Δ U h ⟨_, htop⟩) htop bot_le
  have h1 := hbot.mem_of_add_mem_left (x := fun _ => 1) (y := fun _ => -1) trivial trivial (by
    rw [show ((fun _ => 1) + fun _ => -1 : Fin 2 → ℝ) = 0 from funext fun _ => by simp]
    exact zero_mem _)
  exact one_ne_zero (congrFun ((Submodule.mem_bot _).1 h1) 0)

/-- The first quadrant of the plane and its half below the diagonal do not belong to one fan. -/
theorem quadrant_notMem_or_of_isSimplicialFan (Δ : Set (PointedCone ℝ (Fin 2 → ℝ)))
    (U : Set (Fin 2 → ℝ)) (h : IsSimplicialFan Δ U) :
    hull ℝ {![1, 0], ![0, 1]} ∉ Δ ∨ hull ℝ {![1, 0], ![1, 1]} ∉ Δ := by
  by_contra! hcon
  have h1 : (![1, 0] : Fin 2 → ℝ) ∈ hull ℝ {![1, 0], ![0, 1]} := subset_hull (by simp)
  have h2 : (![0, 1] : Fin 2 → ℝ) ∈ hull ℝ {![1, 0], ![0, 1]} := subset_hull (by simp)
  have h3 : (![1, 1] : Fin 2 → ℝ) = ![0, 1] + ![1, 0] := by simp
  have hle : hull ℝ {![1, 0], ![1, 1]} ≤ hull ℝ {(![1, 0] : Fin 2 → ℝ), ![0, 1]} := by
    refine Submodule.span_le.2 ?_
    rintro x (rfl | rfl)
    · exact h1
    · exact h3 ▸ add_mem h2 h1
  have h4 := (h.isFaceOf_of_le hcon.2 hcon.1 hle).mem_of_add_mem_left h2 h1
    (h3 ▸ subset_hull (by simp))
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 h4
  have e0 : (a : ℝ) * 1 + b * 1 = 0 := congrFun hab 0
  have e1 : (a : ℝ) * 0 + b * 1 = 1 := congrFun hab 1
  linarith [a.2]

/-- A fan that contains all nonzero vectors of the plane has a cone that spans the plane. -/
theorem exists_span_eq_top_of_isSimplicialFan (Δ : Set (PointedCone ℝ (Fin 2 → ℝ)))
    (h : IsSimplicialFan Δ {x : Fin 2 → ℝ | x ≠ 0}) :
    ∃ σ ∈ Δ, Submodule.span ℝ (σ : Set (Fin 2 → ℝ)) = ⊤ := by
  obtain ⟨b, hb, -⟩ := h.exists_basis isOpen_ne (x := fun _ => 1)
    fun h0 => one_ne_zero (congrFun h0 0)
  exact ⟨_, hb, eq_top_iff.2 (b.span_eq.ge.trans (Submodule.span_mono subset_hull))⟩

end Plane

end Published3
