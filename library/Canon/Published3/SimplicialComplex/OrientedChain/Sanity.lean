/-
Tests for oriented simplicial chains.
-/
import Canon.Lemmas.Links3.SimplicialComplex.StellarChain
import Canon.Lemmas.SimplicialComplex.Examples
import Canon.Lemmas.SimplicialComplex.ProjectivePlane
import Canon.Published3.SimplicialComplex.OrientedChain

/-!
# Tests for oriented simplicial chains

* The boundary of an oriented simplex is the alternating sum of its faces, the boundary of a chain
  of `K` is a chain of `K`, and the boundary of a boundary is zero.
* For a complex with totally ordered vertices, the oriented chains with their boundary are the
  simplicial chain complex of the library, which has the simplices with increasing vertices as a
  basis.
* The boundary of a simplex has a fundamental cycle, the six-vertex projective plane has none; an
  oriented edge is not a cycle.
* In dimension three the orientations of a closed complex are those with a fundamental cycle.
* The subdivision map of a stellar subdivision cuts an oriented triangle on the edge into its two
  halves.  It is a chain map to the subdivided complex and respects fundamental cycles.
-/

namespace Published3.OrientedChainSanity

open Equiv Function

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {p : ℕ}

/-! ### The boundary -/

omit [DecidableEq V] in
/-- The boundary of the oriented simplex `[v₀, …, v_{p+1}]` is `∑ i, (-1) ^ i [v₀, …, v̂ᵢ, …]`. -/
theorem boundary_simplex (v : Fin (p + 2) → V) :
    orientedBoundary (p + 1) (simplexChain v) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • simplexChain (v ∘ i.succAbove) :=
  orientedBoundary_simplexChain v

/-- The chain of an oriented simplex is a chain of `K`, with the coefficient `1` at the given
ordering of its vertices. -/
theorem simplex_mem {v : Fin (p + 1) → V} (hv : IsSimplexOrdering K v) :
    simplexChain v ∈ orientedChains K p ∧ simplexChain v v = 1 :=
  ⟨simplexChain_mem hv, (simplexChain_comp hv.1 1).trans (by simp)⟩

/-- The boundary maps `C_{p+1}(K)` to `C_p(K)`, and the boundary of a boundary is zero. -/
theorem boundary_mem_and_boundary_boundary {c : (Fin (p + 2) → V) →₀ ℤ}
    (hc : c ∈ orientedChains K (p + 1)) :
    orientedBoundary (p + 1) c ∈ orientedChains K p ∧
      orientedBoundary p (orientedBoundary (p + 1) c) = 0 :=
  ⟨orientedBoundary_mem hc, orientedBoundary_comp hc⟩

/-- For a complex `A` with totally ordered vertices, taking the coefficients at the increasing
orderings is an isomorphism from the oriented chains to the chains of the simplicial chain complex
of `A`, and it respects the boundary. -/
theorem exists_equiv_simplicialChains {W : Type*} [LinearOrder W]
    (A : AbstractSimplicialComplex W) :
    ∃ e : ∀ q, orientedChains A.toPreAbstractSimplicialComplex q ≃ₗ[ℤ] (A.Simplex q →₀ ℤ),
      (∀ q c s, e q c s = c.1 s.vertex) ∧
        ∀ q c, ∃ h, AbstractSimplicialComplex.simplicialBoundaryMap A ℤ q (e (q + 1) c) =
          e q ⟨orientedBoundary (q + 1) c.1, h⟩ :=
  ⟨fun _ => LinearEquiv.ofBijective _ bijective_orientedChainsToFinsupp, fun _ _ _ => rfl,
    fun _ c => ⟨orientedBoundary_mem c.2, simplicialBoundaryMap_orientedChainsToFinsupp c⟩⟩

/-! ### Cycles -/

/-- Every `0`-chain is a cycle. -/
theorem isOrientedCycle_zero_iff {c : (Fin 1 → V) →₀ ℤ} :
    IsOrientedCycle K 0 c ↔ c ∈ orientedChains K 0 :=
  ⟨And.left, fun h => ⟨h, rfl⟩⟩

/-- The boundary of a chain is a cycle. -/
theorem isOrientedCycle_boundary {c : (Fin (p + 2) → V) →₀ ℤ} (hc : c ∈ orientedChains K (p + 1)) :
    IsOrientedCycle K p (orientedBoundary (p + 1) c) :=
  ⟨orientedBoundary_mem hc, orientedBoundary_comp hc⟩

/-- An oriented edge is a chain and not a cycle: its boundary is its end minus its start. -/
theorem not_isOrientedCycle_edge {v : Fin 2 → V} (hv : IsSimplexOrdering K v) :
    simplexChain v ∈ orientedChains K 1 ∧ ¬ IsOrientedCycle K 1 (simplexChain v) := by
  refine ⟨simplexChain_mem hv, fun h => ?_⟩
  have h1 := DFunLike.congr_fun ((orientedBoundary_simplexChain v).symm.trans h.2) (v ∘ Fin.succ)
  rw [Fin.sum_univ_two] at h1
  have h2 : simplexChain (v ∘ Fin.succAbove 0) (v ∘ Fin.succ) = 1 := by
    rw [Fin.succAbove_zero]
    exact (simplexChain_comp (hv.1.comp (Fin.succ_injective _)) 1).trans (by simp)
  have h3 : simplexChain (v ∘ Fin.succAbove 1) (v ∘ Fin.succ) = 0 :=
    simplexChain_eq_zero fun π h => by
      have h4 := hv.1 (congrFun h 0)
      have h5 : π 0 = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [h5] at h4
      exact absurd h4 (by decide)
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, h2, h3] at h1
  simp at h1

/-! ### Fundamental cycles -/

/-- The boundary of the oriented simplex `[0, …, n + 1]` is the fundamental cycle of the boundary
sphere of this simplex for its standard orientation, in which `(w₁, …, w_{n+1})` is positive when
`(x, w₁, …, w_{n+1})`, with the missing vertex `x`, is an even permutation of `(0, …, n + 1)`. -/
theorem isFundamentalCycle_sphere (n : ℕ) :
    IsFundamentalCycle (PreAbstractSimplicialComplex.skeleton (Fin (n + 2)) n)
      (PreAbstractSimplicialComplex.simplexBoundaryOrientation (n + 1))
      (orientedBoundary (n + 1) (simplexChain id)) := by
  have hmem : simplexChain (id : Fin (n + 2) → Fin (n + 2)) ∈
      orientedChains (PreAbstractSimplicialComplex.skeleton (Fin (n + 2)) (n + 1)) (n + 1) :=
    simplexChain_mem ⟨injective_id, Finset.univ_nonempty.image _, Finset.card_image_le.trans
      (by rw [Finset.card_univ, Fintype.card_fin])⟩
  have h := orientedBoundary_mem hmem
  refine ⟨⟨⟨fun v hv => ⟨(h.1 v hv).1, Finset.univ_nonempty.image _, Finset.card_image_le.trans
    (by rw [Finset.card_univ, Fintype.card_fin])⟩, h.2⟩, orientedBoundary_comp hmem⟩,
    fun w hw => ?_⟩
  obtain ⟨σ, rfl⟩ := Fin.exists_perm_comp_succ_eq hw.1
  have hval : orientedBoundary (n + 1) (simplexChain id)
      ((σ : Fin (n + 2) → Fin (n + 2)) ∘ Fin.succ) = (Perm.sign σ : ℤ) := by
    rw [orientedBoundary_apply, Finset.sum_eq_single (σ : Fin (n + 2) → Fin (n + 2))]
    · exact simplexChain_comp injective_id σ
    · intro v hv hvσ
      obtain ⟨hv, hv'⟩ := Finset.mem_filter.1 hv
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin (n + 2)), id ∘ π = v := by
        by_contra h
        exact Finsupp.mem_support_iff.1 hv (simplexChain_eq_zero fun π hπ => h ⟨π, hπ⟩)
      subst hπ
      exact absurd (congrArg DFunLike.coe (Fin.perm_comp_succ_injective _ hv')) hvσ
    · intro hσ
      by_contra h
      exact hσ (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, rfl⟩)
  rw [hval]
  by_cases hσ : Perm.sign σ = 1
  · rw [if_pos ((PreAbstractSimplicialComplex.comp_succ_mem_simplexBoundaryOrientation σ).2 hσ),
      hσ]
    rfl
  · rw [if_neg (mt (PreAbstractSimplicialComplex.comp_succ_mem_simplexBoundaryOrientation σ).1 hσ),
      (Int.units_eq_one_or _).resolve_left hσ]
    rfl

/-- The six-vertex projective plane has no fundamental cycle. -/
theorem not_isFundamentalCycle_projectivePlane (P : Set (Fin 3 → Fin 6))
    (c : (Fin 3 → Fin 6) →₀ ℤ) :
    ¬ IsFundamentalCycle HemiIcosahedron.complex.toPreAbstractSimplicialComplex P c := by
  intro h
  have h1 : orientedChainsToFinsupp HemiIcosahedron.complex 2 ⟨c, h.1.1⟩ = 0 := by
    refine HemiIcosahedron.eq_zero_of_d_eq_zero _ ?_
    rw [AbstractSimplicialComplex.d_hom_succ]
    refine (simplicialBoundaryMap_orientedChainsToFinsupp ⟨c, h.1.1⟩).trans ?_
    have h2 : (⟨orientedBoundary 2 c, orientedBoundary_mem h.1.1⟩ : orientedChains
        HemiIcosahedron.complex.toPreAbstractSimplicialComplex 1) = 0 := Subtype.ext h.1.2
    rw [h2]
    exact map_zero _
  have h3 := h.2 _ (isSimplexOrdering_vertex (HemiIcosahedron.tri 0))
  have h4 : c (HemiIcosahedron.tri 0).vertex = 0 := DFunLike.congr_fun h1 (HemiIcosahedron.tri 0)
  rw [h4] at h3
  exact absurd h3 (by split_ifs <;> decide)

/-- In dimension three the fundamental cycles are those of the orientations of the library: if every
edge and every triangle of `K` is surrounded as in a closed manifold, a set of positive orderings of
the tetrahedra is an orientation of `K` exactly when `K` has a fundamental cycle for it. -/
theorem isOrientation_iff_exists_isFundamentalCycle (hK : K.IsSingularManifold)
    {P : Set (Fin 4 → V)} (hP : ∀ v ∈ P, IsSimplexOrdering K v) :
    K.IsOrientation P ↔ ∃ c, IsFundamentalCycle K P c := by
  classical
  have hlink : ∀ w : Fin 3 → V, IsSimplexOrdering K w → ∃ a b, a ≠ b ∧
      ∀ x, IsSimplexOrdering K (Fin.cons x w : Fin 4 → V) ↔ x = a ∨ x = b := fun w hw => by
    obtain ⟨a, b, hab, h⟩ := hK.2.2.2 _ hw.2
      (by rw [Finset.card_image_of_injective _ hw.1, Finset.card_univ, Fintype.card_fin])
    refine ⟨a, b, hab, fun x => ?_⟩
    have h1 : Finset.univ.image (Fin.cons x w : Fin 4 → V) = {x} ∪ Finset.univ.image w := by
      rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.image_insert, Finset.map_eq_image,
        Finset.image_image]
      rfl
    have h2 : {x} ∈ (K.link (Finset.univ.image w)).faces ↔ x = a ∨ x = b := by
      rw [h, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.singleton_inj, Finset.singleton_inj]
    rw [← h2, IsSimplexOrdering, h1, Fin.cons_injective_iff]
    constructor
    · rintro ⟨⟨h3, -⟩, h4⟩
      exact ⟨Finset.singleton_nonempty x, Finset.disjoint_singleton_left.2 fun h5 => h3 (by
        simpa using h5), h4⟩
    · rintro ⟨-, h3, h4⟩
      exact ⟨⟨fun h5 => Finset.disjoint_singleton_left.1 h3 (by simpa using h5), hw.1⟩, h4⟩
  have hsum : ∀ c ∈ orientedChains K 3, ∀ w : Fin 3 → V, ∀ a b, a ≠ b →
      (∀ x, IsSimplexOrdering K (Fin.cons x w : Fin 4 → V) ↔ x = a ∨ x = b) →
      orientedBoundary 3 c w = c (Fin.cons a w) + c (Fin.cons b w) := fun c hc w a b hab h => by
    have h1 : (Fin.cons a w : Fin 4 → V) ≠ Fin.cons b w := fun h => hab (congrFun h 0)
    rw [orientedBoundary_apply, ← Finset.sum_pair h1]
    refine Finset.sum_subset (fun v hv => ?_) fun v hv hv' => ?_
    · obtain ⟨hvc, hvw⟩ := Finset.mem_filter.1 hv
      subst hvw
      have h2 := hc.1 v (Finsupp.mem_support_iff.1 hvc)
      rw [← Fin.cons_self_tail v] at h2
      rw [Finset.mem_insert, Finset.mem_singleton]
      refine ((h _).1 h2).imp (fun h => ?_) fun h => ?_
      · rw [← h, Fin.cons_self_tail]
      · rw [← h, Fin.cons_self_tail]
    · by_contra h2
      refine hv' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h2, ?_⟩)
      rw [Finset.mem_insert, Finset.mem_singleton] at hv
      obtain rfl | rfl := hv <;> rfl
  constructor
  · intro h
    have hfin : (Function.support fun v : Fin 4 → V =>
        if IsSimplexOrdering K v then if v ∈ P then (1 : ℤ) else -1 else 0).Finite := by
      refine (hK.1.biUnion fun t _ => Set.Finite.pi' fun _ : Fin 4 => t.finite_toSet).subset
        fun v hv => ?_
      have h1 : IsSimplexOrdering K v := by
        by_contra h1
        exact hv (if_neg h1)
      exact Set.mem_biUnion h1.2 fun i =>
        Finset.mem_coe.2 (Finset.mem_image_of_mem v (Finset.mem_univ i))
    have hval : ∀ v, IsSimplexOrdering K v → Finsupp.ofSupportFinite _ hfin v =
        if v ∈ P then 1 else -1 := fun v hv => if_pos hv
    have hmem : Finsupp.ofSupportFinite _ hfin ∈ orientedChains K 3 := by
      refine ⟨fun v hv => ?_, fun v π => ?_⟩
      · by_contra h1
        exact hv (if_neg h1)
      · by_cases hv : IsSimplexOrdering K v
        · rw [hval v hv, hval _ ((isSimplexOrdering_comp π).2 hv)]
          have h1 := h.2.1 v hv.1 hv.2 π
          rcases Int.units_eq_one_or (Perm.sign π) with h2 | h2 <;> by_cases h3 : v ∈ P <;>
            simp [h1, h2, h3]
        · exact (if_neg (mt (isSimplexOrdering_comp π).1 hv)).trans
            ((mul_eq_zero_of_right _ (if_neg hv)).symm)
    refine ⟨_, ⟨hmem, Finsupp.ext fun w => ?_⟩, hval⟩
    by_cases hw : IsSimplexOrdering K w
    · obtain ⟨a, b, hab, hx⟩ := hlink w hw
      rw [hsum _ hmem w a b hab hx]
      have ha := (hx a).2 (Or.inl rfl)
      have hb := (hx b).2 (Or.inr rfl)
      have h1 := h.2.2.1 _ _ ha.1 ha.2 hb.1 hb.2 hab fun i hi => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
        rfl
      rw [hval _ ha, hval _ hb]
      by_cases h3 : (Fin.cons b w : Fin 4 → V) ∈ P <;> simp [h1, h3]
    · exact not_not.1 (mt ((orientedBoundary_mem hmem).1 w) hw)
  · rintro ⟨c, hc⟩
    refine ⟨hP, fun v hv1 hv2 π => ?_, fun v w hv1 hv2 hw1 hw2 h0 h => ?_, hK.1, hK.2.1⟩
    · have h1 := hc.1.1.2 v π
      rw [hc.2 v ⟨hv1, hv2⟩, hc.2 _ ((isSimplexOrdering_comp π).2 ⟨hv1, hv2⟩)] at h1
      rcases Int.units_eq_one_or (Perm.sign π) with h2 | h2 <;> by_cases h3 : v ∈ P <;>
        by_cases h4 : v ∘ π ∈ P <;> simp [h2, h3, h4] at h1 ⊢
    · have hvw : Fin.tail w = Fin.tail v := funext fun i => (h i.succ (Fin.succ_ne_zero i)).symm
      have htail : IsSimplexOrdering K (Fin.tail v) := by
        refine ⟨hv1.comp (Fin.succ_injective _), (K.isRelLowerSet_faces hv2).2 ?_
          (Finset.univ_nonempty.image _)⟩
        exact Finset.image_subset_iff.2 fun i _ =>
          Finset.mem_image_of_mem v (Finset.mem_univ i.succ)
      obtain ⟨a, b, hab, hx⟩ := hlink _ htail
      have h1 := (hsum c hc.1.1 _ a b hab hx).symm.trans (DFunLike.congr_fun hc.1.2 (Fin.tail v))
      have h2 : c v + c w = 0 := by
        have hv' : IsSimplexOrdering K (Fin.cons (v 0) (Fin.tail v) : Fin 4 → V) := by
          rw [Fin.cons_self_tail]
          exact ⟨hv1, hv2⟩
        have hw' : IsSimplexOrdering K (Fin.cons (w 0) (Fin.tail v) : Fin 4 → V) := by
          rw [← hvw, Fin.cons_self_tail]
          exact ⟨hw1, hw2⟩
        have hv3 : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
        have hw3 : w = Fin.cons (w 0) (Fin.tail v) := by rw [← hvw, Fin.cons_self_tail]
        rw [hv3, hw3]
        obtain h3 | h3 := (hx _).1 hv' <;> obtain h4 | h4 := (hx _).1 hw'
        · exact absurd (h3.trans h4.symm) h0
        · rw [h3, h4]
          exact h1
        · rw [h3, h4, add_comm]
          exact h1
        · exact absurd (h3.trans h4.symm) h0
      rw [hc.2 v ⟨hv1, hv2⟩, hc.2 w ⟨hw1, hw2⟩] at h2
      by_cases h3 : v ∈ P <;> by_cases h4 : w ∈ P <;> simp [h3, h4] at h2 ⊢

/-- The fundamental cycle is determined by the complex and its orientation. -/
theorem isFundamentalCycle_unique {P : Set (Fin (p + 1) → V)} {c d : (Fin (p + 1) → V) →₀ ℤ}
    (hc : IsFundamentalCycle K P c) (hd : IsFundamentalCycle K P d) : c = d := by
  ext v
  by_cases hv : IsSimplexOrdering K v
  · rw [hc.2 v hv, hd.2 v hv]
  · rw [not_not.1 (mt (hc.1.1.1 v) hv), not_not.1 (mt (hd.1.1.1 v) hv)]

/-! ### Stellar subdivision -/

/-- The subdivision map on an oriented simplex that has `s` as a face: the vertices of `s` are
replaced by the new vertex `a`, one at a time. -/
theorem stellarChain_simplex {s : Finset V} {v : Fin (p + 1) → V} (hs : s ⊆ Finset.univ.image v)
    (a : V) :
    stellarChain s a p (simplexChain v) = ∑ i with v i ∈ s, simplexChain (update v i a) := by
  simp only [simplexChain]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  have h1 : Finset.univ.image (v ∘ π) = Finset.univ.image v := by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  rw [stellarChain, Finsupp.linearCombination_single, h1, if_pos hs, Finset.smul_sum,
    Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp π fun i => if v i ∈ s then _ else _]
  refine Finset.sum_congr rfl fun i _ => if_congr Iff.rfl ?_ rfl
  have h2 : update v (π i) a ∘ π = update (v ∘ π) i a := by
    rw [update_comp_equiv, symm_apply_apply]
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, h2]

/-- The subdivision map does not change an oriented simplex that does not have `s` as a face. -/
theorem stellarChain_simplex_of_not_subset {s : Finset V} {v : Fin (p + 1) → V}
    (hs : ¬ s ⊆ Finset.univ.image v) (a : V) :
    stellarChain s a p (simplexChain v) = simplexChain v := by
  rw [simplexChain, map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have h1 : Finset.univ.image (v ∘ π) = Finset.univ.image v := by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  rw [stellarChain, Finsupp.linearCombination_single, h1, if_neg hs, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-- The subdivision at the edge `{0, 1}` with the new vertex `3` cuts the oriented triangle
`[0, 1, 2]` into the halves `[3, 1, 2]` and `[0, 3, 2]`. -/
theorem stellarChain_triangle :
    stellarChain {0, 1} (3 : ℕ) 2 (simplexChain ![0, 1, 2]) =
      simplexChain ![3, 1, 2] + simplexChain ![0, 3, 2] := by
  rw [stellarChain_simplex (by decide), Finset.sum_filter, Fin.sum_univ_three]
  have h0 : update ![0, 1, 2] 0 3 = ![3, 1, 2] := by decide
  have h1 : update ![0, 1, 2] 1 3 = ![0, 3, 2] := by decide
  rw [if_pos (by decide), if_pos (by decide), if_neg (by decide), add_zero, h0, h1]

/-- For a new vertex `a`, the subdivision map is a chain map from the chains of `K` to the chains of
the stellar subdivision of `K` on `s`. -/
theorem stellarChain_mem_and_boundary {s : Finset V} {a : V} (ha : a ∉ K.vertices)
    {c : (Fin (p + 2) → V) →₀ ℤ} (hc : c ∈ orientedChains K (p + 1)) :
    stellarChain s a (p + 1) c ∈ orientedChains (K.stellarSubdivisionB s a) (p + 1) ∧
      orientedBoundary (p + 1) (stellarChain s a (p + 1) c) =
        stellarChain s a p (orientedBoundary (p + 1) c) :=
  ⟨stellarChain_mem hc ha, orientedBoundary_stellarChain hc⟩

/-- In dimension three the subdivision map carries the fundamental cycle of an oriented complex to
the fundamental cycle of the subdivided complex, with the orientation that the library gives to a
stellar subdivision. -/
theorem isFundamentalCycle_stellarOrientation {s : Finset V} {a : V} (ha : a ∉ K.vertices)
    {P : Set (Fin 4 → V)} (hP : K.IsOrientation P) {c : (Fin 4 → V) →₀ ℤ}
    (hc : IsFundamentalCycle K P c) :
    IsFundamentalCycle (K.stellarSubdivisionB s a)
      (PreAbstractSimplicialComplex.stellarOrientation P s a) (stellarChain s a 3 c) :=
  isFundamentalCycle_stellarChain hc hP.1 hP.2.2.2.2 ha

end Published3.OrientedChainSanity
