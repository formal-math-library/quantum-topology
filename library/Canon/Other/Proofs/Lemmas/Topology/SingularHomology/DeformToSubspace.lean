import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SphericalTriangles

/-!
# Second homology carried by a subspace

Let a path-connected space have trivial second homotopy and let a subspace have the same
fundamental group at one of its points. Then every 2-chain, with any coefficients, whose boundary
lies in a path-connected part of the subspace at that point differs by a boundary from a chain in the
subspace: the corners of its triangles are pulled to a base point, their edges then go into the
subspace, and each triangle left with its edges there differs by a boundary from one inside.

## Main results

* `Canon.exists_sub_boundary_mem_twistedWithin_of_piTwo`
-/

noncomputable section

open Finsupp Set
open scoped Topology Topology.Homotopy

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {n : ℕ}

/-- A chain deformed simplex by simplex consists of the ends of the deformations. -/
lemma linearCombination_endSimplex_mem {P Q : Set (SingularSimplex X n)}
    (G : SingularSimplex X n → C(ClosedSimplex n × unitInterval, X))
    (h : ∀ σ ∈ P, endSimplex (G σ) ∈ Q) {c : TwistedChains X R n}
    (hc : c ∈ supported R R P) :
    linearCombination R (fun σ ↦ single (endSimplex (G σ)) (1 : R)) c ∈ supported R R Q := by
  rw [linearCombination_apply]
  exact Submodule.sum_mem _ fun σ hσ ↦
    Submodule.smul_mem _ _ (single_mem_supported R 1 (h σ (hc hσ)))

/-- The standard edge between two given vertices of a facet of the triangle. -/
def triangleEdgePath (i : Fin 3) {a b : Fin 3} (ha : i.succAbove 0 = a) (hb : i.succAbove 1 = b) :
    Path (simplexVertex a) (simplexVertex b) where
  toFun t := facetInclusion i (stdSimplexHomeomorphUnitInterval.symm t)
  source' := by
    rw [← ha, show stdSimplexHomeomorphUnitInterval.symm 0 = simplexVertex (0 : Fin 2) from
      stdSimplexHomeomorphUnitInterval.injective (by simp [simplexVertex, stdSimplex.vertex])]
    exact stdSimplex.map_vertex ..
  target' := by
    rw [← hb, show stdSimplexHomeomorphUnitInterval.symm 1 = simplexVertex (1 : Fin 2) from
      stdSimplexHomeomorphUnitInterval.injective (by simp [simplexVertex, stdSimplex.vertex])]
    exact stdSimplex.map_vertex ..

/-- The ends of a one-simplex are where one of its two weights is zero. -/
lemma homeomorph_apply_eq_zero_or_one {s : ClosedSimplex 1} (hs : ∃ k, s k = 0) :
    stdSimplexHomeomorphUnitInterval s = 0 ∨ stdSimplexHomeomorphUnitInterval s = 1 := by
  obtain ⟨k, hk⟩ := hs
  have := stdSimplex.sum_eq_one s
  rw [Fin.sum_univ_two] at this
  fin_cases k
  · exact Or.inr (Subtype.ext (show s 1 = 1 by simp_all))
  · exact Or.inl (Subtype.ext (show s 1 = 0 from hk))

variable [PathConnectedSpace X] {A : Set X} {a : A}

/-- A chain with boundary in a path-connected set becomes, up to a boundary and a chain in the
set, one with all corners at a point of it. -/
lemma exists_deformed_corners {B : Set X} (hB : IsPathConnected B) {x₀ : X} (hx₀ : x₀ ∈ B)
    {c : TwistedChains X R 2} (hc : chainBoundary X R 1 c ∈ twistedWithin R B 1) :
    ∃ c' ∈ supported R R {σ : SingularSimplex X 2 | ∀ i, σ (simplexVertex i) = x₀},
      chainBoundary X R 1 c' ∈ twistedWithin R B 1 ∧
        ∃ w, chainBoundary X R 2 w - (c' - c) ∈ twistedWithin R B 2 := by
  classical
  let γ : ∀ x : X, Path x x₀ := fun x ↦
    if hx : x ∈ B then (hB.joinedIn x hx x₀ hx₀).somePath else PathConnectedSpace.somePath x x₀
  have hγ : ∀ x ∈ B, ∀ u, γ x u ∈ B := fun x hx u ↦ by
    simp only [γ, dif_pos hx]
    exact JoinedIn.somePath_mem _ u
  choose F hF₀ hF hFB using fun p : SingularSimplex X 1 ↦
    show ∃ F : C(ClosedSimplex 1 × unitInterval, X), (∀ t, F (t, 0) = p t) ∧
      (∀ i s u, F (facetInclusion i s, u) = γ (p.face i s) u) ∧
      (range p ⊆ B → ∀ q, F q ∈ B) by
    by_cases hp : range p ⊆ B
    · let p' : SingularSimplex B 1 := ⟨fun t ↦ ⟨p t, hp (mem_range_self t)⟩, by fun_prop⟩
      obtain ⟨F, h0, hF⟩ := exists_simplexHomotopy (n := 0) p'
        (fun i ↦ ⟨fun q ↦ ⟨γ (p (facetInclusion i (simplexVertex 0))) q.2,
          hγ _ (hp (mem_range_self _)) _⟩, by fun_prop⟩)
        (fun t u ↦ ⟨γ (p t) u, hγ _ (hp (mem_range_self t)) u⟩)
        (fun i s ↦ Subtype.ext <| (γ _).source.trans
          (by rw [Subsingleton.elim s (simplexVertex 0)]; rfl))
        (fun i s _ u ↦ Subtype.ext <| by
          show γ _ u = γ _ u
          rw [Subsingleton.elim s (simplexVertex 0)])
      refine ⟨⟨fun q ↦ F q, by fun_prop⟩, fun t ↦ congrArg Subtype.val (h0 t), fun i s u ↦ ?_,
        fun _ q ↦ (F q).2⟩
      show (F (facetInclusion i s, u) : X) = _
      rw [hF, Subsingleton.elim s (simplexVertex 0)]
      rfl
    obtain ⟨F, h0, hF⟩ := exists_simplexHomotopy (n := 0) p
      (fun i ↦ ⟨fun q ↦ γ (p.face i q.1) q.2, by
        have e : (fun q : ClosedSimplex 0 × unitInterval ↦ γ (p.face i q.1) q.2) =
            fun q ↦ γ (p.face i (simplexVertex 0)) q.2 := funext fun q ↦ by
          rw [Subsingleton.elim q.1 (simplexVertex 0)]
        rw [e]
        fun_prop⟩)
      (fun t u ↦ γ (p t) u) (fun i s ↦ (γ _).source) (fun _ _ _ _ ↦ rfl)
    exact ⟨F, h0, hF, fun h ↦ absurd h hp⟩
  have hFv : ∀ p s u, (∃ k, s k = 0) → F p (s, u) = γ (p s) u := fun p s u ⟨k, hk⟩ ↦ by
    obtain ⟨s₀, rfl⟩ := exists_facetInclusion_eq hk
    exact hF p k s₀ u
  choose G hG₀ hG using fun σ : SingularSimplex X 2 ↦ exists_simplexHomotopy σ
    (fun i ↦ F (σ.face i)) (fun t u ↦ γ (σ t) u) (fun i s ↦ hF₀ _ s)
    (fun i s hs u ↦ hFv _ s u hs)
  obtain ⟨w, hw⟩ := exists_boundary_eq_deformed_sub G F hG₀ hG hFB hc
  refine ⟨_, linearCombination_endSimplex_mem (P := univ)
    (Q := {σ | ∀ i, σ (simplexVertex i) = x₀}) G (fun σ _ i ↦ ?_)
    (by rw [supported_univ]; trivial), ?_, w, hw⟩
  · obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj.symm
    have hv : (simplexVertex (j.succAbove k) : ClosedSimplex 2) =
        facetInclusion j (simplexVertex k) := (stdSimplex.map_vertex ..).symm
    rw [endSimplex_apply, hv, hG, hFv _ _ _ ⟨k + 1, by
      fin_cases k <;> simp [simplexVertex, stdSimplex.vertex]⟩]
    exact (γ _).target
  · have h := (EdgeTwist.trivial X R).boundary_mem_within hw
    rw [map_sub, EdgeTwist.boundary_boundary, zero_sub, map_sub, neg_sub] at h
    simpa using sub_mem hc h

omit [PathConnectedSpace X] in
/-- A based loop is homotopic to one in a subspace with the same fundamental group. -/
lemma exists_homotopic_map (hπ₁ : Function.Surjective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) a))
    (P : Path (a : X) a) : ∃ l : Path a a, P.Homotopic (l.map continuous_subtype_val) := by
  obtain ⟨g, hg⟩ := hπ₁ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P))
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  exact ⟨l, Path.Homotopic.Quotient.eq.1
    ((congrArg FundamentalGroup.toPath hg).symm.trans rfl)⟩

omit [PathConnectedSpace X] in
/-- A chain with boundary in a subspace with the same fundamental group and all corners at a point
of it becomes, up to a boundary and a chain in the subspace, one with edges in it. -/
lemma exists_deformed_edges (hπ₁ : Function.Surjective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) a))
    {c : TwistedChains X R 2} (hc : chainBoundary X R 1 c ∈ twistedWithin R A 1)
    (hv : c ∈ supported R R {σ : SingularSimplex X 2 | ∀ i, σ (simplexVertex i) = a}) :
    ∃ c' ∈ supported R R {σ : SingularSimplex X 2 |
        (∀ i, σ (simplexVertex i) = a) ∧ ∀ i, range (σ.face i) ⊆ A},
      ∃ w, chainBoundary X R 2 w - (c' - c) ∈ twistedWithin R A 2 := by
  classical
  let P : ∀ p : SingularSimplex X 1, p (simplexVertex 0) = a → p (simplexVertex 1) = a →
      Path (a : X) a := fun p h0 h1 ↦
    { toFun := fun t ↦ p (stdSimplexHomeomorphUnitInterval.symm t)
      source' := by
        rw [← h0]; congr
        exact stdSimplexHomeomorphUnitInterval.injective
          (by simp [simplexVertex, stdSimplex.vertex])
      target' := by
        rw [← h1]; congr
        exact stdSimplexHomeomorphUnitInterval.injective
          (by simp [simplexVertex, stdSimplex.vertex]) }
  have hex : ∀ p : SingularSimplex X 1, ∃ F : C(ClosedSimplex 1 × unitInterval, X),
      (∀ s, F (s, 0) = p s) ∧ (∀ s, (∃ k, s k = 0) → ∀ u, F (s, u) = p s) ∧
      (p (simplexVertex 0) = a → p (simplexVertex 1) = a → ∀ s, F (s, 1) ∈ A) ∧
      (range p ⊆ A → ∀ q, F q ∈ A) := by
    intro p
    by_cases hp : range p ⊆ A
    · exact ⟨p.comp ContinuousMap.fst, fun _ ↦ rfl, fun _ _ _ ↦ rfl,
        fun _ _ s ↦ hp ⟨s, rfl⟩, fun _ q ↦ hp ⟨q.1, rfl⟩⟩
    by_cases h : p (simplexVertex 0) = a ∧ p (simplexVertex 1) = a
    · obtain ⟨l, ⟨K⟩⟩ := exists_homotopic_map hπ₁ (P p h.1 h.2)
      refine ⟨⟨fun q ↦ K (q.2, stdSimplexHomeomorphUnitInterval q.1), by fun_prop⟩,
        fun s ↦ (K.apply_zero _).trans
          (congrArg p (stdSimplexHomeomorphUnitInterval.symm_apply_apply s)), fun s hs u ↦ ?_,
        fun _ _ s ↦ ?_, fun h' ↦ absurd h' hp⟩
      · show K (u, stdSimplexHomeomorphUnitInterval s) = p s
        rw [K.eq_fst u (homeomorph_apply_eq_zero_or_one hs)]
        exact congrArg p (stdSimplexHomeomorphUnitInterval.symm_apply_apply s)
      · exact (K.apply_one (stdSimplexHomeomorphUnitInterval s)).symm ▸
          (l (stdSimplexHomeomorphUnitInterval s)).2
    · exact ⟨p.comp ContinuousMap.fst, fun _ ↦ rfl, fun _ _ _ ↦ rfl,
        fun h0 h1 ↦ absurd ⟨h0, h1⟩ h, fun h' ↦ absurd h' hp⟩
  choose F hF₀ hFv hFA hFB using hex
  choose G hG₀ hG using fun σ : SingularSimplex X 2 ↦ exists_simplexHomotopy σ
    (fun i ↦ F (σ.face i)) (fun t _ ↦ σ t) (fun i s ↦ hF₀ _ s)
    (fun i s hs u ↦ hFv _ s hs u)
  obtain ⟨w, hw⟩ := exists_boundary_eq_deformed_sub G F hG₀ hG hFB hc
  refine ⟨_, linearCombination_endSimplex_mem (Q := {σ : SingularSimplex X 2 |
    (∀ i, σ (simplexVertex i) = a) ∧ ∀ i, range (σ.face i) ⊆ A}) G
    (fun σ hσ ↦ ⟨fun i ↦ ?_, ?_⟩) hv, w, hw⟩
  · obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj.symm
    have hvt : (simplexVertex (j.succAbove k) : ClosedSimplex 2) =
        facetInclusion j (simplexVertex k) := (stdSimplex.map_vertex ..).symm
    rw [endSimplex_apply, hvt, hG, hFv _ _ ⟨k + 1, by
      fin_cases k <;> simp [simplexVertex, stdSimplex.vertex]⟩]
    exact (congrArg σ hvt.symm).trans (hσ _)
  · rintro i _ ⟨s, rfl⟩
    show G σ (facetInclusion i s, 1) ∈ A
    rw [hG]
    exact hFA _ ((congrArg σ (stdSimplex.map_vertex ..)).trans (hσ _))
      ((congrArg σ (stdSimplex.map_vertex ..)).trans (hσ _)) s

omit [PathConnectedSpace X] in
/-- A triangle with edges and corners in a subspace whose fundamental group injects has the same
edges as a triangle inside it. -/
lemma exists_filling (hπ₁ : Function.Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) a))
    {σ : SingularSimplex X 2} (hv : ∀ i, σ (simplexVertex i) = a)
    (hA : ∀ i, range (σ.face i) ⊆ A) :
    ∃ τ : SingularSimplex X 2, range τ ⊆ A ∧ ∀ i, σ.face i = τ.face i := by
  have e2 : Fin.succAbove (2 : Fin 3) 0 = 0 ∧ Fin.succAbove (2 : Fin 3) 1 = 1 ∧
      Fin.succAbove (0 : Fin 3) 0 = 1 ∧ Fin.succAbove (0 : Fin 3) 1 = 2 ∧
      Fin.succAbove (1 : Fin 3) 0 = 0 ∧ Fin.succAbove (1 : Fin 3) 1 = 2 := by decide
  have hmem : ∀ i t, σ (facetInclusion i t) ∈ A := fun i t ↦ hA i ⟨t, rfl⟩
  let q : Fin 3 → Path a a := fun i ↦
    { toFun := fun t ↦ ⟨_, hmem i (stdSimplexHomeomorphUnitInterval.symm t)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext <| (congrArg σ (triangleEdgePath i rfl rfl).source).trans (hv _)
      target' := Subtype.ext <| (congrArg σ (triangleEdgePath i rfl rfl).target).trans (hv _) }
  have hX : (((q 2).trans (q 0)).map continuous_subtype_val).Homotopic
      ((q 1).map continuous_subtype_val) := by
    have h := (SimplyConnectedSpace.paths_homotopic
      ((triangleEdgePath 2 e2.1 e2.2.1).trans (triangleEdgePath 0 e2.2.2.1 e2.2.2.2.1))
      (triangleEdgePath 1 e2.2.2.2.2.1 e2.2.2.2.2.2)).map σ
    convert Path.Homotopic.pathCast h (hv 0).symm (hv 2).symm using 1
    · ext t
      simp only [Path.map_coe, Function.comp_apply, Path.cast_coe, Path.trans_apply]
      split_ifs <;> rfl
    · ext t; rfl
  obtain ⟨K⟩ : ((q 2).trans (q 0)).Homotopic (q 1) := Path.Homotopic.Quotient.eq.1
    (hπ₁ (a₁ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((q 2).trans (q 0))))
      (a₂ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q 1)))
      (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hX)))
  obtain ⟨T, hT1, hT0, hT2⟩ := Hurewicz.exists_triangle_trans (q 2) (q 0)
  let F : Fin 3 → C(ClosedSimplex 1 × unitInterval, A) := fun i ↦
    if i = 1 then ⟨fun p ↦ K (p.2, stdSimplexHomeomorphUnitInterval p.1), by fun_prop⟩
    else (SingularSimplex.face (n := 1) T i).comp ContinuousMap.fst
  obtain ⟨G, -, hG⟩ := exists_simplexHomotopy (n := 1) (T : SingularSimplex A 2) F (fun t _ ↦ T t)
    (fun i s ↦ by
      by_cases hi : i = 1
      · subst hi
        simp only [F, if_pos]
        exact (K.apply_zero _).trans (DFunLike.congr_fun hT1 s).symm
      · simp [F, if_neg hi])
    (fun i s hs u ↦ by
      by_cases hi : i = 1
      · subst hi
        simp only [F, if_pos]
        exact (K.eq_fst u (homeomorph_apply_eq_zero_or_one hs)).trans
          (DFunLike.congr_fun hT1 s).symm
      · simp only [F, if_neg hi]; rfl)
  refine ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)).comp (endSimplex G),
    by rintro _ ⟨t, rfl⟩; exact Subtype.prop _, fun i ↦ ContinuousMap.ext fun s ↦ ?_⟩
  show σ (facetInclusion i s) = (G (facetInclusion i s, 1) : X)
  rw [hG]
  have key : ∀ j, σ (facetInclusion j s) = (q j (stdSimplexHomeomorphUnitInterval s) : X) :=
    fun j ↦ congrArg (fun u ↦ σ (facetInclusion j u))
      (stdSimplexHomeomorphUnitInterval.symm_apply_apply s).symm
  fin_cases i
  · exact (key 0).trans (congrArg Subtype.val (DFunLike.congr_fun hT0 s).symm)
  · exact (key 1).trans (congrArg Subtype.val (K.apply_one _).symm)
  · exact (key 2).trans (congrArg Subtype.val (DFunLike.congr_fun hT2 s).symm)

/-- In a path-connected space without second homotopy every 2-chain with boundary in a
path-connected part, at the base point, of a subspace with the same fundamental group differs by a
boundary from a chain in the subspace. -/
theorem exists_sub_boundary_mem_twistedWithin_of_piTwo (hπ : ∀ x : X, Subsingleton (π_ 2 X x))
    (hπ₁ : Function.Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) a))
    {B : Set X} (hB : IsPathConnected B) (haB : (a : X) ∈ B) (hBA : B ⊆ A)
    {c : TwistedChains X R 2} (hc : chainBoundary X R 1 c ∈ twistedWithin R B 1) :
    ∃ w, c - chainBoundary X R 2 w ∈ twistedWithin R A 2 := by
  classical
  obtain ⟨c₁, hv, hc₁, w₁, hw₁⟩ := exists_deformed_corners hB haB hc
  obtain ⟨c₂, he, w₂, hw₂⟩ := exists_deformed_edges hπ₁.2 (twistedWithin_mono hBA hc₁) hv
  have key : ∀ σ : SingularSimplex X 2, ∃ w : TwistedChains X R 3,
      ((∀ i, σ (simplexVertex i) = a) ∧ ∀ i, range (σ.face i) ⊆ A) →
        single σ (1 : R) - chainBoundary X R 2 w ∈ twistedWithin R A 2 := fun σ ↦ by
    by_cases h : (∀ i, σ (simplexVertex i) = a) ∧ ∀ i, range (σ.face i) ⊆ A
    · obtain ⟨τ, hτ, hf⟩ := exists_filling hπ₁.1 h.1 h.2
      obtain ⟨w, hw⟩ := exists_boundary_eq_sub_of_face_eq (R := R) hπ hf
      exact ⟨w, fun _ ↦ by rw [hw, sub_sub_cancel]; exact single_mem_supported R 1 hτ⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose W hW using key
  refine ⟨linearCombination R W c₂ - w₂ - w₁, ?_⟩
  rw [map_sub, map_sub, show c - (chainBoundary X R 2 (linearCombination R W c₂) -
    chainBoundary X R 2 w₂ - chainBoundary X R 2 w₁) =
      (c₂ - chainBoundary X R 2 (linearCombination R W c₂)) +
        (chainBoundary X R 2 w₂ - (c₂ - c₁)) + (chainBoundary X R 2 w₁ - (c₁ - c)) by abel]
  refine add_mem (add_mem ?_ hw₂) (twistedWithin_mono hBA hw₁)
  rw [linearCombination_apply, Finsupp.sum, map_sum, ← sum_single c₂]
  nth_rw 1 [Finsupp.sum]
  rw [sum_single c₂, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun σ hσ ↦ ?_
  rw [map_smul, ← smul_single_one, ← smul_sub]
  exact Submodule.smul_mem _ _ (hW σ (he hσ))

end Canon
