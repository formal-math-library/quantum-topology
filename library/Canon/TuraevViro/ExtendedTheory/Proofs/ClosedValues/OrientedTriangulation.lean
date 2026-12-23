/-
Oriented triangulations from an orientation of the complex by positive orderings.
-/
import Canon.Bridge.Proofs.Export.Manifold.TriangulatedLinks
import Canon.Lemmas.Manifold.FundamentalCycleNeg
import Canon.Lemmas.ShortProofs.TuraevViro.ClosedValues.FundamentalCycle
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Triangulation.NegSigns
import Canon.Manifold.ModelChangeEuclidean

/-!
# Oriented triangulations of closed 3-manifolds from positive orderings

Let a triangulation of a connected closed oriented 3-manifold have an orientation of its complex
whose members are positive orderings.  Its complex is a singular manifold, and the signs that
make exactly the members negative give a fundamental cycle of the opposite orientation.

## Main results

* `ShortProofs.TVClosedValues.isSingularManifold_of_boundaryless`: the complex of a triangulated closed
  3-manifold is a singular manifold.
* `ShortProofs.TVClosedValues.exists_orientation_neg_isFundamentalCycle`: the oriented triangulation of the
  opposite orientation.
-/

open Set Module AlgebraicTopology PreAbstractSimplicialComplex TriangulationB
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TVClosedValues

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [BoundarylessManifold (𝓡∂ 3) X]

variable [CompactSpace X]

/-- A compact 3-manifold without boundary is a topological manifold whose boundary is empty. -/
theorem isTopologicalManifoldWithBoundary_of_boundaryless :
    Canon.IsTopologicalManifoldWithBoundary 3 (Manifold.OverEuclidean 3 X) ∧
      Canon.manifoldBoundary 3 (Manifold.OverEuclidean 3 X) = ∅ := by
  have : CompactSpace (Manifold.OverEuclidean 3 X) :=
    (Manifold.ModelChange.homeomorph (Manifold.halfSpaceInterior 3) X _).compactSpace
  have : SecondCountableTopology (Manifold.OverEuclidean 3 X) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) _
  exact ⟨Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      Canon.manifoldInterior_eq_univ_of_chartedSpace,
    Canon.manifoldBoundary_eq_empty_iff.2 Canon.manifoldInterior_eq_univ_of_chartedSpace⟩

/-- The complex of a triangulated closed 3-manifold is a singular manifold. -/
theorem isSingularManifold_of_boundaryless (U : TriangulationB X) :
    U.complex.toPreAbstractSimplicialComplex.IsSingularManifold := by
  obtain ⟨hM, hb⟩ := isTopologicalManifoldWithBoundary_of_boundaryless (X := X)
  exact Export.isSingularManifold_complex_of_manifold
    (U.mapHomeomorph (Manifold.ModelChange.homeomorph (Manifold.halfSpaceInterior 3) X _)) hM hb

/-- A triangulated closed 3-manifold with a point has a tetrahedron. -/
theorem nonempty_simplex_of_boundaryless [Nonempty X] (U : TriangulationB X) :
    Nonempty (U.Simplex 3) := by
  classical
  obtain ⟨hM, -⟩ := isTopologicalManifoldWithBoundary_of_boundaryless (X := X)
  obtain ⟨y⟩ : Nonempty U.complex.stdRealization :=
    U.toHomeomorph.toEquiv.nonempty_congr.2 inferInstance
  obtain ⟨s, hs, -⟩ := Set.mem_iUnion₂.1 y.2
  obtain ⟨t, htf, htc, -⟩ := Export.exists_tetrahedron_of_triangulation
    (U.mapHomeomorph (Manifold.ModelChange.homeomorph (Manifold.halfSpaceInterior 3) X _)) hM hs
  exact ⟨⟨t, htf, htc⟩⟩

open Classical in
/-- The sign that makes exactly the orderings in `Q` negative: `-1` on a tetrahedron whose
increasing order is in `Q`. -/
abbrev negSign (U : TriangulationB X) (Q : Set (Fin 4 → Fin U.numVertices)) (s : U.Simplex 3) :
    ℤˣ :=
  if ⇑s.vertex ∈ Q then -1 else 1

omit [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [BoundarylessManifold (𝓡∂ 3) X] [CompactSpace X] in
/-- An ordering is outside `Q` exactly when its sign is that of its tetrahedron. -/
theorem sign_eq_negSign_iff {U : TriangulationB X} {Q : Set (Fin 4 → Fin U.numVertices)}
    (hQ : U.complex.toPreAbstractSimplicialComplex.IsOrientation Q) (s : U.Simplex 3)
    (π : Equiv.Perm (Fin 4)) :
    Equiv.Perm.sign π = negSign U Q s ↔ ⇑s.vertex ∘ ⇑π ∉ Q := by
  have hf : Finset.univ.image ⇑s.vertex ∈ U.complex.faces := by
    rw [show Finset.univ.image ⇑s.vertex = s.1 from Finset.image_orderEmbOfFin_univ _ _]
    exact s.2.1
  rw [hQ.2.1 _ s.vertex.injective hf π, negSign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
    by_cases hs : ⇑s.vertex ∈ Q <;> simp [h, hs]

omit [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [BoundarylessManifold (𝓡∂ 3) X] [CompactSpace X] in
/-- Two tetrahedra on one triangle induce opposite signs on it. -/
theorem negSign_cancel {U : TriangulationB X} {Q : Set (Fin 4 → Fin U.numVertices)}
    (hQ : U.complex.toPreAbstractSimplicialComplex.IsOrientation Q) {s s' : U.Simplex 3}
    (hne : s ≠ s') {i i' : Fin 4} (h : s.1.erase (s.vertex i) = s'.1.erase (s'.vertex i')) :
    (-1) ^ (i : ℕ) * ((negSign U Q s : ℤˣ) : ℤ) +
      (-1) ^ (i' : ℕ) * ((negSign U Q s' : ℤˣ) : ℤ) = 0 := by
  classical
  have hmem : ∀ (u : U.Simplex 3) (π : Equiv.Perm (Fin 4)),
      Function.Injective (⇑u.vertex ∘ ⇑π) ∧ Finset.univ.image (⇑u.vertex ∘ ⇑π) ∈ U.complex.faces :=
    fun u π => ⟨u.vertex.injective.comp π.injective, by rw [u.image_vertex_comp]; exact u.2.1⟩
  have h0 : s.vertex i ≠ s'.vertex i' := fun e => hne (Subtype.ext (by
    rw [← Finset.insert_erase (Finset.orderEmbOfFin_mem s.1 s.2.2 i),
      ← Finset.insert_erase (Finset.orderEmbOfFin_mem s'.1 s'.2.2 i')]
    exact congrArg₂ insert e h))
  have key := hQ.2.2.1 (⇑s.vertex ∘ ⇑i.cycleRange.symm) (⇑s'.vertex ∘ ⇑i'.cycleRange.symm)
    (hmem s _).1 (hmem s _).2 (hmem s' _).1 (hmem s' _).2
    (by simpa [Fin.cycleRange_symm_zero] using h0) fun j hj => by
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
      simpa [Fin.cycleRange_symm_succ] using Simplex.vertex_succAbove_eq_of_erase_eq h k
  have h1 := (sign_eq_negSign_iff hQ s i.cycleRange.symm).not_left
  have h2 := sign_eq_negSign_iff hQ s' i'.cycleRange.symm
  rw [Equiv.Perm.sign_symm, Fin.sign_cycleRange] at h1 h2
  rw [← h2, h1.symm] at key
  generalize negSign U Q s = a at key ⊢
  generalize negSign U Q s' = b at key ⊢
  have hu : ∀ p q a b : ℤˣ, (¬ p = a ↔ q = b) → (p : ℤ) * a + (q : ℤ) * b = 0 := by decide
  have := hu _ _ a b key
  push_cast at this
  exact this

/-- **The oriented triangulation of the opposite orientation.**  If an orientation `Q` of the
complex of a triangulation of a connected closed 3-manifold consists of positive orderings for
`o`, some signs have exactly the other orderings of tetrahedra as positive ones, and their chain
is a fundamental cycle of `-o`. -/
theorem exists_orientation_neg_isFundamentalCycle [IsManifold (𝓡∂ 3) ∞ X] [ConnectedSpace X]
    (U : TriangulationB X) (o : Manifold.Orientation (𝓡∂ 3) X)
    {Q : Set (Fin 4 → Fin U.numVertices)}
    (hQ : U.complex.toPreAbstractSimplicialComplex.IsOrientation Q)
    (hpos : ∀ v ∈ Q, U.IsPositiveOrdering o v) :
    ∃ oU : U.Orientation 3, Manifold.IsFundamentalCycle (-o) oU.singularChain ∧
      ∀ v : Fin 4 → Fin U.numVertices, Function.Injective v →
        Finset.univ.image v ∈ U.complex.faces → (v ∈ oU.positiveOrderings ↔ v ∉ Q) := by
  classical
  have hK := isSingularManifold_of_boundaryless U
  have hmem : ∀ (u : U.Simplex 3) (j : Fin 4), u.vertex j ∈ u.1 := fun u j =>
    Finset.orderEmbOfFin_mem u.1 u.2.2 j
  let oU : U.Orientation 3 :=
    { sign := negSign U Q
      boundary_eq_zero := fun t ht => by
        rw [finsum_eq_sum_of_fintype, ← Finset.sum_product']
        rw [Finset.univ_product_univ, ← Finset.sum_filter]
        set P := (Finset.univ.filter fun p : U.Simplex 3 × Fin 4 =>
          p.1.1.erase (p.1.vertex p.2) = t) with hP
        rcases P.eq_empty_or_nonempty with h | ⟨⟨s, i⟩, hsi⟩
        · rw [h, Finset.sum_empty]
        have hs : s.1.erase (s.vertex i) = t := (Finset.mem_filter.1 hsi).2
        have ht3 : t.card = 3 := hs ▸ (s.face i).2.2
        obtain ⟨a, b, hab, h2⟩ := hK.exists_two_tetrahedra ht ht3
        have hval : ∀ p ∈ P, p.1.vertex p.2 = a ∨ p.1.vertex p.2 = b := fun p hp => by
          have hp' : p.1.1.erase (p.1.vertex p.2) = t := (Finset.mem_filter.1 hp).2
          refine (h2 _).1 ⟨hp' ▸ Finset.notMem_erase _ _, ?_⟩
          rw [← hp', Finset.insert_erase (hmem _ _)]
          exact p.1.2.1
        have hex : ∀ x, (x = a ∨ x = b) → ∃ p ∈ P, p.1.vertex p.2 = x := fun x hx => by
          obtain ⟨hxt, hf⟩ := (h2 x).2 hx
          let u : U.Simplex 3 := ⟨insert x t, hf, by rw [Finset.card_insert_of_notMem hxt, ht3]⟩
          obtain ⟨j, hj⟩ : ∃ j, u.vertex j = x :=
            ((Finset.range_orderEmbOfFin u.1 u.2.2).symm ▸
              Finset.mem_coe.2 (Finset.mem_insert_self x t) : x ∈ Set.range u.vertex)
          refine ⟨(u, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hj⟩
          show (insert x t).erase (u.vertex j) = t
          rw [hj, Finset.erase_insert hxt]
        have huniq : ∀ p ∈ P, ∀ p' ∈ P, p.1.vertex p.2 = p'.1.vertex p'.2 → p = p' := by
          rintro ⟨u, j⟩ hp ⟨u', j'⟩ hp' e
          obtain rfl : u = u' := Subtype.ext (by
            rw [← Finset.insert_erase (hmem u j), ← Finset.insert_erase (hmem u' j')]
            exact congrArg₂ insert e
              ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp').2.symm))
          exact Prod.ext rfl (u.vertex.injective e)
        obtain ⟨p, hp, hpa⟩ := hex a (Or.inl rfl)
        obtain ⟨p', hp', hpb⟩ := hex b (Or.inr rfl)
        have hpp : p ≠ p' := fun e => hab (hpa.symm.trans (e ▸ hpb))
        have hset : P = {p, p'} := by
          ext x
          rw [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hx => (hval x hx).imp (fun e => huniq x hx p hp (e.trans hpa.symm))
            (fun e => huniq x hx p' hp' (e.trans hpb.symm)), ?_⟩
          rintro (rfl | rfl) <;> assumption
        rw [hset, Finset.sum_pair hpp]
        refine negSign_cancel hQ (fun e => hpp ?_)
          ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp').2.symm)
        have e' := (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp').2.symm
        obtain ⟨u, j⟩ := p
        obtain ⟨u', j'⟩ := p'
        obtain rfl : u = u' := e
        exact Prod.ext rfl (u.vertex.injective ((Finset.erase_injOn u.1) (hmem u j) (hmem u j') e')) }
  have hiff : ∀ v : Fin 4 → Fin U.numVertices, Function.Injective v →
      Finset.univ.image v ∈ U.complex.faces → (v ∈ oU.positiveOrderings ↔ v ∉ Q) := by
    intro v hv hf
    obtain ⟨s, π, rfl⟩ := Simplex.exists_vertex_comp_eq hv hf
    exact (oU.vertex_comp_mem_positiveOrderings_iff s π).trans (sign_eq_negSign_iff hQ s π)
  refine ⟨oU, ?_, hiff⟩
  -- one tetrahedron and an ordering of it in `Q`
  obtain ⟨s⟩ := nonempty_simplex_of_boundaryless U
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = -negSign U Q s := by
    rcases Int.units_eq_one_or (-negSign U Q s) with h | h
    · exact ⟨1, by rw [h, map_one]⟩
    · exact ⟨Equiv.swap 0 1, by rw [h, Equiv.Perm.sign_swap (by decide)]⟩
  have hQv : ⇑s.vertex ∘ ⇑π ∈ Q := by
    by_contra hn
    have := (sign_eq_negSign_iff hQ s π).2 hn
    rw [hπ] at this
    revert this
    generalize negSign U Q s = a
    revert a
    decide
  have hfund := isFundamentalCycle_of_isPositiveOrdering (o := o)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) oU.negSigns s π hπ (hpos _ hQv)
  rw [oU.singularChain_negSigns] at hfund
  simpa using hfund.neg_orientation

end ShortProofs.TVClosedValues

end
