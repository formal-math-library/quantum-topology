/-
The signs of the tetrahedra of a triangulated cobordism with corners.
-/
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.OrientationCycle
import Canon.Lemmas.Triangulation.PositiveOrderings
import Canon.TuraevViro.ExtendedTheory.Proofs.Invariance.CollapsedManifold

/-!
# The signed chain of a triangulated cobordism with corners

A tetrahedron of a triangulated cobordism with corners has the sign `1` when its increasing
ordering is positive and `-1` otherwise.  At a triangle of neither surface the signs cancel, so
the boundary of the signed chain lies on the two ends.

## Main definitions

* `ShortProofs.TVInvariance.positiveSign K`: the signs.

## Main results

* `ShortProofs.TVInvariance.singularChainBoundary_signedChain_mem`
-/

open Set Function AlgebraicTopology TriangulationB
open scoped Manifold

noncomputable section

namespace ShortProofs.TVInvariance

variable {N : BordismB.ClosedOrientedManifold 1}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {reversed : Bool} {ι : Type} {p : ι → N.carrier} {W : BordismB.TwoBordism S S'}
  {T : TuraevViro.SurfaceTriangulation reversed S p}
  {T' : TuraevViro.SurfaceTriangulation reversed S' p}
  (K : TuraevViro.CobordismTriangulation W T T')

open Classical in
/-- The sign of a tetrahedron: positive exactly when its increasing ordering is. -/
def positiveSign (s : K.triangulation.Simplex 3) : ℤˣ :=
  if K.triangulation.IsPositiveOrderingOver (TuraevViro.orientBy reversed W.orientation)
    (Quot.mk W.SameSegment) s.vertex then 1 else -1

open Classical in
/-- An ordering of a tetrahedron is positive exactly when its sign is that of the tetrahedron. -/
theorem isPositiveOrderingOver_comp_iff (s : K.triangulation.Simplex 3)
    (π : Equiv.Perm (Fin 4)) :
    K.triangulation.IsPositiveOrderingOver (TuraevViro.orientBy reversed W.orientation)
        (Quot.mk W.SameSegment) (s.vertex ∘ π) ↔ Equiv.Perm.sign π = positiveSign K s := by
  have h := K.relative.isOrientation.2.1 s.vertex s.vertex.injective
    (by rw [show Finset.univ.image s.vertex = s.1 from by simpa using s.image_vertex_comp 1]
        exact s.2.1) π
  simp only [Set.mem_ofPred_eq] at h
  rw [positiveSign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> split_ifs with hs <;>
    simp_all

/-- A triangle of two tetrahedra gets opposite signs from them. -/
theorem positiveSign_add_eq_zero {s s' : K.triangulation.Simplex 3} {i i' : Fin 4} (hne : s ≠ s')
    (h : s.1.erase (s.vertex i) = s'.1.erase (s'.vertex i')) :
    (-1) ^ (i : ℕ) * (positiveSign K s : ℤ) + (-1) ^ (i' : ℕ) * (positiveSign K s' : ℤ) = 0 := by
  classical
  let v : Fin 4 → Fin K.triangulation.numVertices := s.vertex ∘ (Fin.cycleRange i).symm
  let w : Fin 4 → Fin K.triangulation.numVertices := s'.vertex ∘ (Fin.cycleRange i').symm
  have hi : s.vertex i ∉ s'.1 := fun hmem => hne <| Subtype.ext <| by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (s'.2.2.trans_le s.2.2.symm.le)
    by_cases hxi : x = s.vertex i
    · exact hxi ▸ hmem
    · exact (Finset.mem_erase.1 (h ▸ Finset.mem_erase.2 ⟨hxi, hx⟩)).2
  have h0 : v 0 ≠ w 0 := fun e => hi <| by
    simp only [v, w, comp_apply, Fin.cycleRange_symm_zero] at e
    rw [e]
    exact Finset.orderEmbOfFin_mem _ _ _
  have hsucc : ∀ j : Fin 4, j ≠ 0 → v j = w j := fun j hj => by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
    simp only [v, w, comp_apply, Fin.cycleRange_symm_succ]
    exact Simplex.vertex_succAbove_eq_of_erase_eq h j
  have hflip := K.relative.isOrientation.2.2.1 v w (s.vertex.injective.comp (Equiv.injective _))
    (by rw [s.image_vertex_comp]; exact s.2.1) (s'.vertex.injective.comp (Equiv.injective _))
    (by rw [s'.image_vertex_comp]; exact s'.2.1) h0 hsucc
  simp only [v, w, Set.mem_ofPred_eq, isPositiveOrderingOver_comp_iff, Equiv.Perm.sign_symm,
    Fin.sign_cycleRange] at hflip
  rcases Int.units_eq_one_or (positiveSign K s) with e | e <;>
    rcases Int.units_eq_one_or (positiveSign K s') with e' | e' <;>
    rcases neg_one_pow_eq_or ℤˣ (i : ℕ) with f | f <;>
    rcases neg_one_pow_eq_or ℤˣ (i' : ℕ) with f' | f' <;>
    simp only [e, e', f, f'] at hflip ⊢ <;>
    first
      | exact absurd hflip (by decide)
      | (have g := congrArg (Units.val (α := ℤ)) f
         have g' := congrArg (Units.val (α := ℤ)) f'
         simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at g g' ⊢
         rw [g, g']
         norm_num)

/-- **The boundary of the signed chain lies on the two ends.** -/
theorem singularChainBoundary_signedChain_mem :
    singularChainBoundary W.Collapsed 3 (K.triangulation.signedChain (positiveSign K)) ∈
      singularChainsIn W.Collapsed (ends W) 2 := by
  classical
  rw [singularChainBoundary_signedChain]
  refine Submodule.sum_mem _ fun t _ => ?_
  set A : Finset (K.triangulation.Simplex 3 × Fin 4) :=
    Finset.univ.filter fun a => a.1.1.erase (a.1.vertex a.2) = t.1
  have hsum : ∑ s : K.triangulation.Simplex 3, ∑ i : Fin 4,
      (if s.1.erase (s.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((positiveSign K s : ℤˣ) : ℤ) else 0) =
      ∑ a ∈ A, (-1) ^ (a.2 : ℕ) * ((positiveSign K a.1 : ℤˣ) : ℤ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hfst : ∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b := fun a ha b hb e => by
    obtain ⟨s, i⟩ := a
    obtain ⟨s', i'⟩ := b
    obtain rfl : s = s' := e
    have hai : s.1.erase (s.vertex i) = t.1 := (Finset.mem_filter.1 ha).2
    have hbi : s.1.erase (s.vertex i') = t.1 := (Finset.mem_filter.1 hb).2
    rw [s.vertex.injective (Finset.erase_injOn _ (Finset.orderEmbOfFin_mem _ _ i)
      (Finset.orderEmbOfFin_mem _ _ i') (hai.trans hbi.symm))]
  rw [show (∑ s : K.triangulation.Simplex (2 + 1), ∑ i : Fin (2 + 2),
      (if s.1.erase (s.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((positiveSign K s : ℤˣ) : ℤ)
        else 0)) = _ from hsum]
  by_cases hA : ∃ a ∈ A, ∃ b ∈ A, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := hA
    have hpair : A = {a, b} := by
      refine Finset.Subset.antisymm (fun c hc => ?_) (Finset.insert_subset ha
        (Finset.singleton_subset_iff.2 hb))
      by_contra hc'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc'
      have he : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
          (-1) ^ (x.2 : ℕ) * ((positiveSign K x.1 : ℤˣ) : ℤ) +
            (-1) ^ (y.2 : ℕ) * ((positiveSign K y.1 : ℤˣ) : ℤ) = 0 := fun x hx y hy hxy =>
        positiveSign_add_eq_zero K (fun e => hxy (hfst x hx y hy e))
          ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm)
      have h1 := he a ha b hb hab
      have h2 := he a ha c hc (Ne.symm hc'.1)
      have h3 := he b hb c hc (Ne.symm hc'.2)
      have : (-1) ^ (a.2 : ℕ) * ((positiveSign K a.1 : ℤˣ) : ℤ) = 0 := by linarith
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (positiveSign K a.1).ne_zero this
    rw [hpair, Finset.sum_pair hab, positiveSign_add_eq_zero K (fun e => hab (hfst a ha b hb e))
      ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm), Finsupp.single_zero]
    exact Submodule.zero_mem _
  · push Not at hA
    rcases A.eq_empty_or_nonempty with he | ⟨a, ha⟩
    · rw [he, Finset.sum_empty, Finsupp.single_zero]
      exact Submodule.zero_mem _
    refine single_mem_singularChainsIn_of_forall_mem _ (fun x => ?_) _
    rw [Simplex.toMap_toSSet]
    -- a triangle of one tetrahedron is one of the boundary
    set L := Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ)
      K.triangulation.complex.toPreAbstractSimplicialComplex
    let img : Finset (Fin K.triangulation.numVertices) →
        Finset (Fin K.triangulation.numVertices →₀ ℝ) :=
      fun u => u.image fun v => Finsupp.single v (1 : ℝ)
    have hinj : Injective fun v : Fin K.triangulation.numVertices => Finsupp.single v (1 : ℝ) :=
      Geometry.SimplicialComplex.single_one_injective
    have hbd : img t.1 ∈ (L.boundary 3).faces := by
      refine ⟨⟨_, t.2.1, rfl⟩, img t.1, ⟨_, t.2.1, rfl⟩, Finset.Subset.refl _,
        (Finset.card_image_of_injective _ hinj).trans t.2.2, img a.1.1,
        ⟨⟨_, a.1.2.1, rfl⟩, Finset.image_subset_image ((Finset.mem_filter.1 ha).2 ▸
          Finset.erase_subset _ _), (Finset.card_image_of_injective _ hinj).trans a.1.2.2⟩, ?_⟩
      rintro _ ⟨⟨u, hu, rfl⟩, hsub, hcard⟩
      replace hcard : u.card = 3 + 1 := (Finset.card_image_of_injective _ hinj).symm.trans hcard
      let s : K.triangulation.Simplex 3 := ⟨u, hu, hcard⟩
      have htu : t.1 ⊆ u := (Finset.image_subset_image_iff hinj).1 hsub
      obtain ⟨v, hv⟩ : ∃ v, u \ t.1 = {v} := Finset.card_eq_one.1 (by
        rw [Finset.card_sdiff_of_subset htu, hcard, t.2.2])
      have hvu : v ∈ u ∧ v ∉ t.1 :=
        Finset.mem_sdiff.1 (hv.symm ▸ Finset.mem_singleton_self v)
      obtain ⟨i, hi⟩ : ∃ i, s.vertex i = v := by
        have : v ∈ Set.range s.vertex := by
          rw [show Set.range s.vertex = ↑u from Finset.range_orderEmbOfFin u hcard]
          exact Finset.mem_coe.2 hvu.1
        exact this
      have hsA : (s, i) ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        show u.erase (s.vertex i) = t.1
        rw [hi, Finset.erase_eq, ← hv, Finset.sdiff_sdiff_self_left,
          Finset.inter_eq_right.2 htu]⟩
      exact congrArg (fun c => img c.1.1) (hA _ hsA _ ha)
    have hz : ∀ v, (stdSimplex.map t.vertex x : Fin K.triangulation.numVertices → ℝ) v ≠ 0 →
        v ∈ t.1 := fun v hv => by
      obtain ⟨q, rfl, -⟩ := exists_weight_of_map_ne hv
      exact Finset.orderEmbOfFin_mem _ _ _
    let y : K.triangulation.complex.stdRealization := ⟨stdSimplex.map t.vertex x,
      K.triangulation.complex.map_mem_realization t.vertex t.2.1
        (Finset.orderEmbOfFin_mem _ _) x⟩
    have hb := (K.relative.boundary_faces t.1).1 hbd
    rcases hb with ⟨c, hc, e⟩ | ⟨c, hc, e⟩
    · exact Or.inl ((mem_range_source_iff K y).2 ⟨c, hc, fun v hv => e ▸ hz v hv⟩)
    · exact Or.inr ((mem_range_target_iff K y).2 ⟨c, hc, fun v hv => e ▸ hz v hv⟩)

end ShortProofs.TVInvariance
