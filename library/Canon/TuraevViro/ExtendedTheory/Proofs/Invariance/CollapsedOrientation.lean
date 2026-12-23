/-
The orientation of the collapsed cobordism for which the positive orderings give fundamental signs.
-/
import Canon.Lemmas.Duality.OrientationToManifold
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.ShortProofs.TuraevViro.Invariance.InteriorOrientation
import Canon.Lemmas.ShortProofs.TuraevViro.Invariance.PositiveCycle
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Triangulation.SignedChain
import Canon.Lemmas.Triangulation.TopSimplices
import Canon.TuraevViro.ExtendedTheory.Proofs.Invariance.CollapsedSigns

/-!
# The orientation of a collapsed cobordism

The interior of a cobordism with corners is an open subspace of the collapsed cobordism, so a
smooth structure of the latter, of which nothing is asked near the former, has one orientation
that agrees on chains with that of the cobordism.  With it the signs of the positive orderings of
every triangulation make a fundamental cycle.

## Main results

* `ShortProofs.TVInvariance.exists_orientation_isFundamentalCycle_signedChain`
-/

open Set Function Module AlgebraicTopology TopologicalSpace TriangulationB
open ShortProofs.TVClosedValues
open scoped Manifold ContDiff Topology

noncomputable section

namespace ShortProofs.TVInvariance

variable {N : BordismB.ClosedOrientedManifold 1}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {reversed : Bool} {ι : Type} {p : ι → N.carrier} {W : BordismB.TwoBordism S S'}
  {T : TuraevViro.SurfaceTriangulation reversed S p}
  {T' : TuraevViro.SurfaceTriangulation reversed S' p}

/-- A point over an inner point of a tetrahedron is an interior point of the cobordism. -/
theorem mem_interior_of_mk_eq_toSingular (K : TuraevViro.CobordismTriangulation W T T')
    (s : K.triangulation.Simplex 3) {y : W.carrier} {b : stdSimplex ℝ (Fin 4)}
    (hb : ∀ i, 0 < b i) (h : Quot.mk W.SameSegment y = s.toSingular b) : y ∈ interior W := by
  classical
  by_contra hy
  have hE := (mk_mem_ends_iff W y).2 hy
  rw [h] at hE
  obtain ⟨c, hc, hsub⟩ : ∃ c : Finset (Fin K.triangulation.numVertices), c.card ≤ 3 ∧
      s.1 ⊆ c := by
    let z : K.triangulation.complex.stdRealization := ⟨stdSimplex.map s.vertex b,
      K.triangulation.complex.map_mem_realization s.vertex s.2.1
        (Finset.orderEmbOfFin_mem _ _) b⟩
    have hz : ∀ v ∈ s.1, (z : Fin K.triangulation.numVertices → ℝ) v ≠ 0 := fun v hv => by
      obtain ⟨i, rfl⟩ := (Finset.range_orderEmbOfFin s.1 s.2.2).ge hv
      show (stdSimplex.map s.vertex b : Fin _ → ℝ) (s.vertex i) ≠ 0
      rw [CobordismProgram.Realization.map_apply_of_injective s.vertex.injective]
      exact (hb i).ne'
    have hcard : ∀ {n : ℕ} {A : AbstractSimplicialComplex (Fin n)}
        {f : Fin n → Fin K.triangulation.numVertices}, Injective f →
        (∀ a ∈ A.faces, a.image f ∈ ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ)
          K.triangulation.complex.toPreAbstractSimplicialComplex).boundary 3).faces.preimage
            (fun u => u.image fun v => Finsupp.single v (1 : ℝ))) →
        ∀ a ∈ A.faces, (a.image f).card ≤ 3 := by
      intro n A f _ hA a ha
      obtain ⟨-, u, -, hsub, hu, -⟩ := hA a ha
      calc (a.image f).card = ((a.image f).image fun v => Finsupp.single v (1 : ℝ)).card :=
            (Finset.card_image_of_injective _
              Geometry.SimplicialComplex.single_one_injective).symm
        _ ≤ u.card := Finset.card_le_card hsub
        _ = 3 := hu
    rcases hE with hE | hE
    · obtain ⟨a, ha, hsupp⟩ := (mem_range_source_iff K z).1 hE
      exact ⟨_, hcard K.relative.source_strictMono.injective
        (fun a ha => (K.relative.boundary_faces _).2 (Or.inl ⟨a, ha, rfl⟩)) a ha,
        fun v hv => hsupp v (hz v hv)⟩
    · obtain ⟨a, ha, hsupp⟩ := (mem_range_target_iff K z).1 hE
      exact ⟨_, hcard K.relative.target_strictMono.injective
        (fun a ha => (K.relative.boundary_faces _).2 (Or.inr ⟨a, ha, rfl⟩)) a ha,
        fun v hv => hsupp v (hz v hv)⟩
  have := Finset.card_le_card hsub
  rw [s.2.2] at this
  omega

/-- A point with positive barycentric coordinates is one of the open simplex. -/
theorem exists_map_barycentric_eq {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    {b : stdSimplex ℝ (Fin (n + 1))} (hb : ∀ i, 0 < b i) :
    ∃ t : openSimplex n, stdSimplex.map π (barycentric t) = b := by
  have h1 : b (π 0) + ∑ i : Fin n, b (π i.succ) = 1 := by
    rw [← Fin.sum_univ_succ (fun i => b (π i)), Equiv.sum_comp π (fun i => b i)]
    exact b.2.2
  refine ⟨⟨WithLp.toLp 2 fun i => b (π i.succ), fun i => hb _, ?_⟩, stdSimplex.ext <| funext
    fun j => ?_⟩
  · show ∑ i : Fin n, b (π i.succ) < 1
    linarith [hb (π 0)]
  · rw [map_perm_apply]
    obtain ⟨i, rfl⟩ : ∃ i, π i = j := π.surjective j
    rw [Equiv.symm_apply_apply]
    refine Fin.cases ?_ (fun k => ?_) i
    · show 1 - ∑ k : Fin n, b (π k.succ) = b (π 0)
      linarith
    · rfl

/-- **The orientation of the collapsed cobordism.**  For any smooth structure of the collapsed
cobordism over the half space there is an orientation for which every triangulation has the
signs of the positive orderings as a fundamental cycle. -/
theorem exists_orientation_isFundamentalCycle_signedChain
    (K : TuraevViro.CobordismTriangulation W T T')
    [ChartedSpace (EuclideanHalfSpace 3) W.Collapsed] [IsManifold (𝓡∂ 3) ∞ W.Collapsed]
    [IsManifold (𝓡∂ 3) 1 W.Collapsed] :
    ∃ o : Manifold.Orientation (𝓡∂ 3) W.Collapsed,
      ∀ K' : TuraevViro.CobordismTriangulation W T T',
        Manifold.IsFundamentalCycle o (K'.triangulation.signedChain (positiveSign K')) := by
  have : T2Space W.Collapsed := t2Space_collapsed K
  let IW := (𝓡∂ 1).prod (𝓡∂ (1 + 1))
  let UW : Opens W.carrier := ⟨interior W, isOpen_interior W⟩
  let U : Opens W.Collapsed := ⟨Quot.mk W.SameSegment '' interior W,
    isOpen_image_mk W (isOpen_interior W) subset_rfl⟩
  have hint : (U : Set W.Collapsed) = (𝓡∂ 3).interior W.Collapsed :=
    (interior_collapsed_eq).symm
  have hintW : ∀ q : UW, IW.IsInteriorPoint q := fun q => q.2
  have hintU : ∀ q : U, (𝓡∂ 3).IsInteriorPoint q := fun q => hint.le q.2
  have : BoundarylessManifold IW UW := ⟨fun {q} => hintW q⟩
  have : BoundarylessManifold (𝓡∂ 3) U := ⟨fun {q} => hintU q⟩
  have hdimW : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (1 + 1))) = 3 := by
    simp
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have : LocallyConnectedSpace (EuclideanHalfSpace 3) := by
    have hc : Convex ℝ {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0} :=
      convex_halfSpace_ge (f := fun v : EuclideanSpace ℝ (Fin 3) => v 0)
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    have := hc.locallyPathConnectedSpace
    exact inferInstanceAs (LocallyConnectedSpace {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0})
  have : LocallyConnectedSpace U := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) U
  -- the orientation of the interior, carried by the collapse
  let oW : Manifold.Orientation IW UW :=
    (TuraevViro.orientBy reversed W.orientation).restrictOpens UW
  let φ : U ≃ₜ UW := (collapseInterior W).symm
  have hO := (Manifold.isOrientation_isLocalCycleAt oW hdimW (by norm_num) hintW).pullback
    (p := (φ : C(U, UW))) φ.isLocalHomeomorph
  obtain ⟨oU, hoU⟩ := Manifold.exists_orientation_isLocalCycleAt_iff (I := 𝓡∂ 3) hdim
    (by norm_num) hO
  obtain ⟨o, ho⟩ := exists_orientation_of_interior U hint oU
  have hres : o.restrictOpens U = oU := Manifold.Orientation.ext ho
  refine ⟨o, fun K' => ⟨hdim, ?_, fun x hx => ?_⟩⟩
  · rw [boundary_collapsed_eq]
    exact singularChainBoundary_signedChain_mem K'
  -- one inner point of one tetrahedron near the point decides
  obtain ⟨V, hV, -, hVi, -, hprop⟩ :=
    Manifold.exists_nhds_isLocalCycleAt o hdim hx (Filter.univ_mem (f := 𝓝 x))
  obtain ⟨s, b, hb, hbV⟩ : ∃ (s : K'.triangulation.Simplex 3) (b : stdSimplex ℝ (Fin 4)),
      (∀ i, 0 < b i) ∧ s.toSingular b ∈ V := by
    have h := K'.triangulation.exists_simplex_toSingular_mem hx hV
    rw [hdim] at h
    exact h
  refine hprop _ (singularChainsIn_mono (fun y hy hyV => ?_) _
    (show singularChainBoundary W.Collapsed 3 _ ∈ singularChainsIn _ ((𝓡∂ 3).boundary _) 2 by
      rw [boundary_collapsed_eq]; exact singularChainBoundary_signedChain_mem K'))
    _ hbV _ (mem_of_mem_nhds hV) ?_
  · rw [← ModelWithCorners.compl_interior] at hy
    exact hy (hVi y hyV)
  -- an ordering that is positive over the collapse
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = positiveSign K' s := by
    rcases Int.units_eq_one_or (positiveSign K' s) with e | e
    · exact ⟨1, by rw [e, Equiv.Perm.sign_one]⟩
    · exact ⟨Equiv.swap 0 1, by rw [e, Equiv.Perm.sign_swap (by decide)]⟩
  obtain ⟨t, ht⟩ := exists_map_barycentric_eq π hb
  obtain ⟨y, z, hy, hz, hrel⟩ := exists_isLocalCycleAt_push (I := IW) hdimW
    ⟨Quot.mk W.SameSegment, continuous_quot_mk⟩ UW s π
    (fun y b' hb' he => mem_interior_of_mk_eq_toSingular K' s hb' he)
    ((isPositiveOrderingOver_comp_iff K' s π).2 hπ) t
  rw [ht] at hy
  rw [hπ] at hrel
  let q : U := φ.symm y
  have hq : (q : W.Collapsed) = s.toSingular b := hy
  let g : C(U, W.Collapsed) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the chain seen in the interior of the collapse
  have hzU : Manifold.IsLocalCycleAt oU (singularChainPush 3 (φ.symm : C(UW, U)) z) q := by
    refine (hoU _ _).1 (pullbackOrientation_of_push φ.injective ?_)
    rw [← singularChainPush_comp]
    convert hz
    · have h : singularSimplexMap 3 ((φ : C(U, UW)).comp (φ.symm : C(UW, U))) = id :=
        funext fun a => SingularSimplex.ext_toMap fun _ => by simp [toMap_singularSimplexMap]
      rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]
    · exact φ.apply_symm_apply y
  have hzX := (hres.symm ▸ hzU).push hdim g (hintU q)
    (show (𝓡∂ 3).IsInteriorPoint (q : W.Collapsed) from hint.le q.2)
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (o.restrictOpens_preserves U) q)
    (fun a ha => Subtype.ext ha)
  rw [← singularChainPush_comp] at hzX
  have hsingle : Manifold.IsLocalCycleAt o
      (Finsupp.single s.toSSet ((positiveSign K' s : ℤˣ) : ℤ)) (s.toSingular b) := by
    rw [← hq]
    refine hzX.of_homologousRel ?_
    exact hrel
  exact hsingle.of_homologousRel
    (homologousRel_signedChain_single _ s fun i => (hb i).ne')

end ShortProofs.TVInvariance
