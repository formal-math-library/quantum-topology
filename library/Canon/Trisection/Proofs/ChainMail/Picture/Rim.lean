/-
The rims of a level model and the rims of the parts inside the 4-simplices.
-/
import Canon.Trisection.Proofs.ChainMail.Defs
import Canon.Other.Proofs.Lemmas.Topology.CircleInjective

/-!
# The rims of a level model

In a level model the rim at a triangle is a torus, charted by the circle and the meridional angle
of the attached torus.  So the boundary of any torus of the level set that keeps the meridional
angle and lies in the rim is the whole of it.

## Main results

* `HandleCalculus.ChainMail.exists_rimParam`
* `HandleCalculus.ChainMail.mem_levelRim_of_blockRim`
* `HandleCalculus.ChainMail.exists_boundary_eq`
-/

open Set Metric Function Topology
open Canon (ClosedOrientedManifold OrientedCombinatorialFourManifold)
open Canon.CraneYetter Canon.OrderedSimplicialComplex

noncomputable section

namespace HandleCalculus.ChainMail

attribute [local instance high] instBEqOfDecidableEq

variable {V : Type} [DecidableEq V] [Fintype V] {W : OrientedCombinatorialFourManifold V}

/-- The parts inside the 4-simplices are in the body. -/
theorem levelPart_subset_levelBody (f : Finset V) : levelPart W f ⊆ levelBody W :=
  fun _ hy => hy.2.1

/-- The body is made of the parts inside the 4-simplices. -/
theorem exists_levelPart_of_levelBody {y : levelSet W.toAbstractSimplicialComplex level}
    (hy : y ∈ levelBody W) : ∃ ξ : W.Simplex 4, y ∈ levelPart W ξ.vertices := by
  obtain ⟨ξ, hξ⟩ := W.exists_simplex_four_superset
    (Canon.PLSmoothing.positiveSupport_mem_faces y.2.1)
  exact ⟨ξ, y.2, hy, fun v hv => Canon.PLSmoothing.eq_zero_of_notMem_positiveSupport y.2.1
    fun h => hv (hξ h)⟩

/-- The body is compact. -/
theorem isCompact_levelBody : IsCompact (levelBody W) := by
  have : CompactSpace (levelSet W.toAbstractSimplicialComplex level) :=
    isCompact_iff_compactSpace.1 (isCompact_levelSet level)
  exact (isClosed_le (continuous_drop.comp continuous_subtype_val) continuous_const).isCompact

/-- The rims of the arcs of a part inside a 4-simplex are at their triangles. -/
theorem mem_levelRim_of_blockRim {ξ : W.Simplex 4} {a : Fin 10}
    {y : levelSet W.toAbstractSimplicialComplex level} (hy : y ∈ levelPart W ξ.vertices)
    (ha : blockCoord ξ y ∈ blockRim a) : y ∈ levelRim W (arcSimplex ξ a) := by
  have hV : 4 ≤ Fintype.card V :=
    (Nat.le_succ 4).trans (W.five_le_card_of_mem_faces ξ.2.2)
  have hxr := comp_mem_simplexRegion hy
  have hnn := Canon.PLSmoothing.nonneg_of_mem y.2.1
  have h4 : 4 ≤ Fintype.card (Fin 5) := by simp
  have hx0 : ∀ v, v ∉ range ξ.1 → y.1 v = 0 := fun v hv =>
    hy.2.2 v fun h => hv (by simpa [Simplex.vertices] using h)
  have hdrop : drop y.1 = corner := by
    rw [drop, ranked_comp ξ.injective hnn hx0 (by simp),
      ranked_comp ξ.injective hnn hx0 (by simp)]
    exact (drop_eq_iff_simplexProj h4 level_pos hxr).2 ha.1
  have hlt := card_mul_least_lt_one (by simp) hxr.1 (hxr.2.1.symm ▸ level_pos)
  have hle : ∀ p ∈ (arcSimplex ξ a).vertices, ∀ v ∉ (arcSimplex ξ a).vertices,
      y.1 v ≤ y.1 p := by
    intro p hp v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    by_cases hvr : v ∈ range ξ.1
    · obtain ⟨u, rfl⟩ := hvr
      have hu : u ∉ range (arcTriangle a) := fun ⟨j, hj⟩ => hv
        (Finset.mem_image.2 ⟨j, Finset.mem_univ j, congrArg ξ.1 hj⟩)
      have h := ha.2 u hu i
      simp only [blockCoord, simplexProj, comp_apply] at h
      have := (div_le_div_iff_of_pos_right (by linarith)).1 h
      exact (sub_le_sub_iff_right _).1 this
    · exact (hx0 v hvr).le.trans (hnn _)
  obtain ⟨s, hs, hlead⟩ := (le_drop_iff hV).1 hdrop.ge
  obtain rfl : s = (arcSimplex ξ a).vertices := by
    by_contra hne
    obtain ⟨p, hps, hp⟩ := Finset.not_subset.1 fun h => hne
      (Finset.eq_of_subset_of_card_le h (by rw [(arcSimplex ξ a).card_vertices, hs]))
    obtain ⟨q, hq, hqs⟩ := Finset.not_subset.1 fun h => hne
      (Finset.eq_of_subset_of_card_le h (by rw [(arcSimplex ξ a).card_vertices, hs])).symm
    linarith [hlead q hqs p hps, hle q hq p hp, corner_pos]
  exact ⟨hdrop.le, y.2, fun p hp v hv => hlead v hv p hp⟩

/-- A point lies in the parts of two tetrahedra only if they are one. -/
theorem tetrahedron_eq_of_mem {τ τ' : W.Simplex 3}
    {y : levelSet W.toAbstractSimplicialComplex level} (hy : y ∈ levelPart W τ.vertices)
    (hy' : y ∈ levelPart W τ'.vertices) : τ = τ' := by
  obtain ⟨ξ, -⟩ := W.exists_simplex_four_superset (g := τ.vertices) τ.2.2
  have hV : 4 ≤ Fintype.card V :=
    (Nat.le_succ 4).trans (W.five_le_card_of_mem_faces ξ.2.2)
  have hmem : y.1 ∈ simplexPiece W.toAbstractSimplicialComplex level corner
      (τ.vertices ∩ τ'.vertices) := (simplexPiece_inter _ _).subset ⟨hy, hy'⟩
  have h := four_le_card_of_mem_simplexPiece hV three_mul_corner_add_level_lt_one hmem
  have h1 : τ.vertices ∩ τ'.vertices = τ.vertices :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [τ.card_vertices]; exact h)
  have h2 : τ.vertices ∩ τ'.vertices = τ'.vertices :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [τ'.card_vertices]; exact h)
  exact Simplex.eq_of_vertices_eq (h1.symm.trans h2)

/-- Two 4-simplices with two common tetrahedral sides are one. -/
theorem simplex_eq_of_sides {ξ η : W.Simplex 4} {k k' l l' : Fin 5}
    (hk : (fingerSide W ξ k).1 = (fingerSide W η l).1)
    (hk' : (fingerSide W ξ k').1 = (fingerSide W η l').1)
    (hne : (fingerSide W ξ k).1 ≠ (fingerSide W ξ k').1) : ξ = η := by
  have hsub : ∀ (ζ : W.Simplex 4) m, (fingerSide W ζ m).1.vertices ⊆ ζ.vertices := fun ζ m => by
    rw [fingerSide_eq, Simplex.vertices_face]
    exact Finset.erase_subset _ _
  set τ := (fingerSide W ξ k).1 with hτ
  set τ' := (fingerSide W ξ k').1 with hτ'
  set s := τ.vertices ∪ τ'.vertices with hs
  have hs5 : 5 ≤ s.card := by
    by_contra h
    have h1 : τ.vertices = s := Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (by rw [τ.card_vertices]; omega)
    have h2 : τ'.vertices = s := Finset.eq_of_subset_of_card_le Finset.subset_union_right
      (by rw [τ'.card_vertices]; omega)
    exact hne (Simplex.eq_of_vertices_eq (h1.trans h2.symm))
  have key : ∀ ζ : W.Simplex 4, s ⊆ ζ.vertices → s = ζ.vertices := fun ζ h =>
    Finset.eq_of_subset_of_card_le h (by rw [ζ.card_vertices]; exact hs5)
  refine Simplex.eq_of_vertices_eq ((key ξ (Finset.union_subset (hsub _ _) (hsub _ _))).symm.trans
    (key η (Finset.union_subset ?_ ?_)))
  · rw [hk]; exact hsub _ _
  · rw [hk']; exact hsub _ _

/-- The arcs of a block are at different triangles. -/
theorem arcSimplex_injective (ξ : W.Simplex 4) : Injective (arcSimplex ξ) := fun a b e => by
  have h : arcTriangle a = arcTriangle b := funext fun i =>
    ξ.injective (congrFun (congrArg Subtype.val e) i)
  clear e
  revert h; revert a b; decide

/-- The two ends of an arc are at different fingers. -/
theorem arcEnd_fst_ne (b : Bool) (a : Fin 10) : (arcEnd b a false).1 ≠ (arcEnd b a true).1 := by
  revert b a; decide

variable {Y : ClosedOrientedManifold 3}
  {β : levelSet W.toAbstractSimplicialComplex level → Y.carrier}
  {torus : W.Simplex 2 → Circle × ℂ → Y.carrier}

/-- The rim at a triangle is parametrised by the circle of its torus and the meridional angle. -/
theorem exists_rimParam (h : IsLevelModel W Y β torus) (Δ : W.Simplex 2) :
    ∃ γ : Circle × Circle → levelSet W.toAbstractSimplicialComplex level, Continuous γ ∧
      (∀ p, γ p ∈ levelRim W Δ ∧ β (γ p) = torus Δ (p.1, (p.2 : ℂ))) ∧
      ∀ y ∈ levelRim W Δ, ∃ a : Circle, γ (a, meridian Δ.1 y.1) = y := by
  have hex : ∀ p : Circle × Circle, ∃ y ∈ levelBody W, β y = torus Δ (p.1, (p.2 : ℂ)) :=
      fun p => by
    rcases h.cover (torus Δ (p.1, (p.2 : ℂ))) with ⟨y, hy, e⟩ | ⟨Δ', q, hq, e⟩
    · exact ⟨y, hy, e⟩
    · obtain ⟨-, rfl⟩ := h.torus_inj Δ' Δ q hq.le _ (Circle.norm_coe p.2).le e
      simp [Circle.norm_coe] at hq
  choose γ hγ hγe using hex
  have : CompactSpace (levelBody W) := isCompact_iff_compactSpace.1 isCompact_levelBody
  have hβ : IsEmbedding fun y : levelBody W => β y.1 :=
    ((continuousOn_iff_continuous_domRestrict.1 h.continuousOn_body).isClosedEmbedding
      fun y y' e => Subtype.ext (h.injOn_body y.2 y'.2 e)).isEmbedding
  have hc : Continuous fun p => (⟨γ p, hγ p⟩ : levelBody W) := hβ.continuous_iff.2
    (((h.continuousOn_torus Δ).comp_continuous (by fun_prop)
      fun p : Circle × Circle => (Circle.norm_coe p.2).le).congr fun p => (hγe p).symm)
  refine ⟨γ, continuous_subtype_val.comp hc, fun p => ⟨(h.rim_iff Δ _ (hγ p)).2
    ⟨_, Circle.norm_coe p.2, hγe p⟩, hγe p⟩, fun y hy => ?_⟩
  obtain ⟨⟨a, w⟩, hw, e⟩ := (h.rim_iff Δ y hy.1).1 hy
  refine ⟨a, h.injOn_body (hγ _) hy.1 ((hγe _).trans ?_)⟩
  rw [e, ← h.angle Δ y hy.1 _ hw e]

/-- A torus of the level set whose boundary lies in the rim and keeps the meridional angle, turned
by `g`, fills the rim with it. -/
theorem exists_boundary_eq (h : IsLevelModel W Y β torus) (Δ : W.Simplex 2) {g : Circle ≃ₜ Circle}
    {f : Circle × ℂ → levelSet W.toAbstractSimplicialComplex level}
    (hf : ContinuousOn f {p | ‖p.2‖ ≤ 1}) (hinj : InjOn f {p | ‖p.2‖ ≤ 1})
    (hrim : ∀ p, ‖(p : Circle × ℂ).2‖ = 1 →
      f p ∈ levelRim W Δ ∧ g (meridian Δ.1 (f p).1) = p.1)
    {y : levelSet W.toAbstractSimplicialComplex level} (hy : y ∈ levelRim W Δ) :
    ∃ p, ‖(p : Circle × ℂ).2‖ = 1 ∧ f p = y := by
  obtain ⟨γ, hγc, hγ, hγs⟩ := exists_rimParam h Δ
  set φ := meridian Δ.1 y.1
  have hex : ∀ r : Circle, ∃ a : Circle, γ (a, φ) = f (g φ, (r : ℂ)) := fun r => by
    obtain ⟨hr, hg⟩ := hrim (g φ, (r : ℂ)) (Circle.norm_coe r)
    obtain ⟨a, ha⟩ := hγs _ hr
    exact ⟨a, (congrArg (fun w => γ (a, w)) (g.injective hg).symm).trans ha⟩
  choose a ha using hex
  have hγi : Injective fun a : Circle => γ (a, φ) := fun b b' e =>
    congrArg Prod.fst (h.torus_inj Δ Δ _ (Circle.norm_coe φ).le _ (Circle.norm_coe φ).le
      (((hγ (b, φ)).2.symm.trans (congrArg β e)).trans (hγ (b', φ)).2)).2
  have hac : Continuous a := by
    have he : IsEmbedding fun a : Circle => γ (a, φ) :=
      ((hγc.comp (by fun_prop)).isClosedEmbedding hγi).isEmbedding
    exact he.continuous_iff.2 ((hf.comp_continuous (by fun_prop)
      fun r : Circle => (Circle.norm_coe r).le).congr fun r => (ha r).symm)
  have hai : Injective a := fun r r' e => Circle.ext (congrArg Prod.snd
    (hinj (x₁ := (g φ, (r : ℂ))) (Circle.norm_coe r).le (x₂ := (g φ, (r' : ℂ)))
      (Circle.norm_coe r').le (by rw [← ha, ← ha, e])))
  obtain ⟨b, hb⟩ := hγs y hy
  obtain ⟨r, hr⟩ := Canon.surjective_of_injective_circle hac hai b
  exact ⟨(g φ, (r : ℂ)), Circle.norm_coe r, by rw [← ha, hr, hb]⟩

end HandleCalculus.ChainMail

end
