/-
The model of a shadow in a four-cell over a graph in its top.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.DiagramCharts
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.DiagramCollapse
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.GraphDrawing

/-!
# The model in a four-cell

Over a graph in the open top of the four-cube, with one to three edges at each vertex, there is a
polyhedron that is a product with the graph near the top, has model charts below the top and,
together with any polyhedron of the top that collapses onto the graph, is a collapse of the cube.

## Main results

* `HandleCalculus.Shadow.exists_shadowModel`: the model.
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Ends Geometry Geometry.SimplicialComplex

namespace HandleCalculus.Shadow

/-- A homeomorphism of space acting on the first three of four coordinates. -/
def liftSpace (H : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ)) : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ) where
  toFun y := Fin.snoc (H (Fin.init y)) (y (Fin.last 3))
  invFun y := Fin.snoc (H.symm (Fin.init y)) (y (Fin.last 3))
  left_inv y := by
    simp only [Fin.init_snoc, Fin.snoc_last, Equiv.symm_apply_apply, Fin.snoc_init_self]
  right_inv y := by
    simp only [Fin.init_snoc, Fin.snoc_last, Equiv.apply_symm_apply, Fin.snoc_init_self]

/-- The first three coordinates of the image under a lift. -/
theorem init_liftSpace (H : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ)) (y : Fin 4 → ℝ) :
    Fin.init (liftSpace H y) = H (Fin.init y) ∧ liftSpace H y 3 = y 3 := by
  refine ⟨by simp [liftSpace, -init_eq], ?_⟩
  show Fin.snoc (α := fun _ => ℝ) (H (Fin.init y)) (y (Fin.last 3)) (Fin.last 3) = _
  rw [Fin.snoc_last]
  rfl

/-- The lift of a PL homeomorphism is one. -/
theorem isPLAut_liftSpace {H : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ)} (hH : IsPiecewiseAffineOn H univ)
    (hH' : IsPiecewiseAffineOn H.symm univ) : IsPLAut (liftSpace H) := by
  have hinit : IsPiecewiseAffineOn (fun y : Fin 4 → ℝ => (Fin.init y : Fin 3 → ℝ)) univ :=
    isPiecewiseAffineOn_pi fun i => isPiecewiseAffineOn_coord i.castSucc
  have key : ∀ {ψ : (Fin 3 → ℝ) → Fin 3 → ℝ}, IsPiecewiseAffineOn ψ univ → IsPiecewiseAffineOn
      (fun y : Fin 4 → ℝ => (Fin.snoc (ψ (Fin.init y)) (y (Fin.last 3)) : Fin 4 → ℝ)) univ := by
    intro ψ hψ
    have hc := hψ.comp hinit (mapsTo_univ _ _)
    refine isPiecewiseAffineOn_pi fun i => ?_
    induction i using Fin.lastCases with
    | last => exact (isPiecewiseAffineOn_coord (Fin.last 3)).congr fun y _ => Fin.snoc_last _ _
    | cast i =>
      exact ((isPiecewiseAffineOn_coord₃ i).comp hc (mapsTo_univ _ _)).congr fun y _ =>
        Fin.snoc_castSucc _ _ _
  exact ⟨key hH, key hH'⟩

/-- A homeomorphism fixing all outside the open cube preserves the open cube. -/
theorem forall_abs_lt_of_apply {H : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ)}
    (hfix : ∀ x, (∃ i, 1 ≤ |x i|) → H x = x) {x : Fin 3 → ℝ} (h : ∀ i, |H x i| < 1) (i : Fin 3) :
    |x i| < 1 := by
  by_contra hi
  have := h i
  rw [hfix x ⟨i, not_lt.1 hi⟩] at this
  exact hi this

/-- A homeomorphism fixing all outside the open cube preserves the cube. -/
theorem apply_mem_cube_iff {H : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ)}
    (hfix : ∀ x, (∃ i, 1 ≤ |x i|) → H x = x) (x : Fin 3 → ℝ) :
    H x ∈ Icc (-1 : Fin 3 → ℝ) 1 ↔ x ∈ Icc (-1 : Fin 3 → ℝ) 1 := by
  have hout : ∀ z : Fin 3 → ℝ, z ∉ Icc (-1 : Fin 3 → ℝ) 1 → H z = z := fun z hz => by
    refine hfix z ?_
    by_contra hcon
    push Not at hcon
    exact hz ⟨fun i => (abs_lt.1 (hcon i)).1.le, fun i => (abs_lt.1 (hcon i)).2.le⟩
  constructor
  · intro h
    by_contra hx
    rw [hout x hx] at h
    exact hx h
  · intro h
    by_contra hx
    exact hx ((H.injective (hout _ hx)).symm ▸ h)

/-- Over a graph in the open top of the cube there is a model of a shadow. -/
theorem exists_shadowModel {T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hT : T.faces.Finite) (hdim : ∀ s ∈ T.faces, s.card ≤ 2)
    (hval : ∀ x, {x} ∈ T.faces → 1 ≤ {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ∧
      {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ≤ 3)
    (hcube : ∀ x ∈ T.space, ∀ i, |x i| < 1) :
    ∃ X : Set (Fin 4 → ℝ), IsCompactPolyhedron X ∧ X.Nonempty ∧ X ⊆ Icc (-1) 1 ∧
      (∀ x ∈ X, (∀ i : Fin 3, |x i.castSucc| < 1) ∧ -1 < x 3) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 1 - δ ≤ p 3 →
        (p ∈ X ↔ Fin.init p ∈ T.space)) ∧
      (∀ x ∈ X, x 3 < 1 → ∃ m ∈ shadowModels, IsLocalModel X (Icc (-1) 1) m x) ∧
      ∀ A : Set (Fin 3 → ℝ), A ⊆ Icc (-1) 1 → PolyhedronCollapses A T.space →
        PolyhedronCollapses (Icc (-1 : Fin 4 → ℝ) 1) (X ∪ {p | p 3 = 1 ∧ Fin.init p ∈ A}) := by
  obtain ⟨σ, ρ, S, g, H₀, hσ, hρ, hS, hg, hg1, hS1, hH, hH', hfix, hgraph, -⟩ :=
    exists_diagram_of_graph hT hdim hval hcube (O := fun _ => univ) fun _ => univ_mem
  set H : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ) := H₀.toEquiv
  have hfix' : ∀ x, (∃ i, 1 ≤ |x i|) → H x = x := hfix
  set L := liftSpace H
  have hL : IsPLAut L := isPLAut_liftSpace hH hH'
  have hLi := init_liftSpace H
  set Y := heightShear g '' diagramSpace σ ρ S
  set X := L ⁻¹' Y with hX
  have hXimg : X = L.symm '' Y := (Equiv.image_symm_eq_preimage L Y).symm
  have hYc : IsCompactPolyhedron Y := isCompactPolyhedron_sheared σ ρ S hg
  have hYb : ∀ z ∈ Y, (∀ i, |(Fin.init z : Fin 3 → ℝ) i| < 1) ∧ 0 ≤ z 3 ∧ z 3 ≤ 1 := by
    intro z hz
    obtain ⟨a, b, c, d, e⟩ := hS.sheared_bounds hσ hρ hg1 hS1 hz
    exact ⟨fun i => by fin_cases i <;> simpa, d, e⟩
  have hbd : ∀ x ∈ X, (∀ i : Fin 3, |x i.castSucc| < 1) ∧ 0 ≤ x 3 ∧ x 3 ≤ 1 := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hYb _ hx
    rw [(hLi x).1] at h1
    rw [(hLi x).2] at h2 h3
    exact ⟨forall_abs_lt_of_apply hfix' h1, h2, h3⟩
  have hcube4 : ∀ y : Fin 4 → ℝ,
      y ∈ Icc (-1 : Fin 4 → ℝ) 1 ↔ Fin.init y ∈ Icc (-1 : Fin 3 → ℝ) 1 ∧ y 3 ∈ Icc (-1) 1 := by
    intro y
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ, init_eq]
    simp
    grind
  have hLcube : L.symm '' Icc (-1 : Fin 4 → ℝ) 1 = Icc (-1 : Fin 4 → ℝ) 1 := by
    ext y
    rw [Equiv.image_symm_eq_preimage, mem_preimage, hcube4, hcube4 y, (hLi y).1, (hLi y).2,
      apply_mem_cube_iff hfix']
  refine ⟨X, ?_, ?_, fun x hx => ?_, fun x hx => ?_, ⟨1 / 4, by norm_num, fun p hp hp3 => ?_⟩,
    fun x hx hx3 => ?_, fun A hA hcol => ?_⟩
  · exact hXimg ▸ GluingSpines.isCompactPolyhedron_image hYc (hL.2.mono (subset_univ _))
  · refine ⟨L.symm (heightShear g 0), ?_⟩
    rw [hX, mem_preimage, L.apply_symm_apply]
    exact mem_image_of_mem _ (Or.inl ⟨by simpa using hS.σ_pos.le, by simpa using hS.ρ_pos.le,
      rfl, rfl⟩)
  · obtain ⟨h1, h2, h3⟩ := hbd x hx
    exact (hcube4 x).2 ⟨⟨fun i => (abs_lt.1 (h1 i)).1.le, fun i => (abs_lt.1 (h1 i)).2.le⟩,
      by linarith, h3⟩
  · exact ⟨(hbd x hx).1, by linarith [(hbd x hx).2.1]⟩
  · rw [hX, mem_preimage, mem_sheared_iff_of_lt (by rw [(hLi p).2]; linarith), (hLi p).1,
      (hLi p).2, hgraph, and_iff_right ((hcube4 p).1 hp).2.2]
    exact H.injective.mem_set_image
  · -- the chart at a point below the top
    set z := (heightShear g).symm (L x) with hzdef
    have hz : z ∈ diagramSpace σ ρ S := by
      obtain ⟨w, hw, hwx⟩ := (hx : L x ∈ Y)
      simpa [z, ← hwx] using hw
    have hz3 : z 3 < 1 := by
      simp only [z, heightShear_symm_apply, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
      exact hx3
    have hgerm : HasModelGerm X x :=
      HasModelGerm.comap (hL.trans (isPLAut_heightShear hg).symm) (hS.hasModelGerm hz hz3)
        (Eventually.of_forall fun y => by
          rw [hX, mem_preimage, Equiv.trans_apply,
            show Y = heightShear g '' diagramSpace σ ρ S from rfl, Equiv.image_eq_preimage_symm,
            mem_preimage])
    refine hgerm.isLocalModel ?_
    obtain ⟨h1, h2, -⟩ := hbd x hx
    refine pi_Icc_mem_nhds ?_ ?_ <;> intro i <;> induction i using Fin.lastCases with
    | last =>
      simp only [Pi.neg_apply, Pi.one_apply]
      show _ < _
      linarith [show x (Fin.last 3) = x 3 from rfl]
    | cast i => simp only [Pi.neg_apply, Pi.one_apply]; linarith [abs_lt.1 (h1 i)]
  · -- the collapse
    have hAc : IsCompactPolyhedron A := (isCompactPolyhedron_of_collapse hcol).1
    have hemb : IsPLEmbeddingOn A H :=
      GluingSpines.isPLEmbeddingOn_of_injOn hAc (hH.mono (subset_univ _)) H.injective.injOn
    have hA' : H '' A ⊆ Icc (-1) 1 :=
      image_subset_iff.2 fun a ha => (apply_mem_cube_iff hfix' a).2 (hA ha)
    have hcol' : PolyhedronCollapses (H '' A) (highGraph S g) := by
      rw [hgraph]
      exact polyhedronCollapses_image hemb subset_rfl hcol
    have hembL : IsPLEmbeddingOn (Icc (-1 : Fin 4 → ℝ) 1) L.symm :=
      GluingSpines.isPLEmbeddingOn_of_injOn (isCompactPolyhedron_Icc _ _)
        (hL.2.mono (subset_univ _)) L.symm.injective.injOn
    have := polyhedronCollapses_image hembL subset_rfl
      (hS.polyhedronCollapses_cube hσ hρ hg hg1 hS1 hA' hcol')
    rw [hLcube, image_union, ← hXimg] at this
    rwa [show {p : Fin 4 → ℝ | p 3 = 1 ∧ Fin.init p ∈ A} =
        L.symm '' {p | p 3 = 1 ∧ Fin.init p ∈ H '' A} from Set.ext fun p => by
      rw [Equiv.image_symm_eq_preimage, mem_preimage, mem_ofPred_eq, mem_ofPred_eq, (hLi p).1,
        (hLi p).2, H.injective.mem_set_image]]

end HandleCalculus.Shadow
