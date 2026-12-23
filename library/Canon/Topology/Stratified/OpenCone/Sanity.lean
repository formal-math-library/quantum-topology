import Canon.Topology.Stratified.OpenCone
import Canon.Lemmas.Topology.OpenConeChart
import Canon.Lemmas.Topology.OpenConeArcs
import Mathlib.Topology.LocalAtTarget

/-!
# Tests for the open cone of a stratified space and the models of chambering graphs

* The vertex is the zero-dimensional stratum, the strata above it are products with the interval,
  smoothly in both directions, and the cone on the empty space is a point in every member.
* The arcs at the cone point correspond to the vertices of the base: there are four in the cone on
  the complete graph with four vertices and two in the cone on the graph `P`.
* The models have the numbers of vertices and arcs `(0, 1)`, `(1, 1)`, `(1, 3)`, are locally
  conical, and carry the filtrations of `GenericMap.chamberingGraphModels`.
-/

noncomputable section

namespace StratifiedSpace.OpenConeSanity

open Set Topology
open scoped Manifold ContDiff

open PointedOpenCone

universe u

section Cone

variable {X : Type u} [TopologicalSpace X] {n : ℕ} (S : StratifiedSpace X n)

/-- The zero-dimensional member of the filtration is the cone point. -/
theorem skeleton_openCone_zero : (openCone S).skeleton 0 = {apex} :=
  PointedOpenCone.skeleton_zero S.skeleton

/-- The strata of positive dimension lie over those of the base. -/
theorem mem_stratum_openCone_iff (k : ℕ) (p : X × Ioo (0 : ℝ) 1) :
    interiorPoint p ∈ Set.filtrationStratum (openCone S).skeleton (k + 1) ↔
      p.1 ∈ Set.filtrationStratum S.skeleton k :=
  interiorPoint_mem_stratum_iff S.skeleton k p

/-- The product smooth structure: placing a stratum at a height is smooth. -/
theorem contMDiff_toStratum_openCone (k : ℕ) :
    letI := S.chartedSpace k
    letI : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1)))
        (Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) (k + 1)) :=
      (openCone S).chartedSpace (k + 1)
    ContMDiff ((𝓡 k).prod 𝓘(ℝ, ℝ)) (𝓡 (k + 1)) ∞ (toStratum S.skeleton k) :=
  contMDiff_toStratum S k

/-- The product smooth structure: base point and height are smooth. -/
theorem contMDiff_split_openCone (k : ℕ) :
    letI := S.chartedSpace k
    letI : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1)))
        (Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) (k + 1)) :=
      (openCone S).chartedSpace (k + 1)
    ContMDiff (𝓡 (k + 1)) ((𝓡 k).prod 𝓘(ℝ, ℝ)) ∞ (stratumHomeomorph S.skeleton k) :=
  contMDiff_stratumHomeomorph S k

/-- The cone on the empty space is a point, of dimension zero. -/
theorem openCone_of_isEmpty [IsEmpty X] :
    (∀ z : PointedOpenCone X, z = apex) ∧ ∀ j, (openCone S).skeleton j = univ := by
  have h : ∀ z : PointedOpenCone X, z = apex := fun z =>
    (eq_apex_or_interiorPoint z).resolve_right fun ⟨p, _⟩ => isEmptyElim p.1
  exact ⟨h, fun j => eq_univ_of_forall fun z => h z ▸ apex_mem_skeleton S.skeleton j⟩

end Cone

section Arcs

theorem natCard_arcs_openCone {X : Type*} [TopologicalSpace X] {n : ℕ}
    (S : StratifiedSpace X n) :
    Nat.card (ConnectedComponents (Set.filtrationStratum (openCone S).skeleton 1)) =
      Nat.card (Set.filtrationStratum S.skeleton 0) :=
  letI := S.chartedSpace 0
  haveI : DiscreteTopology (Set.filtrationStratum S.skeleton 0) :=
    ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) _
  natCard_arcs S.skeleton

end Arcs

section Graphs

/-- A Hausdorff space made of finitely many points and of finitely many arcs between them is a
stratified space of dimension `1`. -/
theorem exists_graph {X : Type} [TopologicalSpace X] [T2Space X] {V : Set X} (hV : V.Finite)
    {r : ℕ} {γ : Fin r × Icc (0 : ℝ) 1 → X} (hγ : Continuous γ)
    (hend : ∀ z, γ z ∈ V ↔ (z.2 : ℝ) = 0 ∨ (z.2 : ℝ) = 1)
    (hinj : ∀ z w, γ z ∉ V → γ z = γ w → z = w) (hcov : ∀ x ∉ V, ∃ z, γ z = x) :
    ∃ S : StratifiedSpace X 1, S.skeleton = fun j => if j = 0 then V else univ := by
  let s : ℕ → Set X := fun j => if j = 0 then V else univ
  have h0 : Set.filtrationStratum s 0 = V := rfl
  have h1 : Set.filtrationStratum s 1 = Vᶜ := (compl_eq_univ_sdiff V).symm
  have h2 (k : ℕ) : Set.filtrationStratum s (k + 2) = ∅ := Set.sdiff_self
  have charts : ∀ k, ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin k)) (Set.filtrationStratum s k),
      letI := c; IsManifold (𝓡 k) ∞ (Set.filtrationStratum s k) := by
    rintro (_ | _ | k)
    · have : Finite (Set.filtrationStratum s 0) := h0 ▸ hV.to_subtype
      let e : Set.filtrationStratum s 0 ≃ₜ
          Set.filtrationStratum (discrete (Set.filtrationStratum s 0)).skeleton 0 :=
        (Homeomorph.Set.univ _).symm
      let _ := (discrete (Set.filtrationStratum s 0)).chartedSpace 0
      have := (discrete (Set.filtrationStratum s 0)).isManifold 0
      exact ⟨e.chartedSpacePullback, Homeomorph.isManifold_pullback (𝓡 0) e ∞⟩
    · let g : γ ⁻¹' Vᶜ ≃ₜ (Vᶜ : Set X) :=
        (Equiv.ofBijective (Vᶜ.restrictPreimage γ)
          ⟨fun z w h => Subtype.ext (hinj _ _ z.2 (congrArg Subtype.val h)), fun x =>
            let ⟨z, hz⟩ := hcov x x.2
            ⟨⟨z, (hz ▸ x.2 : γ z ∈ Vᶜ)⟩, Subtype.ext hz⟩⟩).toHomeomorphOfContinuousClosed
          hγ.restrictPreimage (IsClosedMap.restrictPreimage hγ.isClosedMap _)
      let p : γ ⁻¹' Vᶜ ≃ₜ Fin r × Ioo (0 : ℝ) 1 :=
        { toFun := fun z => (z.1.1, ⟨z.1.2, by
            have := (hend z.1).not.1 z.2
            push Not at this
            exact ⟨z.1.2.2.1.lt_of_ne' this.1, z.1.2.2.2.lt_of_ne this.2⟩⟩)
          invFun := fun w => ⟨(w.1, ⟨w.2, w.2.2.1.le, w.2.2.2.le⟩), by
            refine (hend _).not.2 ?_
            push Not
            exact ⟨w.2.2.1.ne', w.2.2.2.ne⟩⟩
          left_inv := fun z => rfl
          right_inv := fun w => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      let e : Set.filtrationStratum s 1 ≃ₜ
          Set.filtrationStratum (PointedOpenCone.skeleton (discrete (Fin r)).skeleton) 1 :=
        ((Homeomorph.setCongr h1).trans (g.symm.trans p)).trans
          (((Homeomorph.Set.univ (Fin r)).symm.prodCongr (Homeomorph.refl _)).trans
            (stratumHomeomorph (discrete (Fin r)).skeleton 0).symm)
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1))
          (Set.filtrationStratum (PointedOpenCone.skeleton (discrete (Fin r)).skeleton) 1) :=
        (openCone (discrete (Fin r))).chartedSpace 1
      have : IsManifold (𝓡 1) ∞
          (Set.filtrationStratum (PointedOpenCone.skeleton (discrete (Fin r)).skeleton) 1) :=
        (openCone (discrete (Fin r))).isManifold 1
      exact ⟨e.chartedSpacePullback, Homeomorph.isManifold_pullback (𝓡 1) e ∞⟩
    · have : IsEmpty (Set.filtrationStratum s (k + 2)) := isEmpty_coe_sort.2 (h2 k)
      let c : ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) (Set.filtrationStratum s (k + 2)) :=
        ChartedSpace.empty _ _
      exact ⟨c, IsManifold.empty _⟩
  choose c hc using charts
  refine ⟨⟨s, fun j => ?_, fun i j h => ?_, if_neg one_ne_zero, c, hc⟩, rfl⟩
  · show IsClosed (if j = 0 then V else univ)
    split_ifs
    exacts [hV.isClosed, isClosed_univ]
  · show (if i = 0 then V else univ) ⊆ if j = 0 then V else univ
    split_ifs with hi hj hj
    exacts [subset_rfl, subset_univ V, absurd (Nat.le_zero.1 (hj ▸ h)) hi, subset_rfl]

/-- The positions of the vertices of `GenericMap.completeGraphFour`. -/
abbrev k4Pos : Fin 4 → Fin 3 → ℝ := ![0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- The six edges of the complete graph on four vertices. -/
def k4Arc (i : Fin 6) (t : ℝ) : Fin 3 → ℝ :=
  AffineMap.lineMap (k4Pos (GenericMap.k4Edges.get i).1) (k4Pos (GenericMap.k4Edges.get i).2) t

theorem k4Arc_apply (i : Fin 6) (t : ℝ) : k4Arc i t =
    (![![t, 0, 0], ![0, t, 0], ![0, 0, t], ![1 - t, t, 0], ![1 - t, 0, t], ![0, 1 - t, t]] :
      Fin 6 → Fin 3 → ℝ) i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [k4Arc, GenericMap.k4Edges, AffineMap.lineMap_apply, sub_eq_neg_add]

theorem k4Arc_mem_iff (i : Fin 6) (t : ℝ) :
    k4Arc i t ∈ k4Pos '' (Finset.univ : Finset (Fin 4)) ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨v, -, hv⟩
    rw [k4Arc_apply] at hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    fin_cases i <;> fin_cases v <;> simp at h0 h1 h2 <;> grind
  · rintro (rfl | rfl)
    · exact ⟨_, Finset.mem_coe.2 (Finset.mem_univ _), (AffineMap.lineMap_apply_zero _ _).symm⟩
    · exact ⟨_, Finset.mem_coe.2 (Finset.mem_univ _), (AffineMap.lineMap_apply_one _ _).symm⟩

theorem k4Arc_injective {i j : Fin 6} {t u : ℝ} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (h : k4Arc i t = k4Arc j u) : i = j ∧ t = u := by
  rw [k4Arc_apply, k4Arc_apply] at h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  fin_cases i <;> fin_cases j <;> simp at e0 e1 e2 ⊢ <;> grind

theorem continuous_k4Arc (i : Fin 6) : Continuous (k4Arc i) := by
  unfold k4Arc
  exact AffineMap.lineMap_continuous

/-- The complete graph on four vertices is a stratified space. -/
theorem exists_completeGraphFour : ∃ S : StratifiedSpace GenericMap.completeGraphFour.carrier 1,
    S.skeleton = GenericMap.completeGraphFour.skel := by
  have hmem (z : Fin 6 × Icc (0 : ℝ) 1) : k4Arc z.1 z.2 ∈ ⋃ e ∈ GenericMap.k4Edges,
      segment ℝ (k4Pos e.1) (k4Pos e.2) := by
    refine mem_biUnion (List.get_mem GenericMap.k4Edges z.1) ?_
    rw [segment_eq_image_lineMap]
    exact ⟨z.2, z.2.2, rfl⟩
  have : T2Space GenericMap.completeGraphFour.carrier :=
    inferInstanceAs (T2Space ↥(⋃ e ∈ GenericMap.k4Edges, segment ℝ (k4Pos e.1) (k4Pos e.2)))
  refine exists_graph (X := GenericMap.completeGraphFour.carrier)
    (V := Subtype.val ⁻¹' (k4Pos '' (Finset.univ : Finset (Fin 4)))) (r := 6)
    (γ := fun z => ⟨k4Arc z.1 z.2, hmem z⟩) ?_ ?_ ?_ ?_ ?_
  · exact ((Finset.univ.finite_toSet).image _).preimage Subtype.val_injective.injOn
  · refine Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun i => ?_) _
    exact (continuous_k4Arc i).comp continuous_subtype_val
  · exact fun z => k4Arc_mem_iff z.1 z.2
  · intro z w hz h
    have hz' := (k4Arc_mem_iff z.1 z.2).not.1 hz
    push Not at hz'
    obtain ⟨h1, h2⟩ := k4Arc_injective hz'.1 hz'.2 (congrArg Subtype.val h)
    exact Prod.ext h1 (Subtype.ext h2)
  · rintro ⟨x, hx⟩ -
    obtain ⟨e, he, hx'⟩ := mem_iUnion₂.1 hx
    obtain ⟨i, rfl⟩ := List.get_of_mem he
    rw [segment_eq_image_lineMap] at hx'
    obtain ⟨t, ht, rfl⟩ := hx'
    exact ⟨(i, ⟨t, ht⟩), rfl⟩

/-- The cone on the complete graph on four vertices: four arcs start at the cone point, one over
each vertex of the graph. -/
theorem exists_cone_completeGraphFour :
    ∃ S : StratifiedSpace GenericMap.completeGraphFour.carrier 1,
      S.skeleton = GenericMap.completeGraphFour.skel ∧
        Nat.card (ConnectedComponents (Set.filtrationStratum (openCone S).skeleton 1)) = 4 := by
  obtain ⟨S, hS⟩ := exists_completeGraphFour
  refine ⟨S, hS, (natCard_arcs_openCone S).trans ?_⟩
  rw [hS]
  show (Subtype.val ⁻¹' (k4Pos '' (Finset.univ : Finset (Fin 4))) :
    Set ↥(⋃ e ∈ GenericMap.k4Edges, segment ℝ (k4Pos e.1) (k4Pos e.2))).ncard = 4
  have hinj : Function.Injective k4Pos := fun v w h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    fin_cases v <;> fin_cases w <;> simp at h0 h1 h2 ⊢
  rw [Set.ncard_preimage_of_injective_subset_range Subtype.val_injective,
    Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_fin]
  rintro _ ⟨v, -, rfl⟩
  obtain ⟨w, hvw⟩ : ∃ w, (v, w) ∈ GenericMap.k4Edges ∨ (w, v) ∈ GenericMap.k4Edges := by
    revert v
    decide
  rw [Subtype.range_coe]
  rcases hvw with h | h
  · exact mem_biUnion h (left_mem_segment ℝ _ _)
  · exact mem_biUnion h (right_mem_segment ℝ _ _)

/-- The two arcs of the graph `P`: the loop and the leg. -/
def pArc : Fin 2 → ℝ → Fin 3 → ℝ :=
  ![fun t => ![max 0 (min (3 * t) (2 - 3 * t)), max 0 (min (3 * t - 1) (3 - 3 * t)), 0],
    fun t => ![-t, 0, 0]]

theorem pArc_zero {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t ≤ 1 / 3 ∧ pArc 0 t = ![3 * t, 0, 0] ∨
      1 / 3 ≤ t ∧ t ≤ 2 / 3 ∧ pArc 0 t = ![2 - 3 * t, 3 * t - 1, 0] ∨
      2 / 3 ≤ t ∧ pArc 0 t = ![0, 3 - 3 * t, 0] := by
  have e (x y : ℝ) (hx : max 0 (min (3 * t) (2 - 3 * t)) = x)
      (hy : max 0 (min (3 * t - 1) (3 - 3 * t)) = y) : pArc 0 t = ![x, y, 0] := by
    rw [← hx, ← hy]
    rfl
  rcases le_total t (1 / 3) with h | h
  · exact Or.inl ⟨h, e _ _ (by grind) (by grind)⟩
  rcases le_total t (2 / 3) with h' | h'
  · exact Or.inr (Or.inl ⟨h, h', e _ _ (by grind) (by grind)⟩)
  · exact Or.inr (Or.inr ⟨h', e _ _ (by grind) (by grind)⟩)

/-- The positions of the vertices and of the corners of `GenericMap.pGraph`. -/
abbrev pPos : Fin 4 → Fin 3 → ℝ := ![0, ![1, 0, 0], ![0, 1, 0], ![-1, 0, 0]]

theorem pArc_mem (i : Fin 2) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    pArc i t ∈ ⋃ e ∈ GenericMap.pGraphEdges, segment ℝ (pPos e.1) (pPos e.2) := by
  have key (e : Fin 4 × Fin 4) (he : e ∈ GenericMap.pGraphEdges) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
      {x : Fin 3 → ℝ} (hx : AffineMap.lineMap (pPos e.1) (pPos e.2) s = x) :
      x ∈ ⋃ e ∈ GenericMap.pGraphEdges, segment ℝ (pPos e.1) (pPos e.2) :=
    mem_biUnion he (segment_eq_image_lineMap ℝ (pPos e.1) (pPos e.2) ▸ ⟨s, hs, hx⟩)
  fin_cases i
  · rcases pArc_zero h0 h1 with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩
    · refine key (0, 1) (by decide) (s := 3 * t) ⟨by linarith, by linarith⟩ (e ▸ ?_)
      ext j
      fin_cases j <;> simp [AffineMap.lineMap_apply]
    · refine key (1, 2) (by decide) (s := 3 * t - 1) ⟨by linarith, by linarith⟩ (e ▸ ?_)
      ext j
      fin_cases j <;> simp [AffineMap.lineMap_apply]
      ring
    · refine key (2, 0) (by decide) (s := 3 * t - 2) ⟨by linarith, by linarith⟩ (e ▸ ?_)
      ext j
      fin_cases j <;> simp [AffineMap.lineMap_apply]
      ring
  · refine key (0, 3) (by decide) (s := t) ⟨h0, h1⟩ ?_
    ext j
    fin_cases j <;> simp [AffineMap.lineMap_apply, pArc]

theorem pArc_mem_iff (i : Fin 2) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    pArc i t ∈ pPos '' ({0, 3} : Finset (Fin 4)) ↔ t = 0 ∨ t = 1 := by
  have hp : pPos '' ({0, 3} : Finset (Fin 4)) = {0, ![-1, 0, 0]} := by simp [image_pair]
  rw [hp, mem_insert_iff, mem_singleton_iff]
  fin_cases i
  · rcases pArc_zero h0 h1 with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [Fin.zero_eta, e] <;>
      simp [funext_iff, Fin.forall_fin_succ] <;> grind
  · simp [pArc, funext_iff, Fin.forall_fin_succ]

theorem pArc_injective {i j : Fin 2} {t u : ℝ} (h0 : 0 < t) (h1 : t < 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (h : pArc i t = pArc j u) : i = j ∧ t = u := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have ht := pArc_zero h0.le h1.le
  have hu := pArc_zero hu0 hu1
  fin_cases i <;> fin_cases j
  · rcases ht with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rcases hu with ⟨g, k⟩ | ⟨g, g', k⟩ | ⟨g, k⟩ <;>
      simp [e, k] at e0 e1 <;> grind
  · simp [pArc] at e0 e1
    grind
  · simp [pArc] at e0 e1
    grind
  · simp [pArc] at e0
    exact ⟨rfl, e0⟩

theorem continuous_pArc (i : Fin 2) : Continuous (pArc i) := by
  refine continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [pArc] <;> fun_prop

theorem exists_pArc_eq {x : Fin 3 → ℝ}
    (hx : x ∈ ⋃ e ∈ GenericMap.pGraphEdges, segment ℝ (pPos e.1) (pPos e.2)) :
    ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, pArc i t = x := by
  obtain ⟨e, he, hx⟩ := mem_iUnion₂.1 hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s, ⟨h0, h1⟩, rfl⟩ := hx
  simp only [GenericMap.pGraphEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · refine ⟨0, s / 3, ⟨by linarith, by linarith⟩, ?_⟩
    ext j
    fin_cases j <;> simp [pArc, AffineMap.lineMap_apply] <;> grind
  · refine ⟨0, (s + 1) / 3, ⟨by linarith, by linarith⟩, ?_⟩
    ext j
    fin_cases j <;> simp [pArc, AffineMap.lineMap_apply] <;> grind
  · refine ⟨0, (s + 2) / 3, ⟨by linarith, by linarith⟩, ?_⟩
    ext j
    fin_cases j <;> simp [pArc, AffineMap.lineMap_apply] <;> grind
  · refine ⟨1, s, ⟨h0, h1⟩, ?_⟩
    ext j
    fin_cases j <;> simp [pArc, AffineMap.lineMap_apply]

/-- The graph `P`, with its trivalent and its univalent vertex, is a stratified space. -/
theorem exists_pGraph : ∃ S : StratifiedSpace GenericMap.pGraph.carrier 1,
    S.skeleton = GenericMap.pGraph.skel := by
  have : T2Space GenericMap.pGraph.carrier :=
    inferInstanceAs (T2Space ↥(⋃ e ∈ GenericMap.pGraphEdges, segment ℝ (pPos e.1) (pPos e.2)))
  refine exists_graph (X := GenericMap.pGraph.carrier)
    (V := Subtype.val ⁻¹' (pPos '' ({0, 3} : Finset (Fin 4)))) (r := 2)
    (γ := fun z => ⟨pArc z.1 z.2, pArc_mem z.1 z.2.2.1 z.2.2.2⟩) ?_ ?_ ?_ ?_ ?_
  · exact ((Finset.finite_toSet _).image _).preimage Subtype.val_injective.injOn
  · refine Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun i => ?_) _
    exact (continuous_pArc i).comp continuous_subtype_val
  · exact fun z => pArc_mem_iff z.1 z.2.2.1 z.2.2.2
  · intro z w hz h
    have hz' := (pArc_mem_iff z.1 z.2.2.1 z.2.2.2).not.1 hz
    push Not at hz'
    obtain ⟨h1, h2⟩ := pArc_injective (z.2.2.1.lt_of_ne' hz'.1) (z.2.2.2.lt_of_ne hz'.2) w.2.2.1
      w.2.2.2 (congrArg Subtype.val h)
    exact Prod.ext h1 (Subtype.ext h2)
  · rintro ⟨x, hx⟩ -
    obtain ⟨i, t, ht, h⟩ := exists_pArc_eq hx
    exact ⟨(i, ⟨t, ht⟩), Subtype.ext h⟩

/-- The cone on the graph `P`: two arcs start at the cone point. -/
theorem exists_cone_pGraph : ∃ S : StratifiedSpace GenericMap.pGraph.carrier 1,
    S.skeleton = GenericMap.pGraph.skel ∧
      Nat.card (ConnectedComponents (Set.filtrationStratum (openCone S).skeleton 1)) = 2 := by
  obtain ⟨S, hS⟩ := exists_pGraph
  refine ⟨S, hS, (natCard_arcs_openCone S).trans ?_⟩
  rw [hS]
  show (Subtype.val ⁻¹' (pPos '' ({0, 3} : Finset (Fin 4))) :
    Set ↥(⋃ e ∈ GenericMap.pGraphEdges, segment ℝ (pPos e.1) (pPos e.2))).ncard = 2
  have hinj : Function.Injective pPos := fun v w h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases v <;> fin_cases w <;> simp at h0 h1 ⊢ <;> grind
  rw [Set.ncard_preimage_of_injective_subset_range Subtype.val_injective,
    Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  · rfl
  rintro _ ⟨v, hv, rfl⟩
  rw [Subtype.range_coe]
  have h : ((0 : Fin 4), (3 : Fin 4)) ∈ GenericMap.pGraphEdges := by decide
  rcases Finset.mem_insert.1 (Finset.mem_coe.1 hv) with rfl | hv
  · exact mem_biUnion h (left_mem_segment ℝ _ _)
  · exact Finset.mem_singleton.1 hv ▸ mem_biUnion h (right_mem_segment ℝ _ _)

end Graphs

section Models

/-- The numbers of vertices and of arcs. -/
def census (M : Σ' (X : Type) (_ : TopologicalSpace X), StratifiedSpace X 1) : ℕ × ℕ :=
  letI := M.2.1
  (Nat.card (Set.filtrationStratum M.2.2.skeleton 0),
    Nat.card (ConnectedComponents (Set.filtrationStratum M.2.2.skeleton 1)))

theorem census_line : census ⟨ℝ, inferInstance, line⟩ = (0, 1) := by
  refine Prod.ext ?_ ?_
  · show Nat.card (Set.filtrationStratum lineSkeleton 0) = 0
    have : IsEmpty (Set.filtrationStratum lineSkeleton 0) :=
      isEmpty_coe_sort.2 (show lineSkeleton 0 = ∅ from if_pos rfl)
    exact Nat.card_of_isEmpty
  · have h : Set.filtrationStratum lineSkeleton 1 = univ := by
      simp [Set.filtrationStratum, lineSkeleton]
    show Nat.card (ConnectedComponents (Set.filtrationStratum lineSkeleton 1)) = 1
    rw [natCard_components_congr ((Homeomorph.setCongr h).trans (Homeomorph.Set.univ ℝ))]
    exact Nat.card_unique

theorem census_cone (r : ℕ) :
    census ⟨PointedOpenCone (Fin r), inferInstance, openCone (discrete (Fin r))⟩ = (1, r) := by
  refine Prod.ext ?_ ?_
  · show Nat.card (Set.filtrationStratum (openCone (discrete (Fin r))).skeleton 0) = 1
    rw [show Set.filtrationStratum (openCone (discrete (Fin r))).skeleton 0 = {apex} from
      skeleton_openCone_zero _]
    simp
  · refine (natCard_arcs_openCone (discrete (Fin r))).trans ?_
    show Nat.card (univ : Set (Fin r)) = r
    simp

/-- There are three models: no vertex and one edge, a univalent vertex, a trivalent vertex. -/
theorem image_census : census '' chamberingGraphModels = {(0, 1), (1, 1), (1, 3)} := by
  simp only [chamberingGraphModels, image_insert_eq, image_singleton, census_line, census_cone]

/-- A discrete space is locally conical. -/
theorem isLocallyConical_discrete (Q : Type) [TopologicalSpace Q] [DiscreteTopology Q] :
    (discrete Q).IsLocallyConical := by
  rw [IsLocallyConical]
  intro x
  refine ⟨0, 0, Fin.elim0, fun _ => PEmpty.{1}, fun _ => inferInstance, fun i => i.elim0, rfl,
    fun i => i.elim0, fun i => i.elim0, {x}, isOpen_discrete _, rfl,
    { toFun := fun _ => (0, fun i => i.elim0)
      invFun := fun _ => ⟨x, rfl⟩
      left_inv := fun v => Subtype.ext v.2.symm
      right_inv := fun z => Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }, fun j v => ?_, fun (d : Fin 0 → ℕ) c z _ => ?_⟩
  · exact iff_of_true (mem_univ _)
      ⟨fun i => i.elim0, (by simp : 0 + ∑ i : Fin 0, (i.elim0 : ℕ) ≤ j), fun i => i.elim0⟩
  · show ∃ g : (Fin 0 → ℝ) × (∀ i : Fin 0, Fin (d i) → ℝ) →
      Set.filtrationStratum (discrete Q).skeleton (0 + ∑ i : Fin 0, d i), _
    have hJ : 0 + ∑ i : Fin 0, d i = 0 := by simp
    refine ⟨fun _ => ⟨x, by rw [hJ]; exact mem_univ x⟩, Filter.Eventually.of_forall fun _ => rfl,
      ?_⟩
    let _ := (discrete Q).chartedSpace (0 + ∑ i : Fin 0, d i)
    exact ⟨contMDiffAt_const, fun v w _ => Subsingleton.elim
      (α := (Fin 0 → ℝ) × (∀ i : Fin 0, Fin (d i) → ℝ)) v w⟩

/-- The cones on one and on three points are locally conical. -/
theorem isLocallyConical_cone_points (r : ℕ) [NeZero r] :
    (openCone (discrete (Fin r))).IsLocallyConical :=
  isLocallyConical_openCone _ (isLocallyConical_discrete _)

/-- The filtered spaces of `GenericMap.chamberingGraphModels` are these models. -/
theorem exists_filtered_homeomorph {M : Stratified.ConeProduct.{0} 1}
    (hM : M ∈ GenericMap.chamberingGraphModels) : ∃ N ∈ chamberingGraphModels,
      letI := N.2.1
      ∃ e : M.Carrier ≃ₜ N.1, ∀ j z, z ∈ M.skeleton j ↔ e z ∈ N.2.2.skeleton j := by
  have hcone : ∀ r : ℕ, ∃ e : (Stratified.LocalModel.cone (Stratified.Link.finDiscrete r)).Carrier
      ≃ₜ PointedOpenCone (Fin r), ∀ j z,
      z ∈ (Stratified.LocalModel.cone (Stratified.Link.finDiscrete r)).skeleton j ↔
        e z ∈ (openCone (discrete (Fin r))).skeleton j := by
    intro r
    refine ⟨(coneModelHomeomorph (Fin r)).symm.trans (Homeomorph.Set.univ _), fun j z => ?_⟩
    constructor
    · rintro ⟨d, hd, hd'⟩
      change Fin 1 → ℕ at d
      change 0 + ∑ i : Fin 1, d i ≤ j at hd
      exact (openCone (discrete (Fin r))).monotone_skeleton
        (by rw [Fin.sum_univ_one, zero_add] at hd; exact hd) (hd' (0 : Fin 1))
    · exact fun hz => ⟨fun _ => j, (by simp : 0 + ∑ _i : Fin 1, j ≤ j),
        fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; exact hz⟩
  rcases hM with rfl | rfl | rfl
  · refine ⟨⟨ℝ, inferInstance, line⟩, mem_insert _ _, ?_⟩
    have : IsEmpty (Fin (Stratified.LocalModel.euclidean.{0} 1).m) := Fin.isEmpty
    refine ⟨(Homeomorph.prodUnique _ _).trans (Homeomorph.funUnique (Fin 1) ℝ), fun j z => ?_⟩
    rcases j with _ | j
    · refine iff_of_false ?_ (fun h => ?_)
      · rintro ⟨d, hd, -⟩
        change 1 + _ ≤ 0 at hd
        omega
      · change _ ∈ lineSkeleton 0 at h
        simp [lineSkeleton] at h
    · refine iff_of_true ⟨fun i => i.elim0, ?_, fun i => i.elim0⟩ ?_
      · change 1 + ∑ i : Fin 0, (i.elim0 : ℕ) ≤ j + 1
        simp
      · show _ ∈ lineSkeleton (j + 1)
        simp [lineSkeleton]
  · exact ⟨_, mem_insert_of_mem _ (mem_insert _ _), hcone 1⟩
  · exact ⟨_, mem_insert_of_mem _ (mem_insert_of_mem _ rfl), hcone 3⟩

/-- Conversely every model is one of the filtered spaces. -/
theorem exists_filtered_homeomorph' {N : Σ' (X : Type) (_ : TopologicalSpace X), StratifiedSpace X 1}
    (hN : N ∈ chamberingGraphModels) : ∃ M ∈ GenericMap.chamberingGraphModels,
      census N = (if M.k = 1 then 0 else 1, if h : 0 < M.m then
        Nat.card (M.link ⟨0, h⟩).carrier else 1) := by
  rcases hN with rfl | rfl | rfl
  · refine ⟨_, mem_insert _ _, ?_⟩
    rw [census_line]; rfl
  · refine ⟨_, mem_insert_of_mem _ (mem_insert _ _), ?_⟩
    rw [census_cone]
    exact Prod.ext rfl (Nat.card_fin 1).symm
  · refine ⟨_, mem_insert_of_mem _ (mem_insert_of_mem _ rfl), ?_⟩
    rw [census_cone]
    exact Prod.ext rfl (Nat.card_fin 3).symm

end Models

end StratifiedSpace.OpenConeSanity

end
