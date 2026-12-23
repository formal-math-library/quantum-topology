import Canon.Skein.Teichmuller.Decorated


noncomputable section

namespace SkeinTeichmullerDecoratedWidening

open Set CombinatorialTriangulation PuncturedSurface

abbrev Tri : Type := stdSimplex ℝ (Fin 3)

theorem sum_three (x : Tri) : x.1 0 + x.1 1 + x.1 2 = 1 := by
  have := x.2.2
  rwa [Fin.sum_univ_three] at this

def triRange : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

def scale (p : ℝ × ℝ) : ℝ := max (max p.1 0 + max p.2 0) 1

theorem scale_pos (p : ℝ × ℝ) : 0 < scale p := lt_of_lt_of_le one_pos (le_max_right _ _)

def clampA (p : ℝ × ℝ) : ℝ := max p.1 0 / scale p

def clampB (p : ℝ × ℝ) : ℝ := max p.2 0 / scale p

theorem clamp_mem (p : ℝ × ℝ) : (clampA p, clampB p) ∈ triRange := by
  refine ⟨div_nonneg (le_max_right _ _) (scale_pos p).le,
    div_nonneg (le_max_right _ _) (scale_pos p).le, ?_⟩
  show max p.1 0 / scale p + max p.2 0 / scale p ≤ 1
  rw [← add_div]
  exact div_le_one_of_le₀ (le_max_left _ _) (scale_pos p).le

theorem clamp_of_mem {p : ℝ × ℝ} (hp : p ∈ triRange) : clampA p = p.1 ∧ clampB p = p.2 := by
  have hs : scale p = 1 := by
    rw [scale, max_eq_left hp.1, max_eq_left hp.2.1, max_eq_right hp.2.2]
  exact ⟨by rw [clampA, hs, div_one, max_eq_left hp.1],
    by rw [clampB, hs, div_one, max_eq_left hp.2.1]⟩

theorem continuous_scale : Continuous scale :=
  ((continuous_fst.max continuous_const).add (continuous_snd.max continuous_const)).max
    continuous_const

def unchart (p : ℝ × ℝ) : Tri :=
  ⟨![clampA p, clampB p, 1 - clampA p - clampB p], by
    have h := clamp_mem p
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j
      · exact h.1
      · exact h.2.1
      · show 0 ≤ 1 - clampA p - clampB p
        linarith [h.2.2]
    · rw [Fin.sum_univ_three]
      show clampA p + clampB p + (1 - clampA p - clampB p) = 1
      ring⟩

theorem continuous_unchart : Continuous unchart := by
  have hA : Continuous clampA :=
    (continuous_fst.max continuous_const).div continuous_scale fun p => (scale_pos p).ne'
  have hB : Continuous clampB :=
    (continuous_snd.max continuous_const).div continuous_scale fun p => (scale_pos p).ne'
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  fin_cases j
  · exact hA
  · exact hB
  · exact (continuous_const.sub hA).sub hB

def triChart : PartialEquiv Tri (ℝ × ℝ) where
  toFun x := (x.1 0, x.1 1)
  invFun := unchart
  source := univ
  target := triRange
  map_source' x _ := ⟨x.2.1 0, x.2.1 1, by linarith [sum_three x, x.2.1 2]⟩
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    have hx : ((x.1 0, x.1 1) : ℝ × ℝ) ∈ triRange :=
      ⟨x.2.1 0, x.2.1 1, by linarith [sum_three x, x.2.1 2]⟩
    obtain ⟨ha, hb⟩ := clamp_of_mem hx
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    · exact ha
    · exact hb
    · show 1 - clampA (x.1 0, x.1 1) - clampB (x.1 0, x.1 1) = x.1 2
      rw [ha, hb]
      linarith [sum_three x]
  right_inv' p hp := by
    obtain ⟨ha, hb⟩ := clamp_of_mem hp
    exact Prod.ext ha hb

theorem convex_triRange : Convex ℝ triRange := by
  intro p hp q hq a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ a * p.1 + b * q.1
    nlinarith [hp.1, hq.1]
  · show 0 ≤ a * p.2 + b * q.2
    nlinarith [hp.2.1, hq.2.1]
  · show a * p.1 + b * q.1 + (a * p.2 + b * q.2) ≤ 1
    nlinarith [hp.2.2, hq.2.2]

def triOpen : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

theorem isOpen_triOpen : IsOpen triOpen :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

theorem triOpen_subset : triOpen ⊆ triRange :=
  fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

def triModel : ModelWithCorners ℝ (ℝ × ℝ) Tri :=
  ModelWithCorners.ofConvexRange triChart rfl convex_triRange
    (((continuous_apply 0).comp continuous_subtype_val).prodMk
      ((continuous_apply 1).comp continuous_subtype_val)) continuous_unchart
    ⟨(1 / 3, 1 / 3), interior_maximal triOpen_subset isOpen_triOpen
      ⟨by norm_num, by norm_num, by norm_num⟩⟩

theorem triModel_apply (x : Tri) : triModel x = (x.1 0, x.1 1) := rfl

theorem range_triModel : range triModel = triRange := by
  refine Subset.antisymm ?_ fun p hp => ⟨unchart p, triChart.right_inv' hp⟩
  rintro _ ⟨x, rfl⟩
  exact triChart.map_source' (mem_univ x)

theorem mem_boundary_iff (x : Tri) : x ∈ triModel.boundary Tri ↔ ∃ j, x.1 j = 0 := by
  show triModel x ∈ frontier (range triModel) ↔ _
  rw [range_triModel, triModel_apply]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hpos (j : Fin 3) : 0 < x.1 j := lt_of_le_of_ne (x.2.1 j) (hc j).symm
    have hmem : ((x.1 0, x.1 1) : ℝ × ℝ) ∈ triOpen :=
      ⟨hpos 0, hpos 1, by linarith [sum_three x, hpos 2]⟩
    exact h.2 (interior_maximal triOpen_subset isOpen_triOpen hmem)
  · rintro ⟨j, hj⟩
    refine ⟨subset_closure ⟨x.2.1 0, x.2.1 1, by linarith [sum_three x, x.2.1 2]⟩, fun hint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    have key (a b : ℝ) (h1 : |a - x.1 0| < ε) (h2 : |b - x.1 1| < ε) : (a, b) ∈ triRange :=
      hball (by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq]))
    have he : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
    have h0 : |x.1 1 - x.1 1| < ε := by rw [sub_self, abs_zero]; exact hε
    have h0' : |x.1 0 - x.1 0| < ε := by rw [sub_self, abs_zero]; exact hε
    fin_cases j
    · have := key (x.1 0 - ε / 2) (x.1 1) (by rw [sub_sub_cancel_left, abs_neg]; exact he) h0
      have hj' : x.1 0 = 0 := hj
      linarith [this.1]
    · have := key (x.1 0) (x.1 1 - ε / 2) h0' (by rw [sub_sub_cancel_left, abs_neg]; exact he)
      have hj' : x.1 1 = 0 := hj
      linarith [this.2.1]
    · have := key (x.1 0 + ε / 2) (x.1 1) (by rw [add_sub_cancel_left]; exact he) h0
      have hj' : x.1 2 = 0 := hj
      linarith [this.2.2, sum_three x]

def vertex (i : Fin 3) : Tri := ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩

theorem eq_vertex {x : Tri} {j : Fin 3} (h : x.1 j = 1) : x = vertex j := by
  have hs := sum_three x
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  refine Subtype.ext (funext fun k => ?_)
  fin_cases j <;> fin_cases k <;> simp [vertex] at h ⊢ <;> linarith

theorem vertex_apply_succ (i : Fin 3) : (vertex i).1 (i + 1) = 0 :=
  Pi.single_eq_of_ne (by fin_cases i <;> decide) _

theorem vertex_mem_boundary (i : Fin 3) : vertex i ∈ triModel.boundary Tri :=
  (mem_boundary_iff _).2 ⟨i + 1, vertex_apply_succ i⟩

open Classical in
def triSurface : PuncturedSurface triModel Tri where
  punctures := Finset.image vertex Finset.univ
  meets_boundary x hx := by
    obtain ⟨j, hj⟩ := (mem_boundary_iff x).1 hx
    let v := vertex (j + 1)
    have hv : v.1 j = 0 := Pi.single_eq_of_ne (by fin_cases j <;> decide) _
    let γ : unitInterval → Tri := fun t => ⟨(1 - (t : ℝ)) • x.1 + (t : ℝ) • v.1,
      convex_stdSimplex ℝ (Fin 3) x.2 v.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)⟩
    have hγ : Continuous γ := Continuous.subtype_mk
      (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)) _
    have hsub : range γ ⊆ triModel.boundary Tri := by
      rintro _ ⟨t, rfl⟩
      refine (mem_boundary_iff _).2 ⟨j, ?_⟩
      show (1 - (t : ℝ)) * x.1 j + (t : ℝ) * v.1 j = 0
      rw [hj, hv]
      ring
    have h0 : γ 0 = x := Subtype.ext (by simp [γ])
    have h1 : γ 1 = v := Subtype.ext (by simp [γ])
    refine ⟨v, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    exact (isPreconnected_range hγ).subset_connectedComponentIn ⟨0, h0⟩ hsub ⟨1, h1⟩
  finrank_eq := by simp
  compactSpace := inferInstance
  t2Space := inferInstance

theorem mem_carrier_iff (x : Tri) : x ∈ triSurface.carrier ↔ ∀ j, x.1 j ≠ 1 := by
  classical
  show x ∉ triSurface.punctures ↔ _
  constructor
  · intro h j hj
    exact h (Finset.mem_image.2 ⟨j, Finset.mem_univ _, (eq_vertex hj).symm⟩)
  · intro h hmem
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hmem
    exact h i (by simp [vertex])

abbrev triΔ : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

def triRealization : triΔ.IdealRealization triSurface.carrier where
  toFun := ⟨fun x => ⟨x.2.1, (mem_carrier_iff _).2 x.2.2⟩,
    continuous_sigma fun _ => continuous_subtype_val.subtype_mk _⟩
  isQuotientMap := Topology.IsQuotientMap.of_inverse
    (f := fun y : triSurface.carrier => (⟨(), ⟨y.1, (mem_carrier_iff _).1 y.2⟩⟩ :
      Σ _ : Unit, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}))
    (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _))
    (continuous_sigma fun _ => continuous_subtype_val.subtype_mk _) fun _ => rfl
  apply_eq_iff x y := by
    constructor
    · intro h
      obtain ⟨⟨⟩, x⟩ := x
      obtain ⟨⟨⟩, y⟩ := y
      obtain rfl : x = y := Subtype.ext (congrArg Subtype.val h :)
      exact .refl _
    · intro h
      induction h with
      | rel a b hab =>
        obtain ⟨f, g, i, j, t, hne, hs, -⟩ := hab
        exact (hne (Prod.ext (Subsingleton.elim f g) hs)).elim
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def triDecorated : triSurface.DecoratedIdealTriangulation := ⟨⟨triΔ, triRealization⟩, fun _ => 0⟩

theorem nonempty_decoratedIdealTriangulation :
    Nonempty triSurface.DecoratedIdealTriangulation :=
  ⟨triDecorated⟩

theorem decoratedFace_triDecorated (x : ↥idealTriangle) :
    (triDecorated.decoratedFace () x).1 = x.1 := by
  refine Subtype.ext (funext fun j => ?_)
  show x.1.1 (j - 0) = x.1.1 j
  rw [sub_zero]

theorem boundary_ne_empty : ¬ triModel.boundary Tri = ∅ := fun h => by
  have := vertex_mem_boundary 0
  rw [h] at this
  exact this

theorem punctures_subset_boundary : ↑triSurface.punctures ⊆ triModel.boundary Tri := by
  classical
  intro p hp
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
  exact vertex_mem_boundary i

theorem decorated_of_not_closed :
    Nonempty triSurface.DecoratedIdealTriangulation ∧ ¬ triModel.boundary Tri = ∅ :=
  ⟨nonempty_decoratedIdealTriangulation, boundary_ne_empty⟩

end SkeinTeichmullerDecoratedWidening
