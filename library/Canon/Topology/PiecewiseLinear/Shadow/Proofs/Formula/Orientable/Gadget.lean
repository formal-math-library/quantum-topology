/-
A tetrahedron collapses onto a house on its bottom.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Image
import Canon.Lemmas.Topology.PiecewiseLinear.TriangleListModel
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.GadgetTables
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.SignedComplex

/-!
# The house in a tetrahedron

A tetrahedron in any real vector space collapses onto a signed complex which contains its bottom
triangle and meets the plane of the bottom in it only.

* `HandleCalculus.Shadow.exists_house`: the house.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus.Shadow

namespace Gadget

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The barycentric coordinates of the nine points. -/
def weight (v : Fin 9) : Fin 4 → ℝ :=
  ![(6 - coord v 0 - coord v 1 - coord v 2) / 6, coord v 0 / 6, coord v 1 / 6, coord v 2 / 6]

/-- The nine points in the tetrahedron with corners `q`. -/
def point (q : Fin 4 → E) (v : Fin 9) : E :=
  ∑ m, weight v m • q m

theorem weight_spec (v : Fin 9) : (∀ m, 0 ≤ weight v m) ∧ ∑ m, weight v m = 1 := by
  obtain ⟨h0, h6⟩ := bottom_mem_house.2.2.1 v
  have h6' : (coord v 0 : ℝ) + coord v 1 + coord v 2 ≤ 6 := by exact_mod_cast h6
  have h0' : ∀ i, (0 : ℝ) ≤ coord v i := fun i => by exact_mod_cast h0 i
  refine ⟨fun m => ?_, ?_⟩
  · have h₀ := h0' 0
    have h₁ := h0' 1
    have h₂ := h0' 2
    fin_cases m <;> simp [weight] <;> linarith
  · simp [Fin.sum_univ_four, weight]
    ring

theorem point_corner (q : Fin 4 → E) :
    point q 0 = q 0 ∧ point q 1 = q 1 ∧ point q 2 = q 2 ∧ point q 3 = q 3 := by
  obtain ⟨-, -, -, h0, h1, h2, h3⟩ := bottom_mem_house
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [point, weight, Fin.sum_univ_four, h0, h1, h2, h3]

/-- The point over a vertex of the abstract complex. -/
def place (q : Fin 4 → E) : (Fin 9 →₀ ℝ) →ₗ[ℝ] E :=
  Finsupp.linearCombination ℝ (point q)

theorem place_pt (q : Fin 4 → E) (v : Fin 9) : place q (TriangleModel.pt v) = point q v := by
  simp [place, TriangleModel.pt]

theorem mem_closure_iff {Δ : Finset (Finset (Fin 9))} {u : Finset (Fin 9)} :
    u ∈ closure Δ ↔ u.Nonempty ∧ ∃ t ∈ Δ, u ⊆ t := by
  simp [closure, and_comm]

theorem faces_complex (Δ : Finset (Finset (Fin 9))) :
    (TriangleModel.complex Δ).faces =
      (fun u : Finset (Fin 9) => u.image TriangleModel.pt) ''
        (↑(closure Δ) : Set (Finset (Fin 9))) := by
  ext s
  simp [TriangleModel.mem_faces_iff, mem_closure_iff]

theorem closure_stage : ∀ k ≤ collapses.length, closure (stage k) = stage k
  | 0, _ => stage_last.2
  | k + 1, h => (forall_stage k h).2.2.2.2.2

/-- The abstract collapse of the thirteen tetrahedra onto the house. -/
theorem reflTransGen_house : Relation.ReflTransGen IsElementaryCollapse
    (TriangleModel.complex tets) (TriangleModel.complex house) := by
  have hstep : ∀ k ≤ collapses.length, Relation.ReflTransGen IsElementaryCollapse
      (TriangleModel.complex tets) (TriangleModel.complex (stage k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [show TriangleModel.complex (stage 0) = TriangleModel.complex tets from
        SimplicialComplex.ext (by
          rw [faces_complex, faces_complex, closure_stage 0 (Nat.zero_le _), stage])]
    | succ k ih =>
      intro hk
      refine (ih (Nat.le_of_succ_le hk)).tail ?_
      obtain ⟨hσ, hτ, hsub, hcard, hfree, hcl⟩ := forall_stage k hk
      have hf := faces_complex (stage k)
      rw [closure_stage k (Nat.le_of_succ_le hk)] at hf
      have hinj := Finset.image_injective (f := (TriangleModel.pt : Fin 9 → Fin 9 →₀ ℝ))
        TriangleModel.pt_injective
      refine ⟨_, _, hf ▸ mem_image_of_mem _ hσ, hf ▸ mem_image_of_mem _ hτ,
        Finset.image_subset_image hsub, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ TriangleModel.pt_injective,
          Finset.card_image_of_injective _ TriangleModel.pt_injective, hcard]
      · rw [hf]
        rintro _ ⟨s, hs, rfl⟩ h
        exact (hfree s hs ((Finset.image_subset_image_iff TriangleModel.pt_injective).1 h)).imp
          (congrArg _) (congrArg _)
      · rw [faces_complex, hcl, hf, show stage (k + 1) = stage k \
          {(collapses.getD k (∅, ∅)).1, (collapses.getD k (∅, ∅)).2} from rfl, Finset.coe_sdiff,
          image_sdiff hinj]
        simp [image_insert_eq]
  have h := hstep _ le_rfl
  rwa [show TriangleModel.complex house = TriangleModel.complex (stage collapses.length) from
    SimplicialComplex.ext (by rw [faces_complex, faces_complex, closure_stage _ le_rfl,
      stage_last.1])]

variable {q : Fin 4 → E}

/-- The value of a form, from the barycentric coordinates. -/
theorem value_eq (f : Fin 4 → ℤ) (v : Fin 9) : (value f v : ℝ) =
    f 3 * weight v 0 + (6 * f 0 + f 3) * weight v 1 + (6 * f 1 + f 3) * weight v 2 +
      (6 * f 2 + f 3) * weight v 3 := by
  simp [value, weight]
  ring

/-- Forms agree on two combinations of the points that make up one point. -/
theorem sum_value_eq (hq : AffineIndependent ℝ q) {y y' : Fin 9 →₀ ℝ} (hy : ∑ v, y v = 1)
    (hy' : ∑ v, y' v = 1) (h : place q y = place q y') (f : Fin 4 → ℤ) :
    ∑ v, y v * value f v = ∑ v, y' v * value f v := by
  set w : Fin 4 → ℝ := fun m => ∑ v, (y v - y' v) * weight v m
  have hw0 : ∑ m, w m = 0 := by
    simp only [w]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (weight_spec _).2, mul_one, Finset.sum_sub_distrib, hy, hy', sub_self]
  have hwq : ∑ m, w m • q m = 0 := by
    simp only [w, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp_rw [mul_smul, ← Finset.smul_sum]
    have : ∀ z : Fin 9 →₀ ℝ, place q z = ∑ v, z v • point q v := fun z => by
      rw [place, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    rw [this, this] at h
    simp only [point] at h
    simp_rw [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have hw : ∀ m, w m = 0 := fun m =>
    hq.eq_zero_of_sum_eq_zero hw0 hwq m (Finset.mem_univ m)
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc ∑ v, (y v * value f v - y' v * value f v)
      = f 3 * w 0 + (6 * f 0 + f 3) * w 1 + (6 * f 1 + f 3) * w 2 + (6 * f 2 + f 3) * w 3 := by
        simp only [w, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by rw [value_eq]; ring
    _ = 0 := by simp [hw]

/-- The tetrahedra meet in common faces. -/
theorem injOn_place (hq : AffineIndependent ℝ q) :
    InjOn (place q) (TriangleModel.complex tets).space := by
  have hmem : ∀ y ∈ (TriangleModel.complex tets).space,
      ∃ i, (∀ v, 0 ≤ y v) ∧ ∑ v, y v = 1 ∧ ∀ v, v ∉ tet i → y v = 0 := by
    intro y hy
    obtain ⟨h0, h1⟩ := sum_eq_one_of_mem_space_onFinsupp hy
    obtain ⟨s, ⟨-, t, ht, hst⟩, -, -, hs⟩ := (mem_space_onFinsupp _ y).1 hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨i, h0, h1, fun v hv => hs v fun h => hv (hst h)⟩
  have same : ∀ (y y' : Fin 9 →₀ ℝ) (i : Fin 13), ∑ v, y v = 1 → ∑ v, y' v = 1 →
      (∀ v, v ∉ tet i → y v = 0) → (∀ v, v ∉ tet i → y' v = 0) → place q y = place q y' →
        y = y' := by
    intro y y' i h1 h1' hz hz' h
    ext k
    by_cases hk : k ∈ tet i
    · obtain ⟨f, -, -, -, hfk, hf⟩ := forall_facetForm i k hk
      have key := sum_value_eq hq h1 h1' h f.2.2
      have only : ∀ z : Fin 9 →₀ ℝ, (∀ v, v ∉ tet i → z v = 0) →
          ∑ v, z v * value f.2.2 v = z k * value f.2.2 k := fun z hz =>
        Fintype.sum_eq_single k fun v hv => by
          by_cases hvi : v ∈ tet i
          · simp [hf v hvi hv]
          · simp [hz v hvi]
      rw [only y hz, only y' hz'] at key
      exact mul_right_cancel₀ (Int.cast_ne_zero.2 hfk) key
    · rw [hz k hk, hz' k hk]
  have main : ∀ (y y' : Fin 9 →₀ ℝ) (i j : Fin 13), i < j → (∀ v, 0 ≤ y v) → (∀ v, 0 ≤ y' v) →
      ∑ v, y v = 1 → ∑ v, y' v = 1 → (∀ v, v ∉ tet i → y v = 0) →
        (∀ v, v ∉ tet j → y' v = 0) → place q y = place q y' → y = y' := by
    intro y y' i j hij h0 h0' h1 h1' hz hz' h
    obtain ⟨f, -, -, -, hzero, hpos, hneg⟩ := forall_sepForm i j hij
    have key := sum_value_eq hq h1 h1' h f.2.2
    have ha : ∀ v, 0 ≤ y v * value f.2.2 v := fun v => by
      by_cases hvi : v ∈ tet i
      · refine mul_nonneg (h0 v) ?_
        by_cases hvj : v ∈ tet j
        · simp [hzero v hvi hvj]
        · exact_mod_cast (hpos v hvi hvj).le
      · simp [hz v hvi]
    have hb : ∀ v, y' v * value f.2.2 v ≤ 0 := fun v => by
      by_cases hvj : v ∈ tet j
      · refine mul_nonpos_of_nonneg_of_nonpos (h0' v) ?_
        by_cases hvi : v ∈ tet i
        · simp [hzero v hvi hvj]
        · exact_mod_cast (hneg v hvj hvi).le
      · simp [hz' v hvj]
    have hA : ∑ v, y v * value f.2.2 v = 0 := le_antisymm
      (key.le.trans (Finset.sum_nonpos fun v _ => hb v)) (Finset.sum_nonneg fun v _ => ha v)
    have hsupp : ∀ v, v ∉ tet j → y v = 0 := fun v hvj => by
      by_cases hvi : v ∈ tet i
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => ha v).1 hA v (Finset.mem_univ v)
        exact (mul_eq_zero.1 this).resolve_right (Int.cast_ne_zero.2 (hpos v hvi hvj).ne')
      · exact hz v hvi
    exact same y y' j h1 h1' hsupp hz' h
  intro y hy y' hy' h
  obtain ⟨i, h0, h1, hz⟩ := hmem y hy
  obtain ⟨j, h0', h1', hz'⟩ := hmem y' hy'
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact main y y' i j hij h0 h0' h1 h1' hz hz' h
  · exact same y y' i h1 h1' hz hz' h
  · exact (main y' y j i hij h0' h0 h1' h1 hz' hz h.symm).symm

/-- A simplex lies in the cones from one of its points over its facets. -/
theorem mem_convexHull_update {b a : Fin 4 → ℝ} {x : Fin 4 → E} (hb : ∀ j, 0 ≤ b j)
    (hb0 : ∃ j, 0 < b j) {p : E} (hp : ∑ j, b j • (x j - p) = 0) (ha : ∀ j, 0 ≤ a j)
    (ha1 : ∑ j, a j = 1) :
    ∃ j, 0 < b j ∧ ∑ i, a i • x i ∈ convexHull ℝ (range (Function.update x j p)) := by
  classical
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => 0 < b j)
    (fun j => a j / b j) (hb0.imp fun j h => by simpa using h)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  refine ⟨j, hj, ?_⟩
  set l := a j / b j
  have hl : 0 ≤ l := div_nonneg (ha j) (hb j)
  let c := Function.update (fun i => a i - l * b i) j (l * ∑ i, b i)
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    by_cases hij : i = j
    · subst hij
      simpa [c] using mul_nonneg hl (Finset.sum_nonneg fun i _ => hb i)
    · simp only [c, Function.update_of_ne hij, sub_nonneg]
      rcases (hb i).eq_or_lt with h | h
      · simp [← h, ha i]
      · exact (le_div_iff₀ h).1 (hmin i h)
  have hjl : a j - l * b j = 0 := by simp [l, div_mul_cancel₀ _ hj.ne']
  have hsum : ∀ (g : Fin 4 → E) (z : E), ∑ i, c i • Function.update g j z i =
      ∑ i, (a i - l * b i) • g i + (l * ∑ i, b i) • z := fun g z => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun i => (a i - l * b i) • g i) (Finset.mem_univ j)]
    simp only [c, Function.update_self, hjl, zero_smul, zero_add]
    rw [add_comm]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i hi => ?_)
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hc1 : ∑ i, c i = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have : ∑ i ∈ Finset.univ.erase j, c i =
        ∑ i ∈ Finset.univ.erase j, (a i - l * b i) := Finset.sum_congr rfl fun i hi => by
      simp [c, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [this, Finset.sum_erase (f := fun i => a i - l * b i) _ hjl]
    simp [c, Finset.sum_sub_distrib, ← Finset.mul_sum, ha1]
  have hx : ∑ i, a i • x i = ∑ i, c i • Function.update x j p i := by
    rw [hsum]
    have hp' : ∑ i, b i • x i = (∑ i, b i) • p := by
      simpa [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, ← Finset.sum_smul] using hp
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hp']
    abel
  rw [hx]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hc0 i) hc1 fun i _ =>
    subset_convexHull ℝ _ (mem_range_self i)

/-- The thirteen tetrahedra cover the big one. -/
theorem convexHull_subset_covered (q : Fin 4 → E) : ∀ t ∈ covered,
    convexHull ℝ (point q '' (t : Set (Fin 9))) ⊆
      ⋃ u ∈ tets, convexHull ℝ (point q '' (u : Set (Fin 9))) := by
  suffices h : ∀ l : List ((Fin 4 → Fin 9) × Fin 9 × (Fin 4 → ℤ)), l ⊆ insertions →
      ∀ t ∈ l.foldr (fun s S => if ∀ j, 0 < s.2.2 j →
        Finset.univ.image (Function.update s.1 j s.2.1) ∈ S
          then insert (Finset.univ.image s.1) S else S) tets,
        convexHull ℝ (point q '' (t : Set (Fin 9))) ⊆
          ⋃ u ∈ tets, convexHull ℝ (point q '' (u : Set (Fin 9))) from h _ (List.Subset.refl _)
  intro l
  induction l with
  | nil =>
    exact fun _ t ht => subset_biUnion_of_mem
      (u := fun u : Finset (Fin 9) => convexHull ℝ (point q '' (u : Set (Fin 9)))) ht
  | cons s l ih =>
    intro hl t ht
    have ih' := ih fun x hx => hl (List.mem_cons_of_mem _ hx)
    simp only [List.foldr_cons] at ht
    split at ht
    case isFalse => exact ih' t ht
    case isTrue hall =>
      rcases Finset.mem_insert.1 ht with rfl | ht
      swap
      · exact ih' t ht
      intro z hz
      obtain ⟨hb0, hbp, hbs⟩ := forall_insertions s (hl List.mem_cons_self)
      rw [Finset.coe_image, Finset.coe_univ, image_univ, ← range_comp] at hz
      obtain ⟨a, ha, ha1, rfl⟩ : ∃ a : Fin 4 → ℝ, (∀ j, 0 ≤ a j) ∧ ∑ j, a j = 1 ∧
          ∑ j, a j • point q (s.1 j) = z := by
        rw [convexHull_range_eq_exists_affineCombination] at hz
        obtain ⟨t, a, ha, ha1, hz⟩ := hz
        refine ⟨fun j => if j ∈ t then a j else 0, fun j => ?_, by simp [ha1], ?_⟩
        · beta_reduce
          split_ifs with h
          exacts [ha j h, le_rfl]
        · rw [t.affineCombination_eq_linear_combination _ _ ha1] at hz
          simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
          exact hz
      have hp : ∑ j, (s.2.2 j : ℝ) • ((point q ∘ s.1) j - point q s.2.1) = 0 := by
        have hi : ∀ i, ∑ j, (s.2.2 j : ℝ) * ((coord (s.1 j) i : ℝ) - coord s.2.1 i) = 0 :=
          fun i => by exact_mod_cast hbs i
        have hm : ∀ m, ∑ j, (s.2.2 j : ℝ) * (weight (s.1 j) m - weight s.2.1 m) = 0 := by
          intro m
          have h0 := hi 0
          have h1 := hi 1
          have h2 := hi 2
          simp only [Fin.sum_univ_four] at h0 h1 h2 ⊢
          fin_cases m <;> simp [weight] <;> linarith
        simp only [Function.comp_apply, point, ← Finset.sum_sub_distrib, ← sub_smul,
          Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp [← Finset.sum_smul, hm]
      obtain ⟨j, hj, hmem⟩ := mem_convexHull_update (x := point q ∘ s.1) (p := point q s.2.1)
        (b := fun j => (s.2.2 j : ℝ)) (fun j => by exact_mod_cast hb0 j)
        (hbp.imp fun j h => by exact_mod_cast h) hp ha ha1
      refine ih' _ (hall j (by exact_mod_cast hj)) ?_
      rwa [Finset.coe_image, Finset.coe_univ, image_univ, ← range_comp, Function.comp_update]

end Gadget

open Gadget

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- A tetrahedron collapses onto a signed complex containing its bottom, whose other vertices are
off the plane of the bottom. -/
theorem exists_house {q : Fin 4 → E} (hq : AffineIndependent ℝ q) :
    ∃ H : SimplicialComplex ℝ E, H.faces.Finite ∧ IsSignedCore H ∧
      PolyhedronCollapses (convexHull ℝ (range q)) H.space ∧
      ({q 0, q 1, q 2} : Finset E) ∈ H.faces ∧
      ∀ s ∈ H.faces, ∀ x ∈ s, x ∈ ({q 0, q 1, q 2} : Finset E) ∨
        ∃ w : Fin 4 → ℝ, (∀ m, 0 ≤ w m) ∧ ∑ m, w m = 1 ∧ 0 < w 3 ∧ ∑ m, w m • q m = x := by
  obtain ⟨img, himg, hcol⟩ := exists_imageComplex (TriangleModel.complex tets) (place q)
    (injOn_place hq) fun s _ => ⟨(place q).toAffineMap, fun x _ => rfl⟩
  have hsub : (TriangleModel.complex house).faces ⊆ (TriangleModel.complex tets).faces :=
    faces_subset_of_reflTransGen reflTransGen_house
  obtain ⟨hKf, hKs⟩ := himg _ subset_rfl
  obtain ⟨hHf, -⟩ := himg _ hsub
  have hpt : ∀ u : Finset (Fin 9), (u.image TriangleModel.pt).image (place q) = u.image (point q) :=
    fun u => by
      rw [Finset.image_image]
      exact Finset.image_congr fun v _ => place_pt q v
  have hinj : Function.Injective (point q) := fun v w h => by
    rw [← place_pt q v, ← place_pt q w] at h
    have hm : ∀ u, TriangleModel.pt u ∈ (TriangleModel.complex tets).space := fun u => by
      have : ∀ u, ∃ t ∈ tets, u ∈ t := by decide
      refine (TriangleModel.complex tets).subset_space (s := ({u} : Finset _).image
        TriangleModel.pt) ((TriangleModel.image_mem_faces _ _).2 ⟨Finset.singleton_nonempty u,
          (this u).imp fun t ht => ⟨ht.1, Finset.singleton_subset_iff.2 ht.2⟩⟩) (by simp)
    exact TriangleModel.pt_injective (injOn_place hq (hm v) (hm w) h)
  have hface : ∀ s, s ∈ (img (TriangleModel.complex house)).faces ↔
      ∃ u, u.Nonempty ∧ (∃ t ∈ house, u ⊆ t) ∧ u.image (point q) = s := by
    intro s
    rw [hHf, faces_complex, image_image]
    simp [hpt, mem_closure_iff, and_assoc]
  have htri : ∀ a b, {t | t ∈ (img (TriangleModel.complex house)).faces ∧ t.card = 3 ∧
      point q a ∈ t ∧ point q b ∈ t} = ((house.filter fun u => a ∈ u ∧ b ∈ u).image
        fun u => u.image (point q) : Finset (Finset E)) := by
    intro a b
    ext s
    simp only [mem_ofPred_eq, hface, Finset.coe_image, Finset.coe_filter, mem_image]
    constructor
    · rintro ⟨⟨u, -, ⟨t, ht, hut⟩, rfl⟩, hc, ha, hb⟩
      rw [Finset.card_image_of_injective _ hinj] at hc
      obtain rfl := Finset.eq_of_subset_of_card_le hut (by rw [hc, (house_subset t ht).1])
      exact ⟨u, ⟨ht, hinj.mem_finset_image.1 ha, hinj.mem_finset_image.1 hb⟩, rfl⟩
    · rintro ⟨u, ⟨hu, ha, hb⟩, rfl⟩
      exact ⟨⟨u, ⟨a, ha⟩, ⟨u, hu, subset_rfl⟩, rfl⟩,
        by rw [Finset.card_image_of_injective _ hinj, (house_subset u hu).1],
        Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩
  have hord : ∀ v : Fin 3 → E, (img (TriangleModel.complex house)).IsOrderedFace v ↔
      ∃ a, Function.Injective a ∧ Finset.univ.image a ∈ house ∧ v = point q ∘ a := by
    intro v
    constructor
    · rintro ⟨hv, hmem⟩
      obtain ⟨u, -, ⟨t, ht, hut⟩, he⟩ := (hface _).1 hmem
      choose a ha ha' using fun i => Finset.mem_image.1
        (he.symm ▸ Finset.mem_image_of_mem v (Finset.mem_univ i) : v i ∈ u.image (point q))
      have hai : Function.Injective a := fun i j h => hv (by rw [← ha' i, ← ha' j, h])
      refine ⟨a, hai, ?_, funext fun i => (ha' i).symm⟩
      rwa [Finset.eq_of_subset_of_card_le (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact hut (ha i)) (by rw [(house_subset t ht).1, Finset.card_image_of_injective _ hai,
          Finset.card_univ, Fintype.card_fin] : t.card ≤ (Finset.univ.image a).card)]
    · rintro ⟨a, ha, hmem, rfl⟩
      refine ⟨hinj.comp ha, (hface _).2 ⟨_, Finset.univ_nonempty.image a, ⟨_, hmem, subset_rfl⟩,
        Finset.image_image⟩⟩
  classical
  let back : E → Fin 9 := Function.invFun (point q)
  have hback : ∀ a : Fin 3 → Fin 9, back ∘ point q ∘ a = a := fun a =>
    funext fun i => Function.leftInverse_invFun hinj (a i)
  refine ⟨img (TriangleModel.complex house), ?_, ⟨fun s hs => ?_, fun s hs => ?_,
    fun x y hxy hmem => ?_, ⟨{
      toFun := fun v => if (img (TriangleModel.complex house)).IsOrderedFace v
        then sign (back ∘ v) else 0
      toFun_eq_zero := fun v h => if_neg h
      toFun_eq_one_or := fun v h => ?_
      toFun_comp_perm := fun v π => ?_
      opposite := fun a b x y hab hns ha hb => ?_ }⟩⟩, ?_, ?_, fun s hs x hx => ?_⟩
  · rw [hHf]
    exact (TriangleModel.finite_faces house).image _
  · obtain ⟨u, -, ⟨t, ht, hut⟩, rfl⟩ := (hface s).1 hs
    exact Finset.card_image_le.trans ((Finset.card_le_card hut).trans (house_subset t ht).1.le)
  · obtain ⟨u, -, ⟨t, ht, hut⟩, rfl⟩ := (hface s).1 hs
    exact ⟨t.image (point q), (hface _).2 ⟨t, Finset.card_pos.1 (by
      rw [(house_subset t ht).1]; norm_num), ⟨t, ht, subset_rfl⟩, rfl⟩,
      by rw [Finset.card_image_of_injective _ hinj, (house_subset t ht).1],
      Finset.image_subset_image hut⟩
  · obtain ⟨u, -, ⟨t, ht, hut⟩, he⟩ := (hface _).1 hmem
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1
      (he.symm ▸ Finset.mem_insert_self x {y} : x ∈ u.image (point q))
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1
      (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y) : y ∈ u.image (point q))
    rw [htri, ncard_coe_finset, Finset.card_image_of_injective _ (Finset.image_injective hinj)]
    exact two_le_house t ht a (hut ha) b (hut hb) fun h => hxy (congrArg _ h)
  · obtain ⟨a, ha, hmem, rfl⟩ := (hord v).1 h
    rw [if_pos h, hback]
    exact sign_eq_one_or a ha hmem
  · have hperm : ∀ π : Equiv.Perm (Fin 3), ∀ a, sign (a ∘ π) = (Equiv.Perm.sign π : ℤ) * sign a :=
      fun π => by
        induction π using Equiv.Perm.swap_induction_on' with
        | one => simp
        | mul_swap π i j hij ih =>
          intro a
          have hs : ∀ (i j : Fin 3), i ≠ j → ∀ a, sign (a ∘ Equiv.swap i j) = -sign a := by
            intro i j hij a
            have e02 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) =
                Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
            have h02 : sign (a ∘ Equiv.swap 0 2) = -sign a := by
              rw [e02, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc,
                ← Function.comp_assoc, (sign_swap _).1, (sign_swap _).2, (sign_swap _).1]
              ring
            fin_cases i <;> fin_cases j <;> first
              | exact absurd rfl hij
              | exact (sign_swap a).1
              | exact (sign_swap a).2
              | exact h02
          rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hs i j hij, ih, map_mul,
            Equiv.Perm.sign_swap hij]
          simp
    by_cases h : (img (TriangleModel.complex house)).IsOrderedFace v
    · rw [if_pos h, if_pos (by
        refine ⟨h.1.comp π.injective, ?_⟩
        rw [← Finset.image_image, Finset.image_univ_equiv]
        exact h.2), ← Function.comp_assoc]
      exact hperm π _
    · rw [if_neg h, if_neg (fun h' => h ⟨(Function.Injective.of_comp_iff' v π.bijective).1 h'.1, by
        have := h'.2
        rwa [← Finset.image_image, Finset.image_univ_equiv] at this⟩), mul_zero]
  · obtain ⟨f, hf, hfm, hfe⟩ := (hord _).1 ha
    obtain ⟨g, hg, hgm, hge⟩ := (hord _).1 hb
    rw [if_pos ha, if_pos hb, hfe, hge, hback, hback]
    have e0 := congrFun hfe 0
    have e1 := congrFun hfe 1
    have e2 := congrFun hfe 2
    have d0 := congrFun hge 0
    have d1 := congrFun hge 1
    have d2 := congrFun hge 2
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2 d0 d1 d2
    have h1 : g 1 = f 1 := hinj (d1.symm.trans e1)
    have h2 : g 2 = f 2 := hinj (d2.symm.trans e2)
    have h0 : f 0 ≠ g 0 := fun h => hab (by rw [e0, d0, h])
    have hfv : f = ![f 0, f 1, f 2] := by ext i; fin_cases i <;> rfl
    have hgv : g = ![g 0, f 1, f 2] := by ext i; fin_cases i <;> simp [h1, h2]
    rw [hfv, hgv]
    have hne : ∀ i j : Fin 3, i ≠ j → f i ≠ f j := fun i j h h' => h (hf h')
    have hgne : ∀ i j : Fin 3, i ≠ j → g i ≠ g j := fun i j h h' => h (hg h')
    refine sign_opposite _ hfm _ hgm ?_ (f 1) (Finset.mem_image_of_mem f (Finset.mem_univ 1))
      (f 2) (Finset.mem_image_of_mem f (Finset.mem_univ 2)) (hne 1 2 (by decide))
      (h1 ▸ Finset.mem_image_of_mem g (Finset.mem_univ 1))
      (h2 ▸ Finset.mem_image_of_mem g (Finset.mem_univ 2)) ?_
      (f 0) (Finset.mem_image_of_mem f (Finset.mem_univ 0)) (hne 0 1 (by decide))
      (hne 0 2 (by decide)) (g 0) (Finset.mem_image_of_mem g (Finset.mem_univ 0))
      (h1 ▸ hgne 0 1 (by decide)) (h2 ▸ hgne 0 2 (by decide))
    · intro he
      have : f 0 ∈ Finset.univ.image g := he ▸ Finset.mem_image_of_mem f (Finset.mem_univ 0)
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
      fin_cases i
      · exact h0 hi.symm
      · exact hne 0 1 (by decide) (hi.symm.trans h1)
      · exact hne 0 2 (by decide) (hi.symm.trans h2)
    · by_contra hcon
      refine hns ⟨fun h => hne 1 2 (by decide) (hinj (e1.symm.trans (h.trans e2))), ?_⟩
      rw [e1, e2, htri, encard_coe_eq_coe_finsetCard,
        Finset.card_image_of_injective _ (Finset.image_injective hinj)]
      exact Nat.ofNat_le_cast.2 (by omega)
  · obtain ⟨h0, h1, h2, h3⟩ := point_corner q
    have hcorner : range q = point q '' ((({0, 1, 2, 3} : Finset (Fin 9))) : Set (Fin 9)) := by
      ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton, h0, h1,
        h2, h3, mem_insert_iff, mem_singleton_iff, mem_range, Fin.exists_fin_succ]
      simp [eq_comm]
    have hspace : (img (TriangleModel.complex tets)).space = convexHull ℝ (range q) := by
      refine subset_antisymm (fun x hx => ?_) fun x hx => ?_
      · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
        rw [hKf, faces_complex, image_image] at hs
        obtain ⟨u, -, rfl⟩ := hs
        refine convexHull_min ?_ (convex_convexHull ℝ _) hxs
        beta_reduce
        rw [hpt, Finset.coe_image]
        rintro _ ⟨v, -, rfl⟩
        exact (convex_convexHull ℝ _).sum_mem (fun m _ => (weight_spec v).1 m) (weight_spec v).2
          fun m _ => subset_convexHull ℝ _ (mem_range_self m)
      · rw [hcorner] at hx
        obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 (convexHull_subset_covered q _ corners_mem_covered hx)
        refine mem_space_iff.2 ⟨u.image (point q), ?_, by rwa [Finset.coe_image]⟩
        rw [hKf, faces_complex, image_image]
        have hne : ∀ u ∈ tets, u.Nonempty := by decide +kernel
        exact ⟨u, mem_closure_iff.2 ⟨hne u hu, u, hu, subset_rfl⟩, hpt u⟩
    exact hspace ▸ ⟨_, _, hKf ▸ (TriangleModel.finite_faces tets).image _, rfl, rfl,
      hcol _ _ subset_rfl reflTransGen_house⟩
  · refine (hface _).2 ⟨{0, 1, 2}, by simp, ⟨_, bottom_mem_house.1, subset_rfl⟩, ?_⟩
    simp [Finset.image_insert, (point_corner q).1, (point_corner q).2.1, (point_corner q).2.2.1]
  · obtain ⟨u, -, -, rfl⟩ := (hface s).1 hs
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    rcases bottom_mem_house.2.1 v with h | h
    · left
      obtain ⟨h0, h1, h2, -⟩ := point_corner q
      rcases h with rfl | rfl | rfl <;> simp [h0, h1, h2]
    · exact Or.inr ⟨weight v, (weight_spec v).1, (weight_spec v).2,
        div_pos (by exact_mod_cast h) (by norm_num), rfl⟩

end HandleCalculus.Shadow
