import Canon.Published.PiecewiseLinear.LocalDegree
import Canon.Published.PiecewiseLinear.LocalDegree.Witnesses.Facets

/-!
# Tests for the local degree of a simplicial chain

* Values: the local degree of a single simplex at an inner point is the coefficient with the sign of
  the orientation, and at a point outside it is zero; a folded segment covers the points behind the
  fold zero times.
* Properties: the local degree is additive in the chain, it depends on the basis through the
  orientation only, and it vanishes on boundaries.
-/

namespace Published.PiecewiseLinear.LocalDegreeSanity

open AbstractSimplicialComplex

variable {V E : Type*} [LinearOrder V] {K : AbstractSimplicialComplex V} {n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Module.Basis (Fin n) ℝ E) (x : V → E) (p : E)

/-- The local degree of the empty chain is zero. -/
theorem localDegree_zero : localDegree b x (0 : K.Simplex n →₀ ℤ) p = 0 := by
  simp [localDegree]

/-- The local degree is additive in the chain. -/
theorem localDegree_add (c d : K.Simplex n →₀ ℤ) :
    localDegree b x (c + d) p = localDegree b x c p + localDegree b x d p := by
  classical
  refine Finsupp.sum_add_index' (fun s => ?_) fun s k m => ?_
  · simp
  · simp only [Set.indicator_apply, add_mul]
    split_ifs <;> simp

/-- The local degree of a multiple of one simplex, in terms of the sign of the simplex. -/
theorem localDegree_single (s : K.Simplex n) (m : ℤ) :
    localDegree b x (Finsupp.single s m) p =
      m * (interior (convexHull ℝ (Set.range (x ∘ s.vertex)))).indicator (fun _ =>
        (SignType.sign (b.det fun i => x (s.vertex i.succ) - x (s.vertex 0)) : ℤ)) p := by
  classical
  rw [localDegree, Finsupp.sum_single_index (by simp)]
  simp only [Set.indicator_apply, mul_ite, mul_zero]

section Values

variable (s : K.Simplex n) (m : ℤ) (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ)

variable {b x s σ} in
/-- The determinant of a simplex whose vertices are the origin and the permuted vectors of the
basis. -/
theorem det_perm (h₀ : x (s.vertex 0) = 0) (h : ∀ i, x (s.vertex i.succ) = b (σ i)) :
    b.det (fun i => x (s.vertex i.succ) - x (s.vertex 0)) = (Equiv.Perm.sign σ : ℤ) := by
  have := b.det.map_perm b σ
  simp only [h₀, h, sub_zero]
  rw [b.det_self] at this
  simpa [Units.smul_def, Function.comp_def] using this

variable {b x s σ} in
/-- The inner points of this simplex. -/
theorem mem_interior_perm (h₀ : x (s.vertex 0) = 0) (h : ∀ i, x (s.vertex i.succ) = b (σ i)) :
    ∑ i, t i • b (σ i) ∈ interior (convexHull ℝ (Set.range (x ∘ s.vertex))) ↔
      (∀ i, 0 < t i) ∧ ∑ i, t i < 1 := by
  have hdet : b.det (fun i => (x ∘ s.vertex) i.succ - (x ∘ s.vertex) 0) ≠ 0 := by
    rw [show b.det (fun i => (x ∘ s.vertex) i.succ - (x ∘ s.vertex) 0) = _ from det_perm h₀ h]
    exact_mod_cast (Equiv.Perm.sign σ).ne_zero
  have key := mem_interior_convexHull_iff b (x ∘ s.vertex) hdet
    (Fin.cons (1 - ∑ i, t i) t) (by simp [Fin.sum_univ_succ])
  simp only [Fin.sum_univ_succ, Function.comp_apply, Fin.cons_zero, h₀, smul_zero, zero_add,
    Fin.cons_succ, h] at key
  rw [key, Fin.forall_fin_succ]
  simp [and_comm]

/-- A simplex whose vertices are placed at the origin and at the vectors of the basis, in the order
given by a permutation, covers its inner points with the sign of the permutation. -/
theorem localDegree_single_perm (h₀ : x (s.vertex 0) = 0) (h : ∀ i, x (s.vertex i.succ) = b (σ i))
    (ht : ∀ i, 0 < t i) (ht' : ∑ i, t i < 1) :
    localDegree b x (Finsupp.single s m) (∑ i, t i • b (σ i)) = m * Equiv.Perm.sign σ := by
  rw [localDegree_single, Set.indicator_of_mem ((mem_interior_perm t h₀ h).2 ⟨ht, ht'⟩),
    det_perm h₀ h]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

/-- The same simplex does not cover a point with a negative coordinate, nor a point whose
coordinates add up to more than one. -/
theorem localDegree_single_perm_outside (h₀ : x (s.vertex 0) = 0)
    (h : ∀ i, x (s.vertex i.succ) = b (σ i)) (ht : (∃ i, t i < 0) ∨ 1 < ∑ i, t i) :
    localDegree b x (Finsupp.single s m) (∑ i, t i • b (σ i)) = 0 := by
  rw [localDegree_single, Set.indicator_of_notMem, mul_zero]
  rw [mem_interior_perm t h₀ h]
  rintro ⟨h1, h2⟩
  rcases ht with ⟨i, hi⟩ | ht
  · exact lt_asymm hi (h1 i)
  · exact lt_asymm ht h2

end Values

section Line

/-- The local degree of an edge on the real line. -/
theorem localDegree_edge (s : K.Simplex 1) (x : V → ℝ) (p : ℝ) :
    localDegree (Module.Basis.singleton (Fin 1) ℝ) x (Finsupp.single s 1) p =
      (Set.Ioo (min (x (s.vertex 0)) (x (s.vertex 1)))
        (max (x (s.vertex 0)) (x (s.vertex 1)))).indicator
          (fun _ => (SignType.sign (x (s.vertex 1) - x (s.vertex 0)) : ℤ)) p := by
  have hr : Set.range (x ∘ s.vertex) = {x (s.vertex 0), x (s.vertex 1)} := by
    ext r
    simp [Fin.exists_fin_two, eq_comm]
  have hdet : ((Module.Basis.singleton (Fin 1) ℝ).det fun i =>
      x (s.vertex i.succ) - x (s.vertex 0)) = x (s.vertex 1) - x (s.vertex 0) := by
    simp [Module.Basis.det_apply, Module.Basis.toMatrix]
  rw [localDegree_single, one_mul, hr, convexHull_pair, segment_eq_uIcc, Set.uIcc, interior_Icc,
    hdet]

/-- The edge `⟨0, 1⟩` placed on the real line in the positive direction covers its inner points
once. -/
theorem localDegree_edge_pos (s : (⊤ : AbstractSimplicialComplex (Fin 2)).Simplex 1)
    (x : Fin 2 → ℝ) (p : ℝ) (h : x 0 < p) (h' : p < x 1) :
    localDegree (Module.Basis.singleton (Fin 1) ℝ) x (Finsupp.single s 1) p = 1 := by
  have hs := s.vertex.strictMono Fin.zero_lt_one
  have h0 : s.vertex 0 = 0 := by omega
  have h1 : s.vertex 1 = 1 := by omega
  have hp : p ∈ Set.Ioo (min (x 0) (x 1)) (max (x 0) (x 1)) :=
    ⟨min_lt_of_left_lt h, lt_max_of_lt_right h'⟩
  rw [localDegree_edge, h0, h1, Set.indicator_of_mem hp, sign_pos (sub_pos.2 (h.trans h')),
    SignType.coe_one]

/-- The edge `⟨0, 1⟩` placed on the real line in the negative direction covers its inner points with
the sign `-1`. -/
theorem localDegree_edge_neg (s : (⊤ : AbstractSimplicialComplex (Fin 2)).Simplex 1)
    (x : Fin 2 → ℝ) (p : ℝ) (h : x 1 < p) (h' : p < x 0) :
    localDegree (Module.Basis.singleton (Fin 1) ℝ) x (Finsupp.single s 1) p = -1 := by
  have hs := s.vertex.strictMono Fin.zero_lt_one
  have h0 : s.vertex 0 = 0 := by omega
  have h1 : s.vertex 1 = 1 := by omega
  have hp : p ∈ Set.Ioo (min (x 0) (x 1)) (max (x 0) (x 1)) :=
    ⟨min_lt_of_right_lt h, lt_max_of_lt_left h'⟩
  rw [localDegree_edge, h0, h1, Set.indicator_of_mem hp, sign_neg (sub_neg.2 (h.trans h')),
    SignType.coe_neg_one]

/-- The edge of the full simplex on the points `0, 1, 2` with the vertices `u < v`. -/
def edge (u v : Fin 3) (h : u < v) : (⊤ : AbstractSimplicialComplex (Fin 3)).Simplex 1 where
  vertices := {u, v}
  mem := Finset.insert_nonempty _ _
  card_eq := Finset.card_pair h.ne

/-- The vertices of this edge in increasing order. -/
theorem vertex_edge {u v : Fin 3} (h : u < v) (i : Fin 2) : (edge u v h).vertex i = ![u, v] i := by
  refine Finset.orderEmbOfFin_eq_of_strictMono (edge u v h).card_eq (fun i => ?_) ?_ i
  · fin_cases i <;> simp [edge]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- The path `⟨0, 1⟩ + ⟨1, 2⟩`. -/
noncomputable def path : (⊤ : AbstractSimplicialComplex (Fin 3)).Simplex 1 →₀ ℤ :=
  Finsupp.single (edge 0 1 (by decide)) 1 + Finsupp.single (edge 1 2 (by decide)) 1

/-- The local degree of the path on the real line. -/
theorem localDegree_path (x : Fin 3 → ℝ) (p : ℝ) :
    localDegree (Module.Basis.singleton (Fin 1) ℝ) x path p =
      (Set.Ioo (min (x 0) (x 1)) (max (x 0) (x 1))).indicator
        (fun _ => (SignType.sign (x 1 - x 0) : ℤ)) p +
      (Set.Ioo (min (x 1) (x 2)) (max (x 1) (x 2))).indicator
        (fun _ => (SignType.sign (x 2 - x 1) : ℤ)) p := by
  rw [path, localDegree_add, localDegree_edge, localDegree_edge]
  simp [vertex_edge]

/-- A folded segment: the vertices `0, 1, 2` of the path are placed at the numbers `0, 2, 1`. The
point `1 / 2` before the fold is covered once. -/
theorem localDegree_fold_before :
    localDegree (Module.Basis.singleton (Fin 1) ℝ) ![0, 2, 1] path (1 / 2) = 1 := by
  have h : (![0, 2, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  rw [localDegree_path, h]
  norm_num [Set.indicator_apply]

/-- On the same segment the point `3 / 2` lies on two edges, which have opposite signs. -/
theorem localDegree_fold_behind :
    localDegree (Module.Basis.singleton (Fin 1) ℝ) ![0, 2, 1] path (3 / 2) = 0 := by
  have h : (![0, 2, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  rw [localDegree_path, h]
  norm_num [Set.indicator_apply]

end Line

section Properties

/-- A change of the basis multiplies the local degree by the sign of its determinant, so that only
the orientation matters. -/
theorem localDegree_basis (b' : Module.Basis (Fin n) ℝ E) (c : K.Simplex n →₀ ℤ) :
    localDegree b' x c p = SignType.sign (b'.det b) * localDegree b x c p := by
  classical
  have hdet : ∀ v, b'.det v = b'.det b * b.det v := fun v => by
    conv_lhs => rw [b'.det.eq_smul_basis_det b]
    rfl
  rw [localDegree, localDegree, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun s _ => ?_
  rw [hdet fun i => x (s.vertex i.succ) - x (s.vertex 0)]
  simp only [Set.indicator_apply, mul_ite, mul_zero, sign_mul, SignType.coe_mul]
  split_ifs <;> ring

/-- The local degree of a boundary vanishes at every point that lies on the image of no simplex of
dimension less than `n`. -/
theorem localDegree_boundary (d : K.Simplex (n + 1) →₀ ℤ)
    (hp : ∀ f ∈ K, f.card ≤ n → p ∉ convexHull ℝ (x '' f)) :
    localDegree b x (simplicialBoundaryMap K ℤ n d) p = 0 := by
  let L : (K.Simplex n →₀ ℤ) →+ ℤ :=
    { toFun := fun c => localDegree b x c p
      map_zero' := localDegree_zero b x p
      map_add' := localDegree_add b x p }
  change L _ = 0
  rw [simplicialBoundaryMap, Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [map_zsmul, map_sum]
  refine smul_eq_zero_of_right _ ?_
  have key := sum_sign_facet_eq_zero b (x ∘ s.vertex) p fun i j hij => ?_
  · rw [← key]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hv : ∀ i, (s.deleteVertex m).vertex i = s.vertex (m.succAbove i) := fun i =>
      Finset.orderEmbOfFin_erase s.vertices s.card_eq m _ i
    have hL : L (Finsupp.single (s.deleteVertex m) 1) = _ := localDegree_single b x p _ 1
    rw [hL, one_mul, smul_eq_mul]
    simp only [hv, Function.comp_def]
  · set f := ({i, j}ᶜ : Finset (Fin (n + 2))).map s.vertex.toEmbedding with hf
    have hxf : (x ∘ s.vertex) '' ({i, j}ᶜ : Set (Fin (n + 2))) = x '' f := by
      rw [hf, Finset.coe_map, ← Set.image_comp, Finset.coe_compl, Finset.coe_pair]
      rfl
    rw [hxf]
    rcases f.eq_empty_or_nonempty with h | h
    · simp [h]
    · refine hp f ((K.isRelLowerSet_faces s.mem).2 (fun v hv => ?_) h) ?_
      · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hv
        exact s.vertex_mem k
      · rw [hf, Finset.card_map, Finset.card_compl, Finset.card_pair hij]
        simp

end Properties

end Published.PiecewiseLinear.LocalDegreeSanity
