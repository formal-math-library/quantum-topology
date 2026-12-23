import Canon.Published3.Topology.KuhnTriangulation
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Order.Extension.Linear

/-!
# Tests for the Kuhn triangulation

* The simplices are the decreasing sequences `v⁰ > ⋯ > vᵐ` with `|v⁰ - vᵐ|_∞ ≤ 1`. In the plane the
  diagonal of the unit square is an edge, the antidiagonal and the segment from `(0, 0)` to
  `(2, 0)` are not.
* The vertices of the simplex of a permutation form an `n`-simplex of the triangulation, and every
  `n`-simplex of the unit cube comes from exactly one permutation.
* The simplices of the permutations are the convex hulls of their vertices, and cover the cube. A
  point of the cube with distinct coordinates lies in exactly one of them.
* The affine map of a permutation is injective, with the simplex of the permutation as its image.
-/

namespace Published3.KuhnTriangulation.Sanity

open Published3

variable {ι : Type*} {n : ℕ}

/-! ### The triangulation of the lattice -/

/-- The simplices are the sequences `v⁰ > ⋯ > vᵐ` of lattice points with `|v⁰ - vᵐ|_∞ ≤ 1`. -/
theorem mem_faces_iff [DecidableEq (ι → ℤ)] {s : Finset (ι → ℤ)} :
    s ∈ (kuhnTriangulation ι).faces ↔ ∃ (m : ℕ) (v : Fin (m + 1) → ι → ℤ),
      StrictAnti v ∧ (∀ i, |v 0 i - v (Fin.last m) i| ≤ 1) ∧ Finset.univ.image v = s := by
  constructor
  · rintro ⟨h₀, h⟩
    obtain ⟨m, hm⟩ : ∃ m, s.card = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by simpa using h₀.ne_empty)
    let t : Finset (LinearExtension (ι → ℤ)) := s
    have ht : t.card = m + 1 := hm
    have hmem : ∀ j, (t.orderEmbOfFin ht j : ι → ℤ) ∈ s := fun j ↦ Finset.orderEmbOfFin_mem t ht j
    refine ⟨m, fun j ↦ (t.orderEmbOfFin ht j.rev : ι → ℤ), ?_, (h _ (hmem _) _ (hmem _)).2, ?_⟩
    · intro a b hab
      have hlt : t.orderEmbOfFin ht b.rev < t.orderEmbOfFin ht a.rev :=
        (t.orderEmbOfFin ht).strictMono (Fin.rev_lt_rev.2 hab)
      have hne : (t.orderEmbOfFin ht b.rev : ι → ℤ) ≠ t.orderEmbOfFin ht a.rev := hlt.ne
      refine lt_of_le_of_ne ?_ hne
      refine (h _ (hmem _) _ (hmem _)).1.resolve_right fun h ↦ ?_
      exact absurd (toLinearExtension.monotone h) (not_le_of_gt hlt)
    · refine Finset.Subset.antisymm (Finset.image_subset_iff.2 fun j _ ↦ hmem _) fun w hw ↦ ?_
      have : w ∈ Set.range (t.orderEmbOfFin ht) := by
        rw [Finset.range_orderEmbOfFin]; exact hw
      obtain ⟨j, hj⟩ := this
      exact Finset.mem_image.2 ⟨j.rev, Finset.mem_univ _, by rw [Fin.rev_rev]; exact hj⟩
  · rintro ⟨m, v, hv, h, rfl⟩
    refine ⟨Finset.univ_nonempty.image v, fun x hx y hy ↦ ?_⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨(le_total b a).imp (fun h ↦ hv.antitone h) fun h ↦ hv.antitone h, fun i ↦ ?_⟩
    have h₀ : ∀ a, v a i ≤ v 0 i := fun a ↦ hv.antitone (Fin.zero_le a) i
    have h₁ : ∀ a, v (Fin.last m) i ≤ v a i := fun a ↦ hv.antitone (Fin.le_last a) i
    have := abs_le.1 (h i)
    have := h₀ a; have := h₀ b; have := h₁ a; have := h₁ b
    rw [abs_le]; omega

/-- The diagonal of the unit square is an edge. -/
theorem diagonal_mem : {![0, 0], ![1, 1]} ∈ (kuhnTriangulation (Fin 2)).faces :=
  ⟨by simp, by simp [Pi.le_def, Fin.forall_fin_two]⟩

/-- The antidiagonal of the unit square is no edge. -/
theorem antidiagonal_notMem : {![1, 0], ![0, 1]} ∉ (kuhnTriangulation (Fin 2)).faces := by
  rintro ⟨-, h⟩
  have := (h ![1, 0] (by simp) ![0, 1] (by simp)).1
  simp [Pi.le_def, Fin.forall_fin_two] at this

/-- The segment from `(0, 0)` to `(2, 0)` is no edge. -/
theorem long_notMem : {![0, 0], ![2, 0]} ∉ (kuhnTriangulation (Fin 2)).faces := by
  rintro ⟨-, h⟩
  have := (h ![0, 0] (by simp) ![2, 0] (by simp)).2 0
  simp at this

/-! ### The triangulation of a box -/

/-- The simplices of the box are the nonempty chains of its lattice points that lie in one unit
cube. -/
theorem mem_kuhnBox_iff {N : ℕ} {s : Finset (ι → Fin (N + 1))} :
    s ∈ (kuhnBox ι N).faces ↔ s.Nonempty ∧ (∀ v ∈ s, ∀ w ∈ s, v ≤ w ∨ w ≤ v) ∧
      ∃ c : ι → ℕ, ∀ v ∈ s, ∀ i, c i ≤ v i ∧ (v i : ℕ) ≤ c i + 1 := by
  have hf : ∀ v : ι → Fin (N + 1), (Fin.valEmbedding.trans Nat.castEmbedding).arrowCongrRight v =
      fun i ↦ ((v i : ℕ) : ℤ) := fun v ↦ rfl
  have hle : ∀ v w : ι → Fin (N + 1), (fun i ↦ ((v i : ℕ) : ℤ)) ≤ (fun i ↦ ((w i : ℕ) : ℤ)) ↔
      v ≤ w := fun v w ↦ by simp [Pi.le_def]
  change (s.map _).Nonempty ∧ _ ↔ _
  rw [Finset.map_nonempty]
  simp only [Finset.forall_mem_map, hf, hle]
  refine and_congr_right fun hs ↦ ⟨fun h ↦ ⟨fun v hv w hw ↦ (h v hv w hw).1, ?_⟩, ?_⟩
  · have hfin : ∀ i, ∃ v ∈ s, ∀ w ∈ s, v i ≤ w i := fun i ↦ s.exists_min_image (· i) hs
    choose c hc hc' using hfin
    refine ⟨fun i ↦ c i i, fun v hv i ↦ ⟨Fin.le_def.1 (hc' i v hv), ?_⟩⟩
    have := abs_le.1 ((h v hv _ (hc i)).2 i)
    change (v i : ℕ) ≤ (c i i : ℕ) + 1
    omega
  · rintro ⟨h, c, hc⟩ v hv w hw
    refine ⟨h v hv w hw, fun i ↦ ?_⟩
    have := hc v hv i; have := hc w hw i
    rw [abs_le]
    omega

/-- In the box `[0, 2]` the points `0` and `2` span no simplex. -/
theorem kuhnBox_long : {![0], ![2]} ∉ (kuhnBox (Fin 1) 2).faces := by
  rw [mem_kuhnBox_iff]
  rintro ⟨-, -, c, hc⟩
  have h₀ := (hc ![0] (by simp) 0).1
  have h₁ := (hc ![2] (by simp) 0).2
  simp at h₀ h₁
  omega

/-! ### The simplices of the unit cube -/

/-- For the permutation `0 ↦ 1 ↦ 2 ↦ 0` the first coordinate to be raised is the number `1`. -/
theorem kuhnVertex_finRotate : kuhnVertex (finRotate 3) 1 = ![0, 1, 0] := by
  decide

theorem strictMono_kuhnVertex (π : Equiv.Perm (Fin n)) : StrictMono (kuhnVertex π) := by
  intro a b hab
  refine lt_of_le_of_ne (fun i ↦ ?_) fun h ↦ ?_
  · unfold kuhnVertex
    split_ifs with h₁ h₂
    · rfl
    · exact absurd (h₁.trans hab) h₂
    · exact zero_le_one
    · rfl
  · have := congrFun h (π (a.castLT (by have := b.is_le; omega)))
    simp [kuhnVertex, hab] at this

/-- The vertices of the simplex of a permutation form a simplex of the triangulation. -/
theorem image_kuhnVertex_mem (π : Equiv.Perm (Fin n)) :
    Finset.univ.image (kuhnVertex π) ∈ (kuhnTriangulation (Fin n)).faces := by
  refine mem_faces_iff.2 ⟨n, fun j ↦ kuhnVertex π j.rev, fun a b hab ↦
    strictMono_kuhnVertex π (Fin.rev_lt_rev.2 hab), fun i ↦ ?_, ?_⟩
  · simp [kuhnVertex]
  · ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨_, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j.rev, by simpa using hj⟩⟩

/-- The vertex number `j` has `j` coordinates equal to `1`. -/
theorem sum_kuhnVertex (π : Equiv.Perm (Fin n)) (j : Fin (n + 1)) : ∑ i, kuhnVertex π j i = j := by
  unfold kuhnVertex
  rw [Equiv.sum_comp π.symm fun k : Fin n ↦ if k.castSucc < j then (1 : ℤ) else 0,
    Finset.sum_boole]
  simp only [Fin.lt_def, Fin.val_castSucc]
  rw [Fin.card_filter_val_lt, min_eq_right j.is_le]

/-- Different permutations have different simplices. -/
theorem image_kuhnVertex_injective :
    Function.Injective fun π : Equiv.Perm (Fin n) ↦ Finset.univ.image (kuhnVertex π) := by
  intro π σ h
  have hv : kuhnVertex π = kuhnVertex σ := by
    funext j
    have hj : kuhnVertex π j ∈ Finset.univ.image (kuhnVertex σ) := by
      rw [← show Finset.univ.image (kuhnVertex π) = Finset.univ.image (kuhnVertex σ) from h]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hj
    have := congrArg (fun v ↦ ∑ i, v i) hk
    simp only [sum_kuhnVertex, Nat.cast_inj, Fin.val_inj] at this
    rw [← hk, this]
  refine Equiv.symm_bijective.injective (Equiv.ext fun i ↦ ?_)
  have hlt : ∀ j : Fin (n + 1), (π.symm i).castSucc < j ↔ (σ.symm i).castSucc < j := fun j ↦ by
    have := congrFun (congrFun hv j) i
    unfold kuhnVertex at this
    constructor <;> intro h' <;> by_contra h'' <;> simp [h', h''] at this
  exact Fin.castSucc_injective n (eq_of_forall_gt_iff hlt)

/-- The unit cube breaks into one `n`-simplex for every permutation: every set of `n + 1` of its
corners that is a simplex of the triangulation consists of the vertices of exactly one
permutation. -/
theorem existsUnique_perm {s : Finset (Fin n → ℤ)} (hs : s ∈ (kuhnTriangulation (Fin n)).faces)
    (hc : s.card = n + 1) (h : ∀ v ∈ s, ∀ i, v i = 0 ∨ v i = 1) :
    ∃! π : Equiv.Perm (Fin n), Finset.univ.image (kuhnVertex π) = s := by
  obtain ⟨m, v, hv, -, rfl⟩ := mem_faces_iff.1 hs
  rw [Finset.card_image_of_injective _ hv.injective, Finset.card_fin] at hc
  obtain rfl : m = n := by omega
  have hw : ∀ {a b : Fin (m + 1)}, a ≤ b → ∀ i, v a.rev i ≤ v b.rev i := fun hab i ↦
    hv.antitone (Fin.rev_le_rev.2 hab) i
  have h01 : ∀ a i, v a i = 0 ∨ v a i = 1 := fun a ↦
    h _ (Finset.mem_image_of_mem v (Finset.mem_univ a))
  have hex : ∀ j : Fin m, ∃ i, v j.castSucc.rev i = 0 ∧ v j.succ.rev i = 1 := by
    intro j
    have hne : v j.castSucc.rev ≠ v j.succ.rev := fun he ↦
      (Fin.castSucc_lt_succ (i := j)).ne (Fin.rev_injective (hv.injective he))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have := hw (Fin.castSucc_lt_succ (i := j)).le i
    have := h01 j.castSucc.rev i; have := h01 j.succ.rev i
    exact ⟨i, by omega, by omega⟩
  choose p hp₀ hp₁ using hex
  have hp : Function.Injective p := by
    have : ∀ a b, a < b → p a ≠ p b := fun a b hab he ↦ by
      have := hw (a := a.succ) (b := b.castSucc) (Fin.succ_le_castSucc_iff.2 hab) (p a)
      rw [hp₁, he, hp₀] at this
      omega
    intro a b he
    rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd he (this a b hab)
    · exact hab
    · exact absurd he.symm (this b a hab)
  have hs' : Finset.univ.image (kuhnVertex (Equiv.ofBijective p
      (Finite.injective_iff_bijective.1 hp))) = Finset.univ.image v := by
    have hπ : kuhnVertex (Equiv.ofBijective p (Finite.injective_iff_bijective.1 hp)) =
        fun j ↦ v j.rev := by
      funext j i
      obtain ⟨k, rfl⟩ := (Finite.injective_iff_bijective.1 hp).2 i
      have hk : (Equiv.ofBijective p (Finite.injective_iff_bijective.1 hp)).symm (p k) = k :=
        Equiv.ofBijective_symm_apply_apply p _ k
      unfold kuhnVertex
      rw [hk]
      split_ifs with hj
      · have := hw (Fin.castSucc_lt_iff_succ_le.1 hj) (p k)
        have := h01 j.rev (p k); have := hp₁ k
        omega
      · have := hw (not_lt.1 hj) (p k)
        have := h01 j.rev (p k); have := hp₀ k
        omega
    rw [hπ]
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨_, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j.rev, by simpa using hj⟩⟩
  exact ⟨_, hs', fun σ hσ ↦ image_kuhnVertex_injective (hσ.trans hs'.symm)⟩

/-- From a vertex to the next one a single coordinate rises from `0` to `1`. -/
theorem kuhnVertex_succ (π : Equiv.Perm (Fin n)) (k : Fin n) :
    kuhnVertex π k.succ = kuhnVertex π k.castSucc + Pi.single (π k) 1 := by
  funext i
  obtain ⟨l, rfl⟩ := π.surjective i
  simp only [kuhnVertex, Equiv.symm_apply_apply, Pi.add_apply, Pi.single_apply,
    π.injective.eq_iff, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
  rcases lt_trichotomy l k with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [h.not_ge, h.not_gt, h.ne']

/-- The edges of the simplex of a permutation, taken in climbing order, have as determinant the sign
of the permutation, which tells whether the simplex is oriented as the cube. -/
theorem det_edges (π : Equiv.Perm (Fin n)) :
    (Matrix.of fun k : Fin n ↦ kuhnVertex π k.succ - kuhnVertex π k.castSucc).det =
      Equiv.Perm.sign π := by
  rw [← Int.cast_id (n := (Equiv.Perm.sign π : ℤ)), ← Matrix.det_permutation π]
  congr 1
  ext k l
  simp [kuhnVertex_succ, Pi.single_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- The corner `(1, 0)` lies in the triangle of the identity, whose corners are `(0, 0)`, `(1, 0)`
and `(1, 1)`. -/
theorem corner_mem_kuhnSimplex : ![1, 0] ∈ kuhnSimplex (1 : Equiv.Perm (Fin 2)) := by
  refine ⟨by simp [Fin.forall_fin_two], fun k l hkl ↦ ?_⟩
  fin_cases k <;> fin_cases l <;> simp_all

/-- Points outside the unit cube lie in no simplex of a permutation. -/
theorem outside_notMem_kuhnSimplex : ![2, 1] ∉ kuhnSimplex (1 : Equiv.Perm (Fin 2)) := by
  rintro ⟨h, -⟩
  have := (h 0).2
  norm_num at this

/-- The simplices of the permutations cover the unit cube. -/
theorem iUnion_kuhnSimplex :
    ⋃ π : Equiv.Perm (Fin n), kuhnSimplex π = {x | ∀ i, x i ∈ Set.Icc 0 1} := by
  ext x
  simp only [Set.mem_iUnion, kuhnSimplex, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨_, h, Tuple.monotone_sort (OrderDual.toDual ∘ x)⟩⟩

/-- A point of the cube with distinct coordinates lies in exactly one of the simplices. -/
theorem existsUnique_mem_kuhnSimplex {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1)
    (hinj : Function.Injective x) : ∃! π : Equiv.Perm (Fin n), x ∈ kuhnSimplex π := by
  obtain ⟨π, hπ⟩ := Set.mem_iUnion.1 (iUnion_kuhnSimplex.symm.subset hx)
  refine ⟨π, hπ, fun ρ hρ ↦ Equiv.ext fun i ↦ hinj (neg_injective ?_)⟩
  exact congrFun (Tuple.unique_monotone (f := -x) (fun i j h ↦ neg_le_neg (hρ.2 h))
    fun i j h ↦ neg_le_neg (hπ.2 h)) i

/-! ### The affine maps of the permutations -/

theorem kuhnMap_apply (π : Equiv.Perm (Fin n)) (t : stdSimplex ℝ (Fin (n + 1))) (k : Fin n) :
    (kuhnMap π t (π k) : ℝ) = ∑ j ∈ Finset.Ioi k.castSucc, t j := by
  change ∑ j, t j * ((kuhnVertex π j (π k) : ℤ) : ℝ) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ k.castSucc < j)]
  rw [Finset.sum_eq_zero (s := {j | ¬ k.castSucc < j}), add_zero]
  · refine Finset.sum_congr (by ext; simp) fun j hj ↦ ?_
    simp [kuhnVertex, Finset.mem_Ioi.1 hj]
  · intro j hj
    simp [kuhnVertex, (Finset.mem_filter.1 hj).2]

/-- The affine map of a permutation sends the vertices of the standard simplex to the vertices of
the permutation. -/
theorem kuhnMap_vertex (π : Equiv.Perm (Fin n)) (j : Fin (n + 1)) (i : Fin n) :
    (kuhnMap π (stdSimplex.vertex j) i : ℝ) = kuhnVertex π j i := by
  change ∑ k, (Pi.single j 1 : Fin (n + 1) → ℝ) k * ((kuhnVertex π k i : ℤ) : ℝ) = _
  simp [Pi.single_apply]

/-- The affine map of a permutation is injective. -/
theorem kuhnMap_injective (π : Equiv.Perm (Fin n)) : Function.Injective (kuhnMap π) := by
  intro t s h
  have htail : ∀ k : Fin n, ∑ j ∈ Finset.Ioi k.castSucc, t j = ∑ j ∈ Finset.Ioi k.castSucc, s j :=
    fun k ↦ by rw [← kuhnMap_apply π t k, ← kuhnMap_apply π s k, h]
  have h₁ : ∀ j, ∑ i ∈ Finset.Ioi j, t i = ∑ i ∈ Finset.Ioi j, s i :=
    Fin.lastCases (by simp [← Fin.top_eq_last]) htail
  have h₀ : ∀ j, ∑ i ∈ Finset.Ici j, t i = ∑ i ∈ Finset.Ici j, s i := by
    refine Fin.cases ?_ fun k ↦ ?_
    · rw [← bot_eq_zero, Finset.Ici_bot]
      exact t.2.2.trans s.2.2.symm
    · rw [show Finset.Ici k.succ = Finset.Ioi k.castSucc from by
        ext j; simp [Fin.castSucc_lt_iff_succ_le]]
      exact htail k
  refine Subtype.ext (funext fun j ↦ ?_)
  have := h₀ j
  rw [← Finset.add_sum_Ioi_eq_sum_Ici, ← Finset.add_sum_Ioi_eq_sum_Ici, h₁] at this
  exact add_right_cancel this

/-- The image of the affine map of a permutation is the simplex of the permutation. -/
theorem image_kuhnMap (π : Equiv.Perm (Fin n)) :
    Set.range (fun t i ↦ (kuhnMap π t i : ℝ)) = kuhnSimplex π := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    refine ⟨fun i ↦ (kuhnMap π t i).2, fun k l hkl ↦ ?_⟩
    simp only [Function.comp_apply, kuhnMap_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ioi_subset_Ioi (Fin.castSucc_le_castSucc_iff.2 hkl)) fun j _ _ ↦ t.2.1 j
  · rintro x ⟨hx, hanti⟩
    let y : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if h : k - 1 < n then x (π ⟨k - 1, h⟩) else 0
    have hy₀ : y 0 = 1 := if_pos rfl
    have hy₁ : ∀ k : Fin n, y (k + 1) = x (π k) := fun k ↦ by simp [y]
    have hy₂ : y (n + 1) = 0 := by simp [y]
    have hy : ∀ k ≤ n, y (k + 1) ≤ y k := by
      intro k hk
      rcases hk.eq_or_lt with rfl | hk'
      · rw [hy₂]
        rcases k with _ | k
        · exact hy₀ ▸ zero_le_one
        · exact hy₁ ⟨k, k.lt_succ_self⟩ ▸ (hx _).1
      · rw [hy₁ ⟨k, hk'⟩]
        rcases k with _ | k
        · exact hy₀ ▸ (hx _).2
        · exact hy₁ ⟨k, by omega⟩ ▸ hanti (show (⟨k, by omega⟩ : Fin n) ≤ ⟨k + 1, hk'⟩ from
            Fin.mk_le_mk.2 k.le_succ)
    let t : stdSimplex ℝ (Fin (n + 1)) := ⟨fun j ↦ y j - y (j + 1),
      fun j ↦ sub_nonneg.2 (hy j j.is_le), by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ y j - y (j + 1)), Finset.sum_range_sub', hy₀, hy₂,
          sub_zero]⟩
    refine ⟨t, funext fun i ↦ ?_⟩
    obtain ⟨k, rfl⟩ := π.surjective i
    refine (kuhnMap_apply π t k).trans ?_
    have hsum : ∀ j : Fin (n + 1), (if k.castSucc < j then y j - y (j + 1) else 0) =
        y (max j (k + 1)) - y (max (j + 1) (k + 1)) := by
      intro j
      split_ifs with h <;> rw [Fin.lt_def, Fin.val_castSucc] at h
      · rw [max_eq_left (by omega), max_eq_left (by omega)]
      · rw [max_eq_right (by omega), max_eq_right (by omega), sub_self]
    rw [← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
    refine (Finset.sum_congr rfl fun j _ ↦ hsum j).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ y (max j (k + 1)) - y (max (j + 1) (k + 1))),
      Finset.sum_range_sub' (fun j ↦ y (max j (k + 1))), max_eq_right (Nat.zero_le _),
      max_eq_left (by omega), hy₁, hy₂, sub_zero]

/-- The simplex of a permutation is the convex hull of its vertices. -/
theorem kuhnSimplex_eq_convexHull (π : Equiv.Perm (Fin n)) :
    kuhnSimplex π = convexHull ℝ (Set.range fun j i ↦ (kuhnVertex π j i : ℝ)) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · rw [← image_kuhnMap]
    rintro _ ⟨t, rfl⟩
    have : (fun i ↦ (kuhnMap π t i : ℝ)) = ∑ j, t j • fun i ↦ (kuhnVertex π j i : ℝ) := by
      ext i; simp [kuhnMap]
    refine Set.mem_of_eq_of_mem this ?_
    exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ t.2.1 j) t.2.2 fun j _ ↦
      subset_convexHull ℝ _ ⟨j, rfl⟩
  · rintro _ ⟨j, rfl⟩
    refine ⟨fun i ↦ ?_, fun k l hkl ↦ ?_⟩
    · simp only [kuhnVertex]
      split_ifs <;> simp
    · simp only [Function.comp_apply, kuhnVertex, Equiv.symm_apply_apply, Int.cast_le]
      split_ifs with h₁ h₂
      · rfl
      · exact absurd ((Fin.castSucc_le_castSucc_iff.2 hkl).trans_lt h₁) h₂
      · exact zero_le_one
      · rfl
  · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
    refine ⟨fun i ↦ (convex_Icc 0 1) (hx i) (hy i) ha hb hab, fun k l hkl ↦ ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (hx' hkl) ha)
      (mul_le_mul_of_nonneg_left (hy' hkl) hb)


end Published3.KuhnTriangulation.Sanity
