/-
Tests of the normal surface solution space.
-/
import Canon.Published3.NormalSurface.SolutionSpace
import Canon.Lemmas.ThreeDIndex.Examples
import Canon.NormalSurfaces.Counting
import Mathlib.Tactic

/-!
# Tests: the normal surface solution space

* The arcs and the points on the edges of a single triangle and of a single quadrilateral.
* The vectors of closed normal surfaces are the solutions in natural numbers with at most one type
  of quadrilateral in each tetrahedron, and a surface is determined by its vector.
* The equations are those of `NormalSurfaces.SatisfiesMatching`, where faces may stay free.
* A solution has as many points on an edge in each tetrahedron around it.
* The solutions of the tetrahedra and of the edges are a basis of the solution space, as Kang and
  Rubinstein proved.  The quadrilateral coordinates of `W_{w,z}` are the numbers `-(w + z + z')`.
* The vertex links are solutions, and a lone triangle is none.
-/

noncomputable section

open Finset TuraevViro GluedTetrahedra

namespace Published3.SolutionSpaceSanity

open IdealExamples IndexExamples

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {R : Type*}

/-! ### Single discs -/

/-- The triangle that cuts off the vertex `0` has one arc in each of the other three faces, around
this corner. -/
theorem arcs_triangle : ∀ b c : Fin 4, b ≠ c →
    DiscWeights.arcs (fun _ => Sum.elim (fun a => if a = 0 then 1 else 0) 0 :
      DiscWeights figureEight ℕ) false b c = if c = 0 then 1 else 0 := by
  simp +contextual [DiscWeights.arcs]

/-- The quadrilateral that separates the vertices `0` and `1` from `2` and `3` has one arc in each
face. -/
theorem arcs_quadrilateral : ∀ b c : Fin 4, b ≠ c →
    DiscWeights.arcs (fun _ => Sum.elim 0 (fun j => if j = pairType 0 1 then 1 else 0) :
      DiscWeights figureEight ℕ) false b c =
        if (b = 0 ∧ c = 1) ∨ (b = 1 ∧ c = 0) ∨ (b = 2 ∧ c = 3) ∨ (b = 3 ∧ c = 2) then 1 else 0 := by
  unfold DiscWeights.arcs pairType
  decide +kernel

/-- The triangle that cuts off the vertex `0` meets the three edges at this vertex. -/
theorem points_triangle : ∀ s : TetEdge,
    DiscWeights.points (fun _ => Sum.elim (fun a => if a = 0 then 1 else 0) 0 :
      DiscWeights figureEight ℕ) false s = if 0 ∈ s.1 then 1 else 0 := by
  simp [DiscWeights.points]

/-- A quadrilateral meets all edges but the two that it misses. -/
theorem points_quadrilateral : ∀ (j : Fin 3) (s : TetEdge),
    DiscWeights.points (fun _ => Sum.elim 0 (fun i => if i = j then 1 else 0) :
      DiscWeights figureEight ℕ) false s = if s.parameterIndex = j then 0 else 1 := by
  intro j s
  simp [DiscWeights.points, Finset.sum_ite_eq, eq_comm]

/-! ### Normal surfaces -/

/-- The vector of a closed normal surface. -/
def vector (S : T.NormalSurface) : DiscWeights T ℕ := fun t => Sum.elim (S.tri t) (S.quad t)

/-- The vectors of the closed normal surfaces are the admissible solutions. -/
theorem existsUnique_normalSurface_iff (x : DiscWeights T ℕ) :
    (∃! S : T.NormalSurface, vector S = x) ↔
      x ∈ solutionSpace T ℕ ∧ ∀ t i j, x t (.inr i) ≠ 0 → x t (.inr j) ≠ 0 → i = j := by
  constructor
  · rintro ⟨S, rfl, -⟩
    exact ⟨S.matching, S.admissible⟩
  · rintro ⟨h, h'⟩
    refine ⟨⟨fun t a => x t (.inl a), fun t j => x t (.inr j), h', h⟩, ?_, fun S hS => ?_⟩
    · funext t k
      cases k <;> rfl
    · subst hS
      rfl

/-- The numbers of points on the edges are the weights of the surface. -/
theorem points_vector (S : T.NormalSurface) (t : T.Tet) (s : TetEdge) :
    (vector S).points t s = S.edgeWeight (T.edge t s) :=
  rfl

/-- The matching equations are those of the same gluing, written with free faces allowed. -/
theorem mem_solutionSpace_iff_satisfiesMatching {n : ℕ} (G : PartialGluing n) (e : T.Tet ≃ Fin n)
    (hG : ∀ f, G.pairing (e (T.side (f, false)).1, (T.side (f, false)).2) =
      some ((e (T.side (f, true)).1, (T.side (f, true)).2), T.perm f)) (x : DiscWeights T ℕ) :
    x ∈ solutionSpace T ℕ ↔
      NormalSurfaces.SatisfiesMatching G fun p => x (e.symm p.1) (finSumFinEquiv.symm p.2) := by
  have key : ∀ t b c, c ≠ b → NormalSurfaces.arcsAt
      (fun p => x (e.symm p.1) (finSumFinEquiv.symm p.2)) (e t) b c = x.arcs t b c := by
    intro t b c h
    have h1 : ∀ b c : Fin 4, c ≠ b → (univ.filter fun k : Fin 7 => 4 ≤ k.val ∧
        (b ∈ NormalSurfaces.discSide k ↔ c ∈ NormalSurfaces.discSide k)) =
          {finSumFinEquiv (.inr (pairType b c))} := by
      unfold pairType
      decide +kernel
    have h2 : ∀ c : Fin 4,
        (finSumFinEquiv (m := 4) (n := 3)).symm (c.castLE (by norm_num)) = .inl c := by decide
    simp only [NormalSurfaces.arcsAt, h1 b c h, sum_singleton, Equiv.symm_apply_apply, h2,
      DiscWeights.arcs]
  have hp : ∀ f c, c ≠ (T.side (f, false)).2 → T.perm f c ≠ (T.side (f, true)).2 := fun f c h => by
    rw [← T.perm_apex f]
    exact (T.perm f).injective.ne h
  constructor
  · intro h t a u σ hu b hb
    obtain ⟨t, rfl⟩ := e.surjective t
    obtain ⟨⟨f, i⟩, hf⟩ := T.side.surjective (t, a)
    cases i with
    | false =>
      have h1 := hG f
      rw [hf] at h1
      obtain ⟨rfl, rfl⟩ : _ = u ∧ _ = σ := by simpa [h1] using hu
      have h2 := h f b (by rwa [hf])
      rw [hf] at h2
      rw [key t a b hb, key _ _ _ (hp f b (by rwa [hf])), h2]
    | true =>
      have h1 := G.pairing_symm _ _ _ (hG f)
      rw [hf] at h1
      obtain ⟨rfl, rfl⟩ : _ = u ∧ _ = σ := by simpa [h1] using hu
      have hb' : (T.perm f)⁻¹ b ≠ (T.side (f, false)).2 := fun h => hb (by
        rw [← (T.perm f).apply_symm_apply b, ← Equiv.Perm.inv_def, h, T.perm_apex, hf])
      have h2 := h f ((T.perm f)⁻¹ b) hb'
      rw [hf, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h2
      rw [key t a b hb, key _ _ _ hb', h2]
      rfl
  · intro h f c hc
    have := h _ _ _ _ (hG f) c hc
    rwa [key _ _ _ hc, key _ _ _ (hp f c hc), eq_comm] at this

/-! ### Points on the edges -/

/-- The points on an edge are the end points of the arcs around its two ends in a face that
contains it. -/
theorem points_eq_sum_arcs [AddCommMonoid R] (x : DiscWeights T R) (t : T.Tet) (s : TetEdge)
    (b : Fin 4) (hb : b ∉ s.1) : x.points t s = ∑ c ∈ s.1, x.arcs t b c := by
  have h : ∀ (s : TetEdge) (b : Fin 4), b ∉ s.1 →
      (univ.filter fun j => j ≠ s.parameterIndex) = s.1.image (pairType b) ∧
        Set.InjOn (pairType b) s.1 := by
    unfold pairType Set.InjOn
    decide +kernel
  simp only [DiscWeights.points, DiscWeights.arcs, sum_add_distrib]
  rw [(h s b hb).1, sum_image (h s b hb).2]

/-- All tetrahedra around an edge have equally many points of a solution on it. -/
theorem points_eq_of_edge_eq [Semiring R] {x : DiscWeights T R} (hx : x ∈ solutionSpace T R)
    {t t' : T.Tet} {s s' : TetEdge} (h : T.edge t s = T.edge t' s') :
    x.points t s = x.points t' s' := by
  have key : ∀ p q : T.Tet × TetEdge, T.EdgeStep p q → x.points p.1 p.2 = x.points q.1 q.2 := by
    rintro p q ⟨f, hp, hs, hq, hq'⟩
    have hb : (T.side (f, true)).2 ∉ q.2.1 := by
      rw [hq', ← T.perm_apex f, Finset.mem_image]
      rintro ⟨c, hc, he⟩
      exact hs ((T.perm f).injective he ▸ hc)
    rw [points_eq_sum_arcs x p.1 p.2 _ hs, points_eq_sum_arcs x q.1 q.2 _ hb, hq',
      sum_image (T.perm f).injective.injOn, hp, hq]
    exact sum_congr rfl fun c hc => (hx f c fun h => hs (h ▸ hc)).symm
  exact congrArg (Quot.lift (fun p : T.Tet × TetEdge => x.points p.1 p.2) key) h

/-! ### The basis of the tetrahedra and the edges -/

section Basis

variable [Ring R] (w : T.Tet → R) (z : T.Edge → R)

open Classical in
theorem sum_mul_card (P : TetEdge → Prop) [DecidablePred P] (t : T.Tet) :
    ∑ e, z e * (#{s : TetEdge | T.edge t s = e ∧ P s} : R) = ∑ s with P s, z (T.edge t s) := by
  rw [← Finset.sum_fiberwise (univ.filter P) (T.edge t)]
  refine sum_congr rfl fun e _ => ?_
  rw [Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2], sum_const,
    nsmul_eq_mul, (Nat.cast_commute _ _).eq, Finset.filter_filter]
  simp only [and_comm]

/-- The triangle coordinates of `W_{w,z}`. -/
theorem solutionClass_inl (t : T.Tet) (a : Fin 4) :
    solutionClass w z t (.inl a) = w t + ∑ s : TetEdge with a ∈ s.1, z (T.edge t s) := by
  classical
  rw [← sum_mul_card z (fun s => a ∈ s.1) t]
  simp only [solutionClass, tetrahedralSolution, edgeSolution, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Sum.elim_inl]
  congr 1
  rw [Finset.sum_eq_single t] <;> simp +contextual [eq_comm]

/-- The quadrilateral coordinates of `W_{w,z}`: minus the sum of the coefficients of the tetrahedron
and of the two edges that the quadrilateral misses. -/
theorem solutionClass_inr (t : T.Tet) (j : Fin 3) :
    solutionClass w z t (.inr j) =
      -(w t + ∑ s : TetEdge with s.parameterIndex = j, z (T.edge t s)) := by
  classical
  rw [← sum_mul_card z (fun s => s.parameterIndex = j) t]
  simp only [solutionClass, tetrahedralSolution, edgeSolution, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Sum.elim_inr, mul_neg, sum_neg_distrib, neg_add, edgeCount]
  congr 1
  rw [Finset.sum_eq_single t] <;> simp +contextual [eq_comm]

theorem univ_tetEdge : (univ : Finset TetEdge) = {⟨{0, 1}, rfl⟩, ⟨{0, 2}, rfl⟩, ⟨{0, 3}, rfl⟩,
    ⟨{1, 2}, rfl⟩, ⟨{1, 3}, rfl⟩, ⟨{2, 3}, rfl⟩} := by decide

theorem arcs_solutionClass (t : T.Tet) {b c : Fin 4} (h : c ≠ b) :
    (solutionClass w z).arcs t b c =
      ∑ s : TetEdge with b ∉ s.1, if c ∈ s.1 then z (T.edge t s) else -z (T.edge t s) := by
  rw [DiscWeights.arcs, solutionClass_inl, solutionClass_inr]
  simp only [Finset.sum_filter, univ_tetEdge]
  revert h
  fin_cases b <;> fin_cases c <;> simp +decide [pairType, TetEdge.parameterIndex] <;> abel

/-- The sums of solutions of tetrahedra and edges solve the matching equations. -/
theorem solutionClass_mem : solutionClass w z ∈ solutionSpace T R := by
  intro f c hc
  have hp : T.perm f c ≠ (T.side (f, true)).2 := by
    rw [← T.perm_apex f]
    exact (T.perm f).injective.ne hc
  rw [arcs_solutionClass w z _ hc, arcs_solutionClass w z _ hp]
  refine (Finset.sum_bij (fun s _ => ⟨s.1.image (T.perm f), by
    rw [card_image_of_injective _ (T.perm f).injective, s.2]⟩) (fun s hs => ?_)
    (fun s _ s' _ h => ?_) (fun s hs => ?_) fun s hs => ?_).symm
  · simp only [mem_filter, mem_univ, true_and] at hs ⊢
    rw [← T.perm_apex f, (T.perm f).injective.mem_finset_image]
    exact hs
  · exact Subtype.ext (Finset.image_injective (T.perm f).injective (congrArg Subtype.val h))
  · refine ⟨⟨s.1.image (T.perm f).symm, by
      rw [card_image_of_injective _ (T.perm f).symm.injective, s.2]⟩, ?_, Subtype.ext ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hs ⊢
      rwa [← (T.perm f).symm_apply_apply (T.side (f, false)).2, T.perm_apex f,
        (T.perm f).symm.injective.mem_finset_image]
    · simp [Finset.image_image]
  · simp only [mem_filter, mem_univ, true_and] at hs
    simp only [(T.perm f).injective.mem_finset_image]
    have : T.edge (T.side (f, false)).1 s = T.edge (T.side (f, true)).1 ⟨s.1.image (T.perm f), by
        rw [card_image_of_injective _ (T.perm f).injective, s.2]⟩ :=
      Quot.sound ⟨f, rfl, hs, rfl, rfl⟩
    rw [this]

/-- The class `W_{w,z}` has `2 z` points on each edge. -/
theorem points_solutionClass (t : T.Tet) (s : TetEdge) :
    (solutionClass w z).points t s = 2 * z (T.edge t s) := by
  simp only [DiscWeights.points, solutionClass_inl, solutionClass_inr, Finset.sum_filter,
    univ_tetEdge]
  obtain ⟨s, hs⟩ := s
  have h : s ∈ ({{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) := by
    revert s
    decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [Fin.sum_univ_three, TetEdge.parameterIndex] <;> noncomm_ring

end Basis

/-- **The basis of Kang and Rubinstein**: every solution is a combination of the elements of the
tetrahedra and the edges with unique coefficients. -/
theorem existsUnique_solutionClass_iff [Field R] (h2 : (2 : R) ≠ 0) (x : DiscWeights T R) :
    (∃! p : (T.Tet → R) × (T.Edge → R), solutionClass p.1 p.2 = x) ↔ x ∈ solutionSpace T R := by
  constructor
  · rintro ⟨p, rfl, -⟩
    exact solutionClass_mem p.1 p.2
  intro hx
  let y : T.Edge → R := Quot.lift (fun p : T.Tet × TetEdge => x.points p.1 p.2) fun p q h =>
    points_eq_of_edge_eq hx (Quot.sound h : T.edge p.1 p.2 = T.edge q.1 q.2)
  have hy : ∀ t s, y (T.edge t s) = x.points t s := fun _ _ => rfl
  refine ⟨(fun t => -(∑ a, x t (.inl a)) / 2 - ∑ j, x t (.inr j), fun e => y e / 2), ?_, ?_⟩
  · funext t k
    cases k with
    | inl a =>
      rw [solutionClass_inl]
      simp only [hy, DiscWeights.points, Finset.sum_filter, univ_tetEdge]
      fin_cases a <;>
        simp +decide [Fin.sum_univ_four, Fin.sum_univ_three, TetEdge.parameterIndex] <;>
        field_simp <;> ring
    | inr j =>
      rw [solutionClass_inr]
      simp only [hy, DiscWeights.points, Finset.sum_filter, univ_tetEdge]
      fin_cases j <;>
        simp +decide [Fin.sum_univ_four, Fin.sum_univ_three, TetEdge.parameterIndex] <;>
        field_simp <;> ring
  · rintro ⟨w, z⟩ rfl
    have hz : ∀ e, z e = y e / 2 := by
      rintro ⟨t, s⟩
      show z (T.edge t s) = y (T.edge t s) / 2
      rw [hy, points_solutionClass, mul_div_cancel_left₀ _ h2]
    refine Prod.ext (funext fun t => ?_) (funext hz)
    simp only [solutionClass_inl, solutionClass_inr, Finset.sum_filter, univ_tetEdge]
    simp +decide [Fin.sum_univ_four, Fin.sum_univ_three, TetEdge.parameterIndex]
    field_simp
    ring

/-- The Euler characteristic of a normal surface of the class `W_{w,z}`. -/
theorem eulerChar_eq (S : T.NormalSurface) (w : T.Tet → ℚ) (z : T.Edge → ℚ)
    (h : ∀ t k, (vector S t k : ℚ) = solutionClass w z t k) :
    (S.eulerChar : ℚ) = 2 * ∑ e, z e + ∑ t, w t := by
  have hw : ∀ e, (S.edgeWeight e : ℚ) = 2 * z e := by
    rintro ⟨t, s⟩
    refine Eq.trans ?_ (points_solutionClass w z t s)
    simp only [DiscWeights.points, ← h]
    exact_mod_cast congrArg (Nat.cast (R := ℚ)) (points_vector S t s)
  have ha : ∀ t b c, (faceArcs S.tri S.quad t b c : ℚ) = (solutionClass w z).arcs t b c := by
    intro t b c
    simp only [DiscWeights.arcs, ← h, faceArcs, vector, Sum.elim_inl, Sum.elim_inr, Nat.cast_add]
  have hf : 2 * ∑ f, ∑ c with c ≠ (T.side (f, false)).2,
      (faceArcs S.tri S.quad (T.side (f, false)).1 (T.side (f, false)).2 c : ℚ) =
        ∑ t, 2 * ∑ s, z (T.edge t s) := by
    let g : T.Tet × Fin 4 → ℚ := fun p => ∑ c with c ≠ p.2, (faceArcs S.tri S.quad p.1 p.2 c : ℚ)
    have h1 : ∀ f, g (T.side (f, true)) = g (T.side (f, false)) := fun f => by
      refine (Finset.sum_bij (fun c _ => T.perm f c) (fun c hc => ?_)
        (fun _ _ _ _ e => (T.perm f).injective e) (fun c hc => ⟨(T.perm f).symm c, ?_, by simp⟩)
        fun c hc => ?_).symm
      · simp only [mem_filter, mem_univ, true_and] at hc ⊢
        rw [← T.perm_apex f]
        exact (T.perm f).injective.ne hc
      · simp only [mem_filter, mem_univ, true_and] at hc ⊢
        rw [← T.perm_apex f] at hc
        exact fun e => hc (by rw [← e, Equiv.apply_symm_apply])
      · exact_mod_cast (S.matching f c (by simpa using hc)).symm
    have h2 : ∑ p, g p = ∑ f, (g (T.side (f, true)) + g (T.side (f, false))) := by
      rw [← T.side.sum_comp, Fintype.sum_prod_type]
      exact sum_congr rfl fun f _ => Fintype.sum_bool _
    simp only [h1, ← two_mul, ← mul_sum] at h2
    refine h2.symm.trans ((Fintype.sum_prod_type _).trans (sum_congr rfl fun t _ => ?_))
    simp only [g, ha, DiscWeights.arcs, solutionClass_inl, solutionClass_inr, Finset.sum_filter,
      univ_tetEdge, Fin.sum_univ_four]
    simp +decide [pairType, TetEdge.parameterIndex]
    ring
  have hd : ∀ t, (∑ a, (S.tri t a : ℚ)) + ∑ j, (S.quad t j : ℚ) = w t + ∑ s, z (T.edge t s) := by
    intro t
    have h1 : ∀ a, (S.tri t a : ℚ) = solutionClass w z t (.inl a) := fun a => h t (.inl a)
    have h2 : ∀ j, (S.quad t j : ℚ) = solutionClass w z t (.inr j) := fun j => h t (.inr j)
    simp only [h1, h2, solutionClass_inl, solutionClass_inr, Finset.sum_filter, univ_tetEdge,
      Fin.sum_univ_four, Fin.sum_univ_three]
    simp +decide [TetEdge.parameterIndex]
    ring
  rw [← mul_sum] at hf
  have hf' := mul_left_cancel₀ two_ne_zero hf
  simp only [NormalSurface.eulerChar]
  push_cast
  rw [hf']
  simp only [hw, hd, sum_add_distrib, ← mul_sum]
  ring

/-! ### Vertex links -/

open Classical in
/-- The vertex link of a cusp is the surface with this vector. -/
theorem isVertexLink_iff (S : T.NormalSurface) (h : T.Cusp) :
    S.IsVertexLink h ↔ vector S = vertexLinks (Pi.single h 1) := by
  constructor
  · rintro ⟨ht, hq⟩
    funext t k
    cases k with
    | inl a => exact (ht t a).trans (by simp [vertexLinks, Pi.single_apply])
    | inr j => exact hq t j
  · intro hS
    refine ⟨fun t a => (congrFun (congrFun hS t) (.inl a)).trans ?_,
      fun t j => congrFun (congrFun hS t) (.inr j)⟩
    simp [vertexLinks, Pi.single_apply]

/-- Copies of vertex links solve the matching equations. -/
theorem vertexLinks_mem [Semiring R] (n : T.Cusp → R) : vertexLinks n ∈ solutionSpace T R := by
  intro f c hc
  have : T.cuspAt (T.side (f, false)).1 c = T.cuspAt (T.side (f, true)).1 (T.perm f c) :=
    Quot.sound ⟨f, rfl, hc, rfl⟩
  simp only [DiscWeights.arcs, vertexLinks, Sum.elim_inl, Sum.elim_inr, this]
  rfl

/-- Every integral solution whose quadrilateral coordinates are those of a surface becomes the
vector of a surface when vertex links are added. -/
theorem exists_normalSurface_add_vertexLinks {x : DiscWeights T ℤ} (hx : x ∈ solutionSpace T ℤ)
    (h0 : ∀ t j, 0 ≤ x t (.inr j))
    (h1 : ∀ t i j, x t (.inr i) ≠ 0 → x t (.inr j) ≠ 0 → i = j) :
    ∃ (n : T.Cusp → ℤ) (S : T.NormalSurface),
      ∀ t k, (vector S t k : ℤ) = (x + vertexLinks n) t k := by
  let N : ℤ := ∑ t, ∑ a, |x t (.inl a)|
  let y : DiscWeights T ℤ := x + vertexLinks fun _ => N
  have hy0 : ∀ t k, 0 ≤ y t k := by
    rintro t (a | j)
    · have h2 : |x t (.inl a)| ≤ N := (single_le_sum (f := fun a => |x t (.inl a)|)
        (fun _ _ => abs_nonneg _) (mem_univ a)).trans (single_le_sum
          (f := fun t => ∑ a, |x t (.inl a)|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
            (mem_univ t))
      show 0 ≤ x t (.inl a) + N
      linarith [neg_abs_le (x t (.inl a))]
    · show 0 ≤ x t (.inr j) + 0
      linarith [h0 t j]
  have hyq : ∀ t j, y t (.inr j) = x t (.inr j) := fun t j => add_zero _
  have hy : y ∈ solutionSpace T ℤ := add_mem hx (vertexLinks_mem _)
  obtain ⟨S, hS, -⟩ := (existsUnique_normalSurface_iff fun t k => (y t k).toNat).2 ⟨fun f c hc => by
      have := hy f c hc
      simp only [DiscWeights.arcs] at this ⊢
      zify
      simpa only [Int.toNat_of_nonneg (hy0 _ _)] using this,
    fun t i j hi hj => h1 t i j (by rw [← hyq]; omega) (by rw [← hyq]; omega)⟩
  exact ⟨_, S, fun t k => by rw [hS]; exact Int.toNat_of_nonneg (hy0 t k)⟩

/-- One copy of every vertex link has the coefficients `-2` at the tetrahedra and `1` at the
edges. -/
theorem vertexLinks_one [Ring R] :
    (vertexLinks fun _ => 1 : DiscWeights T R) = solutionClass (fun _ => -2) fun _ => 1 := by
  funext t k
  cases k with
  | inl a =>
    rw [solutionClass_inl, sum_const, show #{s : TetEdge | a ∈ s.1} = 3 by revert a; decide]
    norm_num [vertexLinks]
  | inr j =>
    rw [solutionClass_inr, sum_const,
      show #{s : TetEdge | s.parameterIndex = j} = 2 by revert j; decide]
    norm_num [vertexLinks]

open Classical in
/-- In the double of a tetrahedron the link of a cusp has one triangle in each tetrahedron. -/
theorem vertexLinks_orientedDouble :
    (vertexLinks (Pi.single (orientedDouble.cuspAt false 1) 1) : DiscWeights orientedDouble ℤ) =
      fun t => Sum.elim (if t = true then ![1, 0, 0, 0] else ![0, 1, 0, 0]) (0 : Fin 3 → ℤ) := by
  have h : ∀ t a, orientedDouble.cuspAt t a = orientedDouble.cuspAt false 1 ↔
      doubleCusp (t, a) = 1 := fun t a => doubleCuspEquiv.injective.eq_iff.symm
  funext t k
  cases k with
  | inl a =>
    simp only [vertexLinks, Sum.elim_inl, Pi.single_apply, h]
    cases t <;> fin_cases a <;> simp +decide
  | inr j => rfl

/-! ### The figure-eight triangulation -/

/-- A lone triangle solves no matching equations. -/
theorem not_mem_loneTriangle :
    (fun t => Sum.elim (fun a => if (t, a) = (false, 0) then 1 else 0) 0 :
      DiscWeights figureEight ℕ) ∉ solutionSpace figureEight ℕ := by
  intro h
  have h : ∀ f c, c ≠ _ → _ = _ := h
  simp only [DiscWeights.arcs] at h
  revert h
  unfold pairType
  decide +kernel

/-- The elements of a tetrahedron and of an edge of the figure-eight triangulation are solutions. -/
theorem tetrahedralSolution_mem :
    (tetrahedralSolution false : DiscWeights figureEight ℤ) ∈ solutionSpace figureEight ℤ := by
  classical
  convert solutionClass_mem (T := figureEight) (R := ℤ) (Pi.single false 1) 0 using 1
  simp [solutionClass, Pi.single_apply]

theorem edgeSolution_mem (e : figureEight.Edge) :
    (edgeSolution e : DiscWeights figureEight ℤ) ∈ solutionSpace figureEight ℤ := by
  classical
  convert solutionClass_mem (T := figureEight) (R := ℤ) 0 (Pi.single e 1) using 1
  simp [solutionClass, Pi.single_apply]

/-- The element of the first of the two edges of the figure-eight triangulation, in the first
tetrahedron: three of its edges form this edge, two of them opposite to each other. -/
theorem edgeSolution_figureEight :
    (edgeSolution (figureEight.edge false ⟨{0, 1}, rfl⟩) : DiscWeights figureEight ℤ) false =
      Sum.elim ![1, 2, 1, 2] ![-2, -1, 0] := by
  classical
  funext k
  cases k with
  | inl a =>
    simp only [edgeSolution, edge_figureEight_eq_iff, Sum.elim_inl]
    fin_cases a <;> simp +decide
  | inr j =>
    simp only [edgeSolution, edgeCount, edge_figureEight_eq_iff, Sum.elim_inr]
    fin_cases j <;> simp +decide

open Classical in
/-- The triangles must be counted with the number of their corners on the edge: with coefficient `1`
for every triangle that meets it, the element of that edge would solve no matching equations. -/
theorem not_mem_withoutMultiplicity : (fun t => Sum.elim
    (fun a => if ∃ s : TetEdge, a ∈ s.1 ∧
      figureEight.edge t s = figureEight.edge false ⟨{0, 1}, rfl⟩ then 1 else 0)
    (fun j => edgeSolution (figureEight.edge false ⟨{0, 1}, rfl⟩) t (.inr j)) :
      DiscWeights figureEight ℤ) ∉ solutionSpace figureEight ℤ := by
  intro h
  have h : ∀ f c, c ≠ _ → _ = _ := h
  have h := h (0 : Fin 4) 1 (by decide)
  simp only [DiscWeights.arcs, edgeSolution, edgeCount, edge_figureEight_eq_iff, Sum.elim_inl,
    Sum.elim_inr] at h
  revert h
  simp +decide

end Published3.SolutionSpaceSanity

end
