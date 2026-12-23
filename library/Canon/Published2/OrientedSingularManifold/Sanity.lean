/-
Tests for oriented singular manifolds with ordered simplices.
-/
import Canon.Lemmas.Links2.OrderedComplex
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Published2.OrderedSimplex.Sanity
import Canon.Published2.OrientedSingularManifold

/-!
# Tests for oriented singular manifolds

The signs of the tetrahedra are the same as an orientation of the complex, given by its positively
ordered tetrahedra.  The example is the boundary of the 4-simplex; the full tetrahedron is not a
singular manifold.
-/

namespace Published2.OrientedSingularManifold.Sanity

open Equiv PreAbstractSimplicialComplex OrderedSimplex OrderedSimplex.Sanity

variable {V : Type*} [DecidableEq V]

/-! ### Signs and orientations -/

/-- The list of the vertices of an ordered simplex lists a simplex of the complex. -/
theorem image_mem_faces {K : OrderedSimplicialComplex V} {n : ℕ} (σ : K.OrderedSimplex n) :
    Finset.univ.image σ.1 ∈ K.faces := by
  have : Finset.univ.image σ.1 = vertices σ := by
    ext v
    simp [mem_vertices]
  exact this ▸ vertices_mem_faces σ

/-- Two different tetrahedra with a common triangle have different vertices opposite to it. -/
theorem apply_ne_of_face_eq {K : OrderedSimplicialComplex V} {n : ℕ}
    {σ τ : K.OrderedSimplex (n + 1)} {i j : Fin (n + 2)} (h : σ ≠ τ) (hf : face σ i = face τ j) :
    σ.1 i ≠ τ.1 j := by
  intro e
  refine h (vertices_injective ?_)
  have hi : σ.1 i ∈ vertices σ := (mem_vertices σ _).2 ⟨i, rfl⟩
  have hj : τ.1 j ∈ vertices τ := (mem_vertices τ _).2 ⟨j, rfl⟩
  rw [← Finset.insert_erase hi, ← vertices_face, hf, vertices_face, e, Finset.insert_erase hj]

open Classical in
/-- An orientation of the complex gives every tetrahedron a sign: positive when the increasing list
of its vertices is positive. -/
noncomputable def ofOrientation (K : OrderedSimplicialComplex V)
    (hK : K.toPreAbstractSimplicialComplex.IsSingularManifold) {P : Set (Fin 4 → V)}
    (hP : K.toPreAbstractSimplicialComplex.IsOrientation P) : OrientedSingularManifold V where
  toOrderedSimplicialComplex := K
  isSingularManifold := hK
  sign σ := if σ.1 ∈ P then 1 else -1
  sign_face σ τ i j h hf := by
    have hface : ∀ k, σ.1 (i.succAbove k) = τ.1 (j.succAbove k) :=
      fun k => congrFun (congrArg Subtype.val hf) k
    have hσ := hP.2.1 σ.1 (injective σ) (image_mem_faces σ) i.cycleRange.symm
    have hτ := hP.2.1 τ.1 (injective τ) (image_mem_faces τ) j.cycleRange.symm
    have key := hP.2.2.1 (σ.1 ∘ i.cycleRange.symm) (τ.1 ∘ j.cycleRange.symm)
      ((injective σ).comp i.cycleRange.symm.injective)
      (by rw [image_comp_perm]; exact image_mem_faces σ)
      ((injective τ).comp j.cycleRange.symm.injective)
      (by rw [image_comp_perm]; exact image_mem_faces τ)
      (by simpa using apply_ne_of_face_eq h hf) fun k hk => by
        obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hk
        simpa [Fin.cycleRange_symm_succ] using hface l
    rw [hσ, hτ, Perm.sign_symm, Perm.sign_symm, Fin.sign_cycleRange, Fin.sign_cycleRange] at key
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (i : ℕ)) with hi | hi <;>
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (j : ℕ)) with hj | hj <;>
        by_cases h₁ : σ.1 ∈ P <;> by_cases h₂ : τ.1 ∈ P <;> simp_all

/-- The orderings of the tetrahedra that agree with the signs of an oriented singular manifold: the
even permutations of a positive tetrahedron and the odd ones of a negative tetrahedron. -/
def positive (M : OrientedSingularManifold V) : Set (Fin 4 → V) :=
  {v | ∃ (σ : M.OrderedSimplex 3) (π : Perm (Fin 4)),
    v = σ.1 ∘ π ∧ Perm.sign π = M.sign σ}

/-- A reordering of the increasing list of a tetrahedron belongs to this set exactly when the sign
of the permutation is the sign of the tetrahedron. -/
theorem comp_perm_mem_positive (M : OrientedSingularManifold V)
    (σ : M.OrderedSimplex 3) (π : Perm (Fin 4)) :
    σ.1 ∘ π ∈ positive M ↔ Perm.sign π = M.sign σ := by
  refine ⟨?_, fun h => ⟨σ, π, rfl, h⟩⟩
  rintro ⟨τ, ρ, h, hρ⟩
  obtain rfl : σ = τ := by
    refine vertices_injective (Finset.ext fun v => ?_)
    rw [mem_vertices, mem_vertices]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨ρ (π.symm i), by simpa using (congrFun h (π.symm i)).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨π (ρ.symm i), by simpa using congrFun h (ρ.symm i)⟩
  obtain rfl : π = ρ := Equiv.ext fun i => (injective σ) (congrFun h i)
  exact hρ

private theorem units_aux : ∀ s t a b p q : ℤˣ, s * a = -(t * b) → a * p = b * q →
    (p = s ↔ ¬ q = t) := by
  decide

/-- The signs of an oriented singular manifold come from exactly one orientation of its complex. -/
theorem existsUnique_isOrientation (M : OrientedSingularManifold V) :
    ∃! P, M.toPreAbstractSimplicialComplex.IsOrientation P ∧ ∀ σ, σ.1 ∈ P ↔ M.sign σ = 1 := by
  classical
  -- every ordering of a tetrahedron is a permutation of the increasing list
  have hlist : ∀ v : Fin 4 → V, Function.Injective v → Finset.univ.image v ∈ M.faces →
      ∃ (σ : M.OrderedSimplex 3) (π : Perm (Fin 4)), v = σ.1 ∘ π := by
    intro v hv hf
    obtain ⟨σ, hσ, -⟩ := existsUnique_vertices_eq hf
      (show (Finset.univ.image v).card = 3 + 1 by
        rw [Finset.card_image_of_injective _ hv, Finset.card_fin])
    have hmem : ∀ i, ∃ j, σ.1 j = v i := fun i =>
      (mem_vertices σ _).1 (hσ ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))
    choose f hf using hmem
    have hfi : Function.Injective f := fun a b h => hv (by rw [← hf, ← hf, h])
    exact ⟨σ, Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi),
      funext fun i => (hf i).symm⟩
  refine ⟨positive M, ⟨⟨?_, ?_, ?_, M.isSingularManifold.1, M.isSingularManifold.2.1⟩, ?_⟩, ?_⟩
  · rintro _ ⟨σ, π, rfl, -⟩
    exact ⟨(injective σ).comp π.injective, by rw [image_comp_perm]; exact image_mem_faces σ⟩
  · intro v hv hf π
    obtain ⟨σ, ρ, rfl⟩ := hlist v hv hf
    rw [Function.comp_assoc, ← Perm.coe_mul, comp_perm_mem_positive, comp_perm_mem_positive,
      Perm.sign_mul]
    rcases Int.units_eq_one_or (Perm.sign ρ) with h₁ | h₁ <;>
      rcases Int.units_eq_one_or (Perm.sign π) with h₂ | h₂ <;>
        rcases Int.units_eq_one_or (M.sign σ) with h₃ | h₃ <;> simp [h₁, h₂, h₃]
  · intro v w hv hvf hw hwf h0 hoff
    obtain ⟨σ, π, rfl⟩ := hlist v hv hvf
    obtain ⟨τ, ρ, rfl⟩ := hlist w hw hwf
    have hne : σ.1 (π 0) ≠ τ.1 (ρ 0) := h0
    -- the two tetrahedra have the triangle of the last three vertices in common
    have hverts : ∀ (κ : M.OrderedSimplex 3) (θ : Perm (Fin 4)) (x : V),
        x ∈ vertices (face κ (θ 0)) ↔ ∃ k, k ≠ 0 ∧ κ.1 (θ k) = x := by
      intro κ θ x
      rw [vertices_face, Finset.mem_erase, mem_vertices]
      constructor
      · rintro ⟨hx, i, rfl⟩
        exact ⟨θ.symm i, fun h => hx (by rw [← h, apply_symm_apply]), by rw [apply_symm_apply]⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨fun h => hk (θ.injective ((injective κ) h)), _, rfl⟩
    have hf : face σ (π 0) = face τ (ρ 0) := by
      refine vertices_injective (Finset.ext fun x => ?_)
      rw [hverts, hverts]
      exact exists_congr fun k => and_congr_right fun hk => by
        rw [show σ.1 (π k) = τ.1 (ρ k) from hoff k hk]
    have hστ : σ ≠ τ := by
      rintro rfl
      have h1 : σ.1 (ρ 0) ∈ vertices (face σ (π 0)) := by
        rw [vertices_face]
        exact Finset.mem_erase.2 ⟨hne.symm, (mem_vertices σ _).2 ⟨_, rfl⟩⟩
      rw [hf, vertices_face] at h1
      exact (Finset.mem_erase.1 h1).1 rfl
    -- the rest of the two permutations is the same
    have hrest : (π 0).cycleRange * π = (ρ 0).cycleRange * ρ := by
      refine Equiv.ext fun k => ?_
      induction k using Fin.cases with
      | zero => simp
      | succ l =>
        have hl (θ : Perm (Fin 4)) : ∃ m : Fin 3, θ l.succ = (θ 0).succAbove m :=
          (Fin.exists_succAbove_eq fun h => Fin.succ_ne_zero l (θ.injective h)).imp
            fun _ h => h.symm
        obtain ⟨m, hm⟩ := hl π
        obtain ⟨m', hm'⟩ := hl ρ
        have hmm : m = m' := by
          refine injective (face σ (π 0)) ?_
          calc (face σ (π 0)).1 m = σ.1 (π l.succ) := congrArg σ.1 hm.symm
            _ = τ.1 (ρ l.succ) := hoff _ (Fin.succ_ne_zero l)
            _ = (face τ (ρ 0)).1 m' := congrArg τ.1 hm'
            _ = (face σ (π 0)).1 m' := by rw [hf]
        rw [Perm.mul_apply, Perm.mul_apply, hm, hm', hmm, Fin.cycleRange_succAbove,
          Fin.cycleRange_succAbove]
    have hsign := M.sign_face σ τ (π 0) (ρ 0) hστ hf
    have hrest' := congrArg Perm.sign hrest
    rw [Perm.sign_mul, Perm.sign_mul, Fin.sign_cycleRange, Fin.sign_cycleRange] at hrest'
    rw [comp_perm_mem_positive, comp_perm_mem_positive]
    exact units_aux _ _ _ _ _ _ hsign hrest'
  · intro σ
    rw [eq_comm]
    simpa using comp_perm_mem_positive M σ 1
  · rintro Q ⟨hQ, hs⟩
    ext v
    by_cases hv : Function.Injective v ∧ Finset.univ.image v ∈ M.faces
    · obtain ⟨σ, π, rfl⟩ := hlist v hv.1 hv.2
      rw [hQ.2.1 _ (injective σ) (image_mem_faces σ), hs, comp_perm_mem_positive]
      rcases Int.units_eq_one_or (M.sign σ) with h₁ | h₁ <;>
        rcases Int.units_eq_one_or (Perm.sign π) with h₂ | h₂ <;> simp [h₁, h₂]
    · refine iff_of_false (fun h => hv (hQ.1 v h)) ?_
      rintro ⟨σ, π, rfl, -⟩
      exact hv ⟨(injective σ).comp π.injective, by rw [image_comp_perm]; exact image_mem_faces σ⟩

/-! ### Examples -/

/-- The boundary of the 4-simplex on `0 < 1 < 2 < 3 < 4`, with its standard orientation. -/
noncomputable def sphere : OrientedSingularManifold (Fin 5) :=
  ofOrientation (OrderedComplex.ofLinearOrder (skeleton (Fin 5) 3))
    (isSingularManifold_skeleton (by simp)) isOrientation_skeleton

/-- The tetrahedron of this sphere opposite to a vertex. -/
def facet (m : Fin 5) : sphere.OrderedSimplex 3 :=
  have hm : Finset.univ.image m.succAbove ∈ (skeleton (Fin 5) 3).faces :=
    ⟨Finset.image_nonempty.2 Finset.univ_nonempty, Finset.card_image_le⟩
  ⟨m.succAbove, fun i j h => ⟨Fin.strictMono_succAbove m h, _, hm, by simp, by simp⟩, _, hm,
    fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- The signs of `(1234)`, `(0234)`, `(0134)`, `(0124)` and `(0123)` alternate, as in the boundary
`(1234) - (0234) + (0134) - (0124) + (0123)` of the 4-simplex. -/
theorem sign_facet (m : Fin 5) : sphere.sign (facet m) = (-1) ^ (m : ℕ) := by
  have h : (m.succAbove : Fin 4 → Fin 5) = m.cycleRange.symm ∘ Fin.succ :=
    funext fun j => (Fin.cycleRange_symm_succ m j).symm
  have key : m.succAbove ∈ simplexBoundaryOrientation 4 ↔ (-1 : ℤˣ) ^ (m : ℕ) = 1 := by
    rw [h, comp_succ_mem_simplexBoundaryOrientation, Perm.sign_symm, Fin.sign_cycleRange]
  simp only [sphere, ofOrientation, facet]
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (m : ℕ)) with h₁ | h₁
  · rw [h₁, if_pos (key.2 h₁)]
  · rw [h₁, if_neg fun h₂ => absurd (h₁ ▸ key.1 h₂) (by decide)]

/-- The boundary of the 4-simplex with its vertices in the usual order is an oriented singular
manifold. -/
theorem exists_boundary_simplex : ∃ M : OrientedSingularManifold (Fin 5),
    (∀ s, s ∈ M.faces ↔ s.Nonempty ∧ s.card ≤ 4) ∧ ∀ v w, M.lt v w ↔ v < w := by
  refine ⟨sphere, fun s => Iff.rfl, fun v w => ⟨fun h => h.1, fun h => ⟨h, {v, w}, ?_⟩⟩⟩
  exact ⟨⟨Finset.insert_nonempty _ _, Finset.card_le_two.trans (by decide)⟩, by simp, by simp⟩

/-- The full tetrahedron is not one: its triangles belong to one tetrahedron only. -/
theorem not_exists_tetrahedron :
    ¬ ∃ M : OrientedSingularManifold (Fin 4), ∀ s, s.Nonempty → s ∈ M.faces := by
  rintro ⟨M, hM⟩
  refine not_isSingularManifold_skeleton_of_card_eq_four (V := Fin 4) (by simp) ?_
  have : M.toPreAbstractSimplicialComplex = skeleton (Fin 4) 3 := by
    ext s
    exact ⟨fun h => ⟨(M.isRelLowerSet_faces h).1, Finset.card_le_univ s⟩, fun h => hM s h.1⟩
  exact this ▸ M.isSingularManifold

end Published2.OrientedSingularManifold.Sanity
