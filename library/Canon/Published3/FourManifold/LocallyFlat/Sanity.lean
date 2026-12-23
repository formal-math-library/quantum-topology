import Canon.Published3.FourManifold.LocallyFlat
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests of local flatness at a point

The graph of a continuous function is locally flat at each of its points, also at a corner, and a
coordinate plane of `ℝ⁴` is locally flat of dimension two. A subset is locally flat of full
dimension at its interior points, and only there, and it is locally flat of dimension zero at its
isolated points, and only there. No subset is locally flat of a dimension larger than that of the
manifold. A closed subset that is locally flat of one dimension at all its points is a proper
submanifold.
-/

namespace Published3

namespace LocallyFlatSanity

open TopManifold

/-- The plane with the graph of `g` moved to the first axis. -/
noncomputable def shear (g : ℝ → ℝ) (hg : Continuous g) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p 0, p 1 - g (p 0)]
  invFun p := !₂[p 0, p 1 + g (p 0)]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The graph of a continuous function is locally flat at each of its points. -/
theorem isLocallyFlatAt_graph (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    IsLocallyFlatAt 2 1 {p : EuclideanSpace ℝ (Fin 2) | p 1 = g (p 0)} !₂[t, g t] := by
  refine ⟨one_le_two, by simp, (shear g hg).toOpenPartialHomeomorph, Set.mem_univ _, ?_⟩
  ext q
  constructor
  · rintro ⟨p, ⟨-, hp⟩, rfl⟩
    refine ⟨Set.mem_univ _, fun i hi => ?_⟩
    fin_cases i
    · exact absurd hi (by simp)
    · simpa [shear] using sub_eq_zero.mpr hp
  · rintro ⟨-, hq⟩
    refine ⟨(shear g hg).symm q, ⟨Set.mem_univ _, ?_⟩, (shear g hg).apply_symm_apply q⟩
    have h1 : q 1 = 0 := hq 1 le_rfl
    simp [shear, h1]

/-- A subset of `ℝⁿ` is locally flat of dimension `n` exactly at its interior points. -/
theorem isLocallyFlatAt_self_iff {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : IsLocallyFlatAt n n C x ↔ x ∈ interior C := by
  have huniv : coordPlane n n = Set.univ :=
    Set.eq_univ_of_forall fun y i hi => absurd i.2 (not_lt.mpr hi)
  constructor
  · rintro ⟨-, -, Φ, hx, h⟩
    rw [huniv, Set.inter_univ] at h
    refine mem_interior.mpr ⟨Φ.source, fun y hy => ?_, Φ.open_source, hx⟩
    obtain ⟨z, ⟨hz, hzC⟩, e⟩ := h.ge (Φ.map_source hy)
    exact Φ.injOn hz hy e ▸ hzC
  · intro hx
    refine ⟨le_rfl, interior_subset hx, OpenPartialHomeomorph.ofSet (interior C) isOpen_interior,
      hx, ?_⟩
    rw [huniv, Set.inter_univ]
    ext y
    constructor
    · rintro ⟨z, ⟨hz, -⟩, rfl⟩
      exact hz
    · exact fun hy => ⟨y, ⟨hy, interior_subset hy⟩, rfl⟩

/-- A subset of `ℝⁿ` is locally flat of dimension zero exactly at its isolated points. -/
theorem isLocallyFlatAt_zero_iff {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsLocallyFlatAt n 0 C x ↔ ∃ U, IsOpen U ∧ U ∩ C = {x} := by
  have hzero : coordPlane n 0 = {0} := by
    ext y
    refine ⟨fun hy => ?_, ?_⟩
    · ext i
      exact hy i (Nat.zero_le _)
    · rintro rfl i -
      rfl
  constructor
  · rintro ⟨-, hxC, Φ, hx, h⟩
    rw [hzero] at h
    refine ⟨Φ.source, Φ.open_source, Set.Subset.antisymm (fun y hy => ?_) ?_⟩
    · have h1 : ∀ z ∈ Φ.source ∩ C, Φ z = 0 := fun z hz => (h.le ⟨z, hz, rfl⟩).2
      exact Φ.injOn hy.1 hx ((h1 y hy).trans (h1 x ⟨hx, hxC⟩).symm)
    · rintro _ rfl
      exact ⟨hx, hxC⟩
  · rintro ⟨U, hU, h⟩
    have hx : x ∈ U ∩ C := h ▸ rfl
    refine ⟨Nat.zero_le _, hx.2, (Homeomorph.subRight x).toOpenPartialHomeomorph.restrOpen U hU,
      ⟨trivial, hx.1⟩, ?_⟩
    rw [hzero]
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hzC⟩, rfl⟩
      obtain rfl : z = x := h.le ⟨hz.2, hzC⟩
      exact ⟨OpenPartialHomeomorph.map_source _ hz, sub_self _⟩
    · rintro ⟨-, rfl⟩
      exact ⟨x, ⟨⟨trivial, hx.1⟩, hx.2⟩, sub_self x⟩

/-- A plane in `ℝ⁴` is a surface that is locally flat at each of its points. -/
theorem isLocallyFlatAt_coordPlane {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ coordPlane 4 2) :
    IsLocallyFlatAt 4 2 (coordPlane 4 2) x :=
  ⟨by decide, hx, OpenPartialHomeomorph.refl _, Set.mem_univ _, Set.image_id _⟩

/-- The dimension of a locally flat subset is at most that of the manifold. -/
theorem not_isLocallyFlatAt_of_lt {M : Type*} [TopologicalSpace M] {n k : ℕ} (h : n < k) (C : Set M)
    (x : M) : ¬ IsLocallyFlatAt n k C x := fun hC => hC.1.not_gt h

/-- A non-empty closed subset that is locally flat of dimension `k` at all its points is a proper
submanifold of dimension `k`. -/
theorem isProperSubmanifold {M : Type*} [TopologicalSpace M] {n k : ℕ} [NeZero n] {C : Set M}
    (hC : IsClosed C) (hne : C.Nonempty) (h : ∀ x ∈ C, IsLocallyFlatAt n k C x) :
    IsProperSubmanifold n k C :=
  ⟨hne.elim fun x hx => (h x hx).1, hC, fun x hx => .inl (h x hx).2.2⟩

end LocallyFlatSanity

end Published3
