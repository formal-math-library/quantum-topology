import Canon.Coxeter.ArtinOrbitSpace
import Canon.Lemmas.Coxeter.Deligne.Arrangement
import Canon.Published3.Coxeter.ChamberStar

/-!
# Tests for the subsets given by the fundamental chamber

* The value of a linear form at a root, and the linear forms fixed by a reflection.
* The open set of the chamber lies in the complement of the arrangement, is open, and its translates
  cover the complement, for a finite Coxeter group.
* The fundamental domain meets every orbit of a finite Coxeter group in exactly one point.
* Both sets in type `A₁`.
-/

namespace Published3.Coxeter.ChamberStarSanity

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)

/-- The value of a linear form at the root `w⁻¹ e_s` is the value of its translate by `w` at the
simple root `e_s`. -/
theorem dotProduct_root (f : B → ℝ) (w : M.Group) (s : B) :
    f ⬝ᵥ root M w⁻¹ s = M.dualTitsRepresentation w f s := by
  rw [M.dualTitsRepresentation_apply, dotProduct]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm]
  congr 1
  unfold root CoxeterMatrix.root
  congr!

/-- A root vanishes on `f` exactly when its reflection fixes `f`. -/
theorem dualTitsRepresentation_eq_self_iff (f : B → ℝ) (w : M.Group) (s : B) :
    M.dualTitsRepresentation (w * M.simple s * w⁻¹) f = f ↔ f ⬝ᵥ root M w s = 0 := by
  have h1 : f ⬝ᵥ root M w s = M.dualTitsRepresentation w⁻¹ f s := by
    rw [← dotProduct_root, inv_inv]
  have h2 : ∀ g, M.dualTitsRepresentation (M.simple s) g = g ↔ g s = 0 := by
    intro g
    constructor
    · intro h
      have := congrFun h s
      rw [CoxeterMatrix.dualTitsRepresentation_simple_apply'] at this
      simp [CoxeterMatrix.geometricCartanMatrix_self] at this
      linarith
    · intro h
      funext t
      rw [CoxeterMatrix.dualTitsRepresentation_simple_apply', h]
      simp
  rw [h1, ← h2, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  constructor
  · intro h
    have := congrArg (M.dualTitsRepresentation w⁻¹) h
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
  · intro h
    rw [h, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

/-- A root `w⁻¹ e_s` is positive exactly when `s` is not a left descent of `w`. -/
theorem nonneg_root_iff (w : M.Group) (s : B) :
    0 ≤ root M w⁻¹ s ↔ ¬M.toCoxeterSystem.IsLeftDescent w s := by
  have h : root M w⁻¹ s = M.root w s := by
    unfold root CoxeterMatrix.root
    congr!
  rw [h]
  exact ⟨fun h0 hd => M.root_ne_zero w s (le_antisymm (M.root_nonpos w s hd) h0),
    M.root_nonneg w s⟩

/-- The open set of the chamber, in terms of the group elements. -/
theorem mem_chamberStar_iff (p : (B → ℝ) × (B → ℝ)) :
    p ∈ chamberStar M ↔ ∀ w s, ¬M.toCoxeterSystem.IsLeftDescent w s →
      M.dualTitsRepresentation w p.1 s = 0 → 0 < M.dualTitsRepresentation w p.2 s := by
  constructor
  · intro hp w s hd h0
    rw [← dotProduct_root] at h0 ⊢
    exact hp _ ⟨_, _, rfl⟩ ((nonneg_root_iff M w s).2 hd) h0
  · rintro hp _ ⟨w, s, rfl⟩ hβ h0
    rw [← inv_inv w] at hβ h0 ⊢
    rw [dotProduct_root] at h0 ⊢
    exact hp _ _ ((nonneg_root_iff M _ _).1 hβ) h0

private theorem chamberStar_eq : chamberStar M = M.chamberStar := by
  ext p
  rw [mem_chamberStar_iff]
  exact forall₃_congr fun w s _ => ⟨fun h => or_iff_not_imp_left.2 fun h0 => h (not_not.1 h0),
    fun h h0 => h.resolve_left (not_not.2 h0)⟩

omit [Fintype B] [DecidableEq B] in
private theorem fundamentalDomain_eq : fundamentalDomain B = CoxeterMatrix.fundamentalPairs := by
  ext p
  refine forall_congr' fun s => ⟨fun h => ?_, ?_⟩
  · rcases h.1.lt_or_eq with h0 | h0
    · exact .inl h0
    · exact .inr ⟨h0.symm, h.2 h0.symm⟩
  · rintro (h | ⟨h, h'⟩)
    · exact ⟨h.le, fun h0 => absurd h0 h.ne'⟩
    · exact ⟨h.ge, fun _ => h'⟩

/-- A point off the complexified hyperplanes is one at which no root vanishes on both parts. -/
private theorem mem_complement {p : (B → ℝ) × (B → ℝ)}
    (hp : ∀ r, M.toCoxeterSystem.IsReflection r →
      ¬(M.dualTitsRepresentation r p.1 = p.1 ∧ M.dualTitsRepresentation r p.2 = p.2)) :
    p ∈ M.arrangementComplementDual := by
  intro w s h
  refine hp (w⁻¹ * M.simple s * w⁻¹⁻¹) ⟨w⁻¹, s, by rw [M.toCoxeterSystem_simple]⟩ ⟨?_, ?_⟩
  · rw [dualTitsRepresentation_eq_self_iff, dotProduct_root]
    exact h.1
  · rw [dualTitsRepresentation_eq_self_iff, dotProduct_root]
    exact h.2

/-- The open set of the chamber lies in the complement of the arrangement: no reflection fixes both
parts of one of its points. -/
theorem chamberStar_subset_complement {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ chamberStar M) {r : M.Group}
    (hr : M.toCoxeterSystem.IsReflection r) :
    ¬(M.dualTitsRepresentation r p.1 = p.1 ∧ M.dualTitsRepresentation r p.2 = p.2) := by
  obtain ⟨w, s, rfl⟩ := hr
  rw [M.toCoxeterSystem_simple, dualTitsRepresentation_eq_self_iff,
    dualTitsRepresentation_eq_self_iff, ← inv_inv w, dotProduct_root, dotProduct_root]
  exact M.chamberStar_subset (chamberStar_eq M ▸ hp) _ _

/-- The fundamental domain lies in the open set of the chamber. -/
theorem fundamentalDomain_subset : fundamentalDomain B ⊆ chamberStar M := by
  rw [fundamentalDomain_eq, chamberStar_eq]
  exact M.fundamentalPairs_subset

section Finite

variable [Finite M.Group]

/-- The open set of the chamber is open. -/
theorem isOpen_chamberStar : IsOpen (chamberStar M) := by
  rw [chamberStar_eq]
  exact M.isOpen_chamberStar

/-- Every point of the complement is carried into the fundamental domain by exactly one element of
the group. -/
theorem existsUnique_mem_fundamentalDomain {p : (B → ℝ) × (B → ℝ)}
    (hp : p ∈ M.tubeArrangementComplement) :
    ∃! w : M.Group, (M.dualTitsRepresentation w p.1, M.dualTitsRepresentation w p.2) ∈
      fundamentalDomain B := by
  rw [fundamentalDomain_eq]
  obtain ⟨u, hu⟩ := M.exists_pairAct_mem_fundamentalPairs (mem_complement M hp.2)
  refine ⟨u⁻¹, hu, fun v hv => ?_⟩
  have h : M.pairAct (v * u) (M.pairAct u⁻¹ p) = M.pairAct v p := by
    rw [← M.pairAct_mul, mul_assoc, mul_inv_cancel, mul_one]
  exact eq_inv_of_mul_eq_one_left (M.eq_one_of_pairAct_mem hu (h ▸ hv))

/-- The translates of the open set of the chamber cover the complement. -/
theorem exists_mem_chamberStar {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.tubeArrangementComplement) :
    ∃ w : M.Group, (M.dualTitsRepresentation w p.1, M.dualTitsRepresentation w p.2) ∈
      chamberStar M :=
  (existsUnique_mem_fundamentalDomain M hp).exists.imp fun _ h => fundamentalDomain_subset M h

end Finite

/-! ### Type `A₁` -/

/-- In type `A₁` the arrangement is the point `0` of the line, and the open set of the chamber is
the complex plane without the half-line of the `iy` with `y ≤ 0`. -/
theorem mem_chamberStar_typeA_one (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    p ∈ chamberStar (CoxeterMatrix.A 1) ↔ p.1 0 ≠ 0 ∨ 0 < p.2 0 := by
  have key : ∀ w : (CoxeterMatrix.A 1).Group, ∀ s : Fin 1,
      root (CoxeterMatrix.A 1) w s 0 = 1 ∨ root (CoxeterMatrix.A 1) w s 0 = -1 := by
    intro w s
    rw [Subsingleton.elim s 0]
    have h1 : root (CoxeterMatrix.A 1) 1 0 0 = 1 := by
      unfold root
      simp
    induction w using (CoxeterMatrix.A 1).toCoxeterSystem.simple_induction_left with
    | one => exact .inl h1
    | mul_simple_left w t ih =>
      have h : root (CoxeterMatrix.A 1) ((CoxeterMatrix.A 1).toCoxeterSystem.simple t * w) 0 0 =
          -root (CoxeterMatrix.A 1) w 0 0 := by
        unfold root
        rw [map_mul, Module.End.mul_apply, CoxeterMatrix.toCoxeterSystem_simple,
          CoxeterMatrix.titsRepresentation_simple_apply', Subsingleton.elim t 0]
        simp [CoxeterMatrix.geometricCartanMatrix_self]
        ring
      rw [h, neg_inj, neg_eq_iff_eq_neg]
      exact ih.symm
  constructor
  · intro hp
    refine or_iff_not_imp_left.2 fun h0 => ?_
    have h1 : root (CoxeterMatrix.A 1) 1 0 = fun _ => 1 := by
      funext s
      rw [Subsingleton.elim s 0]
      unfold root
      simp
    have h := hp (root _ 1 0) ⟨1, 0, rfl⟩
    rw [h1] at h
    simpa [dotProduct] using h (fun _ => zero_le_one) (by simpa [dotProduct] using h0)
  · rintro hp _ ⟨w, s, rfl⟩ hβ h0
    rcases key w s with h | h
    · simp [dotProduct, h] at h0 ⊢
      exact hp.resolve_left (not_not.2 h0)
    · exact absurd (hβ 0) (by simp [h])

/-- In type `A₁` the fundamental domain consists of the `x + iy` with `0 < x` and of the `iy` with
`0 < y`. -/
theorem mem_fundamentalDomain_one (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    p ∈ fundamentalDomain (Fin 1) ↔ 0 < p.1 0 ∨ p.1 0 = 0 ∧ 0 < p.2 0 := by
  rw [fundamentalDomain_eq]
  simp [CoxeterMatrix.fundamentalPairs, CoxeterMatrix.LexPos]

end Published3.Coxeter.ChamberStarSanity
