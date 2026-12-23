import Canon.Published3.Topology.IsolatedFixedPoints
import Mathlib.Data.Int.Order.Units

/-!
# Tests for locally linear actions with isolated fixed points

* The points of `P` are fixed, and they are the only fixed points of every element other than the
  unit; they are isolated.
* An orthogonal action that is free away from the origin has the origin as its isolated fixed point;
  the multiplication by `-1`.
* Non-examples: a reflection in a hyperplane, whose fixed points are not isolated, and a trivial
  action.
-/

namespace Published3.IsLocallyLinearWithFixedPoints.Sanity

variable {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M] {n : ℕ} {P : Set M}

/-- The group fixes every point of `P`. -/
theorem smul_eq_self (h : IsLocallyLinearWithFixedPoints G n P) {x : M} (hx : x ∈ P) (g : G) :
    g • x = x := by
  obtain ⟨e, ρ, he, h0, hρ⟩ := h.linear x hx
  have hxe : x ∈ e.source := (he.symm ▸ Set.mem_singleton x : x ∈ e.source ∩ P).1
  apply e.injOn (hρ g x hxe).1 hxe
  rw [(hρ g x hxe).2, h0, map_zero]

/-- The fixed points of every element other than the unit are exactly the points of `P`. -/
theorem fixedBy_eq (h : IsLocallyLinearWithFixedPoints G n P) {g : G} (hg : g ≠ 1) :
    MulAction.fixedBy M g = P := by
  ext x
  refine ⟨fun hx => ?_, fun hx => smul_eq_self h hx g⟩
  by_contra hP
  exact hg (h.free x hP g hx)

/-- The points of `P` are isolated. -/
theorem exists_isOpen (h : IsLocallyLinearWithFixedPoints G n P) {x : M} (hx : x ∈ P) :
    ∃ U : Set M, IsOpen U ∧ U ∩ P = {x} := by
  obtain ⟨e, -, he, -⟩ := h.linear x hx
  exact ⟨e.source, e.open_source, he⟩

/-- Without fixed points the condition says that the action is free and continuous. -/
theorem empty_iff : IsLocallyLinearWithFixedPoints G n (∅ : Set M) ↔
    (∀ g : G, Continuous fun x : M => g • x) ∧ ∀ (x : M) (g : G), g • x = x → g = 1 :=
  ⟨fun h => ⟨h.continuous_smul, fun x => h.free x (Set.notMem_empty x)⟩,
    fun h => ⟨h.1, fun x hx => absurd hx (Set.notMem_empty x), fun x _ => h.2 x⟩⟩

/-- **Orthogonal actions.** A group of orthogonal maps in which only the unit fixes a vector other
than zero acts with the origin as its isolated fixed point. The quotient is the cone over a
spherical space form. -/
theorem of_orthogonal [MulAction G (EuclideanSpace ℝ (Fin n))]
    (ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hρ : ∀ g v, g • v = ρ g v) (hfree : ∀ g v, v ≠ 0 → ρ g v = v → g = 1) :
    IsLocallyLinearWithFixedPoints G n ({0} : Set (EuclideanSpace ℝ (Fin n))) where
  continuous_smul g := by
    simp_rw [hρ]
    exact (ρ g).continuous
  linear := by
    rintro x rfl
    exact ⟨OpenPartialHomeomorph.refl _, ρ, Set.univ_inter _, rfl, fun g y _ =>
      ⟨Set.mem_univ _, hρ g y⟩⟩
  free x hx g hg := hfree g x hx ((hρ g x).symm.trans hg)

/-- **The two signs.** The group `{1, -1}` acts on `ℝ⁴` with the origin as its only fixed point, and
no other set is possible. -/
theorem sign_iff (P : Set (EuclideanSpace ℝ (Fin 4))) :
    IsLocallyLinearWithFixedPoints ℤˣ 4 P ↔ P = {0} := by
  have hne : ∀ v : EuclideanSpace ℝ (Fin 4), (-1 : ℤˣ) • v = v → v = 0 := fun v h => by
    have h1 : -v = v := by rwa [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul] at h
    have h2 : (2 : ℝ) • v = 0 := by rw [two_smul, ← sub_neg_eq_add, h1, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  constructor
  · intro h
    rw [← fixedBy_eq h (g := -1) (by decide)]
    ext v
    exact ⟨hne v, fun hv => by rw [hv]; exact smul_zero _⟩
  · rintro rfl
    let ρ : ℤˣ →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :=
      { toFun := fun g => if g = 1 then 1 else LinearIsometryEquiv.neg ℝ
        map_one' := rfl
        map_mul' := fun g h => by
          ext v : 1
          rcases Int.units_eq_one_or g with rfl | rfl <;>
            rcases Int.units_eq_one_or h with rfl | rfl <;> simp }
    have hρ : ∀ (g : ℤˣ) (v : EuclideanSpace ℝ (Fin 4)), g • v = ρ g v := fun g v => by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [one_smul, map_one]
        rfl
      · rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
        have h1 : ρ (-1) = LinearIsometryEquiv.neg ℝ := by
          change (if (-1 : ℤˣ) = 1 then 1 else LinearIsometryEquiv.neg ℝ) = _
          exact if_neg (by decide)
        rw [h1]
        rfl
    refine of_orthogonal ρ hρ fun g v hv hg => ?_
    rcases Int.units_eq_one_or g with rfl | rfl
    · rfl
    · exact absurd (hne v ((hρ _ v).trans hg)) hv

/-- The Galois group of `ℂ` over `ℝ` does not act in this way on the plane: the fixed points of the
complex conjugation, a reflection, are not isolated. -/
theorem not_conj (P : Set ℂ) : ¬ IsLocallyLinearWithFixedPoints (ℂ ≃ₐ[ℝ] ℂ) 2 P := by
  intro h
  have h1 : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := fun h => by
    have := congrArg (fun f : ℂ ≃ₐ[ℝ] ℂ => (f Complex.I).im) h
    norm_num at this
  have h2 : ∀ r : ℝ, (r : ℂ) ∈ P := fun r => by
    rw [← fixedBy_eq h h1]
    exact Complex.conj_ofReal r
  obtain ⟨U, hU, hUP⟩ := exists_isOpen h (h2 0)
  have h3 : IsOpen ((fun r : ℝ => (r : ℂ)) ⁻¹' U) := hU.preimage Complex.continuous_ofReal
  have h4 : (fun r : ℝ => (r : ℂ)) ⁻¹' U = {0} := by
    ext r
    constructor
    · intro hr
      have h5 : (r : ℂ) ∈ ({((0 : ℝ) : ℂ)} : Set ℂ) := hUP ▸ ⟨hr, h2 r⟩
      exact Complex.ofReal_injective h5
    · rintro rfl
      exact (hUP.symm ▸ Set.mem_singleton _ : ((0 : ℝ) : ℂ) ∈ U ∩ P).1
  rw [h4] at h3
  exact not_isOpen_singleton (0 : ℝ) h3

/-- All permutations of three points: no point is fixed by all of them, but the action is not free.
-/
theorem not_perm : ¬ IsLocallyLinearWithFixedPoints (Equiv.Perm (Fin 3)) 0 (∅ : Set (Fin 3)) := by
  intro h
  exact absurd (h.free 0 (Set.notMem_empty _) (Equiv.swap 1 2) (by decide)) (by decide)

/-- The action has to be continuous: the negation of propositions has no fixed point, but it is not
continuous for the Sierpiński topology, in which only the set of the true proposition is open
besides the trivial ones. -/
theorem not_sierpinski :
    ¬ IsLocallyLinearWithFixedPoints (Equiv.Perm Prop) 0 (∅ : Set Prop) := by
  intro h
  have h1 : Continuous fun p : Prop => ¬ p :=
    h.continuous_smul ⟨Not, Not, fun p => propext not_not, fun p => propext not_not⟩
  have h2 : {p : Prop | ¬ p} ∈ nhds False := (continuous_Prop.1 h1).mem_nhds not_false
  rw [nhds_false, Filter.mem_top] at h2
  exact (h2 ▸ Set.mem_univ True : True ∈ {p : Prop | ¬ p}) trivial

end Published3.IsLocallyLinearWithFixedPoints.Sanity
