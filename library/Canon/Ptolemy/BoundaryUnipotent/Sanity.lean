import Canon.Ptolemy.BoundaryUnipotent
import Canon.Lemmas.Ptolemy.BoundaryUnipotentConjugator
import Canon.Lemmas.Ptolemy.BoundaryUnipotentElements
import Canon.Lemmas.Ptolemy.BoundaryUnipotentRepresentatives
import Canon.Lemmas.Ptolemy.SymPowerUnipotent
import Canon.HT.Witnesses.AlgebraicTopology.EilenbergMacLane.KG1
import Canon.Lemmas.Gauge.CheegerChernSimons.PuncturedHalfSpacePeripheral
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for unipotence on a subspace

The group `N` has the expected members, the irreducible representations of `SL(2, ℂ)` preserve it,
and a matrix whose lower left minors do not vanish has a unique decomposition into a matrix on the
counter diagonal and two factors from `N`. On the whole circle the representation by a unitriangular
matrix is unipotent and the one by a diagonal matrix with entries `2, 1/2` is not, although every
representation is unipotent on a point; a conjugate of a unipotent representation is unipotent.
On a manifold with boundary, the half-space without its axis, the boundary component has a
non-trivial subgroup; a shear along its loop is boundary-unipotent and a diagonal matrix is not.
-/

noncomputable section

namespace Ptolemy.Sanity

open Matrix Gauge.PuncturedHalfSpace
open scoped Manifold

/-- The members of `N` are the upper triangular matrices with unit diagonal. -/
theorem mem_unipotentSubgroup_iff {n : ℕ} (a : SpecialLinearGroup (Fin n) ℂ) :
    a ∈ unipotentSubgroup n ↔
      (∀ i j, j < i → (a : Matrix (Fin n) (Fin n) ℂ) i j = 0) ∧
        ∀ i, (a : Matrix (Fin n) (Fin n) ℂ) i i = 1 := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨fun i j hij => b.2 hij, fun i => congrFun hb i⟩
  · rintro ⟨ht, hd⟩
    exact ⟨⟨a, fun i j hij => ht i j hij⟩, funext hd, rfl⟩

/-- An upper unitriangular matrix of size two. -/
def shear : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩

/-- A diagonal matrix of size two, which is not conjugate into `N`. -/
def stretch : SpecialLinearGroup (Fin 2) ℂ := ⟨!![2, 0; 0, 1 / 2], by simp [det_fin_two]⟩

/-- The transpose of the shear. -/
def lowerShear : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩

/-- The shear lies in `N`; the diagonal matrix and the lower shear do not. -/
theorem unipotentSubgroup_two :
    shear ∈ unipotentSubgroup 2 ∧ stretch ∉ unipotentSubgroup 2 ∧
      lowerShear ∉ unipotentSubgroup 2 := by
  simp only [mem_unipotentSubgroup_iff, Fin.forall_fin_two]
  refine ⟨by simp [shear], by simp [stretch], by simp [lowerShear]⟩

/-- The irreducible representation of `SL(2, ℂ)` of dimension `n` maps `N` into `N`. -/
theorem symPowerRep_mem_unipotentSubgroup (n : ℕ) {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : g ∈ unipotentSubgroup 2) : symPowerRep n g ∈ unipotentSubgroup n := by
  rw [mem_unipotentSubgroup_iff] at hg
  have h0 : g.1 = !![1, g.1 0 1; 0, 1] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact hg.2 0
    · rfl
    · exact hg.1 1 0 Fin.zero_lt_one
    · exact hg.2 1
  have he (i j : Fin n) (h : j ≤ i) :
      (symPowerRep n g).1 i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    rw [coe_symPowerRep, h0]
    exact symPowerExtension_shear_apply n _ h
  exact (mem_unipotentSubgroup_iff _).2 ⟨fun i j h => (he i j h.le).trans (one_apply_ne h.ne'),
    fun i => (he i i le_rfl).trans (one_apply_eq i)⟩

/-- An upper triangular matrix with ones on the diagonal is the matrix of an element of `N`. -/
theorem exists_mem_unipotentSubgroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (ht : ∀ i j, j < i → A i j = 0) (hd : ∀ i, A i i = 1) : ∃ a ∈ unipotentSubgroup n, a.1 = A :=
  ⟨⟨A, (det_of_isUpperTriangular fun i j h => ht i j h).trans
    (Finset.prod_eq_one fun i _ => hd i)⟩, (mem_unipotentSubgroup_iff _).2 ⟨ht, hd⟩, rfl⟩

/-- If the lower left minors of `A` do not vanish, some `y` in `N` makes `A y` vanish below the
counter diagonal. -/
theorem exists_mul_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ (k : ℕ) (hk : k ≤ n),
      (A.submatrix (fun i => (Fin.castLE hk i).rev) (Fin.castLE hk)).det ≠ 0) :
    ∃ y ∈ unipotentSubgroup n, ∀ i j, i < j → (A * y.1) i.rev j = 0 := by
  let B (j : Fin n) := A.submatrix (fun i => (Fin.castLE j.2.le i).rev) (Fin.castLE j.2.le)
  let v (j : Fin n) : Fin j → ℂ := (B j)⁻¹ *ᵥ fun i => -A (Fin.castLE j.2.le i).rev j
  let V : Matrix (Fin n) (Fin n) ℂ := .of fun i j => if h : i < j then v j ⟨i, h⟩ else 0
  have hV (i j : Fin n) (h : j ≤ i) : V i j = 0 := dif_neg h.not_gt
  obtain ⟨y, hy, hyV⟩ := exists_mem_unipotentSubgroup (A := V + 1)
    (fun i j h => by rw [Matrix.add_apply, hV i j h.le, one_apply_ne h.ne', add_zero])
    (fun i => by rw [Matrix.add_apply, hV i i le_rfl, one_apply_eq, zero_add])
  refine ⟨y, hy, fun i j h => ?_⟩
  have hB : (B j *ᵥ v j) ⟨i, h⟩ = -A i.rev j := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hA j j.2.le)), one_mulVec]
    rfl
  rw [hyV, mul_add, mul_one, Matrix.add_apply]
  refine eq_neg_iff_add_eq_zero.1 (Eq.trans ?_ hB)
  refine (Fintype.sum_of_injective (Fin.castLE j.2.le) (Fin.castLE_injective j.2.le) _ _
    (fun k hk => ?_) fun k => ?_).symm
  · exact (congrArg _ (hV k j (not_lt.1 fun h => hk ⟨⟨k, h⟩, rfl⟩))).trans (mul_zero _)
  · have hk : V (Fin.castLE j.2.le k) j = v j k := dif_pos (c := Fin.castLE j.2.le k < j) k.2
    exact congrArg (A i.rev (Fin.castLE j.2.le k) * ·) hk.symm

/-- Only trivial elements of `N` carry one invertible matrix on the counter diagonal to another. -/
theorem eq_one_of_mul_eq {n : ℕ} {u w : SpecialLinearGroup (Fin n) ℂ} (hu : u ∈ unipotentSubgroup n)
    (hw : w ∈ unipotentSubgroup n) {Q Q' : Matrix (Fin n) (Fin n) ℂ} (hd : Q.det ≠ 0)
    (hQ : ∀ i j, i ≠ j → Q i j.rev = 0) (hQ' : ∀ i j, i ≠ j → Q' i j.rev = 0)
    (h : u.1 * Q = Q' * w.1) : u = 1 ∧ w = 1 := by
  rw [mem_unipotentSubgroup_iff] at hu hw
  have h1 (i j : Fin n) : u.1 i j * Q j j.rev = Q' i i.rev * w.1 i.rev j.rev := by
    have e := congrFun (congrFun h i) j.rev
    rw [mul_apply, mul_apply, Finset.sum_eq_single j (fun k _ hk => by rw [hQ k j hk, mul_zero])
      (by simp), Finset.sum_eq_single i.rev (fun k _ hk => ?_) (by simp)] at e
    · exact e
    · rw [← k.rev_rev, hQ' i k.rev fun h => hk (by rw [h, k.rev_rev]), zero_mul]
  have h2 (i : Fin n) : Q i i.rev ≠ 0 := fun h0 => hd (det_eq_zero_of_row_eq_zero i fun j => by
    rw [← j.rev_rev]
    obtain rfl | hij := eq_or_ne i j.rev
    · exact h0
    · exact hQ i j.rev hij)
  have h3 (i : Fin n) : Q i i.rev = Q' i i.rev := by
    have := h1 i i
    rwa [hu.2, hw.2, one_mul, mul_one] at this
  have h4 (i j : Fin n) (hij : i ≠ j) : u.1 i j = 0 ∧ w.1 i.rev j.rev = 0 := by
    have e := h1 i j
    obtain hlt | hlt := hij.lt_or_gt
    · have h5 := hw.1 i.rev j.rev (Fin.rev_lt_rev.2 hlt)
      rw [h5, mul_zero] at e
      exact ⟨(mul_eq_zero.1 e).resolve_right (h2 j), h5⟩
    · have h5 := hu.1 i j hlt
      rw [h5, zero_mul] at e
      exact ⟨h5, (mul_eq_zero.1 e.symm).resolve_left (h3 i ▸ h2 i)⟩
  constructor <;> refine Subtype.ext (Matrix.ext fun i j => ?_) <;>
    obtain rfl | hij := eq_or_ne i j
  · simpa using hu.2 i
  · simpa [hij] using (h4 i j hij).1
  · simpa using hw.2 i
  · simpa [hij] using (h4 i.rev j.rev (Fin.rev_injective.ne hij)).2

/-- A matrix whose lower left minors do not vanish is `x q y⁻¹` for unique `x` and `y` in `N` and a
matrix `q` that vanishes off the counter diagonal. -/
theorem existsUnique_counterDiagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ (k : ℕ) (hk : k ≤ n),
      (A.submatrix (fun i => (Fin.castLE hk i).rev) (Fin.castLE hk)).det ≠ 0) :
    ∃! p : unipotentSubgroup n × unipotentSubgroup n,
      ∀ i j, i ≠ j → ((p.1.1⁻¹).1 * A * p.2.1.1) i j.rev = 0 := by
  have hd : A.det ≠ 0 := by
    have := hA n le_rfl
    rw [show A.submatrix (fun i => (Fin.castLE le_rfl i).rev) (Fin.castLE le_rfl) =
      A.submatrix Fin.revPerm id from rfl, det_permute] at this
    exact right_ne_zero_of_mul this
  obtain ⟨y, hy, hAy⟩ := exists_mul_eq_zero hA
  let S := (A * y.1).submatrix id Fin.revPerm
  have hS (i j : Fin n) (h : j < i) : S i j = 0 := by
    have := hAy i.rev j.rev (Fin.rev_lt_rev.2 h)
    rwa [Fin.rev_rev] at this
  have hSd : S.det ≠ 0 := by
    rw [det_permute', det_mul, y.2, mul_one]
    exact mul_ne_zero (by simp) hd
  rw [det_of_isUpperTriangular fun i j h => hS i j h, Finset.prod_ne_zero_iff] at hSd
  obtain ⟨x, hx, hxS⟩ := exists_mem_unipotentSubgroup (A := .of fun i j => S i j / S j j)
    (fun i j h => by simp [hS i j h]) (fun i => div_self (hSd i (Finset.mem_univ i)))
  have inv_mul (a : SpecialLinearGroup (Fin n) ℂ) : (a⁻¹).1 * a.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hx' : x.1 * diagonal (fun i => S i i) = S := Matrix.ext fun i j => by
    rw [mul_diagonal, hxS]
    exact div_mul_cancel₀ _ (hSd j (Finset.mem_univ j))
  have hq (i j : Fin n) (hij : i ≠ j) : ((x⁻¹).1 * A * y.1) i j.rev = 0 := by
    rw [mul_assoc, show ((x⁻¹).1 * (A * y.1)) i j.rev = ((x⁻¹).1 * S) i j from rfl, ← hx',
      ← mul_assoc, inv_mul, one_mul, diagonal_apply_ne _ hij]
  refine ⟨(⟨x, hx⟩, ⟨y, hy⟩), hq, fun p hp => ?_⟩
  have := eq_one_of_mul_eq (mul_mem (inv_mem p.1.2) hx) (mul_mem (inv_mem p.2.2) hy)
    (by rw [det_mul, det_mul, (x⁻¹).2, y.2, one_mul, mul_one]; exact hd) hq hp (by
      have h1 : (p.1.1⁻¹ * x).1 * ((x⁻¹).1 * A * y.1) = (p.1.1⁻¹).1 * A * y.1 := by
        rw [← mul_assoc, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_right]
      have h2 : (p.1.1⁻¹).1 * A * p.2.1.1 * (p.2.1⁻¹ * y).1 = (p.1.1⁻¹).1 * A * y.1 := by
        rw [mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
      exact h1.trans h2.symm)
  exact Prod.ext (Subtype.ext (inv_mul_eq_one.1 this.1)) (Subtype.ext (inv_mul_eq_one.1 this.2))

/-- The representation of the group of the circle that sends a generator to `a`. -/
def circleRep (a : SpecialLinearGroup (Fin 2) ℂ) :
    FundamentalGroup Circle 1 →* SpecialLinearGroup (Fin 2) ℂ :=
  (zpowersHom _ a).comp
    (HT.Witnesses.AlgebraicTopology.EilenbergMacLane.KG1.fundamentalGroupCircleEquiv 1).toMonoidHom

/-- The representation by the shear is unipotent on the whole circle. -/
theorem shear_isUnipotentOn :
    FundamentalGroup.IsUnipotentOn (Set.univ : Set Circle) (circleRep shear) :=
  fun _ _ => ⟨1, fun z _ => by
    simpa [circleRep] using (unipotentSubgroup 2).zpow_mem unipotentSubgroup_two.1 _⟩

/-- With respect to the whole space the subgroup is the whole group. -/
theorem mem_peripheralSubgroupB_univ {X : Type*} [TopologicalSpace X] (x : X)
    (z : FundamentalGroup X x) :
    z ∈ FundamentalGroup.peripheralSubgroupB (Set.univ : Set X) (⟨x, trivial⟩ : (Set.univ : Set X))
      (Path.refl x) := by
  obtain ⟨w, hw⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x)).surjective z
  refine ⟨w, ⟨(FundamentalGroup.map (⟨fun y => ⟨y, trivial⟩, continuous_id.subtype_mk _⟩ :
    C(X, (Set.univ : Set X))) x) w, ?_⟩, hw⟩
  obtain ⟨p⟩ := w
  rfl

/-- The representation by the diagonal matrix is not: the trace `5/2` is not `2`. -/
theorem stretch_not_isUnipotentOn :
    ¬ FundamentalGroup.IsUnipotentOn (Set.univ : Set Circle) (circleRep stretch) := by
  intro h
  obtain ⟨P, hP⟩ := h ⟨1, trivial⟩ (Path.refl 1)
  let e := HT.Witnesses.AlgebraicTopology.EilenbergMacLane.KG1.fundamentalGroupCircleEquiv 1
  have := hP _ (mem_peripheralSubgroupB_univ 1 (e.symm (Multiplicative.ofAdd 1)))
  rw [show circleRep stretch (e.symm (Multiplicative.ofAdd 1)) = stretch by simp [circleRep, e],
    mem_unipotentSubgroup_iff] at this
  have tr := congrArg₂ (· + ·) (this.2 0) (this.2 1)
  simp only [Matrix.SpecialLinearGroup.coe_mul] at tr
  rw [← trace_fin_two, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
    mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul] at tr
  simp [stretch, trace_fin_two] at tr
  norm_num at tr

/-- Only the subspace matters: nothing is asked of the empty subspace, even of a
representation that is not unipotent on the whole space. -/
theorem isUnipotentOn_empty {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ}
    (ρ : FundamentalGroup X x →* SpecialLinearGroup (Fin n) ℂ) :
    FundamentalGroup.IsUnipotentOn (∅ : Set X) ρ :=
  fun a => a.2.elim

/-- Nothing is asked at the points that no path joins to the base point: on a component without the
base point every representation is unipotent. -/
theorem isUnipotentOn_of_not_joined {X : Type*} [TopologicalSpace X] {A : Set X} {x : X} {n : ℕ}
    (hA : ∀ a ∈ A, ¬ Joined a x) (ρ : FundamentalGroup X x →* SpecialLinearGroup (Fin n) ℂ) :
    FundamentalGroup.IsUnipotentOn A ρ :=
  fun a γ => (hA a a.2 ⟨γ⟩).elim

/-- On a point every representation is unipotent, even one that is not on the whole space: only
the loops in the subspace are asked about. -/
theorem isUnipotentOn_singleton {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ}
    (ρ : FundamentalGroup X x →* SpecialLinearGroup (Fin n) ℂ) :
    FundamentalGroup.IsUnipotentOn ({x} : Set X) ρ := fun a γ => by
  refine ⟨1, ?_⟩
  rintro z ⟨-, ⟨w, rfl⟩, rfl⟩
  have h1 : w = 1 := by
    obtain ⟨p⟩ := w
    exact congrArg (Quotient.mk _) (show p = Path.refl a by
      ext t; rw [Set.mem_singleton_iff.1 (p t).2, Set.mem_singleton_iff.1 (Path.refl a t).2])
  simp only [h1, map_one, inv_one, mul_one]
  exact one_mem _

/-- The notion is unchanged by conjugation. -/
theorem isUnipotentOn_conj {X : Type*} [TopologicalSpace X] {A : Set X} {x : X} {n : ℕ}
    {ρ : FundamentalGroup X x →* SpecialLinearGroup (Fin n) ℂ}
    (h : FundamentalGroup.IsUnipotentOn A ρ) (Q : SpecialLinearGroup (Fin n) ℂ) :
    FundamentalGroup.IsUnipotentOn A ((MulAut.conj Q).toMonoidHom.comp ρ) := fun a γ => by
  obtain ⟨P, hP⟩ := h a γ
  exact ⟨Q * P, fun z hz => by simpa [mul_assoc] using hP z hz⟩

/-- The boundary of the punctured half-space has a non-trivial peripheral subgroup. -/
theorem peripheralSubgroupB_boundary_ne_bot :
    FundamentalGroup.peripheralSubgroupB ((𝓡∂ 3).boundary Gauge.PuncturedHalfSpace)
      ⟨point 0, point_mem_boundary 0⟩ (Path.refl (point 0)) ≠ ⊥ := fun h =>
  loop_class_ne_one (Subgroup.mem_bot.1 (h ▸ loop_mem_peripheralSubgroupB))

/-- On a manifold with boundary the shear along the boundary loop is boundary-unipotent and the
diagonal matrix is not. -/
theorem isUnipotentOn_boundary_puncturedHalfSpace :
    FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary Gauge.PuncturedHalfSpace) shearRep ∧
      ¬ FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary Gauge.PuncturedHalfSpace) stretchRep := by
  refine ⟨fun a γ => ⟨1, fun z _ => ?_⟩, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := shearRep_mem_zpowers z
    rw [inv_one, one_mul, mul_one, ← hk]
    exact Subgroup.zpow_mem _ (by
      simpa [Gauge.PuncturedHalfSpace.unipotentShear, shear] using unipotentSubgroup_two.1) k
  · obtain ⟨P, hP⟩ := h ⟨point 0, point_mem_boundary 0⟩ (Path.refl _)
    have := hP _ loop_mem_peripheralSubgroupB
    rw [stretchRep_loop, mem_unipotentSubgroup_iff] at this
    have tr := congrArg₂ (· + ·) (this.2 0) (this.2 1)
    simp only [Matrix.SpecialLinearGroup.coe_mul] at tr
    rw [← trace_fin_two, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul] at tr
    simp [Gauge.PuncturedHalfSpace.stretch, trace_fin_two] at tr
    norm_num at tr

/-- For a path connected `A`, such as the torus bounding a knot exterior, a single peripheral
subgroup decides unipotence: any point of `A` and any path from it to the base point will do. -/
theorem isUnipotentOn_iff_one_subgroup {X : Type*} [TopologicalSpace X] {A : Set X} {x : X}
    [PathConnectedSpace A] {n : ℕ} (ρ : FundamentalGroup X x →* SpecialLinearGroup (Fin n) ℂ)
    (a : A) (γ : Path (a : X) x) :
    FundamentalGroup.IsUnipotentOn A ρ ↔ ∃ P : SpecialLinearGroup (Fin n) ℂ,
      ∀ z ∈ FundamentalGroup.peripheralSubgroupB A a γ,
        P⁻¹ * ρ z * P ∈ Ptolemy.unipotentSubgroup n := by
  rw [FundamentalGroup.isUnipotentOn_iff_of_representatives ρ (fun _ : Unit => a) (fun _ => γ)
    fun b _ => ⟨(), PathConnectedSpace.joined a b⟩]
  exact ⟨fun h => h (), fun h _ => h⟩

open Surface.PointPush in
/-- The conjugate of `N` depends on the path: in the plane without `0` and `1` some representation
is unipotent on the part around `0`, although no single conjugate of `N` contains the images of all
the subgroups of this part. -/
theorem exists_isUnipotentOn_forall_conjugator :
    ∃ ρ : FundamentalGroup ↥twicePuncturedPlane pantsBase →* SpecialLinearGroup (Fin 2) ℂ,
      FundamentalGroup.IsUnipotentOn pantsLeft ρ ∧ ∀ P : SpecialLinearGroup (Fin 2) ℂ,
        ∃ (a : pantsLeft) (γ : Path (a : ↥twicePuncturedPlane) pantsBase),
          ∃ z ∈ FundamentalGroup.peripheralSubgroupB pantsLeft a γ,
            P⁻¹ * ρ z * P ∉ unipotentSubgroup 2 :=
  FundamentalGroup.exists_isUnipotentOn_forall_conjugator

/-- A representation is unipotent on a subspace exactly when each element of each of the subgroups
goes to a unipotent matrix. -/
theorem isUnipotentOn_iff_isNilpotent {X : Type*} [TopologicalSpace X] {A : Set X} {x : X} {n : ℕ}
    (ρ : FundamentalGroup X x →* SpecialLinearGroup (Fin n) ℂ) :
    FundamentalGroup.IsUnipotentOn A ρ ↔ ∀ (a : A) (γ : Path (a : X) x),
      ∀ z ∈ FundamentalGroup.peripheralSubgroupB A a γ,
        IsNilpotent ((ρ z : Matrix (Fin n) (Fin n) ℂ) - 1) :=
  FundamentalGroup.isUnipotentOn_iff_isNilpotent ρ

end Ptolemy.Sanity

end
