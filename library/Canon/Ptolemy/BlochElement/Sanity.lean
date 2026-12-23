import Canon.Ptolemy.BlochElement
import Canon.Ptolemy.CollapseSigns.Sanity
import Canon.Lemmas.Ptolemy.BlochCycle
import Canon.Lemmas.Ptolemy.FourTetrahedra
import Canon.RingTheory.KTheory.ExtendedBloch.Sanity
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the element of a Ptolemy assignment

The lens space `L(4, 1)` is a closed 3-cycle of four tetrahedra, and the regulator of the element of
its point with the cross-ratios `-1` is `π²` or `-π²` modulo `4π²`, according to the orientation.

A closed 3-cycle of an oriented compact manifold has one tuple of orientation signs, so its points
have one element each.  The element lies in the extended Bloch group, does not depend on the
logarithms, changes sign with the orientation and is the value of the homomorphism `λ` on chains of
Ptolemy cochains.  The symmetric power of a point for `2` is a point for `n`, with
`(n + 1).choose 3` times its element.  Whenever four regular ideal tetrahedra triangulate a manifold
the imaginary part of the regulator is their volume, and on the two tetrahedra that triangulate
`S¹ × S²` the element of every point is zero.

On the sixteen cells of the cross polytope with explicit edge weights the cross-ratios are `6/41`
and `35/41` and every subsimplex has one flattening.  Logarithms that differ at identified points
are not allowed.
-/

noncomputable section

namespace Ptolemy.BlochElementSanity

open scoped Manifold
open SixteenCell

/-- The sixteen cells with unchanged labels. -/
abbrev cells : TetrahedralGluing Cell := gluing fun _ => 1

/-- A product of the weights `5, 41, 2, 3, 1, 7` of the six edges. -/
noncomputable def edgeProduct {n : ℕ} (_ : Cell) (p : Index n) : ℂ :=
  5 ^ (p.1 0 * p.1 1) * 41 ^ (p.1 0 * p.1 2) * 2 ^ (p.1 0 * p.1 3) *
    3 ^ (p.1 1 * p.1 2) * 7 ^ (p.1 2 * p.1 3)

/-- The corresponding sum of real logarithms. -/
noncomputable def edgeLogarithm {n : ℕ} (_ : Cell) (p : Index n) : ℂ :=
  (p.1 0 * p.1 1 : ℕ) * Complex.log 5 + (p.1 0 * p.1 2 : ℕ) * Complex.log 41 +
    (p.1 0 * p.1 3 : ℕ) * Complex.log 2 + (p.1 1 * p.1 2 : ℕ) * Complex.log 3 +
      (p.1 2 * p.1 3 : ℕ) * Complex.log 7

/-- The same logarithms with the branch at `2` moved by `2πi` in every cell. -/
noncomputable def movedLogarithm {n : ℕ} (t : Cell) (p : Index n) : ℂ :=
  edgeLogarithm t p + (p.1 0 * p.1 3 : ℕ) * (2 * Real.pi * Complex.I)

/-- The product is a point of the variety. -/
theorem edgeProduct_mem (n : ℕ) : (edgeProduct (n := n)) ∈ variety cells n := by
  refine ⟨gluing_one_isOrdered, fun _ p => by simp [edgeProduct], fun f p q _ h => ?_,
    fun _ α => ?_⟩
  · obtain rfl : p = q := Subtype.ext (funext fun k => (h k).symm)
    rfl
  · simp [edgeProduct, SubsimplexIndex.point, mul_add, add_mul, pow_add]
    ring

/-- The sum of logarithms is a system of logarithms. -/
theorem edgeLogarithm_isLogarithm (n : ℕ) :
    IsLogarithm cells (edgeProduct (n := n)) (edgeLogarithm (n := n)) := by
  refine ⟨fun _ p => ?_, fun f p q _ h => ?_⟩
  · simp only [edgeLogarithm, edgeProduct, Complex.exp_add, Complex.exp_nat_mul]
    simp [Complex.exp_log]
  · obtain rfl : p = q := Subtype.ext (funext fun k => (h k).symm)
    rfl

/-- A branch moved in the same way on all cells is allowed. -/
theorem movedLogarithm_isLogarithm (n : ℕ) :
    IsLogarithm cells (edgeProduct (n := n)) (movedLogarithm (n := n)) := by
  refine ⟨fun t p => ?_, fun f p q _ h => ?_⟩
  · rw [movedLogarithm, Complex.exp_add, (edgeLogarithm_isLogarithm n).1, Complex.exp_nat_mul,
      Complex.exp_two_pi_mul_I, one_pow, mul_one]
  · obtain rfl : p = q := Subtype.ext (funext fun k => (h k).symm)
    rfl

/-- A branch moved on one cell alone is not allowed. -/
theorem moved_not_isLogarithm :
    ¬ IsLogarithm cells (edgeProduct (n := 2)) (fun t p => edgeLogarithm t p +
      if t = (fun _ => true) then 2 * Real.pi * Complex.I else 0) := by
  intro h
  have := h.2 (fun _ => true, 2) ⟨![1, 1, 0, 0], by decide⟩ ⟨![1, 1, 0, 0], by decide⟩ rfl
    (fun _ => rfl)
  have hne : (cells.partner ((fun _ => true : Cell), (2 : Fin 4))).1 ≠ fun _ => true := by decide
  simp [edgeLogarithm, hne, Real.pi_ne_zero] at this

/-- The two cross-ratios of a subsimplex. -/
theorem flattening_values (n : ℕ) (t : Cell) (α : SubsimplexIndex n) :
    Complex.exp (flattening cells (edgeProduct_mem n) (edgeLogarithm_isLogarithm n) t α).1.1
        = 6 / 41 ∧
      Complex.exp (flattening cells (edgeProduct_mem n) (edgeLogarithm_isLogarithm n) t α).1.2
        = 35 / 41 := by
  simp only [flattening, Complex.exp_sub, Complex.exp_add, (edgeLogarithm_isLogarithm n).1]
  constructor <;>
  · simp [edgeProduct, SubsimplexIndex.point, mul_add, add_mul, pow_add]
    field_simp
    norm_num

/-- With the moved branch the element of one cell is not zero, not even sixteen times. -/
theorem sixteen_simplexElement_ne_zero (t : Cell) :
    (16 : ℤ) • simplexElement cells (edgeProduct_mem 2) (movedLogarithm_isLogarithm 2) t ≠ 0 := by
  intro h
  have hu : (Finset.univ : Finset (SubsimplexIndex 2)) = {⟨![0, 0, 0, 0], by decide⟩} := by decide
  have h' := congrArg (fun x => exteriorPower.alternatingMapLinearEquiv
    ExtendedBlochSanity.areaForm (ExtendedBloch.nu x)) h
  simp only [simplexElement, hu, Finset.sum_singleton, map_zsmul, map_zero,
    ExtendedBlochSanity.nu_single, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at h'
  simp [ExtendedBlochSanity.areaForm, flattening, movedLogarithm, edgeLogarithm,
    SubsimplexIndex.point, Complex.log_im, Complex.log_re,
    Real.pi_ne_zero] at h'
  have h35 : Real.log 5 + Real.log 7 < Real.log 41 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

open Canon.Models Canon.Models.DoubledTetrahedron

section ClosedCycle

universe u v

variable {M : Type u} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M] {τ : Type v} [Fintype τ]
  {g : TetrahedralGluing τ} {h : g.space ≃ₜ BoundaryCollapse M}
  {o : Manifold.Orientation (𝓡∂ 3) M} {ε : τ → ℤ} {n : ℕ} {c ℓ ℓ' : τ → Index n → ℂ}

/-- A point of the variety of a closed 3-cycle of an oriented manifold has one element. -/
theorem existsUnique_blochElement (o : Manifold.Orientation (𝓡∂ 3) M)
    (h : g.space ≃ₜ BoundaryCollapse M) (hc : c ∈ variety g n) (hℓ : IsLogarithm g c ℓ) :
    ∃! x, ∃ (ε : τ → ℤ) (hε : HasCollapseSigns o g h ε), blochElement g hε hc hℓ = x := by
  obtain ⟨ε, hε, hu⟩ := CollapseSignsSanity.existsUnique_hasCollapseSigns o g h
  refine ⟨_, ⟨ε, hε, rfl⟩, ?_⟩
  rintro x ⟨ε', hε', rfl⟩
  obtain rfl := hu ε' hε'
  rfl

/-- The opposite orientation negates the element. -/
theorem blochElement_neg {ε' : τ → ℤ} (hε : HasCollapseSigns o g h ε)
    (hε' : HasCollapseSigns (-o) g h ε') (hc : c ∈ variety g n) (hℓ : IsLogarithm g c ℓ) :
    blochElement g hε' hc hℓ = -blochElement g hε hc hℓ := by
  obtain rfl := (CollapseSignsSanity.existsUnique_hasCollapseSigns (-o) g h).unique hε'
    (CollapseSignsSanity.neg_orientation hε)
  simp [blochElement]

/-- The element lies in the extended Bloch group and does not depend on the logarithms. -/
theorem blochElement_mem_and_eq (hε : HasCollapseSigns o g h ε) (hc : c ∈ variety g n)
    (hℓ : IsLogarithm g c ℓ) (hℓ' : IsLogarithm g c ℓ') :
    blochElement g hε hc hℓ ∈ ExtendedBloch.blochGroup ∧
      blochElement g hε hc hℓ = blochElement g hε hc hℓ' :=
  ⟨sum_simplexElement_mem_blochGroup g ε hc.1 (hε.partner_eq_neg hc.1) hc hℓ,
    sum_simplexElement_eq_of_isLogarithm g ε hc.1 (hε.partner_eq_neg hc.1) hc hℓ hℓ'⟩

end ClosedCycle

/-- Every point of a Ptolemy variety has logarithms: the principal ones agree at identified
points. -/
theorem log_isLogarithm {τ : Type} {g : TetrahedralGluing τ} {n : ℕ} {c : τ → Index n → ℂ}
    (hc : c ∈ variety g n) : IsLogarithm g c fun t p => Complex.log (c t p) :=
  ⟨fun t p => Complex.exp_log (hc.2.1 t p),
    fun f p q hp hq => congrArg Complex.log (hc.2.2.1 f p q hp hq)⟩

/-- A branch moved inside a face in one cell alone is not allowed. -/
theorem moved_face_not_isLogarithm :
    ¬ IsLogarithm cells (edgeProduct (n := 3)) (fun t p => edgeLogarithm t p +
      if t = (fun _ => true) ∧ ∀ i, p.1 i ≤ 1 then 2 * Real.pi * Complex.I else 0) := by
  intro h
  have := h.2 (fun _ => true, 0) ⟨![0, 1, 1, 1], by decide⟩ ⟨![0, 1, 1, 1], by decide⟩ rfl
    (fun _ => rfl)
  have hne : (cells.partner ((fun _ => true : Cell), (0 : Fin 4))).1 ≠ fun _ => true := by decide
  simp [edgeLogarithm, hne, Real.pi_ne_zero, Fin.forall_fin_succ] at this

section Values

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) 1 M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- Of two tetrahedra glued by the identity along all their faces one is counted positively and the
other negatively, in whatever manifold and orientation. -/
theorem blochElement_double {h : doubleGluing.space ≃ₜ BoundaryCollapse M} {ε : Fin 2 → ℤ}
    (hε : HasCollapseSigns o doubleGluing h ε) {n : ℕ} {c ℓ : Fin 2 → Index n → ℂ}
    (hc : c ∈ variety doubleGluing n) (hℓ : IsLogarithm doubleGluing c ℓ) :
    blochElement doubleGluing hε hc hℓ =
      ε 0 • (simplexElement doubleGluing hc hℓ 0 - simplexElement doubleGluing hc hℓ 1) := by
  have h1 : ε 1 = -ε 0 := by simpa [doubleGluing] using hε.partner_eq_neg hc.1 (0, 0)
  rw [blochElement, Fin.sum_univ_two, h1, neg_zsmul, zsmul_sub, sub_eq_add_neg]

/-- On the sixteen cells the signs cancel, so the element of the weights is zero, although that of
one cell is not. -/
theorem blochElement_sixteenCell {h : cells.space ≃ₜ BoundaryCollapse M} {ε : Cell → ℤ}
    (hε : HasCollapseSigns o cells h ε) (n : ℕ) :
    blochElement cells hε (edgeProduct_mem n) (movedLogarithm_isLogarithm n) = 0 := by
  have hflip : ∀ t, ε (flip 0 t) = -ε t := fun t => by
    simpa using (show ε (flip 0 t) * (-1) ^ 0 = -(ε t * (-1) ^ 0) from
      hε.partner_eq_neg gluing_one_isOrdered (t, 0))
  have hs : ∑ t, ε t = 0 := by
    have h2 : ∑ t, ε (flip 0 t) = ∑ t, ε t :=
      Equiv.sum_comp (Function.Involutive.toPerm (flip 0) (flip_flip 0)) ε
    simp only [hflip, Finset.sum_neg_distrib] at h2
    linarith
  have e : ∀ t, simplexElement cells (edgeProduct_mem n) (movedLogarithm_isLogarithm n) t =
      simplexElement cells (edgeProduct_mem n) (movedLogarithm_isLogarithm n) fun _ => true :=
    fun t => rfl
  rw [blochElement, Finset.sum_congr rfl fun t _ => congrArg (ε t • ·) (e t), ← Finset.sum_smul,
    hs, zero_smul]

/-! ### The triangulation of `S¹ × S²` by two tetrahedra -/

/-- The triangulation of `S¹ × S²` by two tetrahedra: in each the face opposite the vertex `3` is
glued to the face opposite the vertex `0` in the order of the vertices, and the two other faces are
glued to those of the other tetrahedron. -/
def circleSphere : TetrahedralGluing (Fin 2) where
  partner f := (if f.2 = 0 ∨ f.2 = 3 then f.1 else f.1.rev, ![3, 1, 2, 0] f.2)
  vertexMap f := if f.2 = 3 then finRotate 4 else if f.2 = 0 then (finRotate 4)⁻¹ else 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- A point of its variety has the same numbers on the two tetrahedra. -/
theorem circleSphere_eq {n : ℕ} {c : Fin 2 → Index n → ℂ} (hc : c ∈ variety circleSphere n)
    (p : Index n) : c 0 p = c 1 p := by
  induction h : p.1 1 + p.1 2 using Nat.strong_induction_on generalizing p with
  | _ m ih =>
    by_cases h1 : p.1 1 = 0
    · exact hc.2.2.1 (0, 1) p p h1 fun k => rfl
    by_cases h2 : p.1 2 = 0
    · exact hc.2.2.1 (0, 2) p p h2 fun k => rfl
    have hp := p.2.1
    rw [Fin.sum_univ_four] at hp
    let α : SubsimplexIndex n := ⟨![⟨p.1 0, by omega⟩, ⟨p.1 1 - 1, by omega⟩, ⟨p.1 2 - 1, by omega⟩,
      ⟨p.1 3, by omega⟩], by simp [Fin.sum_univ_four]; omega⟩
    have hα : α.point 1 2 (by decide) = p := Subtype.ext (funext fun k => by
      fin_cases k <;> simp [α, SubsimplexIndex.point] <;> omega)
    have e : ∀ i j (hij : i ≠ j), (i = 0 ∨ i = 3 ∨ j = 0 ∨ j = 3) →
        c 0 (α.point i j hij) = c 1 (α.point i j hij) := fun i j hij hne => ih _ (by
      rw [← h]
      revert hij hne
      fin_cases i <;> fin_cases j <;> simp [α, SubsimplexIndex.point] <;> omega) _ rfl
    have r0 := hc.2.2.2 0 α
    have r1 := hc.2.2.2 1 α
    rw [e 0 3 _ (by decide), e 0 1 _ (by decide), e 2 3 _ (by decide), e 0 2 _ (by decide),
      e 1 3 _ (by decide), ← r1, add_left_inj] at r0
    rw [← hα]
    exact mul_left_cancel₀ (hc.2.1 1 _) r0

/-- The logarithm `x` for the edges `01`, `12`, `23`, `y` for `02`, `13` and `z` for `03`. -/
def circleLogarithm (x y z : ℂ) {n : ℕ} (_ : Fin 2) (p : Index n) : ℂ :=
  (p.1 0 * p.1 1 + p.1 1 * p.1 2 + p.1 2 * p.1 3 : ℕ) * x +
    (p.1 0 * p.1 2 + p.1 1 * p.1 3 : ℕ) * y + (p.1 0 * p.1 3 : ℕ) * z

/-- These numbers are equal at identified points. -/
theorem circleLogarithm_glue (x y z : ℂ) {n : ℕ} (f : Fin 2 × Fin 4) (p q : Index n)
    (hp : p.1 f.2 = 0) (hq : ∀ k, q.1 (circleSphere.vertexMap f k) = p.1 k) :
    circleLogarithm x y z f.1 p = circleLogarithm x y z (circleSphere.partner f).1 q := by
  obtain ⟨t, a⟩ := f
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have h3 := hq 3
  fin_cases a
  · change q.1 3 = _ at h0
    change q.1 0 = _ at h1
    change q.1 1 = _ at h2
    change q.1 2 = _ at h3
    simp only [circleLogarithm, h0, h1, h2, h3, show p.1 0 = 0 from hp]
    simp
  · change q.1 0 = _ at h0
    change q.1 1 = _ at h1
    change q.1 2 = _ at h2
    change q.1 3 = _ at h3
    simp only [circleLogarithm, h0, h1, h2, h3]
  · change q.1 0 = _ at h0
    change q.1 1 = _ at h1
    change q.1 2 = _ at h2
    change q.1 3 = _ at h3
    simp only [circleLogarithm, h0, h1, h2, h3]
  · change q.1 1 = _ at h0
    change q.1 2 = _ at h1
    change q.1 3 = _ at h2
    change q.1 0 = _ at h3
    simp only [circleLogarithm, h0, h1, h2, h3, show p.1 3 = 0 from hp]
    simp

/-- If `exp x`, `exp y`, `exp z` satisfy the relation `z x + x ^ 2 = y ^ 2`, they give a point of
the variety with the flattening `(z + x - 2 y, 2 x - 2 y)` in all subsimplices of both tetrahedra. -/
theorem circleSphere_flattening {x y z : ℂ}
    (h : Complex.exp z * Complex.exp x + Complex.exp x ^ 2 = Complex.exp y ^ 2) (n : ℕ) :
    ∃ (hc : (fun t (p : Index n) => Complex.exp (circleLogarithm x y z t p)) ∈
        variety circleSphere n) (hℓ : IsLogarithm circleSphere _ (circleLogarithm x y z)),
      ∀ t α, (flattening circleSphere hc hℓ t α).1 = (z + x - 2 * y, 2 * x - 2 * y) := by
  have e : ∀ t (α : SubsimplexIndex n),
      circleLogarithm x y z t (α.point 0 3 (by decide)) +
            circleLogarithm x y z t (α.point 1 2 (by decide)) -
          circleLogarithm x y z t (α.point 0 2 (by decide)) -
          circleLogarithm x y z t (α.point 1 3 (by decide)) = z + x - 2 * y ∧
      circleLogarithm x y z t (α.point 0 1 (by decide)) +
            circleLogarithm x y z t (α.point 2 3 (by decide)) -
          circleLogarithm x y z t (α.point 0 2 (by decide)) -
          circleLogarithm x y z t (α.point 1 3 (by decide)) = 2 * x - 2 * y := fun t α => by
    constructor <;>
    · simp [circleLogarithm, SubsimplexIndex.point]
      ring
  have hE : Complex.exp (z + x - 2 * y) + Complex.exp (2 * x - 2 * y) = 1 := by
    rw [Complex.exp_sub, Complex.exp_sub, ← add_div, Complex.exp_add, two_mul, two_mul,
      Complex.exp_add, Complex.exp_add, ← sq, ← sq, h,
      div_self (pow_ne_zero 2 (Complex.exp_ne_zero y))]
  have hc : (fun t (p : Index n) => Complex.exp (circleLogarithm x y z t p)) ∈
      variety circleSphere n := by
    refine ⟨by unfold TetrahedralGluing.IsOrdered; decide, fun t p => Complex.exp_ne_zero _,
      fun f p q hp hq => congrArg Complex.exp (circleLogarithm_glue x y z f p q hp hq),
      fun t α => ?_⟩
    simp only [← Complex.exp_add]
    rw [eq_add_of_sub_eq (eq_add_of_sub_eq (e t α).1),
      eq_add_of_sub_eq (eq_add_of_sub_eq (e t α).2), add_assoc, add_assoc, Complex.exp_add,
      Complex.exp_add (2 * x - 2 * y), ← add_mul, hE, one_mul, add_comm]
  exact ⟨hc, ⟨fun _ _ => rfl, circleLogarithm_glue x y z⟩, fun t α => Prod.ext (e t α).1 (e t α).2⟩

/-- The element of every point is zero, for all `n`: the two tetrahedra have opposite signs, and the
subsimplices of one cancel those of the other. -/
theorem blochElement_circleSphere {h : circleSphere.space ≃ₜ BoundaryCollapse M} {ε : Fin 2 → ℤ}
    (hε : HasCollapseSigns o circleSphere h ε) {n : ℕ} {c ℓ : Fin 2 → Index n → ℂ}
    (hc : c ∈ variety circleSphere n) (hℓ : IsLogarithm circleSphere c ℓ) :
    blochElement circleSphere hε hc hℓ = 0 := by
  have hl := log_isLogarithm hc
  have e : simplexElement circleSphere hc hl 0 = simplexElement circleSphere hc hl 1 := by
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 2
    exact Subtype.ext (by simp only [flattening, circleSphere_eq hc])
  have h1 : ε 1 = -ε 0 :=
    neg_eq_iff_eq_neg.1 (by simpa [circleSphere] using hε.partner_eq_neg hc.1 (0, 1))
  rw [(blochElement_mem_and_eq hε hc hℓ hl).2, blochElement, Fin.sum_univ_two, h1, e, neg_zsmul,
    add_neg_cancel]

end Values

/-! ### Chains of Ptolemy cochains -/

/-- The Ptolemy cochains on one simplex of size `n`: nonzero numbers at its non-vertex integral
points that satisfy the Ptolemy relations. -/
abbrev Cochain (n : ℕ) : Type :=
  {c : Index n → ℂ // (∀ p, c p ≠ 0) ∧ ∀ α : SubsimplexIndex n,
    c (α.point 0 3 (by decide)) * c (α.point 1 2 (by decide)) +
        c (α.point 0 1 (by decide)) * c (α.point 2 3 (by decide)) =
      c (α.point 0 2 (by decide)) * c (α.point 1 3 (by decide))}

/-- The flattening of a subsimplex for the principal logarithms. -/
def cochainFlattening {n : ℕ} (c : Cochain n) (α : SubsimplexIndex n) : ExtendedBloch.Cover :=
  ⟨(Complex.log (c.1 (α.point 0 3 (by decide))) + Complex.log (c.1 (α.point 1 2 (by decide))) -
        Complex.log (c.1 (α.point 0 2 (by decide))) - Complex.log (c.1 (α.point 1 3 (by decide))),
      Complex.log (c.1 (α.point 0 1 (by decide))) + Complex.log (c.1 (α.point 2 3 (by decide))) -
        Complex.log (c.1 (α.point 0 2 (by decide))) -
        Complex.log (c.1 (α.point 1 3 (by decide)))), by
    simp only [Complex.exp_sub, Complex.exp_add, Complex.exp_log (c.2.1 _)]
    have h₁ := c.2.1 (α.point 0 2 (by decide))
    have h₂ := c.2.1 (α.point 1 3 (by decide))
    field_simp
    linear_combination c.2.2 α⟩

/-- The homomorphism `λ` on the chains of Ptolemy cochains, the free abelian group on the cochains
of one simplex, for the principal logarithms. -/
def chainMap (n : ℕ) : (Cochain n →₀ ℤ) →+ ExtendedBloch.PreBlochGroup :=
  Finsupp.liftAddHom fun c => zmultiplesHom _ (∑ α : SubsimplexIndex n,
    ExtendedBloch.PreBlochGroup.mk (Finsupp.single (cochainFlattening c α) 1))

/-- **Chains.** The element is the value of the homomorphism `λ` on chains of Ptolemy cochains at
the chain `∑ ε t • c t`. -/
theorem blochElement_eq_chainMap {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {τ : Type} [Fintype τ] {g : TetrahedralGluing τ}
    {h : g.space ≃ₜ BoundaryCollapse M} {ε : τ → ℤ} (hε : HasCollapseSigns o g h ε) {n : ℕ}
    {c : τ → Index n → ℂ} (hc : c ∈ variety g n) :
    blochElement g hε hc (log_isLogarithm hc) =
      chainMap n (∑ t, Finsupp.single ⟨c t, hc.2.1 t, hc.2.2.2 t⟩ (ε t)) := by
  rw [blochElement, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [chainMap, Finsupp.liftAddHom_apply_single]
  rfl

/-! ### Symmetric powers -/

section SymmetricPower

/-- There are `(n + 1).choose 3` subsimplices. -/
theorem card_subsimplexIndex (n : ℕ) : Fintype.card (SubsimplexIndex n) = (n + 1).choose 3 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : IsEmpty (SubsimplexIndex n) := ⟨fun α => by have := α.2; omega⟩
    rw [Fintype.card_eq_zero, Nat.choose_eq_zero_of_lt (by omega)]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e : SubsimplexIndex (m + 2) ≃ (Finset.univ : Finset (Fin 4)).finsuppAntidiag m :=
      { toFun := fun α => ⟨Finsupp.equivFunOnFinite.symm fun i => (α.1 i : ℕ), by
          have := α.2
          simp [Finset.mem_finsuppAntidiag]; omega⟩
        invFun := fun f => ⟨fun i => ⟨f.1 i, by
          have h := (Finset.mem_finsuppAntidiag.1 f.2).1
          have := (Finset.single_le_sum (f := (f.1 : Fin 4 → ℕ)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)).trans_eq h
          omega⟩, by
          have h := (Finset.mem_finsuppAntidiag.1 f.2).1
          simpa using h⟩
        left_inv := fun α => rfl
        right_inv := fun f => Subtype.ext (Finsupp.ext fun i => rfl) }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
      Finset.card_univ, Fintype.card_fin, show 4 + m - 1 = m + 2 + 1 by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

/-- The one subsimplex of the simplex of size `2`. -/
def whole : SubsimplexIndex 2 := ⟨fun _ => 0, rfl⟩

/-- The product of the powers `c i j ^ (p i * p j)` over the six edges `i j`. -/
def edgePower {τ : Type} (c : τ → Index 2 → ℂ) {n : ℕ} (t : τ) (p : Index n) : ℂ :=
  c t (whole.point 0 1 (by decide)) ^ (p.1 0 * p.1 1) *
    c t (whole.point 0 2 (by decide)) ^ (p.1 0 * p.1 2) *
    c t (whole.point 0 3 (by decide)) ^ (p.1 0 * p.1 3) *
    c t (whole.point 1 2 (by decide)) ^ (p.1 1 * p.1 2) *
    c t (whole.point 1 3 (by decide)) ^ (p.1 1 * p.1 3) *
    c t (whole.point 2 3 (by decide)) ^ (p.1 2 * p.1 3)

/-- The sum of `p i * p j` times the value of `ℓ` on the edge `i j`, over the six edges. -/
def edgeSum {τ : Type} (ℓ : τ → Index 2 → ℂ) {n : ℕ} (t : τ) (p : Index n) : ℂ :=
  (p.1 0 * p.1 1 : ℕ) * ℓ t (whole.point 0 1 (by decide)) +
    (p.1 0 * p.1 2 : ℕ) * ℓ t (whole.point 0 2 (by decide)) +
    (p.1 0 * p.1 3 : ℕ) * ℓ t (whole.point 0 3 (by decide)) +
    (p.1 1 * p.1 2 : ℕ) * ℓ t (whole.point 1 2 (by decide)) +
    (p.1 1 * p.1 3 : ℕ) * ℓ t (whole.point 1 3 (by decide)) +
    (p.1 2 * p.1 3 : ℕ) * ℓ t (whole.point 2 3 (by decide))

variable {τ : Type} {g : TetrahedralGluing τ} {c ℓ : τ → Index 2 → ℂ}

/-- The sum over the edges as half the sum over all pairs of vertices. -/
theorem edgeSum_eq (ℓ : τ → Index 2 → ℂ) {n : ℕ} (t : τ) (p : Index n) :
    edgeSum ℓ t p = (∑ i, ∑ j, (p.1 i * p.1 j : ℕ) * edgeValue (ℓ t) whole i j) / 2 := by
  have e : ∀ i j, edgeValue (ℓ t) whole i j = edgeValue (ℓ t) whole j i := fun i j => by
    unfold edgeValue
    by_cases h : i = j
    · simp [h]
    · rw [dif_pos h, dif_pos (Ne.symm h)]
      exact congrArg (ℓ t) (Subtype.ext (funext fun k => by simp [SubsimplexIndex.point]; ring))
  simp only [Fin.sum_univ_four, e 1 0, e 2 0, e 3 0, e 2 1, e 3 1, e 3 2]
  simp [edgeValue, edgeSum]
  ring

/-- Logarithms for size `2` give equal sums at identified points. -/
theorem edgeSum_glue (hℓ : IsLogarithm g c ℓ) {n : ℕ} (f : τ × Fin 4) (p q : Index n)
    (hp : p.1 f.2 = 0) (hq : ∀ k, q.1 (g.vertexMap f k) = p.1 k) :
    edgeSum ℓ f.1 p = edgeSum ℓ (g.partner f).1 q := by
  rw [edgeSum_eq, edgeSum_eq]
  congr 1
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Equiv.sum_comp (g.vertexMap f) _)
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Equiv.sum_comp (g.vertexMap f) _)
  rw [hq, hq]
  by_cases hi : i = f.2
  · simp [hi, hp]
  by_cases hj : j = f.2
  · simp [hj, hp]
  congr 1
  unfold edgeValue
  by_cases hij : i = j
  · simp [hij]
  · rw [dif_pos hij, dif_pos fun h => hij ((g.vertexMap f).injective h)]
    refine hℓ.2 f _ _ ?_ fun k => ?_
    · simp [SubsimplexIndex.point, whole, Ne.symm hi, Ne.symm hj]
    · simp [SubsimplexIndex.point, whole]

/-- **Symmetric powers.** For each point `c` of the variety for `2` the products of powers of its
numbers form a point of the variety for `n`, whose element is `(n + 1).choose 3` times that of `c`:
all its subsimplices have the flattening of `c`. -/
theorem blochElement_edgePower {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    {o : Manifold.Orientation (𝓡∂ 3) M} [Fintype τ] {h : g.space ≃ₜ BoundaryCollapse M} {ε : τ → ℤ}
    (hε : HasCollapseSigns o g h ε) (hc : c ∈ variety g 2) (hℓ : IsLogarithm g c ℓ) (n : ℕ) :
    ∃ (hc' : edgePower c (n := n) ∈ variety g n) (hℓ' : IsLogarithm g _ (edgeSum ℓ)),
      blochElement g hε hc' hℓ' = (n + 1).choose 3 • blochElement g hε hc hℓ := by
  have hpow : edgePower c = fun t (p : Index n) => Complex.exp (edgeSum ℓ t p) := by
    funext t p
    simp only [edgePower, edgeSum, Complex.exp_add, Complex.exp_nat_mul, hℓ.1]
  rw [hpow]
  have e : ∀ t (α : SubsimplexIndex n),
      edgeSum ℓ t (α.point 0 3 (by decide)) + edgeSum ℓ t (α.point 1 2 (by decide)) -
          edgeSum ℓ t (α.point 0 2 (by decide)) - edgeSum ℓ t (α.point 1 3 (by decide)) =
        (flattening g hc hℓ t whole).1.1 ∧
      edgeSum ℓ t (α.point 0 1 (by decide)) + edgeSum ℓ t (α.point 2 3 (by decide)) -
          edgeSum ℓ t (α.point 0 2 (by decide)) - edgeSum ℓ t (α.point 1 3 (by decide)) =
        (flattening g hc hℓ t whole).1.2 := by
    intro t α
    constructor <;>
    · simp [edgeSum, flattening, SubsimplexIndex.point]
      ring
  have hc' : (fun t (p : Index n) => Complex.exp (edgeSum ℓ t p)) ∈ variety g n := by
    refine ⟨hc.1, fun t p => Complex.exp_ne_zero _, fun f p q hp hq =>
      congrArg Complex.exp (edgeSum_glue hℓ f p q hp hq), fun t α => ?_⟩
    have h := (flattening g hc hℓ t whole).2
    rw [← (e t α).1, ← (e t α).2] at h
    simp only [Complex.exp_sub, Complex.exp_add] at h
    have h₁ := Complex.exp_ne_zero (edgeSum ℓ t (α.point 0 2 (by decide)))
    have h₂ := Complex.exp_ne_zero (edgeSum ℓ t (α.point 1 3 (by decide)))
    field_simp at h
    exact h
  have hℓ' : IsLogarithm g (fun t (p : Index n) => Complex.exp (edgeSum ℓ t p)) (edgeSum ℓ) :=
    ⟨fun _ _ => rfl, edgeSum_glue hℓ⟩
  have hf : ∀ t α, flattening g hc' hℓ' t α = flattening g hc hℓ t whole := fun t α =>
    Subtype.ext (Prod.ext (e t α).1 (e t α).2)
  refine ⟨hc', hℓ', ?_⟩
  have hu : (Finset.univ : Finset (SubsimplexIndex 2)) = {whole} := by decide
  simp only [blochElement, simplexElement, hf, hu, Finset.sum_singleton, Finset.sum_const,
    Finset.card_univ, card_subsimplexIndex, Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ => by
    rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm]

end SymmetricPower

/-! ### Four regular ideal tetrahedra -/

/-- The logarithms of the point of the four tetrahedra. -/
theorem fourLogarithm_isLogarithm (n : ℕ) :
    IsLogarithm FourTetrahedra.gluing
      (fun t (p : Index n) => Complex.exp (FourTetrahedra.logarithm t p))
      FourTetrahedra.logarithm :=
  ⟨fun _ _ => rfl, FourTetrahedra.logarithm_glue⟩

/-- **Volume.** Whenever the four tetrahedra with the cross-ratios `exp (± π i / 3)` triangulate an
oriented manifold, the imaginary part of the regulator of the element is, up to the orientation,
`(n + 1).choose 3` times the volume `8 Л(π/6)` of four regular ideal tetrahedra. -/
theorem im_regulator_fourTetrahedra {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    {o : Manifold.Orientation (𝓡∂ 3) M}
    {h : FourTetrahedra.gluing.space ≃ₜ BoundaryCollapse M} {ε : Fin 4 → ℤ}
    (hε : HasCollapseSigns o FourTetrahedra.gluing h ε) (n : ℕ) :
    FiniteTypeFoundations.imMod (ExtendedBloch.regulatorHom (blochElement FourTetrahedra.gluing hε
        (FourTetrahedra.exp_logarithm_mem n) (fourLogarithm_isLogarithm n))) =
      ε 0 * ((n + 1).choose 3 * (8 * Hyperbolic.lobachevsky (Real.pi / 6))) := by
  have e : ∀ t α, FiniteTypeFoundations.imMod (ExtendedBloch.regulatorHom
      (ExtendedBloch.PreBlochGroup.mk (Finsupp.single (flattening FourTetrahedra.gluing
        (FourTetrahedra.exp_logarithm_mem n) (fourLogarithm_isLogarithm n) t α) 1))) =
      FourTetrahedra.sign t * (2 * Hyperbolic.lobachevsky (Real.pi / 6)) := fun t α =>
    FourTetrahedra.imMod_regulatorHom_single _ _ (FourTetrahedra.sign_spec.1 t)
      (Prod.ext (FourTetrahedra.logarithm_point t α).1 (FourTetrahedra.logarithm_point t α).2)
  have h1 : ε 1 = -ε 0 := by
    simpa [FourTetrahedra.gluing] using hε.partner_eq_neg FourTetrahedra.isOrdered (0, 0)
  have h3 : ε 3 = ε 0 := by
    simpa [FourTetrahedra.gluing] using hε.partner_eq_neg FourTetrahedra.isOrdered (0, 2)
  have h2 : ε 2 = -ε 0 := by
    have := hε.partner_eq_neg FourTetrahedra.isOrdered (3, 0)
    simp [FourTetrahedra.gluing, h3] at this
    linarith
  simp only [blochElement, simplexElement, map_sum, map_zsmul, e, Finset.sum_const,
    Finset.card_univ, card_subsimplexIndex]
  simp [Fin.sum_univ_four, FourTetrahedra.sign, h1, h2, h3]
  ring

/-! ### The lens space `L(4, 1)` -/

/-- The logarithms of the point of the lens space. -/
theorem lensLogarithm_isLogarithm (n : ℕ) :
    IsLogarithm LensSpace.gluing (fun t (p : Index n) => Complex.exp (LensSpace.logarithm t p))
      LensSpace.logarithm :=
  ⟨fun _ _ => rfl, LensSpace.logarithm_glue⟩

/-- **A closed manifold.** On the lens space `L(4, 1)`, triangulated by four tetrahedra of the sign
`ε 0`, the regulator of the element of the point with the cross-ratios `-1` is
`ε 0 * (n + 1).choose 3` times `π²`. -/
theorem regulator_lensSpace {o : Manifold.Orientation (𝓡∂ 3) LensSpace.Space} {ε : Fin 4 → ℤ}
    (hε : HasCollapseSigns o LensSpace.gluing LensSpace.triangulation ε) (n : ℕ) :
    ExtendedBloch.regulatorHom (blochElement LensSpace.gluing hε (LensSpace.exp_logarithm_mem n)
        (lensLogarithm_isLogarithm n)) =
      (ε 0 * (n + 1).choose 3) • QuotientAddGroup.mk ((Real.pi : ℂ) ^ 2) := by
  have hsum : ∀ α : SubsimplexIndex n, ∑ t, ExtendedBloch.regulatorHom
      (ExtendedBloch.PreBlochGroup.mk (Finsupp.single (flattening LensSpace.gluing
        (LensSpace.exp_logarithm_mem n) (lensLogarithm_isLogarithm n) t α) 1)) =
      QuotientAddGroup.mk ((Real.pi : ℂ) ^ 2) := fun α =>
    LensSpace.sum_regulatorHom_single fun t =>
      Prod.ext (LensSpace.logarithm_point t α).1 (LensSpace.logarithm_point t α).2
  simp only [blochElement, simplexElement, LensSpace.eq_of_hasCollapseSigns hε, ← Finset.smul_sum,
    map_zsmul, map_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun α _ => hsum α, Finset.sum_const, Finset.card_univ,
    card_subsimplexIndex, mul_zsmul, natCast_zsmul]

/-- For one of the orientations of the lens space the value for `n = 2` is `π²`, so the order of the
element is zero or a multiple of `4`. -/
theorem exists_regulator_lensSpace :
    ∃ (o : Manifold.Orientation (𝓡∂ 3) LensSpace.Space)
      (hε : HasCollapseSigns o LensSpace.gluing LensSpace.triangulation 1),
      ExtendedBloch.regulatorHom (blochElement LensSpace.gluing hε (LensSpace.exp_logarithm_mem 2)
        (lensLogarithm_isLogarithm 2)) = QuotientAddGroup.mk ((Real.pi : ℂ) ^ 2) ∧
      ∀ k : ℤ, k • blochElement LensSpace.gluing hε (LensSpace.exp_logarithm_mem 2)
        (lensLogarithm_isLogarithm 2) = 0 → 4 ∣ k := by
  obtain ⟨o, hε⟩ := LensSpace.exists_hasCollapseSigns_one
  have h := regulator_lensSpace hε 2
  rw [Pi.one_apply, show (1 : ℤ) * (Nat.choose (2 + 1) 3 : ℤ) = 1 by decide, one_zsmul] at h
  refine ⟨o, hε, h, fun k hk => ?_⟩
  have hk := congrArg ExtendedBloch.regulatorHom hk
  rwa [map_zsmul, h, map_zero, LensSpace.zsmul_mk_pi_sq_eq_zero_iff] at hk

end Ptolemy.BlochElementSanity

end
