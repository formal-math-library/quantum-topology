/-
Tests for the quantum trace of the triangle.
-/
import Canon.QuantumTrace.TriangleTrace
import Canon.QuantumTrace.ReducedTrace.Sanity
import Canon.Lemmas.QuantumTrace.FaceTrace
import Canon.Lemmas.QuantumTrace.TriangleTraceKernel
import Canon.Lemmas.QuantumTrace.Unique.ArcSingle
import Canon.Lemmas.Surface.ModelTriangle

/-!
# Tests for the quantum trace of the triangle

The quantum trace of the triangle is the algebra map given by its values on the corner arcs.

* The values: the arcs with the states `-`, `+` go to `0`, the arcs with equal states to the
  monomials `Z ^ (± k_i)`; an arc may be read from either end; the value on the arcs with the
  states `+`, `-`, which is not prescribed, is the monomial with the exponents `1` and `-1`; in
  the generators the value for the states `+`, `+` is `r⁻¹ Z_{i+2} Z_{i+1}`; the values for
  `+`, `+` and for `-`, `-` are inverse to each other; the values of arcs around two different
  corners commute up to `r ^ 2`, and commute only if `r ^ 2 = 1`; every element of the balanced
  Chekhov–Fock algebra is a value.
* The choice: an algebra map with the prescribed values is the quantum trace of the triangle;
  the value `0` alone does not determine it, since the quantum trace followed by the involution
  that inverts the monomials has it too; and if the arcs with the states `+`, `-` were sent to
  `0` instead, there would be no algebra map at all unless `r ^ 16 = 1`.
* The kernel: an algebra map that kills the arcs with the states `-`, `+` factors, in exactly
  one way, through the quantum trace of the triangle; so the kernel of the quantum trace is the
  two-sided ideal that these arcs generate, and the quantum trace induces an isomorphism of the
  quotient by this ideal, the reduced stated skein algebra of the triangle, onto the balanced
  Chekhov–Fock algebra.
* The links: read on the opposite algebras, with Bonahon and Wong's Chekhov–Fock algebra at
  `ω = r⁻¹`, the quantum trace of the triangle is the quantum trace of a triangulated surface
  (`Skein.IsStatedQuantumTrace`) for the triangle read on itself, and it is the triangle trace
  through Lê's presentation (`Skein.triangleTrace`) of the model triangle.
* A real instance: over the rationals with `r = 2`, in the model triangle, there are two arcs
  whose images do not commute.
-/

namespace Skein.TriangleTraceSanity

open scoped Manifold ContDiff
open MulOpposite IsQuantumTrace QuantumTraceSanity Surface Surface.IdealTriangulation

universe u

/-! ### The values on the corner arcs -/

section Values

variable {R : Type*} [CommRing R] {r : Rˣ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}
  {K K' : StatedSurfaceTangle (𝓡∂ 2) D} {p₁ p₂ p₁' p₂' : D × ℝ} {i : Fin 3}

/-- **The arcs with the states `-`, `+` go to `0`.**  The quantum trace of the triangle sends to
`0` the class of a vertical arc around the corner opposite to the side `i` whose state is `-`
at its end on the side `i + 2` and `+` at its end on the side `i + 1`. -/
theorem triangleQuantumTrace_neg_pos (hτ : IsIdealTriangle o τ)
    (hK : K.IsVerticalArc p₁ p₂ (-1) 1) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () (i + 1))) :
    triangleQuantumTrace r hτ (StatedSkein.mk o R r K) = 0 :=
  ((Classical.choose_spec (existsUnique_algHom_triangleValues r hτ.2.2)).1
    i K p₁ p₂ 1 h₁ h₂).1 hK

/-- **The arcs with equal states go to the monomials `Z ^ (± k_i)`.**  The quantum trace of the
triangle sends the class of a vertical arc around the corner opposite to the side `i` with the
state `ε` at both ends to the Weyl ordered monomial whose exponent is `0` at the edge of the
side `i` and `ε` at the two other edges. -/
theorem triangleQuantumTrace_self (hτ : IsIdealTriangle o τ) {ε : ℤˣ}
    (hK : K.IsVerticalArc p₁ p₂ ε ε) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () (i + 1))) :
    (triangleQuantumTrace r hτ (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) =
      ChekhovFock.monomial r τ.side fun e => if e = τ.side () i then 0 else (ε : ℤ) :=
  ((Classical.choose_spec (existsUnique_algHom_triangleValues r hτ.2.2)).1
    i K p₁ p₂ ε h₁ h₂).2 hK

/-- **The quantum trace of the triangle has the corner values on all the corner arcs.**  On
every vertical arc from the side `k + 1`, with the state `ε₁`, to the side `k`, with the state
`ε₂`, its value is the corner value `Skein.IsQuantumTrace.cornerValue`, for all four pairs of
states (`Skein.IsStatedQuantumTrace.TriangleValues`): the values on the arcs with the states
`(+, -)`, which the definition does not prescribe, are forced. -/
theorem triangleValues_triangleQuantumTrace (hτ : IsIdealTriangle o τ) :
    IsStatedQuantumTrace.TriangleValues r τ fun K =>
      (triangleQuantumTrace r hτ (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) :=
  fun _ _ _ _ _ _ hK h₁ h₂ => coe_apply_eq_cornerValue_of_triangleValues hτ.2.2
    (Classical.choose_spec (existsUnique_algHom_triangleValues r hτ.2.2)).1 hK h₁ h₂

/-- The value of the quantum trace of the triangle on a vertical arc from the side `k + 1`, with
the state `ε₁`, to the side `k`, with the state `ε₂`: the corner value, which is `0` for the
states `(-, +)` and else the Weyl ordered monomial with the exponent `ε₁` at the edge of the
side `k + 1` and `ε₂` at the edge of the side `k`. -/
theorem triangleQuantumTrace_corner (hτ : IsIdealTriangle o τ) {k : Fin 3} {ε₁ ε₂ : ℤˣ}
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) :
    (triangleQuantumTrace r hτ (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) =
      cornerValue r τ.side () k ε₁ ε₂ :=
  triangleValues_triangleQuantumTrace hτ K p₁ p₂ ε₁ ε₂ k hK h₁ h₂

/-- **An arc may be read from either end.**  The quantum trace of the triangle sends to `0` the
class of a vertical arc that runs from the side `i + 1`, with the state `+`, to the side
`i + 2`, with the state `-`: it is an arc from the side `i + 2` to the side `i + 1` with the
states `-`, `+`. -/
theorem triangleQuantumTrace_pos_neg_symm (hτ : IsIdealTriangle o τ)
    (hK : K.IsVerticalArc p₁ p₂ 1 (-1)) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (i + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () (i + 2))) :
    triangleQuantumTrace r hτ (StatedSkein.mk o R r K) = 0 :=
  triangleQuantumTrace_neg_pos hτ (StatedTangle.IsVerticalArc.symm hK) h₂ h₁

/-- **The value on the arcs with the states `+`, `-`.**  The quantum trace of the triangle sends
the class of a vertical arc around the corner opposite to the side `i` whose state is `+` at
its end on the side `i + 2` and `-` at its end on the side `i + 1` to the Weyl ordered monomial
with the exponent `1` at the edge of the side `i + 2` and `-1` at the edge of the side `i + 1`.
This value is not part of the definition. -/
theorem triangleQuantumTrace_pos_neg (hτ : IsIdealTriangle o τ)
    (hK : K.IsVerticalArc p₁ p₂ 1 (-1)) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () (i + 1))) :
    (triangleQuantumTrace r hτ (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) =
      ChekhovFock.monomial r τ.side
        (Pi.single (τ.side () (i + 2)) 1 + Pi.single (τ.side () (i + 1)) (-1)) := by
  have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1)) := by rwa [add_assoc]
  rw [triangleQuantumTrace_corner hτ hK h₁' h₂, cornerValue, if_neg (by decide), add_assoc]
  congr!

/-- **The value on the arcs with the states `+`, `+` in the generators.**  The quantum trace of
the triangle sends the class of a vertical arc from the side `i + 2` to the side `i + 1` with
the state `+` at both ends to `r⁻¹ Z_{i+2} Z_{i+1}`, where `Z_j` is the generator of the
Chekhov–Fock algebra at the edge of the side `j`: the factor `r⁻¹` is that of the Weyl
ordering. -/
theorem triangleQuantumTrace_pos_pos_eq_smul (hτ : IsIdealTriangle o τ)
    (hK : K.IsVerticalArc p₁ p₂ 1 1) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () (i + 1))) :
    (triangleQuantumTrace r hτ (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) =
      ((r⁻¹ : Rˣ) : R) •
        ((ChekhovFock.gen r τ.side (τ.side () (i + 2)) : ChekhovFock R r τ.side) *
          ChekhovFock.gen r τ.side (τ.side () (i + 1))) := by
  have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1)) := by rwa [add_assoc]
  rw [triangleQuantumTrace_corner hτ hK h₁' h₂,
    cornerValue_pos_pos r τ.side () (side_unit_injective τ) (i + 1), add_assoc]
  congr!

/-- **Only the arcs with the states `-`, `+` go to `0`.**  Over a nontrivial ring the quantum
trace of the triangle does not send to `0` the class of a vertical arc from the side `i + 2` to
the side `i + 1` with other states than `-`, `+`; so such an arc is not `0` in the stated skein
algebra. -/
theorem triangleQuantumTrace_ne_zero [Nontrivial R] (hτ : IsIdealTriangle o τ) {ε₁ ε₂ : ℤˣ}
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () (i + 1))) (h : ¬ (ε₁ = -1 ∧ ε₂ = 1)) :
    triangleQuantumTrace r hτ (StatedSkein.mk o R r K) ≠ 0 ∧ StatedSkein.mk o R r K ≠ 0 := by
  have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1)) := by rwa [add_assoc]
  have h1 : triangleQuantumTrace r hτ (StatedSkein.mk o R r K) ≠ 0 := fun e =>
    cornerValue_ne_zero r τ.side () (i + 1) ε₁ ε₂ h
      ((triangleQuantumTrace_corner hτ hK h₁' h₂).symm.trans (congrArg Subtype.val e))
  exact ⟨h1, fun e => h1 (by rw [e, map_zero])⟩

/-- **The values for `+`, `+` and for `-`, `-` are inverse to each other.**  For two vertical
arcs around the corner opposite to the side `i`, one with the state `+` at both ends and one
with the state `-` at both ends, the product of the values of the quantum trace of the triangle
is `1`: they are `Z ^ k_i` and `Z ^ (-k_i)`. -/
theorem triangleQuantumTrace_pos_pos_mul_neg_neg (hτ : IsIdealTriangle o τ)
    (hK : K.IsVerticalArc p₁ p₂ 1 1) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)))
    (hK' : K'.IsVerticalArc p₁' p₂' (-1) (-1)) (h₁' : p₁'.1 ∈ τ.edgeSet (τ.side () (i + 2)))
    (h₂' : p₂'.1 ∈ τ.edgeSet (τ.side () (i + 1))) :
    triangleQuantumTrace r hτ (StatedSkein.mk o R r K) *
      triangleQuantumTrace r hτ (StatedSkein.mk o R r K') = 1 := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, triangleQuantumTrace_self hτ hK h₁ h₂,
    triangleQuantumTrace_self hτ hK' h₁' h₂', ChekhovFock.monomial_mul_monomial]
  have e : (fun e => if e = τ.side () i then 0 else (((-1 : ℤˣ) : ℤ))) =
      -(fun e => if e = τ.side () i then 0 else (((1 : ℤˣ) : ℤ))) := by
    funext e
    by_cases he : e = τ.side () i <;> simp [he]
  rw [e, map_neg, Surface.edgeForm_self, neg_zero, zpow_zero, Units.val_one, one_smul,
    add_neg_cancel, ChekhovFock.monomial_zero]
  rfl

/-- **The values of arcs around two corners commute up to `r ^ 2`.**  Let `K` be a vertical arc
from the side `i + 2` to the side `i + 1` and `K'` one from the side `i` to the side `i + 2`,
both with the state `+` at both ends.  Then the value of `K'` times the value of `K` is
`r ^ 2` times the product in the other order: `Z ^ k_{i+1} Z ^ k_i = r² Z ^ k_i Z ^ k_{i+1}`
in the Chekhov–Fock algebra, as `[K'] [K] = A [K] [K']` in the stated skein algebra. -/
theorem triangleQuantumTrace_pos_pos_mul_comm (hτ : IsIdealTriangle o τ)
    (hK : K.IsVerticalArc p₁ p₂ 1 1) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)))
    (hK' : K'.IsVerticalArc p₁' p₂' 1 1) (h₁' : p₁'.1 ∈ τ.edgeSet (τ.side () i))
    (h₂' : p₂'.1 ∈ τ.edgeSet (τ.side () (i + 2))) :
    triangleQuantumTrace r hτ (StatedSkein.mk o R r K') *
        triangleQuantumTrace r hτ (StatedSkein.mk o R r K) =
      ((r ^ 2 : Rˣ) : R) • (triangleQuantumTrace r hτ (StatedSkein.mk o R r K) *
        triangleQuantumTrace r hτ (StatedSkein.mk o R r K')) := by
  have hs := side_unit_injective τ
  have a₁' : p₁'.1 ∈ τ.edgeSet (τ.side () (i + 1 + 2)) := by
    rwa [(by decide : ∀ i : Fin 3, i + 1 + 2 = i) i]
  have a₂' : p₂'.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1)) := by rwa [add_assoc]
  have e : Surface.edgeForm τ.side
      (fun e => if e = τ.side () (i + 1) then 0 else (((1 : ℤˣ) : ℤ)))
      (fun e => if e = τ.side () i then 0 else (((1 : ℤˣ) : ℤ))) = 1 := by
    rw [Surface.edgeForm_apply, Fintype.sum_subsingleton _ (), Fin.sum_univ_three]
    fin_cases i <;> simp [hs.eq_iff]
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, Subalgebra.coe_smul, Subalgebra.coe_mul,
    triangleQuantumTrace_self hτ hK h₁ h₂, triangleQuantumTrace_self hτ hK' a₁' a₂',
    ChekhovFock.monomial_mul_comm, e]
  rfl

/-- **The values of arcs around two corners commute only if `r ^ 2 = 1`.**  If the values of the
quantum trace of the triangle on a vertical arc from the side `i + 2` to the side `i + 1` and
on one from the side `i` to the side `i + 2`, both with the state `+` at both ends, commute,
then `r ^ 2 = 1`. -/
theorem sq_eq_one_of_commute (hτ : IsIdealTriangle o τ)
    (hK : K.IsVerticalArc p₁ p₂ 1 1) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)))
    (hK' : K'.IsVerticalArc p₁' p₂' 1 1) (h₁' : p₁'.1 ∈ τ.edgeSet (τ.side () i))
    (h₂' : p₂'.1 ∈ τ.edgeSet (τ.side () (i + 2)))
    (h : Commute (triangleQuantumTrace r hτ (StatedSkein.mk o R r K))
      (triangleQuantumTrace r hτ (StatedSkein.mk o R r K'))) : (r : R) ^ 2 = 1 := by
  have a₁' : p₁'.1 ∈ τ.edgeSet (τ.side () (i + 1 + 2)) := by
    rwa [(by decide : ∀ i : Fin 3, i + 1 + 2 = i) i]
  have a₂' : p₂'.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1)) := by rwa [add_assoc]
  have e := triangleQuantumTrace_pos_pos_mul_comm (r := r) hτ hK h₁ h₂ hK' h₁' h₂'
  rw [← h.eq] at e
  have e' := congrArg
    (Subtype.val : ↥(ChekhovFock.balanced r τ.side) → ChekhovFock R r τ.side) e
  rw [Subalgebra.coe_smul, Subalgebra.coe_mul, triangleQuantumTrace_self hτ hK h₁ h₂,
    triangleQuantumTrace_self hτ hK' a₁' a₂'] at e'
  have hy := (ChekhovFock.isUnit_monomial (R := R) r τ.side
    fun e => if e = τ.side () i then 0 else (((1 : ℤˣ) : ℤ))).mul
    (ChekhovFock.isUnit_monomial (R := R) r τ.side
      fun e => if e = τ.side () (i + 1) then 0 else (((1 : ℤˣ) : ℤ)))
  have e'' := congrArg (fun y =>
    y * ((hy.unit⁻¹ : (ChekhovFock R r τ.side)ˣ) : ChekhovFock R r τ.side)) e'
  simp only [smul_mul_assoc, IsUnit.mul_val_inv] at e''
  rw [← Algebra.algebraMap_eq_smul_one,
    ← map_one (algebraMap R (ChekhovFock R r τ.side))] at e''
  have e3 := QuantumTorus.algebraMap_injective e''
  rw [← Units.val_pow_eq_pow_val, ← e3]

/-- **The quantum trace of the triangle is onto.**  Every element of the balanced Chekhov–Fock
algebra of the triangle is a value of the quantum trace of the triangle: the monomials
`Z ^ (± k_i)`, the values of the arcs with equal states, generate the balanced algebra, a
balanced exponent `a` with `a_0 + a_1 + a_2 = 2 c` being the sum of the `(c - a_i) k_i`. -/
theorem triangleQuantumTrace_surjective (hτ : IsIdealTriangle o τ) :
    Function.Surjective (triangleQuantumTrace (R := R) r hτ) := by
  have hs := side_unit_injective τ
  set A : Subalgebra R (ChekhovFock R r τ.side) :=
    ((triangleQuantumTrace (R := R) r hτ).range).map (ChekhovFock.balanced r τ.side).val with hA
  let k : Fin 3 → ℤˣ → (Fin 3 → ℤ) := fun j ε e => if e = τ.side () j then 0 else (ε : ℤ)
  have hk : ∀ j ε, ChekhovFock.monomial r τ.side (k j ε) ∈ A := by
    intro j ε
    obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ := exists_isVerticalArc_mem_edgeSet hτ.2.2 (j + 1) ε ε
    have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (j + 2)) := by
      rwa [(by decide : ∀ j : Fin 3, j + 1 + 1 = j + 2) j] at h₁
    exact ⟨_, ⟨StatedSkein.mk o R r K, rfl⟩, triangleQuantumTrace_self hτ hK h₁' h₂⟩
  have hadd : ∀ a b, ChekhovFock.monomial r τ.side a ∈ A →
      ChekhovFock.monomial r τ.side b ∈ A → ChekhovFock.monomial r τ.side (a + b) ∈ A := by
    intro a b ha hb
    have e : ChekhovFock.monomial (R := R) r τ.side (a + b) =
        ((r ^ (-(Surface.edgeForm τ.side a b)) : Rˣ) : R) •
          (ChekhovFock.monomial r τ.side a * ChekhovFock.monomial r τ.side b) := by
      rw [ChekhovFock.monomial_mul_monomial, smul_smul, ← Units.val_mul, ← zpow_add,
        neg_add_cancel, zpow_zero, Units.val_one, one_smul]
    rw [e]
    exact A.smul_mem (A.mul_mem ha hb) _
  have hnsmul : ∀ (n : ℕ) a, ChekhovFock.monomial r τ.side a ∈ A →
      ChekhovFock.monomial r τ.side (n • a) ∈ A := by
    intro n a ha
    induction n with
    | zero =>
      rw [zero_smul, ChekhovFock.monomial_zero]
      exact A.one_mem
    | succ n ih =>
      rw [succ_nsmul]
      exact hadd _ _ ih ha
  have hzsmul : ∀ (n : ℤ) j, ChekhovFock.monomial r τ.side (n • k j 1) ∈ A := by
    intro n j
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [natCast_zsmul]
      exact hnsmul m _ (hk j 1)
    · have e : (-(m : ℤ)) • k j 1 = m • k j (-1) := by
        funext e
        by_cases he : e = τ.side () j <;> simp [k, he]
      rw [e]
      exact hnsmul m _ (hk j (-1))
  have hbal : ∀ a ∈ Surface.balancedExponents τ.side,
      ChekhovFock.monomial r τ.side a ∈ A := by
    intro a ha
    obtain ⟨c, hc⟩ := ha ()
    have e : a = (c - a (τ.side () 0)) • k 0 1 +
        ((c - a (τ.side () 1)) • k 1 1 + (c - a (τ.side () 2)) • k 2 1) := by
      funext e
      obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 hs) e
      fin_cases j <;> simp [k, hs.eq_iff] <;> omega
    rw [e]
    exact hadd _ _ (hzsmul _ 0) (hadd _ _ (hzsmul _ 1) (hzsmul _ 2))
  intro y
  have hy : (y : ChekhovFock R r τ.side) ∈ Subalgebra.toSubmodule A := by
    refine Submodule.span_le.2 ?_ ((ChekhovFock.mem_balanced_iff r τ.side).1 y.2)
    rintro _ ⟨a, ha, rfl⟩
    exact hbal a ha
  obtain ⟨z, ⟨x, rfl⟩, hz⟩ := hy
  exact ⟨x, Subtype.ext hz⟩

end Values

/-! ### The choice -/

section Choice

variable {R : Type*} [CommRing R] {r : Rˣ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The values determine the quantum trace of the triangle.**  An algebra map `T` from the
stated skein algebra of the triangle to its balanced Chekhov–Fock algebra which sends the
vertical arcs from the side `i + 2` to the side `i + 1` with the states `-`, `+` to `0`, and
those with the state `ε` at both ends to `Z ^ (ε k_i)`, is the quantum trace of the triangle.
So nothing depends on the choice in the definition. -/
theorem eq_triangleQuantumTrace (hτ : IsIdealTriangle o τ)
    {T : StatedSkein o R r →ₐ[R] ↥(ChekhovFock.balanced r τ.side)}
    (hT : ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε : ℤˣ),
      p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) → p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) →
      (K.IsVerticalArc p₁ p₂ (-1) 1 → T (StatedSkein.mk o R r K) = 0) ∧
      (K.IsVerticalArc p₁ p₂ ε ε →
        (T (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) =
          ChekhovFock.monomial r τ.side fun e => if e = τ.side () i then 0 else (ε : ℤ))) :
    T = triangleQuantumTrace r hτ :=
  (Classical.choose_spec (existsUnique_algHom_triangleValues r hτ.2.2)).2 T hT

/-- **The value `0` alone does not determine the map.**  Over a nontrivial ring, the quantum
trace of the triangle followed by the involution of the balanced Chekhov–Fock algebra that
inverts the monomials is an algebra map which also sends the arcs with the states `-`, `+` to
`0`, and it is not the quantum trace of the triangle: it sends the arcs with the states `+`,
`+` to `Z ^ (-k_i)`. -/
theorem balancedInv_comp_triangleQuantumTrace [Nontrivial R] (hτ : IsIdealTriangle o τ) :
    (∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ (-1) 1 → p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) →
      p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) →
      (ChekhovFock.balancedInv r τ.side).comp (triangleQuantumTrace r hτ)
        (StatedSkein.mk o R r K) = 0) ∧
    (ChekhovFock.balancedInv r τ.side).comp (triangleQuantumTrace r hτ) ≠
      triangleQuantumTrace r hτ := by
  refine ⟨fun i K p₁ p₂ hK h₁ h₂ => ?_, fun h => ?_⟩
  · rw [AlgHom.comp_apply, triangleQuantumTrace_neg_pos hτ hK h₁ h₂, map_zero]
  · obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ := exists_isVerticalArc_mem_edgeSet hτ.2.2 (0 + 1) 1 1
    have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (0 + 2)) := h₁
    have e := triangleQuantumTrace_self (r := r) hτ hK h₁' h₂
    have e' := ChekhovFock.coe_balancedInv_of_eq_monomial r τ.side e
    have h' := DFunLike.congr_fun h (StatedSkein.mk o R r K)
    rw [AlgHom.comp_apply] at h'
    rw [h', e] at e'
    have e'' := congrFun (ChekhovFock.monomial_injective r τ.side e') (τ.side () 1)
    have hne : τ.side () 1 ≠ τ.side () 0 := fun h =>
      absurd (side_unit_injective τ h) (by decide)
    simp [hne] at e''

/-- **The states of the arcs that go to `0` cannot be exchanged.**  If an algebra map `T` from
the stated skein algebra of the triangle to its balanced Chekhov–Fock algebra sends to `0` the
vertical arcs from the side `i + 2` to the side `i + 1` whose state is `+` on the side `i + 2`
and `-` on the side `i + 1`, for all `i`, then `r ^ 16 = 1`; and over a nontrivial ring `T` is
not the quantum trace of the triangle.  So for the other reading of the states, with the first
state of an arc at its end on the earlier of the two sides, there is no quantum trace of the
triangle in general. -/
theorem pow_sixteen_eq_one_of_pos_neg_eq_zero (hτ : IsIdealTriangle o τ)
    (T : StatedSkein o R r →ₐ[R] ↥(ChekhovFock.balanced r τ.side))
    (hT : ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ 1 (-1) → p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) →
      p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) → T (StatedSkein.mk o R r K) = 0) :
    (r : R) ^ 16 = 1 ∧ (Nontrivial R → T ≠ triangleQuantumTrace r hτ) := by
  constructor
  · obtain ⟨φ, hφ⟩ := StatedSkein.exists_algEquiv_triangleAlgebra o τ hτ.2.2 ()
      (side_unit_injective τ) R r
    have h0 : ∀ k : Fin 3, T.comp φ.toAlgHom (TriangleAlgebra.gen R r (k, 1, -1)) = 0 := by
      intro k
      obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ := exists_isVerticalArc_mem_edgeSet hτ.2.2 k 1 (-1)
      have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (k + 2 + 2)) := by
        rwa [(by decide : ∀ k : Fin 3, k + 2 + 2 = k + 1) k]
      have h₂' : p₂.1 ∈ τ.edgeSet (τ.side () (k + 2 + 1)) := by
        rwa [(by decide : ∀ k : Fin 3, k + 2 + 1 = k) k]
      have e := hT (k + 2) K p₁ p₂ hK h₁' h₂'
      rwa [← hφ k 1 (-1) K p₁ p₂ hK h₁ h₂] at e
    have h16 := congrArg (Subtype.val : ↥(ChekhovFock.balanced r τ.side) → ChekhovFock R r τ.side)
      (TriangleAlgebra.algebraMap_pow_sixteen_of_gen_pos_neg _ h0)
    have h1 : algebraMap R (ChekhovFock R r τ.side) (((r ^ 16 : Rˣ) : R)) =
        algebraMap R (ChekhovFock R r τ.side) 1 := by
      rw [map_one]
      exact h16
    rw [← Units.val_pow_eq_pow_val]
    exact QuantumTorus.algebraMap_injective h1
  · intro _ h
    obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ := exists_isVerticalArc_mem_edgeSet hτ.2.2 (0 + 1) 1 (-1)
    have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (0 + 2)) := h₁
    exact (triangleQuantumTrace_ne_zero (r := r) hτ hK h₁' h₂ (by decide)).1
      (h ▸ hT 0 K p₁ p₂ hK h₁' h₂)

end Choice

/-! ### The kernel -/

section Kernel

variable {R : Type*} [CommRing R] {r : Rˣ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The quantum trace of the triangle is the universal algebra map that kills the arcs with
the states `-`, `+`.**  Let `π` be an algebra map from the stated skein algebra of the triangle
to an algebra `B` that sends to `0` the vertical arcs from a side `i + 2` to the side `i + 1`
with the states `-`, `+`.  Then `π` is the quantum trace of the triangle followed by an algebra
map from the balanced Chekhov–Fock algebra to `B`, and there is only one such map. -/
theorem existsUnique_comp_triangleQuantumTrace (hτ : IsIdealTriangle o τ) {B : Type*} [Ring B]
    [Algebra R B] (π : StatedSkein o R r →ₐ[R] B)
    (hπ : ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ (-1) 1 → p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) →
      p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) → π (StatedSkein.mk o R r K) = 0) :
    ∃! g : ↥(ChekhovFock.balanced r τ.side) →ₐ[R] B, g.comp (triangleQuantumTrace r hτ) = π := by
  obtain ⟨g, hg⟩ := exists_algHom_comp_eq_of_triangleValues hτ.2.2
    (Classical.choose_spec (existsUnique_algHom_triangleValues r hτ.2.2)).1 π hπ
  refine ⟨g, hg, fun g' hg' => AlgHom.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := triangleQuantumTrace_surjective hτ y
  exact DFunLike.congr_fun (hg'.trans hg.symm) x

/-- **The kernel of the quantum trace of the triangle.**  The quantum trace of the triangle
sends an element of the stated skein algebra to `0` exactly when the element lies in the
two-sided ideal generated by the classes of the vertical arcs from a side `i + 2` to the side
`i + 1` with the states `-`, `+`.  With `Skein.TriangleTraceSanity.triangleQuantumTrace_surjective`
this says that the quantum trace of the triangle induces an isomorphism of the quotient by this
ideal, the reduced stated skein algebra of the triangle, onto the balanced Chekhov–Fock
algebra. -/
theorem triangleQuantumTrace_eq_zero_iff (hτ : IsIdealTriangle o τ) (x : StatedSkein o R r) :
    triangleQuantumTrace r hτ x = 0 ↔
      x ∈ TwoSidedIdeal.span {y : StatedSkein o R r |
        ∃ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
          K.IsVerticalArc p₁ p₂ (-1) 1 ∧ p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) ∧
            p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) ∧ y = StatedSkein.mk o R r K} := by
  constructor
  · intro hx
    refine mem_of_apply_eq_zero_of_triangleValues hτ.2.2
      (Classical.choose_spec (existsUnique_algHom_triangleValues r hτ.2.2)).1 _
      (fun i K p₁ p₂ hK h₁ h₂ => ?_) hx
    exact TwoSidedIdeal.subset_span ⟨i, K, p₁, p₂, hK, h₁, h₂, rfl⟩
  · intro hx
    have hle : TwoSidedIdeal.span {y : StatedSkein o R r |
        ∃ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
          K.IsVerticalArc p₁ p₂ (-1) 1 ∧ p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) ∧
            p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) ∧ y = StatedSkein.mk o R r K} ≤
        TwoSidedIdeal.ker (triangleQuantumTrace r hτ) := by
      refine TwoSidedIdeal.span_le.2 ?_
      rintro _ ⟨i, K, p₁, p₂, hK, h₁, h₂, rfl⟩
      exact (TwoSidedIdeal.mem_ker _).2 (triangleQuantumTrace_neg_pos hτ hK h₁ h₂)
    exact (TwoSidedIdeal.mem_ker _).1 (hle hx)

end Kernel

/-! ### The quantum trace of a triangulated surface and Lê's presentation -/

section Link

variable {R : Type*} [CommRing R] {w : Rˣ} {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The quantum trace of the triangle on the opposite algebras.**  Let `T` be an algebra map
from the opposite of the stated skein algebra of the triangle at `w⁻¹` to Bonahon and Wong's
balanced Chekhov–Fock algebra at `w` that has the corner values on the corner arcs
(`Skein.IsStatedQuantumTrace.TriangleValues`).  Then `T` is the quantum trace of the triangle
at `r = w⁻¹`, read through the transposition, which identifies the Chekhov–Fock algebra at
`w⁻¹` with the opposite of the one at `w` and keeps the monomials. -/
theorem transposeOp_eq_op_triangleQuantumTrace (hτ : IsIdealTriangle o τ)
    {T : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side)}
    (hT : IsStatedQuantumTrace.TriangleValues w τ fun K =>
      (T (op (StatedSkein.mk o R w⁻¹ K)) : ChekhovFock R w τ.side))
    (x : StatedSkein o R w⁻¹) :
    ChekhovFock.transposeOp w τ.side (T (op x) : ChekhovFock R w τ.side) =
      op (triangleQuantumTrace w⁻¹ hτ x : ChekhovFock R w⁻¹ τ.side) := by
  obtain ⟨g, hg, hv⟩ := exists_algHom_unop_transposeOp_of_cornerValue T
    fun k ε ε' K p₁ p₂ hK h₁ h₂ => hT K p₁ p₂ ε ε' k hK h₁ h₂
  rw [← eq_triangleQuantumTrace hτ (triangleValues_of_cornerValue hv), hg, op_unop]

/-- **The quantum trace of the triangle is the quantum trace of the triangle as a triangulated
surface.**  For an ideal triangle read on itself, the quantum trace of the triangulated surface
(`Skein.IsStatedQuantumTrace`), an algebra map on the opposite of the stated skein algebra, is
the quantum trace of the triangle read through the transposition. -/
theorem transposeOp_isStatedQuantumTrace (hτ : IsIdealTriangle o τ)
    {TrS : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side)}
    (h : IsStatedQuantumTrace w o τ τ TrS) (x : StatedSkein o R w⁻¹) :
    ChekhovFock.transposeOp w τ.side (TrS (op x) : ChekhovFock R w τ.side) =
      op (triangleQuantumTrace w⁻¹ hτ x : ChekhovFock R w⁻¹ τ.side) :=
  transposeOp_eq_op_triangleQuantumTrace hτ
    (ReducedTraceSanity.isStatedQuantumTrace_self_iff.1 h).2 x

/-- **The quantum trace of the triangle is the triangle trace through Lê's presentation.**  For
the model triangle and a presentation `ψ` of its stated skein algebra by the corner arcs, the
triangle trace read through `ψ` (`Skein.triangleTrace`), which is used for the faces of a
triangulated surface, is the quantum trace of the triangle read through the transposition. -/
theorem transposeOp_triangleTrace
    {ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hψ : IsCornerArcPresentation w⁻¹ ψ)
    (x : StatedSkein ModelTriangle.orientation.{u} R w⁻¹) :
    ChekhovFock.transposeOp w ModelTriangle.triangulation.{u}.side (triangleTrace w ψ x) =
      op (triangleQuantumTrace w⁻¹ ModelTriangle.isIdealTriangle.{u} x :
        ChekhovFock R w⁻¹ ModelTriangle.triangulation.{u}.side) :=
  transposeOp_eq_op_triangleQuantumTrace ModelTriangle.isIdealTriangle.{u}
    (T := (TriangleAlgebra.cornerHom w ModelTriangle.triangulation.{u}.side ()
      (side_unit_injective ModelTriangle.triangulation.{u})).comp (AlgEquiv.op ψ.symm).toAlgHom)
    (fun K p₁ p₂ ε ε' k hK h₁ h₂ => coe_cornerHom_op_symm_mk w ψ (hψ k ε ε' K p₁ p₂ hK h₁ h₂)) x

end Link

/-! ### A real instance -/

section Concrete

/-- **Two arcs whose images do not commute.**  Over the rationals, at `r = 2`, the model
triangle has two stated arcs `K`, `K'` such that the values of the quantum trace of the
triangle on their classes do not commute; so the classes of `K` and `K'` do not commute in the
stated skein algebra of the triangle. -/
theorem exists_not_commute :
    ∃ K K' : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{0},
      ¬ Commute
          (triangleQuantumTrace (Units.mk0 (2 : ℚ) two_ne_zero) ModelTriangle.isIdealTriangle.{0}
            (StatedSkein.mk ModelTriangle.orientation.{0} ℚ (Units.mk0 (2 : ℚ) two_ne_zero) K))
          (triangleQuantumTrace (Units.mk0 (2 : ℚ) two_ne_zero) ModelTriangle.isIdealTriangle.{0}
            (StatedSkein.mk ModelTriangle.orientation.{0} ℚ (Units.mk0 (2 : ℚ) two_ne_zero) K')) ∧
        ¬ Commute
          (StatedSkein.mk ModelTriangle.orientation.{0} ℚ (Units.mk0 (2 : ℚ) two_ne_zero) K)
          (StatedSkein.mk ModelTriangle.orientation.{0} ℚ (Units.mk0 (2 : ℚ) two_ne_zero) K') := by
  obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ :=
    exists_isVerticalArc_mem_edgeSet ModelTriangle.isSmooth_triangulation.{0} (0 + 1) 1 1
  obtain ⟨K', p₁', p₂', hK', h₁', h₂'⟩ :=
    exists_isVerticalArc_mem_edgeSet ModelTriangle.isSmooth_triangulation.{0} 2 1 1
  have key : ¬ Commute
      (triangleQuantumTrace (Units.mk0 (2 : ℚ) two_ne_zero) ModelTriangle.isIdealTriangle.{0}
        (StatedSkein.mk ModelTriangle.orientation.{0} ℚ (Units.mk0 (2 : ℚ) two_ne_zero) K))
      (triangleQuantumTrace (Units.mk0 (2 : ℚ) two_ne_zero) ModelTriangle.isIdealTriangle.{0}
        (StatedSkein.mk ModelTriangle.orientation.{0} ℚ (Units.mk0 (2 : ℚ) two_ne_zero) K')) := by
    intro h
    have e := sq_eq_one_of_commute (i := 0) ModelTriangle.isIdealTriangle.{0} hK h₁ h₂ hK' h₁'
      h₂' h
    norm_num at e
  exact ⟨K, K', key, fun h => key (h.map _)⟩

end Concrete

end Skein.TriangleTraceSanity
