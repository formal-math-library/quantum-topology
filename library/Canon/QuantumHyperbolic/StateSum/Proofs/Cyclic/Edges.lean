/-
Edges and faces of a listed complex of tetrahedra by places.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.SuccPred
import Mathlib.Logic.Relation

/-!
# Edges of a listed complex by places

In a listed complex the two sides of a face list its three vertices alike, and as the gluings are
odd they orient the face in opposite ways.  A pairing takes values on the three types of each
tetrahedron and values on the edges; it sees the former only through the totals at the edges.

## Main definitions

* `SpineCalculus.TetComplex.listSign`: the sign of a listed tetrahedron as a residue.
* `SpineCalculus.TetComplex.sidePlace`, `faceEdge`: places of sides and edges of sides.
* `SpineCalculus.TetComplex.HasConnectedStars`: corners at one vertex are joined by gluings.
* `SpineCalculus.TetComplex.oppositePair`, `typeValue`, `edgePairing`: the pairing.

## Main results

* `SpineCalculus.TetComplex.faceEdge_true`: the edges of a face seen from its two sides.
* `SpineCalculus.TetComplex.sideSign_true`: the two sides orient a face in opposite ways.
* `SpineCalculus.TetComplex.sum_sidePlace`: a sum over places as a sum over faces.
* `SpineCalculus.TetComplex.edgePairing_eq_sum`, `edgePairing_single`: the pairing by totals.
-/

noncomputable section

open Finset
open scoped Classical

namespace SpineCalculus.TetComplex

variable (K : TetComplex) (ℓ : K.Tet → Equiv.Perm (Fin 4))

/-- The place of the opposite vertex of a side of a face. -/
def sidePlace (f : K.Face) (b : Bool) : Fin 4 :=
  (ℓ (K.side (f, b)).1).symm (K.side (f, b)).2

/-- The edge between the places `m`, `n` among the three left by the place `k`. -/
def faceEdge (t : K.Tet) (k : Fin 4) (m n : Fin 3) : K.Edge :=
  K.listEdge ℓ t (k.succAbove m) (k.succAbove n)

/-- The orientation of a face induced from one of its sides. -/
def sideSign (f : K.Face) (b : Bool) : ℤˣ :=
  Equiv.Perm.sign (ℓ (K.side (f, b)).1) * (-1) ^ (K.sidePlace ℓ f b : ℕ)

/-- Corners at one vertex are joined by the gluings of sides. -/
def HasConnectedStars : Prop :=
  ∀ x y : K.Tet × Fin 4, K.vertex x.1 x.2 = K.vertex y.1 y.2 →
    Relation.EqvGen (fun x y : K.Tet × Fin 4 => ∃ f, x.1 = (K.side (f, false)).1 ∧
      x.2 ≠ (K.side (f, false)).2 ∧ y = ((K.side (f, true)).1, K.perm f x.2)) x y

variable {K ℓ}

/-- The face opposite to the place of one of its sides is the face. -/
theorem listFace_sidePlace (f : K.Face) (b : Bool) :
    K.listFace ℓ (K.side (f, b)).1 (K.sidePlace ℓ f b) = f := by
  simp [listFace, faceOf, sidePlace]

/-- The gluing of a face keeps the order of its vertices. -/
theorem perm_succAbove (hℓ : K.IsListing ℓ) (f : K.Face) (i : Fin 3) :
    K.perm f (ℓ (K.side (f, false)).1 ((K.sidePlace ℓ f false).succAbove i)) =
      ℓ (K.side (f, true)).1 ((K.sidePlace ℓ f true).succAbove i) := by
  have key : ∀ (k : Fin 4) (g : Fin 3 → Fin 4), g 0 < g 1 → g 1 < g 2 → (∀ i, g i ≠ k) →
      ∀ i, g i = k.succAbove i := by decide
  let r := ℓ (K.side (f, false)).1
  let k := K.sidePlace ℓ f false
  have hne : ∀ i, r (k.succAbove i) ≠ (K.side (f, false)).2 := fun i h =>
    Fin.succAbove_ne k i (r.injective (h.trans (r.apply_symm_apply _).symm))
  rw [← Equiv.symm_apply_eq]
  refine key _ (fun i => (ℓ (K.side (f, true)).1).symm (K.perm f (r (k.succAbove i)))) ?_ ?_ ?_ i
  · exact (hℓ f _ _ (hne 0) (hne 1)).2 (by simp [r])
  · exact (hℓ f _ _ (hne 1) (hne 2)).2 (by simp [r])
  · intro i h
    have h' := (ℓ (K.side (f, true)).1).symm.injective h
    rw [← K.perm_apex f] at h'
    exact hne i ((K.perm f).injective h')

/-- The two sides of a face give the same edge between the same places of the face. -/
theorem faceEdge_true (hℓ : K.IsListing ℓ) (f : K.Face) (m n : Fin 3) (h : m ≠ n) :
    K.faceEdge ℓ (K.side (f, true)).1 (K.sidePlace ℓ f true) m n =
      K.faceEdge ℓ (K.side (f, false)).1 (K.sidePlace ℓ f false) m n := by
  let r := ℓ (K.side (f, false)).1
  let k := K.sidePlace ℓ f false
  have hne : ∀ i, r (k.succAbove i) ≠ (K.side (f, false)).2 := fun i h =>
    Fin.succAbove_ne k i (r.injective (h.trans (r.apply_symm_apply _).symm))
  simp only [faceEdge, listEdge, ← perm_succAbove hℓ]
  exact K.edge_perm f _ _ (r.injective.ne (Fin.succAbove_right_injective.ne h)) (hne m) (hne n)

/-- The two sides of a face orient it in opposite ways. -/
theorem sideSign_true (hℓ : K.IsListing ℓ) (f : K.Face) :
    K.sideSign ℓ f true = -K.sideSign ℓ f false := by
  have key : ∀ (σ : Equiv.Perm (Fin 4)) (k : Fin 4),
      (∀ i, σ (k.succAbove i) = (σ k).succAbove i) →
      Equiv.Perm.sign σ = (-1) ^ ((k : ℕ) + (σ k : ℕ)) := by decide
  let σ := (ℓ (K.side (f, true)).1)⁻¹ * K.perm f * ℓ (K.side (f, false)).1
  have hk : σ (K.sidePlace ℓ f false) = K.sidePlace ℓ f true := by
    simp [σ, sidePlace, K.perm_apex, Equiv.Perm.inv_def]
  have h := key σ (K.sidePlace ℓ f false) fun i => by
    rw [hk]
    simp [σ, Equiv.Perm.inv_def, perm_succAbove hℓ]
  rw [hk] at h
  simp only [σ, map_mul, map_inv, K.sign_perm, Int.units_inv_eq_self, pow_add] at h
  simp only [sideSign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (ℓ (K.side (f, true)).1)) with e | e <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign (ℓ (K.side (f, false)).1)) with e' | e' <;>
    rcases neg_one_pow_eq_or ℤˣ (K.sidePlace ℓ f false : ℕ) with d | d <;>
    rcases neg_one_pow_eq_or ℤˣ (K.sidePlace ℓ f true : ℕ) with d' | d' <;>
    simp only [e, e', d, d'] at h ⊢ <;> first | rfl | simp_all

variable (K ℓ)

/-- The sign of a listed tetrahedron as a residue. -/
def listSign (N : ℕ) (t : K.Tet) : ZMod N :=
  Dilogarithm.orient N (Equiv.Perm.sign (ℓ t) = 1)

variable {K ℓ}

/-- The sign as a residue is the cast of the sign. -/
theorem listSign_eq (N : ℕ) (t : K.Tet) :
    K.listSign ℓ N t = (((Equiv.Perm.sign (ℓ t) : ℤˣ) : ℤ) : ZMod N) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (ℓ t)) with e | e <;>
    simp [listSign, Dilogarithm.orient, e]

/-- The residues of the orientations of a face from its two sides are opposite. -/
theorem listSign_true (hℓ : K.IsListing ℓ) (N : ℕ) (f : K.Face) :
    K.listSign ℓ N (K.side (f, true)).1 * (-1) ^ (K.sidePlace ℓ f true : ℕ) =
      -(K.listSign ℓ N (K.side (f, false)).1 * (-1) ^ (K.sidePlace ℓ f false : ℕ)) := by
  have h := congrArg (fun u : ℤˣ => ((u : ℤ) : ZMod N)) (sideSign_true hℓ f)
  simpa [sideSign, listSign_eq] using h

/-- A sum over the places of all tetrahedra is a sum over the two sides of all faces. -/
theorem sum_sidePlace {M : Type*} [AddCommMonoid M] (F : K.Tet → Fin 4 → M) :
    ∑ t, ∑ k, F t k = ∑ f, (F (K.side (f, false)).1 (K.sidePlace ℓ f false) +
      F (K.side (f, true)).1 (K.sidePlace ℓ f true)) := by
  have h : ∀ t, ∑ k, F t k = ∑ a, F t ((ℓ t).symm a) := fun t =>
    (Equiv.sum_comp (ℓ t).symm (F t)).symm
  rw [sum_congr rfl fun t _ => h t, ← Fintype.sum_prod_type',
    ← Equiv.sum_comp K.side, Fintype.sum_prod_type]
  exact sum_congr rfl fun f _ => by rw [Fintype.sum_bool, add_comm]; rfl

variable (K ℓ)

/-- The pairs of opposite edges `v₀v₁, v₂v₃`; `v₁v₂, v₀v₃`; `v₀v₂, v₁v₃`. -/
def oppositePair (t : K.Tet) : Fin 3 → K.Edge × K.Edge :=
  ![(K.listEdge ℓ t 0 1, K.listEdge ℓ t 2 3), (K.listEdge ℓ t 1 2, K.listEdge ℓ t 0 3),
    (K.listEdge ℓ t 0 2, K.listEdge ℓ t 1 3)]

/-- The sum of the values of `l` on the two edges of the type `i` in `t`. -/
def typeValue {M : Type*} [Add M] (l : K.Edge → M) (t : K.Tet) (i : Fin 3) : M :=
  l (K.oppositePair ℓ t i).1 + l (K.oppositePair ℓ t i).2

/-- The pairing of values on the three types of each tetrahedron with values on the edges. -/
def edgePairing {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (c : K.Tet → Fin 3 → R) (l : K.Edge → M) : M :=
  ∑ t, ∑ i, c t i • K.typeValue ℓ l t i

/-- The values on the three types of values on the edges of the tetrahedra. -/
def typeCharge {A : Type*} (c : K.Tet → Fin 4 → Fin 4 → A) (t : K.Tet) : Fin 3 → A :=
  ![c t (ℓ t 0) (ℓ t 1), c t (ℓ t 1) (ℓ t 2), c t (ℓ t 0) (ℓ t 2)]

variable {K ℓ}

/-- The value on the first type. -/
theorem typeValue_zero {M : Type*} [Add M] (l : K.Edge → M) (t : K.Tet) :
    K.typeValue ℓ l t 0 = l (K.listEdge ℓ t 0 1) + l (K.listEdge ℓ t 2 3) := rfl

/-- The value on the second type. -/
theorem typeValue_one {M : Type*} [Add M] (l : K.Edge → M) (t : K.Tet) :
    K.typeValue ℓ l t 1 = l (K.listEdge ℓ t 1 2) + l (K.listEdge ℓ t 0 3) := rfl

/-- The value on the third type. -/
theorem typeValue_two {M : Type*} [Add M] (l : K.Edge → M) (t : K.Tet) :
    K.typeValue ℓ l t 2 = l (K.listEdge ℓ t 0 2) + l (K.listEdge ℓ t 1 3) := rfl

/-- The pairing sees only the totals at the edges. -/
theorem edgePairing_eq_sum {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (c : K.Tet → Fin 3 → R) (l : K.Edge → M) :
    K.edgePairing ℓ c l =
      ∑ e, (K.edgePairing ℓ c (fun x => if x = e then (1 : R) else 0) : R) • l e := by
  simp only [edgePairing, typeValue, sum_smul]
  rw [sum_comm (γ := K.Edge)]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm (γ := K.Edge)]
  refine sum_congr rfl fun i _ => ?_
  simp only [smul_add, add_smul, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero, ite_smul,
    zero_smul, sum_add_distrib, sum_ite_eq, mem_univ, if_true]

/-- A symmetric function of two vertices, summed over the unordered pairs of distinct ones in any
listing. -/
theorem sum_lt_perm {A : Type*} [AddCommMonoid A] (F : Fin 4 → Fin 4 → A)
    (hF : ∀ a b, a ≠ b → F b a = F a b) (τ : Equiv.Perm (Fin 4)) :
    ∑ x ∈ univ.filter (fun x : Fin 4 × Fin 4 => x.1 < x.2), F x.1 x.2 =
      F (τ 0) (τ 1) + F (τ 2) (τ 3) + (F (τ 1) (τ 2) + F (τ 0) (τ 3)) +
        (F (τ 0) (τ 2) + F (τ 1) (τ 3)) := by
  let srt : Equiv.Perm (Fin 4) → Fin 4 × Fin 4 → Fin 4 × Fin 4 := fun σ x =>
    if σ x.1 < σ x.2 then (σ x.1, σ x.2) else (σ x.2, σ x.1)
  have hbij : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 × Fin 4), x.1 < x.2 →
      (srt σ x).1 < (srt σ x).2 ∧ srt σ⁻¹ (srt σ x) = x := by
    intro σ x hx
    have hne : σ x.1 ≠ σ x.2 := σ.injective.ne hx.ne
    simp only [srt]
    split_ifs with h1 <;>
      simp_all [Equiv.Perm.inv_def, hx.not_gt, lt_of_le_of_ne, hne.symm, not_lt]
  have hsum : ∑ x ∈ univ.filter (fun x : Fin 4 × Fin 4 => x.1 < x.2), F x.1 x.2 =
      ∑ x ∈ univ.filter (fun x : Fin 4 × Fin 4 => x.1 < x.2), F (τ x.1) (τ x.2) := by
    refine (sum_nbij' (srt τ) (srt τ⁻¹) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx => ?_) fun x hx => ?_).symm <;>
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
    · exact (hbij τ x hx).1
    · exact (hbij τ⁻¹ x hx).1
    · exact (hbij τ x hx).2
    · simpa using (hbij τ⁻¹ x hx).2
    · simp only [srt]
      split_ifs
      · rfl
      · exact (hF _ _ (τ.injective.ne hx.ne)).symm
  rw [hsum, show univ.filter (fun x : Fin 4 × Fin 4 => x.1 < x.2) =
    {(0, 1), (2, 3), (1, 2), (0, 3), (0, 2), (1, 3)} from by decide]
  simp [add_assoc]

/-- The pairing with the indicator of an edge is its total. -/
theorem edgePairing_single {R : Type*} [CommSemiring R] (c : K.Tet → Fin 4 → Fin 4 → R)
    (hsymm : ∀ t a b, a ≠ b → c t b a = c t a b)
    (hopp : ∀ (t : K.Tet) (τ : Equiv.Perm (Fin 4)), c t (τ 0) (τ 1) = c t (τ 2) (τ 3))
    (e : K.Edge) :
    K.edgePairing ℓ (K.typeCharge ℓ c) (fun x => if x = e then (1 : R) else 0) =
      K.edgeTotal c e := by
  rw [edgeTotal, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  have h := sum_lt_perm (fun a b => if K.edge t a b = e then c t a b else 0)
    (fun a b hab => by rw [K.edge_symm, hsymm t a b hab]) (ℓ t)
  rw [sum_filter] at h
  simp only [← ite_and] at h
  rw [h, Fin.sum_univ_three]
  have h23 : c t (ℓ t 2) (ℓ t 3) = c t (ℓ t 0) (ℓ t 1) := (hopp t (ℓ t)).symm
  have h03 : c t (ℓ t 0) (ℓ t 3) = c t (ℓ t 1) (ℓ t 2) := by
    simpa [Equiv.trans_apply, Equiv.swap_apply_def] using
      hopp t (((Equiv.swap 2 3).trans (Equiv.swap 1 3)).trans (ℓ t))
  have h13 : c t (ℓ t 1) (ℓ t 3) = c t (ℓ t 0) (ℓ t 2) := by
    simpa [Equiv.trans_apply, Equiv.swap_apply_def] using
      (hopp t ((Equiv.swap 1 2).trans (ℓ t))).symm
  simp only [typeCharge, typeValue_zero, typeValue_one, typeValue_two, smul_eq_mul, mul_add,
    mul_ite, mul_one, mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [listEdge, h23, h03, h13]
  congr

end SpineCalculus.TetComplex
