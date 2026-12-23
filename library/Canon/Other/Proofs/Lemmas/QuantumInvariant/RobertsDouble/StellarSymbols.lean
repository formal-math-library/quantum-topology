import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# The identities of the stellar moves from those of the elementary moves

A weight on colours, a weight on triangles and one on tetrahedra, symmetric in the vertices, with
the Biedenharn–Elliott identity and the identity of a new vertex in a tetrahedron, also satisfy
the identities of a new vertex in a triangle shared by two tetrahedra and on an edge.

The six colours of a tetrahedron `0123` are listed on the edges `01, 02, 12, 23, 13, 03`; a
triangle weight takes its three edges in any order.

## Main definitions

* `Canon.RobertsDouble.IsMoveSystem`

## Main results

* `Canon.RobertsDouble.IsMoveSystem.faceVertex`
* `Canon.RobertsDouble.IsMoveSystem.edgeVertex`
-/

namespace Canon.RobertsDouble

open Finset

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- Weights of colours, triangles and tetrahedra that satisfy the identities of the two
elementary moves, with `K` the factor of a new vertex. -/
structure IsMoveSystem (w : ι → R) (h : ι → ι → ι → R) (t : ι → ι → ι → ι → ι → ι → R) (K : R) :
    Prop where
  /-- A triangle weight does not see a cyclic change of its edges. -/
  h_rotate : ∀ a b c, h a b c = h b c a
  /-- A triangle weight does not see an exchange of its edges. -/
  h_swap : ∀ a b c, h a b c = h b a c
  /-- The exchange of the first two vertices. -/
  t_swap01 : ∀ a b c d e f, t a b c d e f = t a c b d f e
  /-- The exchange of the middle two vertices. -/
  t_swap12 : ∀ a b c d e f, t a b c d e f = t b a c e d f
  /-- The exchange of the last two vertices. -/
  t_swap23 : ∀ a b c d e f, t a b c d e f = t a f e d c b
  /-- The Biedenharn–Elliott identity: tetrahedra `0123`, `0124` against `0134`, `0234`, `1234`,
  the colours being those of the edges in the order of their names. -/
  pentagon : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24,
    ∑ x, w x * (t e01 e03 e13 x e14 e04 * t e02 e03 e23 x e24 e04 * t e12 e13 e23 x e24 e14 *
        (h e03 e04 x * h e13 e14 x * h e23 e24 x)) =
      t e01 e02 e12 e23 e13 e03 * t e01 e02 e12 e24 e14 e04 * h e01 e02 e12
  /-- A new vertex `4` in a tetrahedron `0123`, its edges coloured `p, q, r, s`. -/
  tetrahedronVertex : ∀ e01 e02 e03 e12 e13 e23,
    ∑ p, ∑ q, ∑ r, ∑ s, w p * w q * w r * w s *
        (t e01 e02 e12 r q p * t e01 e03 e13 s q p * t e02 e03 e23 s r p * t e12 e13 e23 s r q *
          (h e01 p q * h e02 p r * h e03 p s * h e12 q r * h e13 q s * h e23 r s)) =
      K * t e01 e02 e12 e23 e13 e03

namespace IsMoveSystem

variable {w : ι → R} {h : ι → ι → ι → R} {t : ι → ι → ι → ι → ι → ι → R} {K : R}

/-- The exchange of the last two edges of a triangle. -/
theorem h_swap12 (H : IsMoveSystem w h t K) (a b c : ι) : h a b c = h a c b := by
  rw [H.h_rotate a, H.h_swap b, H.h_rotate c, H.h_rotate b]

/-- A new vertex `5` in the triangle `012` of the tetrahedra `0123` and `0124`. -/
theorem faceVertex (H : IsMoveSystem w h t K) (e01 e02 e03 e04 e12 e13 e14 e23 e24 : ι) :
    ∑ p, ∑ q, ∑ r, ∑ s, ∑ u, w p * w q * w r * w s * w u *
        (t e01 e03 e13 s q p * t e02 e03 e23 s r p * t e12 e13 e23 s r q *
          (t e01 e04 e14 u q p * t e02 e04 e24 u r p * t e12 e14 e24 u r q) *
          (h e01 p q * h e02 p r * h e12 q r * h e03 p s * h e13 q s * h e23 r s *
            (h e04 p u * h e14 q u * h e24 r u))) =
      K * (t e01 e02 e12 e23 e13 e03 * t e01 e02 e12 e24 e14 e04 * h e01 e02 e12) := by
  rw [mul_assoc (t _ _ _ _ _ _), ← mul_assoc K, ← H.tetrahedronVertex]
  simp only [sum_mul]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun s _ => ?_
  have hp := H.pentagon e01 e02 p e04 e12 q e14 r e24
  have hf : ∀ x, h p e04 x = h e04 p x ∧ h q e14 x = h e14 q x ∧ h r e24 x = h e24 r x :=
    fun x => ⟨H.h_swap _ _ _, H.h_swap _ _ _, H.h_swap _ _ _⟩
  have ht : ∀ x, t e01 p q x e14 e04 = t e01 e04 e14 x q p ∧
      t e02 p r x e24 e04 = t e02 e04 e24 x r p ∧ t e12 q r x e24 e14 = t e12 e14 e24 x r q :=
    fun x => ⟨H.t_swap23 _ _ _ _ _ _, H.t_swap23 _ _ _ _ _ _, H.t_swap23 _ _ _ _ _ _⟩
  simp only [hf, ht] at hp
  calc _ = w p * w q * w r * w s *
        (t e01 e03 e13 s q p * t e02 e03 e23 s r p * t e12 e13 e23 s r q *
          (h e01 p q * h e02 p r * h e03 p s * h e12 q r * h e13 q s * h e23 r s)) *
        ∑ x, w x * (t e01 e04 e14 x q p * t e02 e04 e24 x r p * t e12 e14 e24 x r q *
          (h e04 p x * h e14 q x * h e24 r x)) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ = _ := by rw [hp]; ring

section Edge

variable (H : IsMoveSystem w h t K)

include H in
/-- The new vertex on an edge, carried round an open row of tetrahedra at the edge. -/
theorem edgeVertex_path (m : ℕ) (j : ι) : ∀ p q : Fin (m + 2) → ι, ∀ s : Fin (m + 1) → ι,
    K * ((∏ i : Fin (m + 1),
          t j (p i.castSucc) (q i.castSucc) (s i) (q i.succ) (p i.succ)) *
        ∏ i : Fin m, h j (p i.succ.castSucc) (q i.succ.castSucc)) =
      ∑ P, ∑ Q, ∑ y : Fin (m + 2) → ι, w P * w Q * (∏ i, w (y i)) *
        (t j P Q (y 0) (q 0) (p 0) *
          t j P Q (y (Fin.last _)) (q (Fin.last _)) (p (Fin.last _)) * h j P Q *
          (∏ i : Fin (m + 1), t P (p i.castSucc) (y i.castSucc) (s i) (y i.succ) (p i.succ) *
            t Q (q i.castSucc) (y i.castSucc) (s i) (y i.succ) (q i.succ) *
            h (y i.castSucc) (y i.succ) (s i)) *
          ∏ i, h P (y i) (p i) * h Q (y i) (q i)) := by
  induction m with
  | zero =>
    intro p q s
    simp only [Nat.reduceAdd, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one, Fin.castSucc_zero,
      Fin.succ_zero_eq_one]
    rw [← H.tetrahedronVertex]
    refine sum_congr rfl fun P _ => sum_congr rfl fun Q _ => ?_
    rw [← (piFinTwoEquiv fun _ => ι).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => sum_congr rfl fun u _ => ?_
    simp only [piFinTwoEquiv_symm_apply, Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one,
      show Fin.last 1 = 1 from rfl]
    have h₁ : t j (p 0) (q 0) r Q P = t j P Q r (q 0) (p 0) := H.t_swap23 _ _ _ _ _ _
    have h₂ : t j (p 1) (q 1) u Q P = t j P Q u (q 1) (p 1) := H.t_swap23 _ _ _ _ _ _
    have h₃ : t (p 0) (p 1) (s 0) u r P = t P (p 0) r (s 0) u (p 1) := by
      rw [H.t_swap23 (p 0), H.t_swap12, H.t_swap23 P]
    have h₄ : t (q 0) (q 1) (s 0) u r Q = t Q (q 0) r (s 0) u (q 1) := by
      rw [H.t_swap23 (q 0), H.t_swap12, H.t_swap23 Q]
    have h₅ : h (p 0) P r = h P r (p 0) := H.h_rotate _ _ _
    have h₆ : h (p 1) P u = h P u (p 1) := H.h_rotate _ _ _
    have h₇ : h (q 0) Q r = h Q r (q 0) := H.h_rotate _ _ _
    have h₈ : h (q 1) Q u = h Q u (q 1) := H.h_rotate _ _ _
    have h₉ : h (s 0) r u = h r u (s 0) := H.h_rotate _ _ _
    rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
    ring
  | succ m ih =>
    intro p q s
    have hh := ih (fun i => p i.castSucc) (fun i => q i.castSucc) (fun i => s i.castSucc)
    rw [Fin.prod_univ_castSucc
        (fun i : Fin (m + 2) => t j (p i.castSucc) (q i.castSucc) (s i) (q i.succ) (p i.succ)),
      Fin.prod_univ_castSucc
        (fun i : Fin (m + 1) => h j (p i.succ.castSucc) (q i.succ.castSucc))]
    simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero] at hh ⊢
    rw [show ∀ A B C D : R, K * (A * B * (C * D)) = K * (A * C) * (B * D) from
      fun _ _ _ _ => by ring, hh]
    simp only [sum_mul]
    refine sum_congr rfl fun P _ => sum_congr rfl fun Q _ => ?_
    conv_rhs => rw [← (Fin.snocEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    set p₀ := p (Fin.last (m + 1)).castSucc
    set q₀ := q (Fin.last (m + 1)).castSucc
    set p₁ := p (Fin.last (m + 2))
    set q₁ := q (Fin.last (m + 2))
    set y₀ := y (Fin.last (m + 1))
    set s₀ := s (Fin.last (m + 1))
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
    have hp := H.pentagon j p₀ P p₁ q₀ Q q₁ y₀ s₀
    have hq : ∀ x, t j P Q x q₁ p₁ * t p₀ P y₀ x s₀ p₁ * t q₀ Q y₀ x s₀ q₁ *
        (h P p₁ x * h Q q₁ x * h y₀ s₀ x) =
        t j P Q x q₁ p₁ * (t P p₀ y₀ s₀ x p₁ * t Q q₀ y₀ s₀ x q₁) *
          (h P x p₁ * h Q x q₁ * h y₀ x s₀) := fun x => by
      rw [H.t_swap12 p₀, H.t_swap12 q₀, H.h_swap12 P p₁, H.h_swap12 Q q₁, H.h_swap12 y₀ s₀]
      ring
    simp only [hq] at hp
    rw [H.t_swap23 j p₀ q₀ y₀] at hp
    have hstep : ∀ A : R, A * t j P Q y₀ q₀ p₀ * (t j p₀ q₀ s₀ q₁ p₁ * h j p₀ q₀) =
        ∑ x, A * (w x * (t j P Q x q₁ p₁ * (t P p₀ y₀ s₀ x p₁ * t Q q₀ y₀ s₀ x q₁) *
          (h P x p₁ * h Q x q₁ * h y₀ x s₀))) := fun A => by
      rw [← mul_sum, hp]; ring
    rw [show ∀ a b c d e f g : R, a * (b * c * d * e * f) * g = (a * b * d * e * f) * c * g from
      fun _ _ _ _ _ _ _ => by ring, hstep]
    refine sum_congr rfl fun x _ => ?_
    have e1 : ∏ i : Fin (m + 3), w ((Fin.snoc y x : Fin (m + 3) → ι) i) =
        (∏ i, w (y i)) * w x := by
      rw [Fin.prod_univ_castSucc]; simp
    have e2 : ∏ i : Fin (m + 2),
        t P (p i.castSucc) ((Fin.snoc y x : Fin (m + 3) → ι) i.castSucc) (s i)
            ((Fin.snoc y x : Fin (m + 3) → ι) i.succ) (p i.succ) *
          t Q (q i.castSucc) ((Fin.snoc y x : Fin (m + 3) → ι) i.castSucc) (s i)
            ((Fin.snoc y x : Fin (m + 3) → ι) i.succ) (q i.succ) *
          h ((Fin.snoc y x : Fin (m + 3) → ι) i.castSucc)
            ((Fin.snoc y x : Fin (m + 3) → ι) i.succ) (s i) =
        (∏ i : Fin (m + 1), t P (p i.castSucc.castSucc) (y i.castSucc) (s i.castSucc) (y i.succ)
            (p i.succ.castSucc) *
          t Q (q i.castSucc.castSucc) (y i.castSucc) (s i.castSucc) (y i.succ)
            (q i.succ.castSucc) *
          h (y i.castSucc) (y i.succ) (s i.castSucc)) *
          (t P p₀ y₀ s₀ x p₁ * t Q q₀ y₀ s₀ x q₁ * h y₀ x s₀) := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      rfl
    have e3 : ∏ i : Fin (m + 3), h P ((Fin.snoc y x : Fin (m + 3) → ι) i) (p i) *
          h Q ((Fin.snoc y x : Fin (m + 3) → ι) i) (q i) =
        (∏ i, h P (y i) (p i.castSucc) * h Q (y i) (q i.castSucc)) *
          (h P x p₁ * h Q x q₁) := by
      rw [Fin.prod_univ_castSucc]
      simp [p₁, q₁]
    have e0 : (Fin.snoc y x : Fin (m + 3) → ι) 0 = y 0 := by
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    rw [e0, e1, e2, e3, Fin.snoc_last]
    ring

include H in
/-- A new vertex on an edge `j` round which there are tetrahedra with `m + 2` apexes `cᵢ`: the
edges from the ends of `j` to the apexes are coloured `p i`, `q i`, that from `cᵢ` to the next
apex `s i`. -/
theorem edgeVertex {m : ℕ} (p q s : Fin (m + 2) → ι) :
    K * ∑ j, w j * ((∏ i, t j (p i) (q i) (s i) (q (i + 1)) (p (i + 1))) *
        ∏ i, h j (p i) (q i)) =
      ∑ P, ∑ Q, ∑ y : Fin (m + 2) → ι, w P * w Q * (∏ i, w (y i)) *
        ((∏ i, t P (p i) (y i) (s i) (y (i + 1)) (p (i + 1)) *
            t Q (q i) (y i) (s i) (y (i + 1)) (q (i + 1))) *
          ∏ i, h P (y i) (p i) * h Q (y i) (q i) * h (y i) (y (i + 1)) (s i)) := by
  have hl : Fin.last (m + 1) + 1 = (0 : Fin (m + 2)) := Fin.last_add_one _
  have hc : ∀ i : Fin (m + 1), i.castSucc + 1 = i.succ := fun i => Fin.coeSucc_eq_succ
  set pl := p (Fin.last (m + 1)) with hpl
  set ql := q (Fin.last (m + 1)) with hql
  set sl := s (Fin.last (m + 1)) with hsl
  calc _ = ∑ j, w j * (t j pl ql sl (q 0) (p 0) * (h j (p 0) (q 0) * h j pl ql) *
        (K * ((∏ i : Fin (m + 1),
          t j (p i.castSucc) (q i.castSucc) (s i.castSucc) (q i.succ) (p i.succ)) *
          ∏ i : Fin m, h j (p i.succ.castSucc) (q i.succ.castSucc)))) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i => h j (p i) (q i)),
          Fin.prod_univ_succ (fun i : Fin (m + 1) => h j (p i.castSucc) (q i.castSucc))]
        simp only [hc, hl, Fin.castSucc_zero]
        ring
    _ = ∑ P, ∑ Q, ∑ y : Fin (m + 2) → ι, w P * w Q * (∏ i, w (y i)) *
        ((∏ i : Fin (m + 1), t P (p i.castSucc) (y i.castSucc) (s i.castSucc) (y i.succ)
            (p i.succ) * t Q (q i.castSucc) (y i.castSucc) (s i.castSucc) (y i.succ) (q i.succ) *
            h (y i.castSucc) (y i.succ) (s i.castSucc)) *
          (∏ i, h P (y i) (p i) * h Q (y i) (q i)) *
          ∑ j, w j * (t j P Q (y 0) (q 0) (p 0) * t j P Q (y (Fin.last _)) ql pl *
            t j pl ql sl (q 0) (p 0) * (h j P Q * h j (p 0) (q 0) * h j pl ql))) := by
        simp only [edgeVertex_path H, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun P _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun Q _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => sum_congr rfl fun j _ => ?_
        ring
    _ = _ := by
        refine sum_congr rfl fun P _ => sum_congr rfl fun Q _ => sum_congr rfl fun y _ => ?_
        set yl := y (Fin.last (m + 1)) with hyl
        have hm : ∀ a b c d e f, t a b c d e f = t d b f a e c := fun a b c d e f => by
          rw [H.t_swap12, H.t_swap01, H.t_swap23, H.t_swap12]
        have hr : ∀ a b c d e f, t a b c d e f = t c e d f b a := fun a b c d e f => by
          rw [H.t_swap01, H.t_swap12, H.t_swap23]
        have hx : ∀ j, t yl P pl j ql Q * t (y 0) P (p 0) j (q 0) Q * t sl pl (p 0) j (q 0) ql *
            (h P Q j * h pl ql j * h (p 0) (q 0) j) = t j P Q (y 0) (q 0) (p 0) *
              t j P Q yl ql pl * t j pl ql sl (q 0) (p 0) *
                (h j P Q * h j (p 0) (q 0) * h j pl ql) := fun j => by
          rw [hm yl, hm (y 0), hm sl, ← H.h_rotate j P Q, ← H.h_rotate j pl ql,
            ← H.h_rotate j (p 0) (q 0)]
          ring
        rw [← sum_congr rfl fun j _ => congrArg (w j * ·) (hx j),
          H.pentagon yl (y 0) P Q sl pl ql (p 0) (q 0)]
        rw [← hr P pl yl sl (y 0) (p 0), ← hr Q ql yl sl (y 0) (q 0)]
        simp only [Fin.prod_univ_castSucc, prod_mul_distrib, hc, hl, ← hyl, ← hpl, ← hql, ← hsl]
        ring

end Edge

end IsMoveSystem

end Canon.RobertsDouble
