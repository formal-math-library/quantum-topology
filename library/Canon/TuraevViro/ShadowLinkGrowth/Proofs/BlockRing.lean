/-
Two octahedra with a loop about a common vertex.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StellarSymbols

/-!
# A loop on a pair of octahedra

An octahedron is the sum of four tetrahedra round a diagonal `d` from a vertex `u` to the opposite
one: the four other vertices are joined to the ends of `d` in the colours `A n`, `B n` and to the
next one in the colour `z n`.  A loop of colour `p` about `u` on a triangle with the vertices `0`,
`1` moves the ends of the edges from `u` to them along an edge coloured `p`.  On two such
octahedra, glued along the other triangles at `u`, this is the loop on the triangle with the
vertices `2`, `3`: the edge `p` is carried across the tetrahedra by the Biedenharn–Elliott
identity alone.

## Main results

* `Canon.RobertsDouble.IsMoveSystem.ringOctahedron`
* `Canon.RobertsDouble.IsMoveSystem.ringOctahedron_slide`
-/

noncomputable section

namespace Canon.RobertsDouble

open Finset

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- Four tetrahedra round the diagonal of an octahedron. -/
def IsMoveSystem.ringOctahedron (w : ι → R) (h : ι → ι → ι → R)
    (t : ι → ι → ι → ι → ι → ι → R) (A B z : Fin 4 → ι) : R :=
  ∑ d, w d * ((∏ n, h d (A n) (B n)) * ∏ n, t d (A n) (B n) (z n) (B (n + 1)) (A (n + 1)))

/-- A square of a sum that factors through two variables. -/
private theorem sum_mul_sum_sq {κ : Type*} [Fintype κ] (u v : ι → R) (c : κ → R)
    (P Q : ι → κ → R) :
    ∑ g, ∑ b, u g * v b * (∑ k, c k * P g k * Q b k) ^ 2 =
      ∑ k, ∑ l, c k * c l * (∑ g, u g * (P g k * P g l)) * ∑ b, v b * (Q b k * Q b l) := by
  simp only [sq, mul_sum, sum_mul]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm_cycle]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun g _ => by ring

namespace IsMoveSystem

variable {w : ι → R} {h : ι → ι → ι → R} {t : ι → ι → ι → ι → ι → ι → R} {K : R}

/-- The two tetrahedra at the new edge from the moved vertex. -/
private def oldSide (h : ι → ι → ι → R) (t : ι → ι → ι → ι → ι → ι → R)
    (p A B A' B' z γ d e : ι) : R :=
  h d γ B * (t γ p A e B d * t d γ B z B' A')

/-- The two tetrahedra at the new edge from the old vertex. -/
private def newSide (h : ι → ι → ι → R) (t : ι → ι → ι → ι → ι → ι → R)
    (p A B A' B' z f d e : ι) : R :=
  h e f B' * (t d p e f B' A' * t B e A f z B')

/-- A tetrahedron of the loop on the first one at the diagonal. -/
private theorem loop_diagonal (H : IsMoveSystem w h t K) (p d z a b γ β Ba Bb : ι) :
    h z γ β * t z b a p γ β * t d γ Ba z Bb β =
      ∑ e, w e * (h p d e * h a Ba e * h b Bb e *
        (t γ p a e Ba d * t β p b e Bb d * t e a Ba z Bb b)) := by
  have hp := H.pentagon γ β p d z a Ba b Bb
  rw [(H.t_swap01 γ β z b a p).trans <| (H.t_swap12 γ z β b p a).trans <|
      (H.t_swap01 z γ β p b a).trans (H.t_swap23 z β γ p a b),
    (H.t_swap23 γ β z Bb Ba d).trans (H.t_swap12 γ d Ba Bb z β)] at hp
  rw [show h z γ β = h γ β z from H.h_rotate _ _ _, mul_comm (h γ β z), mul_right_comm, ← hp]
  refine sum_congr rfl fun e _ => congrArg _ ?_
  rw [(H.t_swap12 z a b e Bb Ba).trans <| (H.t_swap01 a z b Bb e Ba).trans <|
    (H.t_swap23 a b z Bb Ba e).trans (H.t_swap12 a e Ba Bb z b)]
  ring

/-- The sum over the new edge is carried to the next triangle. -/
private theorem slide_edge (H : IsMoveSystem w h t K) (p A B A' B' z d e d' e' : ι) :
    ∑ γ, w γ * h p A γ * h γ A' z *
        (oldSide h t p A B A' B' z γ d e * oldSide h t p A B A' B' z γ d' e') =
      ∑ f, w f * h p A' f * h A z f *
        (newSide h t p A B A' B' z f d e * newSide h t p A B A' B' z f d' e') := by
  have h₁ : ∀ γ, oldSide h t p A B A' B' z γ d e = ∑ f, w f * (h p A' f * h e B' f * h A z f *
      (t d p e f B' A' * t γ p A f z A' * t B e A f z B')) := fun γ => by
    have hp := H.pentagon d γ p A' B e B' A z
    rw [(H.t_swap12 d γ B A e p).trans (H.t_swap23 γ d B e A p)] at hp
    rw [oldSide, mul_comm, ← hp]
    exact sum_congr rfl fun f _ => congrArg _ (by ring)
  have h₂ : ∀ f, ∑ γ, w γ * (t γ p A f z A' * (t γ p A e' B d' * t d' γ B z B' A') *
      (h p A γ * h A' z γ * h d' B γ)) = newSide h t p A B A' B' z f d' e' := fun f => by
    have hp := H.pentagon f e' p A B' A' z d' B
    rw [(H.t_swap12 f e' B' d' A' p).trans <| (H.t_swap01 e' f B' A' d' p).trans <|
        (H.t_swap23 e' B' f A' p d').trans <| (H.t_swap12 e' d' p A' f B').trans
          (H.t_swap01 d' e' p f A' B'),
      (H.t_swap12 f e' B' B z A).trans <| (H.t_swap01 e' f B' z B A).trans <|
        (H.t_swap23 e' B' f z A B).trans (H.t_swap12 e' B A z f B')] at hp
    rw [newSide, show h e' f B' = h f e' B' from H.h_swap _ _ _, mul_comm (h f e' B'), ← hp]
    refine sum_congr rfl fun γ _ => congrArg _ ?_
    rw [(H.t_swap12 f p A' γ z A).trans <| (H.t_swap01 p f A' z γ A).trans <|
        (H.t_swap23 p A' f z A γ).trans (H.t_swap12 p γ A z f A'),
      (H.t_swap12 e' p d' γ B A).trans <| (H.t_swap01 p e' d' B γ A).trans <|
        (H.t_swap23 p d' e' B A γ).trans (H.t_swap12 p γ A B e' d'),
      (H.t_swap01 B' A' d' γ B z).trans <| (H.t_swap12 B' d' A' γ z B).trans <|
        (H.t_swap01 d' B' A' z γ B).trans (H.t_swap23 d' A' B' z B γ)]
    ring
  simp only [h₁, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [← h₂ f]
  simp only [mul_sum]
  refine sum_congr rfl fun γ _ => ?_
  rw [oldSide, newSide, show h γ A' z = h A' z γ from H.h_rotate _ _ _,
    show h e B' f = h e f B' from H.h_swap12 _ _ _,
    show h d' γ B = h d' B γ from H.h_swap12 _ _ _]
  ring

/-- **A loop carried along a vertex of two glued octahedra.**  The loop on the triangle with the
vertices `0`, `1` equals that on the triangle with the vertices `2`, `3`. -/
theorem ringOctahedron_slide (H : IsMoveSystem w h t K) (p : ι) (A B z : Fin 4 → ι) :
    ∑ β, ∑ γ, w β * w γ * h (z 0) β γ ^ 2 * h (A 1) β p * h (A 0) γ p *
        t (z 0) (A 1) (A 0) p γ β ^ 2 * (h β (A 2) (z 1) * h γ (A 3) (z 3)) *
        ringOctahedron w h t ![γ, β, A 2, A 3] B z ^ 2 =
      ∑ g, ∑ f, w g * w f * h (z 2) g f ^ 2 * h (A 2) g p * h (A 3) f p *
        t (z 2) (A 2) (A 3) p f g ^ 2 * (h (A 1) g (z 1) * h (A 0) f (z 3)) *
        ringOctahedron w h t ![A 0, A 1, g, f] B z ^ 2 := by
  let c : ι × ι → R := fun k => w k.1 * w k.2 * h p k.1 k.2 * h (A 0) (B 0) k.2 *
    h (A 1) (B 1) k.2 * h k.1 (A 2) (B 2) * h k.1 (A 3) (B 3) *
    (t k.2 (A 0) (B 0) (z 0) (B 1) (A 1) * t k.1 (A 2) (B 2) (z 2) (B 3) (A 3))
  let P (γ : ι) (k : ι × ι) : R := oldSide h t p (A 0) (B 0) (A 3) (B 3) (z 3) γ k.1 k.2
  let Q (β : ι) (k : ι × ι) : R := oldSide h t p (A 1) (B 1) (A 2) (B 2) (z 1) β k.1 k.2
  let P' (f : ι) (k : ι × ι) : R := newSide h t p (A 0) (B 0) (A 3) (B 3) (z 3) f k.1 k.2
  let Q' (g : ι) (k : ι × ι) : R := newSide h t p (A 1) (B 1) (A 2) (B 2) (z 1) g k.1 k.2
  have hl : ∀ β γ, h (z 0) β γ * t (z 0) (A 1) (A 0) p γ β *
      ringOctahedron w h t ![γ, β, A 2, A 3] B z = ∑ k, c k * P γ k * Q β k := fun β γ => by
    rw [ringOctahedron, mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun d _ => ?_
    simp only [Fin.prod_univ_four, Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [show h (z 0) β γ = h (z 0) γ β from H.h_swap12 _ _ _]
    calc _ = w d * h d γ (B 0) * h d β (B 1) * h d (A 2) (B 2) * h d (A 3) (B 3) *
          (t d β (B 1) (z 1) (B 2) (A 2) * t d (A 2) (B 2) (z 2) (B 3) (A 3) *
            t d (A 3) (B 3) (z 3) (B 0) γ) *
          (h (z 0) γ β * t (z 0) (A 1) (A 0) p γ β * t d γ (B 0) (z 0) (B 1) β) := by ring
      _ = _ := by
        rw [H.loop_diagonal, mul_sum]
        refine sum_congr rfl fun e _ => ?_
        simp only [c, P, Q, oldSide]
        rw [H.t_swap23 d (A 3) (B 3) (z 3) (B 0) γ]
        ring
  have hr : ∀ g f, h (z 2) g f * t (z 2) (A 2) (A 3) p f g *
      ringOctahedron w h t ![A 0, A 1, g, f] B z = ∑ k, c k * P' f k * Q' g k := fun g f => by
    rw [ringOctahedron, mul_sum, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp only [Fin.prod_univ_four, Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [show h (z 2) g f = h (z 2) f g from H.h_swap12 _ _ _,
      H.t_swap23 e g (B 2) (z 2) (B 3) f]
    calc _ = w e * h e (A 0) (B 0) * h e (A 1) (B 1) * h e g (B 2) * h e f (B 3) *
          (t e (A 0) (B 0) (z 0) (B 1) (A 1) * t e (A 1) (B 1) (z 1) (B 2) g *
            t e f (B 3) (z 3) (B 0) (A 0)) *
          (h (z 2) f g * t (z 2) (A 2) (A 3) p f g * t e f (B 3) (z 2) (B 2) g) := by ring
      _ = _ := by
        rw [H.loop_diagonal, mul_sum]
        refine sum_congr rfl fun d _ => ?_
        simp only [c, P', Q', newSide]
        have hf : ∀ f' a b, t f' p a d b e = t d p e f' b a := fun f' a b =>
          (H.t_swap12 f' p a d b e).trans <| (H.t_swap01 p f' a b d e).trans <|
            (H.t_swap23 p a f' b e d).trans (H.t_swap12 p d e b f' a)
        have hg : t e (A 1) (B 1) (z 1) (B 2) g = t (B 1) e (A 1) g (z 1) (B 2) :=
          (H.t_swap01 _ _ _ _ _ _).trans (H.t_swap12 _ _ _ _ _ _)
        have hz : t e f (B 3) (z 3) (B 0) (A 0) = t (B 0) e (A 0) f (z 3) (B 3) :=
          (H.t_swap01 _ _ _ _ _ _).trans ((H.t_swap23 _ _ _ _ _ _).trans (H.t_swap12 _ _ _ _ _ _))
        rw [hf, hf, hg, hz, H.t_swap23 d (A 3) (B 3) (z 2) (B 2) (A 2),
          show h p e d = h p d e from H.h_swap12 _ _ _,
          show h e (A 0) (B 0) = h (A 0) (B 0) e from H.h_rotate _ _ _,
          show h e (A 1) (B 1) = h (A 1) (B 1) e from H.h_rotate _ _ _,
          show h (A 2) (B 2) d = h d (A 2) (B 2) from (H.h_rotate _ _ _).symm,
          show h (A 3) (B 3) d = h d (A 3) (B 3) from (H.h_rotate _ _ _).symm]
        ring
  let U (γ : ι) : R := w γ * h p (A 0) γ * h γ (A 3) (z 3)
  let V (β : ι) : R := w β * h p (A 1) β * h β (A 2) (z 1)
  let U' (f : ι) : R := w f * h p (A 3) f * h (A 0) (z 3) f
  let V' (g : ι) : R := w g * h p (A 2) g * h (A 1) (z 1) g
  have hrot : ∀ a b : ι, h a b p = h p a b := fun a b => (H.h_rotate p a b).symm
  calc _ = ∑ γ, ∑ β, U γ * V β * (∑ k, c k * P γ k * Q β k) ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun γ _ => sum_congr rfl fun β _ => ?_
        rw [← hl, hrot, hrot]
        simp only [U, V]
        ring
    _ = ∑ f, ∑ g, U' f * V' g * (∑ k, c k * P' f k * Q' g k) ^ 2 := by
        rw [sum_mul_sum_sq, sum_mul_sum_sq]
        exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
          simp only [U, V, U', V', P, Q, P', Q', slide_edge H]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun g _ => sum_congr rfl fun f _ => ?_
        rw [← hr, hrot, hrot, show h (A 1) g (z 1) = h (A 1) (z 1) g from H.h_swap12 _ _ _,
          show h (A 0) f (z 3) = h (A 0) (z 3) f from H.h_swap12 _ _ _]
        simp only [U', V']
        ring

end IsMoveSystem

end Canon.RobertsDouble

end
