import Canon.Published3.PolyhedralGluing.Cut
import Canon.Lemmas.Links3.PolyhedralGluing.Sphere
import Canon.Lemmas.Links3.PolyhedralGluing.Theta

/-!
# Tests for cutting a gluing of polyhedra along a surface

Cutting the three-sphere along a sphere disconnects it, a ball is cut into two halves, and cutting
along the empty surface changes nothing.  In general, three sides start at every new vertex, the new
faces lie in the boundary, and the two copies of every disc can be glued back.
-/

namespace Published3.PolyhedralGluing.CutSanity

open Surface CutSide

variable {D : Type*} [Finite D] {G : PolyhedralGluing D}

/-! ### Examples -/

/-- **The three-sphere cut along a sphere** is not connected: there is a set of sides that the cut
gluing preserves and that holds some of the sides only. -/
theorem cut_sphere : ∃ f : Sphere.equator.CutSide → Bool, Function.Surjective f ∧
    ∀ u, f ((Sphere.lens.cut Sphere.equator).next u) = f u ∧
      f ((Sphere.lens.cut Sphere.equator).flip u) = f u ∧
      f ((Sphere.lens.cut Sphere.equator).glue u) = f u := by
  let f : Sphere.equator.CutSide → Bool
    | segment x => x.2.1 == 1
    | arc p => p.2.1 == 1
    | disc p => p.2.1 == 1
  have hne : ∀ d, Sphere.lens.glue d ≠ d := by decide
  refine ⟨f, fun b => ?_, fun u => ⟨?_, ?_, ?_⟩⟩
  · cases b
    exacts [⟨segment ⟨true, 0⟩, rfl⟩, ⟨segment ⟨true, 1⟩, rfl⟩]
  · show f (CutSide.next u) = f u
    obtain ⟨d, i⟩ | ⟨d, i⟩ | ⟨d, i⟩ := u <;> (revert d i; decide)
  · show f (CutSide.flip u) = f u
    obtain ⟨d, i⟩ | ⟨d, i⟩ | ⟨d, i⟩ := u <;> (revert d i; decide)
  · show f (CutSide.glue u) = f u
    obtain ⟨d, i⟩ | ⟨d, i⟩ | ⟨d, i⟩ := u
    · rw [show CutSide.glue (segment (S := Sphere.equator) ⟨d, i⟩) = _ from if_neg (hne d)]
      revert d i
      decide
    · rw [show CutSide.glue (arc (S := Sphere.equator) ⟨d, i⟩) = _ from if_neg (hne d)]
      revert d i
      decide
    · rfl

/-- **The northern copy of a disc.**  A ball with three edges from the north pole to the south pole,
numbered from west to east, is cut along the disc of its equator.  The sides of the new face of the
northern half follow each other from east to west, so that the face is on their left. -/
theorem cut_ball (i : ZMod 3) :
    (Theta.ball.cut Theta.disc).flip (arc ⟨(i, true), (0 : Fin 1)⟩) =
        disc ⟨(i, true), (0 : Fin 1)⟩ ∧
      (Theta.ball.cut Theta.disc).next (disc ⟨(i, true), (0 : Fin 1)⟩) =
        disc ⟨(i - 1, true), (0 : Fin 1)⟩ :=
  ⟨rfl, rfl⟩

/-- **Cutting along the empty surface** changes nothing. -/
theorem cut_empty (S : G.Surface) (hS : ∀ d, S.count d = 0) : ∃ e : D ≃ S.CutSide,
    ∀ d, e (G.next d) = (G.cut S).next (e d) ∧ e (G.flip d) = (G.cut S).flip (e d) ∧
      e (G.glue d) = (G.cut S).glue (e d) := by
  have hp : IsEmpty (Crossing S.count) := ⟨fun p => by
    have := p.2.2
    have := hS p.1
    omega⟩
  have hext : ∀ {x y : Place S.count}, x.1 = y.1 → segment (S := S) x = segment y :=
    fun {x y} h => congrArg segment (Place.ext_val h (by
      have := x.2.2
      have := y.2.2
      have := hS x.1
      have := hS y.1
      omega))
  refine ⟨.ofBijective (fun d => segment ⟨d, 0⟩) ⟨fun d e h => ?_, ?_⟩, fun d => ⟨?_, ?_, ?_⟩⟩
  · exact congrArg Sigma.fst (Sum.inl.inj h)
  · rintro (x | p | p)
    exacts [⟨x.1, hext rfl⟩, hp.elim p, hp.elim p]
  · exact (dif_neg (by simp [hS]) : CutSide.next (segment (S := S) ⟨d, 0⟩) = _).symm
  · exact hext rfl
  · show segment _ = CutSide.glue (segment (S := S) ⟨d, 0⟩)
    by_cases h : G.glue d = d
    · rw [show CutSide.glue (segment (S := S) ⟨d, 0⟩) = _ from if_pos h]
      exact hext h
    · rw [show CutSide.glue (segment (S := S) ⟨d, 0⟩) = _ from if_neg h]
      exact hext rfl

/-! ### Properties -/

/-- **The number of sides.**  A crossing divides the side on which it lies, and it gives two new
sides. -/
theorem card_cutSide (S : G.Surface) :
    Nat.card S.CutSide = Nat.card D + 3 * Nat.card (Crossing S.count) := by
  let e : Place S.count ⊕ Crossing S.count ⊕ Crossing S.count ≃ S.CutSide :=
    { toFun := Sum.elim .segment (Sum.elim .arc .disc)
      invFun := fun
        | segment x => .inl x
        | arc p => .inr (.inl p)
        | disc p => .inr (.inr p)
      left_inv := by rintro (x | p | p) <;> rfl
      right_inv := by rintro (x | p | p) <;> rfl }
  have := Fintype.ofFinite D
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  ring

/-- **New vertices.** At a crossing `p` of the surface three sides start one after the other, before
the first one comes again: a piece of the old side, an arc, and a side of a copy of a disc. -/
theorem next_flip_place (S : G.Surface) (p : Crossing S.count) :
    (G.cut S).next ((G.cut S).flip (segment p.place)) = arc (p.reverse G.flip S.count_flip) ∧
      (G.cut S).next ((G.cut S).flip (arc (p.reverse G.flip S.count_flip))) = disc (S.arc p) ∧
      (G.cut S).next ((G.cut S).flip (disc (S.arc p))) = segment p.place := by
  have hp := p.2.2
  have hflip : (p.reverse G.flip S.count_flip).reverse G.flip S.count_flip = p :=
    Crossing.ext_val (G.flip_flip _) (by
      simp only [Crossing.reverse, Fin.val_cast, Fin.val_rev, S.count_flip]
      omega)
  refine ⟨?_, ?_, ?_⟩
  · refine (dif_pos ?_).trans (congrArg arc (Crossing.ext_val rfl ?_))
    · show S.count p.1 + 1 - (p.2.1 + 1 + 1) < S.count (G.flip p.1)
      rw [S.count_flip]
      omega
    · show S.count p.1 + 1 - (p.2.1 + 1 + 1) = S.count p.1 - (p.2.1 + 1)
      omega
  · show disc (S.arc ((p.reverse G.flip S.count_flip).reverse G.flip S.count_flip)) = _
    rw [hflip]
  · show segment (S.arc (S.arc p)).place = _
    rw [S.arc_arc]

/-- **The boundary.** Both copies of every disc lie in the boundary, and a piece of an old face lies
in the boundary when the old face does. -/
theorem glue_eq_iff (S : G.Surface) : (∀ p, (G.cut S).glue (disc p) = disc p) ∧
    (∀ x, (G.cut S).glue (segment x) = segment x ↔ G.glue x.1 = x.1) ∧
    ∀ p, (G.cut S).glue (arc p) = arc p ↔ G.glue p.1 = p.1 := by
  refine ⟨fun p => rfl, fun x => ⟨fun h => by_contra fun h' => ?_, fun h => if_pos h⟩,
    fun p => ⟨fun h => by_contra fun h' => ?_, fun h => if_pos h⟩⟩
  · rw [show (G.cut S).glue (segment x) = _ from if_neg h'] at h
    exact h' (congrArg Sigma.fst (Sum.inl.inj h))
  · rw [show (G.cut S).glue (arc p) = _ from if_neg h'] at h
    have h₁ : G.glue (S.arc p).1 = p.1 := congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj h))
    refine G.not_sameCycle_glue _ (G.glue_ne_of_sameCycle (S.sameCycle_arc p) h') ?_
    rw [h₁]
    exact (S.sameCycle_arc p).symm

/-- **The two copies of a disc** can be glued back: they have the same sides in opposite orders. -/
theorem next_disc (S : G.Surface) (p q : Crossing S.count)
    (h : (G.cut S).next (disc p) = disc q) : (G.cut S).next (disc (S.arc q)) = disc (S.arc p) := by
  have hp := p.2.2
  obtain rfl : S.arc (p.reverse G.flip S.count_flip) = q := Sum.inr.inj (Sum.inr.inj h)
  show disc (S.arc ((S.arc (S.arc _)).reverse G.flip S.count_flip)) = _
  rw [S.arc_arc]
  refine congrArg (fun p => disc (S.arc p)) (Crossing.ext_val (G.flip_flip _) ?_)
  simp only [Crossing.reverse, Fin.val_cast, Fin.val_rev, S.count_flip]
  omega

end Published3.PolyhedralGluing.CutSanity
