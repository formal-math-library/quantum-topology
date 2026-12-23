import Canon.Lemmas.Links3.PolyhedralGluing.Theta
import Canon.Lemmas.Links3.PolyhedralGluing.TorusCell
import Canon.Published3.PolyhedralGluing.Checkerboard
import Canon.Published3.PolyhedralGluing.Cut

/-!
# Tests for the checkerboard colourings of the surfaces of polyhedra

The regions are the polyhedra into which the discs cut the old ones.  A circle on a sphere has two
sides with different colours, and a circle on a torus that does not separate it has no colouring.
Colourings add up, and two colourings for the same discs agree or differ on a whole polyhedron.
-/

namespace Published3.PolyhedralGluing.CheckerboardSanity

open DiscSystem

variable {D : Type*} [Finite D] {G : PolyhedralGluing D}

/-! ### Regions -/

private theorem region_nextPiece (A : G.DiscSystem) (x : Place A.count) :
    A.region (A.nextPiece x) = A.region x :=
  Eq.symm <| Quot.sound <| Or.inl rfl

private theorem region_flipPiece (A : G.DiscSystem) (x : Place A.count) :
    A.region (A.flipPiece x) = A.region x :=
  Eq.symm <| Quot.sound <| Or.inr rfl

/-- The piece before a crossing lies in the region on the left of the arc that ends there. -/
private theorem region_arc_place (A : G.DiscSystem) (p : Crossing A.count) :
    A.region (A.arc p).place = A.region ⟨p.1, p.2.castSucc⟩ := by
  rw [← region_nextPiece A ⟨p.1, p.2.castSucc⟩]
  exact congrArg A.region (dif_pos p.2.2 : A.nextPiece ⟨p.1, p.2.castSucc⟩ = _).symm

/-- The piece before a crossing, seen from the other face. -/
private theorem region_reverse_place (A : G.DiscSystem) (p : Crossing A.count) :
    A.region (p.reverse G.flip A.count_flip).place = A.region ⟨p.1, p.2.castSucc⟩ := by
  rw [← region_flipPiece A ⟨p.1, p.2.castSucc⟩]
  refine congrArg A.region (Place.ext_val rfl ?_)
  have := p.2.2
  simp only [Crossing.place, Crossing.reverse, flipPiece, Fin.val_succ, Fin.val_cast, Fin.val_rev,
    Fin.val_castSucc]
  omega

/-- **The regions are the new polyhedra.** Two pieces of sides lie in one region when they are sides
of faces of one polyhedron after cutting along the discs. -/
theorem region_eq_iff (S : G.Surface) (x y : Place S.count) :
    S.region x = S.region y ↔ ∃ s ∈ Subgroup.closure {(G.cut S).next, (G.cut S).flip},
      s (.segment x) = .segment y := by
  set H := Subgroup.closure {(G.cut S).next, (G.cut S).flip}
  have hnext : (G.cut S).next ∈ H := Subgroup.subset_closure (Or.inl rfl)
  have hflip : (G.cut S).flip ∈ H := Subgroup.subset_closure (Or.inr rfl)
  constructor
  · intro h
    induction Quot.eqvGen_exact h with
    | rel x y hxy =>
      obtain rfl | rfl := hxy
      · by_cases hx : x.2.1 < S.count x.1
        · refine ⟨_, mul_mem hnext hnext, ?_⟩
          have h₁ : (G.cut S).next (.segment x) = .arc ⟨x.1, x.2.1, hx⟩ := dif_pos hx
          rw [Equiv.Perm.mul_apply, h₁, nextPiece, dif_pos hx]
          rfl
        · refine ⟨_, hnext, ?_⟩
          rw [nextPiece, dif_neg hx]
          exact dif_neg hx
      · exact ⟨_, hflip, rfl⟩
    | refl x => exact ⟨1, one_mem H, rfl⟩
    | symm x y _ ih =>
      obtain ⟨s, hs, h⟩ := ih (Quot.eqvGen_sound ‹_›)
      exact ⟨s⁻¹, inv_mem hs, by rw [← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩
    | trans x y z h₁ h₂ ih₁ ih₂ =>
      obtain ⟨s, hs, h⟩ := ih₁ (Quot.eqvGen_sound h₁)
      obtain ⟨t, ht, h'⟩ := ih₂ (Quot.eqvGen_sound h₂)
      exact ⟨t * s, mul_mem ht hs, by rw [Equiv.Perm.mul_apply, h, h']⟩
  · rintro ⟨s, hs, h⟩
    let f : S.CutSide → S.Region
      | .segment x => S.region x
      | .arc p => S.region (S.arc p).place
      | .disc p => S.region (S.arc p).place
    have hf : ∀ u, f (s u) = f u := by
      clear h
      induction hs using Subgroup.closure_induction with
      | mem s hs =>
        obtain rfl | rfl := hs
        · rintro (x | p | p)
          · refine Eq.trans ?_ (region_nextPiece S.toDiscSystem x)
            by_cases hx : x.2.1 < S.count x.1
            · rw [show (G.cut S).next (.segment x) = .arc ⟨x.1, x.2.1, hx⟩ from dif_pos hx,
                nextPiece, dif_pos hx]
            · rw [show (G.cut S).next (.segment x) = .segment ⟨G.next x.1, 0⟩ from dif_neg hx,
                nextPiece, dif_neg hx]
          · rfl
          · show S.region (S.arc (S.arc _)).place = S.region (S.arc p).place
            rw [S.arc_arc, region_arc_place, region_reverse_place]
        · rintro (x | p | p)
          · exact region_flipPiece S.toDiscSystem x
          · rfl
          · rfl
      | one => exact fun _ => rfl
      | mul s t _ _ hs ht => exact fun u => (hs _).trans (ht u)
      | inv s _ hs =>
        intro u
        rw [← hs (s⁻¹ u), Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    exact (hf _).symm.trans (congrArg f h)

/-- Whether a piece of a side is on the northern half of the ball. -/
private def north (x : Place Theta.disc.count) : Bool :=
  x.1.2 == (x.2 == 0)

/-- The regions north and south of the equator. -/
private theorem region_theta (x : Place Theta.disc.count) : Theta.disc.region x =
    Theta.disc.region ⟨(0, true), if north x then (0 : Fin 2) else (1 : Fin 2)⟩ := by
  obtain ⟨n, -, h⟩ : ∃ n ∈ Finset.range 3, ∃ m ∈ Finset.range 2, (Theta.disc.flipPiece)^[m]
      ((Theta.disc.flipPiece ∘ Theta.disc.nextPiece)^[n] x) =
        ⟨(0, true), if north x then (0 : Fin 2) else (1 : Fin 2)⟩ := by
    revert x
    decide
  obtain ⟨m, -, h⟩ := h
  rw [← h]
  have hm : ∀ m y, Theta.disc.region ((Theta.disc.flipPiece)^[m] y) = Theta.disc.region y := by
    intro m y
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', region_flipPiece, ih]
  rw [hm]
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.comp_apply, region_flipPiece, region_nextPiece, ← ih]

/-- Value: the equator cuts the surface of a ball into two regions. -/
theorem card_region_theta : Nat.card Theta.disc.Region = 2 := by
  refine (Nat.card_eq_of_bijective (β := Bool) (Quot.lift north ?_) ⟨?_, ?_⟩).trans
    (by simp)
  · rintro x _ (rfl | rfl) <;> revert x <;> decide
  · rintro ⟨x⟩ ⟨y⟩ h
    refine (region_theta x).trans (Eq.trans ?_ (region_theta y).symm)
    rw [show north x = north y from h]
  · intro b
    cases b
    exacts [⟨Theta.disc.region ⟨(0, true), (1 : Fin 2)⟩, rfl⟩,
      ⟨Theta.disc.region ⟨(0, true), (0 : Fin 2)⟩, rfl⟩]

/-! ### Colourings -/

/-- Example: the checkerboard colourings for the equator give different colours to the regions at
the two poles. -/
theorem isCheckerboardColouring_theta (c : Theta.disc.Region → Bool) :
    Theta.disc.IsCheckerboardColouring Set.univ c ↔
      c (Theta.disc.region ⟨(0, true), (0 : Fin 2)⟩) ≠
        c (Theta.disc.region ⟨(0, true), (1 : Fin 2)⟩) := by
  refine ⟨fun h => (h ⟨(0, true), (0 : Fin 1)⟩).2 trivial, fun h p => iff_of_true ?_ trivial⟩
  rw [region_theta, region_theta p.place]
  obtain ⟨⟨i, b⟩, j⟩ := p
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  cases b
  exacts [h.symm, h]

/-- Example: a circle that does not separate the torus has only one region at it, so there is no
checkerboard colouring. -/
theorem not_isCheckerboardColouring_torus (c : TorusCell.meridian.Region → Bool) :
    ¬ TorusCell.meridian.IsCheckerboardColouring Set.univ c := by
  intro h
  refine (h ⟨0, (0 : Fin 1)⟩).2 trivial (congrArg c ?_)
  set A := TorusCell.meridian.toDiscSystem
  have : (⟨0, (1 : Fin 2)⟩ : Place A.count) = A.flipPiece (A.nextPiece (A.flipPiece (A.nextPiece
    (A.nextPiece ⟨0, (0 : Fin 2)⟩)))) := by decide
  refine Eq.trans ?_ (congrArg A.region this).symm
  rw [region_flipPiece, region_nextPiece, region_flipPiece, region_nextPiece, region_nextPiece]
  rfl

/-- Property: colourings add up. -/
theorem isCheckerboardColouring_xor {A : G.DiscSystem} {X Y : Set A.Disc} {c c' : A.Region → Bool}
    (h : A.IsCheckerboardColouring X c) (h' : A.IsCheckerboardColouring Y c') :
    A.IsCheckerboardColouring (symmDiff X Y) fun r => xor (c r) (c' r) := by
  intro p
  rw [Set.mem_symmDiff, ← h p, ← h' p]
  show xor _ _ ≠ xor _ _ ↔ _
  generalize c (A.region p.place) = a, c (A.region ⟨p.1, p.2.castSucc⟩) = b,
    c' (A.region p.place) = a', c' (A.region ⟨p.1, p.2.castSucc⟩) = b'
  revert a b a' b'
  decide

/-- **Uniqueness.** Two colourings for the same discs agree on a whole polyhedron, or they differ in
all of its regions. -/
theorem xor_eq {A : G.DiscSystem} {X : Set A.Disc} {c c' : A.Region → Bool}
    (h : A.IsCheckerboardColouring X c) (h' : A.IsCheckerboardColouring X c') (x y : Place A.count)
    (hxy : ∃ s ∈ Subgroup.closure {G.next, G.flip}, s x.1 = y.1) :
    xor (c (A.region x)) (c' (A.region x)) = xor (c (A.region y)) (c' (A.region y)) := by
  let k : Place A.count → Bool := fun x => xor (c (A.region x)) (c' (A.region x))
  have hk : ∀ d (i : Fin (A.count d + 1)), k ⟨d, i⟩ = k ⟨d, 0⟩ := fun d i => by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      refine Eq.trans ?_ ih
      have := (h ⟨d, i⟩).trans (h' ⟨d, i⟩).symm
      revert this
      show _ → xor (c (A.region ⟨d, i.succ⟩)) (c' (A.region ⟨d, i.succ⟩)) =
        xor (c (A.region ⟨d, i.castSucc⟩)) (c' (A.region ⟨d, i.castSucc⟩))
      simp only [Crossing.place]
      generalize c (A.region ⟨d, i.succ⟩) = a, c (A.region ⟨d, i.castSucc⟩) = b,
        c' (A.region ⟨d, i.succ⟩) = a', c' (A.region ⟨d, i.castSucc⟩) = b'
      revert a b a' b'
      decide
  have hnext : ∀ d, k ⟨G.next d, 0⟩ = k ⟨d, 0⟩ := fun d => by
    rw [← hk d (Fin.last _)]
    show _ = xor _ _
    rw [← region_nextPiece A ⟨d, Fin.last _⟩, nextPiece, dif_neg (by simp)]
  have hflip : ∀ d, k ⟨G.flip d, 0⟩ = k ⟨d, 0⟩ := fun d => by
    rw [← hk (G.flip d) (Fin.cast (congrArg (· + 1) (A.count_flip d).symm) (Fin.rev 0))]
    show _ = xor _ _
    rw [← region_flipPiece A ⟨d, 0⟩]
    rfl
  obtain ⟨s, hs, hxy⟩ := hxy
  have hall : ∀ d, k ⟨s d, 0⟩ = k ⟨d, 0⟩ := by
    clear hxy
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      obtain rfl | rfl := hs
      exacts [hnext, hflip]
    | one => exact fun _ => rfl
    | mul s t _ _ hs ht => exact fun d => (hs _).trans (ht d)
    | inv s _ hs =>
      intro d
      rw [← hs (s⁻¹ d), Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  exact (hk x.1 x.2).trans ((hall x.1).symm.trans (hxy ▸ (hk y.1 y.2).symm))

end Published3.PolyhedralGluing.CheckerboardSanity
