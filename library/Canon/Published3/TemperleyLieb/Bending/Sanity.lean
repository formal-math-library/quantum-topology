import Canon.Published3.TemperleyLieb.Bending
import Canon.Lemmas.TemperleyLieb.Count
import Canon.Lemmas.TemperleyLieb.Pivotal
import Canon.Lemmas.TemperleyLieb.PartialTrace

/-!
# Tests for bending Temperley–Lieb diagrams

Values on matchings of four and six points on a line; the nested matching becomes the identity
diagram; bending in two steps and bending back; bending one strand up or down; reading a diagram as
a link state; the number of diagrams. On morphisms: bending is natural, it turns the identity into
the coevaluation, and it is the isomorphism that Mathlib attaches to a dual object.
-/

namespace Published3.TemperleyLieb.BendingSanity

open CategoryTheory MonoidalCategory TemperleyLiebB Sum

variable {a b c d m n n' : ℕ}

/-! ### Diagrams -/

/-- Two nested arcs over four points of a line become two vertical strands. -/
theorem bend_nested_four :
    bend (show 0 + 4 = 2 + 2 from rfl)
        ⟨Sum.map id ![3, 2, 1, 0], by decide⟩ = Diagram.id 2 := by
  decide

/-- Two arcs side by side over four points of a line become the generator on two strands: an arc at
the bottom and an arc at the top. -/
theorem bend_side_by_side_four :
    bend (show 0 + 4 = 2 + 2 from rfl)
        ⟨Sum.map id ![1, 0, 3, 2], by decide⟩ = Diagram.cupCap 0 (by decide) := by
  decide

/-- The ends are carried around the right end: the matching of six points with an arc from the first
to the last point over two arcs side by side becomes the diagram with a vertical strand on the left,
an arc at the bottom and an arc at the top on its right. -/
theorem bend_six :
    bend (show 0 + 6 = 3 + 3 from rfl)
        ⟨Sum.map id ![5, 2, 1, 4, 3, 0], by decide⟩ = Diagram.cupCap 1 (by decide) := by
  decide

/-- The points on the left of the line stay at the top: an arc over the first two points of six
stays an arc at the top, and an arc around the last four points with one arc below it becomes an arc
at the bottom and a strand from the first bottom to the last top point. -/
theorem bend_six_skew :
    (bend (show 0 + 6 = 3 + 3 from rfl) ⟨Sum.map id ![1, 0, 5, 4, 3, 2], by decide⟩).1 =
      Sum.elim ![inr 2, inl 2, inl 1] ![inr 1, inr 0, inl 0] := by
  decide

/-- The bottom points of a bent diagram: the `i`-th of them is the `i`-th point of the line from the
right. -/
theorem bendPoints_inl (h : m + n = 0 + (n + m)) (i : Fin m) :
    bendPoints h (inl i) = inr (Fin.natAdd n i.rev) := by
  apply (boundaryEquiv 0 (n + m)).injective
  apply Fin.ext
  rw [val_boundaryEquiv, boundaryPos_bendPoints, val_boundaryEquiv]
  simp only [boundaryPos, Fin.val_natAdd, Fin.val_rev]
  omega

/-- The top points of a bent diagram are the first points of the line. -/
theorem bendPoints_inr (h : m + n = 0 + (n + m)) (j : Fin n) :
    bendPoints h (inr j) = inr (Fin.castAdd m j) := by
  apply (boundaryEquiv 0 (n + m)).injective
  apply Fin.ext
  rw [val_boundaryEquiv, boundaryPos_bendPoints, val_boundaryEquiv]
  simp only [boundaryPos, Fin.val_castAdd]
  omega

/-- The pairing of a bent diagram joins the images of the points that the diagram joins. -/
theorem bend_apply (h : a + b = c + d) (D : Diagram a b) (x : Fin a ⊕ Fin b) :
    (bend h D).1 (bendPoints h x) = bendPoints h (D.1 x) := by
  change bendPoints h (D.1 ((bendPoints h).symm (bendPoints h x))) = _
  rw [Equiv.symm_apply_apply]

/-- A pairing `E` is the bent diagram when it joins the images of the points that the diagram
joins. -/
theorem eq_bend (h : a + b = c + d) (D : Diagram a b) (E : Diagram c d)
    (hE : ∀ x, E.1 (bendPoints h x) = bendPoints h (D.1 x)) : E = bend h D := by
  apply Subtype.ext
  funext y
  obtain ⟨x, rfl⟩ := (bendPoints h).surjective y
  rw [hE, bend_apply]

/-- Points that keep their positions along the boundary are the same. -/
theorem eq_of_boundaryPos_eq {x y : Fin a ⊕ Fin b} (h : boundaryPos x = boundaryPos y) : x = y := by
  apply (boundaryEquiv a b).injective
  apply Fin.ext
  rw [val_boundaryEquiv, val_boundaryEquiv, h]

/-- Without a change of the numbers of points nothing moves. -/
theorem bend_refl (D : Diagram a b) : bend rfl D = D := by
  refine (eq_bend rfl D D fun x => ?_).symm
  have key : ∀ x : Fin a ⊕ Fin b, bendPoints rfl x = x := fun x =>
    eq_of_boundaryPos_eq (boundaryPos_bendPoints rfl x)
  rw [key, key]

/-- Bending in two steps. -/
theorem bend_bend {e f : ℕ} (h : a + b = c + d) (h' : c + d = e + f) (D : Diagram a b) :
    bend h' (bend h D) = bend (h.trans h') D := by
  refine eq_bend _ _ _ fun x => ?_
  have key : ∀ x : Fin a ⊕ Fin b, bendPoints (h.trans h') x = bendPoints h' (bendPoints h x) :=
    fun x => eq_of_boundaryPos_eq (by simp only [boundaryPos_bendPoints])
  rw [key, key, bend_apply, bend_apply]

/-- Bending back. -/
theorem bend_symm (h : a + b = c + d) (D : Diagram c d) : (bend h).symm D = bend h.symm D := by
  rw [Equiv.symm_apply_eq, bend_bend, bend_refl]

/-- `n` nested arcs over `2 n` points of a line become `n` vertical strands. -/
theorem bend_rainbowCup (h : 0 + (n + n) = n + n) :
    bend h (Diagram.rainbowCup n) = Diagram.id n := by
  rw [← Equiv.eq_symm_apply, bend_symm]
  refine eq_bend _ _ _ ?_
  rintro (i | j)
  · rw [bendPoints_inl]
    change inr (Fin.rev _) = bendPoints _ (inr i)
    rw [bendPoints_inr]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_natAdd, Fin.val_castAdd]
    omega
  · rw [bendPoints_inr]
    change inr (Fin.rev _) = bendPoints _ (inl j)
    rw [bendPoints_inl]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_natAdd, Fin.val_castAdd]
    omega

/-- Bending one strand: the last bottom point is moved to the right end of the top edge. -/
theorem bend_one (h : (m + 1) + n = m + (n + 1)) (D : Diagram (m + 1) n) : bend h D = D.bend := by
  refine (eq_bend _ _ _ fun x => ?_).symm
  have key : ∀ x : Fin (m + 1) ⊕ Fin n, bendPoints h x = bendEquiv m n x := fun x =>
    eq_of_boundaryPos_eq (by rw [boundaryPos_bendPoints, boundaryPos_bendEquiv])
  rw [key, key]
  exact bendPartner_apply D.1 x

/-- Bending the last top end down: one strand is added on the right of the diagram, and its top end
is joined to the last top point of the diagram by an arc. -/
theorem bend_last_top (h : n + (m + 1) = (n + 1) + m) (D : Diagram n (m + 1)) :
    bend h D = (D.tensor (Diagram.id 1)).comp (Diagram.id (m + 1)).bend.flip := by
  have e := Diagram.flip_bend D.flip
  rw [Diagram.flip_flip] at e
  rw [← e]
  refine (eq_bend _ _ _ fun x => ?_).symm
  have key : ∀ x : Fin n ⊕ Fin (m + 1), bendPoints h x = (bendEquiv m n x.swap).swap := by
    intro x
    apply eq_of_boundaryPos_eq
    rw [boundaryPos_bendPoints]
    rcases x with i | j
    · rw [Sum.swap_inl, bendEquiv_inr]
      simp [boundaryPos]
    · induction j using Fin.lastCases with
      | last =>
        rw [Sum.swap_inr, bendEquiv_inl_last]
        simp [boundaryPos]
      | cast i =>
        rw [Sum.swap_inr, bendEquiv_inl_castSucc]
        simp only [boundaryPos, Sum.swap_inl, Fin.val_castSucc]
        omega
  rw [key, key]
  change Sum.swap (bendEquiv m n (Sum.swap (D.1 (Sum.swap ((bendEquiv m n).symm (Sum.swap
    (Sum.swap (bendEquiv m n x.swap)))))))) = _
  rw [Sum.swap_swap, Equiv.symm_apply_apply, Sum.swap_swap]

/-- An `n`-diagram read as a link state on `2 n` points without defects: the points on the first
edge keep their places, and those on the second edge follow in the reverse order. -/
theorem bend_linkState (h : n + n = (n + n) + 0) (D : Diagram n n) (i j : Fin n)
    (hij : D.1 (inl i) = inr j) :
    (bend h D).1 (inl (Fin.castAdd n i)) = inl (Fin.natAdd n j.rev) := by
  have e1 : bendPoints h (inl i) = inl (Fin.castAdd n i) :=
    eq_of_boundaryPos_eq (by rw [boundaryPos_bendPoints]; rfl)
  have e2 : bendPoints h (inr j) = inl (Fin.natAdd n j.rev) :=
    eq_of_boundaryPos_eq (by
      rw [boundaryPos_bendPoints]
      simp only [boundaryPos, Fin.val_natAdd, Fin.val_rev]
      omega)
  rw [← e1, bend_apply, hij, e2]

/-- There are as many crossingless matchings of `2 n` points on a line as diagrams on `n` strands:
the Catalan number of `n`. -/
theorem card_matchings (n : ℕ) : Fintype.card (Diagram 0 (n + n)) = catalan n := by
  rw [Fintype.card_congr (bend (show 0 + (n + n) = n + n from Nat.zero_add _)), card_diagram_self]

/-- Bending around the left end of the strip gives the half turn of bending around the right end:
there the first `n` points of the line become the bottom points, in the reverse order. -/
theorem rot_bend (h : 0 + (n + n) = n + n) (D : Diagram 0 (n + n)) (i j : Fin n)
    (hij : D.1 (inr (Fin.castAdd n i)) = inr (Fin.natAdd n j)) :
    (bend h D).rot.1 (inl i.rev) = inr j := by
  have e : D = bend h.symm (bend h D) := by rw [bend_bend, bend_refl]
  rw [e, ← bendPoints_inr h.symm, bend_apply] at hij
  have hj : (inr (Fin.natAdd n j) : Fin 0 ⊕ Fin (n + n)) = bendPoints h.symm (inl j.rev) := by
    rw [bendPoints_inl, Fin.rev_rev]
  rw [hj, EmbeddingLike.apply_eq_iff_eq] at hij
  change rotEquiv n n ((bend h D).1 (rotEquiv n n (inl i.rev))) = _
  rw [rotEquiv_inl, Fin.rev_rev, hij, rotEquiv_inl, Fin.rev_rev]

/-- The colourings compatible with a bent diagram are those of the diagram: the colours of the last
points of the line, in the reverse order, are those of the bottom points. -/
theorem colMatrix_bend (C : Type*) (h : m + n = 0 + (n + m)) (D : Diagram m n) (X : Fin 0 → C)
    (Y : Fin (n + m) → C) :
    colMatrix C (bend h D).1 X Y =
      colMatrix C D.1 (fun i => Y (Fin.natAdd n i.rev)) (fun j => Y (Fin.castAdd m j)) := by
  classical
  have key : Sum.elim (fun i => Y (Fin.natAdd n i.rev)) (fun j => Y (Fin.castAdd m j)) =
      Sum.elim X Y ∘ bendPoints h := by
    funext x
    rcases x with i | j
    · rw [Function.comp_apply, bendPoints_inl, elim_inl, elim_inr]
    · rw [Function.comp_apply, bendPoints_inr, elim_inr, elim_inr]
  have e : Compat (bend h D).1 (Sum.elim X Y) ↔ Compat D.1 (Sum.elim X Y ∘ bendPoints h) := by
    unfold Compat
    rw [← (bendPoints h).forall_congr_right]
    simp only [bend_apply, Function.comp_apply]
  unfold colMatrix wt
  rw [key]
  exact if_congr e rfl rfl

/-- Bending is natural: strands added on the right of a diagram do not interfere with a diagram
placed on top. -/
theorem bend_comp (h : m + n = 0 + (n + m)) (h' : m + n' = 0 + (n' + m)) (D : Diagram m n)
    (E : Diagram n n') :
    (bend h D).loops (E.tensor (Diagram.id m)) = D.loops E ∧
      (bend h D).comp (E.tensor (Diagram.id m)) = bend h' (D.comp E) := by
  classical
  have hD := D.isPairing
  have hE := E.isPairing
  have e1 := colMatrix_mul (C := Bool) (bend h D).isPairing (E.tensor (Diagram.id m)).isPairing
  have e2 : colMatrix Bool (bend h D).1 * colMatrix Bool (E.tensor (Diagram.id m)).1 =
      2 ^ (D.loops E) • colMatrix Bool (bend h' (D.comp E)).1 := by
    ext X Z
    rw [Matrix.mul_apply, Matrix.smul_apply, colMatrix_bend]
    have k1 := congrFun (congrFun (colMatrix_mul (C := Bool) hD hE)
      (fun i => Z (Fin.natAdd n' i.rev))) (fun j => Z (Fin.castAdd m j))
    rw [Matrix.mul_apply, Matrix.smul_apply, Fintype.card_bool] at k1
    refine Eq.trans ?_ k1
    have k3 : ∀ Y : Fin (n + m) → Bool, colMatrix Bool (bend h D).1 X Y *
        colMatrix Bool (E.tensor (Diagram.id m)).1 Y Z =
        colMatrix Bool D.1 (fun i => Y (Fin.natAdd n i.rev)) (fun j => Y (Fin.castAdd m j)) *
          (colMatrix Bool E.1 (fun j => Y (Fin.castAdd m j)) (fun j => Z (Fin.castAdd m j)) *
            (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℕ) (fun i => Y (Fin.natAdd n i))
              (fun i => Z (Fin.natAdd n' i))) := by
      intro Y
      rw [colMatrix_bend]
      congr 1
      refine (colMatrix_tensorPartner Bool E.1 (idPartner m) Y Z).trans ?_
      rw [colMatrix_idPartner]
    rw [Finset.sum_congr rfl fun Y _ => k3 Y]
    refine (sum_fin_add_pi (C := Bool) (m := n) (m' := m) (fun Y₁ Y₂ =>
      colMatrix Bool D.1 (fun i => Y₂ i.rev) Y₁ *
        (colMatrix Bool E.1 Y₁ (fun j => Z (Fin.castAdd m j)) *
          (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℕ) Y₂ (fun i => Z (Fin.natAdd n' i))))).trans ?_
    refine Finset.sum_congr rfl fun Y₁ _ => ?_
    rw [Finset.sum_eq_single (fun i : Fin m => Z (Fin.natAdd n' i))]
    · rw [Matrix.one_apply_eq, mul_one]
    · intro Y₂ _ hne
      rw [Matrix.one_apply_ne hne, mul_zero, mul_zero]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  rw [e1, Fintype.card_bool] at e2
  obtain ⟨h1, h2⟩ := eq_of_pow_smul_colMatrix_eq
    (isPairing_stack (bend h D).isPairing (E.tensor (Diagram.id m)).isPairing)
    (bend h' (D.comp E)).isPairing e2
  exact ⟨h1, Subtype.ext h2⟩

/-! ### Morphisms -/

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- Bending a diagram with a coefficient. -/
theorem bendHom_single (h : a + b = c + d) (D : Diagram a b) (r : k) :
    bendHom (δ := δ) h (Finsupp.single D r : Diagram a b →₀ k) =
      (Finsupp.single (bend h D) r : Diagram c d →₀ k) :=
  Finsupp.domLCongr_single (bend h) D r

/-- Bending is natural: a morphism placed on top of the strands that stay in place can be composed
before or after bending. -/
theorem bendHom_comp (h : m + n = 0 + (n + m)) (h' : m + n' = 0 + (n' + m))
    (f : TLCat.obj k δ m ⟶ TLCat.obj k δ n) (g : TLCat.obj k δ n ⟶ TLCat.obj k δ n') :
    bendHom h f ≫ (g ▷ TLCat.obj k δ m) = bendHom h' (f ≫ g) := by
  have key : ∀ (x : Diagram m n →₀ k) (y : Diagram n n' →₀ k),
      compose δ (Finsupp.domLCongr (R := k) (bend h) x)
          (tensorLin y (Finsupp.single (Diagram.id m) 1)) =
        Finsupp.domLCongr (R := k) (bend h') (compose δ x y) := by
    intro x y
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | single D r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | single E s =>
        obtain ⟨h₁, h₂⟩ := bend_comp h h' D E
        rw [Finsupp.domLCongr_single, tensorLin_single_single, compose_single_single,
          compose_single_single, Finsupp.domLCongr_single, h₁, h₂, mul_one]
  exact key f g

/-- The identity of `m` bent to a line is the coevaluation of `m`: `m` nested arcs. -/
theorem bendHom_id (h : m + m = 0 + (m + m)) :
    bendHom h (𝟙 (TLCat.obj k δ m)) =
      @ExactPairing.coevaluation _ _ _ (TLCat.obj k δ m) (TLCat.obj k δ m)
        (TLCat.exactPairing m) := by
  refine (bendHom_single h (Diagram.id m) 1).trans ?_
  rw [← bend_rainbowCup h.symm, bend_bend, bend_refl]
  rfl

/-- **Duality.** Bending a morphism from `m` to `n` to a line is the coevaluation of `m` followed by
the morphism with `m` strands on its right. -/
theorem bendHom_eq_coevaluation_comp (h : m + n = 0 + (n + m))
    (f : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    bendHom h f = @ExactPairing.coevaluation _ _ _ (TLCat.obj k δ m) (TLCat.obj k δ m)
        (TLCat.exactPairing m) ≫ (f ▷ TLCat.obj k δ m) := by
  have e := bendHom_comp (show m + m = 0 + (m + m) by omega) h (𝟙 (TLCat.obj k δ m)) f
  rw [Category.id_comp] at e
  exact e.symm.trans (congrArg₂ (· ≫ ·) (bendHom_id _) rfl)

/-- Bending is the isomorphism `Hom(X ⊗ Y, Z) ≅ Hom(X, Z ⊗ Y*)` of Mathlib for an object `Y` with a
dual, at `X` the unit object, `Y = m` and `Z = n`. -/
theorem tensorRightHomEquiv_eq_bendHom (h : m + n = 0 + (n + m))
    (f : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    @tensorRightHomEquiv _ _ _ (𝟙_ (TLCat k δ)) (TLCat.obj k δ m) (TLCat.obj k δ m)
        (TLCat.obj k δ n) (TLCat.exactPairing m) ((λ_ (TLCat.obj k δ m)).hom ≫ f) =
      bendHom h f := by
  rw [bendHom_eq_coevaluation_comp]
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight, leftUnitor_whiskerRight,
    Category.assoc, Iso.inv_hom_id_assoc, id_whiskerLeft, unitors_equal]

/-- The trace of an endomorphism of `n` is the endomorphism bent to a line and closed by `n` nested
arcs. -/
theorem rightTrace_eq_bendHom_comp (h : n + n = 0 + (n + n))
    (f : TLCat.obj k δ n ⟶ TLCat.obj k δ n) :
    PivotalCategoryB.rightTrace f = bendHom h f ≫
      (Finsupp.single (Diagram.rainbowCap n) 1 : Diagram (n + n) 0 →₀ k) := by
  refine (TLCat.rightTrace_eq f).trans ((compose_assoc δ _ _ _).symm.trans ?_)
  exact congrArg₂ (· ≫ ·) (bendHom_eq_coevaluation_comp h f).symm rfl

end Published3.TemperleyLieb.BendingSanity
