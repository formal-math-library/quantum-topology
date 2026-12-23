import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Words
import Canon.PrTensor.Presentation.Proofs.GridPoints.ChartWords
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridPlaces
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridPush
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridSpine

/-!
# Words for the cells of points of grids

Every cell of a point of a grid is a functor of the spine of the point: a product, over the colours
of the cell, of composites of cells of the spine in both directions.  It depends only on the cells
of the spine of these colours between the indices, and is cocontinuous in each of them.

## Main result

* `BraidedDualizability.BrTensModel.isCellWord`: the cells of a point depend only on the cells of
  the spine that they use.
-/

universe u

noncomputable section

open CategoryTheory PrTensor

namespace BraidedDualizability.BrTensModel

open Canon (IsCocontinuousBilinear IsCocontinuousLinear)
open TensModel
open ComparisonTheorems.TCPresentation.Points (colour_induction isColourSum_removeColour singleColour)

variable {k : Type u} [Field k] {n r s N : ℕ}

/-- The cell of a point of a grid at a subset and a box. -/
@[simps]
def GridPoint.cellFunctor {P Q : Type} [Preorder P] [Preorder Q] (L : GridData k n P Q)
    (S : Fin n → Bool) {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q) :
    GridPoint L ⥤ (L.plane S).Cell i j h p q g where
  obj x := x.cell S h g
  map f := GridPoint.Hom.box f S h g

variable (L : GridData k n (Fin (r + 1)) (Fin (s + 1))) (e : Fin N ≃ Fin n × Fin r × Fin s)

/-! ### The cells of points -/

/-- The cells of points at the subset `S` and the indices `i ≤ j` and `p ≤ q` depend only on the
cells of the spine of these colours between these indices. -/
def IsCellWord (S : Fin n → Bool) (i j : Fin (r + 1)) (h : i ≤ j) (p q : Fin (s + 1)) (g : p ≤ q) :
    Prop :=
  (gridChart L e).IsWord (fun c : Fin N => Uses e S i j p q c) (GridPoint.cellFunctor L S h g)

namespace IsCellWord

variable {L e} {S : Fin n → Bool} {i j l : Fin (r + 1)} {h : i ≤ j} {h' : j ≤ l}
  {p q t : Fin (s + 1)} {g : p ≤ q} {g' : q ≤ t}

/-- Composites in the first direction. -/
theorem comp (a : IsCellWord L e S i j h p q g) (b : IsCellWord L e S j l h' p q g) :
    IsCellWord L e S i l (h.trans h') p q g :=
  a.prod (fun c => by
      have := Fin.le_def.1 h
      have := Fin.le_def.1 h'
      unfold Uses
      constructor
      · rintro ⟨h₁, ⟨h₂, h₃⟩, h₄⟩
        exact (lt_or_ge (Fin.val (e c).2.1) (Fin.val j)).imp (fun h => ⟨h₁, ⟨h₂, h⟩, h₄⟩)
          fun h => ⟨h₁, ⟨h, h₃⟩, h₄⟩
      · rintro (⟨h₁, ⟨h₂, h₃⟩, h₄⟩ | ⟨h₁, ⟨h₂, h₃⟩, h₄⟩)
        · exact ⟨h₁, ⟨h₂, by omega⟩, h₄⟩
        · exact ⟨h₁, ⟨by omega, h₃⟩, h₄⟩)
    (fun c hc hc' => absurd hc.2.1.2 (not_lt.2 hc'.2.1.1)) b
    ⟨((L.plane S).row p q g).cocontinuous_left h h',
      ((L.plane S).row p q g).cocontinuous_right h h'⟩
    (NatIso.ofComponents (fun x => ((x.point S).row p q g).compIso h h')
      fun f => (((f.app S).app p q g).comp_comm h h').symm)

/-- Composites in the second direction. -/
theorem vcomp (a : IsCellWord L e S i j h p q g) (b : IsCellWord L e S i j h q t g') :
    IsCellWord L e S i j h p t (g.trans g') :=
  a.prod (fun c => by
      have := Fin.le_def.1 g
      have := Fin.le_def.1 g'
      unfold Uses
      constructor
      · rintro ⟨h₁, h₄, h₂, h₃⟩
        exact (lt_or_ge (Fin.val (e c).2.2) (Fin.val q)).imp (fun h => ⟨h₁, h₄, h₂, h⟩)
          fun h => ⟨h₁, h₄, h, h₃⟩
      · rintro (⟨h₁, h₄, h₂, h₃⟩ | ⟨h₁, h₄, h₂, h₃⟩)
        · exact ⟨h₁, h₄, h₂, by omega⟩
        · exact ⟨h₁, h₄, by omega, h₃⟩)
    (fun c hc hc' => absurd hc.2.2.2 (not_lt.2 hc'.2.2.1)) b
    ⟨((L.plane S).vprod g g').cocontinuous_left i j h,
      ((L.plane S).vprod g g').cocontinuous_right i j h⟩
    (NatIso.ofComponents (fun x => (x.point S).vcompIso g g' h)
      fun f => ((f.app S).vcomp_comm g g' h).symm)

/-- Products. -/
theorem prod {T U W : Fin n → Bool} (σ : IsColourSum T U W) (a : IsCellWord L e T i j h p q g)
    (b : IsCellWord L e U i j h p q g) : IsCellWord L e W i j h p q g :=
  PrOp2.Chart.IsWord.prod (fun c : Fin N => by
      have := (σ (e c).1).2
      unfold Uses
      rw [this, Bool.or_eq_true]
      tauto)
    (fun (c : Fin N) hc hc' => by simpa [hc.1, hc'.1] using (σ (e c).1).1) a b
    ⟨((L.prod σ).row p q g).cocontinuous_left i j h,
      ((L.prod σ).row p q g).cocontinuous_right i j h⟩
    (NatIso.ofComponents (fun x => x.mulIso σ h g) fun f => (f.mulIso_comm σ h g).symm)

variable (L e S)

/-- The cells over an index of the first direction are units. -/
theorem unit (i : Fin (r + 1)) (g : p ≤ q) : IsCellWord L e S i i le_rfl p q g :=
  PrOp2.Chart.isWord_const (fun _ hc => absurd hc.2.1.1 (not_le.2 hc.2.1.2))
    (NatIso.ofComponents (fun x => ((x.point S).row p q g).unitIso i)
      fun f => (Category.id_comp _).trans (((f.app S).app p q g).unit_comm i).symm)

/-- The cells over an index of the second direction are units. -/
theorem vunit (h : i ≤ j) (p : Fin (s + 1)) : IsCellWord L e S i j h p p le_rfl :=
  PrOp2.Chart.isWord_const (fun _ hc => absurd hc.2.2.1 (not_le.2 hc.2.2.2))
    (NatIso.ofComponents (fun x => (x.point S).vunitIso p h)
      fun f => (Category.id_comp _).trans ((f.app S).vunit_comm p h).symm)

variable {S} in
/-- The cells without colours are units. -/
theorem one (hS : IsColourEmpty S) (h : i ≤ j) (g : p ≤ q) : IsCellWord L e S i j h p q g :=
  PrOp2.Chart.isWord_const (fun (c : Fin N) hc => by simpa [hS (e c).1] using hc.1)
    (NatIso.ofComponents (fun x => x.oneIso hS h g)
      fun f => (Category.id_comp _).trans (f.oneIso_comm hS h g).symm)

/-- The cells of the spine. -/
theorem atom (c : Fin N) : IsCellWord L e (singleColour (e c).1) (e c).2.1.castSucc (e c).2.1.succ
    Fin.castSucc_lt_succ.le (e c).2.2.castSucc (e c).2.2.succ Fin.castSucc_lt_succ.le :=
  ⟨Pi.eval (fun c : Fin N => (boxCode L (e c)).Obj) c, (isFunctorOf_eval (k := k)
    (C := fun c : Fin N => (boxCode L (e c)).Obj) c).congr fun c' => (usesBox_id_iff e c' c).symm,
      ⟨Iso.refl _⟩⟩

end IsCellWord

/-- Every cell of a point of a grid depends only on the cells of the spine of its colours between
its indices, and is cocontinuous and linear in each of them. -/
theorem isCellWord (S : Fin n → Bool) (i j : Fin (r + 1)) (h : i ≤ j) (p q : Fin (s + 1))
    (g : p ≤ q) : IsCellWord L e S i j h p q g := by
  have box : ∀ b : Fin n × Fin r × Fin s, IsCellWord L e (singleColour b.1) b.2.1.castSucc
      b.2.1.succ Fin.castSucc_lt_succ.le b.2.2.castSucc b.2.2.succ Fin.castSucc_lt_succ.le :=
    e.surjective.forall.2 fun c => IsCellWord.atom L e c
  have row : ∀ (t : Fin n) (b : Fin s) (i j : Fin (r + 1)) (h : i ≤ j),
      IsCellWord L e (singleColour t) i j h b.castSucc b.succ Fin.castSucc_lt_succ.le := by
    intro t b i j
    induction j using Fin.induction with
    | zero =>
      intro h
      obtain rfl := Fin.le_zero_iff.1 h
      exact IsCellWord.unit L e _ _ _
    | succ a ih =>
      intro h
      by_cases ha : i ≤ a.castSucc
      · exact (ih ha).comp (box (t, a, b))
      · obtain rfl : i = a.succ := le_antisymm h (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 ha))
        exact IsCellWord.unit L e _ _ _
  have single : ∀ (t : Fin n) (p q : Fin (s + 1)) (g : p ≤ q),
      IsCellWord L e (singleColour t) i j h p q g := by
    intro t p q
    induction q using Fin.induction with
    | zero =>
      intro g
      obtain rfl := Fin.le_zero_iff.1 g
      exact IsCellWord.vunit L e _ _ _
    | succ b ih =>
      intro g
      by_cases hb : p ≤ b.castSucc
      · exact (ih hb).vcomp (row t b i j h)
      · obtain rfl : p = b.succ := le_antisymm g (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hb))
        exact IsCellWord.vunit L e _ _ _
  induction S using colour_induction with
  | h₀ E hE => exact IsCellWord.one L e hE h g
  | h₁ t S ht ih => exact (single t p q g).prod (isColourSum_removeColour ht) ih

/-! ### Images and restrictions as 1-cells -/

end BraidedDualizability.BrTensModel
