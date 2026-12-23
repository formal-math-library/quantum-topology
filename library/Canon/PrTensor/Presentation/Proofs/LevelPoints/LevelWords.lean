import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Places
import Canon.PrTensor.Presentation.Proofs.GridPoints.ChartWords
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LevelSpine

/-!
# Words for the cells of points of level diagrams

Every cell of a point of a level diagram is a functor of the spine of the point: a product, over the
colours of the cell, of composites of cells of the spine.  It depends only on the cells of the spine
of these colours between the indices, and is cocontinuous in each of them.  So the images and the
restrictions of points are 1-cells between the charts.  In a level diagram of the Morita 3-category
the products are Deligne–Kelly products, so the cells at steps are universal.

## Main definitions and results

* `BraidedDualizability.TensModel.isCellWord`: the cells of a point depend only on the cells of the
  spine that they use.
* `BraidedDualizability.TensModel.isHom_levelChart`: the restriction of the image of a point, as a
  1-cell between charts.
* `BraidedDualizability.TensModel.isUniversalWord_cell`: the cells at steps are universal.
-/

universe u

noncomputable section

open CategoryTheory PrTensor

namespace BraidedDualizability.TensModel

open ComparisonTheorems.TCPresentation.Points (Uses colour_induction isColourSum_removeColour singleColour
  uses_singleColour_iff)

variable {k : Type u} [Field k] {n r N : ℕ}

/-- The cell of a point of a level diagram at a subset and a pair of indices. -/
@[simps]
def LevelPoint.cellFunctor {P : Type} [Preorder P] (L : LevelData k n P) (S : Fin n → Bool)
    {i j : P} (h : i ≤ j) : LevelPoint L ⥤ (L.collage S).Cell i j h where
  obj x := x.cell S h
  map f := (f.app S).app i j h

variable (L : LevelData k n (Fin (r + 1))) (e : Fin N ≃ Fin n × Fin r)

/-- The cells of points at the subset `S` and the indices `i ≤ j` depend only on the cells of the
spine of these colours between these indices. -/
def IsCellWord (S : Fin n → Bool) (i j : Fin (r + 1)) (h : i ≤ j) : Prop :=
  (levelChart L e).IsWord (fun c : Fin N => Uses e S i j c) (LevelPoint.cellFunctor L S h)

namespace IsCellWord

variable {L e} {S : Fin n → Bool} {i j l : Fin (r + 1)} {h : i ≤ j} {h' : j ≤ l}

/-- Composites. -/
theorem comp (a : IsCellWord L e S i j h) (b : IsCellWord L e S j l h') :
    IsCellWord L e S i l (h.trans h') :=
  a.prod (fun c : Fin N => by
      have := Fin.le_def.1 h
      have := Fin.le_def.1 h'
      unfold Uses
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact (lt_or_ge (Fin.val (e c).2) (Fin.val j)).imp (fun h => ⟨h₁, h₂, h⟩)
          fun h => ⟨h₁, h, h₃⟩
      · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
        · exact ⟨h₁, h₂, by omega⟩
        · exact ⟨h₁, by omega, h₃⟩)
    (fun c hc hc' => absurd hc.2.2 (not_lt.2 hc'.2.1)) b
    ⟨(L.collage S).cocontinuous_left h h', (L.collage S).cocontinuous_right h h'⟩
    (NatIso.ofComponents (fun x => (x.point S).compIso h h')
      fun f => ((f.app S).comp_comm h h').symm)

/-- Products. -/
theorem prod {T U W : Fin n → Bool} (σ : IsColourSum T U W) (a : IsCellWord L e T i j h)
    (b : IsCellWord L e U i j h) : IsCellWord L e W i j h :=
  PrOp2.Chart.IsWord.prod (fun c : Fin N => by
      have := (σ (e c).1).2
      unfold Uses
      rw [this, Bool.or_eq_true]
      tauto)
    (fun (c : Fin N) hc hc' => by simpa [hc.1, hc'.1] using (σ (e c).1).1) a b
    ⟨(L.prod σ).cocontinuous_left i j h, (L.prod σ).cocontinuous_right i j h⟩
    (NatIso.ofComponents (fun x => x.mulIso σ h) fun f => (f.mulIso_comm σ h).symm)

variable (L e S)

/-- The cells over an index are units. -/
theorem unit (i : Fin (r + 1)) : IsCellWord L e S i i le_rfl :=
  PrOp2.Chart.isWord_const (fun _ hc => absurd hc.2.1 (not_le.2 hc.2.2))
    (NatIso.ofComponents (fun x => (x.point S).unitIso i)
      fun f => (Category.id_comp _).trans ((f.app S).unit_comm i).symm)

variable {S} in
/-- The cells without colours are units. -/
theorem one (hS : IsColourEmpty S) (h : i ≤ j) : IsCellWord L e S i j h :=
  PrOp2.Chart.isWord_const (fun (c : Fin N) hc => by simpa [hS (e c).1] using hc.1)
    (NatIso.ofComponents (fun x => x.oneIso hS h)
      fun f => (Category.id_comp _).trans (f.oneIso_comm hS h).symm)

/-- The cells of the spine. -/
theorem atom (c : Fin N) : IsCellWord L e (singleColour (e c).1) (e c).2.castSucc (e c).2.succ
    Fin.castSucc_lt_succ.le :=
  ⟨Pi.eval (fun c : Fin N => (stepCode L (e c)).Obj) c, (isFunctorOf_eval (k := k)
    (C := fun c : Fin N => (stepCode L (e c)).Obj) c).congr
      fun c' => (uses_singleColour_iff e c' c).symm, ⟨Iso.refl _⟩⟩

end IsCellWord

/-- Every cell of a point of a level diagram depends only on the cells of the spine of its colours
between its indices, and is cocontinuous and linear in each of them. -/
theorem isCellWord (S : Fin n → Bool) (i j : Fin (r + 1)) (h : i ≤ j) : IsCellWord L e S i j h := by
  have step : ∀ b : Fin n × Fin r, IsCellWord L e (singleColour b.1) b.2.castSucc b.2.succ
      Fin.castSucc_lt_succ.le :=
    e.surjective.forall.2 fun c => IsCellWord.atom L e c
  have single : ∀ (t : Fin n) (i j : Fin (r + 1)) (h : i ≤ j),
      IsCellWord L e (singleColour t) i j h := by
    intro t i j
    induction j using Fin.induction with
    | zero =>
      intro h
      obtain rfl := Fin.le_zero_iff.1 h
      exact IsCellWord.unit L e _ _
    | succ a ih =>
      intro h
      by_cases ha : i ≤ a.castSucc
      · exact (ih ha).comp (step (t, a))
      · obtain rfl : i = a.succ := le_antisymm h (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 ha))
        exact IsCellWord.unit L e _ _
  induction S using colour_induction with
  | h₀ E hE => exact IsCellWord.one L e hE h
  | h₁ t S ht ih => exact (single t i j h).prod (isColourSum_removeColour ht) ih

/-! ### Images and restrictions as 1-cells -/

/-- The image of a point under a morphism of level diagrams, restricted to subsets and indices, is a
1-cell between the charts: it sends a cell of the spine to the one whose restriction uses it. -/
theorem isHom_levelChart {L' : LevelData k n (Fin (r + 1))} (G : LevelHom L L') {n' r' N' : ℕ}
    (e' : Fin N' ≃ Fin n' × Fin r') (φ : ColourMap n' n) (f : Fin (r' + 1) →o Fin (r + 1))
    (α : Fin N → Option (Fin N')) (hα : ∀ c c', α c = some c' ↔
      Uses e (φ.toFun (singleColour (e' c').1)) (f (e' c').2.castSucc) (f (e' c').2.succ) c) :
    PrOp2.Chart.IsHom (levelChart L e) (levelChart (L'.pullback φ f) e')
      (α, LevelPoint.push G ⋙ LevelPoint.restrict L' φ f) := by
  refine PrOp2.Chart.isHom_of_isWord fun c' => PrOp2.Chart.IsWord.congr (fun c => (hα c c').symm) ?_
  exact PrOp2.Chart.IsWord.comp (isCellWord L e (φ.toFun (singleColour (e' c').1)) _ _
    (f.monotone (Fin.castSucc_lt_succ (i := (e' c').2)).le)) ((G.hom _).cocontinuous _ _ _)

/-! ### Universal restrictions -/

variable {L e}

/-- **The cells at steps are universal**: in a level diagram of the Morita 3-category, the cell of a
subset at a pair of consecutive indices is a Deligne–Kelly product of the cells of its colours. -/
theorem isUniversalWord_cell (hL : L.IsMoritaLevel) (S : Fin n → Bool) {i j : Fin (r + 1)}
    (h : i ≤ j) (hij : Fin.val j = i + 1) :
    (levelChart L e).IsUniversalWord (D := ((L.collage S).hom i j h).toPr)
      (fun c : Fin N => Uses e S i j c) (LevelPoint.cellFunctor L S h) := by
  obtain ⟨a, rfl, rfl⟩ : ∃ a : Fin r, i = a.castSucc ∧ j = a.succ :=
    ⟨⟨i, by omega⟩, rfl, Fin.ext hij⟩
  have single : ∀ c : Fin n × Fin r, (levelChart L e).IsUniversalWord (D := (stepCode L c).toPr)
      (fun c' : Fin N => Uses e (singleColour c.1) c.2.castSucc c.2.succ c')
        (LevelPoint.cellFunctor L (singleColour c.1) (Fin.castSucc_lt_succ (i := c.2)).le) :=
    e.surjective.forall.2 fun c => ⟨Pi.eval (fun c : Fin N => (stepCode L (e c)).Obj) c,
      (isUniversalOf_eval (C := (levelFamily L e).cat) c).congr
        fun c' => (uses_singleColour_iff e c' c).symm, ⟨Iso.refl _⟩⟩
  induction S using colour_induction with
  | h₀ E hE =>
    exact PrOp2.Chart.isUniversalWord_const (fun (c : Fin N) hc => by simpa [hE (e c).1] using hc.1)
      (hL.isUnitCollage hE _ _ _) (NatIso.ofComponents (fun x => x.oneIso hE _)
        fun f => (Category.id_comp _).trans (f.oneIso_comm hE _).symm)
  | h₁ t S ht ih =>
    have σ := isColourSum_removeColour ht
    exact (single (t, a)).prod (fun c : Fin N => by
        have := (σ (e c).1).2
        unfold Uses
        rw [this, Bool.or_eq_true]
        tauto)
      (fun (c : Fin N) hc hc' => by simpa [hc.1, hc'.1] using (σ (e c).1).1) ih
      (hL.isDeligneProduct σ _ _ _) (NatIso.ofComponents (fun x => x.mulIso σ _)
        fun f => (f.mulIso_comm σ _).symm)

end BraidedDualizability.TensModel
