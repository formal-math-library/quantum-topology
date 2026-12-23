import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Places
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Places of grids

A place of the grids with `m` colours on `{0, …, a}` and `{0, …, b}` restricts them to some
subsets of the colours and to some indices in both directions.  The boxes of one colour between
consecutive indices are numbered.  A morphism of places is a further restriction; it sends a
numbered box to the one whose restriction uses it.

## Main definitions

* `BraidedDualizability.BrTensModel.GridPlace`: the category of places.
* `BraidedDualizability.BrTensModel.GridPlace.base`: the places of the restrictions of grids, as
  places of grids.
-/

universe u

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel
open ComparisonTheorems.TCPresentation.Points (exists_step singleColour)

variable {n n' r r' s s' N N' : ℕ}

/-- The image of a subset under a map of subsets is the union of the images of its elements. -/
theorem toFun_eq_true_iff (φ : ColourMap n' n) (S : Fin n' → Bool) (t : Fin n) :
    φ.toFun S t = true ↔ ∃ t', S t' = true ∧ φ.toFun (singleColour t') t = true :=
  ComparisonTheorems.TCPresentation.Points.toFun_eq_true_iff ⟨φ.toFun, φ.map_sum, φ.map_empty⟩ S t

/-- The cell of a point of a grid at the subset `S`, the indices `i ≤ j` and the indices `p ≤ q`
depends on the box numbered `c` if the colour of this box is in `S` and it lies between these
indices. -/
def Uses (e : Fin N ≃ Fin n × Fin r × Fin s) (S : Fin n → Bool) (i j : Fin (r + 1))
    (p q : Fin (s + 1)) (c : Fin N) : Prop :=
  S (e c).1 = true ∧ (Fin.val i ≤ (e c).2.1 ∧ Fin.val (e c).2.1 < Fin.val j) ∧
    Fin.val p ≤ (e c).2.2 ∧ Fin.val (e c).2.2 < Fin.val q

/-- The boxes that a numbered box uses. -/
abbrev UsesBox (e : Fin N ≃ Fin n × Fin r × Fin s) (e' : Fin N' ≃ Fin n' × Fin r' × Fin s')
    (φ : ColourMap n' n) (f : Fin (r' + 1) →o Fin (r + 1)) (g : Fin (s' + 1) →o Fin (s + 1))
    (c : Fin N) (c' : Fin N') : Prop :=
  Uses e (φ.toFun (singleColour (e' c').1)) (f (e' c').2.1.castSucc) (f (e' c').2.1.succ)
    (g (e' c').2.2.castSucc) (g (e' c').2.2.succ) c

/-- A numbered box uses itself alone. -/
theorem usesBox_id_iff (e : Fin N ≃ Fin n × Fin r × Fin s) (c c' : Fin N) :
    UsesBox e e (ColourMap.id n) OrderHom.id OrderHom.id c c' ↔ c = c' := by
  unfold UsesBox Uses
  change (decide _ = true ∧ _) ↔ _
  rw [decide_eq_true_eq]
  simp only [OrderHom.id_coe, id_eq, Fin.val_castSucc, Fin.val_succ]
  constructor
  · rintro ⟨h₁, ⟨h₂, h₃⟩, h₄, h₅⟩
    exact e.injective (Prod.ext h₁ (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  · rintro rfl
    exact ⟨rfl, ⟨le_rfl, Nat.lt_succ_self _⟩, le_rfl, Nat.lt_succ_self _⟩

/-- The boxes that an image of a place uses are used by the images of the boxes that this place
uses. -/
theorem uses_map_iff (e : Fin N ≃ Fin n × Fin r × Fin s) (e' : Fin N' ≃ Fin n' × Fin r' × Fin s')
    (φ : ColourMap n' n) (f : Fin (r' + 1) →o Fin (r + 1)) (g : Fin (s' + 1) →o Fin (s + 1))
    (S : Fin n' → Bool) (i j : Fin (r' + 1)) (p q : Fin (s' + 1)) (c : Fin N) :
    Uses e (φ.toFun S) (f i) (f j) (g p) (g q) c ↔
      ∃ c', UsesBox e e' φ f g c c' ∧ Uses e' S i j p q c' := by
  constructor
  · rintro ⟨h₁, ⟨h₂, h₃⟩, h₄, h₅⟩
    obtain ⟨t', ht, ht'⟩ := (toFun_eq_true_iff φ S _).1 h₁
    obtain ⟨s', hs₁, hs₂, hs₃⟩ := exists_step f h₂ h₃
    obtain ⟨r', hr₁, hr₂, hr₃⟩ := exists_step g h₄ h₅
    refine ⟨e'.symm (t', s', r'), ?_, ?_⟩
    · unfold UsesBox
      rw [e'.apply_symm_apply]
      exact ⟨ht', hs₃, hr₃⟩
    · unfold Uses
      rw [e'.apply_symm_apply]
      exact ⟨ht, ⟨hs₁, hs₂⟩, hr₁, hr₂⟩
  · rintro ⟨c', ⟨h₁, ⟨h₂, h₃⟩, h₂', h₃'⟩, h₄, ⟨h₅, h₆⟩, h₅', h₆'⟩
    exact ⟨(toFun_eq_true_iff φ S _).2 ⟨_, h₄, h₁⟩,
      ⟨(Fin.le_def.1 (f.monotone (Fin.le_def.2 h₅))).trans h₂,
        h₃.trans_le (Fin.le_def.1 (f.monotone (Fin.le_def.2 h₆)))⟩,
      (Fin.le_def.1 (g.monotone (Fin.le_def.2 h₅'))).trans h₂',
      h₃'.trans_le (Fin.le_def.1 (g.monotone (Fin.le_def.2 h₆')))⟩

/-- A *place* of the grids with `m` colours on `{0, …, a}` and `{0, …, b}`: some colours, given by
subsets of the `m` colours, some indices in both directions, and a numbering of the boxes of the
grids that are restricted in this way. -/
structure GridPlace (m a b : ℕ) : Type u where
  /-- The number of colours. -/
  colours : ℕ
  /-- The number of steps in the first direction. -/
  rows : ℕ
  /-- The number of steps in the second direction. -/
  cols : ℕ
  /-- The number of boxes. -/
  size : ℕ
  /-- The subsets. -/
  colourMap : ColourMap colours m
  /-- The indices in the first direction. -/
  row : Fin (rows + 1) →o Fin (a + 1)
  /-- The indices in the second direction. -/
  col : Fin (cols + 1) →o Fin (b + 1)
  /-- The numbering of the boxes. -/
  boxes : Fin size ≃ Fin colours × Fin rows × Fin cols

namespace GridPlace

variable {m a b m' a' b' : ℕ}

/-- A morphism of places is a restriction, with the map that sends a box to the one whose
restriction uses it. -/
@[ext]
structure Hom (p q : GridPlace.{u} m a b) : Type where
  /-- The map of subsets. -/
  colourMap : ColourMap q.colours p.colours
  /-- The map of indices in the first direction. -/
  row : Fin (q.rows + 1) →o Fin (p.rows + 1)
  /-- The map of indices in the second direction. -/
  col : Fin (q.cols + 1) →o Fin (p.cols + 1)
  /-- The map of the boxes. -/
  boxMap : Fin p.size → Option (Fin q.size)
  boxMap_eq_some_iff : ∀ c c', boxMap c = some c' ↔ UsesBox p.boxes q.boxes colourMap row col c c'
  comp_colourMap : colourMap.comp p.colourMap = q.colourMap
  comp_row : p.row.comp row = q.row
  comp_col : p.col.comp col = q.col

instance : Category (GridPlace.{u} m a b) where
  Hom := Hom
  id p :=
    { colourMap := ColourMap.id _
      row := OrderHom.id
      col := OrderHom.id
      boxMap := some
      boxMap_eq_some_iff := fun c c' => Option.some_inj.trans (usesBox_id_iff _ _ _).symm
      comp_colourMap := rfl
      comp_row := rfl
      comp_col := rfl }
  comp u v :=
    { colourMap := v.colourMap.comp u.colourMap
      row := u.row.comp v.row
      col := u.col.comp v.col
      boxMap := fun c => (u.boxMap c).bind v.boxMap
      boxMap_eq_some_iff := fun c c' => Option.bind_eq_some_iff.trans
        ((exists_congr fun d =>
          and_congr (u.boxMap_eq_some_iff c d) (v.boxMap_eq_some_iff d c')).trans
            (uses_map_iff _ _ u.colourMap u.row u.col _ _ _ _ _ c).symm)
      comp_colourMap := by rw [← v.comp_colourMap, ← u.comp_colourMap]; rfl
      comp_row := by rw [← v.comp_row, ← u.comp_row]; rfl
      comp_col := by rw [← v.comp_col, ← u.comp_col]; rfl }
  id_comp u := rfl
  comp_id u := Hom.ext rfl rfl rfl (funext fun c => Option.bind_fun_some (u.boxMap c))
  assoc u v w := Hom.ext rfl rfl rfl (funext fun c => Option.bind_assoc (u.boxMap c) _ _)

/-- The places of the restrictions of grids, as places of grids. -/
@[simps]
def base (φ : ColourMap m' m) (f : Fin (a' + 1) →o Fin (a + 1)) (g : Fin (b' + 1) →o Fin (b + 1)) :
    GridPlace.{u} m' a' b' ⥤ GridPlace.{u} m a b where
  obj p := ⟨p.colours, p.rows, p.cols, p.size, p.colourMap.comp φ, f.comp p.row, g.comp p.col,
    p.boxes⟩
  map u := ⟨u.colourMap, u.row, u.col, u.boxMap, u.boxMap_eq_some_iff,
    congrArg (fun ψ => ψ.comp φ) u.comp_colourMap, congrArg f.comp u.comp_row,
    congrArg g.comp u.comp_col⟩

/-- A morphism of places is a restriction to subsets and indices. -/
theorem Hom.ind {p : GridPlace.{u} m a b} {motive : ∀ q : GridPlace.{u} m a b, (p ⟶ q) → Prop}
    (h : ∀ {n r s N : ℕ} (φ : ColourMap n p.colours) (f : Fin (r + 1) →o Fin (p.rows + 1))
      (g : Fin (s + 1) →o Fin (p.cols + 1)) (e : Fin N ≃ Fin n × Fin r × Fin s)
      (α : Fin p.size → Option (Fin N))
      (hα : ∀ c c', α c = some c' ↔ UsesBox p.boxes e φ f g c c'),
      motive ⟨n, r, s, N, φ.comp p.colourMap, p.row.comp f, p.col.comp g, e⟩
        ⟨φ, f, g, α, hα, rfl, rfl, rfl⟩)
    {q : GridPlace.{u} m a b} (u : p ⟶ q) : motive q u :=
  aux u.colourMap u.row u.col q.boxes u.boxMap u.boxMap_eq_some_iff u.comp_colourMap u.comp_row
    u.comp_col
where
  /-- The general case. -/
  aux {n r s N : ℕ} (φ : ColourMap n p.colours) (f : Fin (r + 1) →o Fin (p.rows + 1))
      (g : Fin (s + 1) →o Fin (p.cols + 1)) (e : Fin N ≃ Fin n × Fin r × Fin s)
      (α : Fin p.size → Option (Fin N))
      (hα : ∀ c c', α c = some c' ↔ UsesBox p.boxes e φ f g c c') {φ' : ColourMap n m}
      {f' : Fin (r + 1) →o Fin (a + 1)} {g' : Fin (s + 1) →o Fin (b + 1)} :
      ∀ (h₁ : φ.comp p.colourMap = φ') (h₂ : p.row.comp f = f') (h₃ : p.col.comp g = g'),
        motive ⟨n, r, s, N, φ', f', g', e⟩ ⟨φ, f, g, α, hα, h₁, h₂, h₃⟩
    | rfl, rfl, rfl => h φ f g e α hα

end GridPlace

end BraidedDualizability.BrTensModel
