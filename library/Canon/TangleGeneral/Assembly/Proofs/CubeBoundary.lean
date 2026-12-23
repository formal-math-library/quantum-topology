import Canon.HigherCat.Pointed
import Canon.Lemmas.HigherCat.CellBoundary
import Canon.Lemmas.HigherCat.LoopingCell
import Canon.Lemmas.HigherCat.VertexPower
import Canon.TangleGeneral.Assembly.Proofs.CoherentSubfunctor
import Canon.TangleGeneral.Local.Proofs.Coherent

/-!
# Endomorphisms in a space connected below the dimension of a cell

The boundary of the `k`-cell is the union of its facets, and every intersection of facets is
empty or a smaller cell.  So if the levels at the proper faces of the cell are weakly
contractible, so are the transformations out of the boundary, and the `k`-endomorphisms of an
object are the `k`-morphisms.

## Main definitions

* `TangleGeneral.CubeBoundary.face a`: the simplices of the cell with prescribed constant
  coordinates; `TangleGeneral.CubeBoundary.union A`: a union of these.

## Main results

* `TangleGeneral.CubeBoundary.isWeakEquivalence_toCell`
-/

open CategoryTheory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (toUnit)

noncomputable section

namespace TangleGeneral.CubeBoundary

variable {N k : ℕ}

/-- The indices of the proper faces of the `k`-cell: entries `⦋0⦌` or, below `k`, `⦋1⦌`, with a
`⦋0⦌` below `k`. -/
def IsProperFace (k : ℕ) (S : Fin N → SimplexCategory) : Prop :=
  (∀ j, S j = ⦋0⦌ ∨ (j : ℕ) < k ∧ S j = ⦋1⦌) ∧ ∃ i : Fin N, (i : ℕ) < k ∧ S i = ⦋0⦌

/-- The simplices of the cell whose coordinates named in `a` are constant with the given value. -/
def face (k : ℕ) (a : Finset (Fin N × Fin 2)) :
    Subfunctor (representablePresheaf.{0} (cellIndex N k)) where
  obj m := {f | ∀ p ∈ a, ∀ x, ((((ULift.down (α := m.unop ⟶ cellIndex N k) f) p.1).toOrderHom x :
    Fin _) : ℕ) = (p.2 : ℕ)}
  map u _ hf p hp x := hf p hp ((u.unop p.1).toOrderHom x)

/-- A union of faces. -/
def union (k : ℕ) (A : Finset (Finset (Fin N × Fin 2))) :
    Subfunctor (representablePresheaf.{0} (cellIndex N k)) where
  obj m := {f | ∃ a ∈ A, f ∈ (face k a).obj m}
  map u _ := fun ⟨a, ha, hf⟩ ↦ ⟨a, ha, (face k a).map u hf⟩

/-- A union of faces is a smaller union joined with one face. -/
theorem union_eq_sup {A : Finset (Finset (Fin N × Fin 2))} {a : Finset (Fin N × Fin 2)}
    (ha : a ∈ A) : union k A = union k (A.erase a) ⊔ face k a := by
  refine Subfunctor.ext (funext fun m ↦ Set.ext fun f ↦ ⟨?_, ?_⟩)
  · rintro ⟨b, hb, hf⟩
    by_cases h : b = a
    · exact Or.inr (h ▸ hf)
    · exact Or.inl ⟨b, Finset.mem_erase.2 ⟨h, hb⟩, hf⟩
  · rintro (⟨b, hb, hf⟩ | hf)
    · exact ⟨b, Finset.mem_of_mem_erase hb, hf⟩
    · exact ⟨a, ha, hf⟩

/-- A union of faces meets a face in the union of their common faces. -/
theorem union_inf_face (A : Finset (Finset (Fin N × Fin 2))) (a : Finset (Fin N × Fin 2)) :
    union k A ⊓ face k a = union k (A.image (· ∪ a)) := by
  refine Subfunctor.ext (funext fun m ↦ Set.ext fun f ↦ ⟨?_, ?_⟩)
  · rintro ⟨⟨b, hb, hf⟩, hfa⟩
    exact ⟨b ∪ a, Finset.mem_image_of_mem _ hb,
      fun p hp ↦ (Finset.mem_union.1 hp).elim (hf p) (hfa p)⟩
  · rintro ⟨c, hc, hf⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨⟨b, hb, fun p hp ↦ hf p (Finset.mem_union_left _ hp)⟩,
      fun p hp ↦ hf p (Finset.mem_union_right _ hp)⟩

/-- The index of a face: the cell with `⦋0⦌` at the prescribed coordinates. -/
def faceIndex (k : ℕ) (a : Finset (Fin N × Fin 2)) : Fin N → SimplexCategory := fun i ↦
  if ∃ e, (i, e) ∈ a then ⦋0⦌ else cellIndex N k i

/-- The prescribed coordinates have length zero in the index of a face. -/
theorem len_faceIndex {a : Finset (Fin N × Fin 2)} {i : Fin N} (h : ∃ e, (i, e) ∈ a) :
    (faceIndex k a i).len = 0 := by
  simp [faceIndex, h]

/-- The other coordinates are those of the cell. -/
theorem faceIndex_of_not {a : Finset (Fin N × Fin 2)} {i : Fin N} (h : ¬∃ e, (i, e) ∈ a) :
    faceIndex k a i = cellIndex N k i :=
  if_neg h

/-- The inclusion of a face in the cell, in one coordinate. -/
def faceIncl {a : Finset (Fin N × Fin 2)} (hk : ∀ p ∈ a, (p.1 : ℕ) < k) (i : Fin N) :
    faceIndex k a i ⟶ cellIndex N k i :=
  if h : ∃ e, (i, e) ∈ a then
    (faceIndex k a i).const (cellIndex N k i)
      ⟨h.choose,
        (HigherCat.CubeBoundary.cellIndex_len_of_lt (hk _ h.choose_spec)).symm ▸ h.choose.isLt⟩
  else eqToHom (faceIndex_of_not h)

/-- A coordinate of a simplex of the cell, read in the face. -/
def faceLift (k : ℕ) (a : Finset (Fin N × Fin 2)) (i : Fin N) {X : SimplexCategory}
    (g : X ⟶ cellIndex N k i) : X ⟶ faceIndex k a i :=
  if h : ∃ e, (i, e) ∈ a then X.const (faceIndex k a i) 0 else g ≫ eqToHom (faceIndex_of_not h).symm

/-- Coordinates into a face are determined by their images in the cell. -/
theorem faceLift_comp_faceIncl {a : Finset (Fin N × Fin 2)} (hk : ∀ p ∈ a, (p.1 : ℕ) < k)
    (i : Fin N) {X : SimplexCategory} (g : X ⟶ faceIndex k a i) :
    faceLift k a i (g ≫ faceIncl hk i) = g := by
  unfold faceLift faceIncl
  by_cases h : ∃ e, (i, e) ∈ a
  · rw [dif_pos h]
    ext x
    have h1 := (g.toOrderHom x).isLt
    have h2 := len_faceIndex (k := k) h
    have h3 := ((X.const (faceIndex k a i) 0).toOrderHom x).isLt
    omega
  · rw [dif_neg h, dif_neg h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A coordinate with the prescribed values lies in the face. -/
theorem faceIncl_comp_faceLift {a : Finset (Fin N × Fin 2)} (hk : ∀ p ∈ a, (p.1 : ℕ) < k)
    (i : Fin N) {X : SimplexCategory} (g : X ⟶ cellIndex N k i)
    (hg : ∀ e, (i, e) ∈ a → ∀ x, ((g.toOrderHom x : Fin _) : ℕ) = (e : ℕ)) :
    faceLift k a i g ≫ faceIncl hk i = g := by
  unfold faceLift faceIncl
  by_cases h : ∃ e, (i, e) ∈ a
  · rw [dif_pos h, dif_pos h]
    ext x
    exact (hg _ h.choose_spec x).symm
  · rw [dif_neg h, dif_neg h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A face with compatible prescriptions below `k` is the cell of its index. -/
def faceElement {a : Finset (Fin N × Fin 2)} (hk : ∀ p ∈ a, (p.1 : ℕ) < k)
    (ha : ∀ i e e', (i, e) ∈ a → (i, e') ∈ a → e = e') :
    UniversalElement (face k a).toFunctor (op (faceIndex k a)) where
  elt := ⟨ULift.up (faceIncl hk), fun p hp x ↦ by
    have h : ∃ e, (p.1, e) ∈ a := ⟨p.2, hp⟩
    have e := ha _ _ _ h.choose_spec (show (p.1, p.2) ∈ a from hp)
    change (((faceIncl hk p.1).toOrderHom x : Fin _) : ℕ) = _
    unfold faceIncl
    rw [dif_pos h]
    exact congrArg Fin.val e⟩
  arrow {m} f := (show m.unop ⟶ faceIndex k a from fun i ↦
    faceLift k a i ((ULift.down (α := m.unop ⟶ cellIndex N k) f.1) i)).op
  map_arrow {_} f := Subtype.ext (congrArg ULift.up (funext fun i ↦
    faceIncl_comp_faceLift hk i _ fun e he x ↦ f.2 (i, e) he x))
  arrow_map g := Quiver.Hom.unop_inj (funext fun i ↦ faceLift_comp_faceIncl hk i (g.unop i))

/-- The index of a nonempty face is that of a proper face. -/
theorem isProperFace_faceIndex {a : Finset (Fin N × Fin 2)} (hk : ∀ p ∈ a, (p.1 : ℕ) < k)
    (hne : a.Nonempty) : IsProperFace k (faceIndex k a) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · unfold faceIndex
    by_cases h : ∃ e, (j, e) ∈ a
    · exact Or.inl (if_pos h)
    · rw [if_neg h]
      by_cases hj : (j : ℕ) < k
      · exact Or.inr ⟨hj, if_pos hj⟩
      · exact Or.inl (if_neg hj)
  · obtain ⟨p, hp⟩ := hne
    exact ⟨p.1, hk p hp, if_pos ⟨p.2, hp⟩⟩

variable {C : NUpleSimplicialSpace.{0} N} (hK : ∀ S, SSet.KanComplex (C.obj (op S)))
  (hC : ∀ S, IsProperFace k S → IsWeakEquivalence (toUnit (C.obj (op S))))

include hC

/-- Transformations out of one nonempty face are weakly contractible. -/
theorem isWeakEquivalence_toUnit_face {a : Finset (Fin N × Fin 2)}
    (hk : ∀ p ∈ a, (p.1 : ℕ) < k) (hne : a.Nonempty) :
    IsWeakEquivalence (toUnit (coherentNat (Coherent.part (face k a)) C)) := by
  by_cases ha : ∀ i e e', (i, e) ∈ a → (i, e') ∈ a → e = e'
  · exact Coherent.isWeakEquivalence_toUnit_of_universalElement (faceElement hk ha)
      (hC _ (isProperFace_faceIndex hk hne))
  · simp only [not_forall] at ha
    obtain ⟨i, e, e', h, h', hne'⟩ := ha
    exact Coherent.isWeakEquivalence_toUnit_of_forall_notMem fun m f hf ↦
      hne' (Fin.ext ((hf (i, e) h 0).symm.trans (hf (i, e') h' 0)))

include hK

/-- Transformations out of a union of nonempty faces are weakly contractible. -/
theorem isWeakEquivalence_toUnit_union (A : Finset (Finset (Fin N × Fin 2)))
    (hA : ∀ a ∈ A, a.Nonempty ∧ ∀ p ∈ a, (p.1 : ℕ) < k) :
    IsWeakEquivalence (toUnit (coherentNat (Coherent.part (union k A)) C)) := by
  induction hc : A.card using Nat.strong_induction_on generalizing A with
  | _ c ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact Coherent.isWeakEquivalence_toUnit_of_forall_notMem fun m f ⟨b, hb, _⟩ ↦ by simp at hb
    · have hlt : (A.erase a).card < c := hc ▸ Finset.card_erase_lt_of_mem ha
      rw [union_eq_sup ha]
      refine Coherent.isWeakEquivalence_toUnit_sup (fun S ↦ hK S.unop)
        (ih _ hlt _ (fun b hb ↦ hA b (Finset.mem_of_mem_erase hb)) rfl)
        (isWeakEquivalence_toUnit_face hC (hA a ha).2 (hA a ha).1) ?_
      rw [union_inf_face]
      refine ih _ (lt_of_le_of_lt Finset.card_image_le hlt) _ (fun b hb ↦ ?_) rfl
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨hb₁, hb₂⟩ := hA b' (Finset.mem_of_mem_erase hb')
      exact ⟨hb₁.mono Finset.subset_union_left,
        fun p hp ↦ (Finset.mem_union.1 hp).elim (hb₂ p) ((hA a ha).2 p)⟩

omit hC hK in
/-- The boundary of the cell is the union of its facets. -/
theorem union_facets :
    union k (((Finset.univ : Finset (Fin N × Fin 2)).filter fun p ↦ (p.1 : ℕ) < k).image
      fun p ↦ ({p} : Finset (Fin N × Fin 2))) =
    (representableBoundaryPresheaf.{0} (cellIndex N k) :
      Subfunctor (representablePresheaf.{0} (cellIndex N k))) := by
  refine Subfunctor.ext (funext fun m ↦ Set.ext fun f ↦ Iff.trans ?_ (mem_cubeBoundary_iff f).symm)
  constructor
  · rintro ⟨a, ha, hf⟩
    obtain ⟨⟨i, e⟩, hp, rfl⟩ := Finset.mem_image.1 ha
    have hik : (i : ℕ) < k := (Finset.mem_filter.1 hp).2
    have hl : (cellIndex N k i).len = 1 := by simp [cellIndex, hik]
    refine ⟨i, hik, fun hs ↦ ?_⟩
    obtain ⟨x₀, h₀⟩ := hs ⟨0, by omega⟩
    obtain ⟨x₁, h₁⟩ := hs ⟨1, by omega⟩
    have e₀ := hf (i, e) (Finset.mem_singleton_self _) x₀
    have e₁ := hf (i, e) (Finset.mem_singleton_self _) x₁
    rw [h₀] at e₀
    rw [h₁] at e₁
    exact absurd (e₀.trans e₁.symm) (by simp)
  · rintro ⟨i, hik, hs⟩
    have hl : (cellIndex N k i).len = 1 := by simp [cellIndex, hik]
    let v := ((ULift.down (α := m.unop ⟶ cellIndex N k) f) i).toOrderHom 0
    refine ⟨{(i, ⟨(v : ℕ), by have := v.isLt; omega⟩)},
      Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hik⟩, rfl⟩, fun p hp x ↦ ?_⟩
    obtain rfl := Finset.mem_singleton.1 hp
    exact val_eq_of_not_surjective hl _ hs x

/-- Transformations out of the boundary of the cell are weakly contractible. -/
theorem isWeakEquivalence_toUnit_boundary :
    IsWeakEquivalence (toUnit (coherentNat (representableBoundary.{0} (cellIndex N k)) C)) := by
  have h := isWeakEquivalence_toUnit_union hK hC
    (((Finset.univ : Finset (Fin N × Fin 2)).filter fun p ↦ (p.1 : ℕ) < k).image
      fun p ↦ ({p} : Finset (Fin N × Fin 2))) fun a ha ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨Finset.singleton_nonempty p,
      fun q hq ↦ Finset.mem_singleton.1 hq ▸ (Finset.mem_filter.1 hp).2⟩
  rw [union_facets] at h
  exact h

/-- **The `k`-endomorphisms are the `k`-morphisms**, if the levels at the proper faces of the
cell are weakly contractible. -/
theorem isWeakEquivalence_toCell (x : C.Obj) : IsWeakEquivalence (kEnd.toCell k C x) := by
  have hb := isWeakEquivalence_toUnit_boundary hK hC
  have := Bridge.kanComplex_coherentNat (representableBoundary.{0} (cellIndex N k))
    (fun S ↦ hK S.unop)
  have := Bridge.kanComplex_coherentNat (representable.{0} (cellIndex N k)) (fun S ↦ hK S.unop)
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  refine (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
    (isWeakEquivalence_of_isWeakEquivalence_toUnit _ hb)).comp ?_
  exact Local.isWeakEquivalence_evalAt_representable (cellIndex N k) C

end TangleGeneral.CubeBoundary
