/-
Tests for the Ptolemy coordinates of tuples of cosets.
-/
import Canon.Lemmas.Links2.Ptolemy.Minor
import Canon.Ptolemy.Decoration
import Canon.Published2.Ptolemy.Coordinates

/-!
# Tests for the Ptolemy coordinates of tuples of cosets

* Four cosets: the integral points, the determinants, the coordinates and genericity are those of
  the library for the tetrahedra of a decorated triangulation.
* Values: the integral points of a triangle of size two are the middles of its sides; for two cosets
  of `SL(2, ℂ)` the coordinate of the edge is the determinant of the first columns.
* Properties: the coordinates do not depend on representatives, are invariant under the diagonal
  action of `SL(n, ℂ)`, are `1` at the vertices and satisfy the Ptolemy relations; logarithms exist
  exactly for generic tuples.
* Examples: the cosets of the identity and of a quarter turn are generic, two equal cosets are not.
-/

namespace Published2.Ptolemy.Sanity

open Matrix

section Properties

variable {k n : ℕ}

/-- Comparison. The integral points of a tetrahedron are those of the library. -/
theorem index_three : Index 3 n = _root_.Ptolemy.Index n := rfl

/-- Comparison. The middles of the edges of a subsimplex of a tetrahedron are those of the
library. -/
theorem edgePoint_eq_point (α : _root_.Ptolemy.SubsimplexIndex n) (i j : Fin 4) (h : i ≠ j) :
    edgePoint (k := 3) (fun l => α.1 l) α.2 i j h = α.point i j h := rfl

/-- Comparison. For four matrices the determinant is the one of the library. -/
theorem minor_eq_columnsMatrix (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ) (t : Fin 4 → ℕ)
    (ht : ∑ i, t i = n) : minor (k := 3) A t ht = (_root_.Ptolemy.columnsMatrix A t ht).det := rfl

/-- Property. The Ptolemy coordinates can be computed with any representatives. -/
theorem coordinate_coe (A : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) (t : Fin (k + 1) → ℕ)
    (ht : ∑ i, t i = n) :
    coordinate (fun i =>
      (A i : SpecialLinearGroup (Fin n) ℂ ⧸ _root_.Ptolemy.unipotentSubgroup n)) t ht =
        minor (fun i => (A i).1) t ht :=
  coordinate_mk A t ht

/-- Comparison. A decoration is generic in the sense of the library if the cosets at the vertices
of every lifted tetrahedron are generic. -/
theorem isGeneric_iff {Y τ : Type*} [TopologicalSpace Y] {g : TetrahedralGluing τ}
    {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y}
    (d : _root_.Ptolemy.DecoratedRepresentation g ι y₀ n) :
    d.IsGeneric ↔ ∀ t ξ, IsGeneric (k := 3) (d.coset t ξ) := by
  refine ⟨fun h t ξ p hp => h t ξ _ (fun i => Quotient.out_eq _) p hp, fun h t ξ A hA p hp => ?_⟩
  have h' := h t ξ p hp
  rwa [← funext hA, coordinate_mk] at h'

/-- Comparison. The Ptolemy coordinates of a decoration in the sense of the library are those of the
cosets at the vertices of the lifted tetrahedra. -/
theorem hasCoordinates_iff {Y τ : Type*} [TopologicalSpace Y] {g : TetrahedralGluing τ}
    {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y}
    (d : _root_.Ptolemy.DecoratedRepresentation g ι y₀ n) (c : τ → Index 3 n → ℂ) :
    d.HasCoordinates c ↔
      ∀ t ξ (p : Index 3 n), c t p = coordinate (k := 3) (d.coset t ξ) p.1 p.2.1 := by
  refine ⟨fun h t ξ p => h t ξ _ (fun i => Quotient.out_eq _) p, fun h t ξ A hA p => ?_⟩
  have h' := h t ξ p
  rwa [← funext hA, coordinate_mk] at h'

/-- Property. A matrix that multiplies all matrices from the left comes out as its determinant. -/
theorem minor_mul_left {R : Type*} [CommRing R] (a : Matrix (Fin n) (Fin n) R)
    (A : Fin (k + 1) → Matrix (Fin n) (Fin n) R) (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) :
    minor (fun i => a * A i) t ht = a.det * minor A t ht := by
  rw [minor, minor, ← det_mul]
  rfl

/-- Property. The determinant at a vertex is the one of the matrix at this vertex. -/
theorem minor_vertex {R : Type*} [CommRing R] (A : Fin (k + 1) → Matrix (Fin n) (Fin n) R)
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) {i : Fin (k + 1)} (hi : t i = n) :
    minor A t ht = (A i).det := by
  have h0 : ∀ l, l ≠ i → t l = 0 := fun l hl => by
    have h := Finset.add_sum_erase _ t (Finset.mem_univ i)
    have := Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
    omega
  rw [minor]
  congr 1
  ext r j
  have h : finSigmaFinEquiv.symm (Fin.cast ht.symm j) =
      (⟨i, ⟨j, by rw [hi]; exact j.2⟩⟩ : (l : Fin (k + 1)) × Fin (t l)) := by
    rw [Equiv.symm_apply_eq]
    refine Fin.ext ?_
    rw [finSigmaFinEquiv_apply, Fin.val_cast, Finset.sum_eq_zero fun l _ => ?_, zero_add]
    exact h0 _ fun e => l.2.ne (congrArg Fin.val e)
  exact congrArg (fun p : (l : Fin (k + 1)) × Fin (t l) => A p.1 r (Fin.castLE
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans ht.le) p.2)) h

/-- Property. The Ptolemy coordinates are invariant under the diagonal action of `SL(n, ℂ)`. -/
theorem coordinate_smul (a : SpecialLinearGroup (Fin n) ℂ)
    (c : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ ⧸ _root_.Ptolemy.unipotentSubgroup n)
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) :
    coordinate (fun i => a • c i) t ht = coordinate c t ht := by
  have h : (fun i => a • c i) = fun i => ((a * (c i).out : SpecialLinearGroup (Fin n) ℂ) :
      SpecialLinearGroup (Fin n) ℂ ⧸ _root_.Ptolemy.unipotentSubgroup n) := by
    funext i
    conv_lhs => rw [← Quotient.out_eq (c i)]
    rfl
  rw [h, coordinate_mk]
  simp only [SpecialLinearGroup.coe_mul]
  rw [minor_mul_left, a.2, one_mul]
  rfl

/-- Property. The Ptolemy coordinates at the vertices are `1`. -/
theorem coordinate_vertex
    (c : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ ⧸ _root_.Ptolemy.unipotentSubgroup n)
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) {i : Fin (k + 1)} (hi : t i = n) :
    coordinate c t ht = 1 := by
  rw [coordinate, minor_vertex _ t ht hi, (c i).out.2]

/-- Property. The Ptolemy coordinates of a tuple of cosets have logarithms exactly if the tuple is
generic. -/
theorem exists_isLift_iff
    (c : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ ⧸ _root_.Ptolemy.unipotentSubgroup n) :
    (∃ ℓ, IsLift c ℓ) ↔ IsGeneric c := by
  refine ⟨fun ⟨ℓ, h⟩ t ht => ?_, fun h =>
    ⟨fun t => Complex.log (coordinate c t.1 t.2.1), fun t => Complex.exp_log (h _ _)⟩⟩
  by_cases hv : ∀ i, t i ≠ n
  · exact h ⟨t, ht, hv⟩ ▸ Complex.exp_ne_zero _
  · push Not at hv
    obtain ⟨i, hi⟩ := hv
    rw [coordinate_vertex c t ht hi]
    exact one_ne_zero

end Properties

section Examples

/-- Value. The integral points of the triangle of size two that are not vertices are the middles of
its three sides. -/
theorem index_two_two (t : Index 2 2) : t.1 = ![1, 1, 0] ∨ t.1 = ![1, 0, 1] ∨ t.1 = ![0, 1, 1] := by
  obtain ⟨t, ht, hv⟩ := t
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  rw [Fin.sum_univ_three] at ht
  have key : (t 0 = 1 ∧ t 1 = 1 ∧ t 2 = 0) ∨ (t 0 = 1 ∧ t 1 = 0 ∧ t 2 = 1) ∨
      (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 1) := by omega
  refine key.imp (fun h => ?_) (Or.imp (fun h => ?_) fun h => ?_) <;>
  · ext i
    fin_cases i <;> simp [h]

/-- Value. There are three such points. -/
theorem card_index_two_two : Nat.card (Index 2 2) = 3 := by
  let f : Fin 3 → Index 2 2 :=
    ![⟨![1, 1, 0], by decide⟩, ⟨![1, 0, 1], by decide⟩, ⟨![0, 1, 1], by decide⟩]
  have hf : f.Bijective := by
    refine ⟨by decide, fun t => ?_⟩
    rcases index_two_two t with h | h | h
    exacts [⟨0, Subtype.ext h.symm⟩, ⟨1, Subtype.ext h.symm⟩, ⟨2, Subtype.ext h.symm⟩]
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_fin]

/-- Value. For two matrices of size two the number at the middle of the edge is the determinant of
the first columns. -/
theorem minor_edge {R : Type*} [CommRing R] (A : Fin 2 → Matrix (Fin 2) (Fin 2) R) {t : Fin 2 → ℕ}
    (ht : ∑ i, t i = 2) (h : t 0 = 1) :
    minor (k := 1) A t ht = A 0 0 0 * A 1 1 0 - A 1 0 0 * A 0 1 0 := by
  have h1 : t 1 = 1 := by rw [Fin.sum_univ_two] at ht; omega
  rw [minor_eq_listDet]
  simp [List.ofFn_succ, h, h1, columns, listDet, det_fin_two, column]

/-- Value. The middle of the first edge of a subsimplex of the tetrahedron of size three. -/
theorem edgePoint_zero_one :
    (edgePoint (k := 3) (n := 3) ![1, 0, 0, 0] (by simp [Fin.sum_univ_four]) 0 1 (by decide)).1 =
      ![2, 1, 0, 0] := by
  ext i
  fin_cases i <;> simp [edgePoint]

/-- Value. The first columns of the two matrices are `(1, 0)` and `(1, 2)`. -/
theorem minor_int :
    minor (k := 1) ![!![1, 0; 0, 1], !![1, 0; 2, 1]] (fun _ => 1) (by simp) = (2 : ℤ) := by
  rw [minor_edge _ _ rfl]
  simp

/-- Value. For the cosets of the identity and of the quarter turn the Ptolemy coordinate of the edge
is the determinant `1` of the two standard basis vectors. -/
theorem coordinate_quarterTurn :
    coordinate (k := 1) (fun i =>
      ((![1, ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩] i : SpecialLinearGroup (Fin 2) ℂ) :
        SpecialLinearGroup (Fin 2) ℂ ⧸ _root_.Ptolemy.unipotentSubgroup 2)) (fun _ => 1) (by simp) =
          1 := by
  rw [coordinate_mk, minor_edge _ _ rfl]
  simp

/-- Example. The cosets of the identity and of the quarter turn are generic. -/
theorem isGeneric_quarterTurn :
    IsGeneric (k := 1) fun i =>
      ((![1, ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩] i : SpecialLinearGroup (Fin 2) ℂ) :
        SpecialLinearGroup (Fin 2) ℂ ⧸ _root_.Ptolemy.unipotentSubgroup 2) := by
  intro t ht
  have ht' := ht
  rw [Fin.sum_univ_two] at ht'
  rcases (by omega : t 0 = 2 ∨ t 1 = 2 ∨ t 0 = 1) with h | h | h
  · rw [coordinate_vertex _ t ht h]
    exact one_ne_zero
  · rw [coordinate_vertex _ t ht h]
    exact one_ne_zero
  · rw [coordinate_mk, minor_edge _ ht h]
    simp

/-- Non-example. Different cosets need not be generic: the first columns of the identity and of its
negative are proportional. -/
theorem not_isGeneric_neg :
    ¬ IsGeneric (k := 1) fun i =>
      ((![1, ⟨!![-1, 0; 0, -1], by simp [det_fin_two]⟩] i : SpecialLinearGroup (Fin 2) ℂ) :
        SpecialLinearGroup (Fin 2) ℂ ⧸ _root_.Ptolemy.unipotentSubgroup 2) :=
  fun h => h (fun _ => 1) (by simp) <| by
    rw [coordinate_mk, minor_edge _ _ rfl]
    simp

/-- Non-example. Two equal cosets are not generic. -/
theorem not_isGeneric_const
    (c : SpecialLinearGroup (Fin 2) ℂ ⧸ _root_.Ptolemy.unipotentSubgroup 2) :
    ¬ IsGeneric (k := 1) fun _ => c := fun h => h (fun _ => 1) (by simp) <| by
  rw [coordinate, minor_edge _ _ rfl, sub_self]

end Examples

end Published2.Ptolemy.Sanity
