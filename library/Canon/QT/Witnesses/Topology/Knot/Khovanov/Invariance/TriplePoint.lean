import Canon.Topology.Knot.Khovanov.Invariance.TriplePoint
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open CategoryTheory Limits CochainComplex.HomComplex

namespace QT.Witnesses.Topology.Knot.Khovanov.Invariance.TriplePoint

/-- The vertex `L ⊆ {p, q, r}` as a code in `Fin 8`: bit `a` is set iff `a ∈ L`. -/
def code (L : Finset (Fin 3)) : Fin 8 :=
  ⟨(if (0 : Fin 3) ∈ L then 1 else 0) + (if (1 : Fin 3) ∈ L then 2 else 0) +
    (if (2 : Fin 3) ∈ L then 4 else 0), by split_ifs <;> omega⟩

/-- The number of circles of the resolution `D1(L)`, by code. -/
def circles : Fin 8 → ℕ := ![2, 1, 3, 2, 1, 2, 2, 3]

/-- The circle of `D1(L)` through each of the nine arcs of `D1` (arc `3i + l`: position `i`
between the crossings at levels `l` and `l + 1`, level `0` running through the closure). -/
def circleOf : Fin 8 → Fin 9 → ℕ :=
  ![![0, 1, 1, 0, 1, 1, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 1, 1, 2, 2, 2],
    ![0, 0, 0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 2, 2, 2]]

/-- The four arcs at each crossing. -/
def ends : Fin 3 → List (Fin 9) := ![[0, 3, 1, 4], [4, 7, 5, 8], [2, 5, 0, 3]]

/-- The rank `2 ^ circles` of `V(L)`. -/
abbrev dim (c : Fin 8) : ℕ := 2 ^ circles c

/-- Circle `x` of `D1(c)` meets the crossing `a`. -/
def touched (c : Fin 8) (a : Fin 3) (x : ℕ) : Bool := (ends a).any fun σ => circleOf c σ == x

/-- The number of circles meeting `a` labelled `X` in the basis vector `i`. -/
def countX (c : Fin 8) (a : Fin 3) (i : ℕ) : ℕ :=
  ((List.range (circles c)).filter fun x => touched c a x && i.testBit x).length

/-- The number of circles meeting `a`. -/
def countT (c : Fin 8) (a : Fin 3) : ℕ :=
  ((List.range (circles c)).filter fun x => touched c a x).length

/-- The coefficient of `t` in the saddle at `a` applied to `s` (`F̄` of a genus `0` cobordism):
labels are carried along the circles away from `a`, and on the pair of pants the number of `X`
out is the number of `X` in plus the number of circles out minus one (`m`, `Δ` with `c = 0`). -/
def saddle (c : Fin 8) (a : Fin 3) (c' : Fin 8) (t s : ℕ) : Bool :=
  (List.finRange 9).all (fun σ => touched c a (circleOf c σ) ||
      (s.testBit (circleOf c σ) == t.testBit (circleOf c' σ))) &&
    countX c' a t + 1 == countT c' a + countX c a s

/-- Khovanov's sign `(-1)^{#{b ∈ L | a < b}}`. -/
def sign (c : Fin 8) (a : Fin 3) : ℤ :=
  (-1) ^ ((List.finRange 3).filter fun b => decide (a < b) && c.val.testBit b.val).length

/-- The matrix of `ξ_a(L) : V(L) → V(La)`. -/
def edgeMat (c : Fin 8) (a : Fin 3) (c' : Fin 8) : Matrix (Fin (dim c')) (Fin (dim c)) ℤ :=
  fun t s => if saddle c a c' t.val s.val then sign c a else 0

/-- The circle table is constant along `D1(L)`: at a crossing in `L` the strands run through
(`ends = [lower i, lower i+1, upper i, upper i+1]`), at one outside `L` the cap and cup join them;
the third strand at each level runs past; every circle index is taken. -/
theorem circleOf_resolution : ∀ c : Fin 8,
    (∀ a : Fin 3, ∀ e0 e1 e2 e3, ends a = [e0, e1, e2, e3] →
      if c.val.testBit a.val then circleOf c e0 = circleOf c e2 ∧ circleOf c e1 = circleOf c e3
      else circleOf c e0 = circleOf c e1 ∧ circleOf c e2 = circleOf c e3) ∧
    circleOf c 6 = circleOf c 7 ∧ circleOf c 1 = circleOf c 2 ∧ circleOf c 8 = circleOf c 6 ∧
    ∀ x < circles c, ∃ σ, circleOf c σ = x := by
  decide +kernel

/-- The identification of two equal vertices. -/
def castMat (c c' : Fin 8) : Matrix (Fin (dim c')) (Fin (dim c)) ℤ :=
  fun t s => if t.val = s.val then 1 else 0

/-- The matrix of the saddle map `F̄(S)` at `a`, without the sign. -/
def saddleMat (c : Fin 8) (a : Fin 3) (c' : Fin 8) : Matrix (Fin (dim c')) (Fin (dim c)) ℤ :=
  fun t s => if saddle c a c' t.val s.val then 1 else 0

/-- Without the signs the saddle maps form a commutative cube (Khovanov's `V_{D1}`); with them,
the squares anticommute (`square`). -/
theorem saddle_commutes (L : Finset (Fin 3)) (a b : Fin 3) (ha : a ∉ L) (hb : b ∉ L)
    (hab : a ≠ b) :
    saddleMat (code (insert a L)) b (code (insert b (insert a L))) *
        saddleMat (code L) a (code (insert a L)) =
      castMat (code (insert a (insert b L))) (code (insert b (insert a L))) *
        (saddleMat (code (insert b L)) a (code (insert a (insert b L))) *
          saddleMat (code L) b (code (insert b L))) := by
  revert L a b
  decide +kernel

/-- Every square of the cube anticommutes, checked on the matrices. -/
theorem square (L : Finset (Fin 3)) (a b : Fin 3) (ha : a ∉ L) (hb : b ∉ L) (hab : a ≠ b) :
    edgeMat (code (insert a L)) b (code (insert b (insert a L))) *
        edgeMat (code L) a (code (insert a L)) +
      castMat (code (insert a (insert b L))) (code (insert b (insert a L))) *
        (edgeMat (code (insert b L)) a (code (insert a (insert b L))) *
          edgeMat (code L) b (code (insert b L))) = 0 := by
  revert L a b
  decide +kernel

/-- The vertex `V(L) = A^{⊗ circles of D1(L)}` over `ℤ`. -/
abbrev vertex (L : Finset (Fin 3)) : ModuleCat.{0} ℤ := ModuleCat.of ℤ (Fin (dim (code L)) → ℤ)

lemma eqToHom_vertex {X Y : Finset (Fin 3)} (h : X = Y) :
    eqToHom (congrArg vertex h) = ModuleCat.ofHom (Matrix.toLin' (castMat (code X) (code Y))) := by
  subst h
  have : castMat (code X) (code X) = 1 := by
    ext t s; simp [castMat, Matrix.one_apply, Fin.val_inj]
  rw [this, Matrix.toLin'_one, eqToHom_refl]
  rfl

/-- Khovanov's skew cube `V_{D1} ⊗ E_I` of the triple point diagram `D1` over `ℤ` (`c = 0`). -/
def cube : SkewCube (Fin 3) (ModuleCat.{0} ℤ) where
  obj := vertex
  map L a _ := ModuleCat.ofHom (Matrix.toLin' (edgeMat (code L) a (code (insert a L))))
  anticomm L a b ha hb hab hba := by
    have hne : a ≠ b := fun h => hab (h ▸ Finset.mem_insert_self a L)
    rw [eqToHom_vertex (Finset.insert_comm a b L), ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
      ← ModuleCat.ofHom_comp,
      ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← ModuleCat.ofHom_add,
      ← map_add, Matrix.mul_assoc, square L a b ha hb hne, map_zero]
    rfl

/-- The quantum degree of the basis vector `i` of `V(L)` before the shift: `#1 − #X`. -/
def qdeg (c : Fin 8) (i : ℕ) : ℤ :=
  circles c - 2 * ((List.range (circles c)).filter fun x => i.testBit x).length

/-- The basis vector `e_i ∈ V(L)`. -/
def basisVec (L : Finset (Fin 3)) (i : Fin (dim (code L))) : cube.obj L := Pi.single i 1

/-- The grading `C^n_j(D1)`: spanned by the basis vectors `e_i ∈ V(L)`, `|L| = n`, of degree
`qdeg i + |L| = j` (`V(L) = A^{⊗ circles}{−|L|}`). -/
def grading (n j : ℤ) :=
  (AddSubgroup.closure {y | ∃ (L : {L : Finset (Fin 3) // (L.card : ℤ) = n})
    (i : Fin (dim (code L.1))), qdeg (code L.1) i.val + n = j ∧
      y = (biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = n} => cube.obj L.1) L).hom
        (basisVec L.1 i)}).toIntSubmodule

/-- `δ₁ = −ι` on `V({p, q}) → V({q})`: the birth of the bigon circle `1` of `D1(∗010)`, the
labels of circles `0, 1` of `D1(∗110)` carried to circles `0, 2`. -/
def birthMat : Matrix (Fin (dim (code {1}))) (Fin (dim (code {0, 1}))) ℤ :=
  fun t s => if t.val = s.val % 2 + 4 * (s.val / 2) then -1 else 0

/-- `ξ_p δ₁ = Id` (`ξ_p({q}) = −m`): the saddle at `p` merges the bigon back. -/
theorem edge_mul_birth : edgeMat (code {1}) 0 (code (insert 0 {1})) * birthMat = 1 := by
  decide +kernel

/-- The label of the born basis vector. -/
def bornIdx (i : Fin (dim (code {0, 1}))) : Fin (dim (code {1})) :=
  ⟨i.val % 2 + 4 * (i.val / 2), by have := i.2; simp only [dim, circles, code] at *; decide +revert⟩

theorem birthMat_col : ∀ i t, birthMat t i = -(Pi.single (M := fun _ => ℤ) (bornIdx i) 1 t) := by
  decide +kernel

theorem qdeg_born : ∀ i, qdeg (code {1}) (bornIdx i).val = qdeg (code {0, 1}) i.val + 1 := by
  decide +kernel

/-- `δ₁` on the vertex `V({p, q})`. -/
def birthHom : cube.obj {0, 1} ⟶ cube.obj {1} := ModuleCat.ofHom (Matrix.toLin' birthMat)

lemma birthHom_comp_map : birthHom ≫ cube.map {1} 0 (by decide) = 𝟙 _ := by
  show ModuleCat.ofHom _ ≫ ModuleCat.ofHom _ = _
  rw [← ModuleCat.ofHom_comp, ← Matrix.toLin'_mul, edge_mul_birth, Matrix.toLin'_one]
  rfl

lemma card_single {m n : ℤ} (h : m + -1 = n) (L : {L : Finset (Fin 3) // (L.card : ℤ) = m})
    (hL : L.1 = {0, 1}) : (({1} : Finset (Fin 3)).card : ℤ) = n := by
  have h2 := L.2
  rw [hL] at h2
  have : (({0, 1} : Finset (Fin 3)).card : ℤ) = 2 := by decide
  simp only [Finset.card_singleton, Nat.cast_one]; omega

/-- The components of `δ₁`: `−ι : V({p, q}) → V({q})`, zero on every other vertex. -/
def deltaV (m n : ℤ) (h : m + -1 = n) : cube.complexX m ⟶ cube.complexX n :=
  biproduct.desc fun L => if hL : L.1 = {0, 1} then
    eqToHom (congrArg cube.obj hL) ≫ birthHom ≫
      biproduct.ι (fun L' : {L' : Finset (Fin 3) // (L'.card : ℤ) = n} => cube.obj L'.1)
        ⟨{1}, card_single h L hL⟩ else 0

lemma ι_deltaV (m n : ℤ) (h : m + -1 = n) (L) :
    biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = m} => cube.obj L.1) L ≫
      deltaV m n h = if hL : L.1 = {0, 1} then
    eqToHom (congrArg cube.obj hL) ≫ birthHom ≫
      biproduct.ι (fun L' : {L' : Finset (Fin 3) // (L'.card : ℤ) = n} => cube.obj L'.1)
        ⟨{1}, card_single h L hL⟩ else 0 :=
  biproduct.ι_desc _ _

lemma eq_pair (K : Finset (Fin 3)) (hK : 0 ∈ K ∧ 1 ∈ K ∧ 2 ∉ K) : K = {0, 1} := by
  revert K; decide

lemma birth_single (i : Fin (dim (code {0, 1}))) :
    birthHom.hom (basisVec {0, 1} i) = -basisVec {1} (bornIdx i) := by
  show Matrix.toLin' birthMat (Pi.single i 1) = -Pi.single (bornIdx i) 1
  ext t
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  exact birthMat_col i t

end QT.Witnesses.Topology.Knot.Khovanov.Invariance.TriplePoint
