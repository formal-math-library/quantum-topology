import Canon.Topology.Knot.Khovanov.Invariance.TriplePoint
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite ChangeOfRings CochainComplex.HomComplex

namespace Khovanov.TriplePointSanity.D1Model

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

end Khovanov.TriplePointSanity.D1Model

namespace Khovanov.TriplePointSanity

section Integral

variable {D : PlaneDiagram} (Q : D.CubeOfResolutions)

/-- The differential of `C(D)` over `ℤ` is `1 ⊗ d`: fails if it is `−1 ⊗ d`, or not induced.
Catalogue: qt-def-integral-chain-complex-c-d-and-its-normalization-c-d. -/
theorem integralComplex_d_tmul (i j : ℤ) (x : Q.signedCubeComplex.X i) :
    (Q.integralComplex.d i j).hom ((1 : ℤ) ⊗ₜ[GroundRing, MvPolynomial.constantCoeff] x) =
      (1 : ℤ) ⊗ₜ[GroundRing, MvPolynomial.constantCoeff] ((Q.signedCubeComplex.d i j).hom x) :=
  rfl

/-- `c` acts by `0` on `C(D)` over `ℤ` (the theory `c = 0`): fails for the base change
`c ↦ 1`, or for `C(D)` over `ℤ[c]` read as a complex of abelian groups.
Catalogue: qt-def-integral-chain-complex-c-d-and-its-normalization-c-d. -/
theorem integralComplex_c_smul (n : ℤ) (s : (ModuleCat.restrictScalars (MvPolynomial.constantCoeff :
      GroundRing →+* ℤ)).obj (ModuleCat.of ℤ ℤ)) (x : Q.signedCubeComplex.X n) :
    TensorProduct.mk GroundRing _ (Q.signedCubeComplex.X n) s (GroundRing.c • x) = 0 := by
  rw [TensorProduct.mk_apply, ← TensorProduct.smul_tmul]
  have h : GroundRing.c • s = 0 :=
    show (MvPolynomial.constantCoeff (MvPolynomial.X () : GroundRing)) • (show ℤ from s) = 0 by
      rw [MvPolynomial.constantCoeff_X, zero_smul]
  rw [h, TensorProduct.zero_tmul]

/-- `C̄^i(D) = C^{i + n₋}(D)` over `ℤ` (the shift `[x(D)]`): fails for `[−x(D)]` or `[y(D)]`.
Catalogue: qt-def-integral-chain-complex-c-d-and-its-normalization-c-d. -/
theorem integralNormalizedComplex_X (i : ℤ) :
    Q.integralNormalizedComplex.X i = Q.integralComplex.X (i + D.numNeg) :=
  rfl

/-- `1 ⊗ x` for `x ∈ C^{i + n₋}_j(D)` lies in `C̄^i_{j − 2n₋ + n₊}(D)` (the shift
`{2x(D) − y(D)}`, down by `2n₋ − n₊`): fails for the opposite sign of the shift.
Catalogue: qt-def-integral-chain-complex-c-d-and-its-normalization-c-d. -/
theorem tmul_mem_integralNormalizedGrading (i j : ℤ) (x : Q.signedCubeComplex.X (i + D.numNeg))
    (hx : x ∈ Q.chainGrading (i + D.numNeg) j) :
    ((1 : ℤ) ⊗ₜ[GroundRing, MvPolynomial.constantCoeff] x : Q.integralComplex.X (i + D.numNeg)) ∈
      Q.integralNormalizedGrading i (j - 2 * D.numNeg + D.numPos) :=
  ⟨x, by rwa [show j - 2 * D.numNeg + D.numPos + 2 * D.numNeg - D.numPos = j by ring], rfl⟩

end Integral

section Instanton

open InstantonCube

/-- `b₀ = 1, 2, 1` on the vertices `0, 1, 2` of the one-dimensional cube (`b₀ = 1` elsewhere). -/
def b₀ex : (Fin 1 → ℤ) → ℕ := fun v => if v 0 = 1 then 2 else 1

/-- The component `C_1 → C_0` of `F[vu]` (`v = 1`, `u = 0`, `w = 2`) has degree `−1`
for the grading `j`: as we formalise it, this fails in Lean for the source's first formula `j(v′) = −ι(v′, w) − |v′ − u|₁`, for
`ι` with the signs of `b₀` exchanged.
Catalogue: qt-def-absolute-4-grading-on-the-cube-of-resolutions-complexes. -/
theorem cubeShift_degree :
    (((1 - b₀ex ![1] + b₀ex ![0] : ℤ) + cubeShift b₀ex ![1] ![0] ![1] -
      cubeShift b₀ex ![1] ![0] ![0] : ℤ) : ZMod 4) = -1 := by
  decide

/-- Proposition 7.8's identity `j(v) = ι(w, v)` mod `4` (`v = 1`, `u = 0`, `w = 2`): as we formalise it, this fails in Lean for a
`j` with another normalisation (e.g. the first formula).
Catalogue: qt-def-absolute-4-grading-on-the-cube-of-resolutions-complexes. -/
theorem cubeShift_top :
    ((cubeShift b₀ex ![1] ![0] ![1] : ℤ) : ZMod 4) = (iota b₀ex ![2] ![1] : ℤ) := by
  decide

/-- A generator of `A` in degree `i` is in degree `i − n` of `A⟨n⟩`: fails for `A⟨n⟩_i = A_{i−n}`.
Catalogue: qt-def-absolute-4-grading-on-the-cube-of-resolutions-complexes. -/
theorem mem_shift {M : Type} [AddCommGroup M] (A : ZMod 4 → AddSubgroup M) (n : ℤ) (i : ZMod 4)
    (x : M) (hx : x ∈ A i) : x ∈ shift A n (i - n) := by
  simpa only [shift, sub_add_cancel] using hx

/-- `ℤ` placed in degree `0` is a `ℤ/4` grading of `ℤ`. -/
theorem isInternal_degreeZero :
    DirectSum.IsInternal (fun i : ZMod 4 => (if i = 0 then ⊤ else ⊥ : AddSubgroup ℤ)) := by
  classical
  have key : DirectSum.IsInternal (fun i : ZMod 4 =>
      ((if i = 0 then ⊤ else ⊥ : AddSubgroup ℤ)).toIntSubmodule) := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
    · intro i
      by_cases hi : i = 0
      · subst hi
        rw [disjoint_iff, eq_bot_iff]
        intro x hx
        have : (⨆ j, ⨆ (_ : j ≠ (0 : ZMod 4)),
            ((if j = 0 then ⊤ else ⊥ : AddSubgroup ℤ)).toIntSubmodule) = ⊥ := by
          simp only [iSup_eq_bot]; intro j hj; simp [hj]
        rw [Submodule.mem_inf, this] at hx
        exact hx.2
      · simp [hi]
    · rw [eq_top_iff]; intro x _
      exact Submodule.mem_iSup_of_mem 0 (by simp)
  exact key

/-- The vertex groups `ℤ`, each in degree `0`. -/
def grEx (_ : Fin 1 → ℤ) (i : ZMod 4) : AddSubgroup ℤ :=
  if i = 0 then ⊤ else ⊥

/-- The maps: the identity `C_1 → C_0`, zero otherwise. -/
def fEx (v v' : Fin 1 → ℤ) : ℤ →+ ℤ := if v 0 = 1 ∧ v' 0 = 0 then AddMonoidHom.id ℤ else 0

/-- With `b₀ex` (`b₀(K_1) = 2`, `b₀(K_0) = 1`) the identity `C_1 → C_0` must have degree
`1 − 2 + 1 = 0`, and `grEx` (every `C_v` in degree `0`) is absolute: fails if the degree drops
the `1` (degree `−1`) or exchanges the signs of `b₀` (degree `2`).
Catalogue: qt-def-absolute-4-grading-on-the-cube-of-resolutions-complexes. -/
theorem isAbsoluteGrading_ex : IsAbsoluteGrading b₀ex grEx fEx := by
  refine ⟨fun _ => Khovanov.TriplePointSanity.isInternal_degreeZero, fun v i x _ => ?_, ?_⟩
  · have h : ¬(v 0 = 1 ∧ v 0 = 0) := fun h => by omega
    simp only [fEx, if_neg h, AddMonoidHom.zero_apply]; exact AddSubgroup.zero_mem _
  intro v v' _ _ i x hx
  by_cases h : v 0 = 1 ∧ v' 0 = 0
  · by_cases hi : i = 0
    · subst hi
      have e : (((1 - (b₀ex v : ℤ) + (b₀ex v' : ℤ)) : ℤ) : ZMod 4) = 0 := by
        simp only [b₀ex, h.1, h.2]; decide
      rw [e, add_zero]
      simp only [fEx, if_pos h, AddMonoidHom.id_apply, grEx, ↓reduceIte]
      exact AddSubgroup.mem_top x
    · rw [grEx, if_neg hi, AddSubgroup.mem_bot] at hx
      subst hx; rw [map_zero]; exact AddSubgroup.zero_mem _
  · simp only [fEx, if_neg h, AddMonoidHom.zero_apply]; exact AddSubgroup.zero_mem _

/-- With `u = v` the complex `C[vv]` is `C_v` unshifted (`j(v) = 0`): fails for a `j` with a
stray constant.
Catalogue: qt-def-absolute-4-grading-on-the-cube-of-resolutions-complexes. -/
theorem of_mem_cubeGrading_self {N : ℕ} (b₀ : (Fin N → ℤ) → ℕ) {C : (Fin N → ℤ) → Type}
    [∀ v, AddCommGroup (C v)] (gr : ∀ v, ZMod 4 → AddSubgroup (C v)) (v : Fin N → ℤ) (i : ZMod 4)
    (x : C v) (hx : x ∈ gr v i) :
    DirectSum.of (fun v' : {v' // v ≤ v' ∧ v' ≤ v} => C v'.1) ⟨v, le_rfl, le_rfl⟩ x ∈
      cubeGrading b₀ gr v v i := by
  have h0 : cubeShift b₀ v v v = 0 := by
    have : (fun k => 2 * v k - v k) = v := funext fun k => by ring
    simp [cubeShift, iota, this]
  refine AddSubgroup.mem_iSup_of_mem ⟨v, le_rfl, le_rfl⟩ (AddSubgroup.mem_map.2 ⟨x, ?_, rfl⟩)
  simpa [shift, h0] using hx

/-- In `C[10]` (`b₀ex`), a degree-`0` element of `C_0` sits in degree `1 = 0 − j(0)`,
`j(0) = −1`: fails for the shift `⟨−j⟩` in place of `⟨j⟩`.
Catalogue: qt-def-absolute-4-grading-on-the-cube-of-resolutions-complexes. -/
theorem of_mem_cubeGrading_ex {C : (Fin 1 → ℤ) → Type} [∀ v, AddCommGroup (C v)]
    (gr : ∀ v, ZMod 4 → AddSubgroup (C v)) (x : C ![0]) (hx : x ∈ gr ![0] 0) :
    DirectSum.of (fun v' : {v' // ![0] ≤ v' ∧ v' ≤ ![1]} => C v'.1)
      ⟨![0], le_rfl, fun k => by fin_cases k; decide⟩ x ∈ cubeGrading b₀ex gr ![1] ![0] 1 := by
  have h : (1 : ZMod 4) + ((cubeShift b₀ex ![1] ![0] ![0] : ℤ) : ZMod 4) = 0 := by decide
  refine AddSubgroup.mem_iSup_of_mem ⟨![0], le_rfl, fun k => by fin_cases k; decide⟩
    (AddSubgroup.mem_map.2 ⟨x, ?_, rfl⟩)
  simpa only [shift, h] using hx

/-- The family `⊤` in every degree (`N = 1`, `C_v = ℤ`, all maps zero) is not an absolute grading:
its four summands `ℤ` meet in `ℤ ≠ 0`; fails for a predicate without the clause that each `gr v`
is a `ℤ/4` grading of `C_v` (there every map has every degree).
Catalogue: qt-def-absolute-4-grading-on-the-cube-of-resolutions-complexes. -/
theorem not_isAbsoluteGrading_top :
    ¬ IsAbsoluteGrading (N := 1) (fun _ => 0) (C := fun _ => ℤ) (fun _ _ => ⊤)
      (fun _ _ => 0) := by
  rintro ⟨hint, -, -⟩
  have hdis := (hint 0).addSubgroup_iSupIndep.pairwiseDisjoint (show (0 : ZMod 4) ≠ 1 by decide)
  have h1 : (1 : ℤ) ∈ (⊤ : AddSubgroup ℤ) ⊓ ⊤ := ⟨AddSubgroup.mem_top _, AddSubgroup.mem_top _⟩
  rw [hdis.eq_bot, AddSubgroup.mem_bot] at h1
  exact one_ne_zero h1

/-- `ℤ` in degree `0` with the identity as the differential of every `C_v` (all edge maps zero)
is not an absolute grading: the differential `f_{vv}` has degree `0`, not `−1`; fails for a
predicate without the clause on `f_{vv}`.
Catalogue: qt-def-absolute-4-grading-on-the-cube-of-resolutions-complexes. -/
theorem not_isAbsoluteGrading_selfId :
    ¬ IsAbsoluteGrading (N := 1) (fun _ => 0) (C := fun _ => ℤ)
      (fun _ i => if i = 0 then ⊤ else ⊥)
      (fun v v' => if v = v' then AddMonoidHom.id ℤ else 0) := by
  rintro ⟨-, hself, -⟩
  have h := hself 0 0 1 (by beta_reduce; rw [if_pos rfl]; exact AddSubgroup.mem_top 1)
  have hne : ¬((0 : ZMod 4) - 1 = 0) := by decide
  beta_reduce at h
  rw [if_pos rfl, AddMonoidHom.id_apply, if_neg hne, AddSubgroup.mem_bot] at h
  exact one_ne_zero h

end Instanton

section Tensor

/-- The cube `L ↦ Fin (a|L| + 1)` of types, inclusions as structure maps. -/
def finCube (I : Type) (a : ℕ) : CommCube I Type where
  obj L := Fin (a * L.card + 1)
  map h := TypeCat.ofHom
    (Fin.castLE (Nat.succ_le_succ (Nat.mul_le_mul_left a (Finset.card_le_card (leOfHom h)))))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `(V ⊗ W)({0, 1}) = V({0, 1}) × W({0, 1})` has `3 · 5` elements for `V = finCube 1`,
`W = finCube 2`: fails for `V ⊗ V`, or a product over different vertices.
Catalogue: qt-def-internal-and-external-tensor-products-of-cubes. -/
theorem card_tensor_obj :
    Nat.card (((finCube (Fin 2) 1).tensor (finCube (Fin 2) 2)).obj Finset.univ) = 15 := by
  show Nat.card (Fin (1 * (Finset.univ : Finset (Fin 2)).card + 1) ×
    Fin (2 * (Finset.univ : Finset (Fin 2)).card + 1)) = 15
  simp

/-- `(V ⊠ W)({0} ⊔ {0, 1}) = V({0}) × W({0, 1})` has `2 · 5` elements: fails if `V` is read on
the right summand and `W` on the left (`3 · 3`), or if the indexing is dropped.
Catalogue: qt-def-internal-and-external-tensor-products-of-cubes. -/
theorem card_boxTensor_obj :
    Nat.card (((finCube (Fin 2) 1).boxTensor (finCube (Fin 2) 2)).obj
      {Sum.inl 0, Sum.inr 0, Sum.inr 1}) = 10 := by
  show Nat.card (Fin (1 * ({Sum.inl 0, Sum.inr 0, Sum.inr 1} : Finset (Fin 2 ⊕ Fin 2)).toLeft.card
    + 1) × Fin (2 * ({Sum.inl 0, Sum.inr 0, Sum.inr 1} : Finset (Fin 2 ⊕ Fin 2)).toRight.card + 1))
      = 10
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_fin]
  decide

section General

universe u v w

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] {I I₁ I₂ : Type v}

/-- The value of the internal tensor product: `(V ⊗ W)(T) = V(T) ⊗ W(T)`, with `V` on the left. -/
theorem tensor_obj (V W : CommCube I S) (T : Finset I) :
    (V.tensor W).obj T = V.obj T ⊗ W.obj T :=
  rfl

/-- The structure maps of the internal tensor product are formed entrywise:
`ξ_a^{V ⊗ W}(T) = ξ_a^V(T) ⊗ ξ_a^W(T)`. -/
theorem tensor_structureMap [DecidableEq I] (V W : CommCube I S) (T : Finset I) (a : I) :
    (V.tensor W).structureMap T a = V.structureMap T a ⊗ₘ W.structureMap T a :=
  rfl

/-- The structure map of `V ⊠ W` along any inclusion `A ⊂ B` is the map of `V` along the parts in
`I₁`, tensored with the map of `W` along the parts in `I₂`. -/
theorem boxTensor_map (V : CommCube I₁ S) (W : CommCube I₂ S) {A B : Finset (I₁ ⊕ I₂)}
    (f : A ⟶ B) :
    (V.boxTensor W).map f =
      (V.map (homOfLE (Finset.toLeft_monotone (leOfHom f))) ▷ W.obj A.toRight ≫
        V.obj B.toLeft ◁ W.map (homOfLE (Finset.toRight_monotone (leOfHom f))) :
        V.obj A.toLeft ⊗ W.obj A.toRight ⟶ V.obj B.toLeft ⊗ W.obj B.toRight) := by
  simp [CommCube.boxTensor]
  rfl

/-- The value of the external tensor product: `(V ⊠ W)(T₁ ⊔ T₂) = V(T₁) ⊗ W(T₂)`. -/
theorem boxTensor_obj_disjSum (V : CommCube I₁ S) (W : CommCube I₂ S) (T₁ : Finset I₁)
    (T₂ : Finset I₂) : (V.boxTensor W).obj (T₁.disjSum T₂) = V.obj T₁ ⊗ W.obj T₂ := by
  show V.obj (T₁.disjSum T₂).toLeft ⊗ W.obj (T₁.disjSum T₂).toRight = _
  rw [Finset.toLeft_disjSum, Finset.toRight_disjSum]

/-- Adding `inl a` to `T₁ ⊔ T₂` gives `(T₁ ∪ {a}) ⊔ T₂`. -/
theorem insert_inl_disjSum [DecidableEq I₁] [DecidableEq I₂] (T₁ : Finset I₁) (T₂ : Finset I₂)
    (a : I₁) : insert (Sum.inl a) (T₁.disjSum T₂) = (insert a T₁).disjSum T₂ := by
  ext (x | x) <;> simp

/-- Adding `inr b` to `T₁ ⊔ T₂` gives `T₁ ⊔ (T₂ ∪ {b})`. -/
theorem insert_inr_disjSum [DecidableEq I₁] [DecidableEq I₂] (T₁ : Finset I₁) (T₂ : Finset I₂)
    (b : I₂) : insert (Sum.inr b) (T₁.disjSum T₂) = T₁.disjSum (insert b T₂) := by
  ext (x | x) <;> simp

/-- A map of `V ⊠ W` along `A ⊂ B`, read through identifications of the parts of `A` and `B`. -/
theorem boxTensor_map_homOfLE (V : CommCube I₁ S) (W : CommCube I₂ S)
    {A B : Finset (I₁ ⊕ I₂)} (hAB : A ≤ B) {A₁ B₁ : Finset I₁} {A₂ B₂ : Finset I₂}
    (h₁ : A.toLeft = A₁) (h₂ : B.toLeft = B₁) (h₃ : A.toRight = A₂) (h₄ : B.toRight = B₂)
    (hl : A₁ ≤ B₁) (hr : A₂ ≤ B₂) :
    (V.boxTensor W).map (homOfLE hAB) =
      eqToHom (by subst h₁ h₃; rfl) ≫ (V.map (homOfLE hl) ⊗ₘ W.map (homOfLE hr)) ≫
        eqToHom (by subst h₂ h₄; rfl) := by
  subst h₁ h₂ h₃ h₄
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, tensorHom_def]
  exact boxTensor_map V W (homOfLE hAB)

/-- For `a ∈ I₁` the structure map of the external tensor product is `ξ_a^V(T₁) ⊗ id_{W(T₂)}`,
read through `(V ⊠ W)(T₁ ⊔ T₂) = V(T₁) ⊗ W(T₂)` and `(V ⊠ W)(T₁a ⊔ T₂) = V(T₁a) ⊗ W(T₂)`. -/
theorem boxTensor_structureMap_inl [DecidableEq I₁] [DecidableEq I₂] (V : CommCube I₁ S)
    (W : CommCube I₂ S) (T₁ : Finset I₁) (T₂ : Finset I₂) (a : I₁) :
    (V.boxTensor W).structureMap (T₁.disjSum T₂) (Sum.inl a) =
      eqToHom (boxTensor_obj_disjSum V W T₁ T₂) ≫
        (V.structureMap T₁ a ⊗ₘ 𝟙 (W.obj T₂)) ≫
          eqToHom ((boxTensor_obj_disjSum V W (insert a T₁) T₂).symm.trans
            (congrArg (V.boxTensor W).obj (insert_inl_disjSum T₁ T₂ a).symm)) := by
  rw [CommCube.structureMap, boxTensor_map_homOfLE V W _ (Finset.toLeft_disjSum (t := T₂))
    (by rw [Finset.toLeft_insert_inl, Finset.toLeft_disjSum])
    (Finset.toRight_disjSum (s := T₁))
    (by rw [Finset.toRight_insert_inl, Finset.toRight_disjSum])
    (Finset.subset_insert a T₁) le_rfl]
  simp [CommCube.structureMap]

/-- For `b ∈ I₂` the structure map of the external tensor product is `id_{V(T₁)} ⊗ ξ_b^W(T₂)`,
read through `(V ⊠ W)(T₁ ⊔ T₂) = V(T₁) ⊗ W(T₂)` and `(V ⊠ W)(T₁ ⊔ T₂b) = V(T₁) ⊗ W(T₂b)`. -/
theorem boxTensor_structureMap_inr [DecidableEq I₁] [DecidableEq I₂] (V : CommCube I₁ S)
    (W : CommCube I₂ S) (T₁ : Finset I₁) (T₂ : Finset I₂) (b : I₂) :
    (V.boxTensor W).structureMap (T₁.disjSum T₂) (Sum.inr b) =
      eqToHom (boxTensor_obj_disjSum V W T₁ T₂) ≫
        (𝟙 (V.obj T₁) ⊗ₘ W.structureMap T₂ b) ≫
          eqToHom ((boxTensor_obj_disjSum V W T₁ (insert b T₂)).symm.trans
            (congrArg (V.boxTensor W).obj (insert_inr_disjSum T₁ T₂ b).symm)) := by
  rw [CommCube.structureMap, boxTensor_map_homOfLE V W _ (Finset.toLeft_disjSum (t := T₂))
    (by rw [Finset.toLeft_insert_inr, Finset.toLeft_disjSum])
    (Finset.toRight_disjSum (s := T₁))
    (by rw [Finset.toRight_insert_inr, Finset.toRight_disjSum])
    le_rfl (Finset.subset_insert b T₂)]
  simp [CommCube.structureMap]

end General

/-- The constant cube at an object `X`. -/
def constCube (I : Type) {S : Type*} [Category S] (X : S) : CommCube I S :=
  (Functor.const (Finset I)).obj X

/-- The order of the factors of the internal tensor product: in the discrete monoidal category of
the permutations of three letters, the product of the constant cubes at the transpositions
`(0 1)` and `(1 2)` has the value `(0 1)(1 2)`, which is not `(1 2)(0 1)`. -/
theorem tensor_obj_constCube_swap :
    ((constCube (Fin 1) (Discrete.mk (Equiv.swap (0 : Fin 3) 1))).tensor
      (constCube (Fin 1) (Discrete.mk (Equiv.swap (1 : Fin 3) 2)))).obj ∅ =
        Discrete.mk (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) :=
  rfl

/-- The order of the factors of the external tensor product: the first cube gives the left
factor.  In the discrete monoidal category of the permutations of three letters the product of
the constant cubes at `(0 1)` and `(1 2)` has the value `(0 1)(1 2)`, which is not `(1 2)(0 1)`. -/
theorem boxTensor_obj_constCube_swap :
    ((constCube (Fin 1) (Discrete.mk (Equiv.swap (0 : Fin 3) 1))).boxTensor
      (constCube (Fin 1) (Discrete.mk (Equiv.swap (1 : Fin 3) 2)))).obj ∅ =
        Discrete.mk (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) :=
  rfl

/-- The cube `L ↦ Fin (a|L| + 1)` of types whose structure maps are the inclusions onto the
last elements, `x ↦ x + a(|L'| - |L|)`. -/
def finCubeTop (I : Type) (a : ℕ) : CommCube I Type where
  obj L := Fin (a * L.card + 1)
  map {L L'} h := TypeCat.ofHom fun x ↦
    ⟨x.1 + a * (L'.card - L.card), by
      have hc := Finset.card_le_card (leOfHom h)
      have hx := x.2
      have : a * L.card + a * (L'.card - L.card) = a * L'.card := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hc]
      omega⟩
  map_id L := by
    ext x; simp
  map_comp {L L' L''} f g := by
    ext x
    have h1 := Finset.card_le_card (leOfHom f)
    have h2 := Finset.card_le_card (leOfHom g)
    show x.1 + a * (L''.card - L.card) = x.1 + a * (L'.card - L.card) + a * (L''.card - L'.card)
    have : a * (L''.card - L.card) = a * (L'.card - L.card) + a * (L''.card - L'.card) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega

/-- The structure maps of the internal tensor product are those of `V` in the first entry and
those of `W` in the second: for the cube `V` of the inclusions `Fin 1 → Fin 2` onto the first
element and the cube `W` of the inclusions onto the last one, along `∅ ⊂ {0}` the pair `(0, 0)`
goes to `(0, 1)`, not to `(1, 0)`. -/
theorem tensor_map_apply :
    ((finCube (Fin 1) 1).tensor (finCubeTop (Fin 1) 1)).map
      (homOfLE (Finset.empty_subset Finset.univ)) ((0 : Fin 1), (0 : Fin 1)) =
        ((0 : Fin 2), (1 : Fin 2)) :=
  rfl

end Tensor

section Dual

variable (R : Type) [CommRing R]

/-- The dual of the constant cube at `M` is the constant cube at `M*`, every structure
map the identity: fails for a `V*` whose maps are not the duals of those of `V`.
Catalogue: qt-def-dual-commutative-i-cube. -/
theorem dual_const_map {I : Type} [Fintype I] [DecidableEq I]
    (M : GradedObject ℤ (ModuleCat.{0} R)) {L L' : Finset I} (h : L ⟶ L') :
    (CommCube.dual R ((Functor.const (Finset I)).obj M)).map h =
      𝟙 ((GradedModule.dualFunctor R).obj (op M)) :=
  (GradedModule.dualFunctor R).map_id _

/-- `V*(I) = V(∅)*`: fails if `V*(L)` does not read `V` at the complement of `L`.
Catalogue: qt-def-dual-commutative-i-cube. -/
theorem dual_obj_univ {I : Type} [Fintype I] [DecidableEq I]
    (V : CommCube I (GradedObject ℤ (ModuleCat.{0} R))) :
    (CommCube.dual R V).obj Finset.univ = (GradedModule.dualFunctor R).obj (op (V.obj ∅)) := by
  show (GradedModule.dualFunctor R).obj (op (V.obj Finset.univᶜ)) = _
  rw [Finset.compl_univ]

/-- `V*(∅) = V(I)*`: fails if `V*(L)` does not read `V` at the complement of `L`.
Catalogue: qt-def-dual-commutative-i-cube. -/
theorem dual_obj_empty {I : Type} [Fintype I] [DecidableEq I]
    (V : CommCube I (GradedObject ℤ (ModuleCat.{0} R))) :
    (CommCube.dual R V).obj ∅ = (GradedModule.dualFunctor R).obj (op (V.obj Finset.univ)) := by
  show (GradedModule.dualFunctor R).obj (op (V.obj ∅ᶜ)) = _
  rw [Finset.compl_empty]

end Dual

section TriplePoint

/-- The zero cube on `{0, 1, 2}`: vertices `ℤ`, zero edges. -/
abbrev zeroCube : SkewCube (Fin 3) (ModuleCat.{0} ℤ) where
  obj _ := ModuleCat.of ℤ ℤ
  map _ _ _ := 0
  anticomm _ _ _ _ _ _ _ := by simp

/-- The cube on `{0, 1, 2}` with vertices `ℤ` whose only nonzero edges are the identities
`{0} → {0, 1}` and `{1} → {0, 1}`; every square has a zero edge on each path. -/
abbrev hookCube : SkewCube (Fin 3) (ModuleCat.{0} ℤ) where
  obj _ := ModuleCat.of ℤ ℤ
  map L c _ := if (L = {0} ∧ c = 1) ∨ (L = {1} ∧ c = 0) then 𝟙 _ else 0
  anticomm L a b ha hb hab hba := by
    have key : ∀ (L : Finset (Fin 3)) (a b : Fin 3), a ∉ L → b ∉ insert a L →
        ¬(((L = {0} ∧ a = 1) ∨ (L = {1} ∧ a = 0)) ∧
          ((insert a L = {0} ∧ b = 1) ∨ (insert a L = {1} ∧ b = 0))) := by decide
    have k1 := key L a b ha hab
    have k2 := key L b a hb hba
    split_ifs <;> simp_all

lemma ι_ext {n : ℤ} (L : {L : Finset (Fin 3) // (L.card : ℤ) = n}) (x : ℤ) :
    (biproduct.π (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = n} => zeroCube.obj L.1) L).hom
      ((biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = n} => zeroCube.obj L.1) L).hom
        x) = x := by
  have key : biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = n} => zeroCube.obj L.1) L ≫
      biproduct.π _ L = 𝟙 _ := by simp
  exact congrArg (fun g => g.hom x) key

/-- `summandOver` in degree `1` for `∗100` is the vertex `{0}`, nonzero: fails for a summand that
is always `0` (the conditions read the wrong way round).
Catalogue: qt-con-submodules-x1-x2-x3-of-c-d1-for-the-triple-point-move. -/
theorem summandOver_ne_bot : zeroCube.summandOver (fun L => 0 ∈ L ∧ 1 ∉ L ∧ 2 ∉ L) 1 ≠ ⊥ := by
  intro h
  let L : {L : Finset (Fin 3) // (L.card : ℤ) = 1} := ⟨{0}, by decide⟩
  have hmem : (biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = 1} => zeroCube.obj L.1)
      L).hom (1 : ℤ) ∈ zeroCube.summandOver (fun L => 0 ∈ L ∧ 1 ∉ L ∧ 2 ∉ L) 1 :=
    Submodule.mem_iSup_of_mem L
      (Submodule.mem_iSup_of_mem (by decide) (LinearMap.mem_range_self _ _))
  rw [h, Submodule.mem_bot] at hmem
  have := ι_ext L 1
  rw [hmem, map_zero] at this
  exact absurd this (show (0 : ℤ) ≠ 1 by decide)

/-- No vertex of degree `2` has the pattern `∗100`: fails if `summandOver` drops the condition.
Catalogue: qt-con-submodules-x1-x2-x3-of-c-d1-for-the-triple-point-move. -/
theorem summandOver_eq_bot : zeroCube.summandOver (fun L => 0 ∈ L ∧ 1 ∉ L ∧ 2 ∉ L) 2 = ⊥ := by
  refine iSup_eq_bot.2 fun L => iSup_eq_bot.2 fun h => absurd h ?_
  have key : ∀ L : Finset (Fin 3), L.card = 2 → ¬(0 ∈ L ∧ 1 ∉ L ∧ 2 ∉ L) := by decide
  exact key L.1 (by exact_mod_cast L.2)

lemma card_single {m n : ℤ} (h : m + -1 = n) (L : {L : Finset (Fin 3) // (L.card : ℤ) = m})
    (hL : L.1 = {0, 1}) (q : Fin 3) : (({q} : Finset (Fin 3)).card : ℤ) = n := by
  have h2 := L.2
  rw [hL] at h2
  have : (({0, 1} : Finset (Fin 3)).card : ℤ) = 2 := by decide
  simp only [Finset.card_singleton, Nat.cast_one]; omega

/-- The components of `δ` on `hookCube`: the identity `V({0, 1}) → V({q})`, zero elsewhere. -/
def hookDeltaV (q : Fin 3) (m n : ℤ) (h : m + -1 = n) : hookCube.complexX m ⟶ hookCube.complexX n :=
  biproduct.desc fun L => if hL : L.1 = {0, 1} then
    biproduct.ι (fun L' : {L' : Finset (Fin 3) // (L'.card : ℤ) = n} => hookCube.obj L'.1)
      ⟨{q}, card_single h L hL q⟩ else 0

lemma ι_hookDeltaV (q : Fin 3) (m n : ℤ) (h : m + -1 = n) (L) :
    biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = m} => hookCube.obj L.1) L ≫
      hookDeltaV q m n h = if hL : L.1 = {0, 1} then
    biproduct.ι (fun L' : {L' : Finset (Fin 3) // (L'.card : ℤ) = n} => hookCube.obj L'.1)
      ⟨{q}, card_single h L hL q⟩ else 0 :=
  biproduct.ι_desc _ _

lemma eq_pair (p q : Fin 3) (hpq : p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0) (K : Finset (Fin 3))
    (hK : p ∈ K ∧ q ∈ K ∧ 2 ∉ K) : K = {0, 1} := by
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert K <;> decide

section Submodules

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {W : SkewCube I (ModuleCat.{0} R)} {p q r : I} {gr : ∀ n : ℤ, ℤ → Submodule ℤ (W.complexX n)}

/-- `dw ∈ X₂` for `w ∈ ∗000` one degree down: fails if the `d y` term of `X₂` is dropped.
Catalogue: qt-con-submodules-x1-x2-x3-of-c-d1-for-the-triple-point-move,
qt-con-submodules-y1-y2-y3-of-c-d2-for-the-triple-point-move. -/
theorem d_mem_triplePointX₂ (n : ℤ) (w : W.complexX (n - 1))
    (hw : w ∈ W.summandOver (fun L => p ∉ L ∧ q ∉ L ∧ r ∉ L) (n - 1)) :
    (W.complex.d (n - 1) n).hom w ∈ W.triplePointX₂ p q r n :=
  Submodule.mem_sup_right (S := W.summandOver (fun L => p ∉ L ∧ q ∉ L ∧ r ∉ L) n) ⟨w, hw, rfl⟩

/-- `∗000 ⊆ X₂`: fails if `X₂` is only the image of `d`.
Catalogue: qt-con-submodules-x1-x2-x3-of-c-d1-for-the-triple-point-move,
qt-con-submodules-y1-y2-y3-of-c-d2-for-the-triple-point-move. -/
theorem summandOver_le_triplePointX₂ (n : ℤ) :
    W.summandOver (fun L => p ∉ L ∧ q ∉ L ∧ r ∉ L) n ≤ W.triplePointX₂ p q r n :=
  le_sup_left

end Submodules

end TriplePoint

section General

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {W : SkewCube I (ModuleCat.{0} R)} {p q r : I} {gr : ∀ n : ℤ, ℤ → Submodule ℤ (W.complexX n)}

lemma π_of_mem_summandOver {P : Finset I → Prop} {n : ℤ} {x : W.complexX n}
    (hx : x ∈ W.summandOver P n) (L : {L : Finset I // (L.card : ℤ) = n}) (hL : ¬P L.1) :
    (biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom x = 0 := by
  refine (show W.summandOver P n ≤ LinearMap.ker (biproduct.π
    (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom from ?_) hx
  refine iSup_le fun L' => iSup_le fun hL' => ?_
  rintro _ ⟨y, rfl⟩
  have hne : L' ≠ L := fun h => hL (h ▸ hL')
  have := congrArg (fun g => g.hom y) (biproduct.ι_π_ne
    (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) hne)
  simpa using this

lemma eq_sum_ι_π {n : ℤ} (x : W.complexX n) :
    x = ∑ L, (biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom
      ((biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom x) := by
  have := congrArg (fun g => g.hom x)
    (biproduct.total (f := fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1))
  simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this.symm

lemma eq_zero_of_π {n : ℤ} (x : W.complexX n)
    (h : ∀ L, (biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom x = 0) :
    x = 0 := by
  rw [eq_sum_ι_π x]
  exact Finset.sum_eq_zero fun L _ => by rw [h L, map_zero]

lemma mem_summandOver_of_π {P : Finset I → Prop} {n : ℤ} (x : W.complexX n)
    (h : ∀ L : {L : Finset I // (L.card : ℤ) = n}, ¬P L.1 →
      (biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom x = 0) :
    x ∈ W.summandOver P n := by
  rw [eq_sum_ι_π x]
  refine Submodule.sum_mem _ fun L _ => ?_
  by_cases hL : P L.1
  · exact Submodule.mem_iSup_of_mem L (Submodule.mem_iSup_of_mem hL (LinearMap.mem_range_self _ _))
  · rw [h L hL, map_zero]; exact zero_mem _

lemma ι_mem_summandOver {P : Finset I → Prop} {n : ℤ} (L : {L : Finset I // (L.card : ℤ) = n})
    (hL : P L.1) (y : W.obj L.1) :
    (biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom y ∈
      W.summandOver P n :=
  Submodule.mem_iSup_of_mem L (Submodule.mem_iSup_of_mem hL (LinearMap.mem_range_self _ _))

lemma π_ι_apply {n : ℤ} (L : {L : Finset I // (L.card : ℤ) = n}) (y : W.obj L.1) :
    (biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom
      ((biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom y) = y := by
  have := congrArg (fun g => g.hom y)
    (biproduct.ι_π_self (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L)
  simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply] at this
  exact this

end General

section General'

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {W : SkewCube I (ModuleCat.{0} R)}

lemma π_ι_ne_apply {n : ℤ} {L L' : {L : Finset I // (L.card : ℤ) = n}} (h : L' ≠ L)
    (y : W.obj L'.1) :
    (biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom
      ((biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L').hom y) = 0 := by
  have := congrArg (fun g => g.hom y)
    (biproduct.ι_π_ne (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) h)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using this

end General'

section Witness

open D1Model

/-- The quantum grading of the witness cube. -/
abbrev wGr := D1Model.grading

/-- The vertex `{p, q}` in degree `2`. -/
abbrev L01 : {L : Finset (Fin 3) // (L.card : ℤ) = 1 + 1} := ⟨{0, 1}, by decide⟩

/-- The vertex `{p}` in degree `1`. -/
abbrev L0 : {L : Finset (Fin 3) // (L.card : ℤ) = 1} := ⟨{0}, by decide⟩

/-- `1 ⊗ 1 ∈ V({p, q})`, as an element of `C²(D1)`. -/
def y01 : cube.complexX (1 + 1) :=
  (biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = 1 + 1} => cube.obj L.1) L01).hom
    (basisVec {0, 1} ⟨0, by decide⟩)

lemma y01_mem : y01 ∈ cube.summandOver (fun L => 0 ∈ L ∧ 1 ∈ L ∧ 2 ∉ L) (1 + 1) :=
  ι_mem_summandOver L01 (by decide) _

lemma y01_mem' : y01 ∈ cube.summandOver (fun L => 1 ∈ L ∧ 0 ∈ L ∧ 2 ∉ L) (1 + 1) :=
  ι_mem_summandOver L01 (by decide) _

lemma π_y01 : (biproduct.π (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = 1 + 1} =>
    cube.obj L.1) L01).hom y01 = basisVec {0, 1} ⟨0, by decide⟩ :=
  π_ι_apply L01 _

lemma y01_ne_zero : y01 ≠ 0 := by
  intro h
  have := π_y01
  rw [h, map_zero] at this
  have := congrFun this ⟨0, by decide⟩
  change (0 : ℤ) = Pi.single (M := fun _ => ℤ) _ 1 _ at this
  simp at this

/-- The edge `V({p}) → V({p, q})` along `q` (the split `Δ`) as a matrix. -/
lemma edge_q_eq : cube.edge 1 {0} {0, 1} = ModuleCat.ofHom (Matrix.toLin'
    (castMat (code (insert 1 {0})) (code {0, 1}) *
      edgeMat (code {0}) 1 (code (insert 1 {0})))) := by
  unfold SkewCube.edge
  split_ifs with h
  · erw [eqToHom_vertex h.2]
    rw [Matrix.toLin'_mul, ModuleCat.ofHom_comp]
    rfl
  · exact absurd (show (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) ∧
      insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} by decide) h

lemma edge_q_apply (w : Fin (dim (code {0})) → ℤ) :
    (cube.edge 1 {0} {0, 1}).hom w = (castMat (code (insert 1 {0})) (code {0, 1}) *
      edgeMat (code {0}) 1 (code (insert 1 {0}))).mulVec w := by
  rw [edge_q_eq]
  rfl

theorem edge_q_row : ∀ k, (castMat (code (insert 1 {0})) (code {0, 1}) *
    edgeMat (code {0}) 1 (code (insert 1 {0}))) ⟨0, by decide⟩ k = 0 := by
  decide +kernel

theorem edge_q_col : (castMat (code (insert 1 {0})) (code {0, 1}) *
    edgeMat (code {0}) 1 (code (insert 1 {0}))) ⟨1, by decide⟩ ⟨0, by decide⟩ ≠ 0 := by
  decide +kernel

lemma eq_L0 (L : {L : Finset (Fin 3) // (L.card : ℤ) = 1}) (h : 1 ∉ L.1 ∧ 0 ∈ L.1 ∧ 2 ∉ L.1) :
    L = L0 := by
  obtain ⟨L, hL⟩ := L
  have hc : L.card = 1 := by exact_mod_cast hL
  have key : ∀ L : Finset (Fin 3), L.card = 1 → 1 ∉ L ∧ 0 ∈ L ∧ 2 ∉ L → L = {0} := by decide
  exact Subtype.ext (key L hc h)

/-- `1 ∈ V({p})`, as an element of `C¹(D1)` (in `∗100`). -/
def x0 : cube.complexX 1 :=
  (biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = 1} => cube.obj L.1) L0).hom
    (basisVec {0} ⟨0, by decide⟩)

lemma summandOver_110_one : cube.summandOver (fun L => 0 ∈ L ∧ 1 ∈ L ∧ 2 ∉ L) 1 = ⊥ := by
  refine iSup_eq_bot.2 fun L => iSup_eq_bot.2 fun h => absurd h ?_
  have key : ∀ L : Finset (Fin 3), L.card = 1 → ¬(0 ∈ L ∧ 1 ∈ L ∧ 2 ∉ L) := by decide
  exact key L.1 (by exact_mod_cast L.2)

end Witness

section D2

open D1Model (dim edgeMat castMat qdeg circles)

/-- The vertex `L` of the `D2` model as a code of `D1`: the crossings `p = 0` and `q = 1` renamed
(bit `0` is set iff `1 ∈ L`, bit `1` iff `0 ∈ L`). -/
def code₂ (L : Finset (Fin 3)) : Fin 8 :=
  ⟨(if (1 : Fin 3) ∈ L then 1 else 0) + (if (0 : Fin 3) ∈ L then 2 else 0) +
    (if (2 : Fin 3) ∈ L then 4 else 0), by split_ifs <;> omega⟩

/-- The renaming `p ↔ q` of the crossings. -/
def sw : Fin 3 → Fin 3 := ![1, 0, 2]

theorem square₂ (L : Finset (Fin 3)) (a b : Fin 3) (ha : a ∉ L) (hb : b ∉ L) (hab : a ≠ b) :
    edgeMat (code₂ (insert a L)) (sw b) (code₂ (insert b (insert a L))) *
        edgeMat (code₂ L) (sw a) (code₂ (insert a L)) +
      castMat (code₂ (insert a (insert b L))) (code₂ (insert b (insert a L))) *
        (edgeMat (code₂ (insert b L)) (sw a) (code₂ (insert a (insert b L))) *
          edgeMat (code₂ L) (sw b) (code₂ (insert b L))) = 0 := by
  revert L a b
  decide +kernel

/-- The vertex `V₂(L)` of the `D2` model. -/
abbrev vertex₂ (L : Finset (Fin 3)) : ModuleCat.{0} ℤ := ModuleCat.of ℤ (Fin (dim (code₂ L)) → ℤ)

lemma eqToHom_vertex₂ {X Y : Finset (Fin 3)} (h : X = Y) :
    eqToHom (congrArg vertex₂ h) =
      ModuleCat.ofHom (Matrix.toLin' (castMat (code₂ X) (code₂ Y))) := by
  subst h
  have : castMat (code₂ X) (code₂ X) = 1 := by
    ext t s; simp [castMat, Matrix.one_apply, Fin.val_inj]
  rw [this, Matrix.toLin'_one, eqToHom_refl]
  rfl

/-- The `D2` model: Khovanov's skew cube of `σ₁σ₂σ₁` over `ℤ` with the crossings `p, q` renamed,
so that the `δ₂` ordering `(p, q, r) = (1, 0, 2)` is the one with a `δ`. -/
def cube₂ : SkewCube (Fin 3) (ModuleCat.{0} ℤ) where
  obj := vertex₂
  map L a _ := ModuleCat.ofHom (Matrix.toLin' (edgeMat (code₂ L) (sw a) (code₂ (insert a L))))
  anticomm L a b ha hb hab hba := by
    have hne : a ≠ b := fun h => hab (h ▸ Finset.mem_insert_self a L)
    rw [eqToHom_vertex₂ (Finset.insert_comm a b L), ← ModuleCat.ofHom_comp,
      ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
      ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← ModuleCat.ofHom_add,
      ← map_add, Matrix.mul_assoc, square₂ L a b ha hb hne, map_zero]
    rfl

/-- The basis vector `e_i ∈ V₂(L)`. -/
def basisVec₂ (L : Finset (Fin 3)) (i : Fin (dim (code₂ L))) : cube₂.obj L := Pi.single i 1

/-- The quantum grading of the `D2` model. -/
def grading₂ (n j : ℤ) :=
  (AddSubgroup.closure {y | ∃ (L : {L : Finset (Fin 3) // (L.card : ℤ) = n})
    (i : Fin (dim (code₂ L.1))), qdeg (code₂ L.1) i.val + n = j ∧
      y = (biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = n} => cube₂.obj L.1) L).hom
        (basisVec₂ L.1 i)}).toIntSubmodule

/-- `δ₂ = −ι` on `V₂({p, q}) → V₂({q})`: the birth of the bigon circle. -/
def birthMat₂ : Matrix (Fin (dim (code₂ {0}))) (Fin (dim (code₂ {0, 1}))) ℤ :=
  fun t s => if t.val = s.val % 2 + 4 * (s.val / 2) then -1 else 0

theorem edge_mul_birth₂ : castMat (code₂ (insert 1 {0})) (code₂ {0, 1}) *
    edgeMat (code₂ {0}) (sw 1) (code₂ (insert 1 {0})) * birthMat₂ = 1 := by
  decide +kernel

/-- The label of the born basis vector. -/
def bornIdx₂ (i : Fin (dim (code₂ {0, 1}))) : Fin (dim (code₂ {0})) :=
  ⟨i.val % 2 + 4 * (i.val / 2), by
    have h := i.2; change i.val < 4 at h; change _ < 8; omega⟩

theorem birthMat₂_col :
    ∀ i t, birthMat₂ t i = -(Pi.single (M := fun _ => ℤ) (bornIdx₂ i) 1 t) := by
  decide +kernel

theorem qdeg_born₂ : ∀ i, qdeg (code₂ {0}) (bornIdx₂ i).val = qdeg (code₂ {0, 1}) i.val + 1 := by
  decide +kernel

/-- `δ₂` on the vertex `V₂({p, q})`. -/
def birthHom₂ : cube₂.obj {0, 1} ⟶ cube₂.obj {0} := ModuleCat.ofHom (Matrix.toLin' birthMat₂)

lemma h01 : (insert 1 {0} : Finset (Fin 3)) = {0, 1} := by decide

@[reassoc]
lemma birthHom₂_comp : birthHom₂ ≫ cube₂.map {0} 1 (by decide) ≫
    eqToHom (congrArg cube₂.obj h01) = 𝟙 _ := by
  erw [eqToHom_vertex₂ h01]
  show ModuleCat.ofHom _ ≫ ModuleCat.ofHom _ ≫ ModuleCat.ofHom _ = _
  rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
    edge_mul_birth₂, Matrix.toLin'_one]
  rfl

lemma card_single₂ {m n : ℤ} (h : m + -1 = n) (L : {L : Finset (Fin 3) // (L.card : ℤ) = m})
    (hL : L.1 = {0, 1}) : (({0} : Finset (Fin 3)).card : ℤ) = n := by
  have h2 := L.2
  rw [hL] at h2
  have : (({0, 1} : Finset (Fin 3)).card : ℤ) = 2 := by decide
  simp only [Finset.card_singleton, Nat.cast_one]; omega

/-- The components of `δ₂`: `−ι : V₂({p, q}) → V₂({q})`, zero on every other vertex. -/
def deltaV₂ (m n : ℤ) (h : m + -1 = n) : cube₂.complexX m ⟶ cube₂.complexX n :=
  biproduct.desc fun L => if hL : L.1 = {0, 1} then
    eqToHom (congrArg cube₂.obj hL) ≫ birthHom₂ ≫
      biproduct.ι (fun L' : {L' : Finset (Fin 3) // (L'.card : ℤ) = n} => cube₂.obj L'.1)
        ⟨{0}, card_single₂ h L hL⟩ else 0

lemma ι_deltaV₂ (m n : ℤ) (h : m + -1 = n) (L) :
    biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = m} => cube₂.obj L.1) L ≫
      deltaV₂ m n h = if hL : L.1 = {0, 1} then
    eqToHom (congrArg cube₂.obj hL) ≫ birthHom₂ ≫
      biproduct.ι (fun L' : {L' : Finset (Fin 3) // (L'.card : ℤ) = n} => cube₂.obj L'.1)
        ⟨{0}, card_single₂ h L hL⟩ else 0 :=
  biproduct.ι_desc _ _

lemma eq_pair₂ (K : Finset (Fin 3)) (hK : 1 ∈ K ∧ 0 ∈ K ∧ 2 ∉ K) : K = {0, 1} := by
  revert K; decide

lemma birth_single₂ (i : Fin (dim (code₂ {0, 1}))) :
    birthHom₂.hom (basisVec₂ {0, 1} i) = -basisVec₂ {0} (bornIdx₂ i) := by
  show Matrix.toLin' birthMat₂ (Pi.single i 1) = -Pi.single (bornIdx₂ i) 1
  ext t
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  exact birthMat₂_col i t

/-- `1 ⊗ 1 ∈ V₂({p, q})`, as an element of `C²(D2)`. -/
def y01₂ : cube₂.complexX (1 + 1) :=
  (biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = 1 + 1} => cube₂.obj L.1) L01).hom
    (basisVec₂ {0, 1} ⟨0, by decide⟩)

lemma y01₂_mem : y01₂ ∈ cube₂.summandOver (fun L => 1 ∈ L ∧ 0 ∈ L ∧ 2 ∉ L) (1 + 1) :=
  ι_mem_summandOver L01 (by decide) _

lemma π_y01₂ : (biproduct.π (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = 1 + 1} =>
    cube₂.obj L.1) L01).hom y01₂ = basisVec₂ {0, 1} ⟨0, by decide⟩ :=
  π_ι_apply L01 _

lemma y01₂_ne_zero : y01₂ ≠ 0 := by
  intro h
  have := π_y01₂
  rw [h, map_zero] at this
  have := congrFun this ⟨0, by decide⟩
  change (0 : ℤ) = Pi.single (M := fun _ => ℤ) _ 1 _ at this
  simp at this

lemma summandOver₂_110_one : cube₂.summandOver (fun L => 1 ∈ L ∧ 0 ∈ L ∧ 2 ∉ L) 1 = ⊥ := by
  refine iSup_eq_bot.2 fun L => iSup_eq_bot.2 fun h => absurd h ?_
  have key : ∀ L : Finset (Fin 3), L.card = 1 → ¬(1 ∈ L ∧ 0 ∈ L ∧ 2 ∉ L) := by decide
  exact key L.1 (by exact_mod_cast L.2)

/-- The vertex `{1}` in degree `1` (`∗010` of `D2`; `∗100` for the ordering `(1, 0, 2)`). -/
abbrev L1 : {L : Finset (Fin 3) // (L.card : ℤ) = 1} := ⟨{1}, by decide⟩

/-- `1 ∈ V₂({1})`, as an element of `C¹(D2)` (in `∗010` of `D2`). -/
def x1₂ : cube₂.complexX 1 :=
  (biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = 1} => cube₂.obj L.1) L1).hom
    (basisVec₂ {1} ⟨0, by decide⟩)

/-- The edge `V₂({1}) → V₂({0, 1})` along `0` (the split `Δ`) as a matrix. -/
lemma edge₂_eq : cube₂.edge 0 {1} {0, 1} = ModuleCat.ofHom (Matrix.toLin'
    (castMat (code₂ (insert 0 {1})) (code₂ {0, 1}) *
      edgeMat (code₂ {1}) (sw 0) (code₂ (insert 0 {1})))) := by
  unfold SkewCube.edge
  split_ifs with h
  · erw [eqToHom_vertex₂ h.2]
    rw [Matrix.toLin'_mul, ModuleCat.ofHom_comp]
    rfl
  · exact absurd (show (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) ∧
      insert (0 : Fin 3) ({1} : Finset (Fin 3)) = {0, 1} by decide) h

lemma edge₂_apply (w : Fin (dim (code₂ {1})) → ℤ) :
    (cube₂.edge 0 {1} {0, 1}).hom w = (castMat (code₂ (insert 0 {1})) (code₂ {0, 1}) *
      edgeMat (code₂ {1}) (sw 0) (code₂ (insert 0 {1}))).mulVec w := by
  rw [edge₂_eq]
  rfl

theorem edge₂_col : (castMat (code₂ (insert 0 {1})) (code₂ {0, 1}) *
    edgeMat (code₂ {1}) (sw 0) (code₂ (insert 0 {1}))) ⟨1, by decide⟩ ⟨0, by decide⟩ ≠ 0 := by
  decide +kernel

end D2

end Khovanov.TriplePointSanity
