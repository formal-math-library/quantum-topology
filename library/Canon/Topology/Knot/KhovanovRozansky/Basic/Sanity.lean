import Canon.KhovanovRozansky.Crossing
import Canon.Lemmas.ComplementaryLemmas.KhovanovRozansky.CrossingChoice
import Canon.Lemmas.ComplementaryLemmas.KhovanovRozansky.Kink
import Canon.Topology.Knot.KhovanovRozansky.Polynomial

/-!
# Tests of the crossing data of a marked diagram

Crossing data exist for every marked diagram, over the rational numbers they are the official
factorizations and maps of Khovanov and Rozansky, and all of them give the same homology. The
unknot drawn with one crossing has the homology of a circle.
-/

namespace ComplementaryLemmas.CrossingDataSanity

universe u

open MvPolynomial

section Source

variable (D : MarkedDiagram) (k : Type u) [CommRing k] (n : ℕ)

/-- Crossing data exist: the maps with the parameters `μ = 0` and `λ = 0`. -/
noncomputable def standard : D.CrossingData k n where
  χ₀ c := MarkedDiagram.chiZero D k n c 0
  χ₁ c := MarkedDiagram.chiOne D k n c 0
  exists_chiZero _ := ⟨0, rfl⟩
  exists_chiOne _ := ⟨0, rfl⟩

/-- Over the rational numbers `C(Γ⁰)` is the factorization of the oriented resolution of a
crossing with the same marks. -/
theorem resolutionZero_eq (c : D.C) :
    (MarkedDiagram.resolutionZero D ℚ n c).parity = (_root_.KhovanovRozansky.resolutionZero n
        (D.outMark c 0) (D.outMark c 1) (D.inMark c 1) (D.inMark c 0)).parity ∧
      (MarkedDiagram.resolutionZero D ℚ n c).deg = (_root_.KhovanovRozansky.resolutionZero n
        (D.outMark c 0) (D.outMark c 1) (D.inMark c 1) (D.inMark c 0)).deg ∧
      Matrix.toLin' (MarkedDiagram.resolutionZero D ℚ n c).d =
        (_root_.KhovanovRozansky.resolutionZero n (D.outMark c 0) (D.outMark c 1) (D.inMark c 1)
          (D.inMark c 0)).d :=
  ⟨rfl, rfl, rfl⟩

/-- Over the rational numbers `C(Γ¹)` is the factorization of the resolution with a wide edge of a
crossing with the same marks. -/
theorem resolutionOne_eq (c : D.C) :
    (MarkedDiagram.resolutionOne D ℚ n c).parity = (_root_.KhovanovRozansky.resolutionOne n
        (D.outMark c 0) (D.outMark c 1) (D.inMark c 1) (D.inMark c 0)).parity ∧
      (MarkedDiagram.resolutionOne D ℚ n c).deg = (_root_.KhovanovRozansky.resolutionOne n
        (D.outMark c 0) (D.outMark c 1) (D.inMark c 1) (D.inMark c 0)).deg ∧
      Matrix.toLin' (MarkedDiagram.resolutionOne D ℚ n c).d =
        (_root_.KhovanovRozansky.resolutionOne n (D.outMark c 0) (D.outMark c 1) (D.inMark c 1)
          (D.inMark c 0)).d := by
  refine ⟨rfl, ?_, rfl⟩
  ext (i | i) <;> fin_cases i
  · rfl
  · change (3 - 2 * n : ℤ) = 4 - 2 * n + -1
    ring
  · change (-n : ℤ) = 1 - n + -1
    ring
  · change (2 - n : ℤ) = 3 - n + -1
    ring

/-- Over the rational numbers `χ₀` is the map of a crossing with the same marks. -/
theorem chiZero_eq (c : D.C) (μ : ℤ) :
    Matrix.toLin' (MarkedDiagram.chiZero D ℚ n c μ).1 =
      (_root_.KhovanovRozansky.chiZeroB n μ (D.outMark c 0) (D.outMark c 1) (D.inMark c 1)
        (D.inMark c 0)).1 :=
  rfl

/-- Over the rational numbers `χ₁` is the map of a crossing with the same marks. -/
theorem chiOne_eq (c : D.C) (l : ℤ) :
    Matrix.toLin' (MarkedDiagram.chiOne D ℚ n c l).1 =
      (_root_.KhovanovRozansky.chiOneB n l (D.outMark c 0) (D.outMark c 1) (D.inMark c 1)
        (D.inMark c 0)).1 :=
  rfl

/-- With the parameters `μ = 1` and `λ = 0` the composite `χ₁ χ₀` is the multiplication by
`x₁ - x₃`. -/
theorem chiOne_mul_chiZero (c : D.C) :
    let f : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial D.M k) :=
      (MarkedDiagram.chiOne D k n c 0).1
    let g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial D.M k) :=
      (MarkedDiagram.chiZero D k n c 1).1
    f * g = (X (D.outMark c 0) - X (D.inMark c 1) : MvPolynomial D.M k) • 1 := by
  intro f g
  change Matrix.fromBlocks _ 0 0 _ * Matrix.fromBlocks _ 0 0 _ = _
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
  congr 1
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [_root_.KhovanovRozansky.chiOneMatrices, _root_.KhovanovRozansky.chiZeroMatrices] <;>
      ring
  · simp
  · simp
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [_root_.KhovanovRozansky.chiOneMatrices, _root_.KhovanovRozansky.chiZeroMatrices] <;>
      ring

end Source

/-- The ends of the edges of `kink`. -/
abbrev Dart : Type := (Empty ⊕ Unit × Fin 2 × Bool) × Bool

/-- The next end of an edge in the cyclic order at a mark or at the crossing. -/
def turn : Dart → Dart
  | (.inr (c, i, s), b) =>
    if s = b then
      if i = 0 then if s then (.inr (c, 1, true), true) else (.inr (c, 0, true), true)
      else if s then (.inr (c, 1, false), false) else (.inr (c, 0, false), false)
    else (.inr (c, i, !s), !b)

/-- The end before it. -/
def turnBack : Dart → Dart
  | (.inr (c, i, s), b) =>
    if s = b then
      if i = 0 then if s then (.inr (c, 0, false), false) else (.inr (c, 1, false), false)
      else if s then (.inr (c, 0, true), true) else (.inr (c, 1, true), true)
    else (.inr (c, i, !s), !b)

/-- The quotient by a relation has `k` elements when a function `f` to `k` values is constant on
its classes and every element is carried to a chosen one with the same value by the iterates of a
function that stays in the classes. -/
theorem card_quot {α : Type} {r : α → α → Prop} {k : ℕ} (f : α → Fin k) (s : Fin k → α)
    (φ : α → α) (hf : ∀ a b, r a b → f a = f b) (hs : ∀ i, f (s i) = i) (hφ : ∀ a, r a (φ a))
    (h : ∀ a, ∃ m : Fin 8, φ^[m] a = s (f a)) : Nat.card (Quot r) = k := by
  have key (m : ℕ) (a : α) : Quot.mk r a = Quot.mk r (φ^[m] a) := by
    induction m generalizing a with
    | zero => rfl
    | succ m ih => exact (Quot.sound (hφ a)).trans (ih (φ a))
  rw [Nat.card_congr (β := Fin k) ⟨Quot.lift f hf, fun i => Quot.mk r (s i),
    fun x => Quot.inductionOn x fun a => ?_, hs⟩, Nat.card_fin]
  obtain ⟨m, hm⟩ := h a
  exact (congrArg _ hm.symm).trans (key m a).symm

/-- The unknot drawn with one crossing, of either sign, and with one mark on each of its two
loops. -/
abbrev kink (positive : Bool) : MarkedDiagram where
  M := Fin 2
  C := Unit
  A := Empty
  O := Empty
  boundary := ∅
  src := Empty.elim
  tgt := Empty.elim
  inMark _ i := i
  outMark _ i := i
  positive _ := positive
  dartEnd
    | (.inr (c, i, true), b) => cond b (.inr c) (.inl i)
    | (.inr (c, i, false), b) => cond b (.inl i) (.inr c)
  dartEnd_eq := by decide
  valence := by decide
  rot := ⟨turn, turnBack, by decide, by decide⟩
  rot_end := by decide
  rot_ne := by decide
  rot_crossing _ := ⟨rfl, rfl, rfl, rfl⟩
  planar := by
    have h₁ : Nat.card (Quot fun a b : Dart => b = turn (a.1, !a.2)) = 3 :=
      card_quot (fun | (.inr (_, 0, _), true) => 0 | (.inr (_, 1, _), false) => 1 | _ => 2)
        ![(.inr ((), 0, true), true), (.inr ((), 1, true), false), (.inr ((), 0, true), false)]
        (fun a => turn (a.1, !a.2)) (by decide) (by decide) (fun _ => rfl) (by decide)
    have h₂ : Nat.card (Quot fun a b : Dart => b = turn a ∨ b = (a.1, !a.2)) = 1 :=
      card_quot (fun _ => 0) ![(.inr ((), 0, true), true)]
        (fun a : Dart => if turn (turn a) = a then (a.1, !a.2) else turn a)
        (fun _ _ _ => rfl) (by decide) (by decide) (by decide)
    exact (congrArg (2 + 1 + ·) h₁).trans (congrArg (4 + 2 * ·) h₂).symm
  outer := by simp

section Homology

variable {k : Type u} [CommRing k] {σ : Type} {δ : ℤ} {w : MvPolynomial σ k}

/-- The homology of `C` in the given degrees is not zero. -/
def HasHomology (C : FactorizationComplex (weightedHomogeneousSubmodule k fun _ : σ => (2 : ℤ)) δ w)
    (i : ℤ) (e : ZMod 2) (j : ℤ) : Prop :=
  Nontrivial (C.homologyPiece i e j)

/-- Both differentials of `C` send some basis vector of the given degrees to zero, and send
nothing into it with a constant coefficient. -/
def HasIsolated (C : FactorizationComplex (weightedHomogeneousSubmodule k fun _ : σ => (2 : ℤ)) δ w)
    (i : ℤ) (e : ZMod 2) (j : ℤ) : Prop :=
  ∃ b, C.hdeg b = i ∧ C.parity b = e ∧ C.deg b = j ∧ (∀ a, C.d a b = 0) ∧ (∀ a, C.D a b = 0) ∧
    (∀ a, constantCoeff (C.d b a) = 0) ∧ ∀ a, constantCoeff (C.D b a) = 0

variable [Nontrivial k]

/-- Such a basis vector has a nonzero class in the homology. -/
theorem HasIsolated.hasHomology
    {C : FactorizationComplex (weightedHomogeneousSubmodule k fun _ : σ => (2 : ℤ)) δ w} {i : ℤ}
    {e : ZMod 2} {j : ℤ} (h : HasIsolated C i e j) : HasHomology C i e j := by
  classical
  obtain ⟨b, rfl, rfl, rfl, hd, hD, hd', hD'⟩ := h
  have hx : (Pi.single b 1 : C.ι → MvPolynomial σ k) ∈
      C.gradedPart (C.hdeg b) (C.parity b) (C.deg b) := by
    refine Submodule.mem_pi.2 fun a _ => ?_
    by_cases h : a = b
    · subst h
      rw [if_pos ⟨rfl, rfl⟩, Pi.single_eq_same, sub_self]
      exact isWeightedHomogeneous_one k _
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  have hdx : Matrix.toLin' C.d (Pi.single b 1) = 0 := by
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    exact funext hd
  have hDx : Matrix.toLin' C.D (Pi.single b 1) = 0 := by
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    exact funext hD
  rw [HasHomology, Submodule.Quotient.nontrivial_iff]
  intro h0
  have hmem : (⟨Pi.single b 1, ⟨hx, hdx⟩, 0, zero_mem _, (map_zero _).trans hDx.symm⟩ :
      ↥(C.gradedPart (C.hdeg b) (C.parity b) (C.deg b) ⊓
        LinearMap.ker ((Matrix.toLin' C.d).restrictScalars k) ⊓
        ((C.gradedPart (C.hdeg b + 1) (C.parity b + 1) (C.deg b - δ)).map
          ((Matrix.toLin' C.d).restrictScalars k)).comap
          ((Matrix.toLin' C.D).restrictScalars k))) ∈ (⊤ : Submodule k _) := trivial
  rw [← h0, Submodule.mem_comap] at hmem
  obtain ⟨_, ⟨u, -, rfl⟩, _, ⟨v, -, rfl⟩, huv⟩ := Submodule.mem_sup.1 hmem
  have h1 := congrArg constantCoeff (congrFun huv b)
  change constantCoeff (Matrix.toLin' C.d u b + Matrix.toLin' C.D v b) =
    constantCoeff ((Pi.single b 1 : C.ι → MvPolynomial σ k) b) at h1
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hd', hD'] at h1

omit [Nontrivial k] in
/-- The tensor product of a single complex is that complex. -/
theorem HasIsolated.tensorList {ι : Type} {w : ι → MvPolynomial σ k}
    {M : ∀ i, FactorizationComplex (weightedHomogeneousSubmodule k fun _ : σ => (2 : ℤ)) δ (w i)}
    {i : ι} {h : ℤ} {e : ZMod 2} {j : ℤ} (H : HasIsolated (M i) h e j) :
    HasIsolated (FactorizationComplex.tensorList w M [i]) h e j := by
  obtain ⟨b, hi, he, hj, hd, hD, hd', hD'⟩ := H
  have h₁ (a c : (M i).ι) :
      (FactorizationComplex.tensorList w M [i]).d (a, ()) (c, ()) = (M i).d a c := by
    change (M i).d a c * (1 : Matrix Unit Unit (MvPolynomial σ k)) () () + (M i).sign a c * 0 = _
    rw [Matrix.one_apply_eq, mul_one, mul_zero, add_zero]
  have h₂ (a c : (M i).ι) :
      (FactorizationComplex.tensorList w M [i]).D (a, ()) (c, ()) = (M i).D a c := by
    change (M i).D a c * (1 : Matrix Unit Unit (MvPolynomial σ k)) () () + (M i).hsign a c * 0 = _
    rw [Matrix.one_apply_eq, mul_one, mul_zero, add_zero]
  exact ⟨(b, ()), (add_zero _).trans hi, (add_zero _).trans he, (add_zero _).trans hj,
    fun a => (h₁ a.1 b).trans (hd a.1), fun a => (h₂ a.1 b).trans (hD a.1),
    fun a => (congrArg _ (h₁ b a.1)).trans (hd' a.1),
    fun a => (congrArg _ (h₂ b a.1)).trans (hD' a.1)⟩

omit [Nontrivial k] in
/-- A homogeneous polynomial of a degree other than `0` has no constant coefficient. -/
theorem constantCoeff_eq_zero {m : ℤ} (hm : m ≠ 0) {p : MvPolynomial σ k}
    (hp : p ∈ weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)) m) : constantCoeff p = 0 := by
  by_contra h
  exact hm ((hp (d := 0) h).symm.trans (map_zero _))

end Homology

section Kink

variable (k : Type u) [Field k] (n : ℕ)

/-- The homology of the unknot drawn with one negative crossing is not zero: like that of the
circle it has a class of the degrees `0` and `1 - n`. -/
theorem hasHomology_kink (hn : 2 ≤ n) (E : (kink false).CrossingData k n) :
    HasHomology ((kink false).krComplex k n E) 0 0 (1 - n) := by
  have hl : (Finset.univ : Finset ((kink false).C ⊕ (kink false).A ⊕ (kink false).O)).toList =
      [.inl ()] := by
    rw [show (Finset.univ : Finset ((kink false).C ⊕ (kink false).A ⊕ (kink false).O)) =
      {.inl ()} from rfl, Finset.toList_singleton]
  unfold MarkedDiagram.krComplex
  rw [hl]
  generalize hM : (fun p => _ : ∀ p, FactorizationComplex ((kink false).grading k) (n + 1)
    ((kink false).piecePotential k n p)) = M
  refine HasIsolated.hasHomology (HasIsolated.tensorList (σ := Fin 2) (M := M) (i := .inl ()) ?_)
  rw [← hM]
  change HasIsolated (FactorizationComplex.ofMap (-1) (E.χ₁ ())) 0 0 (1 - n)
  have hdeg : (FactorizationComplex.ofMap (-1) (E.χ₁ ())).deg (.inr (.inl 1)) = 1 - n := by
    change (2 - 2 * n : ℤ) + (n - 1) = 1 - n
    ring
  refine ⟨.inr (.inl 1), rfl, rfl, hdeg, ?_, ?_, fun a => constantCoeff_eq_zero ?_
    (GradedFactorization.d_mem _ _ a), ?_⟩
  · rintro (a | a | a)
    · rfl
    · rfl
    · change (KhovanovRozansky.resolutionZeroMatrices n (X 0 : MvPolynomial (Fin 2) k) (X 1) (X 1)
        (X 0)).1 a 1 = 0
      fin_cases a <;> simp [KhovanovRozansky.resolutionZeroMatrices]
  · rintro (a | a) <;> rfl
  · rw [hdeg]
    rcases a with (a | a) | (a | a) <;> fin_cases a
    · change (-1 + n : ℤ) - (1 - n) + (n + 1) ≠ 0
      omega
    · change (3 - 2 * n + n : ℤ) - (1 - n) + (n + 1) ≠ 0
      omega
    · change (-n + n : ℤ) - (1 - n) + (n + 1) ≠ 0
      omega
    · change (2 - n + n : ℤ) - (1 - n) + (n + 1) ≠ 0
      omega
    · change (0 + (n - 1) : ℤ) - (1 - n) + (n + 1) ≠ 0
      omega
    · change (2 - 2 * n + (n - 1) : ℤ) - (1 - n) + (n + 1) ≠ 0
      omega
    · change (1 - n + (n - 1) : ℤ) - (1 - n) + (n + 1) ≠ 0
      omega
    · change (1 - n + (n - 1) : ℤ) - (1 - n) + (n + 1) ≠ 0
      omega
  · rintro (a | a)
    · refine constantCoeff_eq_zero ?_ (FactorizationComplex.D_mem _ _ _)
      rw [hdeg]
      rcases a with a | a <;> fin_cases a
      · change (-1 + n : ℤ) - (1 - n) ≠ 0
        omega
      · change (3 - 2 * n + n : ℤ) - (1 - n) ≠ 0
        omega
      · change (-n + n : ℤ) - (1 - n) ≠ 0
        omega
      · change (2 - n + n : ℤ) - (1 - n) ≠ 0
        omega
    · exact map_zero _

/-- The homology of the unknot drawn with one negative crossing is not zero. -/
theorem nontrivial_krHomology_kink [CharZero k] [NeZero n] (hn : 2 ≤ n)
    (E : (kink false).CrossingData k n) : Nontrivial ((kink false).krHomology k n E 0 (1 - n)) :=
  have : Nontrivial (((kink false).krComplex k n E).homologyPiece 0 0 (1 - n)) :=
    hasHomology_kink k n hn E
  nontrivial_prod_left

variable [CharZero k] [NeZero n]

/-- The choice of the crossing data is harmless: the homology is the same for all of them. -/
theorem nonempty_krHomology_equiv (D : MarkedDiagram) (E E' : D.CrossingData k n) (i j : ℤ) :
    Nonempty (D.krHomology k n E i j ≃ₗ[k] D.krHomology k n E' i j) :=
  ComplementaryLemmas.MarkedDiagram.nonempty_krHomology_equiv D k n E E' i j

/-- The unknot drawn with one crossing, of either sign, has the polynomial of a circle. -/
theorem krPolynomial_kink (positive : Bool) (E : (kink positive).CrossingData k n) :
    (kink positive).krPolynomial k n E =
      ∑ a ∈ Finset.range n, AddMonoidAlgebra.single (0, 2 * (a : ℤ) + 1 - n) 1 :=
  ComplementaryLemmas.MarkedDiagram.krPolynomial_curl (kink positive) n (c := ()) (x := (0 : Fin 2))
    (y := (1 : Fin 2)) rfl rfl rfl rfl zero_ne_one E (fun _ => rfl)
    (show ∀ z : Fin 2, z = 0 ∨ z = 1 by decide)

end Kink

end ComplementaryLemmas.CrossingDataSanity
