import Canon.Hecke.LimitTrace.Sanity
import Canon.Lemmas.Hecke.Hook211
import Canon.Lemmas.Hecke.ThreeStrands
import Canon.Skein.Hecke.MarkovTrace
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

open Finset YoungDiagram

namespace HeckeAlgebra

variable {k : Type*} [Field k] (x : kˣ) (N : ℕ)

/-- The homomorphism `B_n → kˣ`, `σ_i ↦ c`. -/
noncomputable def braidChar (c : kˣ) (n : ℕ) : BraidGroup n →* kˣ :=
  PresentedGroup.toGroup (f := fun _ => c) (by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
      map_list_prod, List.map_map, Function.comp_def, FreeGroup.lift_apply_of, List.map_const',
      List.prod_replicate, CoxeterSystem.braidWord, CoxeterSystem.length_alternatingWord]
    rw [CoxeterMatrix.symmetric, mul_inv_cancel])

theorem braidChar_sigma (c : kˣ) {n : ℕ} (i : Fin (n - 1)) :
    braidChar c n (BraidGroup.sigma i) = c :=
  PresentedGroup.toGroup.of _

variable (c : kˣ)
  (hc : (x : k) * c - (x : k)⁻¹ * (c : k)⁻¹ = (x : k) ^ N - ((x : k) ^ N)⁻¹)

/-- The character `σ_i ↦ c` of `H_n`. -/
noncomputable def charAt (n : ℕ) : SlNParam x N n →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨MonoidAlgebra.lift k k (BraidGroup n)
    ((Units.coeHom k).comp (braidChar c n)), by
      rintro _ _ ⟨i⟩
      simpa [MonoidAlgebra.lift_of, braidChar_sigma] using hc⟩

theorem charAt_generator (n : ℕ) (i : Fin (n - 1)) :
    charAt x N c hc n (generator x N n i) = c := by
  show charAt x N c hc n (RingQuot.mkAlgHom k _ (MonoidAlgebra.single (BraidGroup.sigma i) 1)) = c
  refine (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans ?_
  simp [MonoidAlgebra.lift_single, braidChar_sigma]

/-- The zero algebra carries no normalised trace. Catches a trace without `Tr(1) = 1`.
Catalogue: qt-def-inductive-limit-of-a-tower-of-algebras. -/
theorem normalizedTrace_punit_isEmpty : IsEmpty (NormalizedTrace ℚ PUnit) :=
  ⟨fun T => one_ne_zero (T.map_one'.symm.trans T.toLinearMap.map_zero : (1 : ℚ) = 0)⟩

/-- The `(0,0)` entry is not a trace on `M₂(ℚ)`. Catches a trace without `Tr(ab) = Tr(ba)`.
Catalogue: qt-def-inductive-limit-of-a-tower-of-algebras. -/
theorem not_normalizedTrace_entry :
    ¬ ∃ T : NormalizedTrace ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      ∀ a, T.toLinearMap a = a 0 0 := by
  rintro ⟨T, hT⟩
  have h := T.map_mul_comm' (Matrix.single 0 1 1) (Matrix.single 1 0 1)
  change T.toLinearMap _ = T.toLinearMap _ at h
  rw [hT, hT] at h
  simp [Matrix.mul_apply, Matrix.single_apply] at h

end HeckeAlgebra

section GNS

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- For a character `χ`, the GNS null space is `ker χ`.
Catalogue: qt-con-gelfand-naimark-segal-construction. -/
theorem mem_gnsIdeal_algHom (χ : A →ₐ[k] k) (a : A) :
    a ∈ gnsIdeal χ.toLinearMap ↔ χ a = 0 := by
  show (∀ c, χ (c * a) = 0) ↔ _
  exact ⟨fun h => by simpa using h 1, fun h c => by simp [h]⟩

/-- For the `(0,0)` entry on `M₂(ℚ)`, `E_{01}` is in the (left) null space. Catches the right
kernel `{a | T(ac) = 0}`. Catalogue: qt-con-gelfand-naimark-segal-construction. -/
theorem single_mem_gnsIdeal_entry :
    Matrix.single 0 1 (1 : ℚ) ∈
      gnsIdeal (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2)) :=
  fun c => by simp [Matrix.mul_apply]

/-- `E_{10}` is not in the null space of the `(0,0)` entry although `(E_{10})_{00} = 0`. Catches
the kernel `{a | T(a) = 0}` in place of `N_T`.
Catalogue: qt-con-gelfand-naimark-segal-construction. -/
theorem single_not_mem_gnsIdeal_entry :
    Matrix.single 1 0 (1 : ℚ) ∉
      gnsIdeal (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2)) :=
  fun h => by
    have := h (Matrix.single 0 1 1)
    simp at this

/-- The form vanishes on the null space in its first slot. Catches `(a, b) = T(a b*)`.
Catalogue: qt-con-gelfand-naimark-segal-construction. -/
theorem gnsForm_eq_zero_of_mem (T : A →ₗ[k] k) (s : A ≃+* Aᵐᵒᵖ) {a : A}
    (ha : a ∈ gnsIdeal T) (b : A) : gnsForm T s a b = 0 :=
  ha _

end GNS

namespace YoungDiagram

theorem rowLen_bot' (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  Nat.eq_zero_of_not_pos fun h => notMem_bot _ (mem_iff_lt_rowLen.2 h)

theorem colLen_bot' (j : ℕ) : (⊥ : YoungDiagram).colLen j = 0 :=
  Nat.eq_zero_of_not_pos fun h => notMem_bot _ (mem_iff_lt_colLen.2 h)

/-- The row `(1)`. -/
def row1 : YoungDiagram := ofRowLens [1] (by decide)

/-- The row `(2)`. -/
def row2 : YoungDiagram := ofRowLens [2] (by decide)

/-- The row `(3)`. -/
def row3 : YoungDiagram := ofRowLens [3] (by decide)

/-- The column `(1,1)`. -/
def col2 : YoungDiagram := ofRowLens [1, 1] (by decide)

theorem row1_cells : row1.cells = {(0, 0)} := by decide

theorem row2_cells : row2.cells = {(0, 0), (0, 1)} := by decide

theorem col2_cells : col2.cells = {(0, 0), (1, 0)} := by decide

theorem row_rowLen (m : ℕ) (h : [m].SortedGE) : (ofRowLens [m] h).rowLen 0 = m :=
  rowLen_ofRowLens (w := [m]) ⟨0, by simp⟩

theorem row_colLen (m : ℕ) (hm : 0 < m) (h : [m].SortedGE) : (ofRowLens [m] h).colLen 0 = 1 := by
  rw [← length_rowLens, rowLens_ofRowLens_eq_self (by simpa using hm)]; rfl

theorem col2_colLen : col2.colLen 0 = 2 := by
  rw [← length_rowLens, col2, rowLens_ofRowLens_eq_self (by simp)]; rfl

theorem col2_rowLen (i : ℕ) (hi : i < 2) : col2.rowLen i = 1 := by
  interval_cases i
  · exact rowLen_ofRowLens (w := [1, 1]) ⟨0, by simp⟩
  · exact rowLen_ofRowLens (w := [1, 1]) ⟨1, by simp⟩

theorem colLen_le_one {μ : YoungDiagram} (h : (1, 0) ∉ μ.cells) : μ.colLen 0 ≤ 1 :=
  not_lt.1 fun h' => h ((mem_cells _).2 (mem_iff_lt_colLen.2 h'))

/-- `∅ ∈ Γ_{N,K}` for `N ≥ 1`.
Catalogue: qt-def-admissible-set-of-young-diagrams-n-k. -/
theorem bot_mem_admissible (N K : ℕ) (hN : 1 ≤ N) : ⊥ ∈ admissible N K :=
  ⟨by rw [rowLen_bot']; omega, by rw [colLen_bot']; omega⟩

/-- `(1,1)` (two rows) is not in `Γ_{2,K}`. Catches `≤ N` rows in place of `≤ N − 1`.
Catalogue: qt-def-admissible-set-of-young-diagrams-n-k. -/
theorem col2_not_mem_admissible (K : ℕ) : col2 ∉ admissible 2 K := fun h => by
  have := h.2; rw [col2_colLen] at this; omega

/-- `(3) ∈ Γ_{2,K}` iff `3 ≤ K`. Catches a strict bound `λ_1 < K`.
Catalogue: qt-def-admissible-set-of-young-diagrams-n-k. -/
theorem row3_mem_admissible_iff (K : ℕ) : row3 ∈ admissible 2 K ↔ 3 ≤ K := by
  simp only [admissible, Set.mem_ofPred_eq, row3, row_rowLen 3,
    row_colLen 3 (by omega)]
  omega

/-- The second description of `Γ_{N,K}`: at most `N − 1` rows and no row longer than `K`, that is,
every cell `(i, j)` has `i + 1 < N` and `j < K`.
Catalogue: qt-def-admissible-set-of-young-diagrams-n-k. -/
theorem mem_admissible_iff_forall_mem_cells (N K : ℕ) (hN : 1 ≤ N) (μ : YoungDiagram) :
    μ ∈ admissible N K ↔ ∀ c ∈ μ.cells, c.1 + 1 < N ∧ c.2 < K := by
  constructor
  · rintro ⟨hK, hN'⟩ ⟨i, j⟩ hc
    have hc' : (i, j) ∈ μ := (mem_cells _).1 hc
    have h1 : i < μ.colLen j := mem_iff_lt_colLen.1 hc'
    have h2 : j < μ.rowLen i := mem_iff_lt_rowLen.1 hc'
    have h3 : μ.colLen j ≤ μ.colLen 0 := μ.colLen_anti 0 j (Nat.zero_le j)
    have h4 : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le i)
    exact ⟨by omega, by omega⟩
  · intro h
    refine ⟨not_lt.1 fun hlt => ?_, not_le.1 fun hle => ?_⟩
    · have := (h (0, K) ((mem_cells _).2 (mem_iff_lt_rowLen.2 hlt))).2
      exact lt_irrefl _ this
    · have hmem : (N - 1, 0) ∈ μ := mem_iff_lt_colLen.2 (by omega)
      have := (h (N - 1, 0) ((mem_cells _).2 hmem)).1
      simp only at this
      omega

/-- `(1,1) ∈ Λ^{(2, 0+2)}`: two rows are allowed for `N = 2` and `μ_1 − μ_2 = 0`. Catches
`< N` rows and `μ_1 − μ_{N+1}` in place of `μ_1 − μ_N`.
Catalogue: qt-def-wenzl-s-hecke-algebra-representation-on-generalized-young-ta. -/
theorem col2_mem_wenzlAdmissible : col2 ∈ wenzlAdmissible 2 0 :=
  ⟨col2_colLen.le, by rw [col2_rowLen 0 (by omega), col2_rowLen 1 (by omega)]⟩

/-- `(1) ∉ Λ^{(2, 0+2)}`: `μ_1 − μ_2 = 1 > 0`. Catches a missing level bound.
Catalogue: qt-def-wenzl-s-hecke-algebra-representation-on-generalized-young-ta. -/
theorem row1_not_mem_wenzlAdmissible : row1 ∉ wenzlAdmissible 2 0 := fun h => by
  have h1 : row1.rowLen 1 = 0 := Nat.eq_zero_of_not_pos fun h' => by
    have := (mem_cells _).2 (mem_iff_lt_rowLen.2 h'); rw [row1_cells] at this; simp at this
  have := h.2; rw [row1, row_rowLen 1] at this
  rw [← row1, h1] at this; omega

/-- Degenerate: `T_0(∅)` has exactly one element, the empty path.
Catalogue: qt-def-wenzl-s-hecke-algebra-representation-on-generalized-young-ta. -/
theorem wenzlTableau_bot (N K : ℕ) :
    Nonempty (WenzlTableau N K ⊥ 0) ∧ Subsingleton (WenzlTableau N K ⊥ 0) :=
  ⟨⟨⟨fun _ => ⊥, rfl, rfl, fun j => j.elim0, fun _ =>
      ⟨by rw [colLen_bot']; omega, by rw [rowLen_bot', rowLen_bot']; omega⟩⟩⟩,
    ⟨fun s t => Subtype.ext (funext fun j => by
      rw [Fin.fin_one_eq_zero j, s.2.1, t.2.1])⟩⟩

/-- For `N = 1` there is no tableau of shape `(1,1)`. Catches tableaux whose steps are not
required to lie in `Λ^{(N,K+N)}`.
Catalogue: qt-def-wenzl-s-hecke-algebra-representation-on-generalized-young-ta. -/
theorem wenzlTableau_col2_isEmpty (K n : ℕ) : IsEmpty (WenzlTableau 1 K col2 n) :=
  ⟨fun t => by
    have h := t.2.2.2.2 (Fin.last n)
    rw [t.2.2.1] at h
    have := h.1; rw [col2_colLen] at this; omega⟩

/-- The tableau `∅ ⊂ (1) ⊂ (2)` in `T_2((2))` for `N = 1`, `K = 2`. -/
def rowTableau : WenzlTableau 1 2 row2 2 :=
  ⟨![⊥, row1, row2], rfl, rfl, fun j => by
    fin_cases j
    · refine ⟨bot_le, ?_⟩; simp [row1_cells]
    · refine ⟨fun c hc => ?_, ?_⟩
      · rw [← mem_cells] at hc ⊢; simp [row1_cells] at hc; simp [row2_cells, hc]
      · simp [row1_cells, row2_cells], fun j => by
    fin_cases j <;> refine ⟨colLen_le_one ?_, Nat.le_add_right _ _⟩ <;>
      simp [row1_cells, row2_cells]⟩

/-- The box added at step 2 of `∅ ⊂ (1) ⊂ (2)` has content `column − row = 1`. Catches the
content `row − column`.
Catalogue: qt-def-wenzl-s-hecke-algebra-representation-on-generalized-young-ta. -/
theorem rowTableau_content : rowTableau.content 1 = 1 := by
  simp [WenzlTableau.content, rowTableau, row1_cells, row2_cells]

/-- The hook `(2,1)`. -/
def hook21 : YoungDiagram := ofRowLens [2, 1] (by decide)

theorem hook21_cells : hook21.cells = {(0, 0), (0, 1), (1, 0)} := by decide

theorem le_hook21_mem_wenzlAdmissible {K : ℕ} (hK : 2 ≤ K) {μ : YoungDiagram} (h : μ ≤ hook21) :
    μ ∈ wenzlAdmissible 2 K := by
  refine ⟨not_lt.1 fun h' => ?_, le_add_left ((not_lt.1 fun h' => ?_ : _ ≤ 2).trans hK)⟩
  · have := h (mem_iff_lt_colLen.2 h'); rw [← mem_cells, hook21_cells] at this; simp at this
  · have := h (mem_iff_lt_rowLen.2 h'); rw [← mem_cells, hook21_cells] at this; simp at this

theorem row1_le_hook21 : row1 ≤ hook21 := fun c hc => by
  rw [← mem_cells, row1_cells] at hc; rw [← mem_cells, hook21_cells]; simp_all

theorem row2_le_hook21 : row2 ≤ hook21 := fun c hc => by
  rw [← mem_cells, row2_cells] at hc; rw [← mem_cells, hook21_cells]; aesop

theorem col2_le_hook21 : col2 ≤ hook21 := fun c hc => by
  rw [← mem_cells, col2_cells] at hc; rw [← mem_cells, hook21_cells]; aesop

/-- The tableau `∅ ⊂ (1) ⊂ (2) ⊂ (2,1)` in `T_3((2,1))` for `N = 2`, `K ≥ 2`. -/
def hookTableauRow {K : ℕ} (hK : 2 ≤ K) : WenzlTableau 2 K hook21 3 :=
  ⟨![⊥, row1, row2, hook21], rfl, rfl, fun j => by
    fin_cases j
    · exact ⟨bot_le, by simp [row1_cells]⟩
    · refine ⟨fun c hc => ?_, by simp [row1_cells, row2_cells]⟩
      rw [← mem_cells] at hc ⊢; simp [row1_cells] at hc; simp [row2_cells, hc]
    · exact ⟨row2_le_hook21, by simp [row2_cells, hook21_cells]⟩, fun j => by
    fin_cases j
    · exact le_hook21_mem_wenzlAdmissible hK bot_le
    · exact le_hook21_mem_wenzlAdmissible hK row1_le_hook21
    · exact le_hook21_mem_wenzlAdmissible hK row2_le_hook21
    · exact le_hook21_mem_wenzlAdmissible hK le_rfl⟩

/-- The tableau `∅ ⊂ (1) ⊂ (1,1) ⊂ (2,1)` in `T_3((2,1))` for `N = 2`, `K ≥ 2`. -/
def hookTableauCol {K : ℕ} (hK : 2 ≤ K) : WenzlTableau 2 K hook21 3 :=
  ⟨![⊥, row1, col2, hook21], rfl, rfl, fun j => by
    fin_cases j
    · exact ⟨bot_le, by simp [row1_cells]⟩
    · refine ⟨fun c hc => ?_, by simp [row1_cells, col2_cells]⟩
      rw [← mem_cells] at hc ⊢; simp [row1_cells] at hc; simp [col2_cells, hc]
    · exact ⟨col2_le_hook21, by simp [col2_cells, hook21_cells]⟩, fun j => by
    fin_cases j
    · exact le_hook21_mem_wenzlAdmissible hK bot_le
    · exact le_hook21_mem_wenzlAdmissible hK row1_le_hook21
    · exact le_hook21_mem_wenzlAdmissible hK col2_le_hook21
    · exact le_hook21_mem_wenzlAdmissible hK le_rfl⟩

theorem hookTableauRow_ne_col {K : ℕ} (hK : 2 ≤ K) :
    hookTableauRow hK ≠ hookTableauCol hK := fun h => by
  have := congrArg (fun t : WenzlTableau 2 K hook21 3 => (t.1 2).cells) h
  simp only [hookTableauRow, hookTableauCol] at this
  have h2 : ((0, 1) : ℕ × ℕ) ∈ row2.cells := by simp [row2_cells]
  rw [show row2.cells = col2.cells from this, col2_cells] at h2
  simp at h2

/-- A tableau of shape `(2,1)` agreeing with `t` off level 2 is one of the two. -/
theorem hookTableau_eq_or {K : ℕ} (hK : 2 ≤ K) {s t : WenzlTableau 2 K hook21 3}
    (hs : ∀ j : Fin 4, (j : ℕ) ≠ 2 → s.1 j = t.1 j) (ht : t.1 1 = row1) :
    s = hookTableauRow hK ∨ s = hookTableauCol hK := by
  have h1 : s.1 1 = row1 := (hs 1 (by decide)).trans ht
  have hl : row1 ≤ s.1 2 := by
    have := (s.2.2.2.1 1).1; rw [show (1 : Fin 3).castSucc = 1 from rfl, h1] at this
    exact this
  have hu : s.1 2 ≤ hook21 := by
    have := (s.2.2.2.1 2).1; rw [show (2 : Fin 3).succ = Fin.last 3 from rfl, s.2.2.1] at this
    exact this
  have hc : (s.1 2).cells.card = 2 := by
    have := (s.2.2.2.1 1).2; rw [show (1 : Fin 3).castSucc = 1 from rfl, h1, row1_cells] at this
    simpa using this
  have hmem : (s.1 2).cells ∈ (hook21.cells.powerset.filter
      fun c => (0, 0) ∈ c ∧ c.card = 2) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun c h => ?_, ?_, hc⟩
    · exact (mem_cells _).2 (hu ((mem_cells _).1 h))
    · exact (mem_cells _).2 (hl ((mem_cells _).1 (by rw [row1_cells]; simp)))
  rw [hook21_cells, show (({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)).powerset.filter
      fun c => (0, 0) ∈ c ∧ c.card = 2) = {{(0, 0), (0, 1)}, {(0, 0), (1, 0)}} by decide,
    ← row2_cells, ← col2_cells] at hmem
  have key : ∀ μ : YoungDiagram, s.1 2 = μ →
      s.1 = ![⊥, row1, μ, hook21] := fun μ hμ => funext fun j => by
    fin_cases j
    · exact s.2.1
    · exact h1
    · exact hμ
    · exact s.2.2.1
  rcases Finset.mem_insert.1 hmem with h | h
  · exact Or.inl (Subtype.ext (key _ (YoungDiagram.ext h)))
  · exact Or.inr (Subtype.ext (key _ (YoungDiagram.ext (Finset.mem_singleton.1 h))))

end YoungDiagram

namespace HeckeAlgebra

open YoungDiagram in
/-- Wenzl (2.9): `e_1` acts on `w_t`, `t = ∅ ⊂ (1) ⊂ (2)`, with diagonal coefficient
`[d−1]/([2][d]) = 0` (`d = 1`; `e_i` vanishes on rows). Catches the content difference taken in
the wrong order (`d = −1` gives `1`).
Catalogue: qt-def-wenzl-s-hecke-algebra-representation-on-generalized-young-ta. -/
theorem wenzlGenerator_rowTableau :
    wenzlGenerator 1 2 row2 2 0 (Finsupp.single rowTableau 1) rowTableau = 0 := by
  have key : ∀ j : Fin 2, rowTableau.content j = ((j : ℕ) : ℤ) := fun j => by
    fin_cases j <;> simp [WenzlTableau.content, rowTableau, row1_cells, row2_cells]
  simp only [wenzlGenerator, Finsupp.linearCombination_single, one_smul, key]
  generalize andersenUenoParameter 1 2 = x
  split_ifs <;> simp

open YoungDiagram in
/-- Wenzl (2.9) on the two-dimensional block of `(2,1)`, `n = 3`, `i = 1`: the two tableaux
`∅ ⊂ (1) ⊂ (2) ⊂ (2,1)` (`d = −2`) and `∅ ⊂ (1) ⊂ (1,1) ⊂ (2,1)` (`d = 2`) have the same
off-diagonal entry `√([d−1][d+1])/([2][|d|])`. Catches the denominator `[2][d]`, which is odd in
`d` and gives `−c` and `+c`, so `e` is not a self-adjoint projection.
Catalogue: qt-def-wenzl-s-hecke-algebra-representation-on-generalized-young-ta. -/
theorem wenzlGenerator_hook21_offDiag {K : ℕ} (hK : 2 ≤ K) :
    let e s t := wenzlGenerator 2 K hook21 3 1 (Finsupp.single s 1) t
    e (hookTableauRow hK) (hookTableauCol hK) = e (hookTableauCol hK) (hookTableauRow hK) ∧
      e (hookTableauRow hK) (hookTableauCol hK) ^ 2 =
        e (hookTableauRow hK) (hookTableauRow hK) * e (hookTableauCol hK) (hookTableauCol hK) := by
  have hrc : ∀ j : Fin 4, (j : ℕ) ≠ 2 → (hookTableauRow hK).1 j = (hookTableauCol hK).1 j :=
    fun j hj => by fin_cases j <;> first | rfl | exact (hj rfl).elim
  have cr1 : (hookTableauRow hK).content 1 = 1 := by
    simp [WenzlTableau.content, hookTableauRow, row1_cells, row2_cells]
  have cr2 : (hookTableauRow hK).content 2 = -1 := by
    simp [WenzlTableau.content, hookTableauRow, row2_cells, hook21_cells]; decide
  have cc1 : (hookTableauCol hK).content 1 = -1 := by
    simp [WenzlTableau.content, hookTableauCol, row1_cells, col2_cells]
  have cc2 : (hookTableauCol hK).content 2 = 1 := by
    simp [WenzlTableau.content, hookTableauCol, col2_cells, hook21_cells]; decide
  have hne := hookTableauRow_ne_col hK
  simp only [wenzlGenerator, Finsupp.linearCombination_single, one_smul]
  generalize andersenUenoParameter 2 K = x
  rw [dif_pos ⟨hookTableauCol hK, hne.symm, fun j hj => (hrc j hj).symm⟩,
    dif_pos ⟨hookTableauRow hK, hne, hrc⟩]
  generalize_proofs _ _ _ _ h1 h2
  rw [(hookTableau_eq_or hK (fun j hj => h1.choose_spec.2 j hj) rfl).resolve_left
      h1.choose_spec.1,
    (hookTableau_eq_or hK (fun j hj => h2.choose_spec.2 j hj) rfl).resolve_right
      h2.choose_spec.1]
  simp only [show ∀ h, (⟨((1 : Fin 2) : ℕ) + 1, h⟩ : Fin 3) = 2 from fun _ => rfl,
    show ∀ h, (⟨((1 : Fin 2) : ℕ), h⟩ : Fin 3) = 1 from fun _ => rfl, cr1, cr2, cc1, cc2,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm, smul_eq_mul, mul_one]
  norm_num
  refine ⟨by congr 2; ring, ?_⟩
  rw [div_pow, one_div, Complex.cpow_ofNat_inv_pow, ← neg_sub ((x : ℂ) ^ 4)]
  generalize (x : ℂ) ^ 4 - ((x : ℂ) ^ 4)⁻¹ = b
  ring

open YoungDiagram

variable {k : Type*} [Field k] (x : kˣ) (N : ℕ)

/-- Degenerate: `y_∅ = 1`. Catches a hook number or normalisation that is not `1` on `∅`.
Catalogue: qt-con-young-symmetrizer-hecke-algebra-idempotent. -/
theorem youngIdempotent_bot : youngIdempotent x N ⊥ = 1 := by
  have hs : ∀ π : Equiv.Perm (Fin (⊥ : YoungDiagram).cells.card), π = 1 :=
    fun π => Equiv.ext fun a => absurd a.2 (by simp)
  have : Subsingleton (Equiv.Perm (Fin (⊥ : YoungDiagram).cells.card)) :=
    ⟨fun a b => (hs a).trans (hs b).symm⟩
  simp only [youngIdempotent, youngQuasiIdempotent, youngRowSymmetrizer,
    youngColumnAntisymmetrizer, hookNumber, Finset.sum_filter, hs (columnReading ⊥),
    Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin (⊥ : YoungDiagram).cells.card)),
    permLength_one, permBraid_one]
  simp only [cells_bot, Finset.prod_empty, inv_one, rowLen_bot', colLen_bot',
    Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, neg_zero, zpow_zero,
    Units.val_one, pow_zero, one_smul, mul_one, Ring.inverse_one, Equiv.Perm.coe_one, id_eq,
    implies_true, if_true]

theorem readingCell_mem (μ : YoungDiagram) (a : Fin μ.cells.card) :
    readingCell μ a ∈ μ.cells := by
  obtain ⟨c, hc, he⟩ :=
    Finset.mem_map.1 ((μ.cells.map toLex.toEmbedding).orderIsoOfFin (card_map _) a).2
  rw [readingCell, ← he]
  simpa using hc

theorem readingCell_injective (μ : YoungDiagram) : Function.Injective (readingCell μ) :=
  fun a b h => ((μ.cells.map toLex.toEmbedding).orderIsoOfFin (card_map _)).injective
    (Subtype.ext (by simpa [readingCell] using congrArg toLex h))

theorem readingCell_le (μ : YoungDiagram) {a b : Fin μ.cells.card} (hab : a ≤ b) :
    toLex (readingCell μ a) ≤ toLex (readingCell μ b) := by
  simpa [readingCell] using
    ((μ.cells.map toLex.toEmbedding).orderIsoOfFin (card_map _)).monotone hab

theorem row2_rowLen : row2.rowLen 0 = 2 := row_rowLen 2 _

theorem row2_colLen : row2.colLen 0 = 1 := row_colLen 2 (by omega) _

theorem row2_colLen_one : row2.colLen 1 = 1 :=
  le_antisymm
    (not_lt.1 fun h => by
      have := (mem_cells _).2 (mem_iff_lt_colLen.2 h); rw [row2_cells] at this; simp at this)
    (mem_iff_lt_colLen.1 (by rw [← mem_cells, row2_cells]; simp))

/-- The quantum hook number of `(2)` is `[2][1] = [2]`. Catches hook lengths off by one.
Catalogue: qt-con-young-symmetrizer-hecke-algebra-idempotent. -/
theorem hookNumber_row2 : hookNumber x N row2 = quantumInt x N 2 := by
  rw [hookNumber, row2_cells, prod_insert (by simp), prod_singleton, row2_colLen_one]
  simp [row2_rowLen, row2_colLen, quantumInt]

/-- For a single row of two boxes, `y_{(2)} = f_2`, the normalised `q`-symmetriser.
Catches a wrong power of `x` in `F_μ` and a missing `[hl(μ)]⁻¹`.
Catalogue: qt-con-young-symmetrizer-hecke-algebra-idempotent. -/
theorem youngIdempotent_row2 (h2 : quantumInt x N 2 ≠ 0) :
    youngIdempotent x N row2 = jonesWenzlSym x N row2.cells.card := by
  have hcard : row2.cells.card = 2 := by rw [row2_cells]; rfl
  have hrow : ∀ a, (readingCell row2 a).1 = 0 := fun a => by
    have := readingCell_mem row2 a; rw [row2_cells] at this
    simp at this; rcases this with h | h <;> simp [h]
  have hσ : columnReading row2 = 1 := Tuple.sort_eq_refl_iff_monotone.2 fun a b hab => by
    have h := readingCell_le row2 hab
    simp only [Prod.Lex.toLex_le_toLex, Prod.fst_swap, Prod.snd_swap, hrow] at h ⊢
    omega
  have hG : youngColumnAntisymmetrizer x N row2 = 1 := by
    rw [youngColumnAntisymmetrizer, hσ, permBraid_one, Finset.sum_filter,
      Finset.sum_eq_single (1 : Equiv.Perm (Fin row2.cells.card))]
    · simp [permLength_one, permBraid_one, row2_rowLen, row2_colLen, row2_colLen_one,
        Finset.sum_range_succ]
    · intro π _ hπ
      rw [if_neg]
      exact fun hP => hπ (Equiv.ext fun c =>
        readingCell_injective _ (Prod.ext (by rw [hrow, hrow]) (hP c)))
    · simp
  have hc2 : row2.cells.card.choose 2 = 1 := by rw [hcard]; rfl
  have hqf : quantumFactorial x N row2.cells.card = quantumInt x N 2 := by
    rw [hcard]; simp [quantumFactorial, Finset.prod_range_succ, quantumInt]
  rw [youngIdempotent, youngQuasiIdempotent, hG, mul_one, hookNumber_row2,
    youngRowSymmetrizer, jonesWenzlSym, Finset.sum_filter, hc2, hqf, Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [if_pos (fun a => by rw [hrow, hrow]), smul_smul, smul_smul]
  simp only [row2_rowLen, row2_colLen, Finset.sum_range_one]
  congr 1
  field_simp
  simp

/-- For a single column of two boxes, `y_{(1,1)} = g_2`, the normalised
`q`-antisymmetriser (`F = 1`, `σ = 1`, `G = x^N (1 − x^{1−N} σ_1)`, `[hl] = [2]`). The first
test of `G_μ`: catches a wrong sign or power of `x` in the column coefficient
`(−x^{1−N})^{ℓ(π)}`, a wrong normalisation `x^{N Σ C(μ^∨_j,2)}` and a column filter
that is not column-preserving.
Catalogue: qt-con-young-symmetrizer-hecke-algebra-idempotent. -/
theorem youngIdempotent_col2 (h2 : quantumInt x N 2 ≠ 0) :
    youngIdempotent x N col2 = jonesWenzl x N col2.cells.card := by
  have hcard : col2.cells.card = 2 := by rw [col2_cells]; rfl
  have hcol : ∀ a, (readingCell col2 a).2 = 0 := fun a => by
    have := readingCell_mem col2 a; rw [col2_cells] at this
    simp at this; rcases this with h | h <;> simp [h]
  have hσ : columnReading col2 = 1 := Tuple.sort_eq_refl_iff_monotone.2 fun a b hab => by
    have h := readingCell_le col2 hab
    simp only [Prod.Lex.toLex_le_toLex, Prod.fst_swap, Prod.snd_swap, hcol,
      true_and] at h ⊢
    omega
  have hF : youngRowSymmetrizer x N col2 = 1 := by
    rw [youngRowSymmetrizer, Finset.sum_filter,
      Finset.sum_eq_single (1 : Equiv.Perm (Fin col2.cells.card))]
    · simp [permLength_one, permBraid_one, col2_colLen, col2_rowLen 0 (by omega),
        col2_rowLen 1 (by omega), Finset.sum_range_succ]
    · intro π _ hπ
      rw [if_neg]
      exact fun hP => hπ (Equiv.ext fun c =>
        readingCell_injective _ (Prod.ext (hP c) (by rw [hcol, hcol])))
    · simp
  have hG : youngColumnAntisymmetrizer x N col2 = (x : k) ^ N •
      ∑ π : Equiv.Perm (Fin col2.cells.card),
        (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) ^ permLength π • permBraid x N _ π := by
    rw [youngColumnAntisymmetrizer, hσ, permBraid_one, Ring.inverse_one, one_mul, mul_one,
      Finset.filter_true_of_mem fun π _ c => by rw [hcol, hcol]]
    simp [col2_colLen, col2_rowLen 0 (by omega)]
  have hhook : hookNumber x N col2 = quantumInt x N 2 := by
    rw [hookNumber, col2_cells, prod_insert (by simp), prod_singleton]
    simp [col2_rowLen 0 (by omega), col2_rowLen 1 (by omega), col2_colLen, quantumInt]
  have hc2 : col2.cells.card.choose 2 = 1 := by rw [hcard]; rfl
  have hqf : quantumFactorial x N col2.cells.card = quantumInt x N 2 := by
    rw [hcard]; simp [quantumFactorial, Finset.prod_range_succ, quantumInt]
  rw [youngIdempotent, youngQuasiIdempotent, hF, one_mul, hG, hhook, smul_smul, jonesWenzl,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [smul_smul, jonesWenzlCoeff, hc2, hqf, mul_one]
  congr 1
  field_simp

variable (K : ℕ)

open Classical in
/-- The `w_t` are orthonormal for `wenzlInner`, `⟨w_s, w_t⟩ = δ_{st}`. Catches a form
that is not the standard Hermitian form in the basis `w_t`, and a basis other than the
indicators of the tableaux.
Catalogue: qt-def-wenzl-s-hecke-algebra-representation-on-generalized-young-ta. -/
theorem wenzlInner_wenzlBasis (μ : YoungDiagram) (n : ℕ) (s t : WenzlTableau N K μ n) :
    wenzlInner N K μ n (wenzlBasis N K μ n s) (wenzlBasis N K μ n t) =
      if s = t then 1 else 0 := by
  simp [wenzlInner, wenzlBasis, Finsupp.single_apply, eq_comm]

/-- `p_t` fixes `w_t`. Catches a projection onto a different vector.
Catalogue: qt-con-branching-bratteli-diagram-inclusion-of-hecke-algebra-repres. -/
theorem pathProjection_self {μ : YoungDiagram} {n : ℕ} (t : WenzlTableau N K μ n) :
    pathProjection N K t (Finsupp.single t 1) = Finsupp.single t 1 := by
  simp [pathProjection]

/-- `p_t` kills `w_s` for `s ≠ t`. Catches a projection that is not rank one.
Catalogue: qt-con-branching-bratteli-diagram-inclusion-of-hecke-algebra-repres. -/
theorem pathProjection_ne {μ : YoungDiagram} {n : ℕ} {s t : WenzlTableau N K μ n}
    (h : s ≠ t) :
    pathProjection N K t (Finsupp.single s 1) = 0 := by
  simp [pathProjection, h]

/-- `ι_{μ,ν}^* ι_{μ,ν} = 1` when `ν = μ + □`. Catches a zero or non-injective branching
map and an adjoint that is not a left inverse.
Catalogue: qt-con-branching-bratteli-diagram-inclusion-of-hecke-algebra-repres. -/
theorem wenzlBranchingAdjoint_comp (μ ν : YoungDiagram) (n : ℕ)
    (h : μ ≤ ν ∧ ν.cells.card = μ.cells.card + 1 ∧ ν ∈ wenzlAdmissible N K)
    (v : wenzlSpace N K μ n) :
    wenzlBranchingAdjoint N K μ ν n (wenzlBranching N K μ ν n v) = v := by
  have hinj : Function.Injective (WenzlTableau.extend (N := N) (K := K) (n := n) · h) :=
    fun a b hab => Subtype.ext (by
      simpa [WenzlTableau.extend] using congrArg (Fin.init ∘ Subtype.val) hab)
  rw [wenzlBranching, wenzlBranchingAdjoint, dif_pos h, dif_pos h]
  ext s
  simp [Finsupp.lcomapDomain, Finsupp.comapDomain_apply, Finsupp.mapDomain_apply hinj]

/-- `⟨ι_{μ,ν} v, w⟩ = ⟨v, ι_{μ,ν}^* w⟩` when `ν = μ + □`: `ι^*` is the adjoint of
`ι` for the forms `wenzlInner`. Catches an adjoint other than `w_{t ⊂ ν} ↦ w_t` and a
branching map that does not send `w_t` to `w_{t ⊂ ν}`.
Catalogue: qt-con-branching-bratteli-diagram-inclusion-of-hecke-algebra-repres. -/
theorem wenzlInner_wenzlBranching (μ ν : YoungDiagram) (n : ℕ)
    (h : μ ≤ ν ∧ ν.cells.card = μ.cells.card + 1 ∧ ν ∈ wenzlAdmissible N K)
    (v : wenzlSpace N K μ n) (w : wenzlSpace N K ν (n + 1)) :
    wenzlInner N K ν (n + 1) (wenzlBranching N K μ ν n v) w =
      wenzlInner N K μ n v (wenzlBranchingAdjoint N K μ ν n w) := by
  rw [wenzlBranching, wenzlBranchingAdjoint, dif_pos h, dif_pos h]
  simp only [wenzlInner, LinearMap.mk₂'ₛₗ_apply, Finsupp.lmapDomain_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by rw [star_add, add_mul]]
  rfl

/-- Degenerate: `ι_{μ,μ} = 0`, since `μ` is not `μ` plus a box. Catches a branching map
defined for `μ ≤ ν` without the one-box condition.
Catalogue: qt-con-branching-bratteli-diagram-inclusion-of-hecke-algebra-repres. -/
theorem wenzlBranching_self (μ : YoungDiagram) (n : ℕ) : wenzlBranching N K μ μ n = 0 :=
  dif_neg fun h => by omega

/-- `ι_0` is unital on `V_(1)`: the identity family on the `V_μ`, `n = 0`, goes to the
identity of `V_(1)`. Only `μ = ∅` contributes, and there `ι ι^* = 1`. Catches `ι_n` taken as
`0`, a sum of `ι^* A ι` in the wrong slots, and a sum over the wrong `μ`.
Catalogue: qt-con-branching-bratteli-diagram-inclusion-of-hecke-algebra-repres. -/
theorem wenzlBranchingEnd_id_row1 :
    wenzlBranchingEnd N K 0 (fun _ => LinearMap.id) row1 = LinearMap.id := by
  rw [wenzlBranchingEnd, finsum_eq_single _ ⊥ fun μ hμ => ?_]
  · ext a b
    have h : ⊥ ≤ row1 ∧ row1.cells.card = (⊥ : YoungDiagram).cells.card + 1 ∧
        row1 ∈ wenzlAdmissible N K :=
      ⟨bot_le, by simp [row1_cells], a.2.2.1 ▸ a.2.2.2.2 (Fin.last 1)⟩
    obtain ⟨t0⟩ := (wenzlTableau_bot N K).1
    have hinj : Function.Injective (WenzlTableau.extend (N := N) (K := K) (n := 0) · h) :=
      fun a b hab => Subtype.ext (by
        simpa [WenzlTableau.extend] using congrArg (Fin.init ∘ Subtype.val) hab)
    have ha : a = t0.extend h := Subtype.ext (funext fun j => by
      fin_cases j
      · exact a.2.1.trans t0.2.1.symm
      · exact a.2.2.1.trans (Fin.snoc_last (α := fun _ => YoungDiagram) row1 t0.1).symm)
    subst ha
    rw [wenzlBranching, wenzlBranchingAdjoint, dif_pos h, dif_pos h]
    simp [Finsupp.lcomapDomain, Finsupp.comapDomain_single _ _ _ hinj.injOn]
  · have : IsEmpty (WenzlTableau N K μ 0) := ⟨fun t => hμ (t.2.2.1.symm.trans t.2.1)⟩
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, Subsingleton.elim ((LinearMap.id ∘ₗ
      wenzlBranchingAdjoint N K μ row1 0) v) 0, map_zero, LinearMap.zero_apply]

end HeckeAlgebra

namespace NormalizedTrace

/-- The normalised matrix trace `a ↦ tr(a)/2` on `M₂(ℚ)`: `tr(ab) = tr(ba)` and `tr(1)/2 = 1`.
A trace on a rank-two carrier that is not a character (`tr` is not multiplicative).
Catalogue: qt-def-inductive-limit-of-a-tower-of-algebras. -/
noncomputable def matrixTwo : NormalizedTrace ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  toLinearMap := (1 / 2 : ℚ) • Matrix.traceLinearMap (Fin 2) ℚ ℚ
  map_mul_comm' a b := by
    show (1 / 2 : ℚ) * Matrix.trace (a * b) = (1 / 2 : ℚ) * Matrix.trace (b * a)
    rw [Matrix.trace_mul_comm]
  map_one' := by
    show (1 / 2 : ℚ) * Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℚ) = 1
    rw [Matrix.trace_one, Fintype.card_fin]
    norm_num

theorem matrixTwo_apply (a : Matrix (Fin 2) (Fin 2) ℚ) :
    matrixTwo.toLinearMap a = (1 / 2 : ℚ) * Matrix.trace a := rfl

/-- `matrixTwo` is not multiplicative: `E₀₀ E₁₁ = 0` but `tr(E₀₀)/2 · tr(E₁₁)/2 = 1/4`. -/
theorem matrixTwo_not_mul :
    matrixTwo.toLinearMap (Matrix.single 0 0 (1 : ℚ) * Matrix.single 1 1 1) ≠
      matrixTwo.toLinearMap (Matrix.single 0 0 1) *
        matrixTwo.toLinearMap (Matrix.single 1 1 1) := by
  simp only [matrixTwo_apply]
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]

open HeckeAlgebraB HeckeAlgebraB.Sanity.MarkovTrace HeckeAlgebraB.Sanity.LimitTrace

/-- On the inductive limit `H∞` of the tower of complex Hecke algebras the normalised traces are
the traces of `HeckeAlgebraB.IsLimitTrace`: a linear functional on `H∞` is a trace on `H∞` exactly
when it is the functional of a `NormalizedTrace`. -/
theorem isLimitTrace_iff_exists (q : ℂ) (Tr : HeckeAlgebraB.Limit ℂ (q - 1) q →ₗ[ℂ] ℂ) :
    IsLimitTrace q Tr ↔
      ∃ T : NormalizedTrace ℂ (HeckeAlgebraB.Limit ℂ (q - 1) q), T.toLinearMap = Tr :=
  ⟨fun h => ⟨⟨Tr, h.2, h.1⟩, rfl⟩, fun ⟨T, hT⟩ => hT ▸ ⟨T.map_one', T.map_mul_comm'⟩⟩

/-- A trace on `H∞`: at `q = 16`, which is `x ^ (2 * N)` for `x = 2` and `N = 2`, the sign
representation `g_i ↦ -1` of the limit of the Hecke tower. -/
noncomputable def limitSign : NormalizedTrace ℂ (HeckeAlgebraB.Limit ℂ ((16 : ℂ) - 1) 16) where
  toLinearMap := (limitCharacter ((16 : ℂ) - 1) 16 (-1) (by ring)).toLinearMap
  map_mul_comm' := (isLimitTrace_limitCharacter 16 (-1) (by ring)).2
  map_one' := (isLimitTrace_limitCharacter 16 (-1) (by ring)).1

/-- `limitSign` takes the value `1` on the first idempotent generator `(q - g_1) / (1 + q)`: it is
the Markov trace of weight `1`. -/
theorem limitSign_idem :
    limitSign.toLinearMap (toLimit ((16 : ℂ) - 1) 16 2 (idem 16 0)) = 1 :=
  isLimitTrace_sign_sixteen.2.2

/-- `limitSign` is a character, so it is not the only trace on `H∞`: the one-dimensional
representation `g_i ↦ q` has the value `0` on the first idempotent generator. -/
theorem exists_ne_limitSign :
    ∃ T : NormalizedTrace ℂ (HeckeAlgebraB.Limit ℂ ((16 : ℂ) - 1) 16),
      T.toLinearMap ≠ limitSign.toLinearMap := by
  obtain ⟨T, hT⟩ := (isLimitTrace_iff_exists 16 _).1 (isLimitTrace_limitCharacter 16 16 (by ring))
  refine ⟨T, fun h => ?_⟩
  have h1 := limitSign_idem
  rw [← h, hT] at h1
  have h0 := (isMarkovTrace_limitCharacter_self (16 : ℂ)).2
  rw [h0] at h1
  exact zero_ne_one h1

end NormalizedTrace

/-- For the matrix trace on `M₂(ℚ)` with `∗ = transpose`, `(a, a) = tr(aᵀ a) = 30` for
`a = [[1, 2], [3, 4]]` (the squared Frobenius norm): the form is the positive one of the GNS
construction, not the zero form.
Catalogue: qt-con-gelfand-naimark-segal-construction. -/
theorem gnsForm_trace_transpose :
    gnsForm (Matrix.traceLinearMap (Fin 2) ℚ ℚ) (Matrix.transposeRingEquiv (Fin 2) ℚ)
      !![1, 2; 3, 4] !![1, 2; 3, 4] = 30 := by
  show Matrix.trace (Matrix.transpose (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℚ) *
    !![1, 2; 3, 4]) = 30
  norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

namespace HeckeAlgebra

/-- `σ_μ` is Mathlib's `Tuple.sort` of the column-reading key `a ↦ (column, row)`: a permutation
`σ` equals `columnReading μ` iff `Tuple.sort` finds the keys of the cells read through `σ`
already in order, i.e. iff `σ` lists the cells in column-reading order.
Catalogue: qt-con-young-symmetrizer-hecke-algebra-idempotent. -/
theorem columnReading_eq_iff (μ : YoungDiagram) (σ : Equiv.Perm (Fin μ.cells.card)) :
    columnReading μ = σ ↔
      Tuple.sort (fun c => toLex (readingCell μ (σ c)).swap) = Equiv.refl _ := by
  have hinj : Function.Injective fun a => toLex (readingCell μ a).swap := fun a b h =>
    readingCell_injective μ (Prod.swap_injective (toLex.injective h))
  rw [Tuple.sort_eq_refl_iff_monotone]
  show Tuple.sort _ = σ ↔ _
  rw [eq_comm, Tuple.eq_sort_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun i j hij he => absurd (σ.injective (hinj he)) hij.ne⟩⟩

/-- For the hook `(2,1)` (row reading `(0,0), (0,1), (1,0)`), the cell read second in column
order is `(1,0)`, number `2` in row reading: `σ_{(2,1)} 1 = 2`, so `σ_{(2,1)}` is the
transposition `(1 2)` and not the identity permutation.
Catalogue: qt-con-young-symmetrizer-hecke-algebra-idempotent. -/
theorem columnReading_hook21 :
    columnReading hook21 ⟨1, by rw [hook21_cells]; decide⟩ =
      ⟨2, by rw [hook21_cells]; decide⟩ := by
  have hc : hook21.cells.card = 3 := by rw [hook21_cells]; decide
  obtain ⟨a0, ha0⟩ : ∃ a : Fin hook21.cells.card, (a : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a : Fin hook21.cells.card, (a : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a : Fin hook21.cells.card, (a : ℕ) = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have r : ∀ a : Fin hook21.cells.card, a = a0 ∨ a = a1 ∨ a = a2 := fun a => by
    have := a.2
    simp only [Fin.ext_iff, ha0, ha1, ha2]
    omega
  have m : ∀ a, readingCell hook21 a = (0, 0) ∨ readingCell hook21 a = (0, 1) ∨
      readingCell hook21 a = (1, 0) := fun a => by
    have := readingCell_mem hook21 a
    rw [hook21_cells] at this
    simpa using this
  have lt : ∀ {a b : Fin hook21.cells.card}, a < b →
      toLex (readingCell hook21 a) < toLex (readingCell hook21 b) := fun h =>
    lt_of_le_of_ne (readingCell_le _ h.le)
      fun e => h.ne (readingCell_injective _ (toLex.injective e))
  have key : ∀ p0 p1 p2 : ℕ × ℕ, (p0 = (0, 0) ∨ p0 = (0, 1) ∨ p0 = (1, 0)) →
      (p1 = (0, 0) ∨ p1 = (0, 1) ∨ p1 = (1, 0)) → (p2 = (0, 0) ∨ p2 = (0, 1) ∨ p2 = (1, 0)) →
      toLex p0 < toLex p1 → toLex p1 < toLex p2 → p0 = (0, 0) ∧ p1 = (0, 1) ∧ p2 = (1, 0) := by
    rintro p0 p1 p2 (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) <;> decide
  obtain ⟨v0, v1, v2⟩ := key _ _ _ (m a0) (m a1) (m a2)
    (lt (Fin.lt_def.2 (by omega))) (lt (Fin.lt_def.2 (by omega)))
  have n01 : a0 ≠ a1 := fun h => by rw [Fin.ext_iff] at h; omega
  have n02 : a0 ≠ a2 := fun h => by rw [Fin.ext_iff] at h; omega
  have hs : columnReading hook21 = Equiv.swap a1 a2 := by
    rw [columnReading_eq_iff, Tuple.sort_eq_refl_iff_monotone]
    intro i j hij
    rcases r i with rfl | rfl | rfl <;> rcases r j with rfl | rfl | rfl <;>
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne n01 n02, v0, v1, v2, Prod.swap_prod_mk] <;>
      first | decide | (exfalso; have := Fin.le_iff_val_le_val.1 hij; omega)
  have e1 : (⟨1, by omega⟩ : Fin hook21.cells.card) = a1 := Fin.ext ha1.symm
  rw [e1, hs, Equiv.swap_apply_left]
  exact Fin.ext ha2

/-- Every tableau of shape `(2,1)` is `(1)` at level 1. -/
theorem hookTableau_level_one {K : ℕ} (t : WenzlTableau 2 K hook21 3) : t.1 1 = row1 := by
  have hc : (t.1 1).cells.card = 1 := by
    have := (t.2.2.2.1 0).2
    rw [show (0 : Fin 3).castSucc = 0 from rfl, show (0 : Fin 3).succ = 1 from rfl, t.2.1] at this
    simpa using this
  obtain ⟨c, hc'⟩ := Finset.card_eq_one.1 hc
  have h0 : ((0, 0) : ℕ × ℕ) ∈ (t.1 1).cells :=
    (mem_cells _).2 ((t.1 1).up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2)
      ((mem_cells _).1 (by rw [hc']; exact Finset.mem_singleton_self c)))
  rw [hc', Finset.mem_singleton] at h0
  exact YoungDiagram.ext (by rw [hc', row1_cells, ← h0])

/-- Every tableau of shape `(2,1)` is `(2)` or `(1,1)` at level 2. -/
theorem hookTableau_level_two {K : ℕ} (s : WenzlTableau 2 K hook21 3) :
    s.1 2 = row2 ∨ s.1 2 = col2 := by
  have h1 : s.1 1 = row1 := hookTableau_level_one s
  have hl : row1 ≤ s.1 2 := by
    have := (s.2.2.2.1 1).1; rw [show (1 : Fin 3).castSucc = 1 from rfl, h1] at this
    exact this
  have hu : s.1 2 ≤ hook21 := by
    have := (s.2.2.2.1 2).1; rw [show (2 : Fin 3).succ = Fin.last 3 from rfl, s.2.2.1] at this
    exact this
  have hc : (s.1 2).cells.card = 2 := by
    have := (s.2.2.2.1 1).2; rw [show (1 : Fin 3).castSucc = 1 from rfl, h1, row1_cells] at this
    simpa using this
  have hmem : (s.1 2).cells ∈ (hook21.cells.powerset.filter
      fun c => (0, 0) ∈ c ∧ c.card = 2) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun c h => ?_, ?_, hc⟩
    · exact (mem_cells _).2 (hu ((mem_cells _).1 h))
    · exact (mem_cells _).2 (hl ((mem_cells _).1 (by rw [row1_cells]; simp)))
  rw [hook21_cells, show (({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)).powerset.filter
      fun c => (0, 0) ∈ c ∧ c.card = 2) = {{(0, 0), (0, 1)}, {(0, 0), (1, 0)}} by decide,
    ← row2_cells, ← col2_cells] at hmem
  rcases Finset.mem_insert.1 hmem with h | h
  · exact Or.inl (YoungDiagram.ext h)
  · exact Or.inr (YoungDiagram.ext (Finset.mem_singleton.1 h))

/-- A tableau of shape `(2,1)` is determined by its diagram at level 2. -/
theorem hookTableau_ext {K : ℕ} {s t : WenzlTableau 2 K hook21 3} (h : s.1 2 = t.1 2) : s = t :=
  Subtype.ext (funext fun j => by
    fin_cases j
    · exact s.2.1.trans t.2.1.symm
    · exact (hookTableau_level_one s).trans (hookTableau_level_one t).symm
    · exact h
    · exact s.2.2.1.trans t.2.2.1.symm)

/-- `−b/a / (b/a · (−a/a)) = 1` for `a, b ≠ 0`. -/
theorem neg_div_div_mul_neg_div_self {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    -b / a / (b / a * (-a / a)) = 1 := by
  have e1 : -a / a = -1 := by rw [neg_div, div_self ha]
  have e2 : -b / a = -(b / a) := neg_div a b
  rw [e1, e2, mul_neg_one]
  exact div_self (neg_ne_zero.2 (div_ne_zero hb ha))

/-- If `y⁸ = −1` (`q^{1/2} = y²` a primitive eighth root of unity, `[2] ≠ 0`), the diagonal
coefficient `[−2]/([2][−1])` is `1`. -/
theorem diagCoeff_of_pow_eight {y : ℂ} (hy : y ≠ 0) (h : y ^ 8 = -1) :
    ((y ^ 4)⁻¹ - y ^ 4) / (y ^ 2 - (y ^ 2)⁻¹) /
      ((y ^ 4 - (y ^ 4)⁻¹) / (y ^ 2 - (y ^ 2)⁻¹) * (((y ^ 2)⁻¹ - y ^ 2) / (y ^ 2 - (y ^ 2)⁻¹))) =
      1 := by
  have h2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have h4 : y ^ 4 ≠ 0 := pow_ne_zero 4 hy
  have ha : y ^ 2 - (y ^ 2)⁻¹ ≠ 0 := fun h0 => by
    have e : y ^ 2 * y ^ 2 = 1 := by
      have := congrArg (fun z => z * y ^ 2) (sub_eq_zero.1 h0)
      simpa [inv_mul_cancel₀ h2] using this
    rw [show y ^ 8 = y ^ 2 * y ^ 2 * (y ^ 2 * y ^ 2) by ring, e] at h
    norm_num at h
  have hb : y ^ 4 - (y ^ 4)⁻¹ ≠ 0 := fun h0 => by
    have e : y ^ 4 * y ^ 4 = 1 := by
      have := congrArg (fun z => z * y ^ 4) (sub_eq_zero.1 h0)
      simpa [inv_mul_cancel₀ h4] using this
    rw [show y ^ 8 = y ^ 4 * y ^ 4 by ring, e] at h
    norm_num at h
  have key := neg_div_div_mul_neg_div_self ha hb
  rwa [neg_sub, neg_sub] at key

/-- The source's parameter for `(N, K) = (2, 2)`, `x = e^{2πi/16}`, has `x⁸ = −1`. -/
theorem andersenUenoParameter_two_two_pow :
    ((andersenUenoParameter 2 2 : ℂˣ) : ℂ) ^ 8 = -1 := by
  have hval : ((andersenUenoParameter 2 2 : ℂˣ) : ℂ) ^ 8 =
      Complex.exp (Real.pi * Complex.I) := by
    rw [andersenUenoParameter, Units.val_mk0, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hval, Complex.exp_pi_mul_I]

/-- Wenzl (2.9) at the source's parameter for `N = K = 2` (`x = e^{2πi/16}`, `q^{1/2} = x²` a
primitive eighth root of unity, `[2] = √2 ≠ 0`), on `T_3((2,1))`, `e_1` (`i = 0`): on
`w_t`, `t = ∅ ⊂ (1) ⊂ (1,1) ⊂ (2,1)` (`d = −1`), the diagonal coefficient is
`[−2]/([2][−1]) = 1`; on `t = ∅ ⊂ (1) ⊂ (2) ⊂ (2,1)` (`d = 1`) it is `[0]/([2][1]) = 0`. The
first value rules out the zero map, the second the identity; the first also fails at a
parameter with `[2] = 0`.
Catalogue: qt-def-wenzl-s-hecke-algebra-representation-on-generalized-young-ta. -/
theorem wenzlGenerator_hook21_diag :
    wenzlGenerator 2 2 hook21 3 0 (Finsupp.single (hookTableauCol le_rfl) 1)
        (hookTableauCol le_rfl) = 1 ∧
      wenzlGenerator 2 2 hook21 3 0 (Finsupp.single (hookTableauRow le_rfl) 1)
        (hookTableauRow le_rfl) = 0 := by
  have cr0 : (hookTableauRow (le_refl 2)).content 0 = 0 := by
    simp [WenzlTableau.content, hookTableauRow, row1_cells]
  have cr1 : (hookTableauRow (le_refl 2)).content 1 = 1 := by
    simp [WenzlTableau.content, hookTableauRow, row1_cells, row2_cells]
  have cc0 : (hookTableauCol (le_refl 2)).content 0 = 0 := by
    simp [WenzlTableau.content, hookTableauCol, row1_cells]
  have cc1 : (hookTableauCol (le_refl 2)).content 1 = -1 := by
    simp [WenzlTableau.content, hookTableauCol, row1_cells, col2_cells]
  have h1 := diagCoeff_of_pow_eight (Units.ne_zero (andersenUenoParameter 2 2))
    andersenUenoParameter_two_two_pow
  simp only [wenzlGenerator, Finsupp.linearCombination_single, one_smul,
    show ∀ h, (⟨((0 : Fin 2) : ℕ) + 1, h⟩ : Fin 3) = 1 from fun _ => rfl,
    show ∀ h, (⟨((0 : Fin 2) : ℕ), h⟩ : Fin 3) = 0 from fun _ => rfl, cr0, cr1, cc0, cc1]
  generalize andersenUenoParameter 2 2 = x at h1 ⊢
  constructor
  · split_ifs with h
    · exact absurd (hookTableau_ext (h.choose_spec.2 2 (by decide))) h.choose_spec.1
    · simp only [add_zero, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      refine Eq.trans ?_ h1
      norm_num
  · split_ifs <;> simp

/-- For `N = 2`, `K = 1` a diagram inside `(2,1)` without the cell `(0, 1)` lies in
`Λ^{(2, 1+2)}`. -/
theorem le_hook21_mem_wenzlAdmissible_one {μ : YoungDiagram} (h : μ ≤ hook21)
    (h01 : ((0, 1) : ℕ × ℕ) ∉ μ.cells) : μ ∈ wenzlAdmissible 2 1 := by
  refine ⟨not_lt.1 fun h' => ?_, le_trans (not_lt.1 fun h' => ?_) (Nat.le_add_left _ _)⟩
  · have := h (mem_iff_lt_colLen.2 h'); rw [← mem_cells, hook21_cells] at this; simp at this
  · exact h01 ((mem_cells _).2 (mem_iff_lt_rowLen.2 h'))

theorem hook21_mem_wenzlAdmissible_one : hook21 ∈ wenzlAdmissible 2 1 := by
  refine ⟨not_lt.1 fun h' => ?_, ?_⟩
  · have := (mem_cells _).2 (mem_iff_lt_colLen.2 h'); rw [hook21_cells] at this; simp at this
  · have h0 : hook21.rowLen 0 ≤ 2 := not_lt.1 fun h' => by
      have := (mem_cells _).2 (mem_iff_lt_rowLen.2 h'); rw [hook21_cells] at this; simp at this
    have h1 : 0 < hook21.rowLen (2 - 1) :=
      mem_iff_lt_rowLen.1 ((mem_cells _).1 (by rw [hook21_cells]; simp))
    omega

/-- At level `K = 1` for `N = 2` the row `(2)` is not in `Λ^{(2, 1+2)}` (`μ_1 − μ_2 = 2 > 1`). -/
theorem row2_not_mem_wenzlAdmissible_one : row2 ∉ wenzlAdmissible 2 1 := fun h => by
  have h0 : 1 < row2.rowLen 0 :=
    mem_iff_lt_rowLen.1 ((mem_cells _).1 (by rw [row2_cells]; simp))
  have h1 : row2.rowLen (2 - 1) = 0 := Nat.eq_zero_of_not_pos fun h' => by
    have := (mem_cells _).2 (mem_iff_lt_rowLen.2 h'); rw [row2_cells] at this; simp at this
  have := h.2
  omega

/-- The tableau `∅ ⊂ (1) ⊂ (1,1) ⊂ (2,1)` in `T_3((2,1))` for `N = 2`, `K = 1`. -/
def hookTableauOne : WenzlTableau 2 1 hook21 3 :=
  ⟨![⊥, row1, col2, hook21], rfl, rfl, fun j => by
    fin_cases j
    · exact ⟨bot_le, by simp [row1_cells]⟩
    · refine ⟨fun c hc => ?_, by simp [row1_cells, col2_cells]⟩
      rw [← mem_cells] at hc ⊢; simp [row1_cells] at hc; simp [col2_cells, hc]
    · exact ⟨col2_le_hook21, by simp [col2_cells, hook21_cells]⟩, fun j => by
    fin_cases j
    · exact le_hook21_mem_wenzlAdmissible_one bot_le (by simp)
    · exact le_hook21_mem_wenzlAdmissible_one row1_le_hook21 (by
        show ((0, 1) : ℕ × ℕ) ∉ row1.cells
        rw [row1_cells]; simp)
    · exact le_hook21_mem_wenzlAdmissible_one col2_le_hook21 (by
        show ((0, 1) : ℕ × ℕ) ∉ col2.cells
        rw [col2_cells]; simp)
    · exact hook21_mem_wenzlAdmissible_one⟩

/-- For `N = 2`, `K = 1` the level removes `∅ ⊂ (1) ⊂ (2) ⊂ (2,1)`: `T_3((2,1))` is one tableau. -/
theorem hookTableauOne_unique (s : WenzlTableau 2 1 hook21 3) : s = hookTableauOne :=
  hookTableau_ext (((hookTableau_level_two s).resolve_left fun h =>
    row2_not_mem_wenzlAdmissible_one (h ▸ s.2.2.2.2 2)).trans rfl)

theorem hookTableauOne_content_one : hookTableauOne.content 1 = -1 := by
  simp [WenzlTableau.content, hookTableauOne, row1_cells, col2_cells]

theorem hookTableauOne_content_two : hookTableauOne.content 2 = 1 := by
  simp [WenzlTableau.content, hookTableauOne, col2_cells, hook21_cells]; decide

/-- If `q = y⁴` is a primitive cube root of unity (`[3] = 0`), then `[2]² = 1` and the
diagonal coefficient `[1]/([2][2])` is `1`. -/
theorem levelOne_coeff {y : ℂ} (hy : y ≠ 0) (h : y ^ 8 + y ^ 4 + 1 = 0) :
    (y ^ 2 - (y ^ 2)⁻¹) / (y ^ 2 - (y ^ 2)⁻¹) /
      ((y ^ 4 - (y ^ 4)⁻¹) / (y ^ 2 - (y ^ 2)⁻¹) * ((y ^ 4 - (y ^ 4)⁻¹) / (y ^ 2 - (y ^ 2)⁻¹))) =
      1 := by
  have h4 : y ^ 4 ≠ 1 := fun h1 => by
    rw [show y ^ 8 = y ^ 4 * y ^ 4 by ring, h1] at h
    norm_num at h
  have hne : y ^ 2 - (y ^ 2)⁻¹ ≠ 0 := fun h0 => h4 (by
    have h2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    have : y ^ 2 * y ^ 2 = 1 := by
      have := congrArg (fun z => z * y ^ 2) (sub_eq_zero.1 h0)
      simpa [inv_mul_cancel₀ h2] using this
    rw [show y ^ 4 = y ^ 2 * y ^ 2 by ring, this])
  rw [div_self hne, div_mul_div_comm, one_div, inv_eq_one, div_eq_one_iff_eq (mul_ne_zero hne hne)]
  have h2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have h4' : y ^ 4 ≠ 0 := pow_ne_zero 4 hy
  field_simp
  linear_combination (y ^ 4 - 1) ^ 2 * h

/-- The source's parameter for `(N, K) = (2, 1)`, `x = e^{2πi/12}`: `q = x⁴ = e^{2πi/3}` is
a primitive cube root of unity. -/
theorem andersenUenoParameter_two_one :
    ((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 8 + ((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 4 + 1 =
      0 := by
  have hval : ((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 4 =
      Complex.exp (2 * Real.pi * Complex.I / 3) := by
    rw [andersenUenoParameter, Units.val_mk0, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3 : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul,
      show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
        push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  have h1 : Complex.exp (2 * Real.pi * Complex.I / 3) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have h' : (1 : ℂ) = 3 * n := by
      have := congrArg (fun z => z * 3 / (2 * Real.pi * Complex.I)) hn
      field_simp at this
      linear_combination this
    have h'' : (1 : ℤ) = 3 * n := by exact_mod_cast h'
    omega
  rw [show ((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 8 =
    (((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 4) ^ 2 by ring, hval]
  have hfac : (Complex.exp (2 * Real.pi * Complex.I / 3) - 1) *
      (Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 +
        Complex.exp (2 * Real.pi * Complex.I / 3) + 1) = 0 := by
    linear_combination h3
  exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 h1)

/-- The operator is taken at the source's parameter for `(N, K)`: at level `K = 1` for `N = 2`,
where `T_3((2,1))` is the single tableau `∅ ⊂ (1) ⊂ (1,1) ⊂ (2,1)`, Wenzl's `π_{(2,1)}(e_2)` is
the identity (`x = e^{2πi/12}`, `q = x⁴ = e^{2πi/3}`, `[3] = 0`, `[1]/[2]² = 1`). The value pins
the parameter: at a parameter with `[2]² ≠ 1` the scalar `[1]/[2]²` is not `1` (at the next
level's `e^{2πi/16}` it is `1/2`).
Catalogue: qt-def-wenzl-s-hecke-algebra-representation-on-generalized-young-ta. -/
theorem wenzlGenerator_hook21_level_one : wenzlGenerator 2 1 hook21 3 1 = 1 := by
  have key : wenzlGenerator 2 1 hook21 3 1 (Finsupp.single hookTableauOne 1) =
      ((((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 2 -
          (((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 2)⁻¹) /
          (((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 2 -
            (((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 2)⁻¹) /
        ((((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 4 -
            (((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 4)⁻¹) /
            (((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 2 -
              (((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 2)⁻¹) *
          ((((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 4 -
              (((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 4)⁻¹) /
            (((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 2 -
              (((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 2)⁻¹)))) •
        Finsupp.single hookTableauOne 1 := by
    simp only [wenzlGenerator, Finsupp.linearCombination_single, one_smul]
    generalize andersenUenoParameter 2 1 = x
    rw [dif_neg fun h => h.choose_spec.1 (hookTableauOne_unique _), add_zero]
    simp only [show ∀ h, (⟨((1 : Fin (3 - 1)) : ℕ) + 1, h⟩ : Fin 3) = 2 from fun _ => rfl,
      show ∀ h, (⟨((1 : Fin (3 - 1)) : ℕ), h⟩ : Fin 3) = 1 from fun _ => rfl,
      hookTableauOne_content_one, hookTableauOne_content_two]
    congr 1
    norm_num
  refine Finsupp.lhom_ext fun t a => ?_
  rw [hookTableauOne_unique t, show Finsupp.single hookTableauOne a =
    a • Finsupp.single hookTableauOne 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
    map_smul, map_smul, key,
    levelOne_coeff (Units.ne_zero _) andersenUenoParameter_two_one, one_smul]
  rfl

variable {k : Type*} [Field k] (x : kˣ) (N : ℕ)

/-- For the hook `(2,1)`, `G_{(2,1)} = x^N σ₂ (1 − x^{1−N} σ₁) σ₂⁻¹`. The column
reading `σ_{(2,1)}` swaps points 1 and 2, counted from 0, its positive lift `w_σ` is `σ₂`, and
`G'` is the antisymmetriser `x^N (1 − x^{1−N} σ₁)` of the first column, points 0 and 1; `w_σ`
stands on the left and its inverse on the right.
Catalogue: qt-con-young-symmetrizer-hecke-algebra-idempotent. -/
theorem youngColumnAntisymmetrizer_hook21 (i j : Fin (hook21.cells.card - 1)) (hi : i.1 = 0)
    (hj : j.1 = 1) :
    youngColumnAntisymmetrizer x N hook21 = (x : k) ^ N • (generator x N _ j *
      (1 + (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) • generator x N _ i) *
        Ring.inverse (generator x N _ j)) := by
  have hc : hook21.cells.card = 3 := by rw [hook21_cells]; decide
  obtain ⟨a0, ha0⟩ : ∃ a : Fin hook21.cells.card, (a : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a : Fin hook21.cells.card, (a : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a : Fin hook21.cells.card, (a : ℕ) = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have r : ∀ a : Fin hook21.cells.card, a = a0 ∨ a = a1 ∨ a = a2 := fun a => by
    have := a.2
    simp only [Fin.ext_iff, ha0, ha1, ha2]
    omega
  have m : ∀ a, readingCell hook21 a = (0, 0) ∨ readingCell hook21 a = (0, 1) ∨
      readingCell hook21 a = (1, 0) := fun a => by
    have := readingCell_mem hook21 a
    rw [hook21_cells] at this
    simpa using this
  have lt : ∀ {a b : Fin hook21.cells.card}, a < b →
      toLex (readingCell hook21 a) < toLex (readingCell hook21 b) := fun h =>
    lt_of_le_of_ne (readingCell_le _ h.le)
      fun e => h.ne (readingCell_injective _ (toLex.injective e))
  have key : ∀ p0 p1 p2 : ℕ × ℕ, (p0 = (0, 0) ∨ p0 = (0, 1) ∨ p0 = (1, 0)) →
      (p1 = (0, 0) ∨ p1 = (0, 1) ∨ p1 = (1, 0)) → (p2 = (0, 0) ∨ p2 = (0, 1) ∨ p2 = (1, 0)) →
      toLex p0 < toLex p1 → toLex p1 < toLex p2 → p0 = (0, 0) ∧ p1 = (0, 1) ∧ p2 = (1, 0) := by
    rintro p0 p1 p2 (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) <;> decide
  obtain ⟨v0, v1, v2⟩ := key _ _ _ (m a0) (m a1) (m a2)
    (lt (Fin.lt_def.2 (by omega))) (lt (Fin.lt_def.2 (by omega)))
  have n01 : a0 ≠ a1 := fun h => by rw [Fin.ext_iff] at h; omega
  have n02 : a0 ≠ a2 := fun h => by rw [Fin.ext_iff] at h; omega
  have n12 : a1 ≠ a2 := fun h => by rw [Fin.ext_iff] at h; omega
  have hs : columnReading hook21 = Equiv.swap a1 a2 := by
    rw [columnReading_eq_iff, Tuple.sort_eq_refl_iff_monotone]
    intro i j hij
    rcases r i with rfl | rfl | rfl <;> rcases r j with rfl | rfl | rfl <;>
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne n01 n02, v0, v1, v2, Prod.swap_prod_mk] <;>
      first | decide | (exfalso; have := Fin.le_iff_val_le_val.1 hij; omega)
  have cl : ∀ c, (readingCell hook21 (Equiv.swap a1 a2 c)).2 = if c = a2 then 1 else 0 :=
    fun c => by
      rcases r c with rfl | rfl | rfl <;>
        simp [Equiv.swap_apply_of_ne_of_ne n01 n02, v0, v1, v2, n02, n12]
  have hfilter : (univ.filter fun π : Equiv.Perm (Fin hook21.cells.card) =>
      ∀ c, (readingCell hook21 (columnReading hook21 (π c))).2 =
        (readingCell hook21 (columnReading hook21 c)).2) = {1, Equiv.swap a0 a1} := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hs, cl]
    constructor
    · intro h
      have h2 : π a2 = a2 := by
        have := h a2
        by_contra hne
        simp [hne] at this
      have h0 : π a0 ≠ a2 := fun e => by
        have := h a0
        simp [e, n02] at this
      have h1 : π a1 ≠ a2 := fun e => by
        have := h a1
        simp [e, n12] at this
      have i01 : π a0 ≠ π a1 := fun e => n01 (π.injective e)
      rcases r (π a0) with e0 | e0 | e0
      · left
        have e1 : π a1 = a1 := by
          rcases r (π a1) with e | e | e
          · exact absurd (e0.trans e.symm) i01
          · exact e
          · exact absurd e h1
        ext c
        rcases r c with rfl | rfl | rfl <;> simp [e0, e1, h2]
      · right
        have e1 : π a1 = a0 := by
          rcases r (π a1) with e | e | e
          · exact e
          · exact absurd (e0.trans e.symm) i01
          · exact absurd e h1
        ext c
        rcases r c with rfl | rfl | rfl <;>
          simp [e0, e1, h2, Equiv.swap_apply_of_ne_of_ne n02.symm n12.symm]
      · exact absurd e0 h0
    · rintro (rfl | rfl) <;> intro c <;> rcases r c with rfl | rfl | rfl <;>
        simp [Equiv.swap_apply_of_ne_of_ne n02.symm n12.symm, n02, n12]
  have hσ : permBraid x N _ (Equiv.swap a1 a2) = generator x N _ j :=
    permBraid_swap_adj x N j a1 a2 (by omega) (by omega)
  have hτ : permBraid x N _ (Equiv.swap a0 a1) = generator x N _ i :=
    permBraid_swap_adj x N i a0 a1 (by omega) (by omega)
  have hℓ : permLength (Equiv.swap a0 a1) = 1 := permLength_swap_adj i a0 a1 (by omega) (by omega)
  have hrow : hook21.rowLen 0 = 2 :=
    le_antisymm
      (not_lt.1 fun h => by
        have := (mem_cells _).2 (mem_iff_lt_rowLen.2 h); rw [hook21_cells] at this; simp at this)
      (mem_iff_lt_rowLen.1 ((mem_cells _).1 (by rw [hook21_cells]; simp)))
  have hcol0 : hook21.colLen 0 = 2 :=
    le_antisymm
      (not_lt.1 fun h => by
        have := (mem_cells _).2 (mem_iff_lt_colLen.2 h); rw [hook21_cells] at this; simp at this)
      (mem_iff_lt_colLen.1 ((mem_cells _).1 (by rw [hook21_cells]; simp)))
  have hcol1 : hook21.colLen 1 = 1 :=
    le_antisymm
      (not_lt.1 fun h => by
        have := (mem_cells _).2 (mem_iff_lt_colLen.2 h); rw [hook21_cells] at this; simp at this)
      (mem_iff_lt_colLen.1 ((mem_cells _).1 (by rw [hook21_cells]; simp)))
  have h1 : (1 : Equiv.Perm (Fin hook21.cells.card)) ≠ Equiv.swap a0 a1 := fun e => by
    have := congrArg (fun π : Equiv.Perm (Fin hook21.cells.card) => π a0) e
    simp at this
    exact n01 this
  rw [youngColumnAntisymmetrizer, hfilter, hs, sum_pair h1, hσ, hτ, hℓ, permLength_one,
    permBraid_one, hrow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    hcol0, hcol1]
  simp
  rw [← smul_neg, ← smul_add, mul_smul_comm, smul_mul_assoc]

end HeckeAlgebra

/-!
## The conventions of the Young idempotent

`HeckeAlgebra.youngIdempotent` lives in the Hecke algebra on `|μ|` strands and is defined for every
parameter.  The tests below show what its three conventions amount to.

* Where the product of the quantum hook lengths is zero the value is `0`; elsewhere it is the
  element `y` with `[hl(μ)] y = F_μ G_μ`.
* The positive permutation braid of a permutation is a unit (`isUnit_permBraid` in
  `Canon.Lemmas.Hecke.PermBraid`), so the inverse by which the columns are gathered is a true
  inverse.
* The length of a permutation is its number of inversions, and by Matsumoto's lemma
  (`permBraid_eq_prod`, in the same file) the positive permutation braid is the product of the
  generators along any reduced word, whichever word is chosen: `youngIdempotent_eq_of_words`.

On two strands the Young idempotents of the row and of the column are the symmetriser and the
antisymmetriser, and they are idempotents for every parameter.  For the hook `(2,1)`, the first
diagram whose column reading is not the row reading, the value shows on which side the braid of
the column reading stands.
-/

namespace HeckeAlgebra

open YoungDiagram

variable {k : Type*} [Field k] (x : kˣ) (N : ℕ)

/-- The default: where the product `[hl(μ)]` of the quantum hook lengths is zero, the Young
idempotent is `0`. -/
theorem youngIdempotent_eq_zero (μ : YoungDiagram) (h : hookNumber x N μ = 0) :
    youngIdempotent x N μ = 0 := by
  rw [youngIdempotent, h, inv_zero, zero_smul]

/-- Where the product of the quantum hook lengths is not zero, the Young idempotent is the
element `y` with `[hl(μ)] y = F_μ G_μ`. -/
theorem hookNumber_smul_youngIdempotent (μ : YoungDiagram) (h : hookNumber x N μ ≠ 0) :
    hookNumber x N μ • youngIdempotent x N μ =
      youngRowSymmetrizer x N μ * youngColumnAntisymmetrizer x N μ := by
  rw [youngIdempotent, youngQuasiIdempotent, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- The default at work: at `x ^ N + x ^ (-N) = 0` the Young idempotent of a row of two cells
is `0`, not the symmetriser of `youngIdempotent_row2`. -/
theorem youngIdempotent_row2_eq_zero (h2 : quantumInt x N 2 = 0) :
    youngIdempotent x N row2 = 0 :=
  youngIdempotent_eq_zero x N row2 (by rw [hookNumber_row2, h2])

/-- The column part `G_μ` is the conjugate of the product of the antisymmetrisers of the
columns, which stand on consecutive points in column reading order, by the positive permutation
braid of the column reading. -/
theorem youngColumnAntisymmetrizer_mul_permBraid (μ : YoungDiagram) :
    youngColumnAntisymmetrizer x N μ * permBraid x N _ (columnReading μ) =
      permBraid x N _ (columnReading μ) *
        (((x : k) ^ (N * ∑ j ∈ range (μ.rowLen 0), (μ.colLen j).choose 2)) •
          ∑ π ∈ univ.filter fun π => ∀ c, (readingCell μ (columnReading μ (π c))).2 =
              (readingCell μ (columnReading μ c)).2,
            (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) ^ permLength π • permBraid x N _ π) := by
  rw [youngColumnAntisymmetrizer, mul_assoc, (permBraid_mul_inverse x N _).2, mul_one]

/-- The choices in the Young idempotent are harmless.  For every choice `w` of a word of least
length for each permutation, the braid of the column reading along its word has a two-sided
inverse `C`, and the Young idempotent is `[hl(μ)]⁻¹ F_μ G_μ` with the positive permutation
braids read along the words `w` and with the inverse `C`. -/
theorem youngIdempotent_eq_of_words (μ : YoungDiagram)
    (w : Equiv.Perm (Fin μ.cells.card) → List (Fin (μ.cells.card - 1)))
    (hw : ∀ π, wordPerm (w π) = π ∧ (w π).length = permLength π) :
    ∃ C : SlNParam x N μ.cells.card,
      C * ((w (columnReading μ)).map (generator x N _)).prod = 1 ∧
      ((w (columnReading μ)).map (generator x N _)).prod * C = 1 ∧
      youngIdempotent x N μ = (hookNumber x N μ)⁻¹ •
        ((((x ^ (-((N * ∑ i ∈ range (μ.colLen 0), (μ.rowLen i).choose 2 : ℕ) : ℤ)) : kˣ) : k) •
          ∑ π ∈ univ.filter fun π => ∀ a, (readingCell μ (π a)).1 = (readingCell μ a).1,
            ((x : k) ^ ((N + 1) * (w π).length)) • ((w π).map (generator x N _)).prod) *
        (((w (columnReading μ)).map (generator x N _)).prod *
          (((x : k) ^ (N * ∑ j ∈ range (μ.rowLen 0), (μ.colLen j).choose 2)) •
            ∑ π ∈ univ.filter fun π => ∀ c, (readingCell μ (columnReading μ (π c))).2 =
                (readingCell μ (columnReading μ c)).2,
              (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) ^ (w π).length •
                ((w π).map (generator x N _)).prod) * C)) := by
  have hb : ∀ π, ((w π).map (generator x N _)).prod = permBraid x N _ π := fun π =>
    (permBraid_eq_prod x N (hw π).1 (hw π).2).symm
  have hl : ∀ π, (w π).length = permLength π := fun π => (hw π).2
  refine ⟨Ring.inverse (permBraid x N _ (columnReading μ)), ?_, ?_, ?_⟩
  · rw [hb]
    exact (permBraid_mul_inverse x N _).2
  · rw [hb]
    exact (permBraid_mul_inverse x N _).1
  · simp only [hb, hl]
    rfl

/-- An element `c (1 + a σᵢ)` is idempotent as soon as the two scalar equations that the
quadratic relation gives hold. -/
theorem isIdempotentElem_smul_one_add {n : ℕ} (i : Fin (n - 1)) (c a : k)
    (h1 : c * (1 + a ^ 2 * (↑x⁻¹ : k) ^ 2) = 1)
    (h2 : c * (2 * a + a ^ 2 * ((↑x⁻¹ : k) * ((x : k) ^ N - ((x : k) ^ N)⁻¹))) = a) :
    IsIdempotentElem (c • (1 + a • generator x N n i)) := by
  rw [IsIdempotentElem]
  have e : (c • (1 + a • generator x N n i)) * (c • (1 + a • generator x N n i)) =
      (c * (c * (1 + a ^ 2 * (↑x⁻¹ : k) ^ 2))) • (1 : SlNParam x N n) +
        (c * (c * (2 * a + a ^ 2 * ((↑x⁻¹ : k) * ((x : k) ^ N - ((x : k) ^ N)⁻¹))))) •
          generator x N n i := by
    simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
      generator_mul_self x N i]
    module
  rw [e, h1, h2]
  module

/-- `[2] = x ^ N + x ^ (-N)`. -/
theorem quantumInt_two : quantumInt x N 2 = (x : k) ^ N + ((x : k) ^ N)⁻¹ := by
  simp [quantumInt, Finset.sum_range_succ]

/-- On two strands the normalised `q`-symmetriser is `x^(-N) [2]⁻¹ (1 + x^(N+1) σ)`. -/
theorem jonesWenzlSym_two : ∀ (n : ℕ) (_ : n = 2) (i : Fin (n - 1)),
    jonesWenzlSym x N n = ((((x ^ (-(N : ℤ)) : kˣ) : k)) / quantumInt x N 2) •
      (1 + (x : k) ^ (N + 1) • generator x N n i) := by
  rintro _ rfl i
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [jonesWenzlSym, huniv, Finset.sum_pair (by decide), permLength_one, permBraid_one,
    permLength_swap_adj i 0 1 (by simp) (by simp),
    permBraid_swap_adj x N i 0 1 (by simp) (by simp)]
  have hqf : quantumFactorial x N 2 = quantumInt x N 2 := by
    simp [quantumFactorial, Finset.prod_range_succ, quantumInt]
  rw [hqf, show (2 : ℕ).choose 2 = 1 from rfl, smul_add, smul_smul]
  simp

/-- On two strands the normalised `q`-antisymmetriser is
`x^N [2]⁻¹ (1 − x^(1−N) σ)`. -/
theorem jonesWenzl_two : ∀ (n : ℕ) (_ : n = 2) (i : Fin (n - 1)),
    jonesWenzl x N n = ((x : k) ^ N / quantumInt x N 2) •
      (1 + (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) • generator x N n i) := by
  rintro _ rfl i
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [jonesWenzl, huniv, Finset.sum_pair (by decide), jonesWenzlCoeff, jonesWenzlCoeff,
    permLength_one, permBraid_one, permLength_swap_adj i 0 1 (by simp) (by simp),
    permBraid_swap_adj x N i 0 1 (by simp) (by simp)]
  have hqf : quantumFactorial x N 2 = quantumInt x N 2 := by
    simp [quantumFactorial, Finset.prod_range_succ, quantumInt]
  rw [hqf, show (2 : ℕ).choose 2 = 1 from rfl, smul_add, smul_smul]
  simp

/-- The Young idempotent of a row of two cells is the symmetriser
`x^(-N) [2]⁻¹ (1 + x^(N+1) σ₁)` on two strands. -/
theorem youngIdempotent_row2_eq (h2 : quantumInt x N 2 ≠ 0) (i : Fin (row2.cells.card - 1)) :
    youngIdempotent x N row2 = ((((x ^ (-(N : ℤ)) : kˣ) : k)) / quantumInt x N 2) •
      (1 + (x : k) ^ (N + 1) • generator x N _ i) := by
  rw [youngIdempotent_row2 x N h2, jonesWenzlSym_two x N _ (by rw [row2_cells]; rfl) i]

/-- The Young idempotent of a column of two cells is the antisymmetriser
`x^N [2]⁻¹ (1 − x^(1−N) σ₁)` on two strands. -/
theorem youngIdempotent_col2_eq (h2 : quantumInt x N 2 ≠ 0) (i : Fin (col2.cells.card - 1)) :
    youngIdempotent x N col2 = ((x : k) ^ N / quantumInt x N 2) •
      (1 + (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) • generator x N _ i) := by
  rw [youngIdempotent_col2 x N h2, jonesWenzl_two x N _ (by rw [col2_cells]; rfl) i]

/-- The Young idempotent of a row of two cells is an idempotent, for every parameter: the
property for which the quasi-idempotent `F_μ G_μ` is divided by `[hl(μ)]`. -/
theorem isIdempotentElem_youngIdempotent_row2 : IsIdempotentElem (youngIdempotent x N row2) := by
  by_cases h2 : quantumInt x N 2 = 0
  · rw [youngIdempotent_row2_eq_zero x N h2]
    exact IsIdempotentElem.zero
  · have hcard : row2.cells.card = 2 := by rw [row2_cells]; rfl
    rw [youngIdempotent_row2 x N h2, jonesWenzlSym_two x N _ hcard ⟨0, by rw [hcard]; omega⟩]
    have hX : (x : k) ≠ 0 := x.ne_zero
    have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hX
    rw [quantumInt_two] at h2 ⊢
    have h3 : ((x : k) ^ N) ^ 2 + 1 ≠ 0 := fun h => h2 (by field_simp; linear_combination h)
    refine isIdempotentElem_smul_one_add x N _ _ _ ?_ ?_
    · simp only [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        pow_succ]
      generalize (x : k) ^ N = y at hy h3
      field_simp
      ring
    · simp only [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        pow_succ]
      generalize (x : k) ^ N = y at hy h3
      field_simp
      ring

/-- The Young idempotent of a column of two cells is an idempotent, for every parameter. -/
theorem isIdempotentElem_youngIdempotent_col2 : IsIdempotentElem (youngIdempotent x N col2) := by
  have hhook : hookNumber x N col2 = quantumInt x N 2 := by
    rw [hookNumber, col2_cells, prod_insert (by simp), prod_singleton]
    simp [col2_rowLen 0 (by omega), col2_rowLen 1 (by omega), col2_colLen, quantumInt]
  by_cases h2 : quantumInt x N 2 = 0
  · rw [youngIdempotent_eq_zero x N col2 (by rw [hhook, h2])]
    exact IsIdempotentElem.zero
  · have hcard : col2.cells.card = 2 := by rw [col2_cells]; rfl
    rw [youngIdempotent_col2 x N h2, jonesWenzl_two x N _ hcard ⟨0, by rw [hcard]; omega⟩]
    have hX : (x : k) ≠ 0 := x.ne_zero
    have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hX
    rw [quantumInt_two] at h2 ⊢
    have h3 : ((x : k) ^ N) ^ 2 + 1 ≠ 0 := fun h => h2 (by field_simp; linear_combination h)
    have hz : ((x ^ (1 - (N : ℤ)) : kˣ) : k) = (x : k) * ((x : k) ^ N)⁻¹ := by
      rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ hX, zpow_one, zpow_natCast, div_eq_mul_inv]
    refine isIdempotentElem_smul_one_add x N _ _ _ ?_ ?_
    · simp only [hz, Units.val_inv_eq_inv_val]
      generalize (x : k) ^ N = y at hy h3
      field_simp
    · simp only [hz, Units.val_inv_eq_inv_val]
      generalize (x : k) ^ N = y at hy h3
      field_simp
      ring

/-- For the hook `(2,1)`, `F_{(2,1)} = x^(-N) (1 + x^(N+1) σ₁)`, the symmetriser of the
first row on the points `0` and `1`; the second row has one cell. -/
theorem youngRowSymmetrizer_hook21 (i : Fin (hook21.cells.card - 1)) (hi : i.1 = 0) :
    youngRowSymmetrizer x N hook21 =
      ((x ^ (-(N : ℤ)) : kˣ) : k) • (1 + (x : k) ^ (N + 1) • generator x N _ i) := by
  have hc : hook21.cells.card = 3 := by rw [hook21_cells]; decide
  obtain ⟨a0, ha0⟩ : ∃ a : Fin hook21.cells.card, (a : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a : Fin hook21.cells.card, (a : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a : Fin hook21.cells.card, (a : ℕ) = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have r : ∀ a : Fin hook21.cells.card, a = a0 ∨ a = a1 ∨ a = a2 := fun a => by
    have := a.2
    simp only [Fin.ext_iff, ha0, ha1, ha2]
    omega
  have m : ∀ a, readingCell hook21 a = (0, 0) ∨ readingCell hook21 a = (0, 1) ∨
      readingCell hook21 a = (1, 0) := fun a => by
    have := readingCell_mem hook21 a
    rw [hook21_cells] at this
    simpa using this
  have lt : ∀ {a b : Fin hook21.cells.card}, a < b →
      toLex (readingCell hook21 a) < toLex (readingCell hook21 b) := fun h =>
    lt_of_le_of_ne (readingCell_le _ h.le)
      fun e => h.ne (readingCell_injective _ (toLex.injective e))
  have key : ∀ p0 p1 p2 : ℕ × ℕ, (p0 = (0, 0) ∨ p0 = (0, 1) ∨ p0 = (1, 0)) →
      (p1 = (0, 0) ∨ p1 = (0, 1) ∨ p1 = (1, 0)) → (p2 = (0, 0) ∨ p2 = (0, 1) ∨ p2 = (1, 0)) →
      toLex p0 < toLex p1 → toLex p1 < toLex p2 → p0 = (0, 0) ∧ p1 = (0, 1) ∧ p2 = (1, 0) := by
    rintro p0 p1 p2 (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) <;> decide
  obtain ⟨v0, v1, v2⟩ := key _ _ _ (m a0) (m a1) (m a2)
    (lt (Fin.lt_def.2 (by omega))) (lt (Fin.lt_def.2 (by omega)))
  have n01 : a0 ≠ a1 := fun h => by rw [Fin.ext_iff] at h; omega
  have n02 : a0 ≠ a2 := fun h => by rw [Fin.ext_iff] at h; omega
  have n12 : a1 ≠ a2 := fun h => by rw [Fin.ext_iff] at h; omega
  have rl : ∀ c, (readingCell hook21 c).1 = if c = a2 then 1 else 0 := fun c => by
    rcases r c with rfl | rfl | rfl <;> simp [v0, v1, v2, n02, n12]
  have hfilter : (univ.filter fun π : Equiv.Perm (Fin hook21.cells.card) =>
      ∀ a, (readingCell hook21 (π a)).1 = (readingCell hook21 a).1) = {1, Equiv.swap a0 a1} := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, rl]
    constructor
    · intro h
      have h2 : π a2 = a2 := by
        have := h a2
        by_contra hne
        simp [hne] at this
      have h0 : π a0 ≠ a2 := fun e => by
        have := h a0
        simp [e, n02] at this
      have h1 : π a1 ≠ a2 := fun e => by
        have := h a1
        simp [e, n12] at this
      have i01 : π a0 ≠ π a1 := fun e => n01 (π.injective e)
      rcases r (π a0) with e0 | e0 | e0
      · left
        have e1 : π a1 = a1 := by
          rcases r (π a1) with e | e | e
          · exact absurd (e0.trans e.symm) i01
          · exact e
          · exact absurd e h1
        ext c
        rcases r c with rfl | rfl | rfl <;> simp [e0, e1, h2]
      · right
        have e1 : π a1 = a0 := by
          rcases r (π a1) with e | e | e
          · exact e
          · exact absurd (e0.trans e.symm) i01
          · exact absurd e h1
        ext c
        rcases r c with rfl | rfl | rfl <;>
          simp [e0, e1, h2, Equiv.swap_apply_of_ne_of_ne n02.symm n12.symm]
      · exact absurd e0 h0
    · rintro (rfl | rfl) <;> intro c <;> rcases r c with rfl | rfl | rfl <;>
        simp [Equiv.swap_apply_of_ne_of_ne n02.symm n12.symm, n02, n12]
  have hτ : permBraid x N _ (Equiv.swap a0 a1) = generator x N _ i :=
    permBraid_swap_adj x N i a0 a1 (by omega) (by omega)
  have hℓ : permLength (Equiv.swap a0 a1) = 1 := permLength_swap_adj i a0 a1 (by omega) (by omega)
  have hrow0 : hook21.rowLen 0 = 2 :=
    le_antisymm
      (not_lt.1 fun h => by
        have := (mem_cells _).2 (mem_iff_lt_rowLen.2 h); rw [hook21_cells] at this; simp at this)
      (mem_iff_lt_rowLen.1 ((mem_cells _).1 (by rw [hook21_cells]; simp)))
  have hrow1 : hook21.rowLen 1 = 1 :=
    le_antisymm
      (not_lt.1 fun h => by
        have := (mem_cells _).2 (mem_iff_lt_rowLen.2 h); rw [hook21_cells] at this; simp at this)
      (mem_iff_lt_rowLen.1 ((mem_cells _).1 (by rw [hook21_cells]; simp)))
  have hcol0 : hook21.colLen 0 = 2 :=
    le_antisymm
      (not_lt.1 fun h => by
        have := (mem_cells _).2 (mem_iff_lt_colLen.2 h); rw [hook21_cells] at this; simp at this)
      (mem_iff_lt_colLen.1 ((mem_cells _).1 (by rw [hook21_cells]; simp)))
  have h1 : (1 : Equiv.Perm (Fin hook21.cells.card)) ≠ Equiv.swap a0 a1 := fun e => by
    have := congrArg (fun π : Equiv.Perm (Fin hook21.cells.card) => π a0) e
    simp at this
    exact n01 this
  rw [youngRowSymmetrizer, hfilter, sum_pair h1, hτ, hℓ, permLength_one, permBraid_one, hcol0,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, hrow0, hrow1]
  simp

/-- The quantum hook number of the hook `(2,1)` is `[3][1][1] = [3]`. -/
theorem hookNumber_hook21 : hookNumber x N hook21 = quantumInt x N 3 := by
  have hrow0 : hook21.rowLen 0 = 2 :=
    le_antisymm
      (not_lt.1 fun h => by
        have := (mem_cells _).2 (mem_iff_lt_rowLen.2 h); rw [hook21_cells] at this; simp at this)
      (mem_iff_lt_rowLen.1 ((mem_cells _).1 (by rw [hook21_cells]; simp)))
  have hrow1 : hook21.rowLen 1 = 1 :=
    le_antisymm
      (not_lt.1 fun h => by
        have := (mem_cells _).2 (mem_iff_lt_rowLen.2 h); rw [hook21_cells] at this; simp at this)
      (mem_iff_lt_rowLen.1 ((mem_cells _).1 (by rw [hook21_cells]; simp)))
  have hcol0 : hook21.colLen 0 = 2 :=
    le_antisymm
      (not_lt.1 fun h => by
        have := (mem_cells _).2 (mem_iff_lt_colLen.2 h); rw [hook21_cells] at this; simp at this)
      (mem_iff_lt_colLen.1 ((mem_cells _).1 (by rw [hook21_cells]; simp)))
  have hcol1 : hook21.colLen 1 = 1 :=
    le_antisymm
      (not_lt.1 fun h => by
        have := (mem_cells _).2 (mem_iff_lt_colLen.2 h); rw [hook21_cells] at this; simp at this)
      (mem_iff_lt_colLen.1 ((mem_cells _).1 (by rw [hook21_cells]; simp)))
  rw [hookNumber, hook21_cells, prod_insert (by simp), prod_insert (by simp), prod_singleton]
  simp [hrow0, hrow1, hcol0, hcol1, quantumInt]

/-- The Young idempotent of the hook `(2,1)`, the first diagram whose column reading is not the
row reading: `y_{(2,1)} = [3]⁻¹ · x^(-N) (1 + x^(N+1) σ₁) · x^N σ₂ (1 − x^(1−N) σ₁) σ₂⁻¹`.  The
symmetriser of the row stands on the points `0, 1`; the antisymmetriser of the first column,
whose cells are the points `0, 2`, is the antisymmetriser on the points `0, 1` conjugated by
`σ₂`, which stands on its left and `σ₂⁻¹` on its right. -/
theorem youngIdempotent_hook21 (i j : Fin (hook21.cells.card - 1)) (hi : i.1 = 0)
    (hj : j.1 = 1) :
    youngIdempotent x N hook21 = (quantumInt x N 3)⁻¹ •
      ((((x ^ (-(N : ℤ)) : kˣ) : k) • (1 + (x : k) ^ (N + 1) • generator x N _ i)) *
        ((x : k) ^ N • (generator x N _ j *
          (1 + (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) • generator x N _ i) *
            Ring.inverse (generator x N _ j)))) := by
  rw [youngIdempotent, youngQuasiIdempotent, hookNumber_hook21,
    youngRowSymmetrizer_hook21 x N i hi, youngColumnAntisymmetrizer_hook21 x N i j hi hj]
/-! ### The hook `(2,1)` against the source's law

The hook is the first diagram whose column part is conjugated.  The tests below check the
definition there against mathematics and not against its own formula: the source's law
`ỹ_λ² = [hl(λ)] ỹ_λ` holds, so `y_{(2,1)}` is an idempotent; both one-dimensional characters of
the Hecke algebra kill it; and in the two-dimensional representation of the Hecke algebra on
three strands it is a projection of rank one.  The general facts on three strands are in
`Canon.Lemmas.Hecke.ThreeStrands`. -/

/-- The hook `(2,1)` has three cells. -/
theorem hook21_card : hook21.cells.card = 3 := by rw [hook21_cells]; decide

/-- The two generators of the Hecke algebra on the three points of the hook. -/
theorem exists_generators_hook21 :
    ∃ i j : Fin (hook21.cells.card - 1), i.1 = 0 ∧ j.1 = 1 :=
  ⟨⟨0, by rw [hook21_card]; omega⟩, ⟨1, by rw [hook21_card]; omega⟩, rfl, rfl⟩

/-- The source's law at the hook `(2,1)`: `ỹ_λ² = [hl(λ)] ỹ_λ` with `ỹ_λ = F_λ G_λ`, for every
parameter.  The factor is the product `[3][1][1]` of the quantum hook lengths. -/
theorem youngQuasiIdempotent_hook21_mul_self :
    youngQuasiIdempotent x N hook21 * youngQuasiIdempotent x N hook21 =
      hookNumber x N hook21 • youngQuasiIdempotent x N hook21 := by
  obtain ⟨i, j, hi, hj⟩ := exists_generators_hook21
  rw [youngQuasiIdempotent, youngRowSymmetrizer_hook21 x N i hi,
    youngColumnAntisymmetrizer_hook21 x N i j hi hj, hookNumber_hook21]
  exact hook_mul_self x N i j (by omega)

/-- So the Young idempotent of the hook `(2,1)` is an idempotent, for every parameter (it is `0`
where `[3] = 0`). -/
theorem isIdempotentElem_youngIdempotent_hook21 :
    IsIdempotentElem (youngIdempotent x N hook21) := by
  by_cases h : hookNumber x N hook21 = 0
  · rw [youngIdempotent_eq_zero x N _ h]
    exact IsIdempotentElem.zero
  · rw [IsIdempotentElem, youngIdempotent, smul_mul_smul_comm,
      youngQuasiIdempotent_hook21_mul_self, smul_smul, mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- The Young idempotent of the hook in the basis of the reduced words:
`[3] y_{(2,1)} = 1 + x^(N+1) σ₁ − x^(2-2N) σ₂ σ₁ − x^(3-N) σ₁ σ₂ σ₁`. -/
theorem youngIdempotent_hook21_eq_words (i j : Fin (hook21.cells.card - 1)) (hi : i.1 = 0)
    (hj : j.1 = 1) :
    youngIdempotent x N hook21 = (quantumInt x N 3)⁻¹ •
      (1 + ((x : k) * (x : k) ^ N) • generator x N _ i -
        ((x : k) ^ 2 * ((x : k) ^ N)⁻¹ ^ 2) • (generator x N _ j * generator x N _ i) -
          ((x : k) ^ 3 * ((x : k) ^ N)⁻¹) •
            (generator x N _ i * (generator x N _ j * generator x N _ i))) := by
  rw [youngIdempotent_hook21 x N i j hi hj, hook_eq x N i j (by omega)]

/-- In the two-dimensional representation of the Hecke algebra on three strands, the Young
idempotent of the hook `(2,1)` is `[3]⁻¹` times the matrix with the rows `(y⁻², y²)` and
`(y⁻⁴ + y⁻², 1 + y²)`, where `y = x ^ N`. -/
theorem hookRep_youngIdempotent_hook21 :
    hookRep x N (hook21_card.trans_le (by norm_num)) (youngIdempotent x N hook21) = (quantumInt x N 3)⁻¹ •
      !![((x : k) ^ N)⁻¹ ^ 2, ((x : k) ^ N) ^ 2;
        ((x : k) ^ N)⁻¹ ^ 4 + ((x : k) ^ N)⁻¹ ^ 2, 1 + ((x : k) ^ N) ^ 2] := by
  obtain ⟨i, j, hi, hj⟩ := exists_generators_hook21
  rw [youngIdempotent_hook21 x N i j hi hj, map_smul, hookRep_hook x N _ i j hi hj]

/-- The Young idempotent of the hook `(2,1)` is not zero where `[3] ≠ 0`: the column part is
gathered onto the right points.  (Without the conjugation the symmetriser of the row would meet
the antisymmetriser of the same two points, and the product would vanish.) -/
theorem youngIdempotent_hook21_ne_zero (h3 : quantumInt x N 3 ≠ 0) :
    youngIdempotent x N hook21 ≠ 0 := fun h => by
  have h01 := congrFun (congrFun (hookRep_youngIdempotent_hook21 x N) 0) 1
  rw [h, map_zero] at h01
  simp at h01
  exact h3 h01

/-- In the two-dimensional representation the Young idempotent of the hook `(2,1)` has trace
`1` where `[3] ≠ 0`: with `isIdempotentElem_youngIdempotent_hook21` it is a projection of rank
one, as the idempotent of the two-dimensional irreducible representation must be. -/
theorem trace_hookRep_youngIdempotent_hook21 (h3 : quantumInt x N 3 ≠ 0) :
    (hookRep x N (hook21_card.trans_le (by norm_num)) (youngIdempotent x N hook21)).trace = 1 := by
  rw [hookRep_youngIdempotent_hook21, Matrix.trace_smul, Matrix.trace_fin_two_of, smul_eq_mul]
  rw [quantumInt_three] at h3 ⊢
  rw [show ((x : k) ^ N)⁻¹ ^ 2 + (1 + ((x : k) ^ N) ^ 2) =
    ((x : k) ^ N) ^ 2 + 1 + ((x : k) ^ N)⁻¹ ^ 2 by ring]
  exact inv_mul_cancel₀ h3

/-- Both one-dimensional characters of the Hecke algebra kill the Young idempotent of the hook
`(2,1)`: it is orthogonal to the idempotents of the row `(3)` and of the column `(1,1,1)`. -/
theorem charAt_youngIdempotent_hook21 (c : kˣ)
    (hc : (x : k) * c - (x : k)⁻¹ * (c : k)⁻¹ = (x : k) ^ N - ((x : k) ^ N)⁻¹) :
    charAt x N c hc _ (youngIdempotent x N hook21) = 0 := by
  obtain ⟨i, j, hi, hj⟩ := exists_generators_hook21
  have hx : (x : k) ≠ 0 := x.ne_zero
  have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hx
  have hc0 : (c : k) ≠ 0 := c.ne_zero
  have e1 : ((x ^ (-(N : ℤ)) : kˣ) : k) = ((x : k) ^ N)⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast]
  have e2 : ((x ^ (1 - (N : ℤ)) : kˣ) : k) = (x : k) * ((x : k) ^ N)⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ hx, zpow_one, zpow_natCast, div_eq_mul_inv]
  have hyy : (x : k) ^ N * ((x : k) ^ N)⁻¹ = 1 := mul_inv_cancel₀ hy
  have hcc : (c : k) * (c : k)⁻¹ = 1 := mul_inv_cancel₀ hc0
  have hc2 : (x : k) ^ 2 * (c : k) ^ 2 - 1 = (x : k) * c * ((x : k) ^ N - ((x : k) ^ N)⁻¹) := by
    rw [← hc]
    field_simp
  have hinv : charAt x N c hc _ (Ring.inverse (generator x N _ j)) = (c : k)⁻¹ := by
    rw [inverse_generator, map_sub, map_smul, map_smul, map_one, charAt_generator, smul_eq_mul,
      smul_eq_mul, mul_one, ← hc]
    field_simp
    ring
  rw [youngIdempotent_hook21 x N i j hi hj, map_smul, map_mul, map_smul, map_smul, map_mul,
    map_mul, map_add, map_add, map_one, map_smul, map_smul, charAt_generator, charAt_generator,
    hinv, e1, e2, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, pow_succ']
  have key : (1 + (x : k) * (x : k) ^ N * c) * (1 + -((x : k) * ((x : k) ^ N)⁻¹) * c) = 0 := by
    linear_combination (-1 : k) * hc2 + (-((x : k) ^ 2 * (c : k) ^ 2)) * hyy
  have : ((x : k) ^ N)⁻¹ * (1 + (x : k) * (x : k) ^ N * c) *
      ((x : k) ^ N * ((c : k) * (1 + -((x : k) * ((x : k) ^ N)⁻¹) * c) * (c : k)⁻¹)) =
      ((x : k) ^ N * ((x : k) ^ N)⁻¹) * ((c : k) * (c : k)⁻¹) *
        ((1 + (x : k) * (x : k) ^ N * c) * (1 + -((x : k) * ((x : k) ^ N)⁻¹) * c)) := by
    ring
  rw [this, key, mul_zero, mul_zero]

/-! ### The four-cell diagram `(2,1,1)`

The column reading of `(2,1,1)` lists the points `0, 2, 3, 1`: a cycle of length three, not an
involution, so here the direction of the column reading matters.  The source's law
`ỹ_λ² = [hl(λ)] ỹ_λ` holds there with `[hl(λ)] = [4][2]` (`Canon.Lemmas.Hecke.Hook211`), so
`y_{(2,1,1)}` is an idempotent; and it dies in the two-dimensional representation of the Hecke
algebra on four strands, the irreducible representation of the other shape `(2,2)`. -/

/-- A Young idempotent is an idempotent as soon as the source's law `ỹ_λ² = [hl(λ)] ỹ_λ` holds
for its diagram (where `[hl(λ)] = 0` it is `0`). -/
theorem isIdempotentElem_youngIdempotent_of_mul_self (μ : YoungDiagram)
    (h : youngQuasiIdempotent x N μ * youngQuasiIdempotent x N μ =
      hookNumber x N μ • youngQuasiIdempotent x N μ) :
    IsIdempotentElem (youngIdempotent x N μ) := by
  by_cases h0 : hookNumber x N μ = 0
  · rw [youngIdempotent_eq_zero x N _ h0]
    exact IsIdempotentElem.zero
  · rw [IsIdempotentElem, youngIdempotent, smul_mul_smul_comm, h, smul_smul, mul_assoc,
      inv_mul_cancel₀ h0, mul_one]

/-- The Young idempotent of the four-cell diagram `(2,1,1)` is an idempotent, for every
parameter: the source's law holds there.  With the column reading in the other direction the
product `F_λ G_λ` is not a quasi-idempotent. -/
theorem isIdempotentElem_youngIdempotent_hook211 :
    IsIdempotentElem (youngIdempotent x N Hook211.hook211) :=
  isIdempotentElem_youngIdempotent_of_mul_self x N _
    (Hook211.youngQuasiIdempotent_hook211_mul_self x N)

/-- The Young idempotent of `(2,1,1)` is not zero where `[hl(λ)] = [4][2] ≠ 0`: it is a non-zero
idempotent there. -/
theorem youngIdempotent_hook211_ne_zero (h : hookNumber x N Hook211.hook211 ≠ 0) :
    youngIdempotent x N Hook211.hook211 ≠ 0 := fun h0 => by
  have h2 : quantumInt x N 2 ≠ 0 := fun e =>
    h (by rw [Hook211.hookNumber_hook211, e, mul_zero])
  refine Hook211.youngQuasiIdempotent_hook211_ne_zero x N h2 ?_
  have := congrArg (hookNumber x N Hook211.hook211 • ·) h0
  simpa only [youngIdempotent, smul_smul, mul_inv_cancel₀ h, one_smul, smul_zero] using this

/-- The Young idempotent of `(2,1,1)` is zero in the two-dimensional representation of the Hecke
algebra on four strands, the irreducible representation of shape `(2,2)`: the antisymmetriser
of the three points of the first column is zero there. -/
theorem hookRep_youngIdempotent_hook211 :
    hookRep x N Hook211.card_hook211.le (youngIdempotent x N Hook211.hook211) = 0 := by
  have hc := Hook211.card_hook211
  have hx : (x : k) ≠ 0 := x.ne_zero
  have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hx
  have e2 : ((x ^ (1 - (N : ℤ)) : kˣ) : k) = (x : k) * ((x : k) ^ N)⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ hx, zpow_one, zpow_natCast, div_eq_mul_inv]
  obtain ⟨i, hi⟩ : ∃ i : Fin (Hook211.hook211.cells.card - 1), i.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin (Hook211.hook211.cells.card - 1), j.1 = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin (Hook211.hook211.cells.card - 1), l.1 = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have key : (1 : Matrix (Fin 2) (Fin 2) k) +
      (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) • hookMatrixFst x N +
      (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) • hookMatrixSnd x N +
      (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) ^ 2 • (hookMatrixFst x N * hookMatrixSnd x N) +
      (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) ^ 2 • (hookMatrixSnd x N * hookMatrixFst x N) +
      (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) ^ 3 •
        (hookMatrixFst x N * (hookMatrixSnd x N * hookMatrixFst x N)) = 0 := by
    rw [e2]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hookMatrixFst, hookMatrixSnd] <;> field_simp <;> ring
  rw [youngIdempotent, youngQuasiIdempotent,
    Hook211.youngColumnAntisymmetrizer_hook211 x N i j l hi hj hl]
  simp only [map_smul, map_mul, map_add, map_one, hookRep_generator_fst x N _ i hi,
    hookRep_generator_snd x N _ j hj, key, smul_zero, mul_zero, zero_mul]

/-! ### `Γ_{N,K}` at the root of unity

The source closes its account of `Γ_{N,K}` with `[hl(λ)] ≠ 0` for every `λ ∈ Γ_{N,K}` at
`q = e ^ (2 π i / (N + K))`: the quantum integers `[j]`, `1 ≤ j < N + K`, are invertible there and
every hook length of such a diagram lies in that range.  Here `q = x ^ (2 N)`. -/

/-- `[j] x ^ (N (j - 1)) = 1 + q + ⋯ + q ^ (j - 1)` with `q = x ^ (2 N)`. -/
theorem quantumInt_mul_pow (j : ℕ) :
    quantumInt x N j * (x : k) ^ (N * (j - 1)) = ∑ i ∈ range j, ((x : k) ^ (2 * N)) ^ i := by
  rw [quantumInt, Finset.sum_mul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by have := Finset.mem_range.1 hi; omega⟩
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  have h1 : i + 1 + d - 1 - i = d := by omega
  have h2 : i + 1 + d - 1 = i + d := by omega
  rw [h1, h2]
  push_cast
  ring

/-- Where `q = x ^ (2 N)` is a primitive `m`-th root of unity, `[j] ≠ 0` for `0 < j < m`. -/
theorem quantumInt_ne_zero_of_isPrimitiveRoot {m j : ℕ}
    (hq : IsPrimitiveRoot ((x : k) ^ (2 * N)) m) (hj : 0 < j) (hjm : j < m) :
    quantumInt x N j ≠ 0 := fun h => by
  have h1 := quantumInt_mul_pow x N j
  rw [h, zero_mul] at h1
  have h2 : ((x : k) ^ (2 * N)) ^ j = 1 := by
    have := mul_geom_sum ((x : k) ^ (2 * N)) j
    rw [← h1, mul_zero] at this
    exact sub_eq_zero.1 this.symm
  have := Nat.le_of_dvd hj ((hq.pow_eq_one_iff_dvd j).1 h2)
  omega

/-- Where `q = x ^ (2 N)` is a primitive `m`-th root of unity, `m ≥ 2`, the quantum integer
`[m]` is zero. -/
theorem quantumInt_eq_zero_of_isPrimitiveRoot {m : ℕ}
    (hq : IsPrimitiveRoot ((x : k) ^ (2 * N)) m) (hm : 2 ≤ m) : quantumInt x N m = 0 := by
  have h1 := quantumInt_mul_pow x N m
  have h2 := mul_geom_sum ((x : k) ^ (2 * N)) m
  rw [hq.pow_eq_one, sub_self] at h2
  have h3 : (x : k) ^ (2 * N) - 1 ≠ 0 := sub_ne_zero.2 (hq.ne_one (by omega))
  rw [(mul_eq_zero.1 h2).resolve_left h3] at h1
  exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ x.ne_zero)

/-- The hook number of a diagram of `Γ_{N,K}` is not zero where `q = x ^ (2 N)` is a primitive
`(N + K)`-th root of unity: every hook length of the diagram is at least `1` and less than
`N + K`. -/
theorem hookNumber_ne_zero_of_mem_admissible {K : ℕ} {μ : YoungDiagram} (hμ : μ ∈ admissible N K)
    (hq : IsPrimitiveRoot ((x : k) ^ (2 * N)) (N + K)) : hookNumber x N μ ≠ 0 := by
  rw [hookNumber, Finset.prod_ne_zero_iff]
  rintro ⟨i, j⟩ hc
  have hc' : (i, j) ∈ μ := (mem_cells _).1 hc
  have h1 : i < μ.colLen j := mem_iff_lt_colLen.1 hc'
  have h2 : j < μ.rowLen i := mem_iff_lt_rowLen.1 hc'
  have h3 : μ.colLen j ≤ μ.colLen 0 := μ.colLen_anti 0 j (Nat.zero_le j)
  have h4 : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le i)
  have h5 := hμ.1
  have h6 := hμ.2
  exact quantumInt_ne_zero_of_isPrimitiveRoot x N hq (by simp only; omega) (by simp only; omega)

/-- The `2 N`-th power of the source's `q ^ (1 / (2 N)) = e ^ (2 π i / (2 N (N + K)))` is `q`, a
primitive `(N + K)`-th root of unity. -/
theorem isPrimitiveRoot_andersenUenoParameter {N K : ℕ} (hN : 0 < N) :
    IsPrimitiveRoot (((andersenUenoParameter N K : ℂˣ) : ℂ) ^ (2 * N)) (N + K) := by
  have h := (Complex.isPrimitiveRoot_exp (2 * N * (N + K)) (by positivity)).pow
    (a := 2 * N) (b := N + K) (by positivity) rfl
  have e : (((2 * N * (N + K) : ℕ) : ℂ)) = 2 * (N : ℂ) * ((K : ℂ) + N) := by
    push_cast; ring
  rwa [e] at h

/-- At the source's root of unity the hook number of every diagram of `Γ_{N,K}` is not zero. -/
theorem hookNumber_andersenUenoParameter_ne_zero {N K : ℕ} (hN : 0 < N) {μ : YoungDiagram}
    (hμ : μ ∈ admissible N K) : hookNumber (andersenUenoParameter N K) N μ ≠ 0 :=
  hookNumber_ne_zero_of_mem_admissible _ N hμ (isPrimitiveRoot_andersenUenoParameter hN)

/-- So the Young idempotent of a diagram of `Γ_{N,K}` at the source's root of unity is given by
the source's formula `[hl(λ)] y_λ = F_λ G_λ`: the default is not used there. -/
theorem hookNumber_smul_youngIdempotent_of_mem_admissible {N K : ℕ} (hN : 0 < N)
    {μ : YoungDiagram} (hμ : μ ∈ admissible N K) :
    hookNumber (andersenUenoParameter N K) N μ • youngIdempotent (andersenUenoParameter N K) N μ =
      youngQuasiIdempotent (andersenUenoParameter N K) N μ :=
  hookNumber_smul_youngIdempotent _ N μ (hookNumber_andersenUenoParameter_ne_zero hN hμ)

/-- Outside `Γ_{N,K}` the hook number can vanish: `(2,1)` is not in `Γ_{2,1}`, and
`[hl] = [3] = 0` at the source's root of unity for `N = 2`, `K = 1`, where `q` is a primitive
cube root of unity. -/
theorem hookNumber_andersenUenoParameter_hook21 :
    hook21 ∉ admissible 2 1 ∧ hookNumber (andersenUenoParameter 2 1) 2 hook21 = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have := ((mem_admissible_iff_forall_mem_cells 2 1 (by norm_num) hook21).1 h (0, 1)
      (by rw [hook21_cells]; simp)).2
    simp at this
  · rw [hookNumber_hook21]
    exact quantumInt_eq_zero_of_isPrimitiveRoot _ 2
      (isPrimitiveRoot_andersenUenoParameter (by norm_num)) (by norm_num)

/-! ### The default at `q = -1` -/

end HeckeAlgebra

