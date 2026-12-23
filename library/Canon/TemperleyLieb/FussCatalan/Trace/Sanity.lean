/-
Tests for the trace, the reflection, the inclusions and the generators of the Fuss–Catalan
algebras.
-/
import Canon.TemperleyLieb.FussCatalan.Trace
import Canon.TemperleyLieb.MarkovTrace
import Canon.Lemmas.TemperleyLieb.FussCatalan
import Canon.Lemmas.TemperleyLieb.FussCatalanCount
import Canon.Lemmas.TemperleyLieb.ColouredStack
import Canon.Lemmas.TemperleyLieb.MarkovTrace
import Canon.Lemmas.TemperleyLieb.FussCatalan.BlockGenerators
import Canon.Lemmas.TemperleyLieb.FussCatalan.GramExponent
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the trace and the generators of the Fuss–Catalan algebras

With one loop value for all the colours the trace is the Markov trace of the Temperley–Lieb
algebra.  With two colours and the loop values `2` and `3` the trace is computed on the
generators of two and three blocks; the values separate the two colours and the two generators.
The generators satisfy the relations of Bisch–Jones there, the reflection is conjugate linear
and reverses a product, and the Gram matrix of two blocks has the loop counts of the pictures.
-/

namespace TemperleyLiebB.FussCatalanTraceSanity

open TemperleyLiebB FussCatalan

universe u

variable {K : Type u} [CommRing K] {k : ℕ} [NeZero k]

/-- The diagrams on two blocks: the generator with the inner arcs alone. -/
abbrev dF : ColouredDiagram (colour 2) (2 * 2) (2 * 2) :=
  ColouredDiagram.cast (by rfl : 1 + (1 + 1) + 1 = 2 * 2) (by rfl : 1 + (1 + 1) + 1 = 2 * 2)
    ⟨_, isColoured_blockDiagram (k := 2) (j := 1) (r := 1) le_rfl one_le_two 1⟩

/-- The diagrams on two blocks: the generator with two nested arcs. -/
abbrev dE : ColouredDiagram (colour 2) (2 * 2) (2 * 2) :=
  ColouredDiagram.cast (by rfl : 0 + (2 + 2) + 0 = 2 * 2) (by rfl : 0 + (2 + 2) + 0 = 2 * 2)
    ⟨_, isColoured_blockDiagram (k := 2) (j := 1) (r := 2) le_rfl le_rfl 0⟩

/-- The identity diagram on two blocks. -/
abbrev dI : ColouredDiagram (colour 2) (2 * 2) (2 * 2) :=
  ColouredDiagram.id (colour 2) (2 * 2)

/-- The diagram on three blocks with the inner arcs at the second boundary. -/
abbrev dF' : ColouredDiagram (colour 2) (3 * 2) (3 * 2) :=
  ColouredDiagram.cast (by rfl : 3 + (1 + 1) + 1 = 3 * 2) (by rfl : 3 + (1 + 1) + 1 = 3 * 2)
    ⟨_, isColoured_blockDiagram (k := 2) (j := 2) (r := 1) one_le_two one_le_two 1⟩

/-- The diagram on three blocks with two nested arcs at the first boundary. -/
abbrev dE₁ : ColouredDiagram (colour 2) (3 * 2) (3 * 2) :=
  ColouredDiagram.cast (by rfl : 0 + (2 + 2) + 2 = 3 * 2) (by rfl : 0 + (2 + 2) + 2 = 3 * 2)
    ⟨_, isColoured_blockDiagram (k := 2) (j := 1) (r := 2) le_rfl le_rfl 2⟩

/-- The diagram on three blocks with two nested arcs at the second boundary. -/
abbrev dE₂ : ColouredDiagram (colour 2) (3 * 2) (3 * 2) :=
  ColouredDiagram.cast (by rfl : 2 + (2 + 2) + 0 = 3 * 2) (by rfl : 2 + (2 + 2) + 0 = 3 * 2)
    ⟨_, isColoured_blockDiagram (k := 2) (j := 2) (r := 2) one_le_two le_rfl 0⟩

/-! ### Diagrams -/

/-- The generator with the inner arcs alone is the generator diagram on the middle two places. -/
theorem dF_eq : dF.1 = (Diagram.cupCap 1 (by norm_num) : Diagram (2 * 2) (2 * 2)) := by
  decide +kernel

/-- The generator with nested arcs joins the places `0, 3` and the places `1, 2` of each edge. -/
theorem dE_eq : dE.1 = FussCatalan.nest := by decide +kernel

/-- At the second boundary of three blocks the inner arcs join the places `3` and `4`. -/
theorem dF'_eq : dF'.1 = (Diagram.cupCap 3 (by norm_num) : Diagram (3 * 2) (3 * 2)) := by
  decide +kernel

/-- The three admissible diagrams of two blocks are different. -/
theorem diagrams_two_ne : dI ≠ dF ∧ dI ≠ dE ∧ dF ≠ dE := by decide +kernel

/-! ### The trace -/

/-- The trace of a diagram is the product of the loop values of the closed curves. -/
theorem markovTrace_basis (a : Fin k → K) (n : ℕ)
    (D : ColouredDiagram (colour k) (n * k) (n * k)) :
    FussCatalan.markovTrace a n (basis K a n D) =
      ∏ i, a i ^ D.1.colouredClosureLoops (colour k) i :=
  (basis K a n).constr_basis K _ D

/-- The loops of all colours together are the loops of the closure. -/
theorem sum_colouredClosureLoops {m : ℕ} (D : Diagram m m) :
    ∑ i, D.colouredClosureLoops (colour k) i = D.closureLoops := by
  have e : ∀ i : Fin k,
      (Fin.append (fun t : Fin m => decide (colour k t = i)) fun t : Fin m =>
          decide (colour k (Fin.rev t : Fin m) = i)) =
        fun x => decide (Fin.append (fun t : Fin m => colour k t)
          (fun t : Fin m => colour k (Fin.rev t : Fin m)) x = i) := fun i => by
    funext x
    induction x using Fin.addCases with
    | left t => rw [Fin.append_left, Fin.append_left]
    | right t => rw [Fin.append_right, Fin.append_right]
  simp only [Diagram.colouredClosureLoops, e, Finset.sum_add_distrib, sum_markedLoops]
  rfl

/-- With one loop value for all colours the trace is the Markov trace of the Temperley–Lieb
algebra. -/
theorem markovTrace_const (δ : K) (n : ℕ) (x : FussCatalan K (fun _ : Fin k => δ) n) :
    FussCatalan.markovTrace (fun _ : Fin k => δ) n x =
      TemperleyLiebB.markovTrace K δ (n * k) (toTL K k δ n x) := by
  have h : FussCatalan.markovTrace (fun _ : Fin k => δ) n =
      (TemperleyLiebB.markovTrace K δ (n * k)).comp (toTL K k δ n).toLinearMap :=
    (basis K _ n).ext fun D => by
      rw [markovTrace_basis, LinearMap.comp_apply, AlgHom.toLinearMap_apply, toTL_basis,
        TL.basis_apply, Finset.prod_pow_eq_pow_sum, sum_colouredClosureLoops]
      exact ((TemperleyLiebB.markovTrace_single D.1 (1 : K)).trans (one_mul _)).symm
  exact LinearMap.congr_fun h x

/-- The closures of the identity and of the two generators of two blocks: `(2, 2)`, `(2, 1)` and
`(1, 1)` loops of the two colours. -/
theorem closure_two :
    (dI.1.colouredClosureLoops (colour 2) 0, dI.1.colouredClosureLoops (colour 2) 1) = (2, 2) ∧
      (dF.1.colouredClosureLoops (colour 2) 0, dF.1.colouredClosureLoops (colour 2) 1) = (2, 1) ∧
      (dE.1.colouredClosureLoops (colour 2) 0, dE.1.colouredClosureLoops (colour 2) 1) =
        (1, 1) := by
  decide +kernel

/-- With the loop values `2` and `3` the trace of two blocks is `36`, `12` and `6` on the
identity and on the two generators. -/
theorem markovTrace_two :
    FussCatalan.markovTrace ![(2 : ℚ), 3] 2 1 = 36 ∧
      FussCatalan.markovTrace ![(2 : ℚ), 3] 2 (blockGen _ 2 1 1 le_rfl one_lt_two one_le_two) = 12 ∧
      FussCatalan.markovTrace ![(2 : ℚ), 3] 2 (blockGen _ 2 1 2 le_rfl one_lt_two le_rfl) = 6 := by
  obtain ⟨hI, hF, hE⟩ := closure_two
  simp only [Prod.mk.injEq] at hI hF hE
  refine ⟨?_, ?_, ?_⟩
  · rw [← basis_id, markovTrace_basis, Fin.prod_univ_two, hI.1, hI.2]; norm_num
  · show FussCatalan.markovTrace _ 2 (basis ℚ _ 2 dF) = _
    rw [markovTrace_basis, Fin.prod_univ_two, hF.1, hF.2]; norm_num
  · show FussCatalan.markovTrace _ 2 (basis ℚ _ 2 dE) = _
    rw [markovTrace_basis, Fin.prod_univ_two, hE.1, hE.2]; norm_num

/-- The second boundary has the first colour: the trace of that generator of three blocks is
`2 ^ 2 * 3 ^ 3`. -/
theorem markovTrace_three :
    FussCatalan.markovTrace ![(2 : ℚ), 3] 3 (blockGen _ 3 2 1 one_le_two (by norm_num) one_le_two) = 108 := by
  have h : (dF'.1.colouredClosureLoops (colour 2) 0,
      dF'.1.colouredClosureLoops (colour 2) 1) = (2, 3) := by decide +kernel
  simp only [Prod.mk.injEq] at h
  show FussCatalan.markovTrace _ 3 (basis ℚ _ 3 dF') = _
  rw [markovTrace_basis, Fin.prod_univ_two, h.1, h.2]; norm_num

/-! ### The generators -/

/-- The generator with the inner arcs squares to the loop value of the second colour times
itself, that with nested arcs to the product of both times itself. -/
theorem blockGen_mul_self (a : Fin 2 → K) :
    blockGen a 2 1 1 le_rfl one_lt_two one_le_two * blockGen a 2 1 1 le_rfl one_lt_two one_le_two =
        a 1 • blockGen a 2 1 1 le_rfl one_lt_two one_le_two ∧
      blockGen a 2 1 2 le_rfl one_lt_two le_rfl * blockGen a 2 1 2 le_rfl one_lt_two le_rfl =
        (a 0 * a 1) • blockGen a 2 1 2 le_rfl one_lt_two le_rfl := by
  have hF : ((dF.1.colouredLoops (colour 2) 0 dF.1, dF.1.colouredLoops (colour 2) 1 dF.1),
      dF.comp dF) = ((0, 1), dF) := by decide +kernel
  have hE : ((dE.1.colouredLoops (colour 2) 0 dE.1, dE.1.colouredLoops (colour 2) 1 dE.1),
      dE.comp dE) = ((1, 1), dE) := by decide +kernel
  simp only [Prod.mk.injEq] at hF hE
  constructor
  · show basis K a 2 dF * basis K a 2 dF = a 1 • basis K a 2 dF
    rw [basis_mul_basis, Fin.prod_univ_two, hF.1.1, hF.1.2, hF.2]; simp
  · show basis K a 2 dE * basis K a 2 dE = (a 0 * a 1) • basis K a 2 dE
    rw [basis_mul_basis, Fin.prod_univ_two, hE.1.1, hE.1.2, hE.2]; simp

/-- The nested generators of neighbouring boundaries satisfy `E₁ E₂ E₁ = E₁`. -/
theorem blockGen_braid (a : Fin 2 → K) :
    blockGen a 3 1 2 le_rfl (by norm_num) le_rfl *
        blockGen a 3 2 2 one_le_two (by norm_num) le_rfl *
        blockGen a 3 1 2 le_rfl (by norm_num) le_rfl =
      blockGen a 3 1 2 le_rfl (by norm_num) le_rfl := by
  have h : ((dE₂.1.colouredLoops (colour 2) 0 dE₁.1, dE₂.1.colouredLoops (colour 2) 1 dE₁.1),
      (dE₁.1.colouredLoops (colour 2) 0 (dE₂.comp dE₁).1,
        dE₁.1.colouredLoops (colour 2) 1 (dE₂.comp dE₁).1),
      dE₁.comp (dE₂.comp dE₁)) = ((0, 0), (0, 0), dE₁) := by decide +kernel
  simp only [Prod.mk.injEq] at h
  show basis K a 3 dE₁ * basis K a 3 dE₂ * basis K a 3 dE₁ = basis K a 3 dE₁
  rw [basis_mul_basis, Fin.prod_univ_two, h.1.1, h.1.2, smul_mul_assoc, basis_mul_basis,
    Fin.prod_univ_two, h.2.1.1, h.2.1.2, h.2.2]
  simp

/-! ### The adjoint -/

/-- The adjoint of a multiple of a diagram is the conjugate multiple of the reflected one. -/
theorem adjoint_smul_basis [StarRing K] (a : Fin k → K) (n : ℕ) (c : K)
    (D : ColouredDiagram (colour k) (n * k) (n * k)) :
    adjoint a n (c • basis K a n D) =
      starRingEnd K c • basis K a n (ColouredDiagram.flip D) := by
  rw [LinearMap.map_smulₛₗ, basis_apply, basis_apply]
  congr 1
  show Finsupp.mapDomain ColouredDiagram.flip
    (Finsupp.mapRange (starRingEnd K) (map_zero _) (Finsupp.single D 1)) = Finsupp.single _ 1
  rw [Finsupp.mapRange_single, map_one, Finsupp.mapDomain_single]

/-- The adjoint conjugates coefficients: that of `i` times the unit is `-i` times it. -/
theorem adjoint_I_smul_one (a : Fin k → ℂ) (n : ℕ) :
    adjoint a n (Complex.I • (1 : FussCatalan ℂ a n)) = -Complex.I • 1 := by
  rw [← basis_id, adjoint_smul_basis, Complex.conj_I]
  congr 2
  exact Subtype.ext (Diagram.flip_id _)

/-- The generators are self-adjoint and the adjoint reverses the order of a product. -/
theorem adjoint_blockGen_mul :
    (ColouredDiagram.flip dF = dF ∧ ColouredDiagram.flip dE₁ = dE₁) ∧
      ColouredDiagram.flip (dE₁.comp dE₂) = dE₂.comp dE₁ ∧ dE₁.comp dE₂ ≠ dE₂.comp dE₁ := by
  decide +kernel

/-- The adjoint of `E₂ E₁` is `E₁ E₂`, not `E₂ E₁`. -/
theorem adjoint_mul_three [StarRing K] (a : Fin 2 → K) :
    adjoint a 3 (blockGen a 3 2 2 one_le_two (by norm_num) le_rfl *
        blockGen a 3 1 2 le_rfl (by norm_num) le_rfl) =
      blockGen a 3 1 2 le_rfl (by norm_num) le_rfl *
        blockGen a 3 2 2 one_le_two (by norm_num) le_rfl := by
  have h : ((dE₁.1.colouredLoops (colour 2) 0 dE₂.1, dE₁.1.colouredLoops (colour 2) 1 dE₂.1),
      (dE₂.1.colouredLoops (colour 2) 0 dE₁.1, dE₂.1.colouredLoops (colour 2) 1 dE₁.1)) =
      ((0, 0), (0, 0)) := by decide +kernel
  simp only [Prod.mk.injEq] at h
  show adjoint a 3 (basis K a 3 dE₂ * basis K a 3 dE₁) = basis K a 3 dE₁ * basis K a 3 dE₂
  rw [basis_mul_basis, basis_mul_basis, Fin.prod_univ_two, Fin.prod_univ_two, h.1.1, h.1.2,
    h.2.1, h.2.2, adjoint_smul_basis, adjoint_blockGen_mul.2.1]
  simp

/-! ### The inclusion -/

/-- The inclusion is unital and takes each generator of two blocks to that of three. -/
theorem incl_two (a : Fin 2 → K) :
    incl a 2 1 = 1 ∧
      incl a 2 (blockGen a 2 1 2 le_rfl one_lt_two le_rfl) =
        blockGen a 3 1 2 le_rfl (by norm_num) le_rfl ∧
      incl a 2 (blockGen a 2 1 2 le_rfl one_lt_two le_rfl *
          blockGen a 2 1 1 le_rfl one_lt_two one_le_two) =
        incl a 2 (blockGen a 2 1 2 le_rfl one_lt_two le_rfl) *
          incl a 2 (blockGen a 2 1 1 le_rfl one_lt_two one_le_two) := by
  let up : ColouredDiagram (colour 2) (2 * 2) (2 * 2) →
      ColouredDiagram (colour 2) (3 * 2) (3 * 2) := fun D =>
    ColouredDiagram.cast (Nat.succ_mul 2 2).symm (Nat.succ_mul 2 2).symm
      ⟨D.1.tensor (Diagram.id 2), D.2.tensor (Diagram.isColoured_id _ _) fun _ => rfl⟩
  have hu : ∀ D, incl a 2 (basis K a 2 D) = basis K a 3 (up D) :=
    fun D => (basis K a 2).constr_basis K _ D
  have h : (up dI = ColouredDiagram.id (colour 2) (3 * 2) ∧ up dE = dE₁) ∧
      up (dF.comp dE) = (up dF).comp (up dE) ∧
      (dF.1.colouredLoops (colour 2) 0 dE.1 = (up dF).1.colouredLoops (colour 2) 0 (up dE).1 ∧
        dF.1.colouredLoops (colour 2) 1 dE.1 = (up dF).1.colouredLoops (colour 2) 1 (up dE).1) := by
    decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · rw [← basis_id, hu, h.1.1, basis_id]
  · show incl a 2 (basis K a 2 dE) = basis K a 3 dE₁
    rw [hu, h.1.2]
  · show incl a 2 (basis K a 2 dE * basis K a 2 dF) =
      incl a 2 (basis K a 2 dE) * incl a 2 (basis K a 2 dF)
    rw [hu, hu, basis_mul_basis, basis_mul_basis, map_smul, hu, h.2.1, Fin.prod_univ_two,
      Fin.prod_univ_two, h.2.2.1, h.2.2.2]

/-! ### The Gram matrix -/

/-- An entry of the Gram matrix: the loops of stacking and of closing, colour by colour. -/
theorem gram_apply (a : Fin k → K) (n : ℕ) (x y : ColouredDiagram (colour k) (n * k) (n * k)) :
    gram a n x y = (∏ i, a i ^ y.1.colouredLoops (colour k) i x.1.flip) *
      ∏ i, a i ^ (y.comp (ColouredDiagram.flip x)).1.colouredClosureLoops (colour k) i := by
  show FussCatalan.markovTrace a n (basis K a n (ColouredDiagram.flip x) * basis K a n y) = _
  rw [basis_mul_basis, map_smul, markovTrace_basis, smul_eq_mul]
  rfl

/-- The Gram matrix of two blocks with loop values `2`, `3`: a diagram with itself gives
`2 ^ 2 * 3 ^ 2`, the two generators give `2 * 3 ^ 2`. -/
theorem gram_two :
    gram ![(2 : ℚ), 3] 2 dI dI = 36 ∧ gram ![(2 : ℚ), 3] 2 dF dF = 36 ∧
      gram ![(2 : ℚ), 3] 2 dE dE = 36 ∧ gram ![(2 : ℚ), 3] 2 dI dF = 12 ∧
      gram ![(2 : ℚ), 3] 2 dI dE = 6 ∧ gram ![(2 : ℚ), 3] 2 dF dE = 18 ∧
      gram ![(2 : ℚ), 3] 2 dE dF = 18 := by
  let c : ColouredDiagram (colour 2) (2 * 2) (2 * 2) →
      ColouredDiagram (colour 2) (2 * 2) (2 * 2) → Fin 2 → ℕ := fun x y i =>
    y.1.colouredLoops (colour 2) i x.1.flip +
      (y.comp (ColouredDiagram.flip x)).1.colouredClosureLoops (colour 2) i
  have hg : ∀ x y : ColouredDiagram (colour 2) (2 * 2) (2 * 2),
      gram ![(2 : ℚ), 3] 2 x y = 2 ^ c x y 0 * 3 ^ c x y 1 := fun x y =>
    (gram_apply _ 2 x y).trans (by
      rw [Fin.prod_univ_two, Fin.prod_univ_two, pow_add, pow_add]
      show (2 : ℚ) ^ _ * 3 ^ _ * ((2 : ℚ) ^ _ * 3 ^ _) = _
      ring)
  have h : (c dI dI 0 = 2 ∧ c dI dI 1 = 2) ∧ (c dF dF 0 = 2 ∧ c dF dF 1 = 2) ∧
      (c dE dE 0 = 2 ∧ c dE dE 1 = 2) ∧ (c dI dF 0 = 2 ∧ c dI dF 1 = 1) ∧
      (c dI dE 0 = 1 ∧ c dI dE 1 = 1) ∧ (c dF dE 0 = 1 ∧ c dF dE 1 = 2) ∧
      (c dE dF 0 = 1 ∧ c dE dF 1 = 2) := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have v : ∀ {x y : ColouredDiagram (colour 2) (2 * 2) (2 * 2)} {p q : ℕ},
      c x y 0 = p ∧ c x y 1 = q → gram ![(2 : ℚ), 3] 2 x y = 2 ^ p * 3 ^ q := fun h =>
    (hg _ _).trans (by rw [h.1, h.2])
  exact ⟨(v h1).trans (by norm_num), (v h2).trans (by norm_num), (v h3).trans (by norm_num),
    (v h4).trans (by norm_num), (v h5).trans (by norm_num), (v h6).trans (by norm_num),
    (v h7).trans (by norm_num)⟩

/-- The Gram matrix reflects the first diagram: the square of the row of `E₁ E₂` on three blocks
gives `2 ^ 3 * 3 ^ 3`, one loop for each of the three blocks and each colour. -/
theorem gram_three_reflection :
    gram ![(2 : ℚ), 3] 3 (dE₁.comp dE₂) (dE₁.comp dE₂) = 216 := by
  let D := dE₁.comp dE₂
  have h : D.1.colouredLoops (colour 2) 0 D.1.flip +
      (D.comp (ColouredDiagram.flip D)).1.colouredClosureLoops (colour 2) 0 = 3 ∧
      D.1.colouredLoops (colour 2) 1 D.1.flip +
      (D.comp (ColouredDiagram.flip D)).1.colouredClosureLoops (colour 2) 1 = 3 := by decide +kernel
  rw [gram_apply, Fin.prod_univ_two, Fin.prod_univ_two, mul_mul_mul_comm, ← pow_add, ← pow_add,
    h.1, h.2]
  norm_num

/-! ### General properties -/

section General

open ColourModel

variable {n : ℕ}

/-- The trace is tracial, and `(∏ i, a i) ^ n` at the identity. -/
theorem markovTrace_tracial (a : Fin k → K) :
    (∀ x y : FussCatalan K a n,
      FussCatalan.markovTrace a n (x * y) = FussCatalan.markovTrace a n (y * x)) ∧
      FussCatalan.markovTrace a n (1 : FussCatalan K a n) = (∏ i, a i) ^ n :=
  ⟨FussCatalan.markovTrace_mul_comm, FussCatalan.markovTrace_one⟩

/-- For real loop values the reflection is an involution that reverses products. -/
theorem adjoint_involution [StarRing K] (a : Fin k → K) (ha : ∀ i, star (a i) = a i)
    (x y : FussCatalan K a n) :
    FussCatalan.adjoint a n (FussCatalan.adjoint a n x) = x ∧
      FussCatalan.adjoint a n (x * y) =
        FussCatalan.adjoint a n y * FussCatalan.adjoint a n x :=
  ⟨FussCatalan.adjoint_adjoint x, FussCatalan.adjoint_mul ha x y⟩

/-- The inclusion fixes the unit and respects products. -/
theorem incl_hom (a : Fin k → K) :
    FussCatalan.incl a n (1 : FussCatalan K a n) = 1 ∧
      ∀ x y, FussCatalan.incl a n (x * y) = FussCatalan.incl a n x * FussCatalan.incl a n y :=
  ⟨FussCatalan.incl_one, FussCatalan.incl_mul⟩

/-- The inclusion is injective. -/
theorem incl_injective (a : Fin k → K) : Function.Injective (FussCatalan.incl a n) := by
  intro x y h
  set f : ColouredDiagram (colour k) (n * k) (n * k) →
      ColouredDiagram (colour k) ((n + 1) * k) ((n + 1) * k) := fun D =>
    ColouredDiagram.cast (Nat.succ_mul n k).symm (Nat.succ_mul n k).symm
      ⟨D.1.tensor (Diagram.id k), D.2.tensor (Diagram.isColoured_id _ _) fun _ => rfl⟩
  have hcast : ∀ {p q p' q' : ℕ} (hp : p = p') (hq : q = q'),
      Function.Injective (ColouredDiagram.cast (col := colour k) hp hq) := by
    intro p q p' q' hp hq
    subst hp hq
    exact fun _ _ h => h
  have hf : Function.Injective f := fun D D' hD => by
    have h1 := congrArg (fun E => E.1.1) (hcast _ _ hD)
    refine Subtype.ext (Subtype.ext (funext fun w => Sum.inl_injective
      ((tensorEquiv (n * k) (n * k) k k).injective ?_)))
    have h2 := congrFun h1 (tensorEquiv (n * k) (n * k) k k (Sum.inl w))
    exact (tensorPartner_apply _ _ _).symm.trans (h2.trans (tensorPartner_apply _ _ _))
  have hl : FussCatalan.incl a n = Finsupp.lmapDomain K K f :=
    (basis K a n).ext fun D => by
      rw [FussCatalan.incl, Module.Basis.constr_basis, basis_apply, basis_apply]
      exact (Finsupp.mapDomain_single (f := f) (a := D) (b := (1 : K))).symm
  rw [hl] at h
  exact Finsupp.mapDomain_injective hf h

/-- **The Markov property**: adding a block multiplies the trace by the loop values of all
colours, and so it does not change when the generator with all arcs is put on the new block. -/
theorem markovTrace_markov (a : Fin k → K) (hn : 1 ≤ n) (x : FussCatalan K a n) :
    FussCatalan.markovTrace a (n + 1) (FussCatalan.incl a n x) =
        (∏ i, a i) * FussCatalan.markovTrace a n x ∧
      (∏ i, a i) * FussCatalan.markovTrace a (n + 1)
          (FussCatalan.incl a n x * blockGen a (n + 1) n k hn n.lt_succ_self le_rfl) =
        (∏ i, a i) * FussCatalan.markovTrace a n x := by
  classical
  obtain ⟨G, hG, -, hGmat⟩ := exists_blockGen_eq_basis a hn n.lt_succ_self (le_refl k)
  rw [hG]
  have hinv : ∀ i : Fin k, IsInvolved n k i := by
    intro i
    obtain ⟨r, hr, hc⟩ := exists_colour_eq i n
    exact ⟨r, hr, hc⟩
  have key : ∀ D : ColouredDiagram (colour k) (n * k) (n * k),
      FussCatalan.markovTrace a (n + 1) (FussCatalan.incl a n (basis K a n D)) =
          (∏ i, a i) * FussCatalan.markovTrace a n (basis K a n D) ∧
        (∏ i, a i) * FussCatalan.markovTrace a (n + 1)
            (FussCatalan.incl a n (basis K a n D) * basis K a (n + 1) G) =
          (∏ i, a i) * FussCatalan.markovTrace a n (basis K a n D) := by
    intro D
    obtain ⟨D', hD, hmat⟩ := FussCatalan.incl_basis (K := K) (a := a) D
    have h1 : FussCatalan.markovTrace a (n + 1) (basis K a (n + 1) D') =
        (∏ i, a i) * FussCatalan.markovTrace a n (basis K a n D) := by
      rw [markovTrace_basis_apply, markovTrace_basis_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_succ']
      refine congrArg _ (Nat.pow_right_injective le_rfl ?_)
      have h2 : (mat i (n + 1) (n + 1) D'.1).trace = 2 * (mat i n n D.1).trace := by
        simp only [Matrix.trace, Matrix.diag, hmat, if_true]
        rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
          Fintype.sum_bool, two_mul]
        congr 1 <;>
          exact Finset.sum_congr rfl fun X _ => by
            congr 1 <;> funext t <;> simp [Fin.snocEquiv]
      rw [trace_mat i D'.2, trace_mat i D.2, ← pow_succ'] at h2
      exact_mod_cast h2
    refine ⟨by rw [hD, h1], ?_⟩
    rw [hD, ← h1]
    have h3 := prod_mul_markovTrace_mul_basis (a := a) hn n.lt_succ_self (D := D') hGmat
      (fun i => ⟨fun α β h => (hmat i α β).trans (if_neg h), fun α β => by
        rw [hmat i, hmat i]
        refine if_congr ?_ ?_ rfl
        · simp [ArcMatrix.flipSite, show Fin.last n = (⟨n, n.lt_succ_self⟩ : Fin (n + 1)) from rfl]
        · congr 1 <;> funext t <;>
            simp [ArcMatrix.flipSite, Fin.ext_iff, Nat.ne_of_lt t.2]⟩)
    simp only [if_pos (hinv _), pow_one] at h3
    exact h3
  have hs : ∀ x ∈ Submodule.span K (Set.range (basis K a n)),
      FussCatalan.markovTrace a (n + 1) (FussCatalan.incl a n x) =
          (∏ i, a i) * FussCatalan.markovTrace a n x ∧
        (∏ i, a i) * FussCatalan.markovTrace a (n + 1)
            (FussCatalan.incl a n x * basis K a (n + 1) G) =
          (∏ i, a i) * FussCatalan.markovTrace a n x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨D, rfl⟩ := hx; exact key D
    | zero => simp
    | add x y _ _ hx hy =>
      exact ⟨by rw [map_add, map_add, map_add, hx.1, hy.1, mul_add],
        by rw [map_add, add_mul, map_add, map_add, mul_add, hx.2, hy.2, mul_add]⟩
    | smul c x _ hx =>
      refine ⟨by rw [map_smul, map_smul, map_smul, hx.1, smul_eq_mul, smul_eq_mul, mul_left_comm],
        ?_⟩
      rw [map_smul, smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm,
        hx.2, mul_left_comm]
  exact hs x (by rw [(basis K a n).span_eq]; trivial)

/-- With two colours the Gram matrix is symmetric, and each diagram against itself gives
`(a 0 * a 1) ^ n`, also the diagrams that are not their own reflection. -/
theorem gram_symm_self (a : Fin 2 → K) (x y : AdmissibleDiagram 2 n) :
    gram a n x y = gram a n y x ∧ gram a n x x = (a 0 * a 1) ^ n := by
  have hs : ∀ i, gramExponent i x y = gramExponent i y x := fun i => by
    have h : (2 : ℤ) ^ gramExponent i x y = 2 ^ gramExponent i y x :=
      (two_pow_gramExponent i x y).trans ((Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ => mul_comm _ _).trans (two_pow_gramExponent i y x).symm)
    exact Nat.pow_right_injective le_rfl (Int.ofNat.inj (by simpa using h))
  refine ⟨(FussCatalan.gram_apply a x y).trans ((congrArg₂ (· * ·) (congrArg (a 0 ^ ·) (hs 0))
    (congrArg (a 1 ^ ·) (hs 1))).trans (FussCatalan.gram_apply a y x).symm),
    (FussCatalan.gram_apply a x x).trans ((congrArg₂ (· * ·) (congrArg (a 0 ^ ·) (gramExponent_self 0 x))
      (congrArg (a 1 ^ ·) (gramExponent_self 1 x))).trans (mul_pow _ _ _).symm)⟩

/-- A product of two generators on three blocks is not its own reflection. -/
theorem exists_flip_ne : ∃ x : AdmissibleDiagram 2 3, ColouredDiagram.flip x ≠ x :=
  ⟨dE₁.comp dF', by decide +kernel⟩

end General

end TemperleyLiebB.FussCatalanTraceSanity
