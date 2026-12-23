/-
Tests for the golden string-net model on honeycomb tori.
-/
import Canon.Lemmas.Anyon.Fibonacci
import Canon.Lemmas.YangLeeNet.GroundRank
import Canon.Lemmas.YangLeeNet.Model
import Canon.YangLee.StringNet
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for the golden string-net model

The F-symbols are those of the source for both parameters and are the Fibonacci F-symbols at
`s = √φ`; they satisfy the pentagon equation, their block is an involution and becomes the
algebraic normalization in the gauge `c = φ^{5/2}`.  The lattice has three edges for each plaquette, six
distinct sides around a plaquette, and each corner is a vertex.  The loop operators and the
plaquette operators have the source's entries and relations, the spectrum is the integral one of
the source with four ground states, and the Yang-Lee operators are not Hermitian.  The two
square roots of `d` give gauge equivalent symbols, and the Hamiltonian gives the energy `J` to
each flux `τ`.
-/

noncomputable section

namespace YangLee.StringNetSanity

open StringNet

/-- The F-symbols at `s = √φ` are those of the Fibonacci anyons. -/
theorem fSymbol_goldenRatio (a b c e m n : Bool) :
    fSymbol ((√Real.goldenRatio : ℝ) : ℂ) a b c e m n = Anyon.fibF a b c e m n := by
  have h : ((√Real.goldenRatio : ℝ) : ℂ) ^ 2 = (Real.goldenRatio : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.goldenRatio_pos.le]
  unfold Anyon.fibF
  generalize Real.goldenRatio = r at h ⊢
  cases a <;> cases b <;> cases c <;> cases e <;> cases m <;> cases n <;>
    simp [fSymbol, vertexAllowed, Anyon.fibN, h, neg_div]

/-- The square of `i φ^{-1/2}` is `-1/φ`. -/
theorem yangLee_sq :
    (Complex.I * (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ)) ^ 2 = -((Real.goldenRatio : ℂ))⁻¹ := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt Real.goldenRatio_pos.le]
  push_cast
  ring

/-- The Yang-Lee F-matrix has the diagonal `-φ, φ` and both other entries `-i √φ`. -/
theorem fSymbol_yangLee :
    fSymbol (Complex.I * (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ)) true true true true false false =
        -(Real.goldenRatio : ℂ) ∧
      fSymbol (Complex.I * (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ)) true true true true true true =
        (Real.goldenRatio : ℂ) ∧
      fSymbol (Complex.I * (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ)) true true true true false true =
        -Complex.I * ((√Real.goldenRatio : ℝ) : ℂ) ∧
      fSymbol (Complex.I * (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ)) true true true true true false =
        -Complex.I * ((√Real.goldenRatio : ℝ) : ℂ) := by
  have h := yangLee_sq
  generalize Real.goldenRatio = r at h ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [fSymbol, vertexAllowed, -Complex.ofReal_inv, h, Complex.inv_I, mul_comm, neg_div] <;>
    simp

/-- The block squares to the identity when `s⁴ = s² + 1`. -/
theorem block_mul_self (p : YangLeeNet.Param ℂ) (m n : Bool) :
    ∑ k : Bool, fSymbol p.s true true true true m k * fSymbol p.s true true true true k n =
      if m = n then 1 else 0 := by
  have hs : p.s ≠ 0 := left_ne_zero_of_mul (by rw [p.s_mul_sInv]; exact one_ne_zero)
  have h4 := p.s_pow_four
  cases m <;> cases n <;> simp [fSymbol, vertexAllowed] <;> field_simp <;> grind

/-- The F-symbols satisfy the pentagon equation when `s⁴ = s² + 1`. -/
theorem pentagon_fSymbol (p : YangLeeNet.Param ℂ) :
    Anyon.Pentagon Anyon.fibN fun a b c u e f => fSymbol p.s a b c u e f := by
  have h1 : (p.s ^ 2)⁻¹ = p.s ^ 2 - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination p.s_pow_four)
  have h2 : p.s⁻¹ = p.s ^ 3 - p.s :=
    inv_eq_of_mul_eq_one_right (by linear_combination p.s_pow_four)
  have h4 := p.s_pow_four
  intro x y z w u q r t v e1 e2 e3 e4 e5 e6
  cases x <;> cases y <;> cases q <;> simp [Anyon.fibN] at e1 <;>
  cases z <;> cases r <;> simp [Anyon.fibN] at e2 <;>
  cases w <;> cases u <;> simp [Anyon.fibN] at e3 <;>
  cases t <;> simp [Anyon.fibN] at e4 <;>
  cases v <;> simp [Anyon.fibN] at e5 e6 <;>
  simp [Anyon.fibN, fSymbol, vertexAllowed, div_eq_mul_inv, h1, h2] <;>
  grind

/-- The gauge `c = φ^{5/2}` turns the Fibonacci block into the algebraic normalization
`[[φ - 1, φ + 1], [2φ - 3, 1 - φ]]`. -/
theorem fSymbol_algebraic :
    let s : ℂ := ((√Real.goldenRatio : ℝ) : ℂ)
    let g : ℂ := (Real.goldenRatio : ℂ)
    fSymbol s true true true true false false = g - 1 ∧
      s ^ 5 * fSymbol s true true true true false true = g + 1 ∧
      fSymbol s true true true true true false / s ^ 5 = 2 * g - 3 ∧
      fSymbol s true true true true true true = 1 - g := by
  intro s g
  have h : s ^ 2 = g := by
    simp only [s, g]
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.goldenRatio_pos.le]
  have hg : g ^ 2 = g + 1 := by
    simp only [g]
    exact_mod_cast Real.goldenRatio_sq
  have hg0 : g ≠ 0 := fun e => by simp [e] at hg
  have hs0 : s ≠ 0 := fun e => hg0 (by rw [← h, e]; ring)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [fSymbol, vertexAllowed] <;> field_simp <;> grind

/-- The root `s = -i/√φ` gives the Yang-Lee matrix `[[-φ, i√φ], [i√φ, φ]]` with its signs. -/
theorem fSymbol_yangLee_neg :
    let s : ℂ := -(Complex.I * (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ))
    fSymbol s true true true true false false = -(Real.goldenRatio : ℂ) ∧
      fSymbol s true true true true false true = Complex.I * ((√Real.goldenRatio : ℝ) : ℂ) ∧
      fSymbol s true true true true true false = Complex.I * ((√Real.goldenRatio : ℝ) : ℂ) ∧
      fSymbol s true true true true true true = (Real.goldenRatio : ℂ) := by
  intro s
  have h := yangLee_sq
  simp only [s]
  generalize Real.goldenRatio = r at h ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [fSymbol, vertexAllowed, h, -Complex.ofReal_inv, Complex.inv_I, mul_comm, neg_div,
      neg_sq, div_neg] <;>
    simp

/-- The vertex factor `i` at `τττ`, `1` elsewhere. -/
def vertexGauge (a b c : Bool) : ℂ :=
  if a && b && c then Complex.I else 1

/-- The other square root of `d` gives the same symbol in another vertex gauge. -/
theorem fSymbol_neg (s : ℂ) (a b c e m n : Bool) :
    fSymbol (-s) a b c e m n * (vertexGauge b c n * vertexGauge a n e) =
      fSymbol s a b c e m n * (vertexGauge a b m * vertexGauge m c e) := by
  cases a <;> cases b <;> cases c <;> cases e <;> cases m <;> cases n <;>
    simp [fSymbol, vertexAllowed, vertexGauge, div_neg]

/-- An admissible F-symbol with an outer label `1` is `1`. -/
theorem fSymbol_of_outer_one (s : ℂ) :
    fSymbol s false true true false true false = 1 ∧
      fSymbol s true true true false true true = 1 ∧
      fSymbol s true false true true true true = 1 := by
  simp [fSymbol, vertexAllowed]

/-- An F-symbol at a vertex with exactly one `τ` is `0`. -/
theorem fSymbol_of_not_allowed (s : ℂ) :
    fSymbol s true false false true false true = 0 ∧
      fSymbol s false false false false true false = 0 := by
  simp [fSymbol, vertexAllowed]

/-- There are three edges for each plaquette. -/
theorem card_edge (L : ℕ) : Nat.card (Edge L) = 3 * L ^ 2 := by
  simp [Edge, Nat.card_prod, sq]

variable {L : ℕ}

/-- For `L ≠ 1` the six sides of a plaquette are distinct. -/
theorem plaquetteSide_injective (hL : L ≠ 1) (p : ZMod L × ZMod L) :
    Function.Injective (plaquetteSide p) :=
  YangLeeNet.faceSide_injective hL hL p

/-- The first corner of a plaquette is the vertex `B(i, j)`. -/
theorem corner_zero (i j : ZMod L) :
    plaquetteSide (i, j) 0 = (0, i, j) ∧ plaquetteSide (i, j) 1 = (1, i + 1, j) ∧
      plaquetteLeg (i, j) 0 = (2, i, j + 1) := by
  simp [plaquetteSide, plaquetteLeg]

/-- All edges labelled `1`, and all edges labelled `τ`, are admissible. -/
theorem isAdmissible_const (b : Bool) : IsAdmissible (fun _ : Edge L => b) := fun _ _ => by
  cases b <;> simp [vertexAllowed]

/-- A single `τ` edge is not admissible. -/
theorem not_isAdmissible_single (i j : ZMod L) :
    ¬ IsAdmissible (fun e : Edge L => decide (e = (0, i, j))) := fun h => by
  simpa [vertexAllowed] using (h i j).1

/-- Two `τ` edges at a vertex pass that vertex, not its neighbours. -/
theorem not_isAdmissible_pair (hL : L ≠ 1) (i j : ZMod L) :
    vertexAllowed true true false = true ∧
      ¬ IsAdmissible (fun e : Edge L => decide (e = (0, i, j) ∨ e = (1, i, j))) := by
  refine ⟨by simp [vertexAllowed], fun h => ?_⟩
  have h1 := YangLeeNet.zmod_one_ne_zero hL
  simpa [vertexAllowed, h1] using (h i j).2

variable [NeZero L]

/-- The entry of a loop operator between two labellings. -/
theorem loopOperator_single (s : ℂ) (a : Bool) (p : ZMod L × ZMod L)
    (c c' : {c : Edge L → Bool // IsAdmissible c}) :
    (loopOperator s a p (EuclideanSpace.single c 1)) c' =
      if ∀ e, (∀ k, plaquetteSide p k ≠ e) → c'.1 e = c.1 e then
        ∏ k, fSymbol s (c'.1 (plaquetteSide p k)) a (c.1 (plaquetteSide p (k + 1)))
          (c.1 (plaquetteLeg p k)) (c.1 (plaquetteSide p k)) (c'.1 (plaquetteSide p (k + 1)))
      else 0 := by
  simp [loopOperator, Matrix.toLpLin_apply, Matrix.mulVec_single]

/-- A trivial loop does nothing. -/
theorem loopOperator_false (p : YangLeeNet.Param ℂ) (hL : L ≠ 1) (f : ZMod L × ZMod L) :
    loopOperator p.s false f = 1 := by
  rw [YangLeeNet.loopOperator_eq p hL]
  simp

/-- On the empty labelling a `τ` loop has the entry zero at the empty labelling. -/
theorem loopOperator_true_empty (s : ℂ) (p : ZMod L × ZMod L) :
    (loopOperator s true p (EuclideanSpace.single ⟨fun _ => false, isAdmissible_const false⟩ 1))
      ⟨fun _ => false, isAdmissible_const false⟩ = 0 := by
  simp [loopOperator_single, fSymbol, vertexAllowed]

/-- The expectation of `B_p` in the empty labelling is `1/(1 + d²)`. -/
theorem plaquetteOperator_empty (s : ℂ) (p : ZMod L × ZMod L) :
    (plaquetteOperator s p (EuclideanSpace.single ⟨fun _ => false, isAdmissible_const false⟩ 1))
      ⟨fun _ => false, isAdmissible_const false⟩ = 1 / (1 + s ^ 4) := by
  simp [plaquetteOperator, labelDim, loopOperator_single, fSymbol, vertexAllowed]

/-- Between all `τ` and all `τ` a `τ` loop has the entry `(-1/d)⁶`. -/
theorem loopOperator_true_full (s : ℂ) (p : ZMod L × ZMod L) :
    (loopOperator s true p (EuclideanSpace.single ⟨fun _ => true, isAdmissible_const true⟩ 1))
      ⟨fun _ => true, isAdmissible_const true⟩ = (-1 / s ^ 2) ^ 6 := by
  simp [loopOperator_single, fSymbol, vertexAllowed, div_pow]

/-- For `d = φ` the weights are `1/(2 + φ)` and `φ/(2 + φ)`. -/
theorem plaquetteOperator_goldenRatio (p : ZMod L × ZMod L) :
    plaquetteOperator ((√Real.goldenRatio : ℝ) : ℂ) p =
      (1 / (2 + (Real.goldenRatio : ℂ))) • loopOperator ((√Real.goldenRatio : ℝ) : ℂ) false p +
        ((Real.goldenRatio : ℂ) / (2 + (Real.goldenRatio : ℂ))) •
          loopOperator ((√Real.goldenRatio : ℝ) : ℂ) true p := by
  have h : ((√Real.goldenRatio : ℝ) : ℂ) ^ 2 = (Real.goldenRatio : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.goldenRatio_pos.le]
  have h4 : 1 + ((√Real.goldenRatio : ℝ) : ℂ) ^ 4 = 2 + (Real.goldenRatio : ℂ) := by
    have hg : (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by
      exact_mod_cast Real.goldenRatio_sq
    linear_combination (((√Real.goldenRatio : ℝ) : ℂ) ^ 2 + (Real.goldenRatio : ℂ)) * h + hg
  generalize Real.goldenRatio = r at h h4 ⊢
  simp [plaquetteOperator, labelDim, h, h4, add_comm]

/-- At unit coupling the expectation of the Hamiltonian in the empty labelling is
`L² (1 - 1/(1 + d²))`. -/
theorem hamiltonian_empty (s : ℂ) :
    (hamiltonian (L := L) 1 s
        (EuclideanSpace.single ⟨fun _ => false, isAdmissible_const false⟩ 1))
      ⟨fun _ => false, isAdmissible_const false⟩ = (L : ℂ) ^ 2 * (1 - 1 / (1 + s ^ 4)) := by
  simp [hamiltonian, plaquetteOperator_empty, sq]
  ring

/-- At `s = 2` the block is `[[1/4, 1/2], [1/2, -1/4]]`. -/
theorem fSymbol_two :
    fSymbol 2 true true true true false false = 1 / 4 ∧
      fSymbol 2 true true true true false true = 1 / 2 ∧
      fSymbol 2 true true true true true false = 1 / 2 ∧
      fSymbol 2 true true true true true true = -1 / 4 := by
  norm_num [fSymbol, vertexAllowed]

/-- The dimension of `τ` is the square of the parameter. -/
theorem labelDim_two : labelDim 2 true = 4 ∧ labelDim 2 false = 1 := by
  norm_num [labelDim]

/-- Every corner of a plaquette is a vertex: the two sides and the leg there are its three
edges. -/
theorem corners_are_vertices :
    ∀ (p : ZMod 3 × ZMod 3) (k : Fin 6), ∃ i j : ZMod 3,
      ({plaquetteLeg p k, plaquetteSide p k, plaquetteSide p (k + 1)} : Finset (Edge 3)) =
          {(0, i, j), (1, i, j), (2, i, j)} ∨
        ({plaquetteLeg p k, plaquetteSide p k, plaquetteSide p (k + 1)} : Finset (Edge 3)) =
          {(0, i, j), (1, i + 1, j), (2, i, j + 1)} := by
  decide

/-- The boundary of a plaquette is an admissible closed string. -/
theorem isAdmissible_hexagon :
    IsAdmissible (L := 3) (fun e => decide (∃ k, plaquetteSide (0, 0) k = e)) := by
  unfold IsAdmissible
  decide

/-- All `τ` but the edge `(0, 0, 0)` is admissible. -/
theorem isAdmissible_gap :
    IsAdmissible (L := 3) (fun e => decide (e ≠ ((0, 0, 0) : Edge 3))) := by
  unfold IsAdmissible
  decide

/-- A trivial loop keeps a labelling that varies along the boundary. -/
theorem loopOperator_false_gap :
    ∀ (h : IsAdmissible (L := 3) (fun e => decide (e ≠ ((0, 0, 0) : Edge 3)))) (s : ℂ),
      (loopOperator (L := 3) s false (0, 0) (EuclideanSpace.single ⟨_, h⟩ 1)) ⟨_, h⟩ = 1 := by
  intro h s
  simp [loopOperator_single, fSymbol, vertexAllowed, Fin.prod_univ_six, plaquetteSide,
    plaquetteLeg]

/-- On the torus of one hexagon a single `τ` is not a state and two of them are. -/
theorem labelling_one :
    ¬ IsAdmissible (fun e : Edge 1 => decide (e.1 = 0)) ∧
      Nonempty {c : Labelling 1 // c.1 (0, 0, 0) = false ∧ c.1 (1, 0, 0) = true} :=
  ⟨by decide, ⟨⟨⟨fun e => decide (e.1 ≠ 0), by decide⟩, by decide, by decide⟩⟩⟩

/-- On the torus of one hexagon the two vertices see all three edges, so five of the eight
labellings are states. -/
theorem finrank_labelling_one : Module.finrank ℂ (EuclideanSpace ℂ (Labelling 1)) = 5 := by
  rw [finrank_euclideanSpace]
  decide

/-- The state space has an orthonormal basis indexed by the admissible labellings. -/
theorem inner_single (c c' : {c : Edge L → Bool // IsAdmissible c}) :
    inner ℂ (EuclideanSpace.single c (1 : ℂ) : EuclideanSpace ℂ (Labelling L)) (EuclideanSpace.single c' 1) =
      if c = c' then 1 else 0 := by
  simp [EuclideanSpace.inner_single_left]

/-- For `s⁴ = s² + 1` the plaquette operators are idempotents. -/
theorem isIdempotentElem_plaquetteOperator (p : YangLeeNet.Param ℂ) (hL : L ≠ 1)
    (f : ZMod L × ZMod L) : IsIdempotentElem (plaquetteOperator p.s f) := by
  rw [YangLeeNet.plaquetteOperator_eq p hL]
  exact IsIdempotentElem.map (YangLeeNet.plaquetteMatrix_mul_self p hL hL f)
    (YangLeeNet.transport L)

/-- For `s⁴ = s² + 1` and `L ≥ 3` the plaquette operators commute. -/
theorem commute_plaquetteOperator (p : YangLeeNet.Param ℂ) (hL : 3 ≤ L)
    (f g : ZMod L × ZMod L) : Commute (plaquetteOperator p.s f) (plaquetteOperator p.s g) := by
  have h1 : L ≠ 1 := by omega
  rw [YangLeeNet.plaquetteOperator_eq p h1, YangLeeNet.plaquetteOperator_eq p h1]
  exact (YangLeeNet.plaquetteMatrix_comm p h1 h1
    (YangLeeNet.loopsCommute_of_three_le p hL hL) f g).map (YangLeeNet.transport L)

/-- The Hamiltonian counts each plaquette once: it is `J (L² - ∑ B_p)`. -/
theorem hamiltonian_eq_smul (J s : ℂ) :
    hamiltonian (L := L) J s =
      J • (((L : ℂ) ^ 2) • 1 - ∑ p : ZMod L × ZMod L, plaquetteOperator s p) := by
  rw [sub_eq_add_neg, ← YangLeeNet.hamiltonian_one_sub, add_sub_cancel, hamiltonian, hamiltonian,
    one_smul]

/-- For `s⁴ = s² + 1`, `L ≥ 3` and a coupling `J ≠ 0` the energies are the multiples `k J` with
`k ≤ L²`, and four states have no flux `τ`, as for the doubled model on a torus. -/
theorem spectrum_hamiltonian (p : YangLeeNet.Param ℂ) (hL : 3 ≤ L) (J : ℂ) (hJ : J ≠ 0) :
    (∀ μ : ℂ, Module.End.HasEigenvalue (hamiltonian (L := L) J p.s) μ →
        ∃ k : ℕ, k ≤ L ^ 2 ∧ μ = J * k) ∧
      Module.finrank ℂ (Module.End.eigenspace (hamiltonian (L := L) J p.s) 0) = 4 := by
  have h1 : L ≠ 1 := by omega
  have hc := YangLeeNet.loopsCommute_of_three_le p hL hL
  have he : ∀ μ : ℂ, Module.End.eigenspace (hamiltonian (L := L) J p.s) μ =
      (Module.End.eigenspace (Matrix.toLin' (YangLeeNet.hamiltonianMatrix p h1 h1))
          (μ / J - (L : ℂ) ^ 2)).map
        (YangLeeNet.stateEquiv L).symm.toLinearMap := fun μ => by
    rw [← YangLeeNet.eigenspace_conj, ← YangLeeNet.transport_apply,
      ← YangLeeNet.hamiltonian_eq p h1, show hamiltonian (L := L) J p.s =
        J • hamiltonian (L := L) 1 p.s by simp [hamiltonian]]
    ext v
    simp only [Module.End.mem_eigenspace_iff, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_smul, sub_left_inj]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ hJ]
    · rw [h, smul_smul, mul_div_cancel₀ μ hJ]
  refine ⟨fun μ hμ => ?_, ?_⟩
  · rw [Module.End.hasEigenvalue_iff, he] at hμ
    obtain ⟨k, hk, h⟩ := YangLeeNet.exists_nat_of_hasEigenvalue_hamiltonianMatrix p h1 h1 hc
      (Module.End.hasEigenvalue_iff.2 fun h => hμ (by rw [h, Submodule.map_bot]))
    refine ⟨L ^ 2 - k, Nat.sub_le _ _, ?_⟩
    rw [← sq] at hk
    rw [Nat.cast_sub hk, Nat.cast_pow]
    field_simp at h
    linear_combination h
  · rw [he, LinearEquiv.finrank_map_eq, show (0 : ℂ) / J - (L : ℂ) ^ 2 = -((L * L : ℕ) : ℂ) by
      push_cast; ring, YangLeeNet.finrank_eigenspace_hamiltonianMatrix p h1 h1 hc]
    exact YangLeeNet.finrank_groundStates p hL hL

/-- A plaquette operator creates a closed `τ` string around its plaquette with the amplitude
`d/(1 + d²)`. -/
theorem plaquetteOperator_empty_hexagon
    (h : IsAdmissible (L := 3) (fun e => decide (∃ k, plaquetteSide (0, 0) k = e))) (s : ℂ) :
    (plaquetteOperator (L := 3) s (0, 0)
        (EuclideanSpace.single ⟨fun _ => false, isAdmissible_const false⟩ 1)) ⟨_, h⟩ =
      s ^ 2 / (1 + s ^ 4) := by
  simp +decide [plaquetteOperator, labelDim, loopOperator_single, fSymbol, vertexAllowed,
    plaquetteSide]

/-- For imaginary `s` no plaquette operator is Hermitian. -/
theorem not_isSymmetric_plaquetteOperator (p : YangLeeNet.Param ℂ)
    (hs : (starRingEnd ℂ) p.s = -p.s) (hL : L ≠ 1) (f : ZMod L × ZMod L) :
    ¬ (plaquetteOperator p.s f).IsSymmetric := by
  rw [YangLeeNet.plaquetteOperator_eq p hL, YangLeeNet.isSymmetric_transport_iff]
  exact YangLeeNet.not_isHermitian_plaquetteMatrix p hs hL hL f

end YangLee.StringNetSanity

end
