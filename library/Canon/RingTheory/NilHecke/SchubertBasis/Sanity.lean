import Canon.RingTheory.NilHecke.SchubertBasis

noncomputable section

open Equiv MvPolynomial

namespace MvPolynomial.Schubert.SanityLow

variable (R : Type*) [CommRing R] [IsDomain R]

/-- `S₁` is trivial. -/
theorem perm_zero (w : Perm (Fin (0 + 1))) : w = 1 :=
  @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Perm (Fin 1)))) _ _

omit [IsDomain R] in
/-- `x^δ = 1` at `n = 0`. -/
theorem stair_zero : stair R 0 = 1 := by
  rw [stair, Fin.prod_univ_one, Fin.val_zero, Nat.sub_self, pow_zero]

/-- `𝔖_1 = 1` at `n = 0`, through the bridge. -/
theorem schub_zero (w : Perm (Fin (0 + 1))) : schubertPolynomial R w = 1 := by
  rw [schubertPolynomial_eq_stair, perm_zero (w⁻¹ * _), divDiffOfPerm_one, stair_zero]
  rfl

/-- Row: `HTop` at `n = 0`. -/
theorem e_top : HTop R 0 := by
  rw [HTop, perm_zero (Perm.longestElement 0), divDiffOfPerm_one, stair_zero]
  rfl

/-- Row: `HLongest` at `n = 0`. -/
theorem e_longest : HLongest 0 :=
  ⟨perm_zero _ |>.trans (perm_zero _).symm, fun w => by
    rw [perm_zero (w⁻¹ * _), perm_zero w, perm_zero (Perm.longestElement 0), coxeterLength_one]⟩

/-- Row: `HWord` at `n = 0` (the only word is `[]`). -/
theorem e_word : HWord R 0 := by
  intro l
  cases l with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, List.length_nil,
      if_pos (coxeterLength_one 0), divDiffOfPerm_one]
  | cons a _ => exact a.elim0

/-- Row: independence at `n = 0`. -/
theorem e_li : HLI R 0 := by
  rw [HLI, Fintype.linearIndependent_iff]
  intro g hg w
  rw [show (Finset.univ : Finset (Perm (Fin (0 + 1)))) = {1} by decide, Finset.sum_singleton,
    schub_zero, Subalgebra.smul_def, smul_eq_mul, mul_one] at hg
  rw [perm_zero w]
  exact Subtype.ext hg

/-- Row: spanning at `n = 0`. -/
theorem e_sp : HSp R 0 := by
  intro f _
  have hs : f ∈ symmetricSubalgebra (Fin (0 + 1)) R := hKer R 0 f fun i => i.elim0
  have hf : f = (⟨f, hs⟩ : symmetricSubalgebra (Fin (0 + 1)) R) • schubertPolynomial R 1 := by
    rw [schub_zero, Subalgebra.smul_def, smul_eq_mul, mul_one]
  rw [hf]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)

/-- Row: the leaves at `n = 0`. -/
theorem e_leaves : Leaves R 0 :=
  {
  genMul := fun i => i.elim0
  longest := e_longest
  desc2 := fun i => i.elim0
  desc3 := fun i => i.elim0
  top := e_top R
  stepWord := fun _ _ _ _ => e_word R }

/-- Row on the bare `schubertBasis'`: at `n = 0` its vector is `1`. -/
theorem basis_zero : schubertBasis' R 0 1 = 1 := by
  unfold schubertBasis' schubertBasis
  rw [Module.Basis.mk_apply, schub_zero]

/-- `S₂ = {1, s}`. -/
theorem perm_one (w : Perm (Fin (1 + 1))) : w = 1 ∨ w = Perm.coxeterGen 1 0 := by
  revert w
  decide

/-- `s² = 1`. -/
theorem s_mul_s : Perm.coxeterGen 1 0 * Perm.coxeterGen 1 0 = 1 := by
  rw [Perm.coxeterGen, swap_mul_self]

/-- `s⁻¹ = s`. -/
theorem s_inv : (Perm.coxeterGen 1 0)⁻¹ = Perm.coxeterGen 1 0 := by
  rw [Perm.coxeterGen, swap_inv]

/-- `w₀ = s` in `S₂`. -/
theorem longest_one : Perm.longestElement 1 = Perm.coxeterGen 1 0 := by
  rcases perm_one (Perm.longestElement 1) with h | h
  · have := coxeterLength_le_longestElement 1 (Perm.coxeterGen 1 0)
    rw [h, coxeterLength_coxeterGen, coxeterLength_one] at this
    omega
  · exact h

omit [IsDomain R] in
/-- `x^δ = X₀` at `n = 1`. -/
theorem stair_one : stair R 1 = X 0 := by
  rw [stair, Fin.prod_univ_two]
  rw [show ((0 : Fin (1 + 1)) : ℕ) = 0 from rfl, show ((1 : Fin (1 + 1)) : ℕ) = 1 from rfl,
    Nat.sub_zero, Nat.sub_self, pow_one, pow_zero, mul_one]

/-- `∂₀ X₀ = 1`. -/
theorem divDiff_X0 : divDiff R (0 : Fin 1) (X 0) = 1 := by
  refine divDiff_eq R 1 0 (X 0) 1 ?_
  rw [rename_X, Perm.coxeterGen, show (0 : Fin 1).castSucc = 0 from rfl,
    show (0 : Fin 1).succ = 1 from rfl, swap_apply_left]
  ring

/-- `∂₀ 1 = 0`. -/
theorem divDiff_one' : divDiff R (0 : Fin 1) 1 = 0 := by
  refine divDiff_eq R 1 0 1 0 ?_
  rw [map_one, sub_self, mul_zero]

/-- Row: `𝔖_1 = 1` at `n = 1`, through the bridge. -/
theorem schub_1 : schubertPolynomial R (1 : Perm (Fin (1 + 1))) = 1 := by
  rw [schubertPolynomial_eq_stair, inv_one, one_mul, longest_one, divDiffOfPerm_coxeterGen,
    stair_one, divDiff_X0]

/-- Row: `𝔖_s = X₀` at `n = 1`, through the bridge. -/
theorem schub_s : schubertPolynomial R (Perm.coxeterGen 1 0) = X 0 := by
  rw [schubertPolynomial_eq_stair, s_inv, longest_one, s_mul_s, divDiffOfPerm_one, stair_one]
  rfl

/-- Row: `HTop` at `n = 1`. -/
theorem s_top : HTop R 1 := by
  rw [HTop, longest_one, divDiffOfPerm_coxeterGen, stair_one, divDiff_X0]

/-- Every length in `S₂` is at most `1`. -/
theorem len_le_one (w : Perm (Fin (1 + 1))) : Perm.coxeterLength 1 w ≤ 1 := by
  rcases perm_one w with rfl | rfl
  · rw [coxeterLength_one]; omega
  · rw [coxeterLength_coxeterGen]

/-- Row: `HGenMul` at `n = 1`. -/
theorem s_genMul : HGenMul 1 := fun i w => by
  rw [Subsingleton.elim i 0]
  rcases perm_one w with rfl | rfl
  · left; rw [mul_one, coxeterLength_coxeterGen, coxeterLength_one]
  · right; rw [s_mul_s, coxeterLength_coxeterGen, coxeterLength_one]

/-- Row: `HLongest` at `n = 1`. -/
theorem s_longest : HLongest 1 := by
  refine ⟨by rw [longest_one]; decide, fun w => ?_⟩
  rw [longest_one]
  rcases perm_one w with rfl | rfl
  · rw [inv_one, one_mul, coxeterLength_one, add_zero]
  · rw [s_inv, s_mul_s, coxeterLength_one, coxeterLength_coxeterGen]

/-- `∂₀² = 0` at `n = 1`, from the nilCoxeter action. -/
theorem divDiff_mul_self : divDiff R (0 : Fin 1) * divDiff R 0 = 0 := by
  have h : nilCoxeterAction R (NilCoxeterAlgebra.T R (0 : Fin 1)) = divDiff R 0 := by
    rw [nilCoxeterAction, NilCoxeterAlgebra.T, RingQuot.liftAlgHom_mkAlgHom_apply]
    exact FreeAlgebra.lift_ι_apply _ _
  rw [← h, ← map_mul, NilCoxeterAlgebra.T, ← map_mul,
    RingQuot.mkAlgHom_rel R (NilCoxeterAlgebra.Rel.sq (0 : Fin 1)), map_zero, map_zero]

/-- Row: `HWord` at `n = 1`, including the nil property `∂₀ ∂₀ = 0` on non-reduced words. -/
theorem s_word : HWord R 1 := by
  intro l
  match l with
  | [] =>
    rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, List.length_nil,
      if_pos (coxeterLength_one 1), divDiffOfPerm_one]
  | [a] =>
    rw [Subsingleton.elim a 0, List.map_singleton, List.prod_singleton, List.map_singleton,
      List.prod_singleton, List.length_singleton, if_pos (coxeterLength_coxeterGen 1 0),
      divDiffOfPerm_coxeterGen]
  | a :: b :: t =>
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    have hn : ¬Perm.coxeterLength 1 (((0 : Fin 1) :: (0 : Fin 1) :: t).map
        (Perm.coxeterGen 1)).prod = ((0 : Fin 1) :: (0 : Fin 1) :: t).length := by
      have := len_le_one (((0 : Fin 1) :: (0 : Fin 1) :: t).map (Perm.coxeterGen 1)).prod
      rw [List.length_cons, List.length_cons]
      omega
    rw [if_neg hn, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc,
      divDiff_mul_self R, zero_mul]

/-- `Perm (Fin 2)` as a finset. -/
theorem univ_perm_one :
    (Finset.univ : Finset (Perm (Fin (1 + 1)))) = {1, Perm.coxeterGen 1 0} := by decide

/-- `1 ≠ s`. -/
theorem one_ne_s : (1 : Perm (Fin (1 + 1))) ≠ Perm.coxeterGen 1 0 := by decide

/-- Independence at `n = 1` (not proved here): apply `∂₀`, then read the constant. -/
theorem s_li : HLI R 1 := by
  rw [HLI, Fintype.linearIndependent_iff]
  intro g hg
  rw [univ_perm_one, Finset.sum_pair one_ne_s, schub_1, schub_s] at hg
  have hb : g (Perm.coxeterGen 1 0) = 0 := by
    have h := congrArg (divDiffSymmLinear R 0) hg
    rw [map_add, map_smul, map_smul, map_zero] at h
    change g 1 • divDiff R 0 1 + g (Perm.coxeterGen 1 0) • divDiff R 0 (X 0) = 0 at h
    rw [divDiff_one', divDiff_X0, smul_zero, zero_add, Subalgebra.smul_def, smul_eq_mul,
      mul_one] at h
    exact Subtype.ext h
  have ha : g 1 = 0 := by
    rw [hb, zero_smul, add_zero, Subalgebra.smul_def, smul_eq_mul, mul_one] at hg
    exact Subtype.ext hg
  intro w
  rcases perm_one w with rfl | rfl
  · exact ha
  · exact hb

/-- Spanning at `n = 1`: `f = (f - X₀ ∂₀ f) · 1 + (∂₀ f) · X₀`. -/
theorem s_sp : HSp R 1 := by
  intro f _
  have hbsym : divDiff R 0 f ∈ symmetricSubalgebra (Fin (1 + 1)) R := hKer R 1 _ (fun i => by
    rw [Subsingleton.elim i 0, ← Module.End.mul_apply, divDiff_mul_self R]
    rfl)
  have hl := (divDiffSymmLinear R 0).map_smul ⟨divDiff R 0 f, hbsym⟩ (X 0)
  rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul] at hl
  change divDiff R 0 (divDiff R 0 f * X 0) = divDiff R 0 f * divDiff R 0 (X 0) at hl
  have hasym : f - X 0 * divDiff R 0 f ∈ symmetricSubalgebra (Fin (1 + 1)) R :=
    hKer R 1 _ (fun i => by
      rw [Subsingleton.elim i 0, map_sub, mul_comm, hl, divDiff_X0, mul_one, sub_self])
  have hf : f = (⟨f - X 0 * divDiff R 0 f, hasym⟩ : symmetricSubalgebra (Fin (1 + 1)) R) •
        schubertPolynomial R 1 +
      (⟨divDiff R 0 f, hbsym⟩ : symmetricSubalgebra (Fin (1 + 1)) R) •
        schubertPolynomial R (Perm.coxeterGen 1 0) := by
    rw [schub_1, schub_s, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul]
    change f = (f - X 0 * divDiff R 0 f) * 1 + divDiff R 0 f * X 0
    ring
  rw [hf]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

/-- Row: the leaves at `n = 1`. -/
theorem s_leaves : Leaves R 1 :=
  {
  genMul := s_genMul
  longest := s_longest
  desc2 := fun i j _ h => absurd h (by have := i.isLt; have := j.isLt; omega)
  desc3 := fun i j _ h => absurd h (by have := i.isLt; have := j.isLt; omega)
  top := s_top R
  stepWord := fun _ _ _ _ => s_word R }

/-- Row on the bare `schubertBasis'`: at `n = 1` its vectors are `1` and `X₀`. -/
theorem basis_one : schubertBasis' R 1 1 = 1 ∧ schubertBasis' R 1 (Perm.coxeterGen 1 0) = X 0 := by
  unfold schubertBasis' schubertBasis
  rw [Module.Basis.mk_apply, Module.Basis.mk_apply, schub_1, schub_s]
  exact ⟨rfl, rfl⟩

/-- Row: the leaf's apply lemma agrees at `n = 1`. -/
theorem basis_one_apply : schubertBasis' R 1 (Perm.coxeterGen 1 0) = X 0 := by
  rw [schubertBasis'_apply, schub_s]

/-- Catches a definition with Rouquier's sign: on the bare `nilHeckeMatrix'` over `ℤ`: the
`(1, s)` entry of `φ(u₀)` is `1`, since `∂₀ 𝔖_s = ∂₀ X₀ = 1 = 𝔖_1`. -/
theorem killer_M3 :
    nilHeckeMatrix' ℤ 1 (FreeAlgebra.ι ℤ (Sum.inr 0)) 1 (Perm.coxeterGen 1 0) = 1 := by
  unfold nilHeckeMatrix' nilHeckeMatrix
  rw [FreeAlgebra.lift_ι_apply, Sum.elim_inr, LinearMap.toMatrix_apply]
  have h1 : schubertBasis' ℤ 1 1 = 1 := by
    unfold schubertBasis' schubertBasis
    rw [Module.Basis.mk_apply, schub_1]
  have hs : schubertBasis' ℤ 1 (Perm.coxeterGen 1 0) = X 0 := by
    unfold schubertBasis' schubertBasis
    rw [Module.Basis.mk_apply, schub_s]
  show (schubertBasis' ℤ 1).repr (divDiff ℤ 0 (schubertBasis' ℤ 1 (Perm.coxeterGen 1 0))) 1 = 1
  rw [hs, divDiff_X0, ← h1, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- Row: `HTrans` at `n = 1` follows from the proved `StepTrans` and `StepMul`. -/
example : HTrans R 1 :=
  stepTrans R 1 s_longest (stepMul R 1 (hWordSpec 1) (s_word R))

/-- The case `n = 1` agrees with the statement for all `n`. -/
example : HLI R 1 := stepLI R 1 (stepTrans R 1 s_longest (stepMul R 1 (hWordSpec 1) (s_word R)))
  (s_top R) (hLin R 1) (hLenZero 1)

end MvPolynomial.Schubert.SanityLow

noncomputable section

open Equiv MvPolynomial

namespace MvPolynomial.Schubert.SanityTwo

variable (R : Type*) [CommRing R] [IsDomain R]

/-- `s₀` in `S₃`. -/
abbrev s0 : Perm (Fin (2 + 1)) := Perm.coxeterGen 2 0
/-- `s₁` in `S₃`. -/
abbrev s1 : Perm (Fin (2 + 1)) := Perm.coxeterGen 2 1

/-- The product of a word in `S₃`. -/
abbrev g (l : List (Fin 2)) : Perm (Fin (2 + 1)) := (l.map (Perm.coxeterGen 2)).prod

/-- `S₃` has six elements, each the product of a word of length `≤ 3`. -/
theorem perm_two (w : Perm (Fin (2 + 1))) :
    w = 1 ∨ w = s0 ∨ w = s1 ∨ w = s0 * s1 ∨ w = s1 * s0 ∨ w = s0 * s1 * s0 := by
  revert w
  decide

/-- A list of fewer than three letters. -/
theorem short (c : List (Fin 2)) (h : c.length < 3) :
    c = [] ∨ (∃ a, c = [a]) ∨ ∃ a b, c = [a, b] := by
  match c, h with
  | [], _ => exact Or.inl rfl
  | [a], _ => exact Or.inr (Or.inl ⟨a, rfl⟩)
  | [a, b], _ => exact Or.inr (Or.inr ⟨a, b, rfl⟩)
  | _ :: _ :: _ :: _, h => rw [List.length_cons, List.length_cons, List.length_cons] at h; omega

/-- A list of exactly two letters. -/
theorem two (c : List (Fin 2)) (h : c.length = 2) : ∃ a b, c = [a, b] := by
  match c, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

/-- A list of exactly three letters. -/
theorem three (c : List (Fin 2)) (h : c.length = 3) : ∃ a b d, c = [a, b, d] := by
  match c, h with
  | [a, b, d], _ => exact ⟨a, b, d, rfl⟩

/-- The length is `k` as soon as a word of length `k` exists and no shorter one (`k ≤ 3`). -/
theorem len_eq (w : Perm (Fin (2 + 1))) (l : List (Fin 2)) (hp : g l = w) (hk : l.length ≤ 3)
    (h0 : l.length > 0 → (1 : Perm (Fin (2 + 1))) ≠ w)
    (h1 : l.length > 1 → ∀ a : Fin 2, Perm.coxeterGen 2 a ≠ w)
    (h2 : l.length > 2 → ∀ a b : Fin 2, Perm.coxeterGen 2 a * Perm.coxeterGen 2 b ≠ w) :
    Perm.coxeterLength 2 w = l.length := by
  have hle := coxeterLength_le 2 l
  rw [show (l.map (Perm.coxeterGen 2)).prod = w from hp] at hle
  obtain ⟨c, hc, hcp⟩ := exists_word_length 2 w
  refine le_antisymm hle (Nat.not_lt.mp fun hlt => ?_)
  rcases short c (by omega) with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact h0 (by rw [← hc] at hlt; exact hlt) hcp
  · rw [List.length_singleton] at hc
    exact h1 (by omega) a (by rw [← hcp]; rfl)
  · rw [List.length_cons, List.length_singleton] at hc
    exact h2 (by omega) a b (by rw [← hcp]; rfl)

/-- `ℓ(s₀ s₁) = 2`. -/
theorem len01 : Perm.coxeterLength 2 (s0 * s1) = 2 :=
  len_eq (s0 * s1) [0, 1] rfl (by decide) (fun _ => by decide) (fun _ => by decide)
    (fun h => absurd h (by decide))

/-- `ℓ(s₁ s₀) = 2`. -/
theorem len10 : Perm.coxeterLength 2 (s1 * s0) = 2 :=
  len_eq (s1 * s0) [1, 0] rfl (by decide) (fun _ => by decide) (fun _ => by decide)
    (fun h => absurd h (by decide))

/-- `ℓ(s₀ s₁ s₀) = 3`. -/
theorem len010 : Perm.coxeterLength 2 (s0 * s1 * s0) = 3 :=
  len_eq (s0 * s1 * s0) [0, 1, 0] rfl (by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide)

/-- The chosen longest element of `S₃` is `s₀ s₁ s₀`. -/
theorem longest_two : Perm.longestElement 2 = s0 * s1 * s0 := by
  have hmax := coxeterLength_le_longestElement 2 (s0 * s1 * s0)
  rw [len010] at hmax
  rcases perm_two (Perm.longestElement 2) with h | h | h | h | h | h
  · rw [h, coxeterLength_one] at hmax; omega
  · rw [h, coxeterLength_coxeterGen] at hmax; omega
  · rw [h, coxeterLength_coxeterGen] at hmax; omega
  · rw [h, len01] at hmax; omega
  · rw [h, len10] at hmax; omega
  · exact h

/-- The chosen word of a permutation with a unique word of length `ℓ` of two letters. -/
theorem word_two (w : Perm (Fin (2 + 1))) (a b : Fin 2) (hl : Perm.coxeterLength 2 w = 2)
    (hu : ∀ c d : Fin 2, Perm.coxeterGen 2 c * Perm.coxeterGen 2 d = w → c = a ∧ d = b) :
    Perm.reducedWord 2 w = [a, b] := by
  obtain ⟨c, d, hcd⟩ := two _ (by rw [length_reducedWord, hl])
  have hp := (hWordSpec 2 w).2
  rw [hcd] at hp ⊢
  obtain ⟨rfl, rfl⟩ := hu c d (by rw [← hp]; rfl)
  rfl

/-- The chosen word of `s₀ s₁` is `[0, 1]`. -/
theorem word01 : Perm.reducedWord 2 (s0 * s1) = [0, 1] :=
  word_two _ 0 1 len01 (by decide)

/-- The chosen word of `s₁ s₀` is `[1, 0]`. -/
theorem word10 : Perm.reducedWord 2 (s1 * s0) = [1, 0] :=
  word_two _ 1 0 len10 (by decide)

/-- The chosen word of `w₀` is one of the two reduced words. -/
theorem word010 : Perm.reducedWord 2 (s0 * s1 * s0) = [0, 1, 0] ∨
    Perm.reducedWord 2 (s0 * s1 * s0) = [1, 0, 1] := by
  obtain ⟨a, b, d, h⟩ := three _ (by rw [length_reducedWord, len010])
  have hp := (hWordSpec 2 (s0 * s1 * s0)).2
  rw [h] at hp ⊢
  have key : ∀ a b d : Fin 2, Perm.coxeterGen 2 a * (Perm.coxeterGen 2 b *
      (Perm.coxeterGen 2 d * 1)) = s0 * s1 * s0 →
        [a, b, d] = [0, 1, 0] ∨ [a, b, d] = [1, 0, 1] := by
    decide
  exact key a b d hp

/-- The braid relation `∂₀ ∂₁ ∂₀ = ∂₁ ∂₀ ∂₁`, from the nilCoxeter action. -/
theorem braid : divDiff R (0 : Fin 2) * divDiff R 1 * divDiff R 0 =
    divDiff R 1 * divDiff R 0 * divDiff R 1 := by
  have hT (i : Fin 2) : nilCoxeterAction R (NilCoxeterAlgebra.T R i) = divDiff R i := by
    rw [nilCoxeterAction, NilCoxeterAlgebra.T, RingQuot.liftAlgHom_mkAlgHom_apply]
    exact FreeAlgebra.lift_ι_apply _ _
  rw [← hT, ← hT, ← map_mul, ← map_mul, ← map_mul, ← map_mul, NilCoxeterAlgebra.T,
    NilCoxeterAlgebra.T, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    RingQuot.mkAlgHom_rel R (NilCoxeterAlgebra.Rel.braid (0 : Fin 2) 1 rfl)]

/-- `∂_{s₀ s₁} = ∂₀ ∂₁`. -/
theorem dd01 : divDiffOfPerm R (s0 * s1) = divDiff R 0 * divDiff R 1 := by
  rw [divDiffOfPerm, word01, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_cons, List.prod_nil, mul_one]

/-- `∂_{s₁ s₀} = ∂₁ ∂₀`. -/
theorem dd10 : divDiffOfPerm R (s1 * s0) = divDiff R 1 * divDiff R 0 := by
  rw [divDiffOfPerm, word10, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_cons, List.prod_nil, mul_one]

/-- `∂_{w₀} = ∂₀ ∂₁ ∂₀`, whichever word was chosen. -/
theorem dd010 : divDiffOfPerm R (s0 * s1 * s0) = divDiff R 0 * divDiff R 1 * divDiff R 0 := by
  rw [divDiffOfPerm]
  rcases word010 with h | h <;>
    rw [h, List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_cons, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  exact (braid R).symm

omit [IsDomain R] in
/-- `s₀` on the variables. -/
theorem r0 : rename s0 (X 0 : MvPolynomial (Fin (2 + 1)) R) = X 1 ∧
    rename s0 (X 1 : MvPolynomial (Fin (2 + 1)) R) = X 0 ∧
    rename s0 (X 2 : MvPolynomial (Fin (2 + 1)) R) = X 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [rename_X] <;> exact congrArg X (by decide)

omit [IsDomain R] in
/-- `s₁` on the variables. -/
theorem r1 : rename s1 (X 0 : MvPolynomial (Fin (2 + 1)) R) = X 0 ∧
    rename s1 (X 1 : MvPolynomial (Fin (2 + 1)) R) = X 2 ∧
    rename s1 (X 2 : MvPolynomial (Fin (2 + 1)) R) = X 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [rename_X] <;> exact congrArg X (by decide)

/-- `∂₀ P = Q` from `(X₀ - X₁) Q = P - s₀ P`. -/
theorem d0 (P Q : MvPolynomial (Fin (2 + 1)) R) (h : (X 0 - X 1) * Q = P - rename s0 P) :
    divDiff R (0 : Fin 2) P = Q := divDiff_eq R 2 0 P Q h

/-- `∂₁ P = Q` from `(X₁ - X₂) Q = P - s₁ P`. -/
theorem d1 (P Q : MvPolynomial (Fin (2 + 1)) R) (h : (X 1 - X 2) * Q = P - rename s1 P) :
    divDiff R (1 : Fin 2) P = Q := divDiff_eq R 2 1 P Q h

omit [IsDomain R] in
/-- `x^δ = X₀² X₁` at `n = 2`. -/
theorem stair_two : stair R 2 = X 0 ^ 2 * X 1 := by
  rw [stair, Fin.prod_univ_three]
  rw [show ((0 : Fin (2 + 1)) : ℕ) = 0 from rfl, show ((1 : Fin (2 + 1)) : ℕ) = 1 from rfl,
    show ((2 : Fin (2 + 1)) : ℕ) = 2 from rfl, Nat.sub_zero, Nat.sub_self,
    show 2 - 1 = 1 from rfl, pow_one, pow_zero, mul_one]

/-- `∂₀(X₀² X₁) = X₀ X₁`. -/
theorem c1 : divDiff R (0 : Fin 2) (X 0 ^ 2 * X 1) = X 0 * X 1 :=
  d0 R _ _ (by rw [map_mul, map_pow, (r0 R).1, (r0 R).2.1]; ring)

/-- `∂₁(X₀² X₁) = X₀²`. -/
theorem c2 : divDiff R (1 : Fin 2) (X 0 ^ 2 * X 1) = X 0 ^ 2 :=
  d1 R _ _ (by rw [map_mul, map_pow, (r1 R).1, (r1 R).2.1]; ring)

/-- `∂₁(X₀ X₁) = X₀`. -/
theorem c3 : divDiff R (1 : Fin 2) (X 0 * X 1) = X 0 :=
  d1 R _ _ (by rw [map_mul, (r1 R).1, (r1 R).2.1]; ring)

/-- `∂₀(X₀²) = X₀ + X₁`. -/
theorem c4 : divDiff R (0 : Fin 2) (X 0 ^ 2) = X 0 + X 1 :=
  d0 R _ _ (by rw [map_pow, (r0 R).1]; ring)

/-- `∂₀ X₀ = 1`. -/
theorem c5 : divDiff R (0 : Fin 2) (X 0) = 1 :=
  d0 R _ _ (by rw [(r0 R).1]; ring)

/-- `∂₀(X₀ X₁) = 0`. -/
theorem c6 : divDiff R (0 : Fin 2) (X 0 * X 1) = 0 :=
  d0 R _ _ (by rw [map_mul, (r0 R).1, (r0 R).2.1]; ring)

/-- `∂₁(X₀ + X₁) = 1`. -/
theorem c7 : divDiff R (1 : Fin 2) (X 0 + X 1) = 1 :=
  d1 R _ _ (by rw [map_add, (r1 R).1, (r1 R).2.1]; ring)

/-- `𝔖_1 = 1`. -/
theorem schub_1 : schubertPolynomial R (1 : Perm (Fin (2 + 1))) = 1 := by
  rw [schubertPolynomial_eq_stair, inv_one, one_mul, longest_two, dd010, stair_two,
    Module.End.mul_apply, Module.End.mul_apply, c1, c3, c5]

/-- `𝔖_{s₀} = X₀`. -/
theorem schub_s0 : schubertPolynomial R s0 = X 0 := by
  rw [schubertPolynomial_eq_stair, longest_two, show s0⁻¹ * (s0 * s1 * s0) = s1 * s0 by decide,
    dd10, stair_two, Module.End.mul_apply, c1, c3]

/-- `𝔖_{s₁} = X₀ + X₁`. -/
theorem schub_s1 : schubertPolynomial R s1 = X 0 + X 1 := by
  rw [schubertPolynomial_eq_stair, longest_two, show s1⁻¹ * (s0 * s1 * s0) = s0 * s1 by decide,
    dd01, stair_two, Module.End.mul_apply, c2, c4]

/-- `𝔖_{s₀ s₁} = X₀ X₁`. -/
theorem schub_s0s1 : schubertPolynomial R (s0 * s1) = X 0 * X 1 := by
  rw [schubertPolynomial_eq_stair, longest_two,
    show (s0 * s1)⁻¹ * (s0 * s1 * s0) = s0 by decide, divDiffOfPerm_coxeterGen, stair_two, c1]

/-- `𝔖_{s₁ s₀} = X₀²`. -/
theorem schub_s1s0 : schubertPolynomial R (s1 * s0) = X 0 ^ 2 := by
  rw [schubertPolynomial_eq_stair, longest_two,
    show (s1 * s0)⁻¹ * (s0 * s1 * s0) = s1 by decide, divDiffOfPerm_coxeterGen, stair_two, c2]

/-- `𝔖_{w₀} = X₀² X₁`. -/
theorem schub_w0 : schubertPolynomial R (s0 * s1 * s0) = X 0 ^ 2 * X 1 := by
  rw [schubertPolynomial_eq_stair, longest_two, inv_mul_cancel, divDiffOfPerm_one, stair_two]
  rfl

/-- `X₀² ≠ X₀ X₁`. -/
theorem sq_ne : (X 0 ^ 2 : MvPolynomial (Fin (2 + 1)) R) ≠ X 0 * X 1 := by
  intro h
  have := congrArg (eval (fun k : Fin (2 + 1) => if k = 0 then (1 : R) else 0)) h
  rw [eval_pow, eval_mul, eval_X, eval_X, if_pos rfl, if_neg (by decide), one_pow,
    mul_zero] at this
  exact one_ne_zero this

/-- ROW THAT FAILS FOR `w w₀`: the other order gives `X₀²`, not `𝔖_{s₀ s₁} = X₀ X₁`. -/
theorem wrong_order : divDiffOfPerm R (s0 * s1 * Perm.longestElement 2) (stair R 2) ≠
    schubertPolynomial R (s0 * s1) := by
  rw [schub_s0s1, longest_two, show s0 * s1 * (s0 * s1 * s0) = s1 by decide,
    divDiffOfPerm_coxeterGen, stair_two, c2]
  exact sq_ne R

/-- ROW THAT FAILS FOR THE OTHER SIGN: with Rouquier's `demazure` in place of Lauda's `∂`,
`𝔖_1` would be `-1`, not `1` (over `ℤ`). -/
theorem wrong_sign : ((Perm.reducedWord 2 ((1 : Perm (Fin (2 + 1)))⁻¹ *
    Perm.longestElement 2)).map (demazure ℤ)).prod (stair ℤ 2) ≠
    schubertPolynomial ℤ (1 : Perm (Fin (2 + 1))) := by
  have hd (i : Fin 2) (P : MvPolynomial (Fin (2 + 1)) ℤ) : demazure ℤ i P = -divDiff ℤ i P := by
    rw [divDiff, LinearMap.neg_apply, neg_neg]
  have hv : ((Perm.reducedWord 2 ((1 : Perm (Fin (2 + 1)))⁻¹ *
      Perm.longestElement 2)).map (demazure ℤ)).prod (stair ℤ 2) = -1 := by
    rw [inv_one, one_mul, longest_two, stair_two]
    rcases word010 with h | h <;>
      rw [h, List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_cons, List.prod_cons, List.prod_nil, mul_one, Module.End.mul_apply,
        Module.End.mul_apply]
    · simp only [hd, map_neg, neg_neg, c1, c3, c5]
    · simp only [hd, map_neg, neg_neg, c2, c4, c7]
  rw [hv, schub_1]
  intro hc
  have := congrArg (eval fun _ => (0 : ℤ)) hc
  rw [map_neg, map_one] at this
  exact absurd this (by decide)

/-- `∂_{s₁} 𝔖_{s₀ s₁} = 𝔖_{s₀}` (here `w u⁻¹ = s₀`, lengths `1 + 1 = 2`). -/
theorem trans_s1 : divDiffOfPerm R s1 (schubertPolynomial R (s0 * s1)) =
    schubertPolynomial R (s0 * s1 * s1⁻¹) := by
  rw [divDiffOfPerm_coxeterGen, schub_s0s1, c3, show s0 * s1 * s1⁻¹ = s0 by decide, schub_s0]

/-- `∂_{s₀} 𝔖_{s₀ s₁} = 0` (here `ℓ(w u⁻¹) = 3 ≠ 1`). -/
theorem trans_s0 : divDiffOfPerm R s0 (schubertPolynomial R (s0 * s1)) = 0 := by
  rw [divDiffOfPerm_coxeterGen, schub_s0s1, c6]

/-- The mirrored rule (`u⁻¹ w` for `w u⁻¹`) FAILS at `u = s₁`, `w = s₀ s₁`: it predicts `0`. -/
theorem mirrored_fails : ¬(divDiffOfPerm R s1 (schubertPolynomial R (s0 * s1)) =
    if Perm.coxeterLength 2 (s1⁻¹ * (s0 * s1)) + Perm.coxeterLength 2 s1 =
      Perm.coxeterLength 2 (s0 * s1)
    then schubertPolynomial R (s1⁻¹ * (s0 * s1)) else 0) := by
  rw [show s1⁻¹ * (s0 * s1) = s1 * s0 * s1 by decide,
    show s1 * s0 * s1 = s0 * s1 * s0 by decide, len010, len01, coxeterLength_coxeterGen,
    if_neg (by omega), divDiffOfPerm_coxeterGen, schub_s0s1, c3]
  exact X_ne_zero 0

/-- (T4) `∂_{s₀} ∂_{s₁ s₀} = ∂_{w₀}` (lengths `1 + 2 = 3`: the braid is exercised). -/
theorem mul_braid : divDiffOfPerm R s0 * divDiffOfPerm R (s1 * s0) =
    divDiffOfPerm R (s0 * (s1 * s0)) := by
  rw [divDiffOfPerm_coxeterGen, dd10, ← mul_assoc, ← mul_assoc, dd010]

/-- (T5) `inv(s₀ s₁) = 2`. -/
theorem inv01 : inversionCount 2 (s0 * s1) = 2 := by decide

/-- Row on the bare `schubertBasis'` at `n = 2`: its six vectors are the six values above. -/
theorem basis_two : schubertBasis' R 2 1 = 1 ∧ schubertBasis' R 2 s0 = X 0 ∧
    schubertBasis' R 2 s1 = X 0 + X 1 ∧ schubertBasis' R 2 (s0 * s1) = X 0 * X 1 ∧
    schubertBasis' R 2 (s1 * s0) = X 0 ^ 2 ∧
    schubertBasis' R 2 (s0 * s1 * s0) = X 0 ^ 2 * X 1 := by
  unfold schubertBasis' schubertBasis
  simp only [Module.Basis.mk_apply]
  exact ⟨schub_1 R, schub_s0 R, schub_s1 R, schub_s0s1 R, schub_s1s0 R, schub_w0 R⟩

/-- Rules out a definition using `w ↦ w⁻¹`: on the bare `schubertBasis'` over `ℤ`:
`𝔖_{s₀ s₁} = X₀ X₁`, where the inverse gives `𝔖_{s₁ s₀} = X₀²`. -/
theorem killer_M1 : schubertBasis' ℤ 2 (s0 * s1) = X 0 * X 1 := by
  unfold schubertBasis' schubertBasis
  rw [Module.Basis.mk_apply, schub_s0s1]

/-- Catches a definition with the shift `w ↦ w w₀`: on the bare `schubertBasis'` over `ℤ`: `𝔖_1 = 1`,
where the shift gives `𝔖_{w₀} = X₀² X₁`. -/
theorem killer_M2 : schubertBasis' ℤ 2 1 = 1 := by
  unfold schubertBasis' schubertBasis
  rw [Module.Basis.mk_apply, schub_1]

/-- Row: independence and spanning at `n = 2`, from the leaf (together the ungraded clause of the
paragraph after Proposition 3.4; neither is a printed sentence of it). -/
theorem halves_two : LinearIndependent (symmetricSubalgebra (Fin (2 + 1)) R)
      (schubertPolynomial R (n := 2)) ∧
    ⊤ ≤ Submodule.span (symmetricSubalgebra (Fin (2 + 1)) R)
      (Set.range (schubertPolynomial R (n := 2))) :=
  ⟨schubertPolynomial_linearIndependent R 2, schubertPolynomial_span_eq_top R 2⟩

end MvPolynomial.Schubert.SanityTwo
