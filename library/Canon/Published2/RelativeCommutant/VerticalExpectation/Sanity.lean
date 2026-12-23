/-
Tests of the vertical expectations of the higher relative commutants.
-/
import Canon.Published2.RelativeCommutant.VerticalExpectation
import Canon.Lemmas.Subfactor.TowerExtremal
import Canon.Lemmas.Subfactor.TowerLeftExpectation
import Canon.Lemmas.Subfactor.TowerPositive
import Canon.Subfactor.Extremal
import Canon.Subfactor.JonesTower.Sanity
import Canon.Subfactor.StandardInvariant
import Canon.Subfactor.TraceExpectation
import Canon.Subfactor.TraceExpectation.Sanity
import Canon.Lemmas.Links2.RelativeCommutant.VerticalExpectation

/-!
# Tests of the vertical expectations

Every Jones tower has its vertical expectations, and their values do not depend on the dual bases;
for a basis in the sense of Pimsner and Popa they are given by the formula of Jones.  A vertical
expectation is a conditional expectation, it is implemented by the Jones projections, it commutes
with the horizontal expectations, and its value at a Jones projection is the inverse of the index.
The vertical expectations of the standard invariant are of this kind, and for an extremal inclusion
the first one preserves the trace. The vertical expectations are the restrictions of the
expectations between the commutants of the levels.
-/

namespace Published2.RelativeCommutant.VerticalExpectationSanity

open Subfactor

universe u v w

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {i j : ℕ} {E : B → B} {x : B}

/-- An element of a relative commutant commutes with the smaller algebra. -/
theorem comm_of_mem {S R : StarSubalgebra ℂ B} (hx : x ∈ relativeCommutant S R) :
    ∀ s ∈ S, s * x = x * s :=
  (Tower.mem_relativeCommutant_iff.1 hx).2

/-! ### Existence and the formula -/

/-- The value is given by the formula for every pair of dual bases. -/
theorem apply_eq (h : IsVerticalExpectation N M T e tr i j E) {n : ℕ} {a b : Fin n → B}
    (ha : ∀ k, a k ∈ T (i + 1)) (hb : ∀ k, b k ∈ T (i + 1)) (hab : ∑ k, a k * e (i + 1) * b k = 1)
    (hx : x ∈ relativeCommutant (T i) (T j)) : E x = tr (e 1) • ∑ k, a k * x * b k := by
  obtain ⟨hJ, -, n', a', b', ha', hb', hab', hE⟩ := h
  rw [hE x hx, ← Tower.lexp_apply hJ.isAlgebraic ⟨ha', hb', hab'⟩ (comm_of_mem hx),
    Tower.lexp_apply hJ.isAlgebraic ⟨ha, hb, hab⟩ (comm_of_mem hx)]

/-- Two vertical expectations agree. -/
theorem eq_of_isVerticalExpectation {E' : B → B} (h : IsVerticalExpectation N M T e tr i j E)
    (h' : IsVerticalExpectation N M T e tr i j E') (hx : x ∈ relativeCommutant (T i) (T j)) :
    E x = E' x := by
  obtain ⟨hJ, -, n', a', b', ha', hb', hab', hE⟩ := h'
  rw [hE x hx, apply_eq h ha' hb' hab' hx]

/-- **The formula of Jones**: `T (i + 1)` has a basis over `T i`, a finite family `b` with
`∑ b * e (i + 1) * star b = 1`, and the vertical expectation is `τ` times `x ↦ ∑ b * x * star b`. -/
theorem exists_basis (hJ : IsJonesTower N M T e tr) (hij : i < j) :
    ∃ (n : ℕ) (b : Fin n → B), (∀ k, b k ∈ T (i + 1)) ∧ ∑ k, b k * e (i + 1) * star (b k) = 1 ∧
      IsVerticalExpectation N M T e tr i j fun x => tr (e 1) • ∑ k, b k * x * star (b k) := by
  obtain ⟨n, b, hb⟩ := Tower.exists_isBasisPairAt_star hJ i
  exact ⟨n, b, hb.1, hb.2.2, hJ, hij, n, b, _, hb.1, hb.2.1, hb.2.2, fun x _ => rfl⟩

/-- It is the map that the library uses for the vertical expectations of a tower. -/
theorem isVerticalExpectation_lexp (hJ : IsJonesTower N M T e tr) (hij : i < j) :
    IsVerticalExpectation N M T e tr i j (Tower.lexp T e tr i) := by
  obtain ⟨n, a, b, hab⟩ := Tower.exists_isBasisPairAt hJ.isAlgebraic i
  exact ⟨hJ, hij, n, a, b, hab.1, hab.2.1, hab.2.2,
    fun x hx => Tower.lexp_apply hJ.isAlgebraic hab (comm_of_mem hx)⟩

/-- The values are those of that map. -/
theorem apply_eq_lexp (h : IsVerticalExpectation N M T e tr i j E)
    (hx : x ∈ relativeCommutant (T i) (T j)) : E x = Tower.lexp T e tr i x :=
  eq_of_isVerticalExpectation h (isVerticalExpectation_lexp h.1 h.2.1) hx

/-- The factor in the formula is the inverse of the index. -/
theorem jonesIndex_eq (h : IsVerticalExpectation N M T e tr i j E) :
    VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (tr (e 1)).re⁻¹ :=
  h.1.jonesIndex_eq

/-! ### It is a conditional expectation -/

/-- The values lie in the smaller relative commutant. -/
theorem apply_mem (h : IsVerticalExpectation N M T e tr i j E)
    (hx : x ∈ relativeCommutant (T i) (T j)) : E x ∈ relativeCommutant (T (i + 1)) (T j) := by
  rw [apply_eq_lexp h hx]
  exact Tower.lexp_mem_relativeCommutant h.1.isAlgebraic h.2.1 hx

/-- The elements of the smaller relative commutant are fixed. -/
theorem apply_of_mem (h : IsVerticalExpectation N M T e tr i j E)
    (hx : x ∈ relativeCommutant (T (i + 1)) (T j)) : E x = x := by
  have hx' : x ∈ relativeCommutant (T i) (T j) := Tower.mem_relativeCommutant_iff.2
    ⟨(Tower.mem_relativeCommutant_iff.1 hx).1,
      fun s hs => comm_of_mem hx s (h.1.isAlgebraic.mono i hs)⟩
  rw [apply_eq_lexp h hx', Tower.lexp_of_comm h.1.isAlgebraic (comm_of_mem hx)]

/-- It is a map of bimodules over the smaller relative commutant. -/
theorem apply_mul_mul (h : IsVerticalExpectation N M T e tr i j E) {a b : B}
    (ha : a ∈ relativeCommutant (T (i + 1)) (T j)) (hb : b ∈ relativeCommutant (T (i + 1)) (T j))
    (hx : x ∈ relativeCommutant (T i) (T j)) : E (a * x * b) = a * E x * b := by
  have hle : relativeCommutant (T (i + 1)) (T j) ≤ relativeCommutant (T i) (T j) := fun y hy =>
    Tower.mem_relativeCommutant_iff.2 ⟨(Tower.mem_relativeCommutant_iff.1 hy).1,
      fun s hs => comm_of_mem hy s (h.1.isAlgebraic.mono i hs)⟩
  rw [apply_eq_lexp h (mul_mem (mul_mem (hle ha) hx) (hle hb)), apply_eq_lexp h hx,
    Tower.lexp_mul_right h.1.isAlgebraic (comm_of_mem hb) (comm_of_mem (mul_mem (hle ha) hx)),
    Tower.lexp_mul_left h.1.isAlgebraic (comm_of_mem ha) (comm_of_mem hx)]

/-- It preserves adjoints. -/
theorem apply_star (h : IsVerticalExpectation N M T e tr i j E)
    (hx : x ∈ relativeCommutant (T i) (T j)) : E (star x) = star (E x) := by
  rw [apply_eq_lexp h hx, apply_eq_lexp h (star_mem hx),
    Tower.lexp_star h.1.isAlgebraic (comm_of_mem hx)]

/-- It is faithful. -/
theorem eq_zero_of_apply_star_mul_self (h : IsVerticalExpectation N M T e tr i j E)
    (hx : x ∈ relativeCommutant (T i) (T j)) (h0 : E (star x * x) = 0) : x = 0 := by
  obtain ⟨n, b, hb⟩ := Tower.exists_isBasisPairAt_star h.1 i
  rw [apply_eq_lexp h (mul_mem (star_mem hx) hx)] at h0
  exact Tower.lexp_star_mul_self_eq_zero h.1.isAlgebraic hb
    (Tower.mem_relativeCommutant_iff.1 hx).1 (comm_of_mem hx) h0

/-! ### The Jones projections -/

/-- The value at the Jones projection `e (i + 1)` is the inverse of the index. -/
theorem apply_e (h : IsVerticalExpectation N M T e tr i j E) (hij : i + 2 ≤ j) :
    E (e (i + 1)) = tr (e 1) • 1 := by
  rw [apply_eq_lexp h (Tower.mem_relativeCommutant_iff.2 ⟨h.1.isAlgebraic.mono_le hij
    (h.1.isAlgebraic.e_mem i), fun _ hs => (h.1.isAlgebraic.e_commute i hs).symm⟩),
    Tower.lexp_e h.1.isAlgebraic i]

/-- A computed value: there is a Jones tower of index `4`, and its first vertical expectation takes
the unit to itself and the first Jones projection to `1 / 4`. -/
theorem exists_isVerticalExpectation :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (E : B → B),
      IsVerticalExpectation N M T e tr 0 2 E ∧ tr (e 1) = 1 / 4 ∧ E 1 = 1 ∧
        E (e 1) = (1 / 4 : ℂ) • 1 := by
  obtain ⟨N, M, B, i1, i2, i3, i4, T, e, tr, hJ, hind⟩ :=
    JonesTowerSanity.exists_isJonesTower_jonesIndex_eq_sq 2 two_ne_zero
  have h := isVerticalExpectation_lexp hJ two_pos
  have hτ : tr (e 1) = 1 / 4 := by
    rw [JonesTowerSanity.tr_e_eq_inv_jonesIndex hJ 0, hind]
    norm_num
  exact ⟨_, _, _, _, N, M, B, i1, i2, i3, i4, T, e, tr, _, h, hτ, apply_of_mem h (one_mem _),
    (apply_e h le_rfl).trans (by rw [hτ])⟩

/-- The Jones projection `e (i + 1)` implements the vertical expectation of the elements that
commute with `T (i + 1)`. -/
theorem e_mul_mul_e (h : IsVerticalExpectation N M T e tr (i + 1) j E)
    (hx : x ∈ relativeCommutant (T (i + 1)) (T j)) :
    e (i + 1) * x * e (i + 1) = E x * e (i + 1) := by
  rw [apply_eq_lexp h hx, Tower.e_mul_mul_e_eq_lexp h.1.isAlgebraic (comm_of_mem hx)]

/-! ### Comparison with the other notions -/

/-- **The commuting squares**: the vertical expectations commute with the horizontal one, the
trace-preserving expectation `F` of `T (j + 1)` onto `T j`. -/
theorem horizontal_comm {E' F : B → B} (h : IsVerticalExpectation N M T e tr i j E)
    (h' : IsVerticalExpectation N M T e tr i (j + 1) E')
    (hF : IsTraceExpectation tr (T j) (T (j + 1)) F)
    (hx : x ∈ relativeCommutant (T i) (T (j + 1))) : E (F x) = F (E' x) := by
  have hc := Tower.isTraceExpectation_cexp h.1.isAlgebraic j
  have hxc := hF.apply_eq_apply hc (Tower.mem_relativeCommutant_iff.1 hx).1
  have hm := Tower.cexp_mem_relativeCommutant h.1.isAlgebraic h.2.1.le hx
  rw [hF.apply_eq_apply hc (Tower.mem_relativeCommutant_iff.1 (apply_mem h' hx)).1, hxc,
    apply_eq_lexp h hm, apply_eq_lexp h' hx, Tower.cexp_lexp h.1.isAlgebraic h.2.1 hx]

/-- The vertical expectations of the standard invariant of `N ⊆ M` are the vertical expectations of
the relative commutants of a Jones tower. -/
theorem exists_condL_eq {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {𝔄 : Type v} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄} (hG : IsStandardInvariant N M G) :
    ∃ (B : Type (max v w)) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B)),
      (∀ i j x, x ∈ G.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j)) ∧
      ∀ {i j : ℕ}, i < j → ∃ E : B → B, IsVerticalExpectation N M T e tr i j E ∧
        ∀ x : G.alg i j, (φ (G.condL i j x) : B) = E (φ x) := by
  obtain ⟨-, B, i1, i2, i3, i4, T, e, tr, hT, φ, hφ, -, -, hφL⟩ := hG
  refine ⟨B, i1, i2, i3, i4, T, e, tr, φ, hφ, fun {i j} hij => ?_⟩
  obtain ⟨n, a, b, ha, hb, hab, hL⟩ := hφL i
  exact ⟨fun x => tr (e 1) • ∑ k, a k * x * b k,
    ⟨hT, hij, n, a, b, ha, hb, hab, fun _ _ => rfl⟩, hL j⟩

/-- For an extremal inclusion the vertical expectation onto the commutant of `M` is the one that
preserves the trace. -/
theorem eq_of_isExtremal {F : B → B} (h : IsVerticalExpectation N M T e tr 0 j E)
    (hext : IsExtremal N M) (hF : IsTraceExpectation tr (relativeCommutant (T 1) (T j))
      (relativeCommutant (T 0) (T j)) F) (hx : x ∈ relativeCommutant (T 0) (T j)) : E x = F x := by
  obtain ⟨n, a, b, hab, hab'⟩ := Tower.exists_isBasisPair_of_isExtremal h.1 hext
  rw [apply_eq h hab.1 hab.2.1 hab.2.2 hx]
  exact (Tower.isTraceExpectation_sum_mul_mul h.1.isAlgebraic hab hab'
    (Tower.exists_eq_smul_one_of_mem_relativeCommutant_zero h.1) j).apply_eq_apply hF hx

/-- The vertical expectations are the restrictions of the expectation of the commutant of a level
onto the commutant of the next level. -/
theorem isVerticalExpectation_iff_commutantExpectation (h : IsJonesTower N M T e tr) (hij : i < j)
    {ι : Type*} [Fintype ι] {b : ι → T (i + 1)}
    (hb : ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1) :
    IsVerticalExpectation N M T e tr i j E ↔ ∀ x (hx : x ∈ relativeCommutant (T i) (T j)),
      E x = Published.Subfactor.commutantExpectation h i hb ⟨x, hx.1⟩ :=
  RelativeCommutant.isVerticalExpectation_iff_commutantExpectation h hij hb

end Published2.RelativeCommutant.VerticalExpectationSanity
