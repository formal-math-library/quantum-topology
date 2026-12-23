/-
The positive elements of the torus of a seed, and the bracelets among them.
-/
import Canon.Algebra.PositiveBasis
import Canon.Skein.MullerBracelet.Proofs.Positivity.TracePositive

/-!
# Bracelets are positive in every triangulation

In the seed of a triangulation the coefficients of a quantum bracelet on the Weyl ordered monomials
are Laurent polynomials in `v` with nonnegative coefficients.

## Main definitions

* `FurtherProofs.positiveTorus`

## Main results

* `FurtherProofs.aeval_chebyshev_mem`
* `FurtherProofs.quantumBracelet_mem_positiveTorus`
-/

noncomputable section

open Function Polynomial Canon Canon.MarkedSurface Canon.TriangleGluing Canon.BasedQuantumTorus
open scoped LaurentPolynomial

namespace FurtherProofs

/-- **Positivity of the Chebyshev polynomials.** At a positive element of the form `a + a⁻¹ + r`
with `a`, `a⁻¹` and `r` positive, the polynomials with `C n (t + t⁻¹) = t ^ n + t⁻¹ ^ n` take
positive values. -/
theorem aeval_chebyshev_mem {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {P : Subsemiring A}
    {a b r : A} (hab : a * b = 1) (hba : b * a = 1) (ha : a ∈ P) (hb : b ∈ P) (hr : r ∈ P)
    (n : ℕ) : aeval (a + b + r) (Chebyshev.C k (n + 1)) ∈ P := by
  set s : ℤ → A := fun n => aeval (a + b + r) (Chebyshev.S k n) with hs
  have hrec : ∀ n, s (n + 1) = (a + b + r) * s n - s (n - 1) := fun n => by
    simp only [hs, Chebyshev.S_add_one, map_sub, map_mul, aeval_X]
  have key : ∀ n : ℕ, s n ∈ P ∧ s n - b * s (n - 1) ∈ P ∧ s n - a * s (n - 1) ∈ P := by
    intro n
    induction n with
    | zero => simp [hs, P.one_mem]
    | succ n ih =>
      obtain ⟨h₀, h₁, h₂⟩ := ih
      have e₁ : s (n + 1) - b * s n = a * (s n - b * s (n - 1)) + r * s n := by
        rw [hrec, mul_sub, ← mul_assoc a b, hab]
        noncomm_ring
      have e₂ : s (n + 1) - a * s n = b * (s n - a * s (n - 1)) + r * s n := by
        rw [hrec, mul_sub, ← mul_assoc b a, hba]
        noncomm_ring
      have h₁' := P.add_mem (P.mul_mem ha h₁) (P.mul_mem hr h₀)
      push_cast
      rw [add_sub_cancel_right]
      refine ⟨?_, e₁ ▸ h₁', e₂ ▸ P.add_mem (P.mul_mem hb h₂) (P.mul_mem hr h₀)⟩
      rw [← sub_add_cancel (s (n + 1)) (b * s n), e₁]
      exact P.add_mem h₁' (P.mul_mem hb h₀)
  obtain ⟨h₀, h₁, h₂⟩ := key n
  have e : aeval (a + b + r) (Chebyshev.C k (n + 1)) =
      a * (s n - b * s (n - 1)) + b * (s n - a * s (n - 1)) + r * s n := by
    rw [Chebyshev.C_eq_S_sub_X_mul_S, add_sub_cancel_right]
    simp only [map_sub, map_mul, aeval_X, map_ofNat]
    change 2 * s (n + 1) - _ * s n = _
    rw [hrec, mul_sub a, mul_sub b, ← mul_assoc a b, ← mul_assoc b a, hab, hba]
    noncomm_ring
  rw [e]
  exact P.add_mem (P.add_mem (P.mul_mem ha h₁) (P.mul_mem hb h₂)) (P.mul_mem hr h₀)

/-- Powers of the variable have nonnegative coefficients. -/
theorem zpow_halfVariable_mem_nonneg (z : ℤ) :
    ((halfVariable ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ∈ LaurentPolynomial.nonneg ℤ := fun n => by
  classical
  rw [coe_halfVariable_zpow, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  split_ifs
  exacts [zero_le_one, le_rfl]

section Seed

variable {ι D : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι} [DivisionRing D]
  [Algebra ℤ[T;T⁻¹] D] (Q : QuantumSeed halfVariable D ex)

/-- The combinations of the Weyl ordered monomials of a seed whose coefficients are Laurent
polynomials in `v` with nonnegative coefficients. -/
def positiveTorus : Subsemiring D where
  carrier := {x | ∃ L : (ι → ℤ) →₀ ℤ[T;T⁻¹], (∀ a, L a ∈ LaurentPolynomial.nonneg ℤ) ∧
    Finsupp.linearCombination ℤ[T;T⁻¹] Q.M L = x}
  zero_mem' := ⟨0, fun a => Subsemiring.zero_mem _, map_zero _⟩
  one_mem' := ⟨Finsupp.single 0 1, fun a => by
    classical
    rw [Finsupp.single_apply]
    split_ifs
    exacts [Subsemiring.one_mem _, Subsemiring.zero_mem _], by simp [Q.M_zero]⟩
  add_mem' := by
    rintro _ _ ⟨L, hL, rfl⟩ ⟨L', hL', rfl⟩
    exact ⟨L + L', fun a => Subsemiring.add_mem _ (hL a) (hL' a), map_add _ _ _⟩
  mul_mem' := by
    classical
    rintro _ _ ⟨L, hL, rfl⟩ ⟨L', hL', rfl⟩
    refine ⟨∑ a ∈ L.support, ∑ b ∈ L'.support, Finsupp.single (a + b)
      (L a * L' b * ((halfVariable ^ Q.pairing a b : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])), fun c => ?_, ?_⟩
    · simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
      refine Subsemiring.sum_mem _ fun a _ => Subsemiring.sum_mem _ fun b _ => ?_
      split_ifs
      exacts [Subsemiring.mul_mem _ (Subsemiring.mul_mem _ (hL a) (hL' b))
        (zpow_halfVariable_mem_nonneg _), Subsemiring.zero_mem _]
    · simp only [map_sum, Finsupp.linearCombination_single]
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
        Finsupp.sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [smul_mul_smul_comm, Q.M_mul_M, smul_smul]

/-- The Weyl ordered monomials are positive. -/
theorem M_mem_positiveTorus (a : ι → ℤ) : Q.M a ∈ positiveTorus Q := by
  classical
  refine ⟨Finsupp.single a 1, fun b => ?_, by simp⟩
  rw [Finsupp.single_apply]
  split_ifs
  exacts [Subsemiring.one_mem _, Subsemiring.zero_mem _]

variable {Q}

/-- Multiples of positive elements by positive coefficients are positive. -/
theorem smul_mem_positiveTorus {r : ℤ[T;T⁻¹]} (hr : r ∈ LaurentPolynomial.nonneg ℤ) {x : D}
    (hx : x ∈ positiveTorus Q) : r • x ∈ positiveTorus Q := by
  obtain ⟨L, hL, rfl⟩ := hx
  exact ⟨r • L, fun a => Subsemiring.mul_mem _ hr (hL a), map_smul _ _ _⟩

/-- A positive element less two monomials, where it has coefficient one, is positive. -/
theorem sub_mem_positiveTorus {x : D} (hx : x ∈ positiveTorus Q) {g h : ι → ℤ} {E : Set (ι → ℤ)}
    (hxE : x - (Q.M g + Q.M h) ∈ Submodule.span ℤ[T;T⁻¹] (Q.M '' (E \ {g, h}))) :
    x - (Q.M g + Q.M h) ∈ positiveTorus Q := by
  classical
  obtain ⟨L, hL, rfl⟩ := hx
  obtain ⟨L', hL', e⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 hxE
  refine ⟨L', fun a => ?_, e⟩
  by_cases ha : a ∈ L'.support
  swap
  · rw [Finsupp.notMem_support_iff.1 ha]
    exact Subsemiring.zero_mem _
  have key : L = L' + (Finsupp.single g 1 + Finsupp.single h 1) :=
    Q.linearIndependent_M.finsuppLinearCombination_injective <| by
      rw [map_add, e, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        one_smul, one_smul, sub_add_cancel]
  have hne : a ≠ g ∧ a ≠ h := by simpa using (hL' ha).2
  have := hL a
  rwa [key, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hne.1,
    Finsupp.single_eq_of_ne hne.2, add_zero, add_zero] at this

end Seed

variable {S : Canon.MarkedSurface} {B : ShiftBoxes S} {T : IdealTriangulation S} {D : Type}
  [DivisionRing D] [Algebra ℤ[T;T⁻¹] D]
  {ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D}
  {Q : QuantumSeed halfVariable D T.gluing.interiorEdges}

/-- One curve, or any number of arcs, without crossings are positive in the seed of a
triangulation. -/
theorem apply_mk_mem_positiveTorus (hQ : T.IsTriangulationSeed ι Q) {G : CurveDiagram S}
    (hG : G.IsCrossingless) {c : Fin T.numFaces × Fin 3 → ℕ} (hc : B.HasNormalColour T G c)
    (hone : G.numCurves = 1 ∨ ∀ i, G.isArc i = true) :
    ι (MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable hG.flatLink) ∈ positiveTorus Q := by
  obtain ⟨μ, hμ, hbal, hz, hpos⟩ := exists_positiveTrace B T (halfVariable : ℤ[T;T⁻¹]ˣ)
  choose z hz using hz
  have hlink := fun i => (hQ.2.2.2 i).1
  obtain ⟨φ, hφ, hgen, hcoef⟩ := T.exists_torusCoordinates hQ.1 μ hμ hbal hlink z hz
  obtain ⟨g, -, hg, hι⟩ := hQ.exists_comp_eq hφ hgen
  set X := MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable hG.flatLink
  refine ⟨(basis halfVariable T.gluing.orientationMatrix).repr (φ X), fun a => ?_, ?_⟩
  · have h := Subsemiring.mul_mem _ (zpow_halfVariable_mem_nonneg (-(z ⬝ᵥ a)))
      (hpos _ zpow_halfVariable_mem_nonneg G hG c hc hone (∑ i, a i • T.gluing.edgeVector i))
    rwa [hcoef, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_mul] at h
  · rw [hι, AlgHom.comp_apply]
    conv_rhs => rw [← sum_repr_smul_monomial _ _ (φ X), map_sum]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, hg]

/-- The colouring of a diagram that is not empty does not vanish. -/
theorem exists_colour_ne_zero {G : CurveDiagram S} {c : Fin T.numFaces × Fin 3 → ℕ}
    (hc : B.HasNormalColour T G c) (i : Fin G.numCurves) : ∃ l, c l ≠ 0 := by
  obtain ⟨hG, h, H, α, hi, -, hc⟩ := hc
  obtain ⟨G', Tp, π, β, htri, hG', hn⟩ := hc.exists_isNormal
  obtain ⟨lab, -, -, -, -, -, hlab, -⟩ := hn.exists_strandLabel htri hG' hc
  have hloops : Fintype.card (ShiftBoxes.LoopIndex hG.flatLink) = α.numLoops := hi.numLoops_eq
  have harcs : Fintype.card (ShiftBoxes.ArcIndex hG.flatLink) = α.numArcs := numArcs_eq hi
  have hs : Nonempty (Fin α.numLoops ⊕ Fin α.numArcs) := by
    rcases hb : G.isArc i with _ | _
    · exact ⟨.inl ⟨0, hloops ▸ Fintype.card_pos_iff.2 ⟨⟨i, hb⟩⟩⟩⟩
    · exact ⟨.inr ⟨0, harcs ▸ Fintype.card_pos_iff.2 ⟨⟨i, hb⟩⟩⟩⟩
  obtain ⟨⟨l, j⟩, -⟩ := hlab hs.some
  by_contra! h0
  exact Nat.not_lt_zero _ (j.2.trans_eq (congrArg₂ (· + ·) (h0 _) (h0 _)))

/-- The curves of a lamination have colourings. -/
theorem exists_hasNormalColour_single (B : ShiftBoxes S) (T : IdealTriangulation S)
    (μ : IntegerLamination S) (i : Fin μ.numCurves) : ∃ c, B.HasNormalColour T (μ.single i) c :=
  ShiftBoxes.exists_hasNormalColour ⟨μ.isIrreducible.1.single i, fun _ => μ.isIrreducible.2 i⟩

/-- **Bracelets are positive in every triangulation.** -/
theorem quantumBracelet_mem_positiveTorus (hQ : T.IsTriangulationSeed ι Q)
    (μ : IntegerLamination S) :
    ι (μ.quantumBracelet ℤ[T;T⁻¹] halfVariable) ∈ positiveTorus Q := by
  classical
  have hb := hQ.1
  obtain ⟨B⟩ := exists_shiftBoxes hb
  have hsingle := fun i => μ.isIrreducible.1.single i
  choose cs hcs using exists_hasNormalColour_single B T μ
  rw [μ.quantumBracelet_eq_prod_loops_mul hb, map_mul, map_list_prod]
  refine Subsemiring.mul_mem _ (Subsemiring.list_prod_mem _ fun x hx => ?_) ?_
  · -- a closed curve is the sum of two inverse monomials and a positive rest
    obtain ⟨_, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (μ.weight_pos j).ne'
    rw [← aeval_algHom_apply, hn, MullerAlgebra.mk_eq_of_isHomotopic
      (Link.IsHomotopic.of_eq (L := μ.componentLink j) (L' := (hsingle j).flatLink) rfl rfl),
      Nat.cast_succ]
    have hx := apply_mk_mem_positiveTorus hQ (hsingle j) (hcs j) (.inl rfl)
    have h := ((hcs j).exists_expansion (hsingle j) hQ).2.2.2 (fun _ => j.2)
      (exists_colour_ne_zero (hcs j) (0 : Fin 1))
    set x := ι (MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable (hsingle j).flatLink)
    set g := T.gluing.edgeCoordinate (T.gluing.edgeSum fun l => (cs j l : ℤ))
    have hM : ∀ a, Q.M a * Q.M (-a) = 1 := fun a => by
      rw [Q.M_mul_M, Q.pairing_neg_right, Q.pairing_self, neg_zero, zpow_zero, Units.val_one,
        one_smul, add_neg_cancel, Q.M_zero]
    rw [show x = Q.M g + Q.M (-g) + (x - (Q.M g + Q.M (-g))) by abel]
    exact aeval_chebyshev_mem (hM g) (by simpa using hM (-g)) (M_mem_positiveTorus Q g)
      (M_mem_positiveTorus Q (-g)) (sub_mem_positiveTorus hx h) n
  · -- the arcs are one diagram
    set ν := μ.restrict μ.arcIndices
    obtain ⟨G, hG, hd, ⟨ρ, hρ, -⟩, hprod⟩ := ν.exists_hasNormalColour_prod ν.weight hb
      (cs := fun i => cs (μ.arcIndices.orderEmbOfFin rfl i)) fun i => hcs _
    obtain ⟨y, hy⟩ := ν.quantumBangle_eq_smul_prod ℤ[T;T⁻¹] halfVariable
    obtain ⟨z, hz⟩ := hprod ℤ[T;T⁻¹] halfVariable
    rw [hy, hz, map_smul, map_smul]
    refine smul_mem_positiveTorus (zpow_halfVariable_mem_nonneg y) <|
      smul_mem_positiveTorus (zpow_halfVariable_mem_nonneg z) <|
      apply_mk_mem_positiveTorus hQ hG.1 hd (.inr fun k => ?_)
    rw [CurveDiagram.isArc_eq_of_single_isIsotopic (hρ k)]
    exact (Finset.mem_filter.1 (μ.arcIndices.orderEmbOfFin_mem rfl (ρ k))).2

end FurtherProofs

end
