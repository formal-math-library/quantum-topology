/-
Tests for the defining equations of the Grothendieck–Teichmüller Lie algebra.
-/
import Canon.Lemmas.Algebra.Lie.FreeGraded
import Canon.Lemmas.ChordDiagram.DrinfeldKohno
import Canon.Published.Associator.GrothendieckTeichmuller
import Mathlib

/-!
# Tests for the defining equations of the Grothendieck–Teichmüller Lie algebra

* The bracket `⁅x + y, ⁅x, y⁆⁆` is a solution of degree three, and over the rational numbers it
  spans the solutions of this degree.
* Over the rational numbers there is no solution of degree one or two: neither `x - y` nor `⁅x, y⁆`
  satisfies all three equations.
* So a solution over the rational numbers begins with a multiple of `⁅x + y, ⁅x, y⁆⁆`.
-/

namespace Published.Associator

namespace GrothendieckTeichmullerSanity

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra FreeLieAlgebra

/-- The first variable of the free Lie algebra. -/
noncomputable abbrev x (R : Type*) [CommRing R] : FreeLieAlgebra R (Fin 2) := of R 0

/-- The second variable of the free Lie algebra. -/
noncomputable abbrev y (R : Type*) [CommRing R] : FreeLieAlgebra R (Fin 2) := of R 1

variable {R : Type*} [CommRing R]

/-! ### An element of degree three -/

/-- The pentagon relation of `⁅x + y, ⁅x, y⁆⁆` in any Lie algebra with elements that satisfy the
relations of infinitesimal pure braids on four strands. -/
theorem pentagon_sigma {L : Type*} [LieRing L] {a b c d e f : L}
    (haf : ⁅a, f⁆ = 0) (hbe : ⁅b, e⁆ = 0) (hcd : ⁅c, d⁆ = 0)
    (hbd : ⁅b, d⁆ = -⁅a, d⁆) (hac : ⁅a, c⁆ = -⁅a, e⁆) (hce : ⁅c, e⁆ = -⁅a, e⁆)
    (hbc : ⁅b, c⁆ = -⁅b, f⁆) (hcf : ⁅c, f⁆ = -⁅b, f⁆) (hde : ⁅d, e⁆ = -⁅d, f⁆) :
    ⁅a + (d + e), ⁅a, d + e⁆⁆ + ⁅b + d + f, ⁅b + d, f⁆⁆ =
      ⁅d + f, ⁅d, f⁆⁆ + ⁅a + b + (e + f), ⁅a + b, e + f⁆⁆ + ⁅a + d, ⁅a, d⁆⁆ := by
  have j₁ := lie_jacobi a c d
  have j₂ := lie_jacobi a c f
  have j₃ := lie_jacobi b c d
  have j₄ := lie_jacobi b c e
  have j₅ := lie_jacobi b d e
  rw [← lie_skew d a] at j₁
  rw [← lie_skew f a] at j₂
  rw [← lie_skew d b] at j₃
  rw [← lie_skew e b] at j₄ j₅
  simp only [haf, hbe, hcd, hbd, hac, hce, hbc, hcf, hde, lie_neg, lie_zero, neg_zero, neg_neg,
    add_zero, zero_add] at j₁ j₂ j₃ j₄ j₅
  simp only [lie_add, add_lie, haf, hbe, add_zero, zero_add]
  linear_combination (norm := module) -j₁ + j₂ - j₃ + j₄ - j₅

/-- The generators of three distinct strands satisfy `⁅t_ij, t_ik⁆ = -⁅t_ij, t_jk⁆`. -/
theorem lie_genFamily_left {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ⁅genFamily R i j, genFamily R i k⁆ = -⁅genFamily R i j, genFamily R j k⁆ := by
  rw [eq_neg_iff_add_eq_zero, ← lie_add, lie_genFamily_add R i j k hij hik hjk]

/-- The generators of three distinct strands satisfy `⁅t_ik, t_jk⁆ = -⁅t_ij, t_jk⁆`. -/
theorem lie_genFamily_right {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ⁅genFamily R i k, genFamily R j k⁆ = -⁅genFamily R i j, genFamily R j k⁆ := by
  rw [eq_neg_iff_add_eq_zero, ← add_lie, add_comm, ← neg_eq_zero, lie_skew, genFamily_comm R i j,
    genFamily_comm R i k, lie_genFamily_add R j k i hjk hij.symm hik.symm]

/-- The bracket `⁅x + y, ⁅x, y⁆⁆` is homogeneous of degree three. -/
theorem sigma_mem_gradedPart : ⁅x R + y R, ⁅x R, y R⁆⁆ ∈ FreeLieAlgebra.gradedPart R (Fin 2) 3 :=
  lie_mem_gradedPart (p := 1) (q := 2)
    (add_mem (of_mem_gradedPart_one 0) (of_mem_gradedPart_one 1))
    (lie_mem_gradedPart (p := 1) (q := 1) (of_mem_gradedPart_one 0) (of_mem_gradedPart_one 1))

/-- The value of `⁅x + y, ⁅x, y⁆⁆` at a pair of elements of a Lie algebra. -/
theorem lieValue_sigma {L : Type*} [LieRing L] [LieAlgebra R L] (a b : L) :
    lieValue R a b ⁅x R + y R, ⁅x R, y R⁆⁆ = ⁅a + b, ⁅a, b⁆⁆ := by
  simp [lieValue]

/-- Example. The bracket `⁅x + y, ⁅x, y⁆⁆` is a solution of degree three. -/
theorem sigma_mem_grtPart : ⁅x R + y R, ⁅x R, y R⁆⁆ ∈ grtPart R 3 := by
  simp only [grtPart, Submodule.mem_inf, LinearMap.mem_eqLocus, LinearMap.mem_ker,
    LinearMap.add_apply, LinearMap.neg_apply, lieValue_sigma]
  refine ⟨⟨⟨sigma_mem_gradedPart, ?_⟩, ?_⟩, ?_⟩
  · rw [← lie_skew (x R), lie_neg, add_comm]
  · simp only [lie_sub, lie_neg, sub_lie, neg_lie, add_lie, lie_self, lie_zero,
      ← lie_skew (y R) (x R)]
    module
  · simp only [← genFamily_of_ne]
    have hd (i j l m : Fin 4) := lie_genFamily_of_disjoint R i j l m
    exact pentagon_sigma (c := genFamily R 0 3) (hd 0 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (hd 0 2 1 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (hd 0 3 1 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
      (lie_genFamily_right (by decide) (by decide) (by decide))
      (lie_genFamily_left (by decide) (by decide) (by decide))
      (lie_genFamily_right (by decide) (by decide) (by decide))
      (lie_genFamily_left (by decide) (by decide) (by decide))
      (lie_genFamily_right (by decide) (by decide) (by decide))
      (lie_genFamily_left (by decide) (by decide) (by decide))

/-! ### No elements of degree one and two -/

/-- A homomorphism of Lie algebras carries the value of a Lie polynomial at a pair to its value at
the images. -/
theorem map_lieValue {L M : Type*} [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
    (φ : L →ₗ⁅R⁆ M) (a b : L) (ψ : FreeLieAlgebra R (Fin 2)) :
    φ (lieValue R a b ψ) = lieValue R (φ a) (φ b) ψ := by
  have h : φ.comp (lift R ![a, b]) = lift R ![φ a, φ b] := by
    refine FreeLieAlgebra.hom_ext fun i => ?_
    fin_cases i <;> simp
  exact DFunLike.congr_fun h ψ

attribute [local instance] LieRing.ofAssociativeRing in
/-- Over the rational numbers there is no solution of degree one. -/
theorem grtPart_one : grtPart ℚ 1 = ⊥ := by
  rw [eq_bot_iff]
  intro ψ hψ
  simp only [grtPart, Submodule.mem_inf, LinearMap.mem_eqLocus, LinearMap.mem_ker,
    LinearMap.add_apply, LinearMap.neg_apply] at hψ
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hψ
  rw [gradedPart_one, Submodule.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, rfl⟩ := h1
  have h2' := congrArg (lift ℚ (![1, 0] : Fin 2 → ℚ)) h2
  obtain ⟨φ, hφ⟩ := exists_lieHom ℚ (n := 4) (L := ℚ)
    (fun i j => if s(i, j) = s(0, 1) then 1 else 0)
    (fun i j _ => by rw [Sym2.eq_swap]) (fun i j l m _ _ _ _ _ _ => by
      simp only [LieRing.of_associative_ring_bracket]; ring) fun i j l _ _ _ => by
      simp only [LieRing.of_associative_ring_bracket]; ring
  have h3' := congrArg φ h3
  simp only [map_add, map_neg, map_lieValue, hφ] at h2' h3'
  simp [lieValue] at h2' h3'
  have h4 : c 1 = 0 := neg_eq_zero.1 (h2'.symm.trans h3')
  simp [h3', h4]

/-- A bracketing pattern with one letter is a letter. -/
theorem exists_eq_of_of_length_eq_one {X : Type*} {m : FreeMagma X} (hm : m.length = 1) :
    ∃ i, m = FreeMagma.of i := by
  cases m with
  | of i => exact ⟨i, rfl⟩
  | mul a b =>
    have := a.length_pos
    have := b.length_pos
    simp only [FreeMagma.length] at hm
    lia

/-- The part of degree two of the free Lie algebra is spanned by `⁅x, y⁆`. -/
theorem gradedPart_two_le :
    FreeLieAlgebra.gradedPart R (Fin 2) 2 ≤ Submodule.span R {⁅x R, y R⁆} := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_ | ⟨a, b⟩, hm, rfl⟩
  · simp [FreeMagma.length] at hm
  have ha := a.length_pos
  have hb := b.length_pos
  simp only [Set.mem_ofPred_eq, FreeMagma.length] at hm
  obtain ⟨i, rfl⟩ := exists_eq_of_of_length_eq_one (m := a) (by lia)
  obtain ⟨j, rfl⟩ := exists_eq_of_of_length_eq_one (m := b) (by lia)
  change ⁅of R i, of R j⁆ ∈ Submodule.span R {⁅x R, y R⁆}
  have h : ⁅x R, y R⁆ ∈ Submodule.span R {⁅x R, y R⁆} := Submodule.mem_span_singleton_self _
  fin_cases i <;> fin_cases j
  · simp
  · exact h
  · exact lie_skew (y R) (x R) ▸ neg_mem h
  · simp

/-- The value of `⁅x, y⁆` at a pair of elements of a Lie algebra. -/
theorem lieValue_lie {L : Type*} [LieRing L] [LieAlgebra R L] (a b : L) :
    lieValue R a b ⁅x R, y R⁆ = ⁅a, b⁆ := by
  simp [lieValue]

/-- Over the rational numbers there is no solution of degree two. -/
theorem grtPart_two : grtPart ℚ 2 = ⊥ := by
  rw [eq_bot_iff]
  intro ψ hψ
  simp only [grtPart, Submodule.mem_inf, LinearMap.mem_eqLocus, LinearMap.mem_ker,
    LinearMap.add_apply, LinearMap.neg_apply] at hψ
  obtain ⟨⟨⟨h1, -⟩, h2⟩, -⟩ := hψ
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (gradedPart_two_le h1)
  have h : (3 * c) • ⁅x ℚ, y ℚ⁆ = 0 := by
    rw [← h2]
    simp only [map_smul, lieValue_lie, lie_sub, lie_neg, sub_lie, neg_lie, lie_self,
      ← lie_skew (y ℚ) (x ℚ)]
    module
  have hc := (smul_eq_zero.1 h).resolve_right (lie_of_of_ne_zero zero_ne_one)
  simp_all

/-! ### The part of degree three -/

/-- The part of degree three of the free Lie algebra is spanned by `⁅x, ⁅x, y⁆⁆` and
`⁅y, ⁅x, y⁆⁆`. -/
theorem gradedPart_three_le : FreeLieAlgebra.gradedPart R (Fin 2) 3 ≤
    Submodule.span R {⁅x R, ⁅x R, y R⁆⁆, ⁅y R, ⁅x R, y R⁆⁆} := by
  set S := Submodule.span R {⁅x R, ⁅x R, y R⁆⁆, ⁅y R, ⁅x R, y R⁆⁆}
  have key (i : Fin 2) {a : FreeLieAlgebra R (Fin 2)}
      (ha : a ∈ FreeLieAlgebra.gradedPart R (Fin 2) 2) : ⁅of R i, a⁆ ∈ S := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (gradedPart_two_le ha)
    rw [lie_smul]
    refine S.smul_mem c (Submodule.subset_span ?_)
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_ | ⟨a, b⟩, hm, rfl⟩
  · simp [FreeMagma.length] at hm
  have ha := a.length_pos
  have hb := b.length_pos
  simp only [Set.mem_ofPred_eq, FreeMagma.length] at hm
  obtain h | h : a.length = 1 ∨ b.length = 1 := by lia
  · obtain ⟨i, rfl⟩ := exists_eq_of_of_length_eq_one h
    exact key i (Submodule.subset_span ⟨b, by simp only [Set.mem_ofPred_eq]; lia, rfl⟩)
  · obtain ⟨i, rfl⟩ := exists_eq_of_of_length_eq_one h
    change ⁅monomial R (Fin 2) a, of R i⁆ ∈ S
    rw [← lie_skew]
    exact neg_mem (key i (Submodule.subset_span ⟨a, by simp only [Set.mem_ofPred_eq]; lia, rfl⟩))

attribute [local instance] LieRing.ofAssociativeRing in
/-- Over the rational numbers the solutions of degree three are spanned by `⁅x + y, ⁅x, y⁆⁆`. -/
theorem grtPart_three : grtPart ℚ 3 = Submodule.span ℚ {⁅x ℚ + y ℚ, ⁅x ℚ, y ℚ⁆⁆} := by
  refine le_antisymm (fun ψ hψ => ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 sigma_mem_grtPart)
  simp only [grtPart, Submodule.mem_inf, LinearMap.mem_eqLocus, LinearMap.neg_apply] at hψ
  obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := hψ
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 (gradedPart_three_le h1)
  have h3 := congrArg (lift ℚ ![!![(0 : ℚ), 1; 0, 0], !![0, 0; 1, 0]]) h2
  have h4 := congrFun (congrFun h3 0) 1
  simp [lieValue, LieRing.of_associative_ring_bracket] at h4
  obtain rfl : c = d := by linarith
  rw [← smul_add, ← add_lie]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

/-! ### Lie series -/

/-- Example. The series with the one term `⁅x + y, ⁅x, y⁆⁆` is a solution. -/
theorem single_sigma_mem_grtSolutions : Pi.single 3 ⁅x R + y R, ⁅x R, y R⁆⁆ ∈ grtSolutions R := by
  intro n
  rcases eq_or_ne n 3 with rfl | hn
  · rw [Pi.single_eq_same]
    exact sigma_mem_grtPart
  · rw [Pi.single_eq_of_ne hn]
    exact zero_mem _

/-- Non-example. The series with the one term `⁅x, y⁆` is not a solution. -/
theorem single_lie_notMem_grtSolutions : Pi.single 2 ⁅x ℚ, y ℚ⁆ ∉ grtSolutions ℚ := by
  intro h
  have h2 : ⁅x ℚ, y ℚ⁆ ∈ grtPart ℚ 2 := by simpa using h 2
  rw [grtPart_two, Submodule.mem_bot] at h2
  exact lie_of_of_ne_zero zero_ne_one h2

/-- Over the rational numbers every solution begins in degree three, with a multiple of
`⁅x + y, ⁅x, y⁆⁆`. -/
theorem terms_of_mem_grtSolutions {ψ : ℕ → FreeLieAlgebra ℚ (Fin 2)} (hψ : ψ ∈ grtSolutions ℚ) :
    ψ 0 = 0 ∧ ψ 1 = 0 ∧ ψ 2 = 0 ∧ ∃ c : ℚ, ψ 3 = c • ⁅x ℚ + y ℚ, ⁅x ℚ, y ℚ⁆⁆ := by
  have h0 : ψ 0 ∈ FreeLieAlgebra.gradedPart ℚ (Fin 2) 0 := (hψ 0).1.1.1
  have h1 := hψ 1
  have h2 := hψ 2
  have h3 := hψ 3
  rw [FreeLieAlgebra.gradedPart_zero, Submodule.mem_bot] at h0
  rw [grtPart_one, Submodule.mem_bot] at h1
  rw [grtPart_two, Submodule.mem_bot] at h2
  rw [grtPart_three, Submodule.mem_span_singleton] at h3
  exact ⟨h0, h1, h2, h3.imp fun _ h => h.symm⟩

end GrothendieckTeichmullerSanity

end Published.Associator
