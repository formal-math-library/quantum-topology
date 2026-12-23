import Canon.Lemmas.Links2.Skein.TorusLoop
import Canon.Published2.MarkedSurface.QuantumBangle
import Canon.Skein.Bracelet.Quantum.Sanity
import Canon.Skein.Muller.QuantumBracelet.Sanity

/-!
# Tests for quantum bangles and quantum bands of integer laminations

* Link with the bracelets of the library: the class in which a loop enters by its quantum bracelet
  is `Skein.MullerSkein.IsBraceletClass`; if every curve is an arc or has weight `1`, then the
  quantum bangle, the quantum band and this class are the same.
* Values: a lamination has at most one quantum bangle and at most one quantum band; both are `1`
  for the empty lamination; a loop of weight `k` has the quantum bangle `⟨C⟩ ^ k` and the quantum
  band `U_k(⟨C⟩)`; the loop `Circle × {1}` of the torus; two arcs of the half-plane with a common
  end, with the weights `j` and `k`, whose quantum bangle and band are `v ^ (j k) • b ^ k * a ^ j`.
* Bar invariance: the quantum bangle and the quantum band are fixed by the map of the skein algebra
  that inverts `v` and turns tangles upside down.  This determines the power of `v`.
* Things that fail: a collection that is no integer lamination, such as a circle that bounds a
  disc; a puncture; the quantum band of a loop of weight `2` in the place of its quantum bangle.
-/

namespace Published2.MarkedSurface.QuantumBangleSanity

open Set Skein Skein.MullerSkein QuantumBraceletSanity
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {P : Set S}
  {R : Type*} [CommRing R]

/-- The products over the curves of a weighted collection depend only on how its loops enter. -/
theorem isWeightedProduct_congr {q : Rˣ} {F F' : MullerSkein o P R q → ℕ → MullerSkein o P R q}
    {μ : Set S →₀ ℕ} (h : ∀ C ∈ μ.support, C ∩ P = ∅ → ∀ z, F z (μ C) = F' z (μ C)) {n : ℤ}
    {y : MullerSkein o P R q} (hy : IsWeightedProduct o P R q F μ n y) :
    IsWeightedProduct o P R q F' μ n y := by
  classical
  obtain ⟨k, C, γ, η, r, T, hl, hT, hn, rfl⟩ := hy
  refine ⟨k, C, γ, η, r, T, hl, hT, hn, ?_⟩
  congr 2
  funext i
  split_ifs with hi
  · exact h _ (Finset.mem_toList.1 (hl.mem_iff.1 ((List.mem_ofFn' C _).2 ⟨i, rfl⟩))) hi _
  · rfl

/-- The class of a lamination depends only on how its loops enter. -/
theorem isWeightedClass_congr {v : Rˣ}
    {F F' : MullerSkein o P R (v ^ 2) → ℕ → MullerSkein o P R (v ^ 2)} {μ : Set S →₀ ℕ}
    (h : ∀ C ∈ μ.support, C ∩ P = ∅ → ∀ z, F z (μ C) = F' z (μ C))
    (x : MullerSkein o P R (v ^ 2)) :
    IsWeightedClass o P R v F μ x ↔ IsWeightedClass o P R v F' μ x := by
  have key : ∀ n y, IsWeightedProduct o P R (v ^ 2) F μ n y ↔
      IsWeightedProduct o P R (v ^ 2) F' μ n y := fun n y =>
    ⟨isWeightedProduct_congr h, isWeightedProduct_congr fun C hC hP z => (h C hC hP z).symm⟩
  simp only [IsWeightedClass, key]

/-- **The bracelets of the library.**  With the quantum bracelet `T_a(⟨C⟩)` of a loop `C` in the
place of its quantum bangle or its quantum band, the class of a lamination is its class in the
sense of `Skein.MullerSkein.IsBraceletClass`. -/
theorem isWeightedClass_quantumBracelet_iff {v : Rˣ} (μ : Set S →₀ ℕ)
    (x : MullerSkein o P R (v ^ 2)) :
    IsWeightedClass o P R v Kauffman.quantumBracelet μ x ↔ IsBraceletClass o P R v μ x := by
  have e : ∀ (z : MullerSkein o P R (v ^ 2)) (a : ℕ), Kauffman.quantumBracelet z a =
      Polynomial.aeval z (Polynomial.Chebyshev.C R a) := fun z a => by
    rw [← Polynomial.Chebyshev.map_C (algebraMap ℤ R), Polynomial.aeval_map_algebraMap]
    rfl
  simp only [IsWeightedClass, IsWeightedProduct, IsBraceletClass, IsQuantumBracelet.IsProduct, e]

/-- **Arcs, and loops of weight `1`.**  If every curve of a lamination is an arc or has weight `1`,
the quantum bangle of the lamination is the class of its bracelet. -/
theorem isQuantumBangle_iff_isBraceletClass {v : Rˣ} {μ : Set S →₀ ℕ}
    (h : ∀ C ∈ μ.support, C ∩ P = ∅ → μ C = 1) (x : MullerSkein o P R (v ^ 2)) :
    IsQuantumBangle o P R v μ x ↔ IsBraceletClass o P R v μ x := by
  rw [← isWeightedClass_quantumBracelet_iff]
  refine isWeightedClass_congr (fun C hC hP z => ?_) x
  rw [h C hC hP, Kauffman.QuantumSanity.quantumBangle_one,
    Kauffman.QuantumSanity.quantumBracelet_one]

/-- **Arcs, and loops of weight `1`.**  If every curve of a lamination is an arc or has weight `1`,
the quantum band of the lamination is the class of its bracelet. -/
theorem isQuantumBand_iff_isBraceletClass {v : Rˣ} {μ : Set S →₀ ℕ}
    (h : ∀ C ∈ μ.support, C ∩ P = ∅ → μ C = 1) (x : MullerSkein o P R (v ^ 2)) :
    IsQuantumBand o P R v μ x ↔ IsBraceletClass o P R v μ x := by
  rw [← isWeightedClass_quantumBracelet_iff]
  refine isWeightedClass_congr (fun C hC hP z => ?_) x
  rw [h C hC hP, Kauffman.QuantumSanity.quantumBand_one,
    Kauffman.QuantumSanity.quantumBracelet_one]

/-- **At most one quantum bangle.** -/
theorem isQuantumBangle_unique {v : Rˣ} {μ : Set S →₀ ℕ} {x x' : MullerSkein o P R (v ^ 2)}
    (h : IsQuantumBangle o P R v μ x) (h' : IsQuantumBangle o P R v μ x') : x = x' := by
  obtain ⟨n, y, hy⟩ := h.2.2.1
  rw [h.2.2.2 n y hy, h'.2.2.2 n y hy]

/-- **At most one quantum band.** -/
theorem isQuantumBand_unique {v : Rˣ} {μ : Set S →₀ ℕ} {x x' : MullerSkein o P R (v ^ 2)}
    (h : IsQuantumBand o P R v μ x) (h' : IsQuantumBand o P R v μ x') : x = x' := by
  obtain ⟨n, y, hy⟩ := h.2.2.1
  rw [h.2.2.2 n y hy, h'.2.2.2 n y hy]

/-- **The empty lamination** has the quantum bangle `1` and the quantum band `1`. -/
theorem isQuantumBangle_zero_iff
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S) {v : Rˣ}
    (x : MullerSkein o P R (v ^ 2)) :
    (IsQuantumBangle o P R v 0 x ↔ x = 1) ∧ (IsQuantumBand o P R v 0 x ↔ x = 1) := by
  rw [isQuantumBangle_iff_isBraceletClass (by simp), isQuantumBand_iff_isBraceletClass (by simp),
    isBraceletClass_zero_iff o P R v hPS]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The products over a single curve of weight `k ≥ 1`, if the curve is a loop. -/
theorem isWeightedProduct_single_loop_iff {q : Rˣ}
    {F : MullerSkein o P R q → ℕ → MullerSkein o P R q} {C : Set S} (hC : C ∩ P = ∅) {k : ℕ}
    (hk : k ≠ 0) (n : ℤ) (y : MullerSkein o P R q) :
    IsWeightedProduct o P R q F (Finsupp.single C k) n y ↔
      n = 0 ∧ ∃ (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ) (T : MarkedTangle I P),
        γ '' Icc 0 1 = C ∧ IsQuantumBracelet.IsBandOver T γ η r ∧ y = F (mk o P R q T) k := by
  classical
  have hs : (Finsupp.single C k).support.toList = [C] := by
    rw [Finsupp.support_single _ hk, Finset.toList_singleton]
  have hself : ∀ {γ : ℝ → S} (η : ℝ → ℝ), γ '' Icc 0 1 = C →
      IsQuantumBracelet.selfExponent o P γ η = 0 := fun {γ} η hγ =>
    selfExponent_eq_zero_of_notMem o P η fun h0 =>
      (Set.eq_empty_iff_forall_notMem.1 hC) (γ 0)
        ⟨hγ ▸ mem_image_of_mem γ (left_mem_Icc.2 zero_le_one), h0⟩
  constructor
  · rintro ⟨j, D, γ, η, r, T, hl, hT, rfl, rfl⟩
    rw [hs, List.perm_singleton] at hl
    have hj : j = 1 := by simpa using congrArg List.length hl
    subst hj
    have hD : D 0 = C := by simpa using hl
    refine ⟨?_, γ 0, η 0, r 0, T 0, hD ▸ (hT 0).1, (hT 0).2, ?_⟩
    · rw [exponent_one, hself _ (hD ▸ (hT 0).1), mul_zero]
    · simp [hD, hC]
  · rintro ⟨rfl, γ, η, r, T, hγ, hT, rfl⟩
    refine ⟨1, fun _ => C, fun _ => γ, fun _ => η, fun _ => r, fun _ => T, ?_,
      fun _ => ⟨hγ, hT⟩, ?_, ?_⟩
    · rw [hs]
      simp
    · rw [exponent_one, hself _ hγ, mul_zero]
    · simp [hC]

/-- The class of a lamination with one curve, a loop of weight `k ≥ 1`, in terms of the class of
the loop. -/
theorem isWeightedClass_single_loop_iff
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S) {v : Rˣ}
    {F : MullerSkein o P R (v ^ 2) → ℕ → MullerSkein o P R (v ^ 2)} {C : Set S} (hC : C ∩ P = ∅)
    {k : ℕ} (hk : k ≠ 0) (x : MullerSkein o P R (v ^ 2)) :
    IsWeightedClass o P R v F (Finsupp.single C k) x ↔
      ∃ z, IsBraceletClass o P R v (Finsupp.single C 1) z ∧ x = F z k := by
  have h1 : ∀ z, IsBraceletClass o P R v (Finsupp.single C 1) z ↔
      (_root_.MarkedSurface.IsIrreducible P C ∧ IsConnected (C \ P)) ∧
        ∃ (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ) (T : MarkedTangle I P),
          γ '' Icc 0 1 = C ∧ IsQuantumBracelet.IsBandOver T γ η r ∧ z = mk o P R (v ^ 2) T := by
    intro z
    rw [isBraceletClass_single_loop_iff o P R v hPS hC one_ne_zero]
    simp only [Nat.cast_one, Polynomial.Chebyshev.C_one, Polynomial.aeval_X]
  constructor
  · rintro ⟨-, hμ, ⟨n, y, hy⟩, hx⟩
    have hxy := hx n y hy
    obtain ⟨rfl, γ, η, r, T, hγ, hT, rfl⟩ := (isWeightedProduct_single_loop_iff hC hk n y).1 hy
    refine ⟨mk o P R (v ^ 2) T, (h1 _).2 ⟨?_, γ, η, r, T, hγ, hT, rfl⟩, ?_⟩
    · exact hμ.1 C (by rw [Finsupp.support_single _ hk]; exact Finset.mem_singleton_self C)
    · rwa [zpow_zero, Units.val_one, one_smul] at hxy
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hirr, γ, η, r, T, hγ, hT, rfl⟩ := (h1 z).1 hz
    refine ⟨hPS, (LaminationSanity.isIntegerLamination_single_iff hk).2
        ((LaminationSanity.isIntegerLamination_single_iff one_ne_zero).1 hz.2.1),
      ⟨0, _, (isWeightedProduct_single_loop_iff hC hk _ _).2 ⟨rfl, γ, η, r, T, hγ, hT, rfl⟩⟩,
      fun n y hy => ?_⟩
    obtain ⟨rfl, γ', η', r', T', hγ', hT', rfl⟩ :=
      (isWeightedProduct_single_loop_iff hC hk n y).1 hy
    rw [zpow_zero, Units.val_one, one_smul, isBraceletClass_unique o P R v hz
      ((h1 _).2 ⟨hirr, γ', η', r', T', hγ', hT', rfl⟩)]

/-- **A loop of weight `k`** has the `k`-th power of its class as quantum bangle. -/
theorem isQuantumBangle_single_loop_iff
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S) {v : Rˣ} {C : Set S}
    (hC : C ∩ P = ∅) {k : ℕ} (hk : k ≠ 0) (x : MullerSkein o P R (v ^ 2)) :
    IsQuantumBangle o P R v (Finsupp.single C k) x ↔
      ∃ z, IsBraceletClass o P R v (Finsupp.single C 1) z ∧ x = z ^ k :=
  isWeightedClass_single_loop_iff hPS hC hk x

/-- **A loop of weight `k`** has the value at its class of the Chebyshev polynomial `U_k` of the
second kind as quantum band. -/
theorem isQuantumBand_single_loop_iff
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S) {v : Rˣ} {C : Set S}
    (hC : C ∩ P = ∅) {k : ℕ} (hk : k ≠ 0) (x : MullerSkein o P R (v ^ 2)) :
    IsQuantumBand o P R v (Finsupp.single C k) x ↔
      ∃ z, IsBraceletClass o P R v (Finsupp.single C 1) z ∧
        x = Polynomial.aeval z (Polynomial.Chebyshev.S ℤ k) :=
  isWeightedClass_single_loop_iff hPS hC hk x

/-- **Something that fails.**  A collection that is no integer lamination has no quantum bangle and
no quantum band, and neither has any collection if a marked point lies outside the boundary. -/
theorem not_isQuantumBangle {v : Rˣ} {μ : Set S →₀ ℕ} {x : MullerSkein o P R (v ^ 2)}
    (h : ¬_root_.MarkedSurface.IsIntegerLamination P μ ∨ ¬P ⊆ I.boundary S) :
    ¬IsQuantumBangle o P R v μ x ∧ ¬IsQuantumBand o P R v μ x := by
  rcases h with h | h
  · exact ⟨fun hx => h hx.2.1, fun hx => h hx.2.1⟩
  · exact ⟨fun hx => h hx.1.2.2, fun hx => h hx.1.2.2⟩

end General

/-! ### Bar invariance -/

section Bar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {P : Set S}
  {R : Type*} [CommRing R]

/-- An additive map that reverses products and keeps `1` commutes with polynomials with integer
coefficients. -/
theorem map_aeval_int {A : Type*} [Ring A] {G : A →+ A} (hanti : ∀ x y, G (x * y) = G y * G x)
    (h1 : G 1 = 1) (z : A) (p : Polynomial ℤ) :
    G (Polynomial.aeval z p) = Polynomial.aeval (G z) p := by
  have hpow : ∀ m : ℕ, G (z ^ m) = G z ^ m := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, h1]
    | succ m ih => rw [pow_succ', hanti, ih, ← pow_succ]
  simp only [Polynomial.aeval_eq_sum_range, map_sum, map_zsmul, hpow]

/-- The list of the values of a function, taken in the opposite order. -/
theorem ofFn_rev {α : Type*} {k : ℕ} (g : Fin k → α) :
    (List.ofFn fun i => g i.rev) = (List.ofFn g).reverse :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    exact Fin.ext (by simp [Fin.val_rev]; omega)

/-- The class of an integer lamination in which the loops enter by a rule `F` is fixed by every
semilinear map `G` of the skein algebra that inverts `v`, reverses products, turns tangles upside
down and respects the rule `F`. -/
theorem map_eq_self_of_isWeightedClass {v : Rˣ} {σ : R →+* R} (hv : σ (v : R) = ((v⁻¹ : Rˣ) : R))
    {F : MullerSkein o P R (v ^ 2) → ℕ → MullerSkein o P R (v ^ 2)}
    {G : MullerSkein o P R (v ^ 2) →+ MullerSkein o P R (v ^ 2)}
    (hmk : ∀ T, G (mk o P R (v ^ 2) T) = mk o P R (v ^ 2) T.reflect)
    (hsmul : ∀ (r : R) x, G (r • x) = σ r • G x) (hanti : ∀ x y, G (x * y) = G y * G x)
    (h1 : G 1 = 1) (hF : ∀ z a, G (F z a) = F (G z) a) {μ : Set S →₀ ℕ}
    {x : MullerSkein o P R (v ^ 2)} (hx : IsWeightedClass o P R v F μ x) : G x = x := by
  classical
  obtain ⟨⟨-, -, hPb⟩, -, ⟨n, y, hy⟩, hval⟩ := hx
  obtain ⟨k, C, γ, η, r, T, hl, hT, hn, hyeq⟩ := id hy
  have hpow : ∀ (a : MullerSkein o P R (v ^ 2)) (m : ℕ), G (a ^ m) = G a ^ m := fun a m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, h1]
    | succ m ih => rw [pow_succ' a m, hanti, ih, ← pow_succ (G a) m]
  have hprod : ∀ l : List (MullerSkein o P R (v ^ 2)), G l.prod = (l.reverse.map G).prod := by
    intro l
    induction l with
    | nil => simp [h1]
    | cons a l ih => simp [hanti, ih]
  have hy' : IsWeightedProduct o P R (v ^ 2) F μ (-n) (G y) := by
    refine ⟨k, fun i => C i.rev, fun i => γ i.rev, fun i t => -η i.rev t, fun i => r i.rev,
      fun i => (T i.rev).reflect, (ofFn_rev C ▸ List.reverse_perm _).trans hl,
      fun i => ⟨(hT _).1, isBandOver_reflect (hT _).2⟩, ?_, ?_⟩
    · rw [hn]
      simp only [IsQuantumBracelet.exponent, Finset.sum_add_distrib, neg_add]
      congr 1
      · rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
        simp only [Fin.revPerm_apply, Fin.rev_rev, selfExponent_neg hPb (hT i).2, mul_neg]
      · rw [← Finset.sum_neg_distrib, Finset.sum_comm' (t' := Finset.univ)
          (s' := fun j => Finset.Iio j) (by simp)]
        simp only [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
        refine Finset.sum_nbij' Fin.rev Fin.rev (by simp [Fin.lt_rev_iff])
          (by simp [Fin.lt_rev_iff]) (by simp) (by simp) fun j _ => ?_
        simp only [Fin.revPerm_apply, Fin.rev_rev, crossExponent_swap hPb (hT j).2 (hT i).2]
        ring
    · rw [hyeq, hprod, ← ofFn_rev, List.map_ofFn]
      congr 2
      funext i
      simp only [Function.comp_apply]
      split_ifs
      · rw [hF, hmk]
      · rw [hpow, hmk]
  have hσ : σ ((v ^ n : Rˣ) : R) = ((v ^ (-n) : Rˣ) : R) := by
    have h : Units.map (σ : R →* R) v = v⁻¹ := Units.ext hv
    have h2 := congrArg (fun u : Rˣ => ((u ^ n : Rˣ) : R)) h
    rw [zpow_neg, ← inv_zpow]
    simpa [← map_zpow] using h2
  rw [hval n y hy, hsmul, hσ, ← hval (-n) (G y) hy', hval n y hy]

/-- **Bar invariance.**  For every endomorphism `σ` of the ground ring with `σ v = v⁻¹` the skein
algebra has a semilinear map that reverses products and turns tangles upside down, and this map
fixes all quantum bangles and all quantum bands. -/
theorem exists_bar_fixing {v : Rˣ} {σ : R →+* R} (hv : σ (v : R) = ((v⁻¹ : Rˣ) : R)) :
    ∃ G : MullerSkein o P R (v ^ 2) →+ MullerSkein o P R (v ^ 2),
      (∀ T, G (mk o P R (v ^ 2) T) = mk o P R (v ^ 2) T.reflect) ∧
      (∀ (r : R) x, G (r • x) = σ r • G x) ∧ (∀ x y, G (x * y) = G y * G x) ∧
      ∀ (μ : Set S →₀ ℕ) x,
        IsQuantumBangle o P R v μ x ∨ IsQuantumBand o P R v μ x → G x = x := by
  have hq : σ ((v ^ 2 : Rˣ) : R) = (((v ^ 2)⁻¹ : Rˣ) : R) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hv, ← Units.val_pow_eq_pow_val, inv_pow]
  obtain ⟨G, hmk, hsmul, hanti, h1⟩ := exists_mirror o P σ hq
  refine ⟨G, hmk, hsmul, hanti, fun μ x hx => ?_⟩
  rcases hx with hx | hx
  · refine map_eq_self_of_isWeightedClass hv hmk hsmul hanti h1 (fun z a => ?_) hx
    show G (z ^ a) = G z ^ a
    simpa only [map_pow, Polynomial.aeval_X] using map_aeval_int hanti h1 z (Polynomial.X ^ a)
  · refine map_eq_self_of_isWeightedClass hv hmk hsmul hanti h1 (fun z a => ?_) hx
    exact map_aeval_int hanti h1 z (Polynomial.Chebyshev.S ℤ a)

end Bar

/-! ### Examples -/

section Examples

open HalfPlaneBand HalfPlaneCrossing MullerBraceletSanity

/-- **A loop of the torus.**  On the torus without marked points, the loop `Circle × {1}` with the
weight `n ≥ 1` has the `n`-th power of the class of the vertical band over it as quantum
bangle. -/
theorem isQuantumBangle_torus_loop_iff
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (R : Type*) [CommRing R]
    (v : Rˣ) {n : ℕ} (hn : n ≠ 0) (x : MullerSkein o (∅ : Set (Circle × Circle)) R (v ^ 2)) :
    IsQuantumBangle o ∅ R v (Finsupp.single {p : Circle × Circle | p.2 = 1} n) x ↔
      x = mk o ∅ R (v ^ 2) (linkTangle ∅ Unit TorusLoop.isBandFamily) ^ n := by
  rw [isQuantumBangle_single_loop_iff ⟨by simp, finite_empty, empty_subset _⟩ (inter_empty _) hn]
  simp only [isBraceletClass_torus_loop_iff o R v one_ne_zero, Nat.cast_one,
    Polynomial.Chebyshev.C_one, Polynomial.aeval_X, exists_eq_left]

/-- **A loop of the torus.**  On the torus without marked points, the loop `Circle × {1}` with the
weight `2` has the quantum band `⟨K⟩ ^ 2 - 1`, for the class `⟨K⟩` of the vertical band over
it. -/
theorem isQuantumBand_torus_loop_two_iff
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (R : Type*) [CommRing R]
    (v : Rˣ) (x : MullerSkein o (∅ : Set (Circle × Circle)) R (v ^ 2)) :
    IsQuantumBand o ∅ R v (Finsupp.single {p : Circle × Circle | p.2 = 1} 2) x ↔
      x = mk o ∅ R (v ^ 2) (linkTangle ∅ Unit TorusLoop.isBandFamily) ^ 2 - 1 := by
  rw [isQuantumBand_single_loop_iff ⟨by simp, finite_empty, empty_subset _⟩ (inter_empty _)
    two_ne_zero]
  simp only [isBraceletClass_torus_loop_iff o R v one_ne_zero, Nat.cast_one, Nat.cast_ofNat,
    Polynomial.Chebyshev.C_one, Polynomial.aeval_X, exists_eq_left, Polynomial.Chebyshev.S_two,
    map_sub, map_pow, map_one]

/-- **The two elements differ.**  Over the integers modulo `13` at `v = 2`, the quantum bangle of
the loop `Circle × {1}` of the torus with the weight `2` is not its quantum band. -/
theorem not_isQuantumBand_sq_torus
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (v : (ZMod 13)ˣ)
    (hv : (v : ZMod 13) = 2) :
    ¬IsQuantumBand o ∅ (ZMod 13) v (Finsupp.single {p : Circle × Circle | p.2 = 1} 2)
      (mk o ∅ (ZMod 13) (v ^ 2) (linkTangle ∅ Unit TorusLoop.isBandFamily) ^ 2) := by
  have : Fact (1 < 13) := ⟨by norm_num⟩
  rw [isQuantumBand_torus_loop_two_iff, eq_comm, sub_eq_self]
  refine TorusLoop.one_ne_zero_skein o ?_
  have hv' : ((v⁻¹ : (ZMod 13)ˣ) : ZMod 13) = 7 := by
    rw [← mul_one ((v⁻¹ : (ZMod 13)ˣ) : ZMod 13), show (1 : ZMod 13) = (v : ZMod 13) * 7 by
      rw [hv]; decide, ← mul_assoc, Units.inv_mul, one_mul]
  rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hv, hv']
  decide

/-- **Two arcs with a common end.**  In the half-plane with three marked points, the near arc with
the weight `j` and the far arc with the weight `k`, whose classes `a` and `b` satisfy
`a * b = v ^ 2 • b * a`, have the quantum bangle `v ^ (j k) • b ^ k * a ^ j`, which is also their
quantum band. -/
theorem isQuantumBangle_nearCurve_add_farCurve_iff (R : Type*) [CommRing R] (v : Rˣ) {j k : ℕ}
    (hj : j ≠ 0) (hk : k ≠ 0)
    (x : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)) :
    (IsQuantumBangle HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R v
        (Finsupp.single nearCurve j + Finsupp.single farCurve k) x ↔
      x = ((v ^ (j * k) : Rˣ) : R) • (
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (farArc pt_mem_threeMarks) ^ k *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (nearArc pt_mem_threeMarks) ^ j)) ∧
    (IsQuantumBand HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R v
        (Finsupp.single nearCurve j + Finsupp.single farCurve k) x ↔
      x = ((v ^ (j * k) : Rˣ) : R) • (
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (farArc pt_mem_threeMarks) ^ k *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (nearArc pt_mem_threeMarks) ^ j)) := by
  classical
  have harc : ∀ C ∈ (Finsupp.single nearCurve j + Finsupp.single farCurve k).support,
      C ∩ MullerSanity.threeMarks = ∅ →
        (Finsupp.single nearCurve j + Finsupp.single farCurve k) C = 1 := by
    intro C hC h
    exfalso
    rcases Finset.mem_union.1 (Finsupp.support_add hC) with h' | h'
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h')] at h
      exact (Set.eq_empty_iff_forall_notMem.1 h) _ ⟨pt_nine_mem_nearCurve, pt_mem_threeMarks.2.1⟩
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h')] at h
      exact (Set.eq_empty_iff_forall_notMem.1 h) _ ⟨pt_nine_mem_farCurve, pt_mem_threeMarks.2.1⟩
  rw [isQuantumBangle_iff_isBraceletClass harc, isQuantumBand_iff_isBraceletClass harc,
    isBraceletClass_nearCurve_add_farCurve_iff R v hj hk]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Something that fails: a circle that bounds a disc.**  The unit circle of the plane without
marked points, with any weight `n ≥ 1`, has no quantum bangle and no quantum band. -/
theorem not_isQuantumBangle_circle (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (R : Type*) [CommRing R]
    (v : Rˣ) {n : ℕ} (hn : n ≠ 0) (x : MullerSkein o (∅ : Set ℂ) R (v ^ 2)) :
    ¬IsQuantumBangle o ∅ R v (Finsupp.single (Metric.sphere (0 : ℂ) 1) n) x ∧
      ¬IsQuantumBand o ∅ R v (Finsupp.single (Metric.sphere (0 : ℂ) 1) n) x :=
  not_isQuantumBangle (Or.inl fun h => LaminationSanity.not_isIntegerLamination_trivial_loop
    ((LaminationSanity.isIntegerLamination_single_iff one_ne_zero).2
      ((LaminationSanity.isIntegerLamination_single_iff hn).1 h)))

end Examples

end Published2.MarkedSurface.QuantumBangleSanity
