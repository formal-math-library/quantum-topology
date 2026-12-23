/-
Tests for vertex bases of linear lattices and the number that they give.
-/
import Canon.Lemmas.Links3.Changemaker.VertexBasis
import Canon.Published3.Changemaker.VertexBasis
import Canon.Published3.Lisca.ContinuedFraction.Sanity
import Canon.Published3.Lisca.LinearLattice.Sanity
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence

/-!
# Tests for vertex bases

* A vertex basis is a basis of its lattice, and its reversal is a vertex basis too.
* Example: a vertex basis with the norms `2, 3, 5, 3` of the lattice orthogonal to the changemaker
  `(1, 1, 2, 3, 7)`, with the numbers `p = 64` and `k = -19`.
* Non-example: the lattice `ℤ` has a vector of norm `1` and no vertex basis.
* The numerator of a continued fraction is that of Mathlib's continued fractions with the partial
  numerators `-1`, that of the value in lowest terms, and the determinant of the linear lattice.
* For every changemaker `σ` and every vertex basis of the lattice orthogonal to it, `p` is the norm
  of `σ`, and `q k² ≡ -1` modulo `p`.
-/

namespace Published3.VertexBasisSanity

open Matrix Lisca

variable {κ : Type*} [Fintype κ]

/-! ### Bases -/

/-- A vertex basis is a basis of the lattice. -/
theorem exists_basis {L : Submodule ℤ (κ → ℤ)} {x : List (κ → ℤ)} (hx : IsVertexBasis L x) :
    ∃ b : Module.Basis (Fin x.length) ℤ L, ∀ i, (b i : κ → ℤ) = x[i] := by
  have hli : LinearIndependent ℤ fun i : Fin x.length => x[i] := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    by_contra h
    have h1 := LinearLatticeSanity.linearLattice_pos
      (a := fun i : Fin x.length => x[i] ⬝ᵥ x[i]) (x := c)
      (fun i => hx.two_le _ (List.getElem_mem _)) fun h' => h (congrFun h')
    rw [← hx.gram_eq] at h1
    refine h1.ne' ?_
    have h2 : (∑ i, c i • x[i]) ⬝ᵥ (∑ j, c j • x[j]) = 0 := by rw [hc, zero_dotProduct]
    rw [sum_dotProduct] at h2
    rw [← h2, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, dotProduct_sum, mulVec, dotProduct, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_smul, smul_eq_mul, mul_comm]
    rfl
  have hL : Submodule.span ℤ (Set.range fun i : Fin x.length => x[i]) = L := by
    rw [← hx.span_eq]
    congr 1
    ext v
    exact ⟨fun ⟨i, hi⟩ => hi ▸ List.getElem_mem _, fun hv =>
      let ⟨i, hi, h⟩ := List.getElem_of_mem hv
      ⟨⟨i, hi⟩, h⟩⟩
  refine ⟨(Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hL), fun i => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]

/-- The vertex basis read backwards is a vertex basis. -/
theorem isVertexBasis_reverse {L : Submodule ℤ (κ → ℤ)} {x : List (κ → ℤ)}
    (hx : IsVertexBasis L x) : IsVertexBasis L x.reverse := by
  refine ⟨?_, fun v hv => hx.two_le v (List.mem_reverse.1 hv), (gram_eq_linearLattice_iff _).2
    ((gram_eq_linearLattice_iff _).1 hx.gram_eq).reverse⟩
  simpa using hx.span_eq

/-- The lattice `ℤ` has no vertex basis. -/
theorem not_exists_isVertexBasis : ¬ ∃ x : List (Fin 1 → ℤ), IsVertexBasis ⊤ x := by
  rintro ⟨x, hx⟩
  have hsq (v : Fin 1 → ℤ) (hv : v ∈ x) : ¬ IsUnit (v 0) := fun h => by
    have h2 := hx.two_le v hv
    rw [dotProduct, Fin.sum_univ_one, Int.isUnit_mul_self h] at h2
    exact absurd h2 (by norm_num)
  match x, hx with
  | [], hx =>
    have h1 : (1 : Fin 1 → ℤ) ∈ Submodule.span ℤ {v | v ∈ ([] : List (Fin 1 → ℤ))} :=
      hx.span_eq ▸ Submodule.mem_top
    simp at h1
  | [v], hx =>
    have h1 : (1 : Fin 1 → ℤ) ∈ Submodule.span ℤ {w | w ∈ [v]} := hx.span_eq ▸ Submodule.mem_top
    simp only [List.mem_singleton, Set.ofPred_eq_eq_singleton] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    exact hsq v (by simp) (IsUnit.of_mul_eq_one_right c (congrFun hc 0))
  | v :: w :: l, hx =>
    have h1 := ((gram_eq_linearLattice_iff _).1 hx.gram_eq).1 w rfl
    rw [dotProduct, Fin.sum_univ_one] at h1
    exact hsq v (by simp) (IsUnit.of_mul_eq_one (-w 0) (by linarith))

/-- The vector `2` does not generate `ℤ`. -/
theorem not_isVertexBasis_two : ¬ IsVertexBasis (⊤ : Submodule ℤ (Fin 1 → ℤ)) [![2]] :=
  fun h => not_exists_isVertexBasis ⟨_, h⟩

/-- The vertex basis `-v₁, -v₃, v₄, -v₂` of the lattice orthogonal to the changemaker
`(1, 1, 2, 3, 7)` with the standard basis `v₁, …, v₄`. -/
theorem isVertexBasis_example :
    IsVertexBasis (LinearMap.ker ((dotProductBilin ℤ ℤ).flip ![1, 1, 2, 3, 7]))
      [![-1, 1, 0, 0, 0], ![0, -1, -1, 1, 0], ![1, 1, 1, 1, -1], ![-1, -1, 1, 0, 0]] := by
  refine ⟨le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    change v ⬝ᵥ ![1, 1, 2, 3, 7] = 0
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  · have h : v 0 + v 1 + 2 * v 2 + 3 * v 3 + 7 * v 4 = 0 := by
      have h1 : v ⬝ᵥ ![1, 1, 2, 3, 7] = 0 := hv
      simp [dotProduct, Fin.sum_univ_succ] at h1
      linarith
    have h2 : v = (v 1 + v 2 + 2 * v 3 + 4 * v 4) • ![-1, 1, 0, 0, 0] +
        ((v 3 + v 4) • ![0, -1, -1, 1, 0] + (-v 4 • ![1, 1, 1, 1, -1] +
          (v 2 + v 3 + 2 * v 4) • ![-1, -1, 1, 0, 0])) := by
      ext i
      fin_cases i <;> simp <;> linarith
    rw [h2]
    refine Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_)) <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  · ext i j
    rw [linearLattice_apply]
    fin_cases i <;> fin_cases j <;> rfl

/-! ### Numerators -/

/-- The norms `2, 3, 5, 3` of the example give the lens spaces of order `64`. -/
theorem continuant_example : continuant [2, 3, 5, 3] = 64 := by
  decide

/-- The numerators satisfy `pᵢ = aᵢ pᵢ₋₁ - pᵢ₋₂`. -/
theorem continuant_concat (l : List ℤ) (a b : ℤ) :
    continuant (l ++ [a, b]) = b * continuant (l ++ [a]) - continuant l := by
  have h (l : List ℤ) : continuant l.reverse = continuant l := by
    rw [continuant, continuant, chainPair_eq, chainPair_eq, Greene.num_reverse]
  rw [← h, ← h (l ++ [a]), ← h l]
  simp [continuant, Plumbing.chainPair]

/-- The numerator in lowest terms of the continued fraction. -/
theorem num_negContFrac {l : List ℤ} (hl : l ≠ []) (h : ∀ a ∈ l, 2 ≤ a) :
    (negContFrac l).num = continuant l := by
  rw [(ContinuedFractionSanity.num_den_negContFrac hl h).1, continuant, chainPair_eq]

/-- The numerators of Mathlib's continued fractions with the partial numerators `-1`. -/
theorem nums_eq_continuant (a : ℕ → ℤ) (n : ℕ) :
    (GenContFract.mk (a 0 : ℚ) (Stream'.Seq.ofStream fun i => ⟨-1, a (i + 1)⟩)).nums n =
      continuant ((List.range (n + 1)).map a) := by
  have h (i : ℕ) : (Stream'.Seq.ofStream fun i => (⟨-1, a (i + 1)⟩ : GenContFract.Pair ℚ)).get? i =
    some ⟨-1, a (i + 1)⟩ := rfl
  induction n using Nat.twoStepInduction with
  | zero => simp [continuant, Plumbing.chainPair]
  | one =>
    rw [GenContFract.first_num_eq (h 0)]
    simp [continuant, Plumbing.chainPair, List.range_succ, mul_comm, sub_eq_add_neg]
  | more n h1 h2 =>
    have hr (n : ℕ) : (List.range (n + 1)).map a = (List.range n).map a ++ [a n] := by
      simp [List.range_succ]
    rw [GenContFract.nums_recurrence (h (n + 1)) h1 h2, hr (n + 2), hr (n + 1), List.append_assoc,
      List.singleton_append, continuant_concat]
    push_cast
    ring

/-- The determinant of a linear lattice. -/
theorem det_linearLattice (l : List ℤ) : (linearLattice l.get).det = continuant l := by
  rw [continuant, chainPair_eq, ← Greene.det_chainMatrix]
  congr 1
  ext i j
  rw [linearLattice_apply, Greene.chainMatrix, of_apply]

/-! ### The class of a changemaker -/

/-- The number `k` of the example. -/
theorem vertexBasisClass_example : vertexBasisClass
    [![-1, 1, 0, 0, 0], ![0, -1, -1, 1, 0], ![1, 1, 1, 1, -1], ![-1, -1, 1, 0, 0]] = -19 := by
  decide

/-- For a vertex basis of the lattice orthogonal to a changemaker `σ`, the number `p` is the norm of
`σ`, and `q k² ≡ -1` modulo `p`, where `p / q` is the continued fraction of the norms. -/
theorem dvd_mul_vertexBasisClass_sq {n : ℕ} {σ : Fin (n + 1) → ℤ} {x : List (Fin (n + 1) → ℤ)}
    (h0 : σ 0 = 1) (h1 : Monotone σ) (h2 : ∀ j, j ≠ 0 → σ j ≤ 1 + ∑ i ∈ Finset.Iio j, σ i)
    (hx : IsVertexBasis (LinearMap.ker ((dotProductBilin ℤ ℤ).flip σ)) x) :
    continuant (x.map fun v => v ⬝ᵥ v) = σ ⬝ᵥ σ ∧
      σ ⬝ᵥ σ ∣ continuant (x.map fun v => v ⬝ᵥ v).tail * vertexBasisClass x ^ 2 + 1 := by
  have hc : Greene.IsChangemaker σ := ⟨h0, h1, h2⟩
  have hb := (isVertexBasis_perp_iff hc x).1 hx
  have hp := hb.num_norms hc
  have hk := hb.dvd_den_mul_weightSum_sq_add_one hc
  rw [hp, ← vertexBasisClass_eq_weightSum] at hk
  refine ⟨by rw [continuant, chainPair_eq]; exact hp, ?_⟩
  cases x with
  | nil => exact hp ▸ one_dvd _
  | cons v l =>
    rw [continuant, chainPair_eq]
    rwa [Greene.norms_cons, Greene.den_cons] at hk

end Published3.VertexBasisSanity
