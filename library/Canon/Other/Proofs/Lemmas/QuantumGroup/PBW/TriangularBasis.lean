import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.RootVectors
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Bases of a quantum group from bases of its three parts

The `K γ` form a basis of the Cartan part, and the products of the elements of bases of `U⁻` and
`U⁺` with a `K γ` between them form a basis of the quantum group. The monomials in the root
vectors of a word of the longest element give such bases.
-/

noncomputable section

open Finsupp TensorProduct Module

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}
  {k : Type*} [Field k] {q : kˣ}

/-- The `K γ` are independent. -/
lemma linearIndependent_K : LinearIndependent k fun γ : X => (K γ : QuantumGroup R q) := by
  classical
  have key : ∀ (c : X →₀ k), (c.sum fun γ a => a • (K γ : QuantumGroup R q)) = 0 → c = 0 := by
    intro c h
    have hv : ∀ γ : X, repr R q (K γ) (Submodule.Quotient.mk (single ([], 0) 1)) =
        Submodule.Quotient.mk (single ([], γ) 1) := fun γ => by
      rw [repr_K_mk, opK_single]
      simp [wordExp]
    have h' := congrArg (fun u => repr R q u (Submodule.Quotient.mk (single ([], 0) 1))) h
    simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hv,
      map_zero, LinearMap.zero_apply] at h'
    simp only [← Submodule.mkQ_apply, ← map_smul, ← map_sum] at h'
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h'
    ext γ
    have e := apply_eq_zero_of_mem_serreSpan R q (t := ([], γ)) (by simp) h'
    by_contra hγ
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single γ
      (fun δ _ hδ => by simp [hδ])
      (fun hn => absurd (Finsupp.notMem_support_iff.1 hn) hγ)] at e
    have := congrArg (Pos.counit D q) e
    simp at this
    exact hγ this
  rw [linearIndependent_iff]
  intro c hc
  exact key c (by simpa [Finsupp.linearCombination_apply] using hc)

lemma span_range_K :
    Submodule.span k (Set.range fun γ : X => (K γ : QuantumGroup R q)) =
      (zeroPart R q).toSubmodule := by
  have h := congrArg (Submodule.map (zeroPart R q).val.toLinearMap)
    (span_zeroGen (R := R) (q := q))
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top] at h
  refine h.trans ?_
  ext x
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- A basis of a subalgebra from an independent family spanning it. -/
lemma exists_basis_subalgebra {ι A : Type*} [Ring A] [Algebra k A] {S : Subalgebra k A}
    {v : ι → A} (hli : LinearIndependent k v)
    (hsp : Submodule.span k (Set.range v) = S.toSubmodule) :
    ∃ b : Basis ι k S, ∀ i, (b i : A) = v i := by
  have hmem : ∀ i, v i ∈ S := fun i => hsp.le (Submodule.subset_span ⟨i, rfl⟩)
  have hli' : LinearIndependent k fun i => (⟨v i, hmem i⟩ : S) :=
    LinearIndependent.of_comp S.val.toLinearMap hli
  refine ⟨Basis.mk hli' fun x _ => ?_, fun i => by rw [Basis.mk_apply]⟩
  have hx : (x : A) ∈ Submodule.span k (Set.range v) := hsp.ge x.2
  rw [show Set.range v = S.val.toLinearMap '' Set.range fun i => (⟨v i, hmem i⟩ : S) by
    rw [← Set.range_comp]; rfl, ← Submodule.map_span] at hx
  obtain ⟨y, hy, e⟩ := hx
  rwa [← Subtype.ext e]

/-- Bases of `U⁻` and `U⁺` and the `K γ` give a basis of the quantum group. -/
theorem linearIndependent_and_span_triangular {ι κ : Type*} {f : ι → QuantumGroup R q}
    {e : κ → QuantumGroup R q} (hf : LinearIndependent k f)
    (hf' : Submodule.span k (Set.range f) = (negativePart R q).toSubmodule)
    (he : LinearIndependent k e)
    (he' : Submodule.span k (Set.range e) = (positivePart R q).toSubmodule) :
    LinearIndependent k (fun σ : ι × X × κ => f σ.1 * K σ.2.1 * e σ.2.2) ∧
      Submodule.span k (Set.range fun σ : ι × X × κ => f σ.1 * K σ.2.1 * e σ.2.2) = ⊤ := by
  obtain ⟨bf, hbf⟩ := exists_basis_subalgebra hf hf'
  obtain ⟨bK, hbK⟩ := exists_basis_subalgebra (linearIndependent_K (R := R) (q := q)) span_range_K
  obtain ⟨be, hbe⟩ := exists_basis_subalgebra he he'
  let b : Basis (ι × X × κ) k (QuantumGroup R q) :=
    (((bf.tensorProduct bK).tensorProduct be).map
      (LinearEquiv.ofBijective _ triangularMultiplication_bijective')).reindex
        (Equiv.prodAssoc ι X κ)
  have hb : ⇑b = fun σ : ι × X × κ => f σ.1 * K σ.2.1 * e σ.2.2 := by
    funext σ
    simp [b, triangularMultiplication, hbf, hbK, hbe]
  exact hb ▸ ⟨b.linearIndependent, b.span_eq⟩

/-- Non-zero multiples of the members of a family. -/
lemma linearIndependent_and_span_smul {ι A : Type*} [AddCommGroup A] [Module k A] {v u : ι → A}
    (hv : LinearIndependent k v) (h : ∀ i, ∃ c : k, c ≠ 0 ∧ u i = c • v i) :
    LinearIndependent k u ∧ Submodule.span k (Set.range u) = Submodule.span k (Set.range v) := by
  choose c hc e using h
  refine ⟨?_, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · rw [show u = (fun i => Units.mk0 (c i) (hc i)) • v from funext e]
    exact hv.units_smul _
  · rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, show v i = (c i)⁻¹ • u i by rw [e, smul_smul, inv_mul_cancel₀ (hc i),
      one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The image of a family spanning the half. -/
lemma linearIndependent_and_span_map {ι : Type*} {φ : Pos D q →ₐ[k] QuantumGroup R q}
    (hφ : Function.Injective φ) {S : Subalgebra k (QuantumGroup R q)} (hS : φ.range = S)
    {v : ι → Pos D q} (hv : LinearIndependent k v)
    (hv' : Submodule.span k (Set.range v) = ⊤) :
    LinearIndependent k (fun i => φ (v i)) ∧
      Submodule.span k (Set.range fun i => φ (v i)) = S.toSubmodule := by
  refine ⟨hv.map' φ.toLinearMap (LinearMap.ker_eq_bot.2 hφ), ?_⟩
  rw [show (fun i => φ (v i)) = φ.toLinearMap ∘ v from rfl, Set.range_comp, ← Submodule.map_span,
    hv', Submodule.map_top, ← hS]
  rfl

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType) {w : List I}
  (hw : D.IsLongestWord w)

include hq hD hw

omit hq hD hw in
lemma span_decreasing_eq_top (B : WordBasis D q w)
    (h : Algebra.adjoin k (Set.range B.vec) = ⊤) :
    Submodule.span k (Set.range (decreasingMonomial B.vec)) = ⊤ := by
  rw [B.span_decreasing, h, Algebra.top_toSubmodule]

/-- The monomials in the root vectors in the `F i` form a basis of `U⁻`. -/
theorem pbwF_basis : LinearIndependent k (pbwF R q w) ∧
    Submodule.span k (Set.range (pbwF R q w)) = (negativePart R q).toSubmodule := by
  obtain ⟨B⟩ := nonempty_wordBasis hq hD hw.1
  obtain ⟨h1, h2⟩ := linearIndependent_and_span_map (negImage_injective (R := R)) range_negImage
    B.linearIndependent_decreasing (span_decreasing_eq_top B (B.adjoin_eq_top hD hw))
  exact h2 ▸ linearIndependent_and_span_smul h1 (exists_pbwF_eq_smul hq B hD hw.1)

/-- The monomials in the root vectors in the `E i` form a basis of `U⁺`. -/
theorem pbwE_basis : LinearIndependent k (pbwE R q w) ∧
    Submodule.span k (Set.range (pbwE R q w)) = (positivePart R q).toSubmodule := by
  obtain ⟨B⟩ := nonempty_wordBasis hq hD hw.1
  rw [show pbwE R q w = fun m => posImage R q (increasingMonomial B.vec m) from funext (pbwE_eq B)]
  exact linearIndependent_and_span_map posImage_injective range_posImage
    B.linearIndependent_increasing
    (by rw [B.span_increasing, B.adjoin_eq_top hD hw, Algebra.top_toSubmodule])

/-- The monomials in the divided powers of the `F γ` form a basis of `U⁻`. -/
theorem pbwDividedF_basis : LinearIndependent k (pbwDividedF R q w) ∧
    Submodule.span k (Set.range (pbwDividedF R q w)) = (negativePart R q).toSubmodule := by
  obtain ⟨B⟩ := nonempty_wordBasis hq hD hw.1
  obtain ⟨h1, h2⟩ := linearIndependent_and_span_map (negImage_injective (R := R)) range_negImage
    B.linearIndependent_decreasing (span_decreasing_eq_top B (B.adjoin_eq_top hD hw))
  exact h2 ▸ linearIndependent_and_span_smul h1 (exists_pbwDividedF_eq_smul hq B hD hw.1)

/-- The monomials in the divided powers of the `E γ` form a basis of `U⁺`. -/
theorem pbwDividedE_basis : LinearIndependent k (pbwDividedE R q w) ∧
    Submodule.span k (Set.range (pbwDividedE R q w)) = (positivePart R q).toSubmodule := by
  obtain ⟨B⟩ := nonempty_wordBasis hq hD hw.1
  obtain ⟨h1, h2⟩ := linearIndependent_and_span_map (posImage_injective (R := R)) range_posImage
    B.linearIndependent_decreasing (span_decreasing_eq_top B (B.adjoin_eq_top hD hw))
  exact h2 ▸ linearIndependent_and_span_smul h1 (exists_pbwDividedE_eq_smul hq B)

/-- The monomials `f^n K_j e^m` form a basis of the quantum group. -/
theorem pbwMonomial_basis :
    LinearIndependent k (fun σ : (Fin w.length → ℕ) × X × (Fin w.length → ℕ) =>
        pbwMonomial R q w σ.1 σ.2.1 σ.2.2) ∧
      Submodule.span k (Set.range fun σ : (Fin w.length → ℕ) × X × (Fin w.length → ℕ) =>
        pbwMonomial R q w σ.1 σ.2.1 σ.2.2) = ⊤ :=
  linearIndependent_and_span_triangular (pbwF_basis hq hD hw).1 (pbwF_basis hq hD hw).2
    (pbwE_basis hq hD hw).1 (pbwE_basis hq hD hw).2

/-- The monomials `F^(m) K_m K_γ E^(n)` form a basis of the quantum group. -/
theorem pbwDividedMonomial_basis :
    LinearIndependent k (fun σ : (Fin w.length → ℕ) × X × (Fin w.length → ℕ) =>
        pbwDividedMonomial R q w σ.1 σ.2.1 σ.2.2) ∧
      Submodule.span k (Set.range fun σ : (Fin w.length → ℕ) × X × (Fin w.length → ℕ) =>
        pbwDividedMonomial R q w σ.1 σ.2.1 σ.2.2) = ⊤ := by
  obtain ⟨h1, h2⟩ := linearIndependent_and_span_triangular (pbwDividedF_basis (R := R) hq hD hw).1
    (pbwDividedF_basis hq hD hw).2 (pbwDividedE_basis hq hD hw).1 (pbwDividedE_basis hq hD hw).2
  let τ : (Fin w.length → ℕ) × X × (Fin w.length → ℕ) ≃
      (Fin w.length → ℕ) × X × (Fin w.length → ℕ) :=
    { toFun := fun σ => (σ.1, (∑ r, σ.1 r • R.rootHom (D.wordRoot w r)) + σ.2.1, σ.2.2)
      invFun := fun σ => (σ.1, σ.2.1 - ∑ r, σ.1 r • R.rootHom (D.wordRoot w r), σ.2.2)
      left_inv := fun σ => by simp
      right_inv := fun σ => by simp }
  have e : (fun σ : (Fin w.length → ℕ) × X × (Fin w.length → ℕ) =>
      pbwDividedMonomial R q w σ.1 σ.2.1 σ.2.2) =
      (fun σ => pbwDividedF R q w σ.1 * K σ.2.1 * pbwDividedE R q w σ.2.2) ∘ τ := by
    funext σ
    simp [τ, pbwDividedMonomial, pbwCartan, mul_assoc, ← K_mul_K]
  rw [e]
  exact ⟨h1.comp _ τ.injective, by rw [τ.surjective.range_comp]; exact h2⟩

end Canon.QuantumGroup

end
