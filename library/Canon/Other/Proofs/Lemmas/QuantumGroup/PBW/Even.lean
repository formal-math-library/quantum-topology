import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.TriangularBasis
import Canon.Other.Proofs.QuantumGroup.Even

/-!
# The PBW basis of the even part

The even part is spanned by the products `x K (ν + 2 γ) z` with `x` in `U⁻` of degree `-ν` and `z`
in `U⁺`, so the monomials `F^(m) K_m K_γ² E^(n)` form a basis of it when doubling is injective on
the lattice.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}
  {k : Type*} [Field k] {q : kˣ}

variable (R q) in
/-- The span of the products `x K (ν + γ + γ) z` with `x` of degree `-ν` in `U⁻` and `z ∈ U⁺`. -/
def evenSpan : Submodule k (QuantumGroup R q) :=
  Submodule.span k {u | ∃ (ν : I →₀ ℤ) (y : Pos D q) (γ : X) (z : QuantumGroup R q),
    y ∈ Pos.degreePart D q ν ∧ z ∈ positivePart R q ∧
      u = negImage R q y * K (R.rootHom ν + (γ + γ)) * z}

lemma positivePart_le_evenSubalgebra : positivePart R q ≤ evenSubalgebra R q :=
  Algebra.adjoin_mono fun _ hx => Or.inl (Or.inl hx)

lemma K_mul_negImage {ν : I →₀ ℤ} {y : Pos D q} (hy : y ∈ Pos.degreePart D q ν) (α : I →₀ ℤ) :
    ∃ c : k, c ≠ 0 ∧ (K (R.rootHom α) : QuantumGroup R q) * negImage R q y =
      c • (negImage R q y * K (R.rootHom α)) := by
  refine ⟨((q ^ D.form (-α) ν : kˣ) : k), Units.ne_zero _, ?_⟩
  have h := congrArg (fromRootLattice R q) (K_mul_negHom α y)
  rw [Pos.twist_of_mem hy, map_smul, smul_mul_assoc] at h
  simpa [negImage] using h

lemma E_mul_negImage (i : I) (y : Pos D q) :
    ∃ κ : k, (E i : QuantumGroup R q) * negImage R q y = negImage R q y * E i +
      κ • (K (R.rootHom (single i 1)) * negImage R q (Pos.leftDeriv D q i y) -
        negImage R q (Pos.rightDeriv D q i y) * K (-R.rootHom (single i 1))) := by
  refine ⟨(((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ))⁻¹, ?_⟩
  have h := congrArg (fromRootLattice R q)
    (congrArg (flipHom D.rootLattice q) (F_mul_posHom i y))
  simpa [negImage, flipHom_posHom] using h

lemma negImage_mul_K_mem {ν : I →₀ ℤ} {y : Pos D q} (hy : y ∈ Pos.degreePart D q ν) :
    negImage R q y * K (R.rootHom ν) ∈ evenSubalgebra R q := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl, rfl⟩ := hy
    induction w with
    | nil => simp [one_mem]
    | cons l w ih =>
      have hw := Pos.word_mem_degreePart (D := D) (q := q) w
      set a := negImage R q (w.map (theta D q)).prod
      obtain ⟨c, hc0, hc⟩ := K_mul_negImage (R := R) hw (single l 1)
      have hgen : (F l : QuantumGroup R q) * K (R.rootHom (single l 1)) ∈ evenSubalgebra R q :=
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨l, by simp [Ki_eq]⟩))
      have h := mul_mem hgen ih
      rw [← mul_assoc, mul_assoc (F l), hc, mul_smul_comm, smul_mul_assoc, mul_assoc (F l),
        mul_assoc a, K_mul_K, ← map_add, ← mul_assoc] at h
      rw [List.map_cons, List.prod_cons, map_mul, negImage_theta, Pos.wordDegree_cons]
      simpa [smul_smul, inv_mul_cancel₀ hc0] using (evenSubalgebra R q).smul_mem h c⁻¹
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, add_mul]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [map_smul, smul_mul_assoc]
    exact (evenSubalgebra R q).smul_mem ha c

lemma evenSpan_le_evenSubalgebra : evenSpan R q ≤ (evenSubalgebra R q).toSubmodule := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨ν, y, γ, z, hy, hz, rfl⟩
  rw [← K_mul_K, ← mul_assoc, ← K_mul_K γ γ, ← sq]
  show _ ∈ evenSubalgebra R q
  exact mul_mem (mul_mem (negImage_mul_K_mem hy) (Algebra.subset_adjoin (Or.inr ⟨γ, rfl⟩)))
    (positivePart_le_evenSubalgebra hz)

lemma mem_evenSpan {ν : I →₀ ℤ} {y : Pos D q} (hy : y ∈ Pos.degreePart D q ν) (γ : X)
    {z : QuantumGroup R q} (hz : z ∈ positivePart R q) {μ : X}
    (hμ : μ = R.rootHom ν + (γ + γ)) : negImage R q y * K μ * z ∈ evenSpan R q :=
  Submodule.subset_span ⟨ν, y, γ, z, hy, hz, hμ ▸ rfl⟩

lemma K_mul_negImage_word (w : List I) (δ : X) :
    ∃ c : k, (K δ : QuantumGroup R q) * negImage R q (w.map (theta D q)).prod =
      c • (negImage R q (w.map (theta D q)).prod * K δ) := by
  induction w with
  | nil => exact ⟨1, by simp⟩
  | cons l w ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨u, hu⟩ : ∃ u : k, (K δ : QuantumGroup R q) * F l = u • (F l * K δ) :=
      ⟨_, K_mul_F δ l⟩
    refine ⟨u * c, ?_⟩
    rw [List.map_cons, List.prod_cons, map_mul, negImage_theta, ← mul_assoc, hu, smul_mul_assoc,
      mul_assoc, hc, mul_smul_comm, smul_smul, mul_assoc]

/-- The span is stable under left multiplication by the even part. -/
lemma mul_mem_evenSpan {g u : QuantumGroup R q} (hg : g ∈ evenSubalgebra R q)
    (hu : u ∈ evenSpan R q) : g * u ∈ evenSpan R q := by
  induction hg using Algebra.adjoin_induction generalizing u with
  | algebraMap c => rw [← Algebra.smul_def]; exact Submodule.smul_mem _ c hu
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem (ha hu) (hb hu)
  | mul a b _ _ ha hb => rw [mul_assoc]; exact ha (hb hu)
  | mem g hg =>
    induction hu using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    | mem u hu =>
      obtain ⟨ν, y, γ, z, hy, hz, rfl⟩ := hu
      set μ := R.rootHom ν + (γ + γ) with hμ
      rcases hg with (⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨δ, rfl⟩
      · obtain ⟨κ, hκ⟩ := E_mul_negImage (R := R) l y
        obtain ⟨c, -, hc⟩ := K_mul_negImage (R := R) (Pos.leftDeriv_mem hy l) (single l 1)
        obtain ⟨s, hs⟩ : ∃ s : k, (E l : QuantumGroup R q) * K μ = s • (K μ * E l) := by
          refine ⟨(((q ^ ((D.d l : ℤ) * R.coroot l μ))⁻¹ : kˣ) : k), ?_⟩
          rw [K_mul_E, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        simp only [← mul_assoc, hκ, add_mul, sub_mul, smul_mul_assoc, hc]
        rw [mul_assoc (negImage R q y) (E l), hs, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
          mul_assoc _ (E l) z, mul_assoc _ (K (R.rootHom _)) (K μ),
          mul_assoc _ (K (-R.rootHom _)) (K μ), K_mul_K, K_mul_K]
        refine add_mem (Submodule.smul_mem _ _ (mem_evenSpan hy γ
            (mul_mem (Algebra.subset_adjoin ⟨l, rfl⟩) hz) hμ))
          (Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _
            (mem_evenSpan (Pos.leftDeriv_mem hy l) (γ + R.rootHom (single l 1)) hz ?_))
            (mem_evenSpan (Pos.rightDeriv_mem hy l) γ hz ?_)))
        · rw [hμ, map_sub]; abel
        · rw [hμ, map_sub]; abel
      · obtain ⟨c, -, hc⟩ := K_mul_negImage (R := R) hy (single l 1)
        dsimp only
        rw [show (F l * Ki l : QuantumGroup R q) = F l * K (R.rootHom (single l 1)) by
          simp [Ki_eq]]
        rw [← mul_assoc, ← mul_assoc, mul_assoc (F l), hc, mul_smul_comm, smul_mul_assoc,
          smul_mul_assoc, ← mul_assoc, mul_assoc _ (K _) (K μ), K_mul_K, ← negImage_theta,
          ← map_mul]
        refine Submodule.smul_mem _ _
          (mem_evenSpan (Pos.mul_mem_degreePart (Pos.theta_mem_degreePart l) hy) γ hz ?_)
        rw [hμ, map_add]; abel
      · induction hy using Submodule.span_induction with
        | zero => simp
        | add a b _ _ ha hb =>
          simp only [map_add, add_mul, mul_add]
          exact add_mem ha hb
        | smul c a _ ha =>
          simp only [map_smul, smul_mul_assoc, mul_smul_comm]
          exact Submodule.smul_mem _ c ha
        | mem y hy =>
          obtain ⟨v, hv, rfl⟩ := hy
          obtain ⟨c, hc⟩ := K_mul_negImage_word (R := R) (q := q) v δ
          dsimp only
          rw [← mul_assoc, ← mul_assoc, sq, mul_assoc (K δ), hc, mul_smul_comm, ← mul_assoc, hc]
          simp only [smul_mul_assoc, smul_smul]
          rw [mul_assoc _ (K δ) (K δ), mul_assoc _ (K δ * K δ) (K μ), K_mul_K, K_mul_K]
          refine Submodule.smul_mem _ _
            (mem_evenSpan (hv ▸ Pos.word_mem_degreePart v) (γ + δ) hz ?_)
          rw [hμ]; abel

lemma evenSubalgebra_le_evenSpan : (evenSubalgebra R q).toSubmodule ≤ evenSpan R q := by
  intro u hu
  have h1 : (1 : QuantumGroup R q) ∈ evenSpan R q := by
    simpa using mem_evenSpan (R := R) (Pos.one_mem_degreePart (D := D) (q := q)) 0
      (positivePart R q).one_mem (μ := 0) (by simp)
  simpa using mul_mem_evenSpan hu h1

lemma decreasingMonomial_mem_degreePart : ∀ {n : ℕ} {e : Fin n → Pos D q}
    {β : Fin n → I →₀ ℤ}, (∀ r, e r ∈ Pos.degreePart D q (β r)) → ∀ m : Fin n → ℕ,
      decreasingMonomial e m ∈ Pos.degreePart D q (∑ r, m r • β r)
  | 0, e, β, _, m => by simpa [decreasingMonomial] using Pos.one_mem_degreePart
  | n + 1, e, β, he, m => by
    rw [← Fin.cons_self_tail e, decreasingMonomial_cons, Fin.sum_univ_succ, add_comm]
    exact Pos.mul_mem_degreePart (decreasingMonomial_mem_degreePart (fun r => he r.succ)
      (Fin.tail m)) (pow_mem_degreePart (he 0) _)

/-- The monomials `F^(m) K_m K_γ² E^(n)` form a basis of the even part. -/
theorem pbwEvenMonomial_basis (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)
    {w : List I} (hw : D.IsLongestWord w) (hX : Function.Injective fun γ : X => γ + γ) :
    LinearIndependent k (fun σ : (Fin w.length → ℕ) × X × (Fin w.length → ℕ) =>
        pbwEvenMonomial R q w σ.1 σ.2.1 σ.2.2) ∧
      Submodule.span k (Set.range fun σ : (Fin w.length → ℕ) × X × (Fin w.length → ℕ) =>
        pbwEvenMonomial R q w σ.1 σ.2.1 σ.2.2) = (evenSubalgebra R q).toSubmodule := by
  obtain ⟨B⟩ := nonempty_wordBasis hq hD hw.1
  choose c hc e using fun m => exists_pbwDividedF_eq_smul (R := R) hq B hD hw.1 m
  have hE := (pbwDividedE_basis (R := R) hq hD hw).2
  have hcartan : ∀ m : Fin w.length → ℕ,
      R.rootHom (∑ r, m r • D.wordRoot w r) = ∑ r, m r • R.rootHom (D.wordRoot w r) := by
    simp [map_sum, map_nsmul]
  have hmon : ∀ m γ n, pbwEvenMonomial R q w m γ n = pbwDividedF R q w m *
      K (R.rootHom (∑ r, m r • D.wordRoot w r) + (γ + γ)) * pbwDividedE R q w n := by
    intro m γ n
    rw [pbwEvenMonomial, pbwCartan, hcartan, mul_assoc (pbwDividedF R q w m), sq, K_mul_K,
      K_mul_K]
  refine ⟨?_, le_antisymm (Submodule.span_le.2 ?_) ?_⟩
  · have h := (pbwDividedMonomial_basis (R := R) hq hD hw).1.comp
      (fun σ : (Fin w.length → ℕ) × X × (Fin w.length → ℕ) => (σ.1, σ.2.1 + σ.2.1, σ.2.2))
      fun a b h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext (hX h.2.1) h.2.2)
    simpa [pbwEvenMonomial, pbwDividedMonomial, Function.comp_def, sq, K_mul_K] using h
  · rintro _ ⟨σ, rfl⟩
    dsimp only
    rw [hmon, e, smul_mul_assoc, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (evenSpan_le_evenSubalgebra (mem_evenSpan
      (decreasingMonomial_mem_degreePart B.mem_degree _) σ.2.1
      (hE.le (Submodule.subset_span ⟨_, rfl⟩)) rfl))
  · refine evenSubalgebra_le_evenSpan.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨ν, y, γ, z, hy, hz, rfl⟩
    rw [← Subalgebra.mem_toSubmodule, ← hE] at hz
    induction hz using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
    | mem z hz =>
      obtain ⟨n, rfl⟩ := hz
      have htop : y ∈ Submodule.span k (Set.range (decreasingMonomial B.vec)) := by
        rw [span_decreasing_eq_top B (B.adjoin_eq_top hD hw)]
        trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at htop
      obtain ⟨f, hf⟩ := htop
      rw [← Pos.degreeProj_of_mem hy, ← hf, Finsupp.sum, map_sum, map_sum, Finset.sum_mul,
        Finset.sum_mul]
      refine sum_mem fun m _ => ?_
      rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      rcases eq_or_ne (∑ r, m r • D.wordRoot w r) ν with hm | hm
      · subst hm
        rw [Pos.degreeProj_of_mem (decreasingMonomial_mem_degreePart B.mem_degree m)]
        have : negImage R q (decreasingMonomial B.vec m) = (c m)⁻¹ • pbwDividedF R q w m := by
          rw [e, smul_smul, inv_mul_cancel₀ (hc m), one_smul]
        rw [this, smul_mul_assoc, smul_mul_assoc, ← hmon]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(m, γ, n), rfl⟩)
      · rw [Pos.degreeProj_of_mem_ne (decreasingMonomial_mem_degreePart B.mem_degree m) hm]
        simp

end Canon.QuantumGroup

end
