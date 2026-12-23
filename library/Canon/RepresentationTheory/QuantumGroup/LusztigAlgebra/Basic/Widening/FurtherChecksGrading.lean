import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Basic.Widening.Agreement

noncomputable section

namespace QuantumGroup

open scoped TensorProduct DirectSum

open FreeAlgebra GradedAlgebra

section Comul

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I]
  (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (q : Rˣ)

/-- The span of the tensors `a ⊗ b` with `a ∈ ′f_α`, `b ∈ ′f_{μ-α}`: the weight-`μ` part of
`′f ⊗ ′f`. -/
local notation "𝒯[" μ "]" => Submodule.span R
  (Set.ofPred fun u : FreeAlgebra R I ⊗[R] FreeAlgebra R I =>
    ∃ (α : I →₀ ℤ) (a b : FreeAlgebra R I), a ∈ weightSpace R I α ∧
      b ∈ weightSpace R I (μ - α) ∧
    u = a ⊗ₜ b)

/-- The twisted product of formula (3.1) adds weights: if `s` has weight `μ` and `t` has weight
`μ'` in `′f ⊗ ′f`, then the twisted product `s t` has weight `μ + μ'`. Any commutative ring, unit
`q` and bilinear `β`.

See more: Khovanov–Lauda I, formula (3.1).
Catalogue: qt-def-lusztig-s-algebra-f-quotient-by-the-radical-of-the-bilinear. -/
theorem twistedMul_mem_weightTensor {μ μ' : I →₀ ℤ}
    {s t : FreeAlgebra R I ⊗[R] FreeAlgebra R I} (hs : s ∈ 𝒯[μ]) (ht : t ∈ 𝒯[μ']) :
    twistedMul β q (weightSpace R I) (weightSpace R I) s t ∈ 𝒯[μ + μ'] := by
  induction hs using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, a, b, ha, hb, rfl⟩ := hu
    induction ht using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨α', a', b', ha', hb', rfl⟩ := hv
      rw [twistedMul_tmul_of_mem β q _ _ hb ha']
      refine Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨α + α', a * a', b * b', SetLike.mul_mem_graded ha ha', ?_, rfl⟩)
      have h : μ - α + (μ' - α') = μ + μ' - (α + α') := by abel
      rw [← h]
      exact SetLike.mul_mem_graded hb hb'
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx

/-- Lusztig's `r` respects weights: for `x ∈ ′f_μ`, `r(x)` lies in the span of the `a ⊗ b` with
`a ∈ ′f_α`, `b ∈ ′f_{μ-α}`. Any commutative ring, unit `q` and bilinear `β`.

See more: Khovanov–Lauda I, §3.1, unnumbered (recalled from [34, §1]).
Catalogue: qt-def-lusztig-s-algebra-f-quotient-by-the-radical-of-the-bilinear. -/
theorem lusztigComul_mem_weightTensor {μ : I →₀ ℤ} {x : FreeAlgebra R I}
    (hx : x ∈ weightSpace R I μ) : lusztigComul β q x ∈ 𝒯[μ] := by
  have one_mem : (1 : FreeAlgebra R I) ∈ weightSpace R I 0 := SetLike.GradedOne.one_mem
  have ι_mem : ∀ j, ι R j ∈ weightSpace R I (Finsupp.single j 1) := fun j =>
    Submodule.subset_span ⟨[j], by simp, by simp⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.prod_nil, lusztigComul_one]
      exact Submodule.subset_span ⟨0, 1, 1, one_mem, by rw [sub_zero]; exact one_mem, rfl⟩
    | cons j w ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [lusztigComul_mul]
      refine twistedMul_mem_weightTensor β q ?_ ih
      rw [lusztigComul_ι]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨Finsupp.single j 1, ι R j, 1, ι_mem j,
        by rw [sub_self]; exact one_mem, rfl⟩) (Submodule.subset_span ⟨0, 1, ι R j, one_mem,
        by rw [sub_zero]; exact ι_mem j, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The weight spaces of `′f` off `ℕ[I]` are zero: `weightSpace R I ν = ⊥` whenever some
coefficient `ν i` is negative, so the `ℤ[I]`-grading of `′f` is the source's `ℕ[I]`-grading
extended by zero. Any commutative ring.
See more: Khovanov–Lauda I, §3.1, unnumbered (recalled from [34, §1]).
Catalogue: qt-def-lusztig-s-algebra-f-free-half-of-the-quantized-enveloping-al. -/
theorem weightSpace_eq_bot_of_apply_neg {ν : I →₀ ℤ} {i : I} (hν : ν i < 0) :
    weightSpace R I ν = ⊥ := by
  have hnn : ∀ w : List I, 0 ≤ (w.map fun j => Finsupp.single j (1 : ℤ)).sum i := by
    intro w
    induction w with
    | nil => simp
    | cons j w ih =>
      rw [List.map_cons, List.sum_cons, Finsupp.add_apply]
      have hj : 0 ≤ Finsupp.single j (1 : ℤ) i := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      exact add_nonneg hj ih
  rw [weightSpace, Submodule.span_eq_bot]
  rintro x ⟨w, hw, rfl⟩
  exact absurd (hw ▸ hnn w) (not_le.mpr hν)

end Comul

section Grading

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I]
  (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (q : Kˣ)

/-- Weight spaces of different weight are orthogonal for Lusztig's form: `(a, b) = 0` for
`a ∈ ′f_μ`, `b ∈ ′f_ν`, `μ ≠ ν`. Any field, unit `q` and bilinear `β`; no symmetry is used.

See more: Khovanov–Lauda I, §3.1, unnumbered (recalled from [34, §1]).
Catalogue: qt-def-lusztig-s-algebra-f-quotient-by-the-radical-of-the-bilinear. -/
theorem lusztigBilinForm_eq_zero_of_mem_weightSpace {μ ν : I →₀ ℤ} {a b : FreeAlgebra K I}
    (ha : a ∈ weightSpace K I μ) (hb : b ∈ weightSpace K I ν) (hμν : μ ≠ ν) :
    lusztigBilinForm β q a b = 0 := by
  have hε : ∀ {μ : I →₀ ℤ} {a : FreeAlgebra K I}, a ∈ weightSpace K I μ → μ ≠ 0 →
      algebraMapInv (R := K) (X := I) a = 0 := by
    intro μ a ha hμ
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      rcases w with _ | ⟨j, u⟩
      · simp only [List.map_nil, List.sum_nil] at hw; exact absurd hw.symm hμ
      · simp [algebraMapInv]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [hx]
  have hc : ∀ {i : I} {μ : I →₀ ℤ} {a : FreeAlgebra K I}, a ∈ weightSpace K I μ →
      μ ≠ Finsupp.single i 1 → coeffGen i a = 0 := by
    intro i μ a ha hμ
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      rcases w with _ | ⟨j, u⟩
      · simp [coeffGen_one]
      · rw [List.map_cons, List.prod_cons, coeffGen_mul]
        rcases u with _ | ⟨k, u⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hw
          subst hw
          have hji : j ≠ i := fun h => hμ (by rw [h])
          simp [coeffGen_ι, hji, algebraMapInv]
        · simp [algebraMapInv]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [hx]
  have hρ : ∀ (i : I) {μ : I →₀ ℤ} {a : FreeAlgebra K I}, a ∈ weightSpace K I μ →
      TensorProduct.lid K (FreeAlgebra K I)
        ((coeffGen i).rTensor (FreeAlgebra K I) (lusztigComul β q a)) ∈
          weightSpace K I (μ - Finsupp.single i 1) := by
    intro i μ a ha
    have ht := lusztigComul_mem_weightTensor β q ha
    generalize lusztigComul β q a = t at ht ⊢
    induction ht using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨α, a₁, b₁, ha₁, hb₁, rfl⟩ := hu
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      by_cases hα : α = Finsupp.single i 1
      · subst hα; exact Submodule.smul_mem _ _ hb₁
      · rw [hc ha₁ hα, zero_smul]; exact Submodule.zero_mem _
    | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r hx
  have key : ∀ (w : List I) (μ : I →₀ ℤ) (a : FreeAlgebra K I), a ∈ weightSpace K I μ →
      μ ≠ (w.map fun i => Finsupp.single i 1).sum →
        lusztigBilinForm β q a (w.map (ι K)).prod = 0 := by
    intro w
    induction w with
    | nil =>
      intro μ a ha hμ
      have h1 : lusztigBilinForm β q a 1 = algebraMapInv (R := K) (X := I) a := by
        simp [lusztigBilinForm]
      simp only [List.map_nil, List.sum_nil, List.prod_nil] at hμ ⊢
      rw [h1, hε ha hμ]
    | cons j w ih =>
      intro μ a ha hμ
      simp only [List.map_cons, List.sum_cons, List.prod_cons] at hμ ⊢
      rw [lusztigBilinForm_ι_mul, ih _ _ (hρ j ha) (fun h => hμ (by rw [← h]; abel)),
        smul_zero]
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    exact key w μ a ha hμν
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- The radical of Lusztig's form is homogeneous: every weight component of an element of
`lusztigRadical β q` lies in `lusztigRadical β q`. Any field, unit `q` and bilinear `β`.

See more: Khovanov–Lauda I, §3.1, unnumbered (recalled from [34, §1]).
Catalogue: qt-def-lusztig-s-algebra-f-quotient-by-the-radical-of-the-bilinear. -/
theorem decompose_mem_lusztigRadical {x : FreeAlgebra K I} (hx : x ∈ lusztigRadical β q)
    (ν : I →₀ ℤ) :
    (DirectSum.decompose (weightSpace K I) x ν : FreeAlgebra K I) ∈ lusztigRadical β q := by
  classical
  have hx' : ∀ y, lusztigBilinForm β q x y = 0 := fun y =>
    LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
  have hright : ∀ {ν : I →₀ ℤ} {a : FreeAlgebra K I}, a ∈ weightSpace K I ν → ∀ y,
      lusztigBilinForm β q a y =
        lusztigBilinForm β q a (DirectSum.decompose (weightSpace K I) y ν) := by
    intro ν a ha y
    conv_lhs => rw [← DirectSum.sum_support_decompose (weightSpace K I) y]
    rw [map_sum]
    refine Finset.sum_eq_single ν (fun μ _ hμ =>
      lusztigBilinForm_eq_zero_of_mem_weightSpace β q ha (SetLike.coe_mem _) (Ne.symm hμ))
      (fun hν => by rw [DFinsupp.notMem_support_iff.mp hν, ZeroMemClass.coe_zero, map_zero])
  have hleft : ∀ {ν : I →₀ ℤ} {b : FreeAlgebra K I}, b ∈ weightSpace K I ν →
      lusztigBilinForm β q x b =
        lusztigBilinForm β q (DirectSum.decompose (weightSpace K I) x ν) b := by
    intro ν b hb
    conv_lhs => rw [← DirectSum.sum_support_decompose (weightSpace K I) x]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_single ν (fun μ _ hμ =>
      lusztigBilinForm_eq_zero_of_mem_weightSpace β q (SetLike.coe_mem _) hb hμ)
      (fun hν => by
        rw [DFinsupp.notMem_support_iff.mp hν, ZeroMemClass.coe_zero, map_zero,
          LinearMap.zero_apply])
  refine LinearMap.mem_ker.mpr (LinearMap.ext fun y => ?_)
  rw [LinearMap.zero_apply, hright (SetLike.coe_mem _) y, ← hleft (SetLike.coe_mem _), hx']

end Grading

end QuantumGroup
