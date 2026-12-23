import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GenericImage
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.CyclotomicRing
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralDual.HalfProducts

/-!
# The halves of the dual lattice in `U_ℏ`

For standard data the span over `ℤ[v, v⁻¹]` of the `(q; q)_n E^(n)` and that of the
`(q; q)_n F^(n) K_n` are closed under products: the first is the lattice dual to the integral form
of the opposite half, and both are read off from the quantum group over `ℚ(q)` (Habiro–Lê,
Section 5).

## Main definitions

* `Canon.FormalQuantumGroup.positiveHalf`, `evenNegativeHalf`: the two halves.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.mul_mem_positiveHalf`, `mul_mem_evenNegativeHalf`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.FormalQuantumGroup

open NegativeHalf (halfScale)

variable {I : Type*} [Fintype I] [DecidableEq I] (D : CartanDatum I) (d : I → ℂˣ) (w : List I)

/-- The half `V⁺` of the dual lattice, spanned by the `(q; q)_n E^(n)`. -/
def positiveHalf : Submodule ↥formalParameterHom.range (FormalQuantumGroup D.a d) :=
  Submodule.span _ (Set.range fun n : Fin w.length → ℕ =>
    formalParameterHom (halfScale D n) • pbwMonomial D d w 0 0 n)

/-- The even half `V^{ev,-}` of the dual lattice, spanned by the `(q; q)_m F^(m) K_m`. -/
def evenNegativeHalf : Submodule ↥formalParameterHom.range (FormalQuantumGroup D.a d) :=
  Submodule.span _ (Set.range fun m : Fin w.length → ℕ =>
    formalParameterHom (halfScale D m) • pbwMonomial D d w m 0 0)

variable {D d w}

omit [Fintype I] [DecidableEq I] in
/-- The factor of exponent zero is one. -/
theorem formalParameterHom_halfScale_zero :
    formalParameterHom (halfScale D (0 : Fin w.length → ℕ)) = 1 := by
  simp [halfScale, qPochhammer]

/-- The unit lies in `V⁺`. -/
theorem one_mem_positiveHalf : (1 : FormalQuantumGroup D.a d) ∈ positiveHalf D d w :=
  Submodule.subset_span ⟨0, by
    simp only [formalParameterHom_halfScale_zero, pbwMonomial_zero, one_smul]⟩

/-- The unit lies in `V^{ev,-}`. -/
theorem one_mem_evenNegativeHalf : (1 : FormalQuantumGroup D.a d) ∈ evenNegativeHalf D d w :=
  Submodule.subset_span ⟨0, by
    simp only [formalParameterHom_halfScale_zero, pbwMonomial_zero, one_smul]⟩

/-- Elements of `ℤ[q, q⁻¹]` go into `ℤ[v, v⁻¹]`. -/
theorem exists_genericScalar_eq {c : RatFunc ℚ} (hc : c ∈ integralLaurent) :
    ∃ r : ↥formalParameterHom.range, genericScalar ℂ c =
      algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) r := by
  obtain ⟨p, rfl⟩ := hc
  exact ⟨⟨formalParameterHom p, p, rfl⟩, genericScalar_integralLaurentHom p⟩

variable (hd : ∀ i, (d i : ℂ) = D.d i)

/-- The scaled monomials in the `E i` go to those of `U_ℏ`. -/
theorem genericHom_pbwScaledE (n : Fin w.length → ℕ) :
    genericHom hd (QuantumGroup.pbwScaledE D n) =
      toLaurent D.a d (formalParameterHom (halfScale D n) • pbwMonomial D d w 0 0 n) := by
  rw [QuantumGroup.pbwScaledE, genericHom_smul, genericHom_pbwDividedE,
    genericScalar_integralLaurentHom, toLaurent_smul]
  rfl

/-- The scaled monomials in the `F i`, times `K`, go to those of `U_ℏ`. -/
theorem genericHom_pbwScaledF_mul_K (m : Fin w.length → ℕ) :
    genericHom hd (QuantumGroup.pbwScaledF D m *
      QuantumGroup.K (∑ r, m r • D.wordRoot w r)) =
      toLaurent D.a d (formalParameterHom (halfScale D m) • pbwMonomial D d w m 0 0) := by
  rw [QuantumGroup.pbwScaledF, smul_mul_assoc, genericHom_smul, genericHom_pbwDividedF,
    genericScalar_integralLaurentHom, toLaurent_smul]
  rfl

/-- A combination with coefficients in `ℤ[q, q⁻¹]` of elements that go into a submodule of `U_ℏ`
goes into it. -/
theorem exists_toLaurent_eq {ι : Type*} (S : Submodule ↥formalParameterHom.range
    (FormalQuantumGroup D.a d)) (c : ι →₀ RatFunc ℚ) (hc : ∀ l, c l ∈ integralLaurent)
    (g : ι → QuantumGroup D.rootLattice qVar) (h : ∀ l ∈ c.support,
      ∃ y ∈ S, genericHom hd (g l) = toLaurent D.a d y) :
    ∃ y ∈ S, genericHom hd (c.sum fun l p => p • g l) = toLaurent D.a d y := by
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_induction _ (fun z => ∃ y ∈ S, z = toLaurent D.a d y) ?_
    ⟨0, zero_mem _, (map_zero _).symm⟩ fun l hl => ?_
  · rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨y + z, add_mem hy hz, (map_add _ _ _).symm⟩
  · obtain ⟨y, hy, e⟩ := h l hl
    obtain ⟨r, hr⟩ := exists_genericScalar_eq (hc l)
    exact ⟨r • y, Submodule.smul_mem _ _ hy, by
      rw [genericHom_smul, e, hr, Subring.smul_def, toLaurent_smul]⟩

/-- `V⁺` is closed under products. -/
theorem IsStandardData.mul_mem_positiveHalf (h : IsStandardData D d w)
    {x y : FormalQuantumGroup D.a d} (hx : x ∈ positiveHalf D d w) (hy : y ∈ positiveHalf D d w) :
    x * y ∈ positiveHalf D d w := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ positiveHalf D d w) ?_
    (fun y _ => by simp) (fun x _ => by simp) (fun x y z _ _ _ hx hy => by
      rw [add_mul]; exact add_mem hx hy) (fun x y z _ _ _ hx hy => by
      rw [mul_add]; exact add_mem hx hy) (fun r x y _ _ hxy => by
      rw [Subring.smul_def, smul_mul_assoc]; exact Submodule.smul_mem _ r hxy)
    (fun r x y _ _ hxy => by
      rw [Subring.smul_def, mul_smul_comm]; exact Submodule.smul_mem _ r hxy) hx hy
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  obtain ⟨c, hc, -, he⟩ :=
    QuantumGroup.exists_pbwScaledE_mul h.isFiniteType h.isLongestWord a b
  obtain ⟨z, hz, ez⟩ := exists_toLaurent_eq h.coe_scaling (positiveHalf D d w) c hc
    (QuantumGroup.pbwScaledE D) fun l _ => ⟨_, Submodule.subset_span ⟨l, rfl⟩,
      genericHom_pbwScaledE h.coe_scaling l⟩
  convert hz using 1
  apply h.toLaurent_injective
  rw [← ez, ← he, map_mul, map_mul, genericHom_pbwScaledE, genericHom_pbwScaledE]

/-- `V^{ev,-}` is closed under products. -/
theorem IsStandardData.mul_mem_evenNegativeHalf (h : IsStandardData D d w)
    {x y : FormalQuantumGroup D.a d} (hx : x ∈ evenNegativeHalf D d w)
    (hy : y ∈ evenNegativeHalf D d w) : x * y ∈ evenNegativeHalf D d w := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ evenNegativeHalf D d w) ?_
    (fun y _ => by simp) (fun x _ => by simp) (fun x y z _ _ _ hx hy => by
      rw [add_mul]; exact add_mem hx hy) (fun x y z _ _ _ hx hy => by
      rw [mul_add]; exact add_mem hx hy) (fun r x y _ _ hxy => by
      rw [Subring.smul_def, smul_mul_assoc]; exact Submodule.smul_mem _ r hxy)
    (fun r x y _ _ hxy => by
      rw [Subring.smul_def, mul_smul_comm]; exact Submodule.smul_mem _ r hxy) hx hy
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  obtain ⟨c, hc, hdeg, he⟩ :=
    QuantumGroup.exists_pbwScaledF_mul h.isFiniteType h.isLongestWord a b
  set α := ∑ r, a r • D.wordRoot w r with hα
  set β := ∑ r, b r • D.wordRoot w r with hβ
  set e : (RatFunc ℚ)ˣ := qVar ^ (-D.form α β) with heq
  obtain ⟨z, hz, ez⟩ := exists_toLaurent_eq h.coe_scaling (evenNegativeHalf D d w)
    ((e : RatFunc ℚ) • c)
    (fun l => by
      rw [Finsupp.smul_apply, smul_eq_mul]
      exact mul_mem (qVar_zpow_mem_integralLaurent _) (hc l))
    (fun l => QuantumGroup.pbwScaledF D l * QuantumGroup.K (∑ r, l r • D.wordRoot w r))
    fun l _ => ⟨_, Submodule.subset_span ⟨l, rfl⟩, genericHom_pbwScaledF_mul_K h.coe_scaling l⟩
  convert hz using 1
  apply h.toLaurent_injective
  rw [← ez, map_mul]
  simp only [← genericHom_pbwScaledF_mul_K h.coe_scaling, ← map_mul, ← hα, ← hβ]
  congr 1
  have hK : QuantumGroup.K α * QuantumGroup.pbwScaledF D b =
      (e : RatFunc ℚ) • (QuantumGroup.pbwScaledF D b * QuantumGroup.K α) := by
    rw [QuantumGroup.pbwScaledF, mul_smul_comm, QuantumGroup.K_mul_pbwDividedF h.isFiniteType
      h.isLongestWord.1, ← hβ, ← heq, smul_mul_assoc, smul_comm]
  rw [mul_assoc, ← mul_assoc (QuantumGroup.K α), hK, smul_mul_assoc, mul_smul_comm,
    mul_assoc (QuantumGroup.pbwScaledF D b), QuantumGroup.K_mul_K, ← mul_assoc, he,
    Finsupp.sum, Finset.sum_mul, Finset.smul_sum,
    Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (by simp)]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hdeg l hl, Finsupp.smul_apply, smul_mul_assoc, smul_smul]
  simp [hα, hβ, add_smul, Finset.sum_add_distrib]

end Canon.FormalQuantumGroup

end
