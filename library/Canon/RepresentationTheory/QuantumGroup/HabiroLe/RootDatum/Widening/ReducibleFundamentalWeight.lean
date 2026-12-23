import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum

noncomputable section

namespace HabiroLeRootDatumWidening.ReducibleFundamentalWeight

open RootPairing

/-- The dot product `x · y = x₁ y₁ + x₂ y₂` on `ℚ²`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-fundamental-weight. -/
def dotQ : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The value of the dot product.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-fundamental-weight. -/
theorem dotQ_apply (x y : ℚ × ℚ) : dotQ x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- The dot product on `ℚ²` is a perfect pairing.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-fundamental-weight. -/
theorem isPerfPair_dotQ : dotQ.IsPerfPair :=
  LinearMap.IsPerfPair.of_injective (p := dotQ)
    (fun x x' h => by
      have h1 := LinearMap.congr_fun h (1, 0)
      have h2 := LinearMap.congr_fun h (0, 1)
      simp only [dotQ_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
      exact Prod.ext h1 h2)
    (fun y y' h => by
      have h1 := LinearMap.congr_fun h (1, 0)
      have h2 := LinearMap.congr_fun h (0, 1)
      simp only [LinearMap.flip_apply, dotQ_apply, one_mul, zero_mul, add_zero, zero_add] at h1 h2
      exact Prod.ext h1 h2)

/-- The root system `A₁ × A₁` in `𝔥^* = ℚ²`: roots `±e₁, ±e₂` (indices `0, 1, 2, 3`), coroots
`±2e₁, ±2e₂` in `𝔥 = ℚ²`, paired by the dot product.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-fundamental-weight. -/
def pA1A1 : RootPairing (Fin 4) ℚ (ℚ × ℚ) (ℚ × ℚ) where
  toLinearMap := dotQ
  isPerfPair_toLinearMap := isPerfPair_dotQ
  root := ⟨![(1, 0), (-1, 0), (0, 1), (0, -1)], by decide⟩
  coroot := ⟨![(2, 0), (-2, 0), (0, 2), (0, -2)], by decide⟩
  root_coroot_two := by
    intro i
    fin_cases i <;> simp [dotQ_apply]
  reflectionPerm := ![Equiv.swap 0 1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 2 3]
  reflectionPerm_root := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [dotQ_apply, Equiv.swap_apply_def, Prod.ext_iff] <;> norm_num
  reflectionPerm_coroot := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [dotQ_apply, Equiv.swap_apply_def, Prod.ext_iff] <;> norm_num

/-- `A₁ × A₁` in `ℚ²` is a root system: roots and coroots span `ℚ²`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-fundamental-weight. -/
instance isRootSystem_pA1A1 : pA1A1.IsRootSystem where
  span_root_eq_top := by
    rw [eq_top_iff]
    rintro ⟨a, c⟩ -
    have h0 : ((1 : ℚ), (0 : ℚ)) ∈ Submodule.span ℚ (Set.range pA1A1.root) :=
      Submodule.subset_span ⟨0, by simp [pA1A1]⟩
    have h2 : ((0 : ℚ), (1 : ℚ)) ∈ Submodule.span ℚ (Set.range pA1A1.root) :=
      Submodule.subset_span ⟨2, by simp [pA1A1]⟩
    have h := Submodule.add_mem _ (Submodule.smul_mem _ a h0) (Submodule.smul_mem _ c h2)
    simpa using h
  span_coroot_eq_top := by
    rw [eq_top_iff]
    rintro ⟨a, c⟩ -
    have h0 : ((2 : ℚ), (0 : ℚ)) ∈ Submodule.span ℚ (Set.range pA1A1.coroot) :=
      Submodule.subset_span ⟨0, by simp [pA1A1]⟩
    have h2 : ((0 : ℚ), (2 : ℚ)) ∈ Submodule.span ℚ (Set.range pA1A1.coroot) :=
      Submodule.subset_span ⟨2, by simp [pA1A1]⟩
    have h := Submodule.add_mem _ (Submodule.smul_mem _ (a / 2) h0)
      (Submodule.smul_mem _ (c / 2) h2)
    convert h using 1
    ext <;> simp

/-- The base `{e₁, e₂}` (indices `0, 2`) of `A₁ × A₁` in `ℚ²`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-fundamental-weight. -/
def baseA1A1 : pA1A1.Base where
  support := {0, 2}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton,
      LinearIndepOn.pair_iff _ (by decide : (0 : Fin 4) ≠ 2)]
    intro c d h
    simpa [pA1A1, Prod.ext_iff] using h
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton,
      LinearIndepOn.pair_iff _ (by decide : (0 : Fin 4) ≠ 2)]
    intro c d h
    simpa [pA1A1, Prod.ext_iff] using h
  root_mem_or_neg_mem i := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure (by simp [pA1A1]))
    · exact Or.inr (AddSubmonoid.subset_closure (by simp [pA1A1]))
    · exact Or.inl (AddSubmonoid.subset_closure (by simp [pA1A1]))
    · exact Or.inr (AddSubmonoid.subset_closure (by simp [pA1A1]))
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure (by simp [pA1A1]))
    · exact Or.inr (AddSubmonoid.subset_closure (by simp [pA1A1]))
    · exact Or.inl (AddSubmonoid.subset_closure (by simp [pA1A1]))
    · exact Or.inr (AddSubmonoid.subset_closure (by simp [pA1A1]))

/-- The source's assumption fails at this instance: `A₁ × A₁` is not irreducible, the line
`ℚ × 0` being a non-zero proper subspace stable under every reflection. The root system of a
simple Lie algebra is irreducible.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-fundamental-weight. -/
theorem not_isIrreducible_pA1A1 : ¬ pA1A1.IsIrreducible := by
  intro h
  have hq : LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) = ⊤ := by
    refine h.eq_top_of_invtSubmodule_reflection _ (fun i => ?_) ?_
    · rw [Module.End.mem_invtSubmodule]
      intro x hx
      simp only [LinearMap.mem_ker, LinearMap.snd_apply, Submodule.mem_comap] at hx ⊢
      fin_cases i <;> simp [reflection_apply, pA1A1, dotQ_apply, hx]
    · intro hb
      have h10 : ((1 : ℚ), (0 : ℚ)) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by simp
      rw [hb] at h10
      simp at h10
  have h01 : ((0 : ℚ), (1 : ℚ)) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
    rw [hq]
    exact Submodule.mem_top
  simp at h01

/-- The first fundamental weight of `A₁ × A₁` for the base `{e₁, e₂}` is `ϖ₁ = (1/2, 0)`:
`⟨ϖ₁, 2e₁⟩ = 1` and `⟨ϖ₁, 2e₂⟩ = 0`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-fundamental-weight. -/
theorem fundamentalWeight_baseA1A1_zero :
    baseA1A1.fundamentalWeight ⟨0, Finset.mem_insert_self 0 {2}⟩ = ((1 / 2 : ℚ), (0 : ℚ)) := by
  set w := baseA1A1.fundamentalWeight ⟨0, Finset.mem_insert_self 0 {2}⟩ with hw
  have key : ∀ j : baseA1A1.support, pA1A1.toLinearMap w (pA1A1.coroot j) =
      baseA1A1.toCoweightBasis.coord ⟨0, Finset.mem_insert_self 0 {2}⟩
        (baseA1A1.toCoweightBasis j) := by
    intro j
    rw [Base.toCoweightBasis_apply, hw]
    change pA1A1.toPerfPair (pA1A1.toPerfPair.symm _) _ = _
    rw [LinearEquiv.apply_symm_apply]
  have h0 := key ⟨0, Finset.mem_insert_self 0 {2}⟩
  have h2 := key ⟨2, Finset.mem_insert_of_mem (Finset.mem_singleton_self 2)⟩
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at h0 h2
  simp [pA1A1, dotQ_apply] at h0 h2
  rw [if_neg (by decide)] at h2
  ext
  · linarith
  · show w.2 = 0
    linarith

end HabiroLeRootDatumWidening.ReducibleFundamentalWeight
