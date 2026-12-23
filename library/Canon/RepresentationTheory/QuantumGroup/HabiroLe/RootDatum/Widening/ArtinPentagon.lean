import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum

namespace ArtinPentagonWidening

open CoxeterMatrix

/-- The Coxeter matrix `RootPairing.Base.coxeterMatrix` of a base of any crystallographic root
pairing has no entry `5`: its entries are `1` on the diagonal and `2, 3, 4, 6` or `0` off it.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.5.1, unnumbered, pdf p. 41.
Catalogue: qt-def-artin-braid-group-of-a-root-system. -/
theorem base_coxeterMatrix_ne_five {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base) [DecidableEq ι]
    [P.IsCrystallographic] (i j : b.support) : b.coxeterMatrix i j ≠ 5 := by
  dsimp only [RootPairing.Base.coxeterMatrix]
  split_ifs <;> decide

/-- The entry `m₀₁` of `CoxeterMatrix.I 3` (type `I₂(5)`) is `5`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.5.1, unnumbered, pdf p. 41.
Catalogue: qt-def-artin-braid-group-of-a-root-system. -/
theorem pentagon_entry : CoxeterMatrix.I 3 0 1 = 5 := rfl

/-- Our reading of the source's assumption fails in Lean at `I₂(5)`: for every crystallographic root pairing with a base
and every choice `e` of two simple roots, the Coxeter matrix of the base at `e` is not
`CoxeterMatrix.I 3`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.5.1, unnumbered, pdf p. 41.
Catalogue: qt-def-artin-braid-group-of-a-root-system. -/
theorem not_base_coxeterMatrix_eq_pentagon {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)
    [DecidableEq ι] [P.IsCrystallographic] (e : Fin 2 → b.support) :
    ¬ ∀ i j, b.coxeterMatrix (e i) (e j) = CoxeterMatrix.I 3 i j := fun h =>
  base_coxeterMatrix_ne_five b (e 0) (e 1) ((h 0 1).trans pentagon_entry)

/-- `CoxeterMatrix.artinRelation` at `I₂(5)`: the word `T₁T₀T₁T₀T₁ (T₀T₁T₀T₁T₀)⁻¹` (Mathlib's
alternating braid word from `0` to `1` of odd length `5` begins with `1`).
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.5.1, unnumbered, pdf p. 41.
Catalogue: qt-def-artin-braid-group-of-a-root-system. -/
theorem artinRelation_pentagon :
    (CoxeterMatrix.I 3).artinRelation 0 1 =
      FreeGroup.of 1 * (FreeGroup.of 0 * (FreeGroup.of 1 * (FreeGroup.of 0 * FreeGroup.of 1))) *
        (FreeGroup.of 0 * (FreeGroup.of 1 * (FreeGroup.of 0 * (FreeGroup.of 1 *
          FreeGroup.of 0))))⁻¹ := by
  simp [CoxeterMatrix.artinRelation, CoxeterSystem.braidWord, CoxeterSystem.alternatingWord,
    CoxeterMatrix.I]

/-- The five-letter braid relation `T₀T₁T₀T₁T₀ = T₁T₀T₁T₀T₁` holds in the Artin group of
`I₂(5)`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.5.1, unnumbered, pdf p. 41.
Catalogue: qt-def-artin-braid-group-of-a-root-system. -/
theorem braid_pentagon :
    (PresentedGroup.of 0 * (PresentedGroup.of 1 * (PresentedGroup.of 0 * (PresentedGroup.of 1 *
      PresentedGroup.of 0))) : (CoxeterMatrix.I 3).ArtinGroup) =
      PresentedGroup.of 1 * (PresentedGroup.of 0 * (PresentedGroup.of 1 * (PresentedGroup.of 0 *
        PresentedGroup.of 1))) := by
  have h1 := PresentedGroup.one_of_mem
    (show (CoxeterMatrix.I 3).artinRelation 0 1 ∈
      Set.range (Function.uncurry (CoxeterMatrix.I 3).artinRelation) from ⟨(0, 1), rfl⟩)
  rw [artinRelation_pentagon] at h1
  simp only [map_mul, map_inv] at h1
  exact (mul_inv_eq_one.1 h1).symm

/-- The generator `T₀` of the Artin group of `I₂(5)` has `T₀² ≠ 1`: the group is not the Coxeter
group of `I₂(5)` (there `s₀² = 1`), and it is not trivial.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.5.1, unnumbered, pdf p. 41.
Catalogue: qt-def-artin-braid-group-of-a-root-system. -/
theorem sq_ne_one_pentagon :
    (PresentedGroup.of 0 : (CoxeterMatrix.I 3).ArtinGroup) ^ 2 ≠ 1 := by
  have hlen : ∀ w : List (Fin 2), FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))
      (w.map FreeGroup.of).prod = Multiplicative.ofAdd (w.length : ℤ) := by
    intro w
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, FreeGroup.lift_apply_of, List.length_cons,
        ← ofAdd_add]
      push_cast
      ring_nf
  let φ : (CoxeterMatrix.I 3).ArtinGroup →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ)) (by
      rintro _ ⟨⟨k, l⟩, rfl⟩
      simp only [Function.uncurry_apply_pair, CoxeterMatrix.artinRelation, map_mul, map_inv,
        hlen, CoxeterSystem.length_alternatingWord, (CoxeterMatrix.I 3).symmetric k l,
        mul_inv_cancel])
  intro h
  have h1 := congrArg (fun g => Multiplicative.toAdd (φ g)) h
  simp only [map_pow, map_one, toAdd_pow, toAdd_one] at h1
  rw [show φ (PresentedGroup.of 0) = Multiplicative.ofAdd 1 from PresentedGroup.toGroup.of _] at h1
  simp at h1

/-- The printed case given back: at `A₂` (`CoxeterMatrix.I 1`, entry `3`) the relation of the
Artin group is the source's `T_α T_β T_α = T_β T_α T_β`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.5.1, unnumbered, pdf p. 41.
Catalogue: qt-def-artin-braid-group-of-a-root-system. -/
theorem braid_triangle :
    (PresentedGroup.of 0 * (PresentedGroup.of 1 * PresentedGroup.of 0) :
      (CoxeterMatrix.I 1).ArtinGroup) =
      PresentedGroup.of 1 * (PresentedGroup.of 0 * PresentedGroup.of 1) := by
  have h1 := PresentedGroup.one_of_mem
    (show (CoxeterMatrix.I 1).artinRelation 0 1 ∈
      Set.range (Function.uncurry (CoxeterMatrix.I 1).artinRelation) from ⟨(0, 1), rfl⟩)
  have hr : (CoxeterMatrix.I 1).artinRelation 0 1 =
      FreeGroup.of 1 * (FreeGroup.of 0 * FreeGroup.of 1) *
        (FreeGroup.of 0 * (FreeGroup.of 1 * FreeGroup.of 0))⁻¹ := by
    simp [CoxeterMatrix.artinRelation, CoxeterSystem.braidWord, CoxeterSystem.alternatingWord,
      CoxeterMatrix.I]
  rw [hr] at h1
  simp only [map_mul, map_inv] at h1
  exact (mul_inv_eq_one.1 h1).symm

open RootPairing

/-- Auxiliary definition: the dot product `(x, y) ↦ x₀ y₀ + x₁ y₁` on `ℚ²`, the pairing of the
root system `A₁ × A₁` below.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.5.1, unnumbered,
pdf p. 41.
Catalogue: qt-def-artin-braid-group-of-a-root-system. -/
def dot : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 0 + x 1 * y 1)
    (fun x x' y => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The value of the dot product `dot`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.5.1, unnumbered, pdf p. 41.
Catalogue: qt-def-artin-braid-group-of-a-root-system. -/
theorem dot_apply (x y : Fin 2 → ℚ) : dot x y = x 0 * y 0 + x 1 * y 1 := rfl

/-- The root system `A₁ × A₁` in `ℚ²` (the root system of `sl₂ × sl₂`, which is not simple): roots
`±e₀, ±e₁`, coroots `±2e₀, ±2e₁`, for the dot product.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.5.1, unnumbered, pdf p. 41.
Catalogue: qt-def-artin-braid-group-of-a-root-system. -/
def pairA1A1 : RootPairing (Fin 4) ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) :=
  have hinj : Function.Injective dot := by
    intro x y h
    have h0 := LinearMap.congr_fun h ![1, 0]
    have h1 := LinearMap.congr_fun h ![0, 1]
    simp only [dot_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, mul_zero, add_zero, zero_add] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hsurj : Function.Surjective dot := by
    intro f
    refine ⟨![f ![1, 0], f ![0, 1]], LinearMap.ext fun y => ?_⟩
    have hy : y = y 0 • ![1, 0] + y 1 • ![0, 1] := by
      funext i
      fin_cases i <;> simp
    have hf : f y = y 0 * f ![1, 0] + y 1 * f ![0, 1] := by
      conv_lhs => rw [hy]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hf, dot_apply]
    show f ![1, 0] * y 0 + f ![0, 1] * y 1 = _
    ring
  have hflip : dot.flip = dot := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    rw [LinearMap.flip_apply, dot_apply, dot_apply]
    ring
  { toLinearMap := dot
    isPerfPair_toLinearMap := ⟨⟨hinj, hsurj⟩, by rw [hflip]; exact ⟨hinj, hsurj⟩⟩
    root := ⟨![![1, 0], ![-1, 0], ![0, 1], ![0, -1]], by decide⟩
    coroot := ⟨![![2, 0], ![-2, 0], ![0, 2], ![0, -2]], by decide⟩
    root_coroot_two := by
      intro i
      fin_cases i <;> simp [dot_apply]
    reflectionPerm := ![Equiv.swap 0 1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 2 3]
    reflectionPerm_root := by
      intro i j
      fin_cases i <;> fin_cases j <;> funext k <;> fin_cases k <;>
        simp [dot_apply, Equiv.swap_apply_def] <;> norm_num
    reflectionPerm_coroot := by
      intro i j
      fin_cases i <;> fin_cases j <;> funext k <;> fin_cases k <;>
        simp [dot_apply, Equiv.swap_apply_def] <;> norm_num }

/-- The pairings of `A₁ × A₁` are the integers `0, ±2`, so this root system is crystallographic.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.5.1, unnumbered, pdf p. 41.
Catalogue: qt-def-artin-braid-group-of-a-root-system. -/
instance isCrystallographic_pairA1A1 : pairA1A1.IsCrystallographic := by
  refine ⟨fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    first
    | (refine ⟨0, ?_⟩; rw [← root_coroot_eq_pairing]; simp [pairA1A1, dot_apply]; done)
    | (refine ⟨2, ?_⟩; rw [← root_coroot_eq_pairing]; simp [pairA1A1, dot_apply]; done)
    | (refine ⟨-2, ?_⟩; rw [← root_coroot_eq_pairing]; simp [pairA1A1, dot_apply])

/-- The base `{e₀, e₁}` (indices `0, 2`) of `A₁ × A₁`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.5.1, unnumbered, pdf p. 41.
Catalogue: qt-def-artin-braid-group-of-a-root-system. -/
def baseA1A1 : pairA1A1.Base where
  support := {0, 2}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [pairA1A1] at h0 h1
    exact ⟨h0, h1⟩
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [pairA1A1] at h0 h1
    exact ⟨h0, h1⟩
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · refine Or.inr ?_
      have e : -pairA1A1.root 1 = pairA1A1.root 0 := by
        funext k
        fin_cases k <;> simp [pairA1A1]
      exact e ▸ AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩
    · exact Or.inl (AddSubmonoid.subset_closure ⟨2, by simp, rfl⟩)
    · refine Or.inr ?_
      have e : -pairA1A1.root 3 = pairA1A1.root 2 := by
        funext k
        fin_cases k <;> simp [pairA1A1]
      exact e ▸ AddSubmonoid.subset_closure ⟨2, by simp, rfl⟩
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · refine Or.inr ?_
      have e : -pairA1A1.coroot 1 = pairA1A1.coroot 0 := by
        funext k
        fin_cases k <;> simp [pairA1A1]
      exact e ▸ AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩
    · exact Or.inl (AddSubmonoid.subset_closure ⟨2, by simp, rfl⟩)
    · refine Or.inr ?_
      have e : -pairA1A1.coroot 3 = pairA1A1.coroot 2 := by
        funext k
        fin_cases k <;> simp [pairA1A1]
      exact e ▸ AddSubmonoid.subset_closure ⟨2, by simp, rfl⟩

/-- The declarations at `A₁ × A₁`: the two simple roots are orthogonal,
`RootPairing.Base.coxeterMatrix` gives `m = 2`, and in `RootPairing.Base.RootBraidGroup` the
generators `T_{e₀}`, `T_{e₁}` (`RootPairing.Base.braidGenerator`) commute.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.5.1, unnumbered, pdf p. 41.
Catalogue: qt-def-artin-braid-group-of-a-root-system. -/
theorem braidGenerator_commute_A1A1 :
    baseA1A1.coxeterMatrix ⟨0, by simp [baseA1A1]⟩ ⟨2, by simp [baseA1A1]⟩ = 2 ∧
    baseA1A1.braidGenerator ⟨0, by simp [baseA1A1]⟩ *
        baseA1A1.braidGenerator ⟨2, by simp [baseA1A1]⟩ =
      baseA1A1.braidGenerator ⟨2, by simp [baseA1A1]⟩ *
        baseA1A1.braidGenerator ⟨0, by simp [baseA1A1]⟩ := by
  have h : pairA1A1.pairingIn ℤ 0 2 = 0 := by
    apply FaithfulSMul.algebraMap_injective ℤ ℚ
    rw [algebraMap_pairingIn, map_zero, ← root_coroot_eq_pairing]
    simp [pairA1A1, dot_apply]
  have hm : baseA1A1.coxeterMatrix ⟨0, by simp [baseA1A1]⟩ ⟨2, by simp [baseA1A1]⟩ = 2 := by
    simp [RootPairing.Base.coxeterMatrix, RootPairing.coxeterWeightIn, h]
    decide
  have hm' : baseA1A1.coxeterMatrix ⟨2, by simp [baseA1A1]⟩ ⟨0, by simp [baseA1A1]⟩ = 2 := by
    rw [baseA1A1.coxeterMatrix.symmetric]
    exact hm
  refine ⟨hm, ?_⟩
  have h1 := PresentedGroup.one_of_mem
    (show baseA1A1.coxeterMatrix.artinRelation ⟨0, by simp [baseA1A1]⟩ ⟨2, by simp [baseA1A1]⟩ ∈
      Set.range (Function.uncurry baseA1A1.coxeterMatrix.artinRelation) from ⟨(_, _), rfl⟩)
  simp only [CoxeterMatrix.artinRelation, CoxeterSystem.braidWord, hm, hm',
    CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul, map_inv] at h1
  exact mul_inv_eq_one.1 h1

/-- Our reading of the source's assumption fails in Lean at `A₁ × A₁`: the root system is not irreducible (the line
`ℚ e₀` is stable under every reflection), so it is not the root system of a simple Lie algebra.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, unnumbered, pdf p. 36.
Catalogue: qt-def-artin-braid-group-of-a-root-system. -/
theorem not_isIrreducible_pairA1A1 : ¬ pairA1A1.IsIrreducible := by
  intro hirr
  have hinv : ∀ i, (ℚ ∙ pairA1A1.root 0) ∈
      Module.End.invtSubmodule (pairA1A1.reflection i) := by
    intro i
    rw [Module.End.mem_invtSubmodule, Submodule.span_singleton_le_iff_mem, Submodule.mem_comap,
      LinearEquiv.coe_coe, ← root_reflectionPerm, Submodule.mem_span_singleton]
    fin_cases i
    · exact ⟨-1, by funext k; fin_cases k <;> simp [pairA1A1]⟩
    · exact ⟨-1, by funext k; fin_cases k <;> simp [pairA1A1]⟩
    · exact ⟨1, by funext k; fin_cases k <;> simp [pairA1A1, Equiv.swap_apply_def]⟩
    · exact ⟨1, by funext k; fin_cases k <;> simp [pairA1A1, Equiv.swap_apply_def]⟩
  have hne : (ℚ ∙ pairA1A1.root 0) ≠ ⊥ := by
    rw [Ne, Submodule.span_singleton_eq_bot]
    exact pairA1A1.ne_zero 0
  have htop := hirr.eq_top_of_invtSubmodule_reflection _ hinv hne
  have h2 : pairA1A1.root 2 ∈ (ℚ ∙ pairA1A1.root 0) := htop ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h2
  have := congrFun hc 1
  simp [pairA1A1] at this

end ArtinPentagonWidening
