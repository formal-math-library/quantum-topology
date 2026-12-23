import Canon.Skein.Algebra.Threading.Image
import Canon.Skein.Algebra.Kauffman.Sanity
import Mathlib.Algebra.Group.Irreducible.Defs
import Canon.Skein.QuantumTrace.StateSum
import Canon.Skein.Module.Specialization

noncomputable section

open Set Kauffman
open scoped Manifold

namespace ThreadingImageSanity

section RootOfUnity

variable {N : ℕ} {ζ : ℂ} (hN : Odd N) (hζ : IsPrimitiveRoot ζ (2 * N))

/-- `2` is a unit of `D = ℤ[1/2, ζ]`.
Catalogue: qt-def-kauffman-bracket-skein-algebra-at-a-root-of-unity. -/
theorem isUnit_two_halfIntAdjoin : IsUnit (2 : IsPrimitiveRoot.halfIntAdjoin ζ) := by
  have h : (2 : ℂ)⁻¹ ∈ IsPrimitiveRoot.halfIntAdjoin ζ :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  refine isUnit_iff_exists_inv.mpr ⟨⟨2⁻¹, h⟩, Subtype.ext ?_⟩
  change ((2 : ℕ) : ℂ) * 2⁻¹ = 1
  norm_num

/-- The Kauffman variable of `K_N` is a primitive `2N`-th root of unity in `D`; in particular its
`N`-th power is `-1`.
Catalogue: qt-def-kauffman-bracket-skein-algebra-at-a-root-of-unity. -/
theorem halfIntAdjoinUnit_pow_eq_neg_one :
    ((hζ.halfIntAdjoinUnit hN : IsPrimitiveRoot.halfIntAdjoin ζ) : ℂ) ^ N = -1 := by
  have h2 : IsPrimitiveRoot (ζ ^ N) 2 := by
    have := hζ.pow_of_dvd hN.pos.ne' (dvd_mul_left N 2)
    rwa [Nat.mul_div_cancel _ hN.pos] at this
  exact h2.eq_neg_one_of_two_right

/-- `2` is invertible in the skein algebra `K_N(F)`.
Catalogue: qt-def-kauffman-bracket-skein-algebra-at-a-root-of-unity. -/
theorem isUnit_two_rootOfUnitySkeinAlgebra {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
    (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × Ioo (-1 : ℝ) 1)) :
    IsUnit (2 : rootOfUnitySkeinAlgebra hN hζ F o) := by
  have := (isUnit_two_halfIntAdjoin (ζ := ζ)).map
    (algebraMap (IsPrimitiveRoot.halfIntAdjoin ζ) (rootOfUnitySkeinAlgebra hN hζ F o))
  rwa [map_ofNat] at this

/-- Every element of the skein module `K_N(M)` is divisible by `2`.
Catalogue: qt-def-kauffman-bracket-skein-algebra-at-a-root-of-unity. -/
theorem exists_two_smul_rootOfUnitySkeinModule {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)]
    (o : ManifoldOrientation 𝓜 M) (x : rootOfUnitySkeinModule hN hζ M o) :
    ∃ y, (2 : IsPrimitiveRoot.halfIntAdjoin ζ) • y = x := by
  obtain ⟨u, hu⟩ := isUnit_two_halfIntAdjoin (ζ := ζ)
  refine ⟨((u⁻¹ : (IsPrimitiveRoot.halfIntAdjoin ζ)ˣ) : IsPrimitiveRoot.halfIntAdjoin ζ) • x, ?_⟩
  rw [smul_smul, ← hu, Units.mul_inv, one_smul]

/-- The framing relation of `K_N(M)` is taken at `A = ζ`: for a smooth oriented cube chart
`β ∈ SkeinCube.orientedCharts o` disjoint from `L`, `[L ∪ β(O)] = -(ζ² + ζ⁻²)[L]`, with `ζ` the
unit `hζ.halfIntAdjoinUnit hN` of `D`.
Catalogue: qt-def-kauffman-bracket-skein-algebra-at-a-root-of-unity. -/
theorem rootOfUnitySkeinModule_union_unknot {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)]
    (o : ManifoldOrientation 𝓜 M) {β : C(SkeinCube, M)} (hβ : β ∈ SkeinCube.orientedCharts o)
    {L L' : FramedLink M}
    (hL : Disjoint (range β) L.ribbon) (hL' : L'.ribbon = L.ribbon ∪ β '' unknotRibbon) :
    (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L') 1) :
      rootOfUnitySkeinModule hN hζ M o) =
      (-(((hζ.halfIntAdjoinUnit hN : IsPrimitiveRoot.halfIntAdjoin ζ)) ^ 2 +
        (((hζ.halfIntAdjoinUnit hN)⁻¹ : (IsPrimitiveRoot.halfIntAdjoin ζ)ˣ) :
          IsPrimitiveRoot.halfIntAdjoin ζ) ^ 2)) •
        Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.single_neg, sub_neg_eq_add]
  refine Submodule.subset_span ⟨_, Or.inr ⟨β, hβ, L, L', hL, hL', rfl⟩, ?_⟩
  simp only [Finsupp.mapRange_add', Finsupp.mapRange_single, map_one, map_add,
    LaurentPolynomial.eval₂_T, zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]

/-- `-1` is a primitive `2 · 1`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_neg_one_two_mul_one : IsPrimitiveRoot (-1 : ℂ) (2 * 1) :=
  IsPrimitiveRoot.neg_one 0 (by decide)

/-- Degenerate case `N = 1`, `ζ = -1` (`K_D(M)` at `A = -1`): `[L ∪ β(O)] = -2[L]`.
Catalogue: qt-def-kauffman-bracket-skein-algebra-at-a-root-of-unity. -/
theorem rootOfUnitySkeinModule_one_union_unknot {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)]
    (o : ManifoldOrientation 𝓜 M) {β : C(SkeinCube, M)} (hβ : β ∈ SkeinCube.orientedCharts o)
    {L L' : FramedLink M}
    (hL : Disjoint (range β) L.ribbon) (hL' : L'.ribbon = L.ribbon ∪ β '' unknotRibbon) :
    (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L') 1) :
      rootOfUnitySkeinModule odd_one isPrimitiveRoot_neg_one_two_mul_one M o) =
      (-2 : IsPrimitiveRoot.halfIntAdjoin (-1 : ℂ)) •
        Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1) := by
  rw [rootOfUnitySkeinModule_union_unknot odd_one isPrimitiveRoot_neg_one_two_mul_one M o hβ hL
    hL']
  congr 1
  refine Subtype.ext ?_
  change -((-1 : ℂ) ^ 2 + ((-1 : ℂ) ^ (2 * 1 - 1)) ^ 2) = -2
  norm_num

/-- The framing relation of the skein algebra `K_N(F)` is taken at `A = ζ`: for a smooth oriented
cube chart `β ∈ SkeinCube.orientedCharts o` disjoint from `L`, `[L ∪ β(O)] = -(ζ² + ζ⁻²)[L]`,
with `ζ` the unit `hζ.halfIntAdjoinUnit hN` of `D`.
Catalogue: qt-def-kauffman-bracket-skein-algebra-at-a-root-of-unity. -/
theorem rootOfUnitySkeinAlgebra_of_union_unknot {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
    (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × Ioo (-1 : ℝ) 1))
    {β : C(SkeinCube, F × Ioo (-1 : ℝ) 1)}
    (hβ : β ∈ SkeinCube.orientedCharts o) (L L' : FramedLink (F × Ioo (-1 : ℝ) 1))
    (hd : Disjoint (range β) L.ribbon) (hL' : L'.ribbon = L.ribbon ∪ β '' unknotRibbon) :
    (SkeinAlgebra.of F o _ (hζ.halfIntAdjoinUnit hN) L' : rootOfUnitySkeinAlgebra hN hζ F o) =
      -(((hζ.halfIntAdjoinUnit hN : IsPrimitiveRoot.halfIntAdjoin ζ)) ^ 2 +
        (((hζ.halfIntAdjoinUnit hN)⁻¹ : (IsPrimitiveRoot.halfIntAdjoin ζ)ˣ) :
          IsPrimitiveRoot.halfIntAdjoin ζ) ^ 2) •
        SkeinAlgebra.of F o _ (hζ.halfIntAdjoinUnit hN) L :=
  skeinAlgebra_of_union_unknot F o _ _ hβ L L' hd hL'

end RootOfUnity

section Threading

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)
  (R : Type*) [CommRing R] (A : Rˣ)

omit [SecondCountableTopology M] in
/-- A framed link with no component is isotopic to the empty link. -/
theorem mk_eq_empty_of_isEmpty (L : FramedLink M) (hL : IsEmpty L.ι) :
    (Quot.mk _ L : FramedLinkClass M) = Quot.mk _ (FramedLink.empty M) := by
  refine Quot.sound ⟨ContinuousMap.id M,
    ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl M, rfl⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨y, ⟨k, -⟩, -⟩
    exact hL.elim k
  · rintro ⟨k, -⟩
    exact k.elim

omit [SecondCountableTopology M] in
/-- The cable of `L` with no copy of any component is isotopic to the empty link. -/
theorem mk_cable_eq_empty (L : FramedLink M) (f : L.ι → ℕ) (hf : ∀ k, f k = 0) :
    (Quot.mk _ (L.cable f) : FramedLinkClass M) = Quot.mk _ (FramedLink.empty M) :=
  mk_eq_empty_of_isEmpty M _ ⟨fun (a : Σ k, Fin (f k)) => Fin.elim0 (Fin.cast (hf a.1) a.2)⟩

end Threading

section Indivisible

/-- The cone `ℤ_{≥0}² ⊆ ℤ²` of pairs with non-negative coordinates. -/
def quadrant : AddSubmonoid (ℤ × ℤ) where
  carrier := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
  add_mem' ha hb := ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2 hb.2⟩
  zero_mem' := ⟨le_rfl, le_rfl⟩

/-- Membership in the quadrant. -/
theorem mem_quadrant {p : ℤ × ℤ} : p ∈ quadrant ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := Iff.rfl

/-- `(1,0)` is indivisible in `ℤ_{≥0}²`, although `(1,0) = (2,0) + (-1,0)` in `ℤ²`.
Catalogue: qt-def-indivisible-element-of-a-cone. -/
theorem isIndivisible_quadrant_one_zero : quadrant.IsIndivisible ((1, 0) : ℤ × ℤ) := by
  refine ⟨mem_quadrant.2 ⟨zero_le_one, le_rfl⟩, by simp only [ne_eq, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero, one_ne_zero, false_and, not_false_eq_true], ?_⟩
  rintro ⟨s₁, s₂⟩ hs ⟨t₁, t₂⟩ ht hst
  simp only [mem_quadrant] at hs ht
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hst
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  omega

/-- `(1,1) = (1,0) + (0,1)` is not indivisible in `ℤ_{≥0}²`.
Catalogue: qt-def-indivisible-element-of-a-cone. -/
theorem not_isIndivisible_quadrant_one_one : ¬ quadrant.IsIndivisible ((1, 1) : ℤ × ℤ) := by
  rintro ⟨-, -, h⟩
  rcases h (1, 0) (mem_quadrant.2 ⟨zero_le_one, le_rfl⟩) (0, 1)
    (mem_quadrant.2 ⟨le_rfl, zero_le_one⟩) (by ext <;> simp) with h | h <;>
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, one_ne_zero, false_and, and_false] at h

/-- `0` is not indivisible, in any cone.
Catalogue: qt-def-indivisible-element-of-a-cone. -/
theorem not_isIndivisible_zero {M : Type*} [AddMonoid M] (P : AddSubmonoid M) :
    ¬ P.IsIndivisible 0 :=
  fun h => h.2.1 rfl

/-- The indivisible elements of the cone `ℕ` are exactly `{1}`.
Catalogue: qt-def-indivisible-element-of-a-cone. -/
theorem isIndivisible_top_nat_iff (p : ℕ) : (⊤ : AddSubmonoid ℕ).IsIndivisible p ↔ p = 1 := by
  constructor
  · rintro ⟨-, hp, h⟩
    by_contra hne
    rcases h 1 (AddSubmonoid.mem_top _) (p - 1) (AddSubmonoid.mem_top _) (by omega) with h | h <;>
      omega
  · rintro rfl
    exact ⟨AddSubmonoid.mem_top _, one_ne_zero, fun s _ t _ h => by omega⟩

/-- In a salient cone (`a + b = 0` forces `a = 0` on `P`, i.e. `P ∩ (-P) = 0`), `p` is
indivisible exactly when `p ∈ P` and `⟨p, hp⟩` is `AddIrreducible` in `↥P`.
Catalogue: qt-def-indivisible-element-of-a-cone. -/
theorem isIndivisible_iff_addIrreducible {M : Type*} [AddMonoid M] (P : AddSubmonoid M)
    (hP : ∀ a ∈ P, ∀ b ∈ P, a + b = 0 → a = 0) (p : M) :
    P.IsIndivisible p ↔ ∃ hp : p ∈ P, AddIrreducible (⟨p, hp⟩ : P) := by
  have hunit (y : P) : IsAddUnit y ↔ (y : M) = 0 := by
    refine ⟨fun hy => ?_, fun hy => (Subtype.ext hy : y = 0) ▸ isAddUnit_zero⟩
    obtain ⟨b, hb, -⟩ := isAddUnit_iff_exists.1 hy
    exact hP _ y.2 _ b.2 (congrArg Subtype.val hb)
  refine ⟨fun ⟨hp, hp0, h⟩ => ⟨hp, ⟨fun hu => hp0 ((hunit _).1 hu), fun a b hab => ?_⟩⟩,
    fun ⟨hp, hirr⟩ => ⟨hp, fun hp0 => hirr.not_isAddUnit ((hunit _).2 hp0),
      fun s hs t ht hst => ?_⟩⟩
  · exact (h _ a.2 _ b.2 (congrArg Subtype.val hab).symm).imp (hunit a).2 (hunit b).2
  · exact (hirr.isAddUnit_or_isAddUnit (Subtype.ext hst.symm :
      (⟨p, hp⟩ : P) = ⟨s, hs⟩ + ⟨t, ht⟩)).imp (hunit _).1 (hunit _).1

end Indivisible

end ThreadingImageSanity

namespace ThreadingImageSanity

section Alias

open scoped LaurentPolynomial TensorProduct
open LinearMap.BilinForm

variable (R : Type*) [CommRing R]

/-- Agreement of `LaurentPolynomial.specialization` with the specialisation of the sources:
`V_ξ` is the base change `ℂ[t^{±1}]/(t - ξ) ⊗ V`, and on it every Laurent polynomial `p` acts by
multiplication by its evaluation `p(ξ)`, i.e. `A = ξ` is set in the relations (Abdiel–Frohman's
`K_R(M) = K(M) ⊗_{ℤ[A^{±1}]} R` with `p` acting through `p(ζ)`, here over `R = ℂ`).
Catalogue: qt-def-specialization-of-the-skein-module. -/
theorem specialization_agreement (V : Type*) [AddCommGroup V] [Module ℂ[T;T⁻¹] V] (ξ : ℂˣ) :
    Nonempty (LaurentPolynomial.specialization V ξ ≃ₗ[ℂ[T;T⁻¹]]
      (ℂ[T;T⁻¹] ⧸ Ideal.span {LaurentPolynomial.T 1 - LaurentPolynomial.C (ξ : ℂ)}) ⊗[ℂ[T;T⁻¹]]
        V) ∧
    ∀ (p : ℂ[T;T⁻¹]) (x : LaurentPolynomial.specialization V ξ),
      p • x = LaurentPolynomial.C (LaurentPolynomial.eval₂ (RingHom.id ℂ) ξ p) • x := by
  refine ⟨⟨QuotSMulTop.equivQuotTensor _ V⟩, ?_⟩
  have h1 (x : LaurentPolynomial.specialization V ξ) :
      (LaurentPolynomial.T 1 : ℂ[T;T⁻¹]) • x = LaurentPolynomial.C (ξ : ℂ) • x := by
    rw [← sub_eq_zero, ← sub_smul]
    exact Module.mem_annihilator.1 (QuotSMulTop.mem_annihilator ..) x
  have hinv (x : LaurentPolynomial.specialization V ξ) :
      (LaurentPolynomial.T (-1) : ℂ[T;T⁻¹]) • x =
        LaurentPolynomial.C ((ξ⁻¹ : ℂˣ) : ℂ) • x := by
    calc (LaurentPolynomial.T (-1) : ℂ[T;T⁻¹]) • x
        = (LaurentPolynomial.C ((ξ⁻¹ : ℂˣ) : ℂ) * LaurentPolynomial.C (ξ : ℂ)) •
            (LaurentPolynomial.T (-1) : ℂ[T;T⁻¹]) • x := by
          rw [← map_mul, Units.inv_mul, map_one, one_smul]
      _ = LaurentPolynomial.C ((ξ⁻¹ : ℂˣ) : ℂ) • (LaurentPolynomial.T 1 : ℂ[T;T⁻¹]) •
            (LaurentPolynomial.T (-1) : ℂ[T;T⁻¹]) • x := by
          rw [mul_smul, h1]
      _ = LaurentPolynomial.C ((ξ⁻¹ : ℂˣ) : ℂ) • x := by
          rw [smul_smul (LaurentPolynomial.T 1), ← LaurentPolynomial.T_add, add_neg_cancel,
            LaurentPolynomial.T_zero, one_smul]
  have hT (n : ℤ) (x : LaurentPolynomial.specialization V ξ) :
      (LaurentPolynomial.T n : ℂ[T;T⁻¹]) • x = LaurentPolynomial.C ((ξ ^ n : ℂˣ) : ℂ) • x := by
    induction n using Int.induction_on with
    | zero => simp [LaurentPolynomial.T_zero]
    | succ n ih =>
      rw [LaurentPolynomial.T_add, mul_comm, mul_smul, ih, h1, smul_smul, ← map_mul,
        zpow_add_one, Units.val_mul, mul_comm (ξ : ℂ)]
    | pred n ih =>
      rw [LaurentPolynomial.T_sub, mul_comm, mul_smul, ih, hinv, smul_smul, ← map_mul,
        zpow_sub_one, Units.val_mul, mul_comm ((ξ⁻¹ : ℂˣ) : ℂ)]
  intro p x
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, hp, hq, map_add, map_add, add_smul]
  | C_mul_T n a =>
    rw [mul_smul, hT, LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply, map_mul, mul_smul]

end Alias

end ThreadingImageSanity
