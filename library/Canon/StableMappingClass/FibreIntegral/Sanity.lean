import Canon.StableMappingClass.FibreIntegral
import Canon.Lemmas.StableMappingClass.FibreIntegral.Basic
import Canon.Lemmas.StableMappingClass.FibreIntegral.BaseLinearity
import Canon.Lemmas.StableMappingClass.FibreIntegral.Existence
import Canon.Lemmas.StableMappingClass.FibreIntegral.FundamentalClass
import Canon.Lemmas.StableMappingClass.GroupHomology.SurfaceGroup
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Tests for integration along the fibres

The chains of the fibre are Mathlib's chains of `E` with coefficients in the group ring of `G`,
so the boundary squares to zero. The torus is the fibre of a transfer written down over the
integers: it freely generates the second homology, the product of the class of the base with the
area class integrates to the class of the base. The integral exists and is unique for a transfer
from a fundamental class, in degree zero it is the value on the fibre, it is linear, classes of
the base integrate to zero, it obeys the projection formula, two fundamental classes differ by a
unit, and under the hypotheses on the fibre it depends only on the class of the chain the transfer
starts from. The zero transfer, chains that are not cycles and families that are no transfers are
refused.
-/

namespace StableMappingClass.FibreIntegralSanity

open groupCohomology CategoryTheory

universe u

variable {k G E : Type u} [CommRing k] [Group G] [Group E] (p : E →* G)

/-- The chains of the fibre as chains of `E` with coefficients in the group ring of `G`, the
element `γ` standing at `γ⁻¹`. -/
noncomputable def toMathlib (n : ℕ) :
    FibreChain k G E n →ₗ[k] (Fin n → E) →₀ MonoidAlgebra k G :=
  Finsupp.lsum k fun b => LinearMap.toSpanSingleton k _
    (Finsupp.single b.2 (MonoidAlgebra.single b.1⁻¹ 1))

omit [Group E] in
theorem toMathlib_single {n : ℕ} (γ : G) (x : Fin n → E) (r : k) :
    toMathlib n (Finsupp.single (γ, x) r) =
      Finsupp.single x (MonoidAlgebra.single γ⁻¹ r) := by
  simp [toMathlib, LinearMap.toSpanSingleton_apply]

omit [Group E] in
theorem toMathlib_injective (n : ℕ) :
    Function.Injective (toMathlib (k := k) (G := G) (E := E) n) := by
  refine Function.LeftInverse.injective (g := Finsupp.lsum k fun x =>
    (Finsupp.lmapDomain k k fun γ : G => (γ⁻¹, x)).comp
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun c => ?_
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r => obtain ⟨γ, x⟩ := b; simp [toMathlib_single]

/-- The boundary is that of the inhomogeneous chains of `E` in the group ring of `G`. -/
theorem toMathlib_fibreBoundary {n : ℕ} (c : FibreChain k G E (n + 1)) :
    toMathlib n (fibreBoundary p n c) =
      groupHomology.inhomogeneousChains.d (Rep.res p (Rep.leftRegular k G)) n
        (toMathlib (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r =>
    obtain ⟨γ, x⟩ := b
    rw [fibreBoundary_single, map_add, map_sum, toMathlib_single, toMathlib_single]
    refine Eq.trans ?_ (groupHomology.inhomogeneousChains.d_single (A := Rep.res p
      (Rep.leftRegular k G)) n x _).symm
    congr 1
    · congr 1
      simp [mul_inv_rev]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, toMathlib_single]

/-- The boundary squares to zero. -/
theorem fibreBoundary_fibreBoundary {n : ℕ} (c : FibreChain k G E (n + 2)) :
    fibreBoundary p n (fibreBoundary p (n + 1) c) = 0 := by
  apply toMathlib_injective
  rw [map_zero, toMathlib_fibreBoundary, toMathlib_fibreBoundary]
  exact ConcreteCategory.congr_hom
    (groupHomology.inhomogeneousChains.d_comp_d (Rep.res p (Rep.leftRegular k G)) (n := n)) _

/-- Translations commute with the boundary. -/
theorem fibreBoundary_translate {n : ℕ} (h : G) (c : FibreChain k G E (n + 1)) :
    fibreBoundary p n (translate h c) = translate h (fibreBoundary p n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r =>
    obtain ⟨γ, x⟩ := b
    simp [translate, fibreBoundary_single, mul_assoc, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_add, -Finsupp.single_mul]

/-- In degree zero the value along a transfer is the value on the fibre. -/
theorem transfer_integral_zero_eq_value
    {T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)}
    {a : groupCohomology (Rep.trivial k E k) 2} {b : groupCohomology (Rep.trivial k G k) 0}
    (h : IsTransferIntegral p T (n := 0) a b) :
    ∃ w, π (Rep.trivial k G k) 0 w = b ∧
      ∀ g, IsFibreValue p a (T 0 g) (iCocycles (Rep.trivial k G k) 0 w g) := by
  obtain ⟨hT, f, w, hf, hw, he⟩ := h
  exact ⟨w, hw, fun g => ⟨hT.1 g, f, hf, (he g).symm⟩⟩

/-- In degree zero the integral is the value on the fibre. -/
theorem integral_zero_eq_value {T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)}
    {a : groupCohomology (Rep.trivial k E k) 2} {b : groupCohomology (Rep.trivial k G k) 0}
    (h : IsFibreIntegral p T (n := 0) a b) :
    ∃ w, π (Rep.trivial k G k) 0 w = b ∧
      ∀ g, IsFibreValue p a (T 0 g) (iCocycles (Rep.trivial k G k) 0 w g) :=
  transfer_integral_zero_eq_value p h.2.2

/-- For a transfer from a fundamental class every class has exactly one integral. -/
theorem existsUnique_integral {T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)} {m n : ℕ}
    {a₀ : groupCohomology (Rep.trivial k E k) (m + 2)} {b₀ : groupCohomology (Rep.trivial k G k) m}
    (h : IsFibreIntegral p T a₀ b₀) (a : groupCohomology (Rep.trivial k E k) (n + 2)) :
    ∃! b, IsFibreIntegral p T a b := by
  obtain ⟨hgen, hfree, hT⟩ := h
  obtain ⟨b, hb⟩ := hT.1.exists_isTransferIntegral a
  exact ⟨b, ⟨hgen, hfree, hb⟩, fun b' hb' => hb'.2.2.unique hb⟩

/-- A class has exactly one value on a cycle. -/
theorem existsUnique_value {z : FibreChain k G E 2} (hz : fibreBoundary p 1 z = 0)
    (e : groupCohomology (Rep.trivial k E k) 2) : ∃! r, IsFibreValue p e z r := by
  induction e using groupCohomology_induction_on with
  | h f => exact ⟨_, ⟨hz, f, rfl, rfl⟩, fun r hr => hr.unique ⟨hz, f, rfl, rfl⟩⟩

/-- The zero transfer starts at no fundamental class, so it integrates nothing. -/
theorem zero_transfer_not_integral [Nontrivial k] {n : ℕ}
    (a : groupCohomology (Rep.trivial k E k) (n + 2)) (b : groupCohomology (Rep.trivial k G k) n) :
    ¬ IsFibreIntegral p (fun _ _ => 0) a b :=
  fun h => one_ne_zero (h.2.1 1 0 (by simp))

/-- Two fundamental classes are homologous up to a unit of the coefficients. -/
theorem fundamentalClass_unique {T T' : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)} {n : ℕ}
    {a a' : groupCohomology (Rep.trivial k E k) (n + 2)}
    {b b' : groupCohomology (Rep.trivial k G k) n}
    (h : IsFibreIntegral p T a b) (h' : IsFibreIntegral p T' a' b') :
    ∃ c : k, IsUnit c ∧ ∃ d, fibreBoundary p 2 d = T' 0 ![] - c • T 0 ![] := by
  obtain ⟨c, d, hd⟩ := h.1 _ (h'.2.2.1.1 ![])
  obtain ⟨c', d', hd'⟩ := h'.1 _ (h.2.2.1.1 ![])
  refine ⟨c, IsUnit.of_mul_eq_one c' ?_, d, hd⟩
  refine (mul_comm c c').trans (sub_eq_zero.1 (h.2.1 (1 - c' * c) (d' + c' • d) ?_)).symm
  rw [map_add, map_smul, hd, hd', smul_sub, smul_smul, sub_smul, one_smul]
  abel

/-- Transfers joined by a homotopy `h` have the same integrals. -/
theorem integral_homotopy_invariant {T T' : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)}
    (h : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 3))
    (h0 : ∀ g, T' 0 g = T 0 g + fibreBoundary p 2 (h 0 g))
    (hs : ∀ (n : ℕ) (g : Fin (n + 1) → G), T' (n + 1) g = T (n + 1) g +
      fibreBoundary p (n + 3) (h (n + 1) g) + (translate (g 0) (h n fun i => g i.succ) +
        ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) • h n (Fin.contractNth j (· * ·) g)))
    {n : ℕ} {a : groupCohomology (Rep.trivial k E k) (n + 2)}
    {b b' : groupCohomology (Rep.trivial k G k) n}
    (hb : IsFibreIntegral p T a b) (hb' : IsFibreIntegral p T' a b') : b = b' := by
  obtain ⟨-, -, hT, f, w, hf, rfl, hw⟩ := hb
  replace hb' := hb'.2.2
  have hT' : IsTransfer p T' := hb'.1
  -- a cocycle for the second transfer built from the one chosen for the first
  have hd : inhomogeneousCochains.d (Rep.trivial k G k) n
      (fun g => chainEval (iCocycles (Rep.trivial k E k) (n + 2) f) (T' n g)) = 0 := by
    funext g
    rw [hT'.d_eval, TrivialCup.d_iCocycles]
    exact chainEval_zero _
  obtain rfl : π (Rep.trivial k G k) n (cocyclesMk _ hd) = b' :=
    IsTransferIntegral.unique ⟨hT', f, _, hf, rfl, fun g => by rw [iCocycles_mk]⟩ hb'
  apply eq_of_sub_eq_zero
  rw [← map_sub, TrivialCup.π_eq_zero_iff]
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero]
    refine (sub_eq_zero.2 ?_).symm
    apply (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
    funext g
    rw [hw, iCocycles_mk, h0, map_add, chainEval_fibreBoundary, TrivialCup.d_iCocycles,
      chainEval_zero, add_zero]
  | succ n =>
    rw [CochainComplex.prev_nat_succ]
    refine ⟨fun g => -chainEval (iCocycles (Rep.trivial k E k) (n + 1 + 2) f) (h n g), ?_⟩
    apply (ModuleCat.mono_iff_injective (iCocycles _ (n + 1))).1 inferInstance
    refine (ConcreteCategory.congr_hom ((inhomogeneousCochains _).toCycles_i n (n + 1)) _).trans ?_
    rw [inhomogeneousCochains.d_def, map_sub, iCocycles_mk]
    funext g
    rw [Pi.sub_apply, hw, hs, map_add, map_add, map_add, chainEval_fibreBoundary,
      TrivialCup.d_iCocycles, chainEval_zero, map_sum, chainEval_translate]
    refine (inhomogeneousCochains.d_hom_apply _ _ _ g).trans ?_
    simp [map_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
    abel

/-- The value on a boundary is zero. -/
theorem value_boundary (e : groupCohomology (Rep.trivial k E k) 2) (c : FibreChain k G E 3) :
    IsFibreValue p e (fibreBoundary p 2 c) 0 := by
  induction e using groupCohomology_induction_on with
  | h f =>
    refine ⟨fibreBoundary_fibreBoundary p c, f, rfl, ?_⟩
    rw [chainEval_fibreBoundary, TrivialCup.d_iCocycles]
    exact chainEval_zero _

/-- The value is additive in the class and in the cycle. -/
theorem value_add {e e' : groupCohomology (Rep.trivial k E k) 2} {z z' : FibreChain k G E 2}
    {r r' s : k} (h : IsFibreValue p e z r) (h' : IsFibreValue p e' z r')
    (h'' : IsFibreValue p e z' s) :
    IsFibreValue p (e + e') z (r + r') ∧ IsFibreValue p e (z + z') (r + s) := by
  obtain ⟨hz, f, hf, hr⟩ := h
  obtain ⟨-, f', hf', hr'⟩ := h'
  obtain ⟨hz', f'', hf'', hs⟩ := h''
  refine ⟨⟨hz, f + f', by rw [map_add, hf, hf'], ?_⟩,
    ⟨by rw [map_add, hz, hz', add_zero], f, hf, ?_⟩⟩
  · rw [map_add, ← hr, ← hr']
    exact chainEval_add _ _ _
  · rw [map_add, hr]
    congr 1
    exact (IsFibreValue.unique ⟨hz', f, hf, rfl⟩ ⟨hz', f'', hf'', hs⟩)

/-- The integral is linear. -/
theorem integral_linear {T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)} {n : ℕ}
    {a a' : groupCohomology (Rep.trivial k E k) (n + 2)}
    {b b' : groupCohomology (Rep.trivial k G k) n}
    (h : IsFibreIntegral p T a b) (h' : IsFibreIntegral p T a' b') :
    IsFibreIntegral p T (a + a') (b + b') := by
  obtain ⟨hgen, hfree, hT, f, w, hf, hw, he⟩ := h
  obtain ⟨-, -, -, f', w', hf', hw', he'⟩ := h'
  refine ⟨hgen, hfree, hT, f + f', w + w', by rw [map_add, hf, hf'],
    by rw [map_add, hw, hw'], fun g => ?_⟩
  rw [map_add, map_add, Pi.add_apply, he, he']
  exact (chainEval_add _ _ _).symm

/-- A unit multiple of a transfer from a fundamental class is one, and the integrals are
multiplied by the unit. -/
theorem integral_smul_transfer {T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)} {n : ℕ}
    {a : groupCohomology (Rep.trivial k E k) (n + 2)} {b : groupCohomology (Rep.trivial k G k) n}
    (h : IsFibreIntegral p T a b) (c : kˣ) :
    IsFibreIntegral p (fun n g => (c : k) • T n g) a ((c : k) • b) := by
  obtain ⟨hgen, hfree, hT, f, w, hf, hw, he⟩ := h
  refine ⟨fun z hz => ?_, fun r d hd => ?_, ⟨fun g => by rw [map_smul, hT.1, smul_zero],
    fun m g => ?_⟩, f, (c : k) • w, hf, by rw [map_smul, hw], fun g => ?_⟩
  · obtain ⟨r, d, hd⟩ := hgen z hz
    refine ⟨r * (↑c⁻¹ : k), d, hd.trans ?_⟩
    rw [smul_smul, mul_assoc, Units.inv_mul, mul_one]
  · rw [smul_smul] at hd
    exact (Units.mul_left_eq_zero c).1 (hfree _ d hd)
  · rw [map_smul, hT.2, smul_add, map_smul, Finset.smul_sum]
    simp only [smul_comm (c : k)]
  · rw [map_smul, map_smul, Pi.smul_apply, he]

/-- A multiple by a non-unit starts at no fundamental class. -/
theorem not_integral_smul_transfer {T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)} {n : ℕ}
    {a a' : groupCohomology (Rep.trivial k E k) (n + 2)}
    {b b' : groupCohomology (Rep.trivial k G k) n}
    (h : IsFibreIntegral p T a b) {c : k} (hc : ¬ IsUnit c) :
    ¬ IsFibreIntegral p (fun n g => c • T n g) a' b' := fun h' => by
  obtain ⟨r, d, hd⟩ := h'.1 _ (h.2.2.1.1 ![])
  refine hc (IsUnit.of_mul_eq_one r ?_)
  refine (mul_comm c r).trans (sub_eq_zero.1 (h.2.1 (1 - r * c) d ?_)).symm
  rw [hd, sub_smul, one_smul, smul_smul]

/-- The classes of the base integrate to zero. -/
theorem integral_pullback_eq_zero {T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)} {n : ℕ}
    {v : groupCohomology (Rep.trivial k G k) (n + 2)} {b : groupCohomology (Rep.trivial k G k) n}
    (h : IsFibreIntegral p T (groupCohomology.map (A := Rep.trivial k G k)
      (B := Rep.trivial k E k) p (𝟙 _) (n + 2) v) b) : b = 0 := by
  obtain ⟨-, -, hT, f, w, hf, rfl, hw⟩ := h
  exact hT.π_eval_eq_zero_of_map v hf hw

/-- The projection formula: the integral of `p^* v ∪ a` is `v ∪` the integral of `a`. -/
theorem integral_projection_formula {T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)}
    {n j : ℕ} (v : groupCohomology (Rep.trivial k G k) n)
    {a : groupCohomology (Rep.trivial k E k) (j + 2)} {b : groupCohomology (Rep.trivial k G k) j}
    {b' : groupCohomology (Rep.trivial k G k) (n + j)} (h : IsFibreIntegral p T a b)
    (h' : IsFibreIntegral p T (n := n + j) (trivialCup n (j + 2)
      (groupCohomology.map (A := Rep.trivial k G k) (B := Rep.trivial k E k) p (𝟙 _) n v) a) b') :
    b' = trivialCup n j v b := by
  obtain ⟨-, -, hT, f, w, rfl, rfl, hw⟩ := h
  obtain ⟨-, -, -, f', w', hf', rfl, hw'⟩ := h'
  exact hT.π_eval_trivialCup v hw hf' hw'

/-- For a surjection whose kernel has no homology above degree two, transfers that start at
homologous cycles give one integral. -/
theorem integral_eq_of_homologous_start (hp : Function.Surjective p)
    (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k p.ker k) i))
    {T T' : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)} {n : ℕ}
    {a : groupCohomology (Rep.trivial k E k) (n + 2)} {b b' : groupCohomology (Rep.trivial k G k) n}
    (h : IsFibreIntegral p T a b) (h' : IsFibreIntegral p T' a b')
    (h₀ : ∃ c, fibreBoundary p 2 c = T 0 ![] - T' 0 ![]) : b = b' :=
  h.2.2.eq_of_boundary hp hvan h'.2.2 h₀

/-- One square over a point: the pair of the generator of `ℤ` with itself. -/
noncomputable def stepSquare : FibreChain ℚ PUnit (Multiplicative ℤ) 2 :=
  Finsupp.single (1, fun _ => Multiplicative.ofAdd 1) 1

/-- Nothing that starts at this square is a transfer: the square of the exponent is `-2` on its
boundary, though over the trivial group it is its own translate. -/
theorem stepSquare_not_start
    (T : ∀ n : ℕ, (Fin n → PUnit) → FibreChain ℚ PUnit (Multiplicative ℤ) (n + 2))
    (hstart : T 0 ![] = stepSquare) : ¬ IsTransfer (1 : Multiplicative ℤ →* PUnit) T := by
  rintro ⟨hcycle, -⟩
  have h := congrArg (chainEval fun x : Fin 1 → Multiplicative ℤ => ((x 0).toAdd : ℚ) ^ 2)
    (hcycle ![])
  rw [hstart, stepSquare, fibreBoundary_single, Fin.sum_univ_two] at h
  simp [chainEval_single, Fin.contractNth] at h
  norm_num at h

/-- The value does not depend on where in the base a cycle lies. -/
theorem value_translate_iff {e : groupCohomology (Rep.trivial k E k) 2} {z : FibreChain k G E 2}
    {r : k} (g : G) : IsFibreValue p e (translate g z) r ↔ IsFibreValue p e z r := by
  have hback : translate g⁻¹ (translate g z) = z := by
    simp [translate, ← Finsupp.mapDomain_comp, Function.comp_def]
    exact Finsupp.mapDomain_id
  have fwd : ∀ (g : G) (z : FibreChain k G E 2), IsFibreValue p e z r →
      IsFibreValue p e (translate g z) r := fun g z ⟨hz, f, hf, hr⟩ =>
    ⟨by rw [fibreBoundary_translate, hz, map_zero], f, hf, (chainEval_translate _ g z).trans hr⟩
  exact ⟨fun h => hback ▸ fwd g⁻¹ _ h, fwd g z⟩

/-- A fundamental class of the fibre which the base keeps up to boundaries gives every class
exactly one integral, if `p` is onto and the fibre has no homology above degree two. -/
theorem existsUnique_integral_of_fundamentalClass (hp : Function.Surjective p)
    (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k p.ker k) i))
    {z : FibreChain k G E 2} (hz : fibreBoundary p 1 z = 0)
    (hfix : ∀ g : G, ∃ d, fibreBoundary p 2 d = translate g z - z)
    (hgen : ∀ y : FibreChain k G E 2, fibreBoundary p 1 y = 0 →
      ∃ (c : k) (d : FibreChain k G E 3), fibreBoundary p 2 d = y - c • z)
    (hfree : ∀ (c : k) (d : FibreChain k G E 3), fibreBoundary p 2 d = c • z → c = 0)
    {n : ℕ} (a : groupCohomology (Rep.trivial k E k) (n + 2)) :
    ∃! b, ∃ T, T 0 ![] = z ∧ IsFibreIntegral p T a b := by
  obtain ⟨T, hT, rfl⟩ := exists_isTransfer hp hvan hz hfix
  obtain ⟨b, hb⟩ := hT.exists_isTransferIntegral a
  exact ⟨b, ⟨T, rfl, hgen, hfree, hb⟩, fun b' ⟨T', h0, hb'⟩ =>
    integral_eq_of_homologous_start p hp hvan hb' ⟨hgen, hfree, hb⟩ ⟨0, by simp [h0]⟩⟩

section Torus

/-- The line `ℤ` times the torus `ℤ²`, written multiplicatively. -/
abbrev Product : Type := Multiplicative (ℤ × ℤ × ℤ)

/-- The element of coordinates `(i, x, y)`. -/
abbrev el (i x y : ℤ) : Product := Multiplicative.ofAdd (i, x, y)

/-- The projection to the line. -/
def proj : Product →* Multiplicative ℤ where
  toFun e := Multiplicative.ofAdd e.toAdd.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The torus in the fibre over the identity. -/
noncomputable def torus : FibreChain ℚ (Multiplicative ℤ) Product 2 :=
  Finsupp.single (1, ![el 0 1 0, el 0 0 1]) 1 - Finsupp.single (1, ![el 0 0 1, el 0 1 0]) 1

/-- The prism over the torus along the generator of the line. -/
noncomputable def prism : FibreChain ℚ (Multiplicative ℤ) Product 3 :=
  Finsupp.single (1, ![el 1 0 0, el 0 1 0, el 0 0 1]) 1 -
      Finsupp.single (1, ![el 0 1 0, el 1 0 0, el 0 0 1]) 1 +
      Finsupp.single (1, ![el 0 1 0, el 0 0 1, el 1 0 0]) 1 -
    (Finsupp.single (1, ![el 1 0 0, el 0 0 1, el 0 1 0]) 1 -
      Finsupp.single (1, ![el 0 0 1, el 1 0 0, el 0 1 0]) 1 +
      Finsupp.single (1, ![el 0 0 1, el 0 1 0, el 1 0 0]) 1)

theorem torus_cycle : fibreBoundary proj 1 torus = 0 := by
  have e : ∀ a b : Product,
      fibreBoundary proj 1 (Finsupp.single (1, ![a, b]) (1 : ℚ)) =
        Finsupp.single (proj a, ![b]) 1 - Finsupp.single (1, ![a * b]) 1 +
          Finsupp.single (1, ![a]) 1 := by
    intro a b
    rw [fibreBoundary_single, Fin.sum_univ_two]
    have h1 : (fun i : Fin 1 => ![a, b] i.succ) = ![b] := by funext i; fin_cases i; rfl
    have h2 : Fin.contractNth 0 (· * ·) ![a, b] = ![a * b] := by funext i; fin_cases i; rfl
    have h3 : Fin.contractNth 1 (· * ·) ![a, b] = ![a] := by funext i; fin_cases i; rfl
    rw [h1, h2, h3]
    simp
    abel
  have hp : proj (el 0 1 0) = 1 ∧ proj (el 0 0 1) = 1 := ⟨rfl, rfl⟩
  rw [torus, map_sub, e, e, hp.1, hp.2, mul_comm (el 0 0 1)]
  abel

theorem prism_boundary :
    fibreBoundary proj 2 prism = translate (Multiplicative.ofAdd 1) torus - torus := by
  have e : ∀ a b c : Product,
      fibreBoundary proj 2 (Finsupp.single (1, ![a, b, c]) (1 : ℚ)) =
        Finsupp.single (proj a, ![b, c]) 1 - Finsupp.single (1, ![a * b, c]) 1 +
          Finsupp.single (1, ![a, b * c]) 1 - Finsupp.single (1, ![a, b]) 1 := by
    intro a b c
    rw [fibreBoundary_single, Fin.sum_univ_three]
    have h1 : (fun i : Fin 2 => ![a, b, c] i.succ) = ![b, c] := by funext i; fin_cases i <;> rfl
    have h2 : Fin.contractNth 0 (· * ·) ![a, b, c] = ![a * b, c] := by
      funext i; fin_cases i <;> rfl
    have h3 : Fin.contractNth 1 (· * ·) ![a, b, c] = ![a, b * c] := by
      funext i; fin_cases i <;> rfl
    have h4 : Fin.contractNth 2 (· * ·) ![a, b, c] = ![a, b] := by
      funext i; fin_cases i <;> rfl
    rw [h1, h2, h3, h4]
    simp [pow_succ]
    abel
  have hp : proj (el 0 1 0) = 1 ∧ proj (el 0 0 1) = 1 ∧
      proj (el 1 0 0) = Multiplicative.ofAdd 1 := ⟨rfl, rfl, rfl⟩
  have ht : ∀ f : Fin 2 → Product,
      translate (Multiplicative.ofAdd (1 : ℤ))
        (Finsupp.single ((1 : Multiplicative ℤ), f) (1 : ℚ)) =
        Finsupp.single (Multiplicative.ofAdd 1, f) 1 := fun f => by simp [translate]
  simp only [prism, torus, map_sub, map_add, e, ht, hp.1, hp.2.1, hp.2.2]
  rw [mul_comm (el 0 1 0) (el 1 0 0), mul_comm (el 0 0 1) (el 1 0 0),
    mul_comm (el 0 0 1) (el 0 1 0)]
  abel

theorem translate_translate {n : ℕ} (g h : Multiplicative ℤ)
    (c : FibreChain ℚ (Multiplicative ℤ) Product n) :
    translate g (translate h c) = translate (g * h) c := by
  simp [translate, ← Finsupp.mapDomain_comp, Function.comp_def, mul_assoc]

theorem translate_one {n : ℕ} (c : FibreChain ℚ (Multiplicative ℤ) Product n) :
    translate 1 c = c := by
  simp only [translate, one_mul, Finsupp.lmapDomain_apply, Prod.mk.eta]
  exact Finsupp.mapDomain_id

/-- The prism translated over the steps from `0` to `m`. -/
noncomputable def prismSum (m : ℤ) : FibreChain ℚ (Multiplicative ℤ) Product 3 :=
  (∑ i ∈ Finset.Ico (0 : ℤ) m, translate (Multiplicative.ofAdd i) prism) -
    ∑ i ∈ Finset.Ico m 0, translate (Multiplicative.ofAdd i) prism

theorem prismSum_zero : prismSum 0 = 0 := by simp [prismSum]

theorem prismSum_succ (m : ℤ) :
    prismSum (m + 1) = prismSum m + translate (Multiplicative.ofAdd m) prism := by
  rcases le_or_gt 0 m with hm | hm
  · simp only [prismSum, Finset.Ico_eq_empty_of_le hm,
      Finset.Ico_eq_empty_of_le (show (0 : ℤ) ≤ m + 1 by omega),
      Finset.sum_empty, sub_zero]
    rw [show Finset.Ico 0 (m + 1) = insert m (Finset.Ico 0 m) by ext i; simp; omega,
      Finset.sum_insert (by simp), add_comm]
  · simp only [prismSum, Finset.Ico_eq_empty_of_le hm.le,
      Finset.Ico_eq_empty_of_le (show m + 1 ≤ 0 by omega), Finset.sum_empty, zero_sub]
    rw [show Finset.Ico m 0 = insert m (Finset.Ico (m + 1) 0) by ext i; simp; omega,
      Finset.sum_insert (by simp)]
    abel

theorem prismSum_add (m n : ℤ) :
    prismSum (m + n) = prismSum m + translate (Multiplicative.ofAdd m) (prismSum n) := by
  induction n using Int.induction_on with
  | zero => simp [prismSum_zero]
  | succ n ih =>
    rw [← add_assoc, prismSum_succ, ih, prismSum_succ, LinearMap.map_add,
      translate_translate, ← ofAdd_add]
    abel
  | pred n ih =>
    have h1 := prismSum_succ (m + (-(n : ℤ) - 1))
    have h2 := prismSum_succ (-(n : ℤ) - 1)
    rw [show m + (-(n : ℤ) - 1) + 1 = m + -(n : ℤ) by ring, ih] at h1
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h2
    rw [h2, LinearMap.map_add, translate_translate, ← ofAdd_add, ← add_assoc] at h1
    exact (add_right_cancel h1).symm

theorem prismSum_boundary (m : ℤ) :
    fibreBoundary proj 2 (prismSum m) = translate (Multiplicative.ofAdd m) torus - torus := by
  induction m using Int.induction_on with
  | zero => simp [prismSum_zero, translate_one]
  | succ n ih =>
    rw [prismSum_succ, map_add, ih, fibreBoundary_translate, prism_boundary, map_sub,
      translate_translate, ← ofAdd_add]
    abel
  | pred n ih =>
    have h2 := prismSum_succ (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h2
    rw [h2, map_add, fibreBoundary_translate, prism_boundary, map_sub, translate_translate,
      ← ofAdd_add, show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at ih
    linear_combination (norm := abel) ih

/-- The transfer of the product of the line with the torus. -/
noncomputable def transfer :
    ∀ n : ℕ, (Fin n → Multiplicative ℤ) → FibreChain ℚ (Multiplicative ℤ) Product (n + 2)
  | 0, _ => torus
  | 1, g => prismSum (g 0).toAdd
  | _ + 2, _ => 0

theorem isTransfer : IsTransfer proj transfer := by
  refine ⟨fun _ => torus_cycle, fun n g => ?_⟩
  match n with
  | 0 =>
    rw [Fin.sum_univ_one]
    show fibreBoundary proj 2 (prismSum _) = translate (g 0) torus + _ • torus
    rw [prismSum_boundary, ofAdd_toAdd]
    simp [sub_eq_add_neg]
  | 1 =>
    rw [Fin.sum_univ_two]
    show fibreBoundary proj 3 0 = translate (g 0) (prismSum (g 1).toAdd) +
      (_ • prismSum (Fin.contractNth 0 (· * ·) g 0).toAdd +
        _ • prismSum (Fin.contractNth 1 (· * ·) g 0).toAdd)
    rw [show Fin.contractNth 0 (· * ·) g 0 = g 0 * g 1 from rfl,
      show Fin.contractNth 1 (· * ·) g 0 = g 0 from rfl, toAdd_mul, prismSum_add, ofAdd_toAdd]
    simp
  | n + 2 =>
    rw [show transfer (n + 2 + 1) g = 0 from rfl, map_zero]
    show (0 : FibreChain ℚ (Multiplicative ℤ) Product (n + 2 + 2)) =
      translate (g 0) 0 + ∑ j : Fin (n + 2 + 1), ((-1 : ℚ) ^ ((j : ℕ) + 1)) • 0
    simp

/-- Keeping the torus and nothing in degree one is no transfer: the translated torus differs. -/
theorem not_transfer (T : ∀ n : ℕ, (Fin n → Multiplicative ℤ) →
      FibreChain ℚ (Multiplicative ℤ) Product (n + 2)) (h0 : ∀ g, T 0 g = torus)
    (h1 : ∀ g, T 1 g = 0) : ¬ IsTransfer proj T := by
  intro hT
  have h := hT.2 0 fun _ => Multiplicative.ofAdd 1
  rw [h1, map_zero, Fin.sum_univ_one, h0, h0] at h
  have h' := congrArg (fun c : FibreChain ℚ (Multiplicative ℤ) Product 2 =>
    c (Multiplicative.ofAdd 1, ![el 0 1 0, el 0 0 1])) h
  simp [translate, torus, Finsupp.mapDomain_sub, Prod.ext_iff, el, funext_iff] at h'

/-- Without a transfer there is no integral. -/
theorem no_integral_without_transfer (T : ∀ n : ℕ, (Fin n → Multiplicative ℤ) →
      FibreChain ℚ (Multiplicative ℤ) Product (n + 2)) (h0 : ∀ g, T 0 g = torus)
    (h1 : ∀ g, T 1 g = 0) {n : ℕ} (a : groupCohomology (Rep.trivial ℚ Product ℚ) (n + 2))
    (b : groupCohomology (Rep.trivial ℚ (Multiplicative ℤ) ℚ) n) :
    ¬ IsTransferIntegral proj T a b ∧ ¬ IsFibreIntegral proj T a b :=
  ⟨fun h => not_transfer T h0 h1 h.1, fun h => not_transfer T h0 h1 h.2.2.1⟩

/-- A single square is not a cycle of the fibre, so it has no value. -/
theorem square_not_cycle (e : groupCohomology (Rep.trivial ℚ Product ℚ) 2) (r : ℚ) :
    ¬ IsFibreValue proj e (Finsupp.single (1, ![el 1 0 0, el 0 1 0]) 1) r := by
  rintro ⟨h, -⟩
  rw [fibreBoundary_single, Fin.sum_univ_two] at h
  have h' := congrArg (fun c : FibreChain ℚ (Multiplicative ℤ) Product 1 =>
    c (Multiplicative.ofAdd 1, ![el 0 1 0])) h
  simp [Finsupp.single_apply, Prod.ext_iff, el, proj, funext_iff, Fin.contractNth] at h'

/-- The product of the two coordinates of the torus, as a function of two elements. -/
noncomputable def area (x : Fin 2 → Product) : ℚ :=
  ((x 0).toAdd.2.1 : ℚ) * ((x 1).toAdd.2.2 : ℚ)

/-- The coordinate of the line times the area, as a function of three elements. -/
noncomputable def volume (x : Fin 3 → Product) : ℚ :=
  ((x 0).toAdd.1 : ℚ) * area ![x 1, x 2]

/-- The area takes the value `1` on the torus. -/
theorem area_torus (e : groupCohomology (Rep.trivial ℚ Product ℚ) 2)
    (f : cocycles (Rep.trivial ℚ Product ℚ) 2) (hf : π _ 2 f = e)
    (hv : ∀ x, iCocycles _ 2 f x = area x) : IsFibreValue proj e torus 1 := by
  refine ⟨torus_cycle, f, hf, ?_⟩
  simp [torus, chainEval_single, hv, area, el]

theorem volume_prism (h : Multiplicative ℤ) : chainEval volume (translate h prism) = 1 := by
  rw [chainEval_translate]
  simp [prism, chainEval_single, volume, area, el]

theorem volume_prismSum (m : ℤ) : chainEval volume (prismSum m) = m := by
  induction m using Int.induction_on with
  | zero => simp [prismSum_zero]
  | succ n ih => rw [prismSum_succ, map_add, ih, volume_prism]; simp
  | pred n ih =>
    have h2 := prismSum_succ (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h2
    rw [h2, map_add, volume_prism] at ih
    push_cast at ih ⊢
    linarith

theorem d_area : inhomogeneousCochains.d (Rep.trivial ℚ Product ℚ) 2 area = 0 := by
  funext x
  refine (TrivialCup.d_trivial_apply _ x).trans ?_
  simp [Fin.sum_univ_four, area, TrivialCup.face_apply]
  show _ = (0 : ℚ)
  ring

theorem d_volume : inhomogeneousCochains.d (Rep.trivial ℚ Product ℚ) 3 volume = 0 := by
  funext x
  refine (TrivialCup.d_trivial_apply _ x).trans ?_
  simp [Fin.sum_univ_five, volume, area, TrivialCup.face_apply]
  show _ = (0 : ℚ)
  ring

/-- The area class exists and its value on the fibre is `1`. -/
theorem area_value : ∃ e, IsFibreValue (k := ℚ) proj e torus 1 :=
  ⟨_, area_torus _ (cocyclesMk area d_area) rfl fun x => by rw [iCocycles_mk]⟩

/-- The surface group of genus one is `ℤ²`. -/
theorem nonempty_surfaceGroup_one_mulEquiv :
    Nonempty (Surface.surfaceGroup 1 ≃* Multiplicative (ℤ × ℤ)) := by
  let A : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (1, 0)
  let B : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (0, 1)
  let f : Surface.surfaceGroup 1 →* Multiplicative (ℤ × ℤ) :=
    Surface.surfaceGroup.ofHandles (fun _ => A) (fun _ => B) (by simp [mul_comm A B])
  have hfA : f (Surface.surfaceGroup.genA 0) = A := Surface.surfaceGroup.ofHandles_genA ..
  have hfB : f (Surface.surfaceGroup.genB 0) = B := Surface.surfaceGroup.ofHandles_genB ..
  let a := Surface.surfaceGroup.genA (g := 1) 0
  let b := Surface.surfaceGroup.genB (g := 1) 0
  have hab : Commute a b := commutatorElement_eq_one_iff_commute.1 (by
    simpa [commutatorElement_def] using Surface.surfaceGroup.prod_handles (g := 1))
  let g : Multiplicative (ℤ × ℤ) →* Surface.surfaceGroup 1 :=
    { toFun := fun u => a ^ u.toAdd.1 * b ^ u.toAdd.2
      map_one' := by simp
      map_mul' := fun u v => by
        simp only [toAdd_mul, Prod.snd_add, Prod.fst_add, zpow_add]
        exact Commute.mul_mul_mul_comm (hab.zpow_zpow _ _) _ _ }
  have hgf : g.comp f = MonoidHom.id _ := by
    refine Surface.surfaceGroup.hom_ext (fun i => ?_) (fun i => ?_) <;> fin_cases i
    · show g (f a) = a
      rw [hfA]
      simp [g, A]
    · show g (f b) = b
      rw [hfB]
      simp [g, B]
  refine ⟨MulEquiv.ofBijective f ⟨fun u v huv => ?_, fun u => ⟨g u, ?_⟩⟩⟩
  · simpa using (DFunLike.congr_fun hgf u).symm.trans
      ((congrArg g huv).trans (DFunLike.congr_fun hgf v))
  · simp only [g, MonoidHom.coe_mk, OneHom.coe_mk, a, b, map_mul, map_zpow, hfA, hfB]
    exact Multiplicative.toAdd.injective (Prod.ext (by simp [A, B]) (by simp [A, B]))

/-- The kernel of the projection is the fundamental group of the torus. -/
theorem nonempty_torus_mulEquiv_ker : Nonempty (Surface.surfaceGroup 1 ≃* proj.ker) := by
  obtain ⟨ε⟩ := nonempty_surfaceGroup_one_mulEquiv
  exact ⟨ε.trans
    { toFun := fun u => ⟨Multiplicative.ofAdd (0, u.toAdd), rfl⟩
      invFun := fun u => Multiplicative.ofAdd u.1.toAdd.2
      left_inv := fun _ => rfl
      right_inv := fun u => Subtype.ext (Multiplicative.toAdd.injective (Prod.ext
        (show (0 : ℤ) = u.1.toAdd.1 from (congrArg Multiplicative.toAdd u.2).symm) rfl))
      map_mul' := fun _ _ => Subtype.ext (Multiplicative.toAdd.injective
        (Prod.ext (add_zero (0 : ℤ)).symm rfl)) }⟩

/-- The torus freely generates the second homology of the chains of the fibre, so every class has
an integral along the transfer written down. -/
theorem exists_torus_integral {n : ℕ} (a : groupCohomology (Rep.trivial ℚ Product ℚ) (n + 2)) :
    ∃ b, IsFibreIntegral proj transfer a b := by
  obtain ⟨ε⟩ := nonempty_torus_mulEquiv_ker
  obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup ℚ le_rfl ε
  obtain ⟨e, he⟩ := area_value
  obtain ⟨b, hb⟩ := isTransfer.exists_isTransferIntegral a
  exact ⟨b, fun z hz => exists_fibreBoundary_eq_sub_smul
      (fun x => ⟨Multiplicative.ofAdd (x.toAdd, 0, 0), rfl⟩) e₂ one_ne_zero he hz,
    fun c d hd => eq_zero_of_fibreBoundary_eq_smul one_ne_zero he hd, hb⟩

/-- The class of the line times the area class integrates to the class of the line: the cochain
with value `m` on the integer `m`. -/
theorem volume_integral :
    ∃ (a : groupCohomology (Rep.trivial ℚ Product ℚ) (1 + 2)) (f : cocycles _ (1 + 2)),
      π _ (1 + 2) f = a ∧ (∀ x, iCocycles _ (1 + 2) f x = volume x) ∧
      ∀ b, IsFibreIntegral proj transfer a b →
        ∃ w, π (Rep.trivial ℚ (Multiplicative ℤ) ℚ) 1 w = b ∧
          ∀ g, iCocycles _ 1 w g = ((g 0).toAdd : ℚ) := by
  refine ⟨_, cocyclesMk volume d_volume, rfl, fun x => by rw [iCocycles_mk], fun b hb => ?_⟩
  have hd : inhomogeneousCochains.d (Rep.trivial ℚ (Multiplicative ℤ) ℚ) 1
      (fun g => ((g 0).toAdd : ℚ)) = 0 := by
    funext x
    refine (TrivialCup.d_trivial_apply _ x).trans ?_
    simp [Fin.sum_univ_three, TrivialCup.face_apply]
    show _ = (0 : ℚ)
    ring
  refine ⟨cocyclesMk _ hd, ?_, fun g => by rw [iCocycles_mk]⟩
  refine (IsTransferIntegral.unique hb.2.2 ⟨isTransfer, cocyclesMk volume d_volume,
    cocyclesMk _ hd, rfl,
    rfl, fun g => ?_⟩).symm
  rw [iCocycles_mk, iCocycles_mk]
  exact (volume_prismSum _).symm

end Torus

end StableMappingClass.FibreIntegralSanity
