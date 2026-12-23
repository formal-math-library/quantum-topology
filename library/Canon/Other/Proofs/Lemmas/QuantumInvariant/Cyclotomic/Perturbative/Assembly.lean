import Canon.Other.Proofs.Lemmas.FiniteType.LMO.YGraphVanishing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.ClosureValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnifiedDetermined

/-!
# The LMO invariant determines the unified invariant, from the estimate on insertions

An element of the Habiro ring whose values at one primitive root for every large prime are
multiples of `(ζ - 1) ^ k` has an expansion at `q = 1` that starts in degree `k`: a first
coefficient is divisible by every large prime. The alternating sums of the WRT invariants over `d`
Borromean insertions are such multiples for `2 k ≤ d`, so the coefficient of `(q - 1) ^ i` of the
unified invariant has degree `2 i + 1`. Universality of the LMO invariant then makes it a function
of that invariant, and the expansion determines the unified invariant.

## Main results

* `Canon.HabiroRing.coeff_taylorOne_eq_zero_of_forall_prime`
* `Canon.Perturbative.isFiniteTypeHomologySphereInvariant_coeff_taylorOne`
* `Canon.Perturbative.exists_insertion_order`
* `Canon.Perturbative.lmoInvariant_determines_of_insertion_order`
* `Canon.Perturbative.lmoInvariant_determines_of_universal`
-/

noncomputable section

open Finset

namespace Canon

namespace HabiroRing

/-- If for every large prime the value at one primitive root is a multiple of `(ζ - 1) ^ k`, then
the expansion at `q = 1` starts in degree `k`. -/
theorem coeff_taylorOne_eq_zero_of_forall_prime {y : HabiroRing ℤ} {k B : ℕ}
    (h : ∀ p : ℕ, p.Prime → B < p → ∃ (ζ : ℂ) (hfin : IsOfFinOrder ζ), IsPrimitiveRoot ζ p ∧
      ∃ w : ℂ, IsIntegral ℤ w ∧ eval ζ hfin y = (ζ - 1) ^ k * w) :
    ∀ i < k, PowerSeries.coeff i (taylorOne y) = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  set a := PowerSeries.coeff i (taylorOne y) with ha
  by_contra ha0
  obtain ⟨p, hBp, hp⟩ := Nat.exists_infinite_primes (B + a.natAbs + i + 2)
  obtain ⟨ζ, hfin, hζ, w, hw, e⟩ := h p hp (by omega)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne_zero
  obtain ⟨u, hu⟩ := Perturbative.exists_units_natCast_eq_sub_one_pow
    (ω := Units.mk0 ζ hζ0) hp hζ
  rw [Units.val_mk0] at hu
  obtain ⟨N₀, hN₀⟩ := hasPAdicValueAt_taylorOne y hp (e := 1) (by simpa using hζ.pow_eq_one) hfin 1
  obtain ⟨w', hw', e'⟩ := hN₀ (max N₀ (i + 1)) (le_max_left _ _)
  set N := max N₀ (i + 1)
  set π := ζ - 1 with hπdef
  have hζi : IsIntegral ℤ ζ := hζ.isIntegral hp.pos
  have hπi : IsIntegral ℤ π := hζi.sub isIntegral_one
  have hπ0 : π ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.one_lt)
  have hint : ∀ z : ℤ, IsIntegral ℤ (z : ℂ) := fun z => isIntegral_algebraMap (x := z)
  -- the expansion cut at `N` is the first coefficient and a multiple of the next power
  obtain ⟨W, hW, eW⟩ : ∃ W : ℂ, IsIntegral ℤ W ∧
      ∑ j ∈ range N, ((PowerSeries.coeff j (taylorOne y) : ℤ) : ℂ) * π ^ j =
        (a : ℂ) * π ^ i + π ^ (i + 1) * W := by
    refine ⟨∑ j ∈ Ico (i + 1) N,
      ((PowerSeries.coeff j (taylorOne y) : ℤ) : ℂ) * π ^ (j - (i + 1)),
      IsIntegral.sum _ fun j _ => (hint _).mul (hπi.pow _), ?_⟩
    rw [← sum_range_add_sum_Ico _ (le_max_right N₀ (i + 1)), sum_range_succ, ← ha,
      sum_eq_zero fun j hj => by
        rw [ih j (mem_range.1 hj) ((mem_range.1 hj).trans hi), Int.cast_zero, zero_mul],
      zero_add, mul_sum]
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (mem_Ico.1 hj).1]
  rw [eW, pow_one, hu] at e'
  have key : (a : ℂ) = π * (π ^ (k - (i + 1)) * w -
      π ^ (p - 1 - (i + 1)) * ((u : integralClosure ℤ ℂ) : ℂ) * w' - W) := by
    refine mul_right_cancel₀ (pow_ne_zero i hπ0) ?_
    have h₁ : π ^ (k - (i + 1)) * π * π ^ i = π ^ k := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    have h₂ : π ^ (p - 1 - (i + 1)) * π * π ^ i = π ^ (p - 1) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    linear_combination -e' + e + (-w) * h₁ + ((u : integralClosure ℤ ℂ) : ℂ) * w' * h₂
  have hdvd := prime_dvd_of_intCast_eq_sub_one_mul hp hζ
    ((((hπi.pow _).mul hw).sub (((hπi.pow _).mul (u : integralClosure ℤ ℂ).2).mul
      (IsIntegral.of_mem_of_fg _ hζi.fg_adjoin_singleton _ hw'))).sub hW) key
  have := Nat.le_of_dvd (Int.natAbs_pos.2 ha0) (Int.natCast_dvd.1 hdvd)
  omega

end HabiroRing

namespace Perturbative

open BraidGroup FiniteType

/-- The estimate on the alternating sums over insertions, for the values at primes of a function
on classes with values in the Habiro ring. -/
theorem coeff_taylorOne_classMap_insertionProduct_eq_zero (J : HomologySphereClass → HabiroRing ℤ)
    {n d i : ℕ} (φ : Fin n → ℤ) (β : BraidGroup n) (g : Fin d → BraidGroup n)
    (horder : ∀ p : ℕ, p.Prime → 2 < p →
      ∃ (ζ : ℂ) (hfin : IsOfFinOrder ζ), IsPrimitiveRoot ζ p ∧ ∃ w : ℂ, IsIntegral ℤ w ∧
        Finsupp.linearCombination ℚ (fun x => HabiroRing.eval ζ hfin (J x))
          (classMap n φ (insertionProduct β g)) = (ζ - 1) ^ (d / 2) * w)
    (hi : i < d / 2) :
    Finsupp.linearCombination ℚ (fun x => ((PowerSeries.coeff i (HabiroRing.taylorOne
        (J x)) : ℤ) : ℚ))
      (classMap n φ (insertionProduct β g)) = 0 := by
  classical
  let q : (Fin d → Bool) → BraidGroup n := fun s =>
    β * (List.ofFn fun i => if s i then 1 else g i * borromeanBraid n * (g i)⁻¹).prod
  let y : (Fin d → Bool) → HabiroRing ℤ := fun s =>
    if h : ∃ x, IsClosureClass (q s) φ x then J h.choose else 0
  have hlin : ∀ {A : Type} [AddCommGroup A] [Module ℚ A] (f : HabiroRing ℤ →+ A),
      Finsupp.linearCombination ℚ (fun x => f (J x)) (classMap n φ (insertionProduct β g)) =
        f (∑ s, BracketWord.sign s • y s) := by
    intro A _ _ f
    simp only [insertionProduct_eq_sum, map_sum, map_zsmul, classMap_of]
    refine sum_congr rfl fun s _ => congrArg _ ?_
    by_cases h : ∃ x, IsClosureClass (q s) φ x
    · rw [h.choose_spec.closureClass_eq, Finsupp.linearCombination_single, one_smul]
      simp only [y, dif_pos h]
    · rw [closureClass_of_not h, map_zero]
      simp only [y, dif_neg h, map_zero]
  have hzero := HabiroRing.coeff_taylorOne_eq_zero_of_forall_prime (y := ∑ s,
      BracketWord.sign s • y s)
    (k := d / 2) (B := 2) (fun p hp hp2 => by
      obtain ⟨ζ, hfin, hζ, w, hw, e⟩ := horder p hp hp2
      exact ⟨ζ, hfin, hζ, w, hw,
        e ▸ (hlin (HabiroRing.eval ζ hfin).toAddMonoidHom).symm⟩)
    i hi
  refine (hlin ((Int.castAddHom ℚ).comp ((PowerSeries.coeff i).toAddMonoidHom.comp
    HabiroRing.taylorOne.toAddMonoidHom))).trans ?_
  exact (congrArg (Int.cast (R := ℚ)) hzero).trans Int.cast_zero

/-- Granted the spanning by insertions and the estimate at primes, the coefficient of
`(q - 1) ^ i` is an invariant of degree `2 i + 1`. -/
theorem isFiniteTypeHomologySphereInvariant_coeff_taylorOne
    (hgeo : ∀ d, yGraphFiltration ℚ d ≤ Submodule.span ℚ (insertionBrackets d))
    (J : HomologySphereClass → HabiroRing ℤ)
    (horder : ∀ (d : ℕ), 2 ≤ d → ∀ (n : ℕ) (φ : Fin n → ℤ) (β : BraidGroup n) (g : Fin d →
        BraidGroup n),
      ∀ p : ℕ, p.Prime → 2 < p →
        ∃ (ζ : ℂ) (hfin : IsOfFinOrder ζ), IsPrimitiveRoot ζ p ∧ ∃ w : ℂ, IsIntegral ℤ w ∧
          Finsupp.linearCombination ℚ (fun x => HabiroRing.eval ζ hfin (J x))
            (classMap n φ (insertionProduct β g)) = (ζ - 1) ^ (d / 2) * w)
    (i : ℕ) :
    IsFiniteTypeHomologySphereInvariant (yGraphFiltration ℚ) (2 * i + 1)
      (Finsupp.linearCombination ℚ
        fun x => ((PowerSeries.coeff i (HabiroRing.taylorOne (J x)) : ℤ) : ℚ)) := by
  refine ⟨Or.inr (Or.inr rfl), (hgeo (2 * i + 2)).trans (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨n, φ, β, g, rfl⟩
  exact coeff_taylorOne_classMap_insertionProduct_eq_zero J φ β g (horder _ (by omega) n φ β g)
      (by omega)

/-- The values at primes of a unified invariant satisfy the estimate on every insertion product,
as the WRT invariants of its classes do. -/
theorem exists_insertion_order
    (J : HomologySphereClass → HabiroRing ℤ)
    (hJ : ∀ M : OrientedHomologySphere,
      M.IsUnifiedWRTInvariant M.isIntegralHomologySphere (J (Quot.mk _ M)))
    (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (φ : Fin n → ℤ) (β : BraidGroup n) (g : Fin d → BraidGroup n) :
    ∀ p : ℕ, p.Prime → 2 < p →
      ∃ (ζ : ℂ) (hfin : IsOfFinOrder ζ), IsPrimitiveRoot ζ p ∧ ∃ w : ℂ, IsIntegral ℤ w ∧
        Finsupp.linearCombination ℚ (fun x => HabiroRing.eval ζ hfin (J x))
          (classMap n φ (insertionProduct β g)) = (ζ - 1) ^ (d / 2) * w := by
  intro p hp hp2
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, IsPrimitiveRoot z₀ (4 * p) :=
    ⟨_, Complex.isPrimitiveRoot_exp (4 * p) (by have := hp.pos; omega)⟩
  set z := Units.mk0 z₀ (hz₀.ne_zero (by have := hp.pos; omega))
  have hz : IsPrimitiveRoot (z : ℂ) (4 * p) := hz₀
  refine ⟨(z : ℂ) ^ 4, ClosedOrientedManifold.isOfFinOrder_pow_four hp.pos hz,
    hz.pow (by have := hp.pos; omega) rfl, ?_⟩
  simp only [insertionProduct_eq_sum, map_sum, map_zsmul, classMap_of]
  have hmem : ∀ s : Fin d → Bool,
      (List.ofFn fun i => if s i then 1 else g i * borromeanBraid n * (g i)⁻¹).prod ∈
        ⁅pureBraidGroup n, pureBraidGroup n⁆ := fun s => Subgroup.list_prod_mem _ fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    split_ifs
    exacts [Subgroup.one_mem _, conj_borromeanBraid_mem _]
  by_cases hc : ∃ c, IsClosureClass β φ c
  swap
  · refine ⟨0, isIntegral_zero, ?_⟩
    rw [mul_zero]
    exact sum_eq_zero fun s _ => by
      rw [closureClass_of_not fun h => hc ((exists_isClosureClass_mul_iff (hmem s)).1 h), map_zero,
        smul_zero]
  by_cases hn : 3 ≤ n
  swap
  · -- on fewer than three strands the Borromean braid is trivial
    refine ⟨0, isIntegral_zero, ?_⟩
    have hb : borromeanBraid n = 1 := by
      rw [borromeanBraid, natGen, natGen, dif_neg (show ¬(1 < n - 1) by omega), one_pow,
        commutatorElement_one_right]
    simp only [hb, mul_one, mul_inv_cancel, ite_self, List.ofFn_const, List.prod_replicate,
      one_pow, ← sum_smul]
    rw [mul_zero]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have h0 : ∑ s : Fin (d + 1) → Bool, BracketWord.sign s = 0 := by
      simp only [BracketWord.sign]
      rw [← Fintype.prod_sum (fun (_ : Fin (d + 1)) (b : Bool) => if b then (-1 : ℤ) else 1)]
      simp
    rw [h0, zero_smul]
  choose cls hcls using fun s => (exists_isClosureClass_mul_iff (φ := φ) (hmem s)).2 hc
  obtain ⟨x, hx, w, hw, e⟩ := exists_alternating_isWRTInvariant hn φ β g cls hcls hp (by omega) hz
    (k := d / 2) (by omega)
  refine ⟨w, hw, e ▸ sum_congr rfl fun s _ => ?_⟩
  obtain ⟨M, hMs, hMx⟩ := hx s
  rw [(hcls s).closureClass_eq, Finsupp.linearCombination_single, one_smul, zsmul_eq_mul,
    (hJ M p hp.pos z hz (x s)).1 hMx, ← hMs]
  rfl

/-- The LMO invariant determines the unified invariant and the WRT invariants, granted the
invariance of `Ω_n`, the universality, the spanning by insertions, a unified invariant and the
estimate of its values at primes on insertions. -/
theorem lmoInvariant_determines_of_insertion_order
    (hinv : ∀ N, 0 < N → ∀ (L L' : SpatialFramedLink) (M M' : ClosedOrientedManifold 3),
      L.IsSurgeryPresentation M.orientation → L'.IsSurgeryPresentation M'.orientation →
        AreOrientedHomeomorphic M.orientation M'.orientation →
          ∀ x x', LMO.IsOmega N L x → LMO.IsOmega N L' x' → x = x')
    {Z : HomologySphereClass → ℕ → TrivalentSpace ℚ}
    (hZ : ∀ M : OrientedHomologySphere, M.IsLMOInvariant (Z (Quot.mk _ M)))
    (huniv : ∀ (d : ℕ) (v : (HomologySphereClass →₀ ℚ) →ₗ[ℚ] ℚ),
      IsFiniteTypeHomologySphereInvariant (yGraphFiltration ℚ) d v →
        ∃ f : TrivalentSpace ℚ →ₗ[ℚ] ℚ, v = f ∘ₗ Finsupp.linearCombination ℚ
          fun c => ∑ j ∈ range (d / 2 + 1), Z c j)
    (hgeo : ∀ d, yGraphFiltration ℚ d ≤ Submodule.span ℚ (insertionBrackets d))
    (J : HomologySphereClass → HabiroRing ℤ)
    (hJ : ∀ M : OrientedHomologySphere,
      M.IsUnifiedWRTInvariant M.isIntegralHomologySphere (J (Quot.mk _ M)))
    (horder : ∀ (d : ℕ), 2 ≤ d → ∀ (n : ℕ) (φ : Fin n → ℤ) (β : BraidGroup n) (g : Fin d →
        BraidGroup n),
      ∀ p : ℕ, p.Prime → 2 < p →
        ∃ (ζ : ℂ) (hfin : IsOfFinOrder ζ), IsPrimitiveRoot ζ p ∧ ∃ w : ℂ, IsIntegral ℤ w ∧
          Finsupp.linearCombination ℚ (fun x => HabiroRing.eval ζ hfin (J x))
            (classMap n φ (insertionProduct β g)) = (ζ - 1) ^ (d / 2) * w)
    (M M' : OrientedHomologySphere) (z : ℕ → TrivalentSpace ℚ) (hz : M.IsLMOInvariant z)
    (hz' : M'.IsLMOInvariant z) :
    (∃ K₀ : HabiroRing ℤ, ∀ K : HabiroRing ℤ,
      (M.IsUnifiedWRTInvariant M.isIntegralHomologySphere K ↔ K = K₀) ∧
        (M'.IsUnifiedWRTInvariant M'.isIntegralHomologySphere K ↔ K = K₀)) ∧
      ∀ (r : ℕ) (ζ₄ : ℂˣ) (x : ℂ), M.IsWRTInvariant r ζ₄ x ↔ M'.IsWRTInvariant r ζ₄ x := by
  have hunique : ∀ N : OrientedHomologySphere, N.IsLMOInvariant z → Z (Quot.mk _ N) = z := by
    intro N hN
    obtain ⟨h0, L, hL, h⟩ := hN
    obtain ⟨h0', L', hL', h'⟩ := hZ N
    funext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [h0, h0']
    · obtain ⟨x, hx, e⟩ := h j hj
      obtain ⟨x', hx', e'⟩ := h' j hj
      refine JacobiModule.mapCoeff_injective (algebraMap ℚ ℂ) ?_
      rw [e, e', hinv j hj L L' N.toClosedOrientedManifold N.toClosedOrientedManifold hL hL'
        (AreOrientedHomeomorphic.refl _) x x' hx hx']
  have heq : J (Quot.mk _ M') = J (Quot.mk _ M) := by
    refine HabiroRing.taylorOne_injective (PowerSeries.ext fun i => ?_)
    obtain ⟨f, hf⟩ := huniv _ _
      (isFiniteTypeHomologySphereInvariant_coeff_taylorOne hgeo J horder i)
    have hvalue : ∀ x : HomologySphereClass,
        ((PowerSeries.coeff i (HabiroRing.taylorOne (J x)) : ℤ) : ℚ) =
          f (∑ j ∈ range ((2 * i + 1) / 2 + 1), Z x j) := fun x => by
      simpa using LinearMap.congr_fun hf (Finsupp.single x 1)
    have h : ∀ N : OrientedHomologySphere, N.IsLMOInvariant z →
        ((PowerSeries.coeff i (HabiroRing.taylorOne (J (Quot.mk _ N))) : ℤ) : ℚ) =
          f (∑ j ∈ range ((2 * i + 1) / 2 + 1), z j) := fun N hN => by
      exact (hvalue (Quot.mk _ N)).trans (by rw [hunique N hN])
    exact_mod_cast (h M' hz').trans (h M hz).symm
  have hM := hJ M
  have hM' := hJ M'
  rw [heq] at hM'
  refine ⟨⟨_, fun K => ⟨⟨fun hK => hK.eq hM, fun hK => hK ▸ hM⟩,
    ⟨fun hK => hK.eq hM', fun hK => hK ▸ hM'⟩⟩⟩, fun r ζ₄ x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact (hM' r hx.1.1 ζ₄ hx.1.2 x).2 ((hM r hx.1.1 ζ₄ hx.1.2 x).1 hx)
  · exact (hM r hx.1.1 ζ₄ hx.1.2 x).2 ((hM' r hx.1.1 ζ₄ hx.1.2 x).1 hx)

/-- The LMO invariant determines the unified invariant and the WRT invariants, granted the
invariance of `Ω_n`, its universality among finite type invariants, the spanning of the filtration
by insertions and the existence of the unified invariant as a function of the manifold. -/
theorem lmoInvariant_determines_of_universal
    (hinv : ∀ N, 0 < N → ∀ (L L' : SpatialFramedLink) (M M' : ClosedOrientedManifold 3),
      L.IsSurgeryPresentation M.orientation → L'.IsSurgeryPresentation M'.orientation →
        AreOrientedHomeomorphic M.orientation M'.orientation →
          ∀ x x', LMO.IsOmega N L x → LMO.IsOmega N L' x' → x = x')
    (huniv : (∃ Z : HomologySphereClass → ℕ → TrivalentSpace ℚ,
        ∀ M : OrientedHomologySphere, M.IsLMOInvariant (Z (Quot.mk _ M))) ∧
      ∀ Z : HomologySphereClass → ℕ → TrivalentSpace ℚ,
        (∀ M : OrientedHomologySphere, M.IsLMOInvariant (Z (Quot.mk _ M))) → ∀ d : ℕ,
          (∀ f : TrivalentSpace ℚ →ₗ[ℚ] ℚ,
              IsFiniteTypeHomologySphereInvariant (yGraphFiltration ℚ) d
                (f ∘ₗ Finsupp.linearCombination ℚ
                  fun c => ∑ j ∈ range (d / 2 + 1), Z c j)) ∧
            ∀ v : (HomologySphereClass →₀ ℚ) →ₗ[ℚ] ℚ,
              IsFiniteTypeHomologySphereInvariant (yGraphFiltration ℚ) d v →
                ∃ f : TrivalentSpace ℚ →ₗ[ℚ] ℚ,
                  v = f ∘ₗ Finsupp.linearCombination ℚ
                    fun c => ∑ j ∈ range (d / 2 + 1), Z c j)
    (hgeo : ∀ d, yGraphFiltration ℚ d ≤ Submodule.span ℚ (insertionBrackets d))
    (hunified : ∃ J : ClosedOrientedManifold 3 → HabiroRing ℤ,
      (∀ M N : ClosedOrientedManifold 3, IsIntegralHomologySphere M.carrier →
        AreOrientedHomeomorphic M.orientation N.orientation → J M = J N) ∧
      ∀ M : ClosedOrientedManifold 3, IsIntegralHomologySphere M.carrier →
        ∀ (r : ℕ) (hr : 0 < r) (ζ₄ : ℂˣ) (h : IsPrimitiveRoot (ζ₄ : ℂ) (4 * r)) (x : ℂ),
          M.IsWRTInvariant r ζ₄ x ↔ x = HabiroRing.eval ((ζ₄ : ℂ) ^ 4)
            (ClosedOrientedManifold.isOfFinOrder_pow_four hr h) (J M))
    (M M' : OrientedHomologySphere) (z : ℕ → TrivalentSpace ℚ) (hz : M.IsLMOInvariant z)
    (hz' : M'.IsLMOInvariant z) :
    (∃ K₀ : HabiroRing ℤ, ∀ K : HabiroRing ℤ,
      (M.IsUnifiedWRTInvariant M.isIntegralHomologySphere K ↔ K = K₀) ∧
        (M'.IsUnifiedWRTInvariant M'.isIntegralHomologySphere K ↔ K = K₀)) ∧
      ∀ (r : ℕ) (ζ₄ : ℂˣ) (x : ℂ), M.IsWRTInvariant r ζ₄ x ↔ M'.IsWRTInvariant r ζ₄ x := by
  obtain ⟨⟨Z, hZ⟩, hfactor⟩ := huniv
  obtain ⟨J, hJhomeo, hJvalue⟩ := hunified
  let J₀ : HomologySphereClass → HabiroRing ℤ :=
    Quot.lift (fun N : OrientedHomologySphere => J N.toClosedOrientedManifold)
      fun N N' h => hJhomeo N.toClosedOrientedManifold N'.toClosedOrientedManifold
        N.isIntegralHomologySphere h
  have hJ₀ : ∀ N : OrientedHomologySphere,
      N.IsUnifiedWRTInvariant N.isIntegralHomologySphere (J₀ (Quot.mk _ N)) := fun N =>
    hJvalue N.toClosedOrientedManifold N.isIntegralHomologySphere
  exact lmoInvariant_determines_of_insertion_order hinv hZ (fun d => (hfactor Z hZ d).2) hgeo J₀
    hJ₀ (exists_insertion_order J₀ hJ₀) M M' z hz hz'

end Perturbative

end Canon

end
