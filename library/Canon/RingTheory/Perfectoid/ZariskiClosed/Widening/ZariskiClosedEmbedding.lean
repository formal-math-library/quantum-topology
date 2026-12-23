import Canon.RingTheory.Perfectoid.ZariskiClosed
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Instances.Int

open Topology TopologicalSpace

namespace ZariskiClosedEmbeddingWidening

theorem not_isField_int : ¬ IsField ℤ := Int.not_isField

theorem isEmpty_ringHom_field_prod (K : Type*) [Field K] : IsEmpty (K →+* ℤ × ℤ) := by
  refine ⟨fun g => ?_⟩
  let f : K →+* ℤ := (RingHom.fst ℤ ℤ).comp g
  by_cases h : (2 : K) = 0
  · have h1 := congrArg f h
    rw [map_ofNat, map_zero] at h1
    omega
  · have h1 : f 2⁻¹ * f 2 = 1 := by rw [← map_mul, inv_mul_cancel₀ h, map_one]
    rw [map_ofNat] at h1
    omega

theorem isIntegral_bot (a b : ℤ) : IsIntegral (⊥ : Subring (ℤ × ℤ)) ((a, b) : ℤ × ℤ) := by
  let α : (⊥ : Subring (ℤ × ℤ)) := ⟨(a : ℤ × ℤ), intCast_mem _ a⟩
  let β : (⊥ : Subring (ℤ × ℤ)) := ⟨(b : ℤ × ℤ), intCast_mem _ b⟩
  refine ⟨(Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β),
    (Polynomial.monic_X_sub_C α).mul (Polynomial.monic_X_sub_C β), ?_⟩
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  show ((a, b) - (a : ℤ × ℤ)) * ((a, b) - (b : ℤ × ℤ)) = 0
  ext <;> simp

theorem not_isRingOfIntegralElements_bot :
    ¬ (⊥ : Subring (ℤ × ℤ)).IsRingOfIntegralElements := by
  intro h
  obtain ⟨y, hy⟩ := h.2.1.isIntegral_iff.1 (isIntegral_bot 1 0)
  obtain ⟨n, hn⟩ := Subring.mem_bot.1 y.2
  have h1 : ((n : ℤ × ℤ)) = (1, 0) := hn.trans hy
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  simp only [Prod.fst_intCast, Prod.snd_intCast] at h2 h3
  omega

@[instance_reducible]
noncomputable def fstPt : ValuativeRel (ℤ × ℤ) :=
  ValuativeRel.ofValuation
    ((1 : Valuation ℤ (WithZero (Multiplicative ℤ))).comap (RingHom.fst ℤ ℤ))

theorem fstPt_mem_adicSpectrum : fstPt ∈ ValuativeRel.adicSpectrum (⊥ : Subring (ℤ × ℤ)) := by
  refine ⟨fun b => isOpen_discrete _, fun f _ => ?_⟩
  show ((1 : Valuation ℤ (WithZero (Multiplicative ℤ))).comap (RingHom.fst ℤ ℤ)) f ≤
    ((1 : Valuation ℤ (WithZero (Multiplicative ℤ))).comap (RingHom.fst ℤ ℤ)) 1
  rw [map_one, Valuation.comap_apply, Valuation.one_apply_def]
  split_ifs <;> simp

theorem isBounded_of_discrete {R : Type*} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
    (S : Set R) : TopologicalRing.IsBounded S := by
  intro U hU
  refine ⟨{0}, (isOpen_discrete _).mem_nhds rfl, ?_⟩
  rintro w (rfl : w = 0) s -
  rw [zero_mul]
  exact mem_of_mem_nhds hU

theorem isHuberRing_of_discrete (R : Type*) [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] : IsHuberRing R :=
  ⟨⟨⊤, isOpen_discrete _, ⊥, Submodule.fg_bot,
    isAdic_iff.2 ⟨fun _ => isOpen_discrete _, fun s hs => ⟨1, by
      rw [pow_one, Submodule.bot_coe]
      exact Set.singleton_subset_iff.2 (mem_of_mem_nhds hs)⟩⟩⟩⟩

attribute [local instance] isHuberRing_of_discrete

theorem isRingOfIntegralElements_top_of_discrete (R : Type*) [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] : (⊤ : Subring R).IsRingOfIntegralElements :=
  ⟨isOpen_discrete _,
    ⟨Subtype.val_injective, fun {x} => ⟨fun _ => ⟨⟨x, trivial⟩, rfl⟩,
      fun ⟨_, hy⟩ => hy ▸ isIntegral_algebraMap⟩⟩,
    fun x _ => isBounded_of_discrete (Set.range (x ^ · : ℕ → R))⟩

theorem isZariskiClosedEmbedding_id_bot_prod :
    AlgHom.IsZariskiClosedEmbedding (⊥ : Ideal (ℤ × ℤ)) (⊥ : Subring (ℤ × ℤ)) ⊤
      (AlgHom.id ℤ (ℤ × ℤ)) where
  continuous := by simpa using continuous_id
  map_plus := fun _ _ => trivial
  isRingOfIntegralElements := isRingOfIntegralElements_top_of_discrete (ℤ × ℤ)
  bounded := isBounded_of_discrete _
  vanish := fun y _ f hf => by
    rw [Ideal.mem_bot.1 hf, map_zero]
    exact @ValuativeRel.vle_refl (ℤ × ℤ) _ y 0
  universal := by
    intro T _ _ _ _ _ _ _ Tp hTp _ ψ hψ hψp _
    refine ⟨ψ, ⟨hψ, fun s _ => ?_, AlgHom.comp_id ψ⟩, fun χ hχ => ?_⟩
    · have h1 : IsIntegral Tp (ψ s) :=
        (isIntegral_bot s.1 s.2).map_of_comp_eq ((ψ : ℤ × ℤ →+* T).restrict ⊥ Tp hψp)
          (ψ : ℤ × ℤ →+* T) (RingHom.ext fun _ => rfl)
      obtain ⟨y, hy⟩ := hTp.2.1.isIntegral_iff.1 h1
      rw [← hy]
      exact y.2
    · have := hχ.2.2
      rwa [AlgHom.comp_id] at this

namespace Padic

open Filter

theorem not_isField_padicInt_two : ¬ IsField ℤ_[2] := fun h =>
  IsDiscreteValuationRing.not_a_field (R := ℤ_[2]) (IsLocalRing.isField_iff_maximalIdeal_eq.1 h)

theorem two_ne_zero_padic : ((2 : ℕ) : ℚ_[2]) ≠ 0 := by norm_num

theorem isBounded_of_norm_le_one {S : Set ℚ_[2]} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) :
    TopologicalRing.IsBounded S := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun v hv s hs => hball ?_⟩
  rw [mem_ball_zero_iff] at hv ⊢
  rw [norm_mul]
  calc ‖v‖ * ‖s‖ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left (hS s hs) (norm_nonneg v)
    _ < ε := by rwa [mul_one]

theorem not_isPowerBounded_of_one_lt {x : ℚ_[2]} (hx : 1 < ‖x‖) : ¬ IsPowerBounded x := by
  intro h
  obtain ⟨V, hV, hVS⟩ := h (Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨m, hm⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := 2))).eventually
      hV).exists
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (((2 : ℕ) : ℝ) ^ m) hx
  have h' := hVS (((2 : ℕ) : ℚ_[2]) ^ m) hm (x ^ n) ⟨n, rfl⟩
  have hp0 : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ m := by positivity
  rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_pow, Padic.norm_p, inv_pow,
    inv_mul_lt_iff₀ hp0, mul_one] at h'
  exact lt_asymm hn h'

theorem powerBounded_padic_two :
    powerBounded ℚ_[2] = (PadicInt.subring 2 : Set ℚ_[2]) := by
  ext x
  refine ⟨fun h => not_lt.mp fun hx => not_isPowerBounded_of_one_lt hx h, fun hx => ?_⟩
  apply isBounded_of_norm_le_one
  rintro _ ⟨n, rfl⟩
  show ‖x ^ n‖ ≤ 1
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg x) hx

noncomputable def twoInt : PadicInt.subring 2 := ⟨(2 : ℕ), Padic.norm_p_lt_one.le⟩

theorem mem_span_twoInt_pow_iff (n : ℕ) (x : PadicInt.subring 2) :
    x ∈ Ideal.span {twoInt} ^ n ↔ ‖(x : ℚ_[2])‖ ≤ ‖((2 : ℕ) : ℚ_[2])‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) a.2
  · intro hx
    have hpn : ((2 : ℕ) : ℚ_[2]) ^ n ≠ 0 := pow_ne_zero n two_ne_zero_padic
    refine ⟨⟨(x : ℚ_[2]) / ((2 : ℕ) : ℚ_[2]) ^ n, ?_⟩, ?_⟩
    · show ‖(x : ℚ_[2]) / ((2 : ℕ) : ℚ_[2]) ^ n‖ ≤ 1
      rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.mpr two_ne_zero_padic) n)]
      exact hx
    · apply Subtype.ext
      rw [Subring.coe_mul, Subring.coe_pow]
      exact div_mul_cancel₀ _ hpn

theorem isHuberRing_padic_two : IsHuberRing ℚ_[2] := by
  refine ⟨PadicInt.subring 2, ?_, Ideal.span {twoInt}, Submodule.fg_span_singleton _, ?_⟩
  · show IsOpen {x : ℚ_[2] | ‖x‖ ≤ 1}
    simpa only [Metric.closedBall, dist_eq_norm_sub, sub_zero] using
      IsUltrametricDist.isOpen_closedBall (0 : ℚ_[2]) one_ne_zero
  · refine isAdic_iff.mpr ⟨fun n => ?_, fun s hs => ?_⟩
    · have hset : ((Ideal.span {twoInt} ^ n : Ideal (PadicInt.subring 2)) :
            Set (PadicInt.subring 2)) =
          Subtype.val ⁻¹' Metric.closedBall (0 : ℚ_[2]) (‖((2 : ℕ) : ℚ_[2])‖ ^ n) := by
        ext x
        rw [SetLike.mem_coe, mem_span_twoInt_pow_iff, Set.mem_preimage, mem_closedBall_zero_iff]
      rw [hset]
      exact (IsUltrametricDist.isOpen_closedBall _
        (pow_ne_zero n (norm_ne_zero_iff.mpr two_ne_zero_padic))).preimage continuous_subtype_val
    · obtain ⟨u, hu, hus⟩ := (mem_nhds_induced Subtype.val _ s).mp hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := 2))
      refine ⟨n, fun x hx => hus (hball ?_)⟩
      show dist (x : ℚ_[2]) 0 < ε
      rw [dist_zero_right]
      exact ((mem_span_twoInt_pow_iff n x).mp hx).trans_lt hn

attribute [local instance] isHuberRing_padic_two

theorem isRingOfIntegralElements_padicInt_two :
    (PadicInt.subring 2).IsRingOfIntegralElements := by
  refine ⟨?_, (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := ℤ_[2]) ℚ_[2]).mp inferInstance,
    ?_⟩
  · have hset : (PadicInt.subring 2 : Set ℚ_[2]) = Metric.closedBall 0 1 := by
      ext x; simp [PadicInt.mem_subring_iff]
    rw [hset]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  · rw [powerBounded_padic_two]

theorem isBounded_padicInt_two : TopologicalRing.IsBounded (PadicInt.subring 2 : Set ℚ_[2]) :=
  isBounded_of_norm_le_one fun _ hs => hs

theorem eq_zero_of_eq_mul {T : Type*} [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
    [T2Space T] {Tp : Subring T} (hb : TopologicalRing.IsBounded (Tp : Set T)) {ϖ : T}
    (htn : Tendsto (fun n : ℕ => ϖ ^ n) atTop (𝓝 0)) {a x : T} (ha : a ∈ Tp)
    (hx : x = ϖ * a * x) : x = 0 := by
  have hpow : ∀ n : ℕ, x = ϖ ^ n * a ^ n * x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc x = ϖ ^ n * a ^ n * x := ih
        _ = ϖ ^ n * a ^ n * (ϖ * a * x) := by rw [← hx]
        _ = ϖ ^ (n + 1) * a ^ (n + 1) * x := by ring
  by_contra hx0
  have hU : (fun y : T => y * x) ⁻¹' {x}ᶜ ∈ 𝓝 (0 : T) := by
    apply (continuous_mul_const x).continuousAt.preimage_mem_nhds
    rw [zero_mul]
    exact isOpen_compl_singleton.mem_nhds (Ne.symm hx0)
  obtain ⟨V, hV, hVU⟩ := hb _ hU
  obtain ⟨n, hn⟩ := (htn.eventually hV).exists
  exact hVU _ hn _ (pow_mem ha n) (hpow n).symm

theorem sub_div_one_sub_mul {K : Type*} [Field K] {b a x c : K} (hb : b ≠ 0)
    (hu : 1 - c * x / b ≠ 0) :
    b - c / (1 - c * x / b) * a = (1 - c * x / b)⁻¹ * (b - c * (a + x)) := by
  have h : (1 - c * x / b) * b = b - c * x := by field_simp
  rw [eq_inv_mul_iff_mul_eq₀ hu, mul_sub, h, ← mul_assoc, mul_div_cancel₀ _ hu]
  ring

theorem isUnit_two_prod : IsUnit (2 : ℚ_[2] × ℚ_[2]) :=
  Prod.isUnit_iff.2 ⟨isUnit_iff_ne_zero.2 two_ne_zero, isUnit_iff_ne_zero.2 two_ne_zero⟩

theorem tendsto_two_pow_prod :
    Tendsto (fun n : ℕ => (2 : ℚ_[2] × ℚ_[2]) ^ n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (2 : ℚ_[2]) ^ n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    have := Padic.norm_p_lt_one (p := 2)
    simpa using this
  exact h.prodMk_nhds h

noncomputable def prodPlus : Subring (ℚ_[2] × ℚ_[2]) :=
  (PadicInt.subring 2).prod (PadicInt.subring 2)

theorem exists_mem_adicSpectrum_not_vle_zero {T : Type*} [CommRing T] [TopologicalSpace T]
    [IsTopologicalRing T] [T2Space T] (Tp : Subring T) (hopen : IsOpen (Tp : Set T))
    (hb : TopologicalRing.IsBounded (Tp : Set T)) {ϖ : T} (hϖ : ϖ ∈ Tp) (hu : IsUnit ϖ)
    (htn : Tendsto (fun n : ℕ => ϖ ^ n) atTop (𝓝 0)) {e : T} (he : IsIdempotentElem e)
    (he0 : e ≠ 0) :
    ∃ y ∈ ValuativeRel.adicSpectrum Tp, ¬ @ValuativeRel.vle T _ y e 0 := by
  classical
  let S : Submonoid T :=
    { carrier := {x | ∃ a ∈ Tp, ∃ k : ℕ, x = e ^ k * (1 - ϖ * a)}
      one_mem' := ⟨0, Tp.zero_mem, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, k, rfl⟩ ⟨b, hb', l, rfl⟩
        exact ⟨a + b - ϖ * a * b,
          Tp.sub_mem (Tp.add_mem ha hb') (Tp.mul_mem (Tp.mul_mem hϖ ha) hb'), k + l, by ring⟩ }
  have hS0 : Disjoint ((⊥ : Ideal T) : Set T) S := by
    rw [Set.disjoint_left]
    rintro x hx ⟨a, ha, k, rfl⟩
    have h0 : e ^ k * (1 - ϖ * a) = 0 := (Submodule.mem_bot T).1 hx
    apply he0
    apply eq_zero_of_eq_mul hb htn ha
    have h1 : e ^ (k + 1) * (1 - ϖ * a) = 0 := by rw [pow_succ', mul_assoc, h0, mul_zero]
    rw [he.pow_succ_eq k] at h1
    linear_combination h1
  obtain ⟨P, hP, -, hPS⟩ := Ideal.exists_le_prime_disjoint ⊥ S hS0
  have hPS' : ∀ x ∈ S, x ∉ P := fun x hx hxP => Set.disjoint_left.1 hPS hxP hx
  have heP : e ∉ P := hPS' e ⟨0, Tp.zero_mem, 1, by simp⟩
  have h1P : ∀ a ∈ Tp, 1 - ϖ * a ∉ P := fun a ha => hPS' _ ⟨a, ha, 0, by simp⟩
  have hϖP : ϖ ∉ P := fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
  let K := FractionRing (T ⧸ P)
  let f : T →+* K := (algebraMap (T ⧸ P) K).comp (Ideal.Quotient.mk P)
  have hf : ∀ x, f x = 0 ↔ x ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (injective_iff_map_eq_zero' _).1 (IsFractionRing.injective (T ⧸ P) K) _
  have hfTp : ∀ x ∈ Tp, f x ∈ Tp.map f := fun x hx => Subring.mem_map.2 ⟨x, hx, rfl⟩
  let A : Subring K := Tp.map f
  have hϖA : f ϖ ∈ A := hfTp ϖ hϖ
  obtain ⟨B, hAB, hBn⟩ := Ideal.image_subset_nonunits_valuationSubring
    (Ideal.span {(⟨f ϖ, hϖA⟩ : A)}) (by
      intro htop
      have h1 : (1 : A) ∈ Ideal.span {(⟨f ϖ, hϖA⟩ : A)} := htop ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
      obtain ⟨a, ha, hac⟩ := Subring.mem_map.1 c.2
      apply h1P a ha
      rw [← hf, map_sub, map_one, map_mul, hac]
      have h2 := congrArg Subtype.val hc
      simp only [Subring.coe_mul, OneMemClass.coe_one] at h2
      linear_combination -h2)
  let w := B.valuation
  have hwϖ : w (f ϖ) < 1 := B.mem_nonunits_iff.1 (hBn ⟨_, Ideal.subset_span rfl, rfl⟩)
  have hϖB : f ϖ ∈ B := hAB hϖA
  have hfϖ0 : f ϖ ≠ 0 := fun h => hϖP ((hf ϖ).1 h)
  have hw0 : 0 < w (f ϖ) := (Valuation.pos_iff _).2 hfϖ0
  let Q : Ideal B :=
    { carrier := {b | ∀ n : ℕ, w (b : K) ≤ w (f ϖ) ^ n}
      zero_mem' := fun n => by
        show w 0 ≤ _
        rw [map_zero]
        exact zero_le
      add_mem' := fun {x y} hx hy n => (w.map_add (x : K) y).trans (max_le (hx n) (hy n))
      smul_mem' := fun c x hx n => by
        show w ((c : K) * x) ≤ _
        rw [map_mul]
        exact (mul_le_of_le_one_left zero_le (B.valuation_le_one c)).trans (hx n) }
  have hQ : Q.IsPrime := by
    refine Ideal.isPrime_iff.2 ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one]
      intro h
      have h1 : w 1 ≤ w (f ϖ) ^ 1 := h 1
      rw [map_one, pow_one] at h1
      exact not_le.2 hwϖ h1
    · intro x y hxy
      by_contra! H
      obtain ⟨hx, hy⟩ := H
      change ¬ ∀ n : ℕ, w (x : K) ≤ w (f ϖ) ^ n at hx
      simp only [not_forall, not_le] at hx
      obtain ⟨m, hm⟩ := hx
      apply hy
      intro n
      have h : w ((x : K) * y) ≤ w (f ϖ) ^ (n + m) := hxy (n + m)
      rw [map_mul, pow_add, mul_comm (w x)] at h
      have hx0 : 0 < w (x : K) := lt_of_le_of_lt zero_le hm
      exact le_of_mul_le_mul_right (h.trans (mul_le_mul_right hm.le _)) hx0
  let B' := B.ofPrime Q
  let w' := B'.valuation
  have hBB' : B ≤ B' := B.le_ofPrime Q
  have hBle : ∀ c ∈ B, w' c ≤ 1 := fun c hc => (B'.valuation_le_one_iff c).2 (hBB' hc)
  have hQ' : ∀ b : B, b ∈ Q ↔ w' (b : K) < 1 := by
    intro b
    rw [← B.idealOfLE_ofPrime Q]
    exact B'.valuation_lt_one_iff _
  have hw'ϖ : w' (f ϖ) = 1 := by
    apply (B.ofPrime_valuation_eq_one_iff_mem_primeCompl Q ⟨f ϖ, hϖB⟩).2
    intro h
    have h2 : w (f ϖ) ≤ w (f ϖ) ^ 2 := h 2
    exact not_lt.2 h2 (pow_lt_self_of_lt_one₀ hw0 hwϖ (by norm_num))
  have hfT : ∀ t : T, w' (f t) ≤ 1 := by
    intro t
    have hlim := htn.mul_const t
    rw [zero_mul] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (hopen.mem_nhds Tp.zero_mem)).exists
    have h1 : w' (f (ϖ ^ n * t)) ≤ 1 := hBle _ (hAB (hfTp _ hn))
    rwa [map_mul, map_pow, map_mul, map_pow, hw'ϖ, one_pow, one_mul] at h1
  let M : K → Prop := fun x => w' x < 1
  have hM0 : M 0 := by
    show w' 0 < 1
    rw [map_zero]
    exact zero_lt_one
  have hMadd : ∀ x y, M x → M y → M (x + y) := fun x y hx hy => w'.map_add_lt hx hy
  have hMmul : ∀ c x, w' c ≤ 1 → M x → M (c * x) := fun c x hc hx => by
    show w' (c * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hc) hx
  have hcof : ∀ z : K, ¬ M z → ∃ n : ℕ, w (f ϖ) ^ n < w z := by
    intro z hz
    by_contra! H
    have hzB : z ∈ B := (B.valuation_le_one_iff z).1 ((H 0).trans_eq (pow_zero _))
    exact hz ((hQ' ⟨z, hzB⟩).1 H)
  have hL1 : ∀ a b : T, w (f a) ≤ w (f b) → ∃ c ∈ B, M (f a - c * f b) := by
    intro a b h
    by_cases hb0 : f b = 0
    · refine ⟨0, B.zero_mem, ?_⟩
      rw [hb0, map_zero] at h
      have ha0 : f a = 0 := (Valuation.zero_iff _).1 (le_antisymm h zero_le)
      rw [ha0, zero_mul, sub_zero]
      exact hM0
    · refine ⟨f a / f b, (B.valuation_le_one_iff _).1 ?_, ?_⟩
      · rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hb0)]
        exact h
      · rw [div_mul_cancel₀ _ hb0, sub_self]
        exact hM0
  refine ⟨
    { vle := fun a b => ∃ c ∈ B, M (f a - c * f b)
      vle_total := by
        intro a b
        rcases le_total (w (f a)) (w (f b)) with h | h
        · exact Or.inl (hL1 _ _ h)
        · exact Or.inr (hL1 _ _ h)
      vle_trans := by
        intro z y x h1 h2
        obtain ⟨c, hc, h1⟩ := h1
        obtain ⟨d, hd, h2⟩ := h2
        refine ⟨c * d, mul_mem hc hd, ?_⟩
        have h3 := hMadd _ _ h1 (hMmul c _ (hBle c hc) h2)
        convert h3 using 1
        ring
      vle_add := by
        intro x y z h1 h2
        obtain ⟨c, hc, h1⟩ := h1
        obtain ⟨d, hd, h2⟩ := h2
        refine ⟨c + d, add_mem hc hd, ?_⟩
        convert hMadd _ _ h1 h2 using 1
        rw [map_add]
        ring
      mul_vle_mul_left := by
        intro x y h z
        obtain ⟨c, hc, h⟩ := h
        refine ⟨c, hc, ?_⟩
        convert hMmul (f z) _ (hfT z) h using 1
        rw [map_mul, map_mul]
        ring
      vle_mul_cancel := by
        intro x y z hz h
        obtain ⟨c, hc, h⟩ := h
        have hz' : ¬ M (f z) := fun hM =>
          hz ⟨0, B.zero_mem, by rw [map_zero, mul_zero, sub_zero]; exact hM⟩
        have hz1 : w' (f z) = 1 := le_antisymm (hfT z) (not_lt.1 hz')
        have hz0 : f z ≠ 0 := fun h0 => by
          rw [h0, map_zero] at hz1
          exact zero_ne_one hz1
        refine ⟨c, hc, ?_⟩
        have h3 := hMmul (f z)⁻¹ _ (by rw [map_inv₀, hz1, inv_one]) h
        convert h3 using 1
        have h4 : f x * f z - c * (f y * f z) = (f x - c * f y) * f z := by ring
        rw [map_mul, map_mul, h4, mul_comm (f z)⁻¹, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
      not_vle_one_zero := by
        rintro ⟨c, -, h⟩
        rw [map_one, map_zero, mul_zero, sub_zero] at h
        exact lt_irrefl _ (h.trans_eq (map_one w').symm)
      vle_mul_comm := by
        intro x y
        refine ⟨1, B.one_mem, ?_⟩
        rw [map_mul, map_mul, one_mul, mul_comm, sub_self]
        exact hM0 }, ⟨?_, ?_⟩, ?_⟩
  ·
    intro b
    rw [isOpen_iff_forall_mem_open]
    intro a ha
    change ¬ ∃ c ∈ B, M (f b - c * f a) at ha
    by_cases hb : M (f b)
    · exact absurd ⟨0, B.zero_mem, by rw [zero_mul, sub_zero]; exact hb⟩ ha
    obtain ⟨n, hn⟩ := hcof _ hb
    have hfb0 : f b ≠ 0 := fun h => hb (by rw [h]; exact hM0)
    refine ⟨{z | (↑hu.unit⁻¹ : T) ^ n * (z - a) ∈ Tp}, ?_, ?_, ?_⟩
    · intro z hz hvz
      change ∃ c ∈ B, M (f b - c * f z) at hvz
      obtain ⟨c, hc, h⟩ := hvz
      apply ha
      obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Tp, z = a + ϖ ^ n * t := by
        refine ⟨_, hz, ?_⟩
        rw [← mul_assoc, ← mul_pow, hu.mul_val_inv, one_pow, one_mul]
        ring
      set r := c * f (ϖ ^ n * t) / f b with hr_def
      have hr : w r < 1 := by
        rw [hr_def, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 hfb0)]
        simp only [map_mul, map_pow]
        have h1 : w c ≤ 1 := (B.valuation_le_one_iff c).2 hc
        have h2 : w (f t) ≤ 1 := (B.valuation_le_one_iff _).2 (hAB (hfTp t ht))
        calc w c * (w (f ϖ) ^ n * w (f t)) ≤ 1 * (w (f ϖ) ^ n * 1) :=
              mul_le_mul' h1 (mul_le_mul' le_rfl h2)
          _ = w (f ϖ) ^ n := by rw [one_mul, mul_one]
          _ < w (f b) := hn
      have hu1 : w (1 - r) = 1 := w.map_one_sub_of_lt hr
      have hu0 : 1 - r ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hu1
        exact zero_ne_one hu1
      refine ⟨c / (1 - r), (B.valuation_le_one_iff _).1 ?_, ?_⟩
      · rw [map_div₀, hu1, div_one]
        exact (B.valuation_le_one_iff c).2 hc
      · have hinv : w' (1 - r)⁻¹ ≤ 1 :=
          hBle _ ((B.valuation_le_one_iff _).1 (by rw [map_inv₀, hu1, inv_one]))
        have h3 := hMmul _ _ hinv h
        rw [map_add] at h3
        rw [hr_def] at hu0 h3 ⊢
        rwa [sub_div_one_sub_mul hfb0 hu0]
    · exact hopen.preimage (continuous_const.mul (continuous_id.sub continuous_const))
    · show _ ∈ Tp
      rw [sub_self, mul_zero]
      exact Tp.zero_mem
  · intro t ht
    exact ⟨f t, hAB (hfTp t ht), by rw [map_one, mul_one, sub_self]; exact hM0⟩
  · rintro ⟨c, -, h⟩
    have hfe : f e = 1 :=
      (IsIdempotentElem.iff_eq_zero_or_one.1 (he.map f)).resolve_left
        fun h0 => heP ((hf e).1 h0)
    rw [map_zero, mul_zero, sub_zero, hfe] at h
    exact lt_irrefl _ (h.trans_eq (map_one w').symm)

theorem isZariskiClosedEmbedding_snd_padic_two :
    AlgHom.IsZariskiClosedEmbedding
      (Ideal.span {((1 : ℚ_[2]), (0 : ℚ_[2]))}) prodPlus (PadicInt.subring 2)
      (AlgHom.snd ℤ_[2] ℚ_[2] ℚ_[2]) where
  continuous := continuous_snd
  map_plus := fun _ hx => hx.2
  isRingOfIntegralElements := isRingOfIntegralElements_padicInt_two
  bounded := isBounded_padicInt_two
  vanish := fun y _ x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    have h0 : AlgHom.snd ℤ_[2] ℚ_[2] ℚ_[2] (c * ((1 : ℚ_[2]), (0 : ℚ_[2]))) = 0 := by simp
    rw [h0]
    exact @ValuativeRel.vle_refl ℚ_[2] _ y 0
  universal := by
    intro T _ _ _ _ _ _ _ Tp hTp hTb ψ hψ hψp hvan
    have he : ψ ((1 : ℚ_[2]), (0 : ℚ_[2])) = 0 := by
      by_contra h
      have hϖ : ψ 2 ∈ Tp := hψp 2 (by
        have h2 := prodPlus.add_mem prodPlus.one_mem prodPlus.one_mem
        rwa [one_add_one_eq_two] at h2)
      have htn : Tendsto (fun n : ℕ => ψ 2 ^ n) atTop (𝓝 0) := by
        have := (hψ.tendsto 0).comp tendsto_two_pow_prod
        rw [map_zero] at this
        refine this.congr fun n => ?_
        simp
      have hid : IsIdempotentElem (ψ ((1 : ℚ_[2]), (0 : ℚ_[2]))) :=
        IsIdempotentElem.map (by ext <;> simp) ψ
      obtain ⟨y, hy, hne⟩ := exists_mem_adicSpectrum_not_vle_zero Tp hTp.1 hTb hϖ
        (isUnit_two_prod.map ψ) htn hid h
      exact hne (hvan y hy _ (Ideal.subset_span rfl))
    have hkey : ∀ a b : ℚ_[2], ψ (a, b) = ψ (b, b) := by
      intro a b
      have h : ((a, b) : ℚ_[2] × ℚ_[2]) = (b, b) + (a - b, a - b) * (1, 0) := by
        ext <;> simp
      rw [h, map_add, map_mul, he, mul_zero, add_zero]
    let χ : ℚ_[2] →ₐ[ℤ_[2]] T :=
      ψ.comp ((AlgHom.id ℤ_[2] ℚ_[2]).prod (AlgHom.id ℤ_[2] ℚ_[2]))
    have hχ : ∀ s, χ s = ψ (s, s) := fun _ => rfl
    refine ⟨χ, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact hψ.comp (continuous_id.prodMk continuous_id)
    · intro s hs
      rw [hχ]
      exact hψp _ ⟨hs, hs⟩
    · ext ⟨a, b⟩
      rw [AlgHom.comp_apply, hχ, hkey a b]
      rfl
    · rintro χ' ⟨-, -, hc⟩
      ext s
      rw [hχ, ← hc]
      rfl

end Padic

end ZariskiClosedEmbeddingWidening
