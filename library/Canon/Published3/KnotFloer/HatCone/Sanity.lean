/-
Tests for the maps of the surgery mapping cone of the hat version.
-/
import Canon.KnotFloer.MappingCone.Sanity
import Canon.Lemmas.FurtherTheory.KnotFloer.OneGenerator
import Canon.Published3.KnotFloer.HatComplex.Sanity
import Canon.Published3.KnotFloer.HatCone

/-!
# Tests for the maps of the surgery mapping cone of the hat version

* The maps `v̂ₛ` and `ĥₛ` are the restrictions of `vₛ` and `hₛ`.
* For the right-handed trefoil `v̂₁` is not zero on homology while `v̂₀` is, so that `ν = 1`.
* The component of `D̂ a` with the label `n` is `v̂ (a n) + ĥ (a (n - 1))`, and `D̂` is a chain map.
* For a surgery with a positive coefficient on the unknot, whose result is a lens space, `D̂` is
  surjective and its kernel has dimension one.
-/

noncomputable section

namespace Published3.KnotFloer.HatConeSanity

open _root_.KnotFloer FloerAnalysis Finsupp FurtherTheory.SurgeryCone DirectSum

variable {G : Type*} (C : KnotComplex G) (e : FlipEquivalence C) (i p q : ℤ)

/-- The map `v̂ₛ` is the restriction of `vₛ`. -/
theorem projection_hatVerticalMap (s : ℤ) (a : (hatAComplex C s).Chain) :
    projection LinearMap.id _ _ ((hatVerticalMap C s).1 a) =
      (verticalMap C s).1 (projection LinearMap.id _ _ a) :=
  (isHatRegion_hookRegion s).projection_hatRestriction (isUpperSet_aRegion s) isUpperSet_bRegion
    isHatRegion_column (verticalMap C s).2 a

/-- The map `ĥₛ` is the restriction of `hₛ`, which ends in the canonical equivalence. -/
theorem projection_hatHorizontalMap (_he : FurtherNotions.KnotFloer.IsCanonicalFlip C e.1) (s : ℤ)
    (a : (hatAComplex C s).Chain) : projection LinearMap.id _ _ ((hatHorizontalMap C s e).1 a) =
      (horizontalMap C s e).1 (projection LinearMap.id _ _ a) :=
  (isHatRegion_hookRegion s).projection_hatRestriction (isUpperSet_aRegion s)
    isUpperSet_bRegion isHatRegion_column (horizontalMap C s e).2 a

/-- The components of a map of direct sums that sends `a` with the label `n` to `f a` with the label
`n` plus `g a` with the label `n + step`. -/
theorem toModule_apply {R N : Type*} {M : ℤ → Type*} [Ring R] [AddCommGroup N] [Module R N]
    [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)] (f g : ∀ n, M n →ₗ[R] N) (step : ℤ)
    (a : ⨁ n, M n) (n : ℤ) :
    DirectSum.toModule R ℤ (⨁ _ : ℤ, N) (fun n => DirectSum.lof R ℤ (fun _ => N) n ∘ₗ f n +
      DirectSum.lof R ℤ (fun _ => N) (n + step) ∘ₗ g n) a n =
        f n (a n) + g (n - step) (a (n - step)) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, DirectSum.add_apply, ha, hb]
    simp only [DirectSum.add_apply, map_add]
    abel
  | of m a =>
    rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.add_apply, DirectSum.add_apply]
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
    congr 1
    · rcases eq_or_ne n m with rfl | hn
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hn, DirectSum.of_eq_of_ne _ _ _ hn, map_zero]
    · rcases eq_or_ne (n - step) m with rfl | hn
      · rw [DirectSum.of_eq_same, sub_add_cancel, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hn, map_zero, DirectSum.of_eq_of_ne]
        omega

/-- The component of `D̂ a` with the label `n`. -/
theorem hatConeMap_apply (a : ⨁ n : ℤ, (hatAComplex C ((i + p * n) / q)).Chain) (n : ℤ) :
    hatConeMap C e i p q a n = (hatVerticalMap C ((i + p * n) / q)).1 (a n) +
      (hatHorizontalMap C ((i + p * (n - 1)) / q) e).1 (a (n - 1)) :=
  toModule_apply (fun n => (hatVerticalMap C ((i + p * n) / q)).1)
    (fun n => (hatHorizontalMap C ((i + p * n) / q) e).1) 1 a n

/-- The map `D̂` commutes with the differentials of the direct sums. -/
theorem hatConeMap_comp_differential :
    hatConeMap C e i p q ∘ₗ
        DirectSum.lmap (fun n => (hatAComplex C ((i + p * n) / q)).differential) =
      DirectSum.lmap (fun _ => (hatBComplex C).differential) ∘ₗ hatConeMap C e i p q := by
  refine LinearMap.ext fun a => DFinsupp.ext fun n => ?_
  have h1 := LinearMap.congr_fun (hatVerticalMap C ((i + p * n) / q)).2.1 (a n)
  have h2 := LinearMap.congr_fun (hatHorizontalMap C ((i + p * (n - 1)) / q) e).2.1 (a (n - 1))
  refine (hatConeMap_apply C e i p q _ n).trans ((congrArg₂ (· + ·) h1 h2).trans ?_)
  refine (map_add (hatBComplex C).differential _ _).symm.trans ?_
  exact congrArg (hatBComplex C).differential (hatConeMap_apply C e i p q a n).symm

/-- The map `v̂ₛ` is the projection onto `B̂ = C{i = 0}`. -/
theorem hatVerticalMap_eq (s : ℤ) :
    (hatVerticalMap C s).1 = projection LinearMap.id _ _ := by
  refine Finsupp.lhom_ext fun p c => ?_
  rw [← smul_single_one, map_smul, map_smul]
  refine congrArg (c • ·) (Finsupp.ext fun q => ?_)
  have hp := (isHatRegion_hookRegion s).regionBasis_subset C.alexander p.2
  have hq := isHatRegion_column.regionBasis_subset C.alexander q.2
  refine (hatRestriction_apply_single _ p hp q hq).trans ?_
  exact (projection_apply_single _ _ _ _ _).trans
    (projection_apply_single LinearMap.id _ _ p q).symm

/-- The image of `v̂ₛ` is the level `s` of the filtration of `B̂` by the knot. -/
theorem exists_hatVerticalMap_eq_iff {G : Type} (C : KnotComplex G) (s : ℤ)
    (b : (hatBComplex C).Chain) :
    (∃ a, (hatVerticalMap C s).1 a = b) ↔
      ∀ p ∈ b.support, (Published2.KnotComplex.column C).level p ≤ s := by
  have key (p : (hatBComplex C).basis) : (Published2.KnotComplex.column C).level p ≤ s ↔
      p.1 ∈ regionBasis C.alexander (hookRegion s) := by
    obtain ⟨⟨x, a⟩, ha⟩ := p
    obtain rfl : a = 0 := ha
    simp only [Published2.KnotComplex.column, regionBasis, hookRegion, Set.mem_ofPred_eq]
    omega
  rw [hatVerticalMap_eq]
  constructor
  · rintro ⟨a, rfl⟩ p hp
    by_contra h
    rw [mem_support_iff] at hp
    exact hp (projection_id_apply_of_notMem _ _ _ _ fun h' => h ((key p).2 h'))
  · refine fun h => ⟨projection LinearMap.id _ _ b, Finsupp.ext fun p => ?_⟩
    by_cases hp : p.1 ∈ regionBasis C.alexander (hookRegion s)
    · exact (projection_id_apply_of_mem _ _ _ p hp).trans
        (projection_id_apply_of_mem _ _ b ⟨p.1, hp⟩ p.2)
    · rw [projection_id_apply_of_notMem _ _ _ _ hp]
      by_contra hne
      exact hp ((key p).1 (h p (mem_support_iff.2 (Ne.symm hne))))

/-- For the trefoil `v̂₀` is zero on homology. -/
theorem hatVerticalMap_trefoil_zero (a : (hatAComplex trefoilComplex 0).Chain)
    (ha : (hatAComplex trefoilComplex 0).differential a = 0) :
    ∃ b, (hatBComplex trefoilComplex).differential b = (hatVerticalMap trefoilComplex 0).1 a := by
  refine HatComplexSanity.hatBComplex_trefoil_boundary _ ?_
    ((exists_hatVerticalMap_eq_iff trefoilComplex 0 _).1 ⟨a, rfl⟩)
  have h := LinearMap.congr_fun (hatVerticalMap trefoilComplex 0).2.1 a
  simp only [LinearMap.comp_apply, ha, map_zero] at h
  exact h.symm

/-- For the trefoil `v̂₁` is not zero on homology. -/
theorem hatVerticalMap_trefoil_one : ∃ a, (hatAComplex trefoilComplex 1).differential a = 0 ∧
    ∀ b, (hatBComplex trefoilComplex).differential b ≠ (hatVerticalMap trefoilComplex 1).1 a := by
  have h0 : ((0 : Fin 3), (0 : ℤ)) ∈ regionBasis trefoilComplex.alexander (hookRegion 1) := by
    simp [regionBasis, hookRegion, trefoilComplex]
  refine ⟨single ⟨_, h0⟩ 1, Finsupp.ext fun p => ?_, fun b hb => ?_⟩
  · rw [projection_apply_single, infinityDifferential_trefoil]
    rfl
  · refine HatComplexSanity.hatBComplex_trefoil_generator.2 b (hb.trans (Finsupp.ext fun p => ?_))
    rw [hatVerticalMap_eq, projection_apply_single, LinearMap.id_apply]
    exact single_apply_left Subtype.val_injective
      (⟨(0, 0), rfl⟩ : (hatBComplex trefoilComplex).basis) p 1

section Unknot

/-- The basis element of `Âₛ` for the unknot. -/
def unknotElement (s : ℤ) : (hatAComplex unknotComplex s).basis :=
  ⟨((), min 0 s), by
    simp only [regionBasis, hookRegion, unknotComplex, Set.mem_ofPred_eq, Pi.zero_apply]
    omega⟩

theorem eq_unknotElement {s : ℤ} (p : (hatAComplex unknotComplex s).basis) :
    p = unknotElement s := by
  obtain ⟨⟨x, a⟩, hp⟩ := p
  simp only [regionBasis, hookRegion, unknotComplex, Set.mem_ofPred_eq, Pi.zero_apply] at hp
  exact Subtype.ext (Prod.ext rfl (show a = min 0 s by omega))

/-- For the unknot `v̂ₛ` is an isomorphism for `s ≥ 0` and zero for `s < 0`. -/
theorem hatVerticalMap_unknot (s : ℤ) (a : (hatAComplex unknotComplex s).Chain) :
    (hatVerticalMap unknotComplex s).1 a ⟨((), 0), rfl⟩ =
      if 0 ≤ s then a (unknotElement s) else 0 := by
  rw [hatVerticalMap_eq]
  split_ifs with h
  · have h1 : (((), 0) : Unit × ℤ) ∈ regionBasis unknotComplex.alexander (hookRegion s) := by
      simp only [regionBasis, hookRegion, unknotComplex, Set.mem_ofPred_eq, Pi.zero_apply]
      omega
    exact (projection_id_apply_of_mem _ _ a ⟨((), 0), rfl⟩ h1).trans
      (congrArg a (eq_unknotElement _))
  · refine projection_id_apply_of_notMem _ _ a ⟨((), 0), rfl⟩ fun h1 => h ?_
    simp only [regionBasis, hookRegion, unknotComplex, Set.mem_ofPred_eq, Pi.zero_apply] at h1
    omega

/-- For the unknot `ĥₛ` is an isomorphism for `s ≤ 0` and zero for `s > 0`. -/
theorem hatHorizontalMap_unknot (e : FlipEquivalence unknotComplex) (s : ℤ)
    (a : (hatAComplex unknotComplex s).Chain) :
    (hatHorizontalMap unknotComplex s e).1 a ⟨((), 0), rfl⟩ =
      if s ≤ 0 then a (unknotElement s) else 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    refine (DFunLike.congr_fun (map_add (hatHorizontalMap unknotComplex s e).1 a b) _).trans ?_
    refine (congrArg₂ (· + ·) ha hb).trans ?_
    split_ifs
    · rfl
    · rfl
  | single p c =>
    obtain rfl := eq_unknotElement p
    have hp := (isHatRegion_hookRegion s).regionBasis_subset _ (unknotElement s).2
    have h0 : (((), 0) : Unit × ℤ) ∈ (bComplex unknotComplex).basis := le_refl (0 : ℤ)
    have h := MappingConeTests.horizontalMap_single unknotComplex s e () (min 0 s) hp
    rw [← smul_single_one, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, single_eq_same]
    have h1 := hatRestriction_apply_single (horizontalMap unknotComplex s e).1 (unknotElement s) hp
      (⟨((), 0), rfl⟩ : (hatBComplex unknotComplex).basis) h0
    refine (congrArg (c • ·) h1).trans ?_
    split_ifs with hs
    · have h2 : (((), min 0 s - s) : Unit × ℤ) ∈ (bComplex' unknotComplex).basis := by
        simp only [regionBasis, bRegion', unknotComplex, Set.mem_ofPred_eq, Pi.zero_apply]
        omega
      have h3 : (((), min 0 s - s) : Unit × ℤ) ∈ (bComplex unknotComplex).basis := by
        simp only [regionBasis, bRegion, Set.mem_ofPred_eq]
        omega
      have h4 := (h.1 h2).trans (flip_single_of_unique rfl rfl e ⟨_, h2⟩ h3)
      have h5 : (⟨((), 0), h0⟩ : (bComplex unknotComplex).basis) = ⟨((), min 0 s - s), h3⟩ :=
        Subtype.ext (Prod.ext rfl (show 0 = min 0 s - s by omega))
      exact congrArg (c • ·) ((DFunLike.congr_fun h4 _).trans (by rw [h5, single_eq_same]))
    · have h2 := h.2 (by simp only [unknotComplex, Pi.zero_apply]; omega)
      exact (congrArg (c • ·) (DFunLike.congr_fun h2 _)).trans (smul_zero c)

/-- For the unknot `ĥ₀` is not zero. -/
theorem hatHorizontalMap_unknot_ne_zero (e : FlipEquivalence unknotComplex) :
    (hatHorizontalMap unknotComplex 0 e).1 ≠ 0 := fun h => by
  have h1 := hatHorizontalMap_unknot e 0 (single (unknotElement 0) 1)
  rw [h, if_pos le_rfl, single_eq_same] at h1
  exact zero_ne_one h1

/-- A chain of the sum of the complexes `Âₛ` for the unknot: its components with the labels from `u`
to `v` are `c`. -/
def unknotChain (u v : ℤ) (c : ZMod 2) :
    ⨁ n : ℤ, (hatAComplex unknotComplex ((i + p * n) / q)).Chain :=
  DFinsupp.mk (Finset.Icc u v) fun _ => single (unknotElement _) c

theorem unknotChain_apply (u v : ℤ) (c : ZMod 2) (m : ℤ) :
    unknotChain i p q u v c m (unknotElement _) = if u ≤ m ∧ m ≤ v then c else 0 := by
  have h : unknotChain i p q u v c m =
      if m ∈ Finset.Icc u v then single (unknotElement _) c else 0 := DFinsupp.mk_apply
  rw [h]
  by_cases h1 : m ∈ Finset.Icc u v
  · rw [if_pos h1, if_pos (Finset.mem_Icc.1 h1), single_eq_same]
  · rw [if_neg h1, if_neg (mt Finset.mem_Icc.2 h1), Finsupp.zero_apply]

/-- The components of `D̂` for the unknot. -/
theorem hatConeMap_unknot_apply (e : FlipEquivalence unknotComplex)
    (a : ⨁ n : ℤ, (hatAComplex unknotComplex ((i + p * n) / q)).Chain) (n : ℤ) :
    hatConeMap unknotComplex e i p q a n ⟨((), 0), rfl⟩ =
      (if 0 ≤ (i + p * n) / q then a n (unknotElement _) else 0) +
        if (i + p * (n - 1)) / q ≤ 0 then a (n - 1) (unknotElement _) else 0 :=
  (DFunLike.congr_fun (hatConeMap_apply unknotComplex e i p q a n) _).trans
    (congrArg₂ (· + ·) (hatVerticalMap_unknot _ _) (hatHorizontalMap_unknot e _ _))

/-- For a positive coefficient the indices grow with the labels. -/
theorem exists_labels (hp : 0 < p) (hq : 0 < q) : ∃ N M : ℤ, N ≤ M ∧ ∀ n : ℤ,
    (0 ≤ (i + p * n) / q ↔ N ≤ n) ∧ ((i + p * (n - 1)) / q ≤ 0 ↔ n ≤ M) := by
  refine ⟨-(i / p), -((i - q) / p), neg_le_neg (Int.ediv_le_ediv hp (by omega)), fun n => ⟨?_, ?_⟩⟩
  · rw [Int.le_ediv_iff_mul_le hq, zero_mul, neg_le, Int.le_ediv_iff_mul_le hp]
    constructor <;> intro h <;> linarith
  · rw [← not_iff_not, not_le, not_le, ← Int.add_one_le_iff, zero_add, Int.le_ediv_iff_mul_le hq,
      one_mul, ← Int.add_one_le_iff, ← le_sub_iff_add_le, neg_le, Int.le_ediv_iff_mul_le hp]
    constructor <;> intro h <;> linarith

/-- For a surgery with a positive coefficient on the unknot, whose result is a lens space, the map
`D̂` is surjective. -/
theorem hatConeMap_unknot_surjective (e : FlipEquivalence unknotComplex) (hp : 0 < p) (hq : 0 < q) :
    Function.Surjective (hatConeMap unknotComplex e i p q) := by
  obtain ⟨N, M, hNM, h⟩ := exists_labels i p q hp hq
  intro b
  induction b using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add b b' hb hb' =>
    obtain ⟨a, rfl⟩ := hb
    obtain ⟨a', rfl⟩ := hb'
    exact ⟨a + a', map_add _ _ _⟩
  | of n b =>
    refine ⟨if n ≤ M then unknotChain i p q (min N n - 1) (n - 1) (b ⟨((), 0), rfl⟩)
      else unknotChain i p q n n (b ⟨((), 0), rfl⟩), DFinsupp.ext fun m => Finsupp.ext fun r => ?_⟩
    obtain ⟨⟨⟨⟩, a⟩, hr⟩ := r
    obtain rfl : a = 0 := hr
    refine (hatConeMap_unknot_apply i p q e _ m).trans ?_
    rw [if_congr (h m).1 rfl rfl, if_congr (h m).2 rfl rfl]
    have hb : DirectSum.of (fun _ : ℤ => (hatBComplex unknotComplex).Chain) n b m ⟨((), 0), rfl⟩ =
        if m = n then b ⟨((), 0), rfl⟩ else 0 := by
      split_ifs with hm
      · rw [hm, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hm, Finsupp.zero_apply]
    refine Eq.trans ?_ hb.symm
    by_cases hn : n ≤ M
    · rw [if_pos hn, unknotChain_apply, unknotChain_apply]
      split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]
    · rw [if_neg hn, unknotChain_apply, unknotChain_apply]
      split_ifs <;> first | omega | simp

/-- The kernel of `D̂` has dimension one then, like the hat Heegaard Floer homology of a lens space
in each structure. -/
theorem finrank_ker_hatConeMap_unknot (e : FlipEquivalence unknotComplex) (hp : 0 < p)
    (hq : 0 < q) :
    Module.finrank (ZMod 2) (LinearMap.ker (hatConeMap unknotComplex e i p q)) = 1 := by
  obtain ⟨N, M, hNM, h⟩ := exists_labels i p q hp hq
  have happly (a : ⨁ n : ℤ, (hatAComplex unknotComplex ((i + p * n) / q)).Chain) (m : ℤ) :
      hatConeMap unknotComplex e i p q a m ⟨((), 0), rfl⟩ =
        (if N ≤ m then a m (unknotElement _) else 0) +
          if m ≤ M then a (m - 1) (unknotElement _) else 0 := by
    rw [hatConeMap_unknot_apply, if_congr (h m).1 rfl rfl, if_congr (h m).2 rfl rfl]
  have hmem : unknotChain i p q (N - 1) M 1 ∈
      LinearMap.ker (hatConeMap unknotComplex e i p q) := by
    refine DFinsupp.ext fun m => Finsupp.ext fun r => ?_
    obtain ⟨⟨⟨⟩, a⟩, hr⟩ := r
    obtain rfl : a = 0 := hr
    refine (happly _ m).trans ?_
    rw [unknotChain_apply, unknotChain_apply]
    split_ifs <;> first | omega | rfl
  have hbij : Function.Bijective (LinearMap.toSpanSingleton (ZMod 2)
      (LinearMap.ker (hatConeMap unknotComplex e i p q)) ⟨_, hmem⟩) := by
    have hc (c : ZMod 2) (m : ℤ) : (c • unknotChain i p q (N - 1) M 1) m (unknotElement _) =
        if N - 1 ≤ m ∧ m ≤ M then c else 0 :=
      (congrArg (c • ·) (unknotChain_apply i p q (N - 1) M 1 m)).trans (by split_ifs <;> simp)
    refine ⟨fun c d h => ?_, fun w => ⟨w.1 M (unknotElement _),
      Subtype.ext (DFinsupp.ext fun m => Finsupp.ext fun r => ?_)⟩⟩
    · have h1 := congrArg (fun w => w.1 M (unknotElement _)) h
      have hM : N - 1 ≤ M ∧ M ≤ M := ⟨by omega, le_rfl⟩
      exact ((if_pos hM).symm.trans (hc c M).symm).trans (h1.trans ((hc d M).trans (if_pos hM)))
    · obtain rfl := eq_unknotElement r
      refine (hc _ m).trans ?_
      have hw (m : ℤ) : (if N ≤ m then w.1 m (unknotElement _) else 0) +
          (if m ≤ M then w.1 (m - 1) (unknotElement _) else 0) = 0 :=
        (happly w.1 m).symm.trans
          (congrArg (fun b => b m ⟨((), 0), rfl⟩) (LinearMap.mem_ker.1 w.2))
      obtain ⟨α, hα⟩ : ∃ α : ℤ → ZMod 2, ∀ m, w.1 m (unknotElement _) = α m := ⟨_, fun _ => rfl⟩
      simp only [hα] at hw ⊢
      have key (k : ℕ) (hk : N - 1 ≤ M - k) : α (M - k) = α M := by
        induction k with
        | zero => rw [Nat.cast_zero, sub_zero]
        | succ k ih =>
          have h2 := hw (M - k)
          rw [if_pos (by push_cast at hk; omega), if_pos (by omega)] at h2
          rw [← ih (by push_cast at hk; omega), CharTwo.add_eq_zero.1 h2, Nat.cast_succ, sub_sub]
      split_ifs with hm
      · rw [← key (M - m).toNat (by omega), Int.toNat_of_nonneg (by omega), sub_sub_cancel]
        rfl
      · rcases lt_or_ge M m with h2 | h2
        · have h3 := hw m
          rw [if_pos (by omega), if_neg (by omega), add_zero] at h3
          exact h3.symm
        · have h3 := hw (m + 1)
          rw [if_neg (by omega), if_pos (by omega), zero_add, add_sub_cancel_right] at h3
          exact h3.symm
  exact (LinearEquiv.ofBijective _ hbij).finrank_eq.symm.trans (Module.finrank_self _)

end Unknot

end Published3.KnotFloer.HatConeSanity

end
