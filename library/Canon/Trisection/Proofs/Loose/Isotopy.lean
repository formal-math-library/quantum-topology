/-
The markings along an isotopy of the curves of one colour.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy
import Canon.Trisection.Proofs.Loose.Nearby
import Canon.Trisection.Proofs.Loose.Transform

/-!
# Isotopies of one colour

Two loose systems have related markings when the curves of one colour of the second are carried
from those of the first by a smooth family of disjoint curves, or by an isotopy of the surface.
Nothing is asked of the systems in between.

## Main results

* `HandleCalculus.markingsRelated_of_family`.
* `HandleCalculus.markingsRelated_of_isotopy`, `HandleCalculus.IsMarkingOf.related_of_isotopy`.
-/

open Set Function Filter Canon Canon.CodeValue
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

variable {I : Type*} {F : Type} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [Finite I]
  {col : I → Fin 3} {γ γ' : I → SimpleClosedCurve (𝓡 2) F} {c : Fin 3}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [Finite I] in
/-- A system that has the other colours of a loose one is loose when each curve of the colour `c`
is transverse to them and off their corners and these curves are disjoint. -/
theorem IsLooseSystem.of_colour (hl : IsLooseSystem col γ) {g : I → SimpleClosedCurve (𝓡 2) F}
    (hg : ∀ j, col j ≠ c → g j = γ j)
    (hd : ∀ j k, col j = c → col k = c → j ≠ k → Disjoint (g j).range (g k).range)
    (ht : ∀ j k, col j = c → col k ≠ c → (g j).IsTransverse (γ k))
    (hc : ∀ j, col j = c → Disjoint (g j).range (otherCorners col γ j)) :
    IsLooseSystem col g := by
  have hkey : ∀ j k m, col j = c → col j ≠ col k → col k ≠ col m → col m ≠ col j → ∀ z,
      z ∈ (g j).range → z ∈ (g k).range → z ∉ (g m).range := by
    intro j k m hj h1 h2 h3 z hzj hzk hzm
    rw [hg k (fun h => h1 (hj.trans h.symm))] at hzk
    rw [hg m (fun h => h3 (h.trans hj.symm))] at hzm
    exact disjoint_left.1 (hc j hj) hzj ⟨k, m, Ne.symm h1, h3, h2, hzk, hzm⟩
  refine ⟨fun j k hjk hne => ?_, fun j k hjk => ?_, fun j k m h1 h2 h3 z hzj hzk hzm => ?_⟩
  · by_cases hj : col j = c
    · exact hd j k hj (hjk.symm.trans hj) hne
    · rw [hg j hj, hg k (hjk ▸ hj)]
      exact hl.disjoint j k hjk hne
  · by_cases hj : col j = c
    · rw [hg k fun h => hjk (hj.trans h.symm)]
      exact ht j k hj fun h => hjk (hj.trans h.symm)
    by_cases hk : col k = c
    · rw [hg j hj]
      exact (ht k j hk hj).symm
    · rw [hg j hj, hg k hk]
      exact hl.transverse j k hjk
  · by_cases hj : col j = c
    · exact hkey j k m hj h1 h2 h3 z hzj hzk hzm
    by_cases hk : col k = c
    · exact hkey k m j hk h2 h3 h1 z hzk hzm hzj
    by_cases hm : col m = c
    · exact hkey m j k hm h3 h1 h2 z hzm hzj hzk
    rw [hg j hj] at hzj
    rw [hg k hk] at hzk
    rw [hg m hm] at hzm
    exact hl.noTriple j k m h1 h2 h3 z hzj hzk hzm

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] [Finite I] in
/-- The curves of one colour of a loose system miss the corners of the others. -/
theorem IsLooseSystem.disjoint_otherCorners (hl : IsLooseSystem col γ) (j : I) :
    Disjoint (γ j).range (otherCorners col γ j) :=
  disjoint_left.2 fun z hz ⟨k, m, hk, hm, hkm, hzk, hzm⟩ =>
    hl.noTriple j k m (Ne.symm hk) hkm hm z hz hzk hzm

/-- Loose systems with the same other colours, whose curves of one colour are near the cores of
disjoint bands, have related markings. -/
theorem exists_markingsRelated_colour (o : ManifoldOrientation (𝓡 2) F) {f : I → ℝ × ℝ → F}
    (hf : ∀ i, col i = c → IsAnnularBand (𝓡 2) (f i))
    (hfd : ∀ i j, col i = c → col j = c → i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)))
    {γ₀ : I → SimpleClosedCurve (𝓡 2) F} (h₀ : IsLooseSystem col γ₀) :
    ∃ δ > 0, δ ≤ 1 / 8 ∧ ∀ γ γ' : I → SimpleClosedCurve (𝓡 2) F, IsLooseSystem col γ →
      IsLooseSystem col γ' → (∀ j, col j ≠ c → γ j = γ₀ j ∧ γ' j = γ₀ j) →
      (∀ j, col j = c → IsNearCore (f j) δ (γ j) ∧ IsNearCore (f j) δ (γ' j)) →
      MarkingsRelated o col γ γ' := by
  classical
  have := Fintype.ofFinite I
  choose δi hδi hδi8 hone using fun i : {i // col i = c} =>
    exists_markingsRelated_one (col := col) (i := i.1) (base := γ₀) o (hf i.1 i.2)
      (fun j k _ hjk hne => h₀.disjoint j k hjk hne) (fun j k _ _ hjk => h₀.transverse j k hjk)
  set δ := (insert (1 / 8 : ℝ) (Finset.univ.image δi)).min' (Finset.insert_nonempty _ _) with hδ
  have hδle : ∀ x ∈ insert (1 / 8 : ℝ) (Finset.univ.image δi), δ ≤ x := fun x hx =>
    Finset.min'_le _ x hx
  have hδ0 : 0 < δ := by
    refine (Finset.lt_min'_iff _ _).2 fun x hx => ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · norm_num
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hδi i
  refine ⟨δ, hδ0, hδle _ (Finset.mem_insert_self _ _), fun γ γ' hl hl' hbase hnear => ?_⟩
  let mix : Finset I → I → SimpleClosedCurve (𝓡 2) F := fun s j =>
    if j ∈ s then γ' j else γ j
  have hmix : ∀ s, IsLooseSystem col (mix s) := fun s => by
    refine hl.of_colour (c := c) (fun j hj => ?_) (fun j k hj hk hne => ?_) (fun j k hj hk => ?_)
      fun j hj => ?_
    · simp only [mix]
      split_ifs
      · rw [(hbase j hj).2, (hbase j hj).1]
      · rfl
    · refine (hfd j k hj hk hne).mono ?_ ?_
      · simp only [mix]
        split_ifs
        · exact (hnear j hj).2.range_subset
        · exact (hnear j hj).1.range_subset
      · simp only [mix]
        split_ifs
        · exact (hnear k hk).2.range_subset
        · exact (hnear k hk).1.range_subset
    · simp only [mix]
      split_ifs
      · have := hl'.transverse j k (fun h => hk (h.symm.trans hj))
        rwa [(hbase k hk).2, ← (hbase k hk).1] at this
      · exact hl.transverse j k fun h => hk (h.symm.trans hj)
    · have hoc : otherCorners col γ j = otherCorners col γ' j := by
        ext z
        constructor <;> rintro ⟨k, m, hk, hm, hkm, hzk, hzm⟩ <;>
          refine ⟨k, m, hk, hm, hkm, ?_, ?_⟩ <;>
          simp only [(hbase k (hj ▸ hk)).1, (hbase k (hj ▸ hk)).2, (hbase m (hj ▸ hm)).1,
            (hbase m (hj ▸ hm)).2] at hzk hzm ⊢ <;> assumption
      simp only [mix]
      split_ifs
      · rw [hoc]
        exact hl'.disjoint_otherCorners j
      · exact hl.disjoint_otherCorners j
  have key : ∀ s : Finset I, MarkingsRelated o col γ (mix s) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      rw [show mix ∅ = γ from funext fun j => if_neg (Finset.notMem_empty j)]
      exact MarkingsRelated.refl hl
    | insert a s ha ih =>
      by_cases hca : col a = c
      swap
      · rwa [show mix (insert a s) = mix s from funext fun j => by
          by_cases hj : j = a
          · simp [mix, hj, ha, (hbase a hca).1, (hbase a hca).2]
          · simp [mix, hj]]
      refine ih.trans (hmix s) (hone ⟨a, hca⟩ _ _ (hmix s) (hmix _) (fun j hj => ?_)
        (fun j hj => ?_) (fun j hj hjc => ?_) ?_ ?_)
      · simp [mix, hj]
      · simp only [mix]
        rw [hca] at hj
        split_ifs
        · exact (hbase j hj).2
        · exact (hbase j hj).1
      · refine (hfd a j hca (hjc.trans hca) (Ne.symm hj)).mono_right ?_
        simp only [mix]
        split_ifs
        · exact (hnear j (hjc.trans hca)).2.range_subset
        · exact (hnear j (hjc.trans hca)).1.range_subset
      · obtain ⟨ξ, η, hs, hg⟩ := (hnear a hca).1
        simp only [mix, if_neg ha]
        exact ⟨ξ, η, hs.mono (hδle (δi ⟨a, hca⟩) (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem δi (Finset.mem_univ _)))), hg⟩
      · obtain ⟨ξ, η, hs, hg⟩ := (hnear a hca).2
        simp only [mix, if_pos (Finset.mem_insert_self a s)]
        exact ⟨ξ, η, hs.mono (hδle (δi ⟨a, hca⟩) (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem δi (Finset.mem_univ _)))), hg⟩
  have hall := key Finset.univ
  rwa [show mix Finset.univ = γ' from funext fun j => if_pos (Finset.mem_univ j)] at hall

omit [IsManifold (𝓡 2) ∞ F] in
/-- The disjoint curves of one colour are the cores of disjoint bands. -/
theorem exists_colourBands [IsManifold (𝓡 2) ∞ F] (o : ManifoldOrientation (𝓡 2) F)
    {g : I → SimpleClosedCurve (𝓡 2) F}
    (hd : ∀ i j, col i = c → col j = c → i ≠ j → Disjoint (g i).range (g j).range) :
    ∃ f : I → ℝ × ℝ → F, (∀ i, col i = c → ∃ h : IsAnnularBand (𝓡 2) (f i), h.parallel 0 = g i) ∧
      ∀ i j, col i = c → col j = c → i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)) := by
  classical
  obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin {i // col i = c}
  obtain ⟨e, he, hcore, hed⟩ := exists_disjointBands o (fun k => g (σ.symm k).1) fun k l hkl =>
    hd _ _ (σ.symm k).2 (σ.symm l).2 fun h => hkl (σ.symm.injective (Subtype.ext h))
  refine ⟨fun i => if h : col i = c then e (σ ⟨i, h⟩) else fun _ => g i 0, fun i hi => ?_,
    fun i j hi hj hne => ?_⟩
  · simp only [dif_pos hi]
    exact ⟨he _, by rw [hcore, Equiv.symm_apply_apply]⟩
  · simp only [dif_pos hi, dif_pos hj]
    exact hed fun h => hne (congrArg Subtype.val (σ.injective h))

/-- Loose systems joined by a smooth family of disjoint curves of one colour have related
markings. -/
theorem markingsRelated_of_family (o : ManifoldOrientation (𝓡 2) F) (hl : IsLooseSystem col γ)
    (hl' : IsLooseSystem col γ') {B : ℝ → I → SimpleClosedCurve (𝓡 2) F}
    (hB : ∀ i, col i = c → ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun z : ℝ × ℝ => B z.1 i z.2)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, col i = c → col j = c → i ≠ j →
      Disjoint (B s i).range (B s j).range)
    (hne : ∀ i, col i ≠ c → γ' i = γ i) (h0 : ∀ i, col i = c → B 0 i = γ i)
    (h1 : ∀ i, col i = c → B 1 i = γ' i) : MarkingsRelated o col γ γ' := by
  classical
  choose f hf hfd using fun s : Icc (0 : ℝ) 1 => exists_colourBands o (hd s.1 s.2)
  choose hband hcore using hf
  choose δ hδ hδ8 hrel using fun s : Icc (0 : ℝ) 1 =>
    exists_markingsRelated_colour o (hband s) (hfd s) hl
  -- the members near the bands of one of them
  let U : Icc (0 : ℝ) 1 → Set ℝ := fun s =>
    interior {s' | ∀ i, col i = c → IsNearCore (f s i) (δ s) (B s' i)}
  have hU : ∀ s : Icc (0 : ℝ) 1, s.1 ∈ U s := fun s => by
    refine mem_interior_iff_mem_nhds.2 (eventually_all.2 fun i => ?_)
    by_cases hi : col i = c
    · refine (IsNearCore.eventually (hband s i hi) ((hδ8 s).trans (by norm_num)) (hB i hi)
        ?_).mono fun x hx _ => hx
      rw [← hcore s i hi]
      exact isNearCore_parallel_zero _ (hδ s)
    · exact .of_forall fun x h => absurd h hi
  obtain ⟨d, hd0, hcover⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := U) (fun _ => isOpen_interior) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hU ⟨x, hx⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hnd : 1 / (n : ℝ) < d := by rwa [div_lt_comm₀ hn0 hd0]
  have hmem : ∀ m ≤ n, (m : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun m hm =>
    ⟨by positivity, (div_le_one hn0).2 (Nat.cast_le.2 hm)⟩
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  choose! s hs using fun m (hm : m ≤ n) => hcover _ (hmem m hm)
  -- general members near a time
  let Good : ℕ → (I → SimpleClosedCurve (𝓡 2) F) → Prop := fun k g =>
    IsLooseSystem col g ∧ (∀ j, col j ≠ c → g j = γ j) ∧
      ∀ m ≤ n, |(k : ℝ) / n - m / n| < d → ∀ i, col i = c →
        IsNearCore (f (s m) i) (δ (s m)) (g i)
  have hclose : ∀ k, ∀ m ≤ n, |(k : ℝ) / n - m / n| < d → ∀ i, col i = c →
      IsNearCore (f (s m) i) (δ (s m)) (B ((k : ℝ) / n) i) := fun k m hm h i hi =>
    interior_subset (hs m hm (by rwa [Metric.mem_ball, Real.dist_eq])) i hi
  have hexists : ∀ k ≤ n, ∃ g, Good k g := by
    intro k hk
    obtain ⟨e, he, hed⟩ := exists_colourBands o (hd _ (hmem k hk))
    choose heb hecore using he
    have hch : ∀ i : {i // col i = c}, ∃ r, (∀ j, ((heb i.1 i.2).parallel r).IsTransverse (γ j)) ∧
        Disjoint ((heb i.1 i.2).parallel r).range (otherCorners col γ i.1) ∧
        ∀ m : Fin (n + 1), |(k : ℝ) / n - m / n| < d →
          IsNearCore (f (s m) i.1) (δ (s m)) ((heb i.1 i.2).parallel r) := by
      intro i
      have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ m : Fin (n + 1), |(k : ℝ) / n - m / n| < d →
          IsNearCore (f (s m) i.1) (δ (s m)) ((heb i.1 i.2).parallel r) := by
        refine eventually_all.2 fun m => eventually_imp_distrib_left.2 fun hkm => ?_
        refine IsNearCore.eventually (hband _ i.1 i.2) ((hδ8 _).trans (by norm_num))
          (B := fun r => (heb i.1 i.2).parallel r) ((heb i.1 i.2).contMDiff.comp
            (contDiff_snd.prodMk contDiff_fst).contMDiff) ?_
        rw [hecore i.1 i.2]
        exact hclose k m (Nat.lt_succ_iff.1 m.2) hkm i.1 i.2
      obtain ⟨S, hS, hgood⟩ := hl.exists_null_transverse o i.1 (heb i.1 i.2)
      obtain ⟨a, ha, hball⟩ := Metric.eventually_nhds_iff.1 hev
      obtain ⟨r, hr, hrS⟩ : ∃ r ∈ Metric.ball (0 : ℝ) a, r ∉ S := by
        by_contra! hsub
        have := MeasureTheory.measure_mono_null hsub hS
        rw [Real.volume_ball, ENNReal.ofReal_eq_zero] at this
        linarith
      exact ⟨r, (hgood r hrS).1, (hgood r hrS).2, hball (Metric.mem_ball.1 hr)⟩
    choose r hr1 hr2 hr3 using hch
    refine ⟨fun i => if h : col i = c then (heb i h).parallel (r ⟨i, h⟩) else γ i,
      hl.of_colour (c := c) (fun j hj => dif_neg hj) (fun i j hi hj hij => ?_)
        (fun i j hi _ => ?_) (fun i hi => ?_), fun j hj => dif_neg hj, fun m hm h i hi => ?_⟩
    · rw [dif_pos hi, dif_pos hj]
      exact (hed i j hi hj hij).mono (range_subset_iff.2 fun t => mem_range_self (t, r ⟨i, hi⟩))
        (range_subset_iff.2 fun t => mem_range_self (t, r ⟨j, hj⟩))
    · rw [dif_pos hi]
      exact hr1 ⟨i, hi⟩ j
    · rw [dif_pos hi]
      exact hr2 ⟨i, hi⟩
    · simp only [dif_pos hi]
      exact hr3 ⟨i, hi⟩ ⟨m, Nat.lt_succ_iff.2 hm⟩ h
  have hstep : ∀ {k k' g g'}, Good k g → Good k' g' → k ≤ n →
      |(k' : ℝ) / n - k / n| < d → MarkingsRelated o col g g' := fun {k k' g g'} hg hg' hk h =>
    hrel (s k) g g' hg.1 hg'.1 (fun j hj => ⟨hg.2.1 j hj, hg'.2.1 j hj⟩) fun i hi =>
      ⟨hg.2.2 k hk (by rwa [sub_self, abs_zero]) i hi, hg'.2.2 k hk h i hi⟩
  have hgood0 : Good 0 γ := ⟨hl, fun _ _ => rfl, fun m hm h i hi => by
    have := hclose 0 m hm (by simpa using h) i hi
    simpa [h0 i hi] using this⟩
  have main : ∀ k ≤ n, ∀ g, Good k g → MarkingsRelated o col γ g := fun k => by
    induction k with
    | zero => exact fun hk g hg => hstep hgood0 hg hk (by rwa [sub_self, abs_zero])
    | succ k ih =>
      intro hk g hg
      obtain ⟨g', hg'⟩ := hexists k (by omega)
      refine (ih (by omega) g' hg').trans hg'.1 (hstep hg' hg (by omega) ?_)
      rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
      exact hnd
  refine main n le_rfl γ' ⟨hl', hne, fun m hm h i hi => ?_⟩
  have := hclose n m hm h i hi
  rwa [div_self hn0.ne', h1 i hi] at this

omit [Finite I] in
/-- Systems whose curves have the same points have related markings. -/
theorem markingsRelated_of_range_eq {o : ManifoldOrientation (𝓡 2) F} (hl : IsLooseSystem col γ)
    (hr : ∀ i, (γ' i).range = (γ i).range) : MarkingsRelated o col γ γ' :=
  fun _ _ _ _ _ _ hM hN => hM.related_of_range_eq hl hr hN

/-- Loose systems of which one colour is moved by an isotopy of the surface have related
markings. -/
theorem markingsRelated_of_isotopy (o : ManifoldOrientation (𝓡 2) F) (hl : IsLooseSystem col γ)
    (hl' : IsLooseSystem col γ') {φ : F → F} (hφ : IsCompactlyIsotopicToId (𝓡 2) φ)
    (hc : ∀ i, col i = c → (γ' i).range = φ '' (γ i).range)
    (hne : ∀ i, col i ≠ c → (γ' i).range = (γ i).range) : MarkingsRelated o col γ γ' := by
  classical
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩ := hφ
  let γ₁ : I → SimpleClosedCurve (𝓡 2) F := fun i =>
    if col i = c then (γ i).mapDiffeomorph (Φ 1) else γ i
  have hr : ∀ i, (γ' i).range = (γ₁ i).range := fun i => by
    by_cases hi : col i = c
    · rw [hc i hi, ← hΦ1]
      simp [γ₁, hi, SimpleClosedCurve.range_mapDiffeomorph]
    · simp [γ₁, hi, hne i hi]
  have hl₁ : IsLooseSystem col γ₁ := hl'.of_range_eq fun i => (hr i).symm
  refine (markingsRelated_of_family (c := c) o hl hl₁ (B := fun s i => (γ i).mapDiffeomorph (Φ s))
    (fun i _ => ?_) (fun s _ i j hi hj hij => ?_) (fun i hi => if_neg hi) (fun i _ => ?_)
    fun i hi => ?_).trans hl₁ (markingsRelated_of_range_eq hl₁ hr)
  · exact hΦ.comp (ContMDiff.prodMk contDiff_fst.contMDiff
      ((γ i).contMDiff_toFun.comp contDiff_snd.contMDiff))
  · simp only [SimpleClosedCurve.range_mapDiffeomorph]
    exact (disjoint_image_iff (Φ s).injective).2 (hl.disjoint i j (hi.trans hj.symm) hij)
  · exact SimpleClosedCurve.ext_toFun (funext fun t => hΦ0 _)
  · simp [γ₁, hi]

/-- An isotopy of one colour keeps the markings up to moves. -/
theorem IsMarkingOf.related_of_isotopy {o : ManifoldOrientation (𝓡 2) F} {X Y : Type}
    {M : Marking col X} {N : Marking col Y} {pt : X → F} {pt' : Y → F}
    (hl : IsLooseSystem col γ) (hl' : IsLooseSystem col γ') {φ : F → F}
    (hφ : IsCompactlyIsotopicToId (𝓡 2) φ)
    (hc : ∀ i, col i = c → (γ' i).range = φ '' (γ i).range)
    (hne : ∀ i, col i ≠ c → (γ' i).range = (γ i).range) (h : IsMarkingOf o γ M pt)
    (h' : IsMarkingOf o γ' N pt') : M.Related N :=
  markingsRelated_of_isotopy o hl hl' hφ hc hne M N pt pt' h h'

end HandleCalculus

end
