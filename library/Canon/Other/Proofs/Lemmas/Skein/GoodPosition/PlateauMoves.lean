import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.PlateauExchange
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.PlateauTwist

/-!
# All moves on a plateau

At the level of a plateau the places may be moved anywhere in their gates and the framings turned by
any whole numbers, the heights being different before and after: the value stays. A place is moved
along a segment, and at the finitely many coincidences of heights the transposition applies.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- A function on the integers that takes equal values at neighbours is constant. -/
lemma eq_of_eq_add_one {V : Type*} (f : ℤ → V) (h : ∀ n, f n = f (n + 1)) (n m : ℤ) : f n = f m :=
  have h₀ : ∀ n, f n = f 0 := fun n => by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [← h, ih]
    | pred n ih => rw [h, sub_add_cancel, ih]
  (h₀ n).trans (h₀ m).symm

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} {b : ι → LevelBand F} {e : ι} {N : ℕ}

namespace Plateau

variable {S : GraphSite b e N} (A : Plateau S) [Finite ι] [DecidableEq ι] {V : Type*}
  {hb : Pairwise (Disjoint on fun e => (b e).range)} {v : StatedTangle F → V}
  (hP : IsStepInvariant b v) (hS : IsSliceInvariant b v)
include hP hS

/-- The turns do not matter. -/
lemma value_moved_turns {q : Fin N → ℂ} (hq : ∀ j, q j ∈ A.gate j)
    (hh : Injective fun j => (q j).im) (k k' : Fin N → ℤ) :
    S.value hb v A.level (A.moved q k) = S.value hb v A.level (A.moved q k') := by
  suffices ∀ s : Finset (Fin N), S.value hb v A.level (A.moved q k) =
      S.value hb v A.level (A.moved q (s.piecewise k' k)) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [ih, Finset.piecewise_insert]
    have := eq_of_eq_add_one (fun n => S.value hb v A.level
      (A.moved q (update (s.piecewise k' k) p n))) (fun n => by
        simpa using A.value_moved_twist hP hS hq hh (update (s.piecewise k' k) p n) p 1)
      (s.piecewise k' k p) (k' p)
    simpa using this

/-- On either side of one coincidence of heights the value is the same. -/
lemma value_moved_cross {q q' : Fin N → ℂ} (hq : ∀ j, q j ∈ A.gate j)
    (hq' : ∀ j, q' j ∈ A.gate j) (k : Fin N → ℤ) {p r : Fin N} (hpr : p ≠ r)
    (hsame : ∀ i, i ≠ p → q' i = q i) (hothers : Set.InjOn (fun i => (q i).im) {i | i ≠ p})
    {ρ : ℝ} (hout : ∀ i, i ≠ p → i ≠ r → (q i).im ∉ Icc ((q r).im - ρ) ((q r).im + ρ))
    (hwin : Icc ((q r).im - ρ) ((q r).im + ρ) ⊆ Ioo (0 : ℝ) 1)
    (hnear : |(q p).im - (q r).im| ≤ ρ ∧ |(q' p).im - (q r).im| ≤ ρ)
    (habove : (q r).im < (q p).im) (hbelow : (q' p).im < (q r).im)
    (hside : 0 < (q p - q r).re * (q' p - q r).re) :
    S.value hb v A.level (A.moved q k) = S.value hb v A.level (A.moved q' k) := by
  have hr : q' r = q r := hsame r hpr.symm
  obtain ⟨⟨h₁, h₂⟩, h₁', h₂'⟩ := And.intro (abs_le.1 hnear.1) (abs_le.1 hnear.2)
  have hρ : (q r).im ∈ Icc ((q r).im - ρ) ((q r).im + ρ) := ⟨by linarith, by linarith⟩
  have hwp : (q p).im ∈ Icc ((q r).im - ρ) ((q r).im + ρ) := ⟨by linarith, by linarith⟩
  have hwp' : (q' p).im ∈ Icc ((q r).im - ρ) ((q r).im + ρ) := ⟨by linarith, by linarith⟩
  have hinj : Set.InjOn (fun i => (q i).im) {i | i ≠ p ∧ i ≠ r} := hothers.mono fun i hi => hi.1
  rcases mul_pos_iff.1 hside with ⟨hs, hs'⟩ | ⟨hs, hs'⟩
  · have hsame' : ∀ i, i ≠ r → i ≠ p → q i = q' i := fun i _ hi => (hsame i hi).symm
    refine (A.value_moved_exchange hP hS hq' hq k (p := r) (r := p) hpr.symm hsame'
      (lo := (q r).im - ρ) (hi := (q r).im + ρ) (fun i hi hi' => ?_) (fun i hi j hj he => ?_)
      ⟨hr ▸ hρ, hwp', hρ, hwp⟩ hwin (hr ▸ hbelow) habove ?_ ?_).symm
    · rw [hsame i hi']; exact hout i hi' hi
    · simp only [hsame i hi.2, hsame j hj.2] at he
      exact hothers hi.2 hj.2 he
    · rw [hr, Complex.sub_re]; rw [Complex.sub_re] at hs'; linarith
    · rw [Complex.sub_re]; rw [Complex.sub_re] at hs; linarith
  · exact A.value_moved_exchange hP hS hq hq' k hpr (fun i hi _ => hsame i hi) hout hinj
      ⟨hwp, hρ, hwp', hr ▸ hρ⟩ hwin habove (hr ▸ hbelow) hs (hr ▸ hs')

/-- One place may be moved along a segment. -/
lemma value_moved_single {q : Fin N → ℂ} (hq : ∀ j, q j ∈ A.gate j) {p : Fin N} {z : ℂ}
    (hz : z ∈ A.gate p) (hh : Injective fun j => (q j).im)
    (hh' : Injective fun j => (update q p z j).im) (k : Fin N → ℤ) :
    S.value hb v A.level (A.moved q k) = S.value hb v A.level (A.moved (update q p z) k) := by
  classical
  set γ : ℝ → ℂ := fun t => (1 - t) • q p + t • z
  set Z : ℝ → Fin N → ℂ := fun t => update q p (γ t)
  set f : ℝ → V := fun t => S.value hb v A.level (A.moved (Z t) k)
  set I := Icc (0 : ℝ) 1
  set ok : ℝ → Prop := fun t => ∀ i, i ≠ p → (γ t).im ≠ (q i).im
  have hγc : Continuous γ := by fun_prop
  have hmem : ∀ t ∈ I, γ t ∈ A.gate p := fun t ht =>
    A.convex_gate p (hq p) hz (by linarith [ht.2]) ht.1 (by ring)
  have hZ : ∀ t ∈ I, ∀ j, Z t j ∈ A.gate j := fun t ht j => by
    by_cases hj : j = p
    · subst hj; simpa [Z] using hmem t ht
    · simpa [Z, hj] using hq j
  have hZp : ∀ t, Z t p = γ t := fun t => by simp [Z]
  have hZo : ∀ t i, i ≠ p → Z t i = q i := fun t i hi => by simp [Z, hi]
  have hothers : Set.InjOn (fun i => (q i).im) {i | i ≠ p} := hh.injOn
  have hinj : ∀ t, ok t → Injective fun j => (Z t j).im := fun t ht i j he => by
    by_cases hi : i = p <;> by_cases hj : j = p
    · rw [hi, hj]
    · subst hi; simp only [hZp, hZo t j hj] at he; exact absurd he (ht j hj)
    · subst hj; simp only [hZp, hZo t i hi] at he; exact absurd he.symm (ht i hi)
    · simp only [hZo t i hi, hZo t j hj] at he; exact hh he
  have horder : ∀ t ∈ I, ∀ t' ∈ I, (∀ i, i ≠ p →
      0 < ((γ t).im - (q i).im) * ((γ t').im - (q i).im)) → f t = f t' := fun t ht t' ht' h => by
    refine A.value_moved_eq_of_order hP (hZ t ht) (hZ t' ht') k fun i j hij => ?_
    by_cases hi : i = p <;> by_cases hj : j = p
    · exact absurd (hi.trans hj.symm) hij
    · subst hi
      simp only [hZp, hZo _ j hj]
      rcases mul_pos_iff.1 (h j hj) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [.inr ⟨by linarith, by linarith⟩, .inl ⟨by linarith, by linarith⟩]
    · subst hj
      simp only [hZp, hZo _ i hi]
      rcases mul_pos_iff.1 (h i hi) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [.inl ⟨by linarith, by linarith⟩, .inr ⟨by linarith, by linarith⟩]
    · simp only [hZo _ i hi, hZo _ j hj]
      rcases lt_or_gt_of_ne (hh.ne hij) with h' | h'
      exacts [.inl ⟨h', h'⟩, .inr ⟨h', h'⟩]
  have hdense : ∀ t₀ ∈ I, ∀ U ∈ 𝓝[I] t₀, ∃ t ∈ U, ok t := fun t₀ ht₀ U hU => by
    have hbad : {t | ¬ ok t}.Finite := by
      refine ((Set.toFinite {i | i ≠ p}).biUnion (s := {i | i ≠ p})
        (t := fun i => {t | (γ t).im = (q i).im}) fun i (hi : i ≠ p) => Set.Subsingleton.finite
          fun t (ht : (γ t).im = _) s (hs : (γ s).im = _) => ?_).subset fun t ht => ?_
      · simp only [γ, Complex.add_im, Complex.smul_im, smul_eq_mul] at ht hs
        by_contra hne
        have hd : (t - s) * (z.im - (q p).im) = 0 := by linarith
        have hz' := (mul_eq_zero.1 hd).resolve_left (sub_ne_zero.2 hne)
        exact hi (hh (show (q i).im = (q p).im by linear_combination -ht + t * hz'))
      · simp only [ok, mem_ofPred_eq, not_forall, not_not] at ht
        obtain ⟨i, hi, he⟩ := ht
        exact mem_biUnion (show i ∈ {i | i ≠ p} from hi) he
    obtain ⟨V', hV, ht₀', hsub⟩ := mem_nhdsWithin.1 hU
    have hcl : t₀ ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    obtain ⟨a, c, hac, hsub'⟩ :=
      (hV.inter isOpen_Ioo).exists_Ioo_subset (mem_closure_iff.1 hcl V' hV ht₀')
    obtain ⟨t, ht, htok⟩ := ((Ioo_infinite hac).sdiff hbad).nonempty
    exact ⟨t, hsub ⟨(hsub' ht).1, Ioo_subset_Icc_self (hsub' ht).2⟩, not_not.1 htok⟩
  have hloc : ∀ t₀ ∈ I, ∃ c, ∀ᶠ t in 𝓝[I] t₀, ok t → f t = c := by
    intro t₀ ht₀
    have hsign : ∀ i, (γ t₀).im ≠ (q i).im →
        ∀ᶠ t in 𝓝 t₀, 0 < ((γ t).im - (q i).im) * ((γ t₀).im - (q i).im) := fun i hi =>
      ((show Continuous fun t => ((γ t).im - (q i).im) * ((γ t₀).im - (q i).im) by
        fun_prop).tendsto t₀).eventually (lt_mem_nhds (mul_self_pos.2 (sub_ne_zero.2 hi)))
    by_cases hc : ok t₀
    · refine ⟨f t₀, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (eventually_all.2 fun i : {i // i ≠ p} =>
        hsign i.1 (hc i.1 i.2)), self_mem_nhdsWithin] with t ht htI _
      exact horder t htI t₀ ht₀ fun i hi => ht ⟨i, hi⟩
    · simp only [ok, not_forall, not_not] at hc
      obtain ⟨r, hrp, hr⟩ := hc
      obtain ⟨ρ, hρ, hwin, hout⟩ := exists_height_window hh (fun j => A.gate_height j _ (hq j)) r
      have hx : (γ t₀ - q r).re ≠ 0 := fun h0 => by
        refine (A.disjoint_gate hrp).notMem_of_mem_left (hq r) ?_
        convert hmem t₀ ht₀ using 1
        apply Complex.ext
        · simp only [Complex.sub_re] at h0; linarith
        · exact hr.symm
      have hev : ∀ᶠ t in 𝓝[I] t₀, t ∈ I ∧ |(γ t).im - (q r).im| ≤ 2 * ρ ∧
          0 < (γ t - q r).re * (γ t₀ - q r).re ∧ ∀ i, i ≠ p → i ≠ r →
          0 < ((γ t).im - (q i).im) * ((γ t₀).im - (q i).im) := by
        have h₁ : ∀ᶠ t in 𝓝 t₀, |(γ t).im - (q r).im| ≤ 2 * ρ :=
          (((show Continuous fun t => |(γ t).im - (q r).im| by fun_prop).tendsto' t₀ 0
            (by simp [hr])).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 2 * ρ))).mono
            fun t ht => ht.le
        have h₂ : ∀ᶠ t in 𝓝 t₀, 0 < (γ t - q r).re * (γ t₀ - q r).re :=
          ((show Continuous fun t => (γ t - q r).re * (γ t₀ - q r).re by
            fun_prop).tendsto t₀).eventually (lt_mem_nhds (mul_self_pos.2 hx))
        have h₃ := eventually_all.2 fun i : {i // i ≠ p ∧ i ≠ r} =>
          hsign i.1 fun he => i.2.2 (hh (show (q i.1).im = (q r).im from he.symm.trans hr))
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h₁, nhdsWithin_le_nhds h₂,
          nhdsWithin_le_nhds h₃] with t ht h h' h''
        exact ⟨ht, h, h', fun i hi hi' => h'' ⟨i, hi, hi'⟩⟩
      obtain ⟨t₁, ⟨ht₁, ha₁, hb₁, hc₁⟩, hok₁⟩ := hdense t₀ ht₀ _ hev
      refine ⟨f t₁, ?_⟩
      filter_upwards [hev] with t ⟨ht, ha, hb', hcc⟩ hok
      have hcross : ∀ s s', s ∈ I → s' ∈ I → |(γ s).im - (q r).im| ≤ 2 * ρ →
          |(γ s').im - (q r).im| ≤ 2 * ρ → (q r).im < (γ s).im → (γ s').im < (q r).im →
          0 < (γ s - q r).re * (γ s' - q r).re → f s = f s' := fun s s' hs hs' h h' ha hb hre => by
        refine A.value_moved_cross hP hS (hZ s hs) (hZ s' hs') k (Ne.symm hrp) (ρ := 2 * ρ)
          (fun i hi => (hZo s' i hi).trans (hZo s i hi).symm)
          (fun i hi j hj he => by
            simp only [hZo s i hi, hZo s j hj] at he; exact hothers hi hj he)
          (fun i hi hi' => by rw [hZo s i hi, hZo s r hrp]; exact hout i hi') ?_ ?_ ?_ ?_ ?_
        all_goals simp only [hZp, hZo s r hrp]
        exacts [hwin, ⟨h, h'⟩, ha, hb, hre]
      have hre : 0 < (γ t - q r).re * (γ t₁ - q r).re := by
        by_contra hle
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) (mul_self_nonneg (γ t₀ - q r).re),
          mul_pos hb' hb₁]
      rcases lt_or_gt_of_ne (hok r hrp) with h | h <;>
        rcases lt_or_gt_of_ne (hok₁ r hrp) with h' | h'
      · refine horder t ht t₁ ht₁ fun i hi => ?_
        by_cases hir : i = r
        · subst hir; nlinarith
        · nlinarith [hcc i hi hir, hc₁ i hi hir, mul_self_nonneg ((γ t₀).im - (q i).im)]
      · exact (hcross t₁ t ht₁ ht ha₁ ha h' h (by rwa [mul_comm])).symm
      · exact hcross t t₁ ht ht₁ ha ha₁ h h' hre
      · refine horder t ht t₁ ht₁ fun i hi => ?_
        by_cases hir : i = r
        · subst hir; nlinarith
        · nlinarith [hcc i hi hir, hc₁ i hi hir, mul_self_nonneg ((γ t₀).im - (q i).im)]
  set R : ℝ → ℝ → Prop := fun t t' =>
    ∃ c, (∀ᶠ u in 𝓝[I] t, ok u → f u = c) ∧ ∀ᶠ u in 𝓝[I] t', ok u → f u = c
  have hR : R 0 1 := by
    refine isPreconnected_Icc.induction₂ R (fun t₀ ht₀ => ?_) (fun x y z _ hy _ h h' => ?_)
      (fun x y _ _ ⟨c, h, h'⟩ => ⟨c, h', h⟩) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    · obtain ⟨c, hc⟩ := hloc t₀ ht₀
      filter_upwards [eventually_eventually_nhdsWithin.2 hc] with t ht
      exact ⟨c, hc, ht⟩
    · obtain ⟨c, h₁, h₂⟩ := h
      obtain ⟨c', h₃, h₄⟩ := h'
      obtain ⟨u, ⟨hu₂, hu₃⟩, hu⟩ := hdense y hy _ (h₂.and h₃)
      exact ⟨c, h₁, by rwa [(hu₂ hu).symm.trans (hu₃ hu)]⟩
  obtain ⟨c, h₀, h₁⟩ := hR
  have hγ0 : γ 0 = q p := by simp [γ]
  have hγ1 : γ 1 = z := by simp [γ]
  have e₀ := h₀.self_of_nhdsWithin ⟨le_rfl, zero_le_one⟩
    fun i hi he => hi (hh (show (q i).im = (q p).im by rw [← hγ0]; exact he.symm))
  have e₁ := h₁.self_of_nhdsWithin ⟨zero_le_one, le_rfl⟩
    fun i hi he => hi (hh' (show (update q p z i).im = (update q p z p).im by
      simpa [hi, hγ1] using he.symm))
  simpa [f, Z, hγ0, hγ1] using e₀.trans e₁.symm

/-- **All moves**: the value at the level does not depend on targets in the gates or on turns. -/
theorem value_moved_eq {q q' : Fin N → ℂ} (hq : ∀ j, q j ∈ A.gate j)
    (hq' : ∀ j, q' j ∈ A.gate j) (hh : Injective fun j => (q j).im)
    (hh' : Injective fun j => (q' j).im) (k k' : Fin N → ℤ) :
    S.value hb v A.level (A.moved q k) = S.value hb v A.level (A.moved q' k') := by
  classical
  rw [A.value_moved_turns hP hS hq hh k k']
  set P : ℝ → Fin N → ℂ := fun t j => (1 - t) • q j + t • q' j
  have hPc : ∀ i, Continuous fun t => (P t i).im := fun i => by fun_prop
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1 ∧ ∀ i j, i ≠ j →
      0 < ((P t i).im - (P t j).im) * ((q i).im - (q j).im) ∧ (P t i).im ≠ (q' j).im := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds (eventually_le_nhds one_pos))
      (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    by_cases hij : i = j
    · exact .of_forall fun _ h => absurd hij h
    have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ((P t i).im - (P t j).im) * ((q i).im - (q j).im) :=
      nhdsWithin_le_nhds (((((hPc i).sub (hPc j)).mul continuous_const).tendsto' 0 _
        (by simp [P])).eventually (lt_mem_nhds (mul_self_pos.2 (sub_ne_zero.2 (hh.ne hij)))))
    by_cases he : (q i).im = (q' j).im
    · filter_upwards [h₁, self_mem_nhdsWithin] with t ht (ht0 : 0 < t) _
      refine ⟨ht, fun h => ?_⟩
      simp only [P, Complex.add_im, Complex.smul_im, smul_eq_mul] at h
      exact mul_ne_zero ht0.ne' (sub_ne_zero.2 (hh'.ne hij))
        (by linear_combination h - (1 - t) * he)
    · filter_upwards [h₁, nhdsWithin_le_nhds (((hPc i).tendsto' 0 (q i).im (by simp [P])).eventually
        (isOpen_ne.mem_nhds he))] with t ht ht' _
      exact ⟨ht, ht'⟩
  obtain ⟨t, ⟨ht1, ht⟩, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hPmem : ∀ j, P t j ∈ A.gate j := fun j =>
    A.convex_gate j (hq j) (hq' j) (by linarith) (le_of_lt ht0) (by ring)
  have hPinj : Injective fun j => (P t j).im := fun i j he => by_contra fun hij => by
    have := (ht i j hij).1
    simp [he] at this
  rw [A.value_moved_eq_of_order hP hq hPmem k' fun i j hij => ?_]
  · suffices ∀ s : Finset (Fin N), S.value hb v A.level (A.moved (P t) k') =
        S.value hb v A.level (A.moved (s.piecewise q' (P t)) k') by simpa using this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      have hmem : ∀ (u : Finset (Fin N)) j, u.piecewise q' (P t) j ∈ A.gate j := fun u j => by
        by_cases hj : j ∈ u <;> simp [hj, hq' j, hPmem j]
      have hinj : ∀ u : Finset (Fin N), Injective fun j => (u.piecewise q' (P t) j).im := by
        intro u i j he
        by_cases hi : i ∈ u <;> by_cases hj : j ∈ u <;> simp only [hi, hj,
          Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem, not_false_eq_true] at he
        exacts [hh' he, by_contra fun hij => (ht j i (Ne.symm hij)).2 he.symm,
          by_contra fun hij => (ht i j hij).2 he, hPinj he]
      rw [ih, Finset.piecewise_insert]
      refine A.value_moved_single hP hS (hmem s) (hq' p) (hinj s) ?_ k'
      rw [← Finset.piecewise_insert]
      exact hinj _
  · rcases mul_pos_iff.1 (ht i j hij).1 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    exacts [.inr ⟨by linarith, by linarith⟩, .inl ⟨by linarith, by linarith⟩]

end Plateau

end Canon.Skein
