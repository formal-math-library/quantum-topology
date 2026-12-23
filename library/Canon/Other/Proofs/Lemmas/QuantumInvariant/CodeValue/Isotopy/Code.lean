import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.LayoutMoves

/-!
# Layouts of the common points of two families of curves

The common points of two families of curves give a layout, with positions on each curve within
less than one period. The value of the curves is that of any such layout, so it does
not depend on numbering and base points; transverse families have one.

## Main results

* `CodeValue.IsCurveLayout`: a layout of the common points;
* `CodeValue.exists_isCurveLayout`, `CodeValue.IsCurveLayout.value_eq`: existence and uniqueness;
* `CodeValue.exists_isCurveValue`, `CodeValue.IsCurveValue.unique`.
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff

namespace Canon.CodeValue

open Kuperberg

universe u

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F} {m m' n n' : ℕ}
  {a : Fin m → SimpleClosedCurve (𝓡 2) F} {b : Fin m' → SimpleClosedCurve (𝓡 2) F}

/-- The layout `L` records every common point of the lower curves `a` and the upper curves `b`
once, with its sign; the positions on one curve differ by less than a period. -/
structure IsCurveLayout (o : ManifoldOrientation (𝓡 2) F)
    (a : Fin m → SimpleClosedCurve (𝓡 2) F) (b : Fin m' → SimpleClosedCurve (𝓡 2) F)
    (L : Layout m' m n) : Prop where
  /-- Two crossings on one curve have different positions. -/
  isSimple : L.IsSimple
  /-- A crossing is a common point. -/
  eq_point : ∀ p, b (L.upperCircle p) (L.upperTime p) = a (L.lowerCircle p) (L.lowerTime p)
  /-- Every common point is a crossing. -/
  exists_crossing : ∀ i j s t, b i s = a j t →
    ∃ p, L.upperCircle p = i ∧ L.lowerCircle p = j ∧ b i (L.upperTime p) = b i s
  /-- No point of two curves is counted twice. -/
  injective : ∀ p q, L.upperCircle p = L.upperCircle q → L.lowerCircle p = L.lowerCircle q →
    b (L.upperCircle p) (L.upperTime p) = b (L.upperCircle p) (L.upperTime q) → p = q
  /-- The signs. -/
  isPositive_iff : ∀ p, L.isPositive p ↔
    IsPositiveFrame (o.orient (a (L.lowerCircle p) (L.lowerTime p)))
      (![(a (L.lowerCircle p)).velocity (L.lowerTime p),
          (b (L.upperCircle p)).velocity (L.upperTime p)] ∘ Fin.cast finrank_euclideanSpace_fin)
  /-- The positions on an upper curve lie within one period. -/
  upper_lt : ∀ p q, L.upperCircle p = L.upperCircle q → |L.upperTime p - L.upperTime q| < 1
  /-- The positions on a lower curve lie within one period. -/
  lower_lt : ∀ p q, L.lowerCircle p = L.lowerCircle q → |L.lowerTime p - L.lowerTime q| < 1

omit [IsManifold (𝓡 2) ∞ F] in
/-- A curve at a time shifted by an integer. -/
theorem apply_add_int (γ : SimpleClosedCurve (𝓡 2) F) (t : ℝ) (z : ℤ) : γ (t + z) = γ t := by
  simpa using γ.periodic.int_mul z t

namespace IsCurveLayout

variable {L : Layout m' m n} {L' : Layout m' m n'}

/-- Positions changed by integers still give a layout of the curves. -/
theorem of_int_shift {L' : Layout m' m n} (h : IsCurveLayout o a b L)
    (hu : L'.upperCircle = L.upperCircle) (hl : L'.lowerCircle = L.lowerCircle)
    (hs : L'.isPositive = L.isPositive)
    (hku : ∀ p, ∃ z : ℤ, L'.upperTime p = L.upperTime p + z)
    (hkl : ∀ p, ∃ z : ℤ, L'.lowerTime p = L.lowerTime p + z)
    (hut : ∀ p q, L.upperCircle p = L.upperCircle q → |L'.upperTime p - L'.upperTime q| < 1)
    (hlt : ∀ p q, L.lowerCircle p = L.lowerCircle q → |L'.lowerTime p - L'.lowerTime q| < 1) :
    IsCurveLayout o a b L' := by
  choose ku hku using hku
  choose kl hkl using hkl
  refine ⟨⟨fun p q hpq he => ?_, fun p q hpq he => ?_⟩, fun p => ?_, fun i j s t hst => ?_,
    fun p q hp hq he => ?_, fun p => ?_, by rw [hu]; exact hut, by rw [hl]; exact hlt⟩
  · rw [hu] at hpq
    rw [hku, hku] at he
    refine h.isSimple.1 p q hpq ?_
    have hd : |((ku q - ku p : ℤ) : ℝ)| < 1 := by
      rw [show ((ku q - ku p : ℤ) : ℝ) = L.upperTime p - L.upperTime q by push_cast; linarith]
      exact h.upper_lt p q hpq
    have : ku q - ku p = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hd)
    have : (ku q : ℝ) = ku p := by exact_mod_cast (sub_eq_zero.1 this)
    linarith
  · rw [hl] at hpq
    rw [hkl, hkl] at he
    refine h.isSimple.2 p q hpq ?_
    have hd : |((kl q - kl p : ℤ) : ℝ)| < 1 := by
      rw [show ((kl q - kl p : ℤ) : ℝ) = L.lowerTime p - L.lowerTime q by push_cast; linarith]
      exact h.lower_lt p q hpq
    have : kl q - kl p = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hd)
    have : (kl q : ℝ) = kl p := by exact_mod_cast (sub_eq_zero.1 this)
    linarith
  · rw [hu, hl, hku, hkl, apply_add_int, apply_add_int]
    exact h.eq_point p
  · obtain ⟨p, hi, hj, hp⟩ := h.exists_crossing i j s t hst
    exact ⟨p, hu ▸ hi, hl ▸ hj, by rw [hku, apply_add_int, hp]⟩
  · rw [hu] at hp he
    rw [hl] at hq
    rw [hku, hku, apply_add_int, apply_add_int] at he
    exact h.injective p q hp hq he
  · rw [hu, hl, hs, hku, hkl, apply_add_int, SimpleClosedCurve.velocity_add_int,
      SimpleClosedCurve.velocity_add_int]
    exact h.isPositive_iff p

/-- Two layouts of the same curves record the same points. -/
theorem exists_equiv (h : IsCurveLayout o a b L) (h' : IsCurveLayout o a b L') :
    ∃ e : Fin n ≃ Fin n', ∀ p, L'.upperCircle (e p) = L.upperCircle p ∧
      L'.lowerCircle (e p) = L.lowerCircle p ∧
      b (L.upperCircle p) (L'.upperTime (e p)) = b (L.upperCircle p) (L.upperTime p) := by
  have hf := fun p => h'.exists_crossing _ _ _ _ (h.eq_point p)
  choose f hfu hfl hfp using hf
  have hinj : Injective f := fun p q hpq => by
    have hp : L.upperCircle p = L.upperCircle q := by rw [← hfu p, hpq, hfu q]
    refine h.injective p q hp (by rw [← hfl p, hpq, hfl q]) ?_
    rw [← hfp p, hpq, hp, hfp q]
  refine ⟨Equiv.ofBijective f ⟨hinj, fun q => ?_⟩, fun p => ⟨hfu p, hfl p, hfp p⟩⟩
  obtain ⟨p, hi, hj, hp⟩ := h.exists_crossing _ _ _ _ (h'.eq_point q)
  exact ⟨p, h'.injective _ _ ((hfu p).trans hi) ((hfl p).trans hj) (by
    rw [hfu p, hfp p, hi, hp])⟩

variable {k : Type u} [Field k] {E : CodeValue k}

/-- All layouts of two families of curves have one value. -/
theorem value_eq (h : IsCurveLayout o a b L) (h' : IsCurveLayout o a b L') :
    L.value E = L'.value E := by
  obtain ⟨e, he⟩ := exists_equiv h h'
  rw [← Layout.value_comap_equiv (E := E) h'.isSimple e]
  have hlow : ∀ p, a (L.lowerCircle p) (L'.lowerTime (e p)) =
      a (L.lowerCircle p) (L.lowerTime p) := fun p => by
    have h₁ := h'.eq_point (e p)
    rw [(he p).1, (he p).2.1, (he p).2.2, h.eq_point p] at h₁
    exact h₁.symm
  refine (Layout.value_eq_of_int_shift h.isSimple (funext fun p => (he p).1)
    (funext fun p => (he p).2.1) (funext fun p => ?_)
    (fun p => (b _).injective_mod _ _ (he p).2.2.symm)
    (fun p => (a _).injective_mod _ _ (hlow p).symm) h.upper_lt
    (fun p q hpq => h'.upper_lt _ _ ((he p).1.trans (hpq.trans (he q).1.symm))) h.lower_lt
    (fun p q hpq => h'.lower_lt _ _ ((he p).2.1.trans (hpq.trans (he q).2.1.symm)))).symm
  obtain ⟨z, hz⟩ := (b _).injective_mod _ _ (he p).2.2.symm
  obtain ⟨w, hw⟩ := (a _).injective_mod _ _ (hlow p).symm
  apply Bool.eq_iff_iff.2
  change (L'.isPositive (e p) : Bool) = true ↔ _
  rw [h'.isPositive_iff, h.isPositive_iff, (he p).1, (he p).2.1, hw, hz,
    SimpleClosedCurve.velocity_add_int, SimpleClosedCurve.velocity_add_int, apply_add_int]

/-- The positions reduced to `[0, 1)`: the lists are rotated. -/
theorem exists_normalised (h : IsCurveLayout o a b L) : ∃ L' : Layout m' m n,
    IsCurveLayout o a b L' ∧
      (∀ p, L'.upperTime p ∈ Ico (0 : ℝ) 1 ∧ L'.lowerTime p ∈ Ico (0 : ℝ) 1) ∧
      (∀ i, L.code.upper i ~r L'.code.upper i) ∧ (∀ j, L.code.lower j ~r L'.code.lower j) ∧
      L'.code.isPositive = L.code.isPositive := by
  let L' : Layout m' m n :=
    { L with upperTime := fun p => Int.fract (L.upperTime p)
             lowerTime := fun p => Int.fract (L.lowerTime p) }
  have hI : ∀ x : ℝ, Int.fract x ∈ Ico (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hsmall : ∀ x y : ℝ, |Int.fract x - Int.fract y| < 1 := fun x y => abs_sub_lt_iff.2
    ⟨by linarith [(hI x).2, (hI y).1], by linarith [(hI y).2, (hI x).1]⟩
  have hu : ∀ p, ∃ z : ℤ, L'.upperTime p = L.upperTime p + z := fun p =>
    ⟨-⌊L.upperTime p⌋, by simp [L', Int.fract, sub_eq_add_neg]⟩
  have hl : ∀ p, ∃ z : ℤ, L'.lowerTime p = L.lowerTime p + z := fun p =>
    ⟨-⌊L.lowerTime p⌋, by simp [L', Int.fract, sub_eq_add_neg]⟩
  exact ⟨L', h.of_int_shift rfl rfl rfl hu hl (fun p q _ => hsmall _ _) fun p q _ => hsmall _ _,
    fun p => ⟨hI _, hI _⟩, Layout.isRotated_code_of_int_shift h.isSimple rfl rfl rfl hu hl
      h.upper_lt (fun p q _ => hsmall _ _) h.lower_lt fun p q _ => hsmall _ _⟩

/-- A layout with positions in `[0, 1)` gives a crossing code. -/
theorem isCrossingCode (h : IsCurveLayout o a b L)
    (hI : ∀ p, L.upperTime p ∈ Ico (0 : ℝ) 1 ∧ L.lowerTime p ∈ Ico (0 : ℝ) 1) :
    IsCrossingCode o a b L.upperList L.lowerList L.isPositive L.lowerTime L.upperTime := by
  have memu : ∀ {i p}, p ∈ L.upperList i ↔ L.upperCircle p = i := mem_circleList
  have meml : ∀ {j p}, p ∈ L.lowerList j ↔ L.lowerCircle p = j := mem_circleList
  refine ⟨fun p => ⟨(hI p).2, (hI p).1⟩, fun p => ?_, fun p => ?_,
    Layout.pairwise_upperList h.isSimple, Layout.pairwise_lowerList h.isSimple,
    fun i j p hi hj => ?_, fun i j s hs t ht hst => ?_, fun i j p hi hj => ?_⟩
  · exact ⟨L.upperCircle p, memu.2 rfl, fun i hi => (memu.1 hi).symm⟩
  · exact ⟨L.lowerCircle p, meml.2 rfl, fun j hj => (meml.1 hj).symm⟩
  · rw [← memu.1 hi, ← meml.1 hj]
    exact h.eq_point p
  · obtain ⟨p, hi, hj, hp⟩ := h.exists_crossing i j s t hst
    have hs' : L.upperTime p = s :=
      (b i).injOn_Ico 0 (by simpa using (hI p).1) (by simpa using hs) hp
    refine ⟨p, ⟨memu.2 hi, meml.2 hj, hs', ?_⟩, ?_⟩
    · refine (a j).injOn_Ico 0 (by simpa using (hI p).2) (by simpa using ht) ?_
      have := h.eq_point p
      rw [hi, hj, hp, hst] at this
      exact this.symm
    · rintro q ⟨hqi, hqj, hqs, -⟩
      refine h.injective q p ((memu.1 hqi).trans hi.symm) ((meml.1 hqj).trans hj.symm) ?_
      rw [memu.1 hqi, hqs, hp]
  · rw [← memu.1 hi, ← meml.1 hj]
    exact h.isPositive_iff p

/-- The value of a layout is that of the curves. -/
theorem isCurveValue (h : IsCurveLayout o a b L) :
    IsCurveValue E o a b (L.value E) := by
  obtain ⟨L', h', hI, -⟩ := h.exists_normalised
  exact ⟨n, _, _, _, _, _, h'.isCrossingCode hI, (h'.value_eq h : L'.value E = _)⟩

end IsCurveLayout

/-- A crossing code is that of a layout of the curves. -/
theorem _root_.Canon.Kuperberg.IsCrossingCode.exists_isCurveLayout {upper : Fin m' → List (Fin n)}
    {lower : Fin m → List (Fin n)} {s : Fin n → Bool} {tA tB : Fin n → ℝ}
    (h : IsCrossingCode o a b upper lower s tA tB) :
    ∃ L : Layout m' m n, IsCurveLayout o a b L ∧ L.code = ⟨upper, lower, s⟩ := by
  choose i hi hiu using h.existsUnique_upper
  choose j hj hju using h.existsUnique_lower
  have memu : ∀ i' p, p ∈ upper i' ↔ i p = i' := fun i' p =>
    ⟨fun hp => (hiu p i' hp).symm, fun hp => hp ▸ hi p⟩
  have meml : ∀ j' p, p ∈ lower j' ↔ j p = j' := fun j' p =>
    ⟨fun hp => (hju p j' hp).symm, fun hp => hp ▸ hj p⟩
  refine ⟨⟨i, j, tB, tA, s⟩, ⟨⟨fun p q hpq he => ?_, fun p q hpq he => ?_⟩,
    fun p => h.eq_point _ _ p (hi p) (hj p), fun i' j' u t hut => ?_, fun p q hp hq he => ?_,
    fun p => h.isPositive_iff _ _ p (hi p) (hj p),
    fun p q _ => abs_sub_lt_iff.2 ⟨by linarith [(h.mem_Ico p).2.2, (h.mem_Ico q).2.1],
      by linarith [(h.mem_Ico q).2.2, (h.mem_Ico p).2.1]⟩,
    fun p q _ => abs_sub_lt_iff.2 ⟨by linarith [(h.mem_Ico p).1.2, (h.mem_Ico q).1.1],
      by linarith [(h.mem_Ico q).1.2, (h.mem_Ico p).1.1]⟩⟩,
    Layout.code_eq memu h.pairwise_upper meml h.pairwise_lower⟩
  · exact List.inj_on_of_nodup_map (f := tB)
      ((List.pairwise_map.2 (h.pairwise_upper (i p))).imp ne_of_lt)
      (hi p) ((memu _ q).2 hpq.symm) he
  · exact List.inj_on_of_nodup_map (f := tA)
      ((List.pairwise_map.2 (h.pairwise_lower (j p))).imp ne_of_lt)
      (hj p) ((meml _ q).2 hpq.symm) he
  · obtain ⟨u', hu', huu⟩ := (b i').periodic.exists_mem_Ico₀ one_pos u
    obtain ⟨t', ht', htt⟩ := (a j').periodic.exists_mem_Ico₀ one_pos t
    obtain ⟨p, ⟨hp, hp', hps, -⟩, -⟩ :=
      h.existsUnique_crossing i' j' u' hu' t' ht' (huu.symm.trans (hut.trans htt))
    refine ⟨p, (memu _ _).1 hp, (meml _ _).1 hp', ?_⟩
    show b i' (tB p) = b i' u
    rw [hps]
    exact huu.symm
  · have hs : tB p = tB q := (b (i p)).injOn_Ico 0 (by simpa using (h.mem_Ico p).2)
      (by simpa using (h.mem_Ico q).2) he
    exact List.inj_on_of_nodup_map (f := tB)
      ((List.pairwise_map.2 (h.pairwise_upper (i p))).imp ne_of_lt)
      (hi p) ((memu _ q).2 hp.symm) hs

/-- Two families of disjoint curves with transverse members have a layout. -/
theorem exists_isCurveLayout [T2Space F]
    (o : ManifoldOrientation (𝓡 2) F) (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hab : ∀ i j, (a j).IsTransverse (b i)) :
    ∃ (n : ℕ) (L : Layout m' m n), IsCurveLayout o a b L := by
  classical
  have : ∀ i j, Finite (Ico (0 : ℝ) 1 ∩ (b i).toFun ⁻¹' (a j).range : Set ℝ) := fun i j =>
    ((finite_crossings o (hab i j) 0 1).subset
      (inter_subset_inter_left _ Ico_subset_Icc_self)).to_subtype
  set X := Σ x : Fin m' × Fin m, (Ico (0 : ℝ) 1 ∩ (b x.1).toFun ⁻¹' (a x.2).range : Set ℝ)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  let x := fun p => e.symm p
  have hT : ∀ p, ∃ t ∈ Ico (0 : ℝ) 1, (a (x p).1.2) t = (b (x p).1.1) (x p).2 := fun p => by
    obtain ⟨t, ht⟩ := (x p).2.2.2
    obtain ⟨t', ht', htt⟩ := (a (x p).1.2).periodic.exists_mem_Ico₀ one_pos t
    exact ⟨t', ht', htt.symm.trans ht⟩
  choose T hT hTe using hT
  let i := fun p => (x p).1.1
  let j := fun p => (x p).1.2
  let s : Fin n → ℝ := fun p => (x p).2
  have hext : ∀ y z : X, y.1.1 = z.1.1 → y.1.2 = z.1.2 → (y.2 : ℝ) = z.2 → y = z := by
    rintro ⟨⟨i₁, j₁⟩, u⟩ ⟨⟨i₂, j₂⟩, v⟩ h₁ h₂ h₃
    subst h₁ h₂
    obtain rfl : u = v := Subtype.ext h₃
    rfl
  have hinj : ∀ p q, i p = i q → j p = j q → s p = s q → p = q := fun p q h₁ h₂ h₃ =>
    e.symm.injective (hext _ _ h₁ h₂ h₃)
  refine ⟨n, ⟨i, j, s, T, fun p => decide (IsPositiveFrame (o.orient (a (j p) (T p)))
    (![(a (j p)).velocity (T p), (b (i p)).velocity (s p)] ∘
      Fin.cast finrank_euclideanSpace_fin))⟩, ⟨fun p q hpq he => ?_, fun p q hpq he => ?_⟩,
    fun p => (hTe p).symm, fun i' j' u t hut => ?_, fun p q hp hq he => ?_,
    fun p => decide_eq_true_iff, fun p q _ => ?_, fun p q _ => ?_⟩
  · change i p = i q at hpq
    change s p = s q at he
    refine hinj p q hpq ?_ he
    by_contra hne
    have hq : a (j q) (T q) = b (i p) (s p) := by
      rw [hpq, he]
      exact hTe q
    exact disjoint_left.1 (ha hne) ⟨T p, hTe p⟩ ⟨T q, hq⟩
  · change j p = j q at hpq
    change T p = T q at he
    have hpt : b (i p) (s p) = b (i q) (s q) := by
      rw [← hTe p, ← hTe q, show (x p).1.2 = (x q).1.2 from hpq, he]
    by_cases hi : i p = i q
    · refine hinj p q hi hpq ((b (i p)).injOn_Ico 0 (by simpa using (x p).2.2.1)
        (by simpa [s] using (x q).2.2.1) ?_)
      rw [hpt, hi]
    · exact (disjoint_left.1 (hb hi) ⟨s p, rfl⟩ ⟨s q, hpt.symm⟩).elim
  · obtain ⟨u', hu', huu⟩ := (b i').periodic.exists_mem_Ico₀ one_pos u
    let y : X := ⟨(i', j'), u', hu', t, hut.symm.trans huu⟩
    have hy : x (e y) = y := e.symm_apply_apply y
    refine ⟨e y, congrArg (fun z : X => z.1.1) hy, congrArg (fun z : X => z.1.2) hy, ?_⟩
    show b i' (s (e y)) = b i' u
    rw [show s (e y) = u' from congrArg (fun z : X => (z.2 : ℝ)) hy]
    exact huu.symm
  · change i p = i q at hp
    change j p = j q at hq
    exact hinj p q hp hq ((b (i p)).injOn_Ico 0 (by simpa using (x p).2.2.1)
      (by simpa [s] using (x q).2.2.1) he)
  · exact abs_sub_lt_iff.2 ⟨by linarith [(x p).2.2.1.2, (x q).2.2.1.1],
      by linarith [(x q).2.2.1.2, (x p).2.2.1.1]⟩
  · exact abs_sub_lt_iff.2 ⟨by linarith [(hT p).2, (hT q).1], by linarith [(hT q).2, (hT p).1]⟩

variable {k : Type u} [Field k] {E : CodeValue k}

/-- Two families of disjoint curves with transverse members have a value. -/
theorem exists_isCurveValue [T2Space F] (o : ManifoldOrientation (𝓡 2) F)
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hab : ∀ i j, (a j).IsTransverse (b i)) : ∃ z, IsCurveValue E o a b z := by
  obtain ⟨_, L, hL⟩ := exists_isCurveLayout o ha hb hab
  exact ⟨_, hL.isCurveValue⟩

/-- The value of two families of curves does not depend on numbering and base points. -/
theorem IsCurveValue.unique {z z' : k} (h : IsCurveValue E o a b z)
    (h' : IsCurveValue E o a b z') : z = z' := by
  obtain ⟨_, _, _, _, _, _, hc, rfl⟩ := h
  obtain ⟨_, _, _, _, _, _, hc', rfl⟩ := h'
  obtain ⟨L, hL, hv⟩ := hc.exists_isCurveLayout
  obtain ⟨L', hL', hv'⟩ := hc'.exists_isCurveLayout
  rw [← hv, ← hv']
  exact hL.value_eq hL'

end Canon.CodeValue

end
