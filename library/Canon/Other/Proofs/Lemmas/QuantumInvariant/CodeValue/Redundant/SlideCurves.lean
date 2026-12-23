import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandSign
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.LayoutPlanar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.BandCopy
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.SlideLayout

/-!
# A slide of curves

A lower curve `C` follows a curve `S` and, in one block, a thin parallel of another lower curve,
apart from pieces which miss the upper family. Then exchanging `S` for `C` keeps the value.

## Main results

* `CodeValue.exists_slide_band`
-/

noncomputable section

open Set Function Module Filter Topology
open scoped Manifold ContDiff

namespace Canon.CodeValue

universe u

/-- Finitely many reals are separated, and the distances below one stay below it with a margin. -/
theorem exists_separation {A : Set ℝ} (hA : A.Finite) :
    ∃ η > 0, ∀ x ∈ A, ∀ y ∈ A, (x ≠ y → 2 * η < |x - y|) ∧ (|x - y| < 1 → |x - y| + 2 * η < 1) := by
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ x ∈ A, ∀ y ∈ A,
      (x ≠ y → 2 * η < |x - y|) ∧ (|x - y| < 1 → |x - y| + 2 * η < 1) := by
    refine (eventually_all_finite hA).2 fun x _ => (eventually_all_finite hA).2 fun y _ => ?_
    refine Filter.Eventually.and ?_ ?_
    · rcases eq_or_ne x y with h | h
      · exact .of_forall fun η h' => absurd h h'
      · exact (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
          (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 h)))).mono fun η h' _ => h'
    · by_cases h : |x - y| < 1
      · exact (((continuous_const.add (continuous_const.mul continuous_id)).tendsto' (0 : ℝ)
          |x - y| (by simp)).eventually (gt_mem_nhds h)).mono fun η h' _ => h'
      · exact .of_forall fun η h' => absurd h' h
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨ε / 2, half_pos hε,
    hb (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)⟩

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  {k : Type u} [Field k] {E : CodeValue k} {g m : ℕ}

/-- For thin parallels of the core `a j₀` of a band: a curve `C` that at its crossings with the
upper family runs along the parallel or along a curve `S`, meeting the crossings of the parallel
in one block, may replace `S`. -/
theorem exists_slide_band (o : ManifoldOrientation (𝓡 2) F)
    {a : Fin g → SimpleClosedCurve (𝓡 2) F} {b : Fin m → SimpleClosedCurve (𝓡 2) F}
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hab : ∀ i j, (a j).IsTransverse (b i)) (hA : ContainsCutSystem a)
    (hB : ContainsCutSystem b) (j₀ : Fin g) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) (hcore : ∀ t, a j₀ t = e (t, 0))
    (h0 : ∀ i, e (0, 0) ∉ (b i).range) :
    ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, ∀ S C : SimpleClosedCurve (𝓡 2) F,
      (∀ j, Disjoint (a j).range S.range) → (∀ j, Disjoint (a j).range C.range) →
      (∀ i, S.IsTransverse (b i)) →
      (∀ i, ∀ x ∈ S.range ∩ (b i).range, x ∉ e '' (univ ×ˢ Icc 0 s)) →
      (∀ i, S 0 ∉ (b i).range) → (∀ i, C 0 ∉ (b i).range) →
      ∀ (hole : ℝ → Prop) (φ ψ : ℝ → ℝ) (θ : ℝ),
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, C t ∈ (b i).range →
        (hole t → φ t ∈ Ioo (0 : ℝ) 1 ∧ C t = e (φ t, s) ∧
          ∃ l > (0 : ℝ), C.velocity t = l • (he.parallel s).velocity (φ t)) ∧
        (¬hole t → ψ t ∈ Ioo (0 : ℝ) 1 ∧ C t = S (ψ t) ∧
          ∃ l > (0 : ℝ), C.velocity t = l • S.velocity (ψ t))) →
      (∀ i, ∀ v ∈ Ioo (0 : ℝ) 1, e (v, s) ∈ (b i).range →
        ∃ t ∈ Ioo (0 : ℝ) 1, hole t ∧ φ t = v ∧ C t = e (v, s)) →
      (∀ i, ∀ w ∈ Ioo (0 : ℝ) 1, S w ∈ (b i).range →
        ∃ t ∈ Ioo (0 : ℝ) 1, ¬hole t ∧ ψ t = w ∧ C t = S w) →
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, C t ∈ ⋃ i, (b i).range →
        C t' ∈ ⋃ i, (b i).range →
        (hole t → hole t' → t < t' → φ t < φ t') ∧
        (¬hole t → ¬hole t' → t < t' → (θ ≤ ψ t ↔ θ ≤ ψ t') → ψ t < ψ t') ∧
        (¬hole t → hole t' → (t < t' ↔ θ ≤ ψ t)) ∧
        (¬hole t → ¬hole t' → θ ≤ ψ t → ψ t' < θ → t < t')) →
      (∀ i, C.IsTransverse (b i)) ∧
        ∀ z, IsCurveValue E o (Fin.snoc a C) b z ↔
          IsCurveValue E o (Fin.snoc a S) b z := by
  classical
  obtain ⟨σ, hσ⟩ := he.exists_sign o
  have hcore0 : (a j₀).toFun = (he.parallel 0).toFun := funext hcore
  have hvel : ∀ t, (a j₀).velocity t = (he.parallel 0).velocity t := fun t => by
    unfold SimpleClosedCurve.velocity
    rw [hcore0]
  have hp0 : ∀ i, (he.parallel 0).IsTransverse (b i) := fun i u w h => by
    rw [← hvel]
    exact hab i j₀ u w ((hcore u).trans h)
  -- the separation of the old crossings
  have hperb : ∀ (i : Fin m) (t : ℝ) (z : ℤ), b i (t + z) = b i t := fun i t z =>
    apply_add_int (b i) t z
  obtain ⟨η, hη, hηB, hηA⟩ : ∃ η > 0,
      (∀ i, ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, b i t ∈ ⋃ j, (a j).range →
        b i t' ∈ ⋃ j, (a j).range →
          (t ≠ t' → 2 * η < |t - t'|) ∧ (|t - t'| < 1 → |t - t'| + 2 * η < 1)) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, a j₀ t ∈ ⋃ i, (b i).range →
        a j₀ t' ∈ ⋃ i, (b i).range → t ≠ t' → 2 * η < |t - t'| := by
    set A : Set ℝ := (⋃ i, ⋃ j, Icc (0 : ℝ) 1 ∩ (b i).toFun ⁻¹' (a j).range) ∪
      ⋃ i, Icc (0 : ℝ) 1 ∩ (a j₀).toFun ⁻¹' (b i).range
    have hA : A.Finite := (finite_iUnion fun i => finite_iUnion fun j =>
      finite_crossings o (hab i j) 0 1).union
      (finite_iUnion fun i => finite_crossings o (hab i j₀).symm 0 1)
    obtain ⟨η, hη, h⟩ := exists_separation hA
    refine ⟨η, hη, fun i t ht t' ht' hbt hbt' => ?_, fun t ht t' ht' hat hat' hne => ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hbt
      obtain ⟨j', hj'⟩ := mem_iUnion.1 hbt'
      exact h t (.inl (mem_iUnion₂.2 ⟨i, j, Ico_subset_Icc_self ht, hj⟩))
        t' (.inl (mem_iUnion₂.2 ⟨i, j', Ico_subset_Icc_self ht', hj'⟩))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hat
      obtain ⟨i', hi'⟩ := mem_iUnion.1 hat'
      exact (h t (.inr (mem_iUnion.2 ⟨i, Ico_subset_Icc_self ht, hi⟩))
        t' (.inr (mem_iUnion.2 ⟨i', Ico_subset_Icc_self ht', hi'⟩))).1 hne
  obtain ⟨δ, hδ, hδc⟩ := he.exists_copy o b hp0 h0 hη
  refine ⟨δ, hδ, fun s hs S C hSa hCa hSb hout hS0 hC0 hole φ ψ θ hcase hontoP hontoS horder => ?_⟩
  obtain ⟨hPb, hP0, U, V, hUV, hsurj⟩ := hδc s hs
  -- a common point of `C` and the upper family, in one period
  have hnorm : ∀ i t u, b i u = C t → ∃ t' ∈ Ioo (0 : ℝ) 1, ∃ z : ℤ, t = t' + z ∧
      b i u = C t' := fun i t u h => by
    have hf : C (Int.fract t) = C t := by
      rw [← apply_add_int C (Int.fract t) ⌊t⌋, Int.fract_add_floor]
    refine ⟨_, ⟨(Int.fract_nonneg t).lt_of_ne fun h' => hC0 i ⟨u, ?_⟩, Int.fract_lt_one t⟩, ⌊t⌋,
      (Int.fract_add_floor t).symm, h.trans hf.symm⟩
    exact h.trans (by rw [← hf, ← h'])
  have hCb : ∀ i, C.IsTransverse (b i) := fun i t u h => by
    obtain ⟨t', ht', z, rfl, h'⟩ := hnorm i t u h.symm
    obtain ⟨h₁, h₂⟩ := hcase i t' ht' ⟨u, h'⟩
    have hspan : ∀ {w : EuclideanSpace ℝ (Fin 2)} {l : ℝ}, 0 < l →
        Submodule.span ℝ {w, (b i).velocity u} = ⊤ →
          Submodule.span ℝ {l • w, (b i).velocity u} = ⊤ := fun {w l} hl hw => by
      rw [Submodule.span_insert, Submodule.span_singleton_smul_eq hl.ne'.isUnit,
        ← Submodule.span_insert, hw]
    rw [SimpleClosedCurve.velocity_add_int]
    by_cases hh : hole t'
    · obtain ⟨-, hC, l, hl, hv⟩ := h₁ hh
      rw [hv]
      exact hspan hl (hPb i (φ t') u (show e (φ t', s) = b i u from hC.symm.trans h'.symm))
    · obtain ⟨-, hC, l, hl, hv⟩ := h₂ hh
      rw [hv]
      exact hspan hl (hSb i (ψ t') u (hC.symm.trans h'.symm))
  refine ⟨hCb, ?_⟩
  set aS : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F := Fin.snoc a S with haS
  obtain ⟨n, L₀, hL₀⟩ := exists_isCurveLayout o (a := aS) (b := b) (fun i j hij => by
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [aS] at hij ⊢
      exacts [(hSa _).symm, hSa _, ha hij]) hb
    (fun i j => by cases j using Fin.lastCases <;> simp [aS, hab i, hSb i])
  obtain ⟨L, hL, hI, -⟩ := hL₀.exists_normalised
  let tB := L.upperTime
  let tA := L.lowerTime
  let iu := L.upperCircle
  -- the old crossings
  have hmem : ∀ p, L.lowerCircle p = (Fin.last g) ∨
      ∃ j : Fin g, L.lowerCircle p = j.castSucc ∧ b (iu p) (tB p) = a j (tA p) := fun p => by
    rcases Fin.eq_castSucc_or_eq_last (L.lowerCircle p) with ⟨j, hj⟩ | hj
    · refine .inr ⟨j, hj, ?_⟩
      have := hL.eq_point p
      rw [hj] at this
      simpa [aS] using this
    · exact .inl hj
  have hold : ∀ {p}, L.lowerCircle p ≠ Fin.last g → b (iu p) (tB p) ∈ ⋃ j, (a j).range :=
    fun {p} hp => by
      obtain ⟨j, -, h⟩ := (hmem p).resolve_left hp
      exact mem_iUnion.2 ⟨j, h ▸ ⟨_, rfl⟩⟩
  have hS : ∀ {p}, L.lowerCircle p = Fin.last g →
      b (iu p) (tB p) = S (tA p) ∧ tA p ∈ Ioo (0 : ℝ) 1 := fun {p} hp => by
    have h := hL.eq_point p
    rw [hp] at h
    simp only [aS, Fin.snoc_last] at h
    exact ⟨h, (hI p).2.1.lt_of_ne fun h' => hS0 (iu p) ⟨tB p, h.trans (by rw [← h'])⟩, (hI p).2.2⟩
  have hj : ∀ {p}, L.lowerCircle p = j₀.castSucc → b (iu p) (tB p) = e (tA p, 0) := fun {p} hp => by
    have h := hL.eq_point p
    rw [hp] at h
    simp only [aS, Fin.snoc_castSucc] at h
    exact h.trans (hcore _)
  have hjlast : ∀ {p}, L.lowerCircle p = j₀.castSucc → L.lowerCircle p ≠ Fin.last g :=
    fun {p} hp h => (Fin.castSucc_lt_last j₀).ne (hp.symm.trans h)
  have hmateA : ∀ p, L.lowerCircle p = j₀.castSucc → ∃ t ∈ Ioo (0 : ℝ) 1, hole t ∧
      φ t = V (iu p) (tB p) ∧ C t = e (V (iu p) (tB p), s) := fun p hp => by
    obtain ⟨h, -, -, hv, -⟩ := hUV (iu p) (tB p) (hI p).1 (tA p) (hI p).2 (hj hp)
    exact hontoP (iu p) _ hv ⟨_, h⟩
  have holdA : ∀ p, L.lowerCircle p = Fin.last g →
      ∃ t ∈ Ioo (0 : ℝ) 1, ¬hole t ∧ ψ t = tA p ∧ C t = S (tA p) := fun p hp =>
    hontoS (iu p) _ (hS hp).2 ⟨_, (hS hp).1⟩
  choose! TM hTM hTMh hTMφ hTMC using hmateA
  choose! TS hTS hTSh hTSψ hTSC using holdA
  let P := {p : Fin n // L.lowerCircle p = j₀.castSucc}
  let X := Fintype.equivFin (Fin n ⊕ P)
  let L₁ : Layout m (g + 1) (Fintype.card (Fin n ⊕ P)) :=
    { upperCircle := fun x => Sum.elim iu (fun p => iu p.1) (X.symm x)
      lowerCircle := fun x => Sum.elim L.lowerCircle (fun _ => Fin.last g) (X.symm x)
      upperTime := fun x => Sum.elim tB (fun p => U (iu p.1) (tB p.1)) (X.symm x)
      lowerTime := fun x => Sum.elim
        (fun p => if L.lowerCircle p = Fin.last g then TS p else tA p)
        (fun p => TM p.1) (X.symm x)
      isPositive := fun x => Sum.elim L.isPositive (fun p => L.isPositive p.1) (X.symm x) }
  -- times of the mates
  have hU : ∀ {p}, L.lowerCircle p = j₀.castSucc →
      b (iu p) (U (iu p) (tB p)) = e (V (iu p) (tB p), s) ∧
      |U (iu p) (tB p) - tB p| < η ∧ U (iu p) (tB p) ≠ tB p ∧
      |V (iu p) (tB p) - tA p| < η := fun {p} hp => by
    obtain ⟨h₁, h₂, h₃, -, -, h₄, -⟩ := hUV (iu p) (tB p) (hI p).1 (tA p) (hI p).2 (hj hp)
    exact ⟨h₁, h₂, h₄, h₃⟩
  have hSout : ∀ {p q}, L.lowerCircle p = j₀.castSucc → L.lowerCircle q = Fin.last g →
      iu p = iu q → ∀ z : ℤ, tB q + z ∉ uIcc (tB p) (U (iu p) (tB p)) :=
    fun {p q} hp hq hi z hz => by
    obtain ⟨-, -, -, -, -, -, -, h⟩ := hUV (iu p) (tB p) (hI p).1 (tA p) (hI p).2 (hj hp)
    have h' := h _ hz
    rw [hperb, hi, (hS hq).1] at h'
    exact hout (iu q) _ ⟨⟨_, rfl⟩, ⟨_, (hS hq).1⟩⟩ h'
  have hsep : ∀ {p q}, L.lowerCircle p ≠ Fin.last g → L.lowerCircle q ≠ Fin.last g →
      iu p = iu q → (tB p ≠ tB q → 2 * η < |tB p - tB q|) ∧ |tB p - tB q| + 2 * η < 1 :=
    fun {p q} hp hq hi => by
      have h := hηB (iu p) (tB p) (hI p).1 (tB q) (hI q).1 (hold hp) (hi ▸ hold hq)
      exact ⟨h.1, h.2 (hL.upper_lt p q hi)⟩
  have hne : ∀ {p q}, iu p = iu q → p ≠ q → tB p ≠ tB q := fun hi hpq h =>
    hpq (hL.isSimple.1 _ _ hi h)
  have hmate_order : ∀ {p q}, L.lowerCircle p = j₀.castSucc → L.lowerCircle q = j₀.castSucc →
      tA p < tA q → TM p < TM q := fun {p q} hp hq hlt => by
    have hd := hηA (tA p) (hI p).2 (tA q) (hI q).2
      (mem_iUnion.2 ⟨iu p, tB p, (hj hp).trans (hcore _).symm⟩)
      (mem_iUnion.2 ⟨iu q, tB q, (hj hq).trans (hcore _).symm⟩) hlt.ne
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at hd
    have h₁ := abs_lt.1 (hU hp).2.2.2
    have h₂ := abs_lt.1 (hU hq).2.2.2
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h | h
    · have := hTMφ _ hq
      rw [h, hTMφ _ hp] at this
      linarith
    · have := (horder _ (hTM _ hq) _ (hTM _ hp) (mem_iUnion.2
          ⟨iu q, _, (hU hq).1.trans (hTMC _ hq).symm⟩)
        (mem_iUnion.2 ⟨iu p, _, (hU hp).1.trans (hTMC _ hp).symm⟩)).1 (hTMh _ hq) (hTMh _ hp) h
      rw [hTMφ _ hp, hTMφ _ hq] at this
      linarith
  have hmemS : ∀ {p}, L.lowerCircle p = Fin.last g → C (TS p) ∈ ⋃ i, (b i).range := fun {p} hp =>
    mem_iUnion.2 ⟨iu p, _, (hS hp).1.trans (hTSC _ hp).symm⟩
  have hmemM : ∀ {p}, L.lowerCircle p = j₀.castSucc → C (TM p) ∈ ⋃ i, (b i).range := fun {p} hp =>
    mem_iUnion.2 ⟨iu p, _, (hU hp).1.trans (hTMC _ hp).symm⟩
  have hupper_lt : ∀ x y, L₁.upperCircle x = L₁.upperCircle y →
      |L₁.upperTime x - L₁.upperTime y| < 1 := by
    have hPS : ∀ {p q}, L.lowerCircle p = j₀.castSucc → L.lowerCircle q = Fin.last g →
        iu p = iu q → |U (iu p) (tB p) - tB q| < 1 := fun {p q} hp hq hi => by
      have h₁ := abs_lt.1 (hU hp).2.1
      refine abs_sub_lt_iff.2 ⟨not_le.1 fun h => ?_, not_le.1 fun h => ?_⟩
      · refine hSout hp hq hi 1 (mem_uIcc.2 (.inl ⟨?_, ?_⟩)) <;> push_cast
        · linarith [(hI p).1.2, (hI q).1.1]
        · linarith
      · refine hSout hp hq hi (-1) (mem_uIcc.2 (.inr ⟨?_, ?_⟩)) <;> push_cast
        · linarith
        · linarith [(hI p).1.1, (hI q).1.2]
    have hPo : ∀ {p q}, L.lowerCircle p = j₀.castSucc → iu p = iu q →
        |U (iu p) (tB p) - tB q| < 1 := fun {p q} hp hi => by
      by_cases hq : L.lowerCircle q = Fin.last g
      · exact hPS hp hq hi
      · have h := (hsep (hjlast hp) hq hi).2
        linarith [abs_sub_le (U (iu p) (tB p)) (tB p) (tB q), (hU hp).2.1]
    intro x y hxy
    obtain ⟨x, rfl⟩ := X.surjective x
    obtain ⟨y, rfl⟩ := X.surjective y
    rcases x with p | ⟨p, hp⟩ <;> rcases y with q | ⟨q, hq⟩ <;>
      simp only [L₁, X.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at hxy ⊢
    · exact hL.upper_lt p q hxy
    · exact abs_sub_comm (tB p) _ ▸ hPo hq hxy.symm
    · exact hPo hp hxy
    · have h := (hsep (hjlast hp) (hjlast hq) hxy).2
      linarith [abs_sub_le (U (iu p) (tB p)) (tB p) (U (iu q) (tB q)),
        abs_sub_le (tB p) (tB q) (U (iu q) (tB q)), (hU hp).2.1, (hU hq).2.1,
        abs_sub_comm (U (iu q) (tB q)) (tB q)]
  have hsimple : L₁.IsSimple := by
    constructor <;> intro x y hxy he' <;> obtain ⟨x, rfl⟩ := X.surjective x <;>
      obtain ⟨y, rfl⟩ := X.surjective y <;>
      rcases x with p | ⟨p, hp⟩ <;> rcases y with q | ⟨q, hq⟩ <;>
      simp only [L₁, X.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at hxy he' <;>
      refine congrArg X ?_
    · exact congrArg _ (hL.isSimple.1 p q hxy he')
    · exfalso
      by_cases hp : L.lowerCircle p = Fin.last g
      · exact hSout hq hp hxy.symm 0 (by simp [he'])
      · rcases eq_or_ne p q with rfl | hpq
        · exact (hU hq).2.2.1 he'.symm
        · have := (hsep hp (hjlast hq) hxy).1 (hne hxy hpq)
          rw [show tB p = _ from he'] at this
          linarith [(hU hq).2.1]
    · exfalso
      by_cases hq : L.lowerCircle q = Fin.last g
      · exact hSout hp hq hxy 0 (by simp [← he'])
      · rcases eq_or_ne p q with rfl | hpq
        · exact (hU hp).2.2.1 he'
        · have := (hsep (hjlast hp) hq hxy).1 (hne hxy hpq)
          rw [show tB q = _ from he'.symm, abs_sub_comm] at this
          linarith [(hU hp).2.1]
    · refine congrArg Sum.inr (Subtype.ext (by_contra fun hpq => ?_))
      have h := (hsep (hjlast hp) (hjlast hq) hxy).1 (hne hxy hpq)
      have h₁ := abs_lt.1 (hU hp).2.1
      have h₂ := abs_lt.1 (hU hq).2.1
      rcases lt_abs.1 h with h | h <;> linarith
    · refine congrArg _ (hL.isSimple.2 p q hxy ?_)
      by_cases hp : L.lowerCircle p = Fin.last g
      · have hq := hxy ▸ hp
        simp only [if_pos hp, if_pos hq] at he'
        show tA p = tA q
        rw [← hTSψ _ hp, ← hTSψ _ hq, he']
      · have hq : L.lowerCircle q ≠ Fin.last g := hxy ▸ hp
        simpa only [if_neg hp, if_neg hq] using he'
    · exfalso
      rw [if_pos hxy] at he'
      exact hTSh _ hxy (he' ▸ hTMh _ hq)
    · exfalso
      rw [if_pos hxy.symm] at he'
      exact hTSh _ hxy.symm (he' ▸ hTMh _ hp)
    · refine congrArg Sum.inr (Subtype.ext (by_contra fun hpq => ?_))
      rcases lt_trichotomy (tA p) (tA q) with h | h | h
      · exact (hmate_order hp hq h).ne he'
      · exact hpq (hL.isSimple.2 p q (hp.trans hq.symm) h)
      · exact (hmate_order hq hp h).ne he'.symm
  have hL₁ : IsCurveLayout o (Fin.snoc a C) b L₁ := by
    refine ⟨hsimple, fun x => ?_, fun i j u t hut => ?_, fun x y hx hy he' => ?_, fun x => ?_,
      hupper_lt, fun x y hxy => ?_⟩
    · obtain ⟨x, rfl⟩ := X.surjective x
      rcases x with p | ⟨p, hp⟩ <;>
        simp only [L₁, X.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
      · rcases hmem p with h | ⟨j, h, hbj⟩
        · rw [h, Fin.snoc_last, if_pos rfl, hTSC _ h]
          exact (hS h).1
        · rw [h, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last j).ne]
          exact hbj
      · exact (hU hp).1.trans (hTMC _ hp).symm
    · cases j using Fin.lastCases with
      | cast j =>
        rw [Fin.snoc_castSucc] at hut
        obtain ⟨p, hpi, hpj, hpe⟩ := hL.exists_crossing i j.castSucc u t (by simpa [aS] using hut)
        exact ⟨X (.inl p), by simpa [L₁] using hpi, by simpa [L₁] using hpj,
          by simpa [L₁, tB] using hpe⟩
      | last =>
        rw [Fin.snoc_last] at hut
        obtain ⟨t', ht', -, -, h'⟩ := hnorm i t u hut
        obtain ⟨h₁, h₂⟩ := hcase i t' ht' ⟨u, h'⟩
        by_cases hh : hole t'
        · obtain ⟨-, hC, -⟩ := h₁ hh
          obtain ⟨t₀, ht₀, ⟨v₀, hv₀⟩, z, rfl⟩ := hsurj i u (φ t') (h'.trans hC)
          obtain ⟨p, hpi, hpj, hpe⟩ := hL.exists_crossing i j₀.castSucc t₀ v₀
            (by simp only [aS, Fin.snoc_castSucc, hcore]; exact hv₀.symm)
          have hpt : tB p = t₀ := (b i).injOn_Ico 0 (by simpa [tB] using (hI p).1)
            (by simpa using ht₀) hpe
          exact ⟨X (.inr ⟨p, hpj⟩), by simpa [L₁] using hpi, by simp [L₁],
            by simp [L₁, iu, hpi, hpt, hperb]⟩
        · obtain ⟨-, hC, -⟩ := h₂ hh
          obtain ⟨p, hpi, hpj, hpe⟩ := hL.exists_crossing i (Fin.last g) u (ψ t')
            (by simpa [aS] using h'.trans hC)
          exact ⟨X (.inl p), by simpa [L₁] using hpi, by simpa [L₁] using hpj,
            by simpa [L₁, tB] using hpe⟩
    · refine hsimple.1 x y hx ?_
      obtain ⟨z, hz⟩ := (b _).injective_mod _ _ he'
      have h := hupper_lt x y hx
      have : z = 0 := Int.abs_lt_one_iff.1 (by
        have : |(z : ℝ)| < 1 := by
          rw [abs_sub_comm, hz, add_sub_cancel_left] at h
          exact h
        exact_mod_cast this)
      simp [hz, this]
    · obtain ⟨x, rfl⟩ := X.surjective x
      rcases x with p | ⟨p, hp⟩ <;>
        simp only [L₁, X.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
      · have hsign := hL.isPositive_iff p
        rcases hmem p with h | ⟨j, h, hbj⟩
        · rw [h] at hsign
          simp only [aS, Fin.snoc_last] at hsign
          rw [h, Fin.snoc_last, if_pos rfl, hsign]
          obtain ⟨-, hC, l, hl, hv⟩ := (hcase (iu p) _ (hTS _ h)
            ⟨tB p, (hS h).1.trans (hTSC _ h).symm⟩).2 (hTSh _ h)
          rw [hv, hTSψ _ h, hTSC _ h, ← one_smul ℝ ((b (iu p)).velocity (tB p))]
          exact Iff.symm ((isPositiveFrame_planeFrame_smul_iff _ hl one_pos).trans
            (by rw [one_smul]; rfl))
        · rw [h] at hsign
          simp only [aS, Fin.snoc_castSucc] at hsign
          rw [h, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last j).ne]
          exact hsign
      · obtain ⟨hbU, -, -, -, -, -, hder, -⟩ := hUV (iu p) (tB p) (hI p).1 (tA p) (hI p).2 (hj hp)
        obtain ⟨-, hC, l, hl, hv⟩ := (hcase (iu p) _ (hTM _ hp)
          ⟨_, (hU hp).1.trans (hTMC _ hp).symm⟩).1 (hTMh _ hp)
        have hsign := hL.isPositive_iff p
        rw [hp] at hsign
        simp only [aS, Fin.snoc_castSucc, hcore, hvel] at hsign
        have hd : ∀ {u v : ℝ} {s' : ℝ}, b (iu p) u = e (v, s') →
            (he.parallel s').IsTransverse (b (iu p)) →
              deriv (fun u => bandHeight e (b (iu p) u)) u ≠ 0 := fun {u v s'} h htr =>
          (he.isTransverse_parallel_iff _ _).1 htr u ⟨_, h.symm⟩ (by rw [h, he.bandHeight_apply])
        rw [hsign, hv, hTMφ _ hp, hTMC _ hp, ← one_smul ℝ ((b (iu p)).velocity (U (iu p) (tB p)))]
        refine (hσ (b (iu p)) 0 (tA p) (tB p) (hj hp).symm (hd (hj hp) (hp0 _))).trans ?_
        refine Iff.symm (((isPositiveFrame_planeFrame_smul_iff _ hl one_pos).trans
          Iff.rfl).trans (((hσ (b (iu p)) s (V (iu p) (tB p)) _ hbU.symm
            (hd hbU (hPb _))).trans (iff_congr hder Iff.rfl))))
    · obtain ⟨x, rfl⟩ := X.surjective x
      obtain ⟨y, rfl⟩ := X.surjective y
      have hrange : ∀ z, L₁.lowerTime (X z) ∈ Ico (0 : ℝ) 1 := fun z => by
        rcases z with p | ⟨p, hp⟩ <;>
          simp only [L₁, X.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
        · split
          exacts [Ioo_subset_Ico_self (hTS _ ‹_›), (hI p).2]
        · exact Ioo_subset_Ico_self (hTM _ hp)
      exact abs_sub_lt_iff.2
        ⟨by linarith [(hrange x).2, (hrange y).1], by linarith [(hrange y).2, (hrange x).1]⟩
  let old : Fin n → Fin (Fintype.card (Fin n ⊕ P)) := fun p => X (.inl p)
  let mate : Fin n → Fin (Fintype.card (Fin n ⊕ P)) := fun p =>
    if h : L.lowerCircle p = j₀.castSucc then X (.inr ⟨p, h⟩) else X (.inl p)
  have hmt : ∀ {p} (h : L.lowerCircle p = j₀.castSucc), mate p = X (.inr ⟨p, h⟩) :=
    fun {p} h => dif_pos h
  have hdis : ∀ T : SimpleClosedCurve (𝓡 2) F, (∀ j, Disjoint (a j).range T.range) →
      Pairwise fun i j => Disjoint ((Fin.snoc a T : Fin (g + 1) → _) i).range
        ((Fin.snoc a T : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F) j).range := fun T hT i j hij => by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp at hij ⊢
    exacts [(hT _).symm, hT _, ha hij]
  have hcut : ∀ T, ContainsCutSystem (Fin.snoc a T : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F) :=
    fun T => hA.of_range_eq fun i => ⟨i.castSucc, by simp⟩
  have hval : L₁.value E = L.value E := by
    refine Layout.value_slide hL.isSimple (c := Fin.last g) (j := j₀.castSucc)
      (Fin.castSucc_lt_last j₀).ne' σ θ old mate ?_
      (fun p => by simp [L₁, old, iu]) (fun p hp => by simp [L₁, hmt hp, iu])
      (fun p => by simp [L₁, old]) (fun p hp => by simp [L₁, hmt hp])
      (fun p => by simp [L₁, old]) (fun p hp => by simp [L₁, hmt hp])
      (fun p => by simp [L₁, old, tB]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (hL.isPlanarPair (hdis S hSa) hb
        (fun i j => by cases j using Fin.lastCases <;> simp [aS, hab i, hSb i]) (hcut S) hB)
      (hL₁.isPlanarPair (hdis C hCa) hb
        (fun i j => by cases j using Fin.lastCases <;> simp [hab i, hCb i]) (hcut C) hB)
    · convert X.bijective using 1
      funext z
      rcases z with p | ⟨p, hp⟩
      exacts [rfl, hmt hp]
    · intro p hp
      obtain ⟨hbU, -, -, -, hside, hne', -, -⟩ :=
        hUV (iu p) (tB p) (hI p).1 (tA p) (hI p).2 (hj hp)
      have hsign := hL.isPositive_iff p
      rw [hp] at hsign
      simp only [aS, Fin.snoc_castSucc, hcore, hvel] at hsign
      have hd := (he.isTransverse_parallel_iff _ _).1 (hp0 (iu p)) (tB p) ⟨_, (hj hp).symm⟩
        (by rw [hj hp, he.bandHeight_apply])
      have hs := hsign.trans (hσ (b (iu p)) 0 (tA p) (tB p) (hj hp).symm hd)
      simp only [hmt hp, L₁, X.symm_apply_apply, Sum.elim_inr]
      change if σ == L.isPositive p then tB p < U (iu p) (tB p) else U (iu p) (tB p) < tB p
      by_cases hy : tB p < U (iu p) (tB p)
      · have hd' := hside.1 hy
        rw [if_pos]
        · exact hy
        · cases σ <;> cases hsp : L.isPositive p <;> simp [hsp, hd'] at hs ⊢
      · have hd' := mt hside.2 hy
        rw [if_neg]
        · exact lt_of_le_of_ne (not_lt.1 hy) hne'
        · cases σ <;> cases hsp : L.isPositive p <;> simp [hsp, hd'] at hs ⊢
    · intro p q hp hi hlt
      simp only [hmt hp, L₁, X.symm_apply_apply, Sum.elim_inr]
      change tB q < U (iu p) (tB p)
      by_contra hle
      by_cases hq : L.lowerCircle q = Fin.last g
      · exact hSout hp hq hi 0 (by
          rw [Int.cast_zero, add_zero]
          exact mem_uIcc.2 (.inr ⟨not_lt.1 hle, hlt.le⟩))
      · have := (hsep (hjlast hp) hq hi).1 hlt.ne'
        rw [abs_of_pos (sub_pos.2 (show tB q < tB p from hlt))] at this
        linarith [(abs_lt.1 (hU hp).2.1).1, not_lt.1 hle]
    · intro p q hp hi hlt
      simp only [hmt hp, L₁, X.symm_apply_apply, Sum.elim_inr]
      change U (iu p) (tB p) < tB q
      by_contra hle
      by_cases hq : L.lowerCircle q = Fin.last g
      · exact hSout hp hq hi 0 (by
          rw [Int.cast_zero, add_zero]
          exact mem_uIcc.2 (.inl ⟨hlt.le, not_lt.1 hle⟩))
      · have := (hsep (hjlast hp) hq hi).1 hlt.ne
        rw [abs_of_neg (sub_neg.2 (show tB p < tB q from hlt))] at this
        linarith [(abs_lt.1 (hU hp).2.1).2, not_lt.1 hle]
    · intro p q hp hq hi hlt
      simp only [hmt hp, hmt hq, L₁, X.symm_apply_apply, Sum.elim_inr]
      have := (hsep (hjlast hp) (hjlast hq) hi).1 hlt.ne
      rw [abs_of_neg (sub_neg.2 (show tB p < tB q from hlt))] at this
      linarith [(abs_lt.1 (hU hp).2.1).2, (abs_lt.1 (hU hq).2.1).1]
    · intro p hp
      simp [L₁, old, tA, hp]
    · intro p q hp hq hlt hθ
      simp only [L₁, old, X.symm_apply_apply, Sum.elim_inl, if_pos hp, if_pos hq]
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with h | h
      · exact hlt.ne (show tA p = tA q by rw [← hTSψ _ hp, ← hTSψ _ hq, h])
      · have h' := (horder _ (hTS _ hq) _ (hTS _ hp) (hmemS hq) (hmemS hp)).2.1
          (hTSh _ hq) (hTSh _ hp) h
        rw [hTSψ _ hp, hTSψ _ hq] at h'
        refine (h' ?_).not_gt hlt
        exact ⟨fun _ => hθ.elim id fun h => absurd h (not_lt.2 ‹_›),
          fun h => h.trans hlt.le⟩
    · intro p q hp hθ hq
      simp only [L₁, old, hmt hq, X.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, if_pos hp]
      refine ((horder _ (hTS _ hp) _ (hTM _ hq) (hmemS hp) (hmemM hq)).2.2.1
        (hTSh _ hp) (hTMh _ hq)).2 ?_
      rw [hTSψ _ hp]
      exact hθ
    · intro p q hp hθ hq
      simp only [L₁, old, hmt hq, X.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, if_pos hp]
      refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => hTSh _ hp (h ▸ hTMh _ hq)
      have h' := ((horder _ (hTS _ hp) _ (hTM _ hq) (hmemS hp) (hmemM hq)).2.2.1
        (hTSh _ hp) (hTMh _ hq)).1 h
      rw [hTSψ _ hp] at h'
      exact (not_le.2 hθ) h'
    · intro p q hp hq h₁ h₂
      simp only [L₁, old, X.symm_apply_apply, Sum.elim_inl, if_pos hp, if_pos hq]
      refine (horder _ (hTS _ hp) _ (hTS _ hq) (hmemS hp) (hmemS hq)).2.2.2
        (hTSh _ hp) (hTSh _ hq) ?_ ?_
      · rwa [hTSψ _ hp]
      · rwa [hTSψ _ hq]
    · intro p q hp hq hlt
      simp only [hmt hp, hmt hq, L₁, X.symm_apply_apply, Sum.elim_inr]
      exact hmate_order hp hq hlt
  have hS' : IsCurveValue E o aS b (L.value E) := hL.isCurveValue
  have hC' : IsCurveValue E o (Fin.snoc a C) b (L.value E) :=
    hval ▸ hL₁.isCurveValue
  exact fun z => ⟨fun h => h.unique hC' ▸ hS', fun h => h.unique hS' ▸ hC'⟩

end Canon.CodeValue

end
