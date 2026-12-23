import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.RadialChart
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HoleRow
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.Disc
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.DiscSlide

/-!
# A further curve round holes

A further lower curve which is the outer circle of a holed disc off the family, the holes bounded
by curves of the family, multiplies the value by the factor: the curve is isotopic to a
circle which takes up the holes one after the other.

## Main results

* `CodeValue.exists_holeDirection`: a point of a hole off the upper family;
* `CodeValue.IsCurveValue.snoc_circle_succ`: one more hole;
* `CodeValue.IsCurveValue.snoc_holedDisc`: all holes.
-/

noncomputable section

open Set Function Metric Filter Topology Module
open scoped Manifold ContDiff

namespace Canon.CodeValue

universe u

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]
  {k : Type u} [Field k] {E : CodeValue k} {l m n : ℕ}
  {o : ManifoldOrientation (𝓡 2) F} {a : Fin l → SimpleClosedCurve (𝓡 2) F}
  {b : Fin m → SimpleClosedCurve (𝓡 2) F}

/-- Near any direction there is one in which a circle which goes one to one onto a curve
transverse to the upper family has its point off this family. -/
theorem exists_holeDirection (o : ManifoldOrientation (𝓡 2) F)
    {e : EuclideanSpace ℝ (Fin 2) → F} {Q : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    {γ : SimpleClosedCurve (𝓡 2) F} (hγ : e '' sphere Q R = γ.range)
    (hinj : InjOn e (sphere Q R)) (hγb : ∀ i, γ.IsTransverse (b i)) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {p : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 s, p t) :
    ∃ t, p t ∧ ∀ i, e (Q + turnPolar (t, R)) ∉ (b i).range := by
  have hsph : ∀ t, Q + turnPolar (t, R) ∈ sphere Q R := fun t => by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_turnPolar, abs_of_pos hR]
  set E : Set ℝ := Ico 0 1 ∩ (fun t => e (Q + turnPolar (t, R))) ⁻¹'
    (⋃ i, γ.range ∩ (b i).range)
  have hEfin : E.Finite := by
    refine Finite.of_finite_image ((finite_iUnion fun i => finite_inter_range o (hγb i)).subset
      (image_subset_iff.2 inter_subset_right)) fun t ht t' ht' htt => ?_
    obtain ⟨-, q, hq⟩ := turnPolar_eq (p := (t, R)) (q := (t', R)) hR hR
      (add_left_cancel (hinj (hsph t) (hsph t') htt))
    simp only at hq
    have h1 : q < 1 := by exact_mod_cast (show (q : ℝ) < 1 by linarith [ht.1.1, ht'.1.2])
    have h2 : (-1 : ℤ) < q := by
      exact_mod_cast (show (-1 : ℝ) < q by linarith [ht.1.2, ht'.1.1])
    obtain rfl : q = 0 := by omega
    simpa using hq.symm
  have hev : ∀ᶠ t in 𝓝[>] s, p t ∧ t ∈ Ico (0 : ℝ) 1 ∧ t ∈ (E \ {s})ᶜ ∧ s < t :=
    (eventually_nhdsWithin_of_eventually_nhds hp).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_mem_set.2
        (Ico_mem_nhds hs.1 hs.2))).and ((eventually_nhdsWithin_of_eventually_nhds
          ((hEfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
            (show s ∈ (E \ {s})ᶜ from fun h => h.2 rfl))).and self_mem_nhdsWithin))
  obtain ⟨t, hpt, htI, htE, hst⟩ := hev.exists
  exact ⟨t, hpt, fun i hi => htE ⟨⟨htI, mem_iUnion.2 ⟨i, hγ ▸ mem_image_of_mem e (hsph t), hi⟩⟩,
    ne_of_gt hst⟩⟩

variable [CompactSpace F] [ConnectedSpace F]
  {idx : Fin n → Fin l} {e : EuclideanSpace ℝ (Fin 2) → F} {z : k}

/-- If all curves isotopic, off the family, to the circle before a hole have the value `z`
together with the family, so have those isotopic to the circle after it. -/
theorem IsCurveValue.snoc_circle_succ (hA : ContainsCutSystem a) (hB : ContainsCutSystem b)
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hab : ∀ i j, (a j).IsTransverse (b i))
    (hel : ∀ x ∈ holedDisc (rowHole n) (rowRadius n), IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e x)
    (hei : InjOn e (openHoledDisc (rowHole n) (rowRadius n)))
    (hea : ∀ x ∈ openHoledDisc (rowHole n) (rowRadius n), ∀ j, e x ∉ (a j).range)
    (hinner : ∀ i, e '' sphere (rowHole n i) (rowRadius n) = (a (idx i)).range)
    (hinner_inj : ∀ i, InjOn e (sphere (rowHole n i) (rowRadius n))) (i₀ : Fin n)
    (ih : ∀ (S : SimpleClosedCurve (𝓡 2) F) (ψ : F → F), (∀ i, S.IsTransverse (b i)) →
      IsIsotopicToIdIn (𝓡 2) (⋃ j, (a j).range)ᶜ ψ →
      ψ '' (e '' sphere 0 (‖rowHole n i₀‖ - 4 * rowRadius n)) = S.range →
      IsCurveValue E o (Fin.snoc a S) b z)
    {T : SimpleClosedCurve (𝓡 2) F} (hT : ∀ i, T.IsTransverse (b i)) {φ : F → F}
    (hφ : IsIsotopicToIdIn (𝓡 2) (⋃ j, (a j).range)ᶜ φ)
    (hr : φ '' (e '' sphere 0 (‖rowHole n i₀‖ + 4 * rowRadius n)) = T.range) :
    IsCurveValue E o (Fin.snoc a T) b z := by
  classical
  set R := rowRadius n with hRdef
  set Q := rowHole n i₀ with hQdef
  set L := ‖Q‖ with hLdef
  have hR : 0 < R := rowRadius_pos n
  have hLR : 8 * R ≤ L := by
    rw [hLdef, hQdef, norm_rowHole]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i₀.val) hR.le]
  have hQ : Q = turnPolar (0, L) := by
    rw [hLdef, hQdef, norm_rowHole, rowHole, rowRadius]
    ring_nf
  set U := (⋃ j, (a j).range)ᶜ
  have hU : IsOpen U :=
    (isClosed_iUnion_of_finite fun j => (a j).isCompact_range.isClosed).isOpen_compl
  set O := openHoledDisc (rowHole n) R
  have hOU : MapsTo e O U := fun x hx hx' => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    exact hea x hx j hj
  have hOl : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e x := fun x hx =>
    hel x ⟨ball_subset_closedBall hx.1, fun h' => hx.2 <| by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact mem_iUnion.2 ⟨i, ball_subset_closedBall hi⟩⟩
  have hmem : ∀ y, L - 7 * R < ‖y‖ → ‖y‖ < L + 7 * R → R < ‖y - Q‖ → y ∈ O := fun y h1 h2 h3 =>
    mem_openHoledDisc_row h1 h2 h3
  -- a direction
  have h0 : Q + turnPolar ((1 / 2 : ℝ), L) = 0 := by
    rw [show (1 / 2 : ℝ) = 0 + 1 / 2 by norm_num, turnPolar_add_half, hQ, add_neg_cancel]
  obtain ⟨t₀, hM, hpb⟩ := exists_holeDirection o hR (hinner i₀) (hinner_inj i₀)
    (fun i => hab i (idx i₀)) (s := 1 / 2) (by norm_num)
    (p := fun t => ‖Q + turnPolar (t, L)‖ < R)
    (((continuous_const.add (contDiff_turnPolar.continuous.comp
      (continuous_id.prodMk continuous_const))).norm.tendsto' (1 / 2 : ℝ) 0
        (by rw [Pi.add_apply, comp_apply]; exact norm_eq_zero.2 h0)).eventually (gt_mem_nhds hR))
  -- coordinates about the hole
  set A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x => Q + polarRotation t₀ x with hAdef
  set M := Q + turnPolar (t₀, L) with hMdef
  have hAt : ∀ t r, A (turnPolar (t, r)) = Q + turnPolar (t + t₀, r) := fun t r => by
    simp only [hAdef, polarRotation_turnPolar]
  have hAM : A (turnPolar (0, L)) = M := by rw [hAt, zero_add]
  have hAsub : ∀ x y, ‖A x - A y‖ = ‖x - y‖ := fun x y => by
    simp only [hAdef, add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map]
  have hAQ : ∀ x, ‖A x - Q‖ = ‖x‖ := fun x => by simp [hAdef]
  have hAi : Injective A := fun x y h => (polarRotation t₀).injective (add_left_cancel h)
  have hAsph : ∀ c r, A '' sphere c r = sphere (A c) r := fun c r => by
    ext y
    have hy : A ((polarRotation t₀).symm (y - Q)) = y := by simp [hAdef]
    refine ⟨?_, fun h => ⟨_, ?_, hy⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_sphere_iff_norm] at hx ⊢
      rw [hAsub, hx]
    · rw [mem_sphere_iff_norm] at h ⊢
      rw [← hAsub, hy, h]
  have hAl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ A :=
    isLocalDiffeomorph_of_bijective_mfderiv
      (contDiff_const.add (polarRotation t₀).contDiff).contMDiff fun x => by
        rw [mfderiv_eq_fderiv, show fderiv ℝ A x = _ from
          ((polarRotation t₀).toContinuousLinearEquiv.hasFDerivAt.const_add Q).fderiv]
        exact (polarRotation t₀).bijective
  have hQM : ‖Q - M‖ = L := by
    rw [hMdef, sub_add_cancel_left, norm_neg, norm_turnPolar, abs_of_nonneg (by linarith)]
  obtain ⟨ρ, τ, r, S, C, hρ, hρ0, hzS, hr', hrper, hrpos, hrD, hrnear, hrfar, hSr, hCr, hSb,
      hCb, hiff⟩ :=
    exists_discSlide (E := E) o ha hb hab hA hB (idx i₀) (f := e ∘ A) (D := A ⁻¹' O) (R := R)
      (L := L) (δ := R) hR (by linarith) hR
      (fun x hx => (hAl x).comp (g := e) (hg := hOl _ hx))
      (hei.comp hAi.injOn fun x hx => hx) (fun j x hx => hea _ hx j)
      (by rw [image_comp, hAsph, show A 0 = Q by simp [hAdef], hinner])
      ((hinner_inj i₀).comp hAi.injOn fun x hx => mem_sphere_iff_norm.2
        ((hAQ x).trans (mem_sphere_zero_iff_norm.1 hx)))
      (fun x hx => (hAl x).comp (g := e) (hg := hel _ (sphere_rowHole_subset i₀
        (mem_sphere_iff_norm.2 ((hAQ x).trans (mem_sphere_zero_iff_norm.1 hx))))))
      (fun x h1 h2 => by
        have hn1 := norm_le_norm_add_norm_sub' (A x) Q
        have hn2 := norm_sub_norm_le Q (A x)
        rw [hAQ] at hn1
        rw [norm_sub_rev, hAQ] at hn2
        exact hmem _ (by linarith) (by linarith) (by rwa [hAQ]))
      (fun x h1 h2 => by
        rw [← hAsub, hAM] at h1 h2
        have hn1 := norm_le_norm_add_norm_sub' (A x) M
        have hn2 := norm_sub_le_norm_sub_add_norm_sub (A x) 0 M
        have hn3 := norm_sub_le_norm_sub_add_norm_sub Q (A x) M
        rw [sub_zero, zero_sub, norm_neg] at hn2
        rw [norm_sub_rev Q (A x), hQM] at hn3
        exact hmem _ (by linarith) (by linarith) (by linarith))
      (fun i => by
        show e (A (turnPolar (0, R))) ∉ _
        rw [hAt, zero_add]
        exact hpb i)
  -- the circle about `M`
  have hMj : ‖(0 : EuclideanSpace ℝ (Fin 2)) - M‖ < L - 4 * R := by
    rw [zero_sub, norm_neg]; linarith
  obtain ⟨ψ, hψ, hψr⟩ := exists_isIsotopicToIdIn_sphere_starPoint o hOl hei hU hOU
    (r := fun _ => ρ) contDiff_const (fun _ => rfl) (fun _ => hρ0) hMj fun t s hs h1 h2 => by
      simp only [sub_zero] at h1 h2
      have hy : ‖M + turnPolar (t, s) - M‖ = s := by
        rw [add_sub_cancel_left, norm_turnPolar, abs_of_pos hs]
      have hn1 := norm_le_norm_add_norm_sub' (M + turnPolar (t, s)) M
      have hn2 := norm_sub_le_norm_sub_add_norm_sub (M + turnPolar (t, s)) 0 M
      have hn3 := norm_sub_le_norm_sub_add_norm_sub Q (M + turnPolar (t, s)) M
      have hn4 := norm_sub_norm_le Q (M + turnPolar (t, s))
      rw [sub_zero, zero_sub, norm_neg, hy] at hn2
      rw [norm_sub_rev Q (M + _), hQM, hy] at hn3
      rw [norm_sub_rev Q] at hn4
      rw [hy] at hn1
      refine hmem _ ?_ ?_ ?_
      · rcases h2 with h | h <;> linarith [hρ.1]
      · rcases h1 with h | h <;> linarith [hρ.2]
      · rcases h1 with h | h <;> linarith [hρ.2]
  have hSeq : ψ '' (e '' sphere 0 (L - 4 * R)) = S.range := by
    rw [hψr, range_starPoint_const M hρ0, hSr, image_comp, hAsph, hAM]
  have hCval := (hiff z).2 (ih S ψ hSb hψ hSeq)
  -- the edge about `Z`
  set Z := A (turnPolar (0, τ)) with hZdef
  have hZr : ∀ t s, A (turnPolar (0, τ) + turnPolar (t - t₀, s)) = Z + turnPolar (t, s) :=
    fun t s => by
      simp only [hZdef, hAdef, map_add, polarRotation_turnPolar, sub_add_cancel]
      abel
  have hZM : ‖Z - M‖ < ρ := by rw [hZdef, ← hAM, hAsub, norm_sub_rev]; exact hzS
  have hZρ : ‖(0 : EuclideanSpace ℝ (Fin 2)) - Z‖ < L + 4 * R := by
    have := norm_le_norm_add_norm_sub' Z M
    rw [zero_sub, norm_neg]
    linarith [hρ.2]
  set rZ : ℝ → ℝ := fun t => r (t - t₀) with hrZdef
  have hrZ1 : ∀ t, rZ t ≤ rayRadius 0 Z (L + 4 * R) t := fun t => by
    refine (norm_add_turnPolar_sub_le_iff hZρ (hrpos _).le).1 ?_
    rw [sub_zero, ← hZr]
    set y := A (turnPolar (0, τ) + turnPolar (t - t₀, r (t - t₀))) with hy
    rcases hrnear (t - t₀) with h' | h'
    · rw [mem_closedBall_iff_norm, starPoint, ← hAsub, hAM, ← hy] at h'
      linarith [norm_le_norm_add_norm_sub' y M, hρ.2]
    · rw [mem_closedBall_zero_iff, starPoint, ← hAQ, ← hy] at h'
      linarith [norm_le_norm_add_norm_sub' y Q]
  obtain ⟨χ, hχ, hχr⟩ := exists_isIsotopicToIdIn_sphere_starPoint o hOl hei hU hOU (r := rZ)
    (hr'.comp (contDiff_id.sub contDiff_const))
    (fun t => show r (t + 1 - t₀) = r (t - t₀) by rw [add_sub_right_comm]; exact hrper _)
    (fun t => hrpos _) hZρ fun t s hs h1 h2 => by
      have hle := norm_add_turnPolar_sub_le_iff hZρ (t := t) hs.le
      have hlt := norm_add_turnPolar_sub_lt_iff hZρ (t := t) hs.le
      rw [sub_zero] at hle hlt h1 h2
      have h3 : ‖Z + turnPolar (t, s)‖ ≤ L + 4 * R :=
        h1.elim id fun h => hle.2 (h.trans (hrZ1 t))
      have h4 : r (t - t₀) ≤ s := h2.elim (fun h => (hrZ1 t).trans
        (not_lt.1 fun h' => h.not_gt (hlt.2 h'))) id
      obtain ⟨h5, h6⟩ := hrfar _ _ h4
      rw [← hAsub, hAM, hZr] at h5
      rw [← hAQ, hZr] at h6
      have hn2 := norm_sub_le_norm_sub_add_norm_sub (Z + turnPolar (t, s)) 0 M
      rw [sub_zero, zero_sub, norm_neg] at hn2
      exact hmem _ (by linarith [hρ.1]) (by linarith) h6
  have hCeq : χ '' (e '' sphere 0 (L + 4 * R)) = C.range := by
    rw [hχr, hCr, image_comp e A]
    refine congrArg _ (Subset.antisymm (range_subset_iff.2 fun t => ⟨_, ⟨t - t₀, rfl⟩, hZr t _⟩) ?_)
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨t + t₀, ?_⟩
    simp only [starPoint, hrZdef]
    rw [← hZr, add_sub_cancel_right]
  obtain ⟨χ', hχ', hχl, -⟩ := hχ.exists_inverse
  refine hCval.snoc_isotopic hA hB ha hb hab (fun i => ?_) hCb hT (hφ.comp hχ') ?_
  · rw [hCr, image_comp, disjoint_right]
    rintro _ ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
    exact hea _ (hrD t) i
  · rw [← hCeq, image_comp, hχl.image_image, hr]

/-- A further curve which is the outer circle of a holed disc off the family, with a row of holes
bounded by curves of the family, multiplies the value by the factor. -/
theorem IsCurveValue.snoc_holedDisc (h : IsCurveValue E o a b z) (hA : ContainsCutSystem a)
    (hB : ContainsCutSystem b)
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hab : ∀ i j, (a j).IsTransverse (b i)) {T : SimpleClosedCurve (𝓡 2) F}
    (hT : ∀ i, T.IsTransverse (b i)) (hTa : ∀ j, Disjoint (a j).range T.range)
    (hel : ∀ x ∈ holedDisc (rowHole n) (rowRadius n), IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e x)
    (hei : InjOn e (openHoledDisc (rowHole n) (rowRadius n)))
    (hea : ∀ x ∈ openHoledDisc (rowHole n) (rowRadius n),
      (∀ j, e x ∉ (a j).range) ∧ e x ∉ T.range)
    (houter : e '' sphere 0 3 = T.range) (houter_inj : InjOn e (sphere 0 3))
    (hinner : ∀ i, e '' sphere (rowHole n i) (rowRadius n) = (a (idx i)).range)
    (hinner_inj : ∀ i, InjOn e (sphere (rowHole n i) (rowRadius n))) :
    IsCurveValue E o (Fin.snoc a T) b (E.lowerFactor * z) := by
  classical
  set R := rowRadius n with hRdef
  have hR : 0 < R := rowRadius_pos n
  set U := (⋃ j, (a j).range)ᶜ
  have hU : IsOpen U :=
    (isClosed_iUnion_of_finite fun j => (a j).isCompact_range.isClosed).isOpen_compl
  set O := openHoledDisc (rowHole n) R
  have hOU : MapsTo e O U := fun x hx hx' => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    exact (hea x hx).1 j hj
  have hOl : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e x := fun x hx =>
    hel x ⟨ball_subset_closedBall hx.1, fun h' => hx.2 <| by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact mem_iUnion.2 ⟨i, ball_subset_closedBall hi⟩⟩
  -- all curves isotopic to the circle between the first `j` holes and the others
  suffices key : ∀ j ≤ n, ∀ (T' : SimpleClosedCurve (𝓡 2) F) (φ : F → F),
      (∀ i, T'.IsTransverse (b i)) → IsIsotopicToIdIn (𝓡 2) U φ →
      φ '' (e '' sphere 0 (((j : ℝ) + 1 / 2) * (8 * R))) = T'.range →
      IsCurveValue E o (Fin.snoc a T') b (E.lowerFactor * z) by
    set ρ := ((n : ℝ) + 1 / 2) * (8 * R) with hρdef
    have hρ : 0 < ρ := by positivity
    have hρ3 : ρ < 3 := by
      rw [hρdef]
      nlinarith [rowRadius_mul n]
    have hS'i : InjOn e (O ∪ sphere 0 3) := by
      rintro x (hx | hx) y (hy | hy) hxy
      · exact hei hx hy hxy
      · exact ((hea x hx).2 (hxy ▸ houter.le (mem_image_of_mem e hy))).elim
      · exact ((hea y hy).2 (hxy ▸ houter.le (mem_image_of_mem e hx))).elim
      · exact houter_inj hx hy hxy
    have hS'U : MapsTo e (O ∪ sphere 0 3) U := by
      rintro x (hx | hx) h'
      · exact hOU hx h'
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
        exact disjoint_left.1 (hTa j) hj (houter.le (mem_image_of_mem e hx))
    have h03 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ < ρ := by simpa using hρ
    obtain ⟨φ, hφ, hφr⟩ := exists_isIsotopicToIdIn_sphere_starPoint o
      (fun x hx => hx.elim (hOl x) fun h => hel x (sphere_three_subset_holedDisc_row h))
      hS'i hU hS'U (r := fun _ => (3 : ℝ)) contDiff_const (fun _ => rfl) (fun _ => three_pos) h03
      fun t s hs h1 h2 => by
        have hn : ‖(0 : EuclideanSpace ℝ (Fin 2)) + turnPolar (t, s)‖ = s := by
          rw [zero_add, norm_turnPolar, abs_of_pos hs]
        simp only [sub_zero, hn] at h1 h2
        refine mem_openHoledDisc_row_union ?_ ?_ <;> rw [hn]
        · rcases h2 with h | h <;> linarith
        · rcases h1 with h | h <;> linarith
    refine key n le_rfl T φ hT hφ ?_
    rw [hφr, range_starPoint_const 0 three_pos, houter]
  intro j
  induction j with
  | zero =>
    intro _ T' φ hT' hφ hr
    set ρ := (((0 : ℕ) : ℝ) + 1 / 2) * (8 * R) with hρdef
    have hρ : 0 < ρ := by positivity
    have hρv : ρ = 4 * R := by simp [hρdef]; ring
    set c : ℂ → EuclideanSpace ℝ (Fin 2) := fun v => ρ • Complex.orthonormalBasisOneI.repr v
      with hcdef
    have hcO : MapsTo c (closedBall 0 1) O := fun v hv => by
      refine mem_openHoledDisc_row_of_norm_le ?_
      rw [hcdef, norm_smul, Real.norm_of_nonneg hρ.le, LinearIsometryEquiv.norm_map, ← hρv]
      exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hv)
    have hcc : Continuous c := (Complex.orthonormalBasisOneI.repr.continuous).const_smul ρ
    have hcimg : c '' sphere 0 1 = sphere 0 ρ := by
      rw [hcdef, ← image_image (fun v : EuclideanSpace ℝ (Fin 2) => ρ • v),
        LinearIsometryEquiv.image_sphere, map_zero, image_smul, smul_sphere' hρ.ne', smul_zero,
        Real.norm_of_nonneg hρ.le, mul_one]
    refine h.snoc_disc hA hB ha hb hab hT' (D := φ ∘ e ∘ c) ⟨?_, ?_⟩ ?_ fun j => ?_
    · exact hφ.contMDiff.continuous.comp_continuousOn fun v hv =>
        ((hOl _ (hcO hv)).contMDiffAt.continuousAt.comp hcc.continuousAt).continuousWithinAt
    · exact hφ.bijective.1.comp_injOn (hei.comp (fun v _ w _ hvw =>
        Complex.orthonormalBasisOneI.repr.injective (smul_right_injective _ hρ.ne' hvw)) hcO)
    · rw [image_comp, image_comp, hcimg]
      exact hr
    · rw [disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ hv'
      exact hφ.mapsTo (hOU (hcO hv)) (mem_iUnion.2 ⟨j, hv'⟩)
  | succ j ih =>
    intro hjn T' φ hT' hφ hr
    have hn : ‖rowHole n ⟨j, hjn⟩‖ = ((j : ℝ) + 1) * (8 * R) := norm_rowHole _
    refine IsCurveValue.snoc_circle_succ hA hB ha hb hab hel hei (fun x hx => (hea x hx).1)
      hinner hinner_inj ⟨j, hjn⟩ (fun S ψ hS hψ hS' => ih (Nat.le_of_succ_le hjn) S ψ hS hψ ?_)
      hT' hφ ?_
    · rw [← hS', hn, ← hRdef]
      ring_nf
    · rw [← hr, hn, ← hRdef]
      push_cast
      ring_nf

end Canon.CodeValue

end
