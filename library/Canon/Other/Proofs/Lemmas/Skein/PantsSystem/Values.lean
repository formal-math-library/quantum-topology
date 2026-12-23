import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HalfTurn
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.PuncturedPlane

/-!
# Values on the paths of the standard surface less points of the rim

Let values be given for the segments of the equator of the standard surface between the holes and
chosen points of the upper rim. If they fit together at the holes, then there are values on the
paths of the surface less the points which on either sheet are read off from the plane, and which
change by the values of the segments when a path crosses the equator.

## Main definitions

* `Canon.StandardSurface.segmentGate`: the value of the segments of the equator.

## Main results

* `Canon.StandardSurface.exists_surfaceValue`.
-/

noncomputable section

open Set Filter TopologicalSpace
open scoped Topology unitInterval Manifold
open Path.Homotopic.Quotient (mk)
open Path.Homotopic (Quotient)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g p : ℕ} {G : Type*} [Group G]

/-- The coordinates of a point of the upper rim. -/
theorem incl_rimPoint {x : ℝ} (hx : |x| ≤ 3 * (g : ℝ) + 2) :
    incl (rimPoint g true x) = !₂[x, rim g x, 0] := by
  have hr : rim g x ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - x ^ 2 := Real.sq_sqrt (by
    nlinarith [sq_abs x, abs_nonneg x])
  have h0 : factor g none !₂[x, rim g x, 0] = 0 := by simp [factor, hr]
  have hin : InRegion g (x, rim g x) := fun k => by
    cases k with
    | none => exact h0.ge
    | some i => exact le_trans (by norm_num) (half_le_factor (k := none) (l := some i)
        (by rw [h0]; norm_num) (by simp))
  rw [rimPoint, show (x, sign true * rim g x) = (x, rim g x) by simp [sign], incl_lift true hin]
  simp [profile_eq_zero h0]

/-- How many of finitely many numbers are below a number. -/
def countBelow {n : ℕ} (a : Fin n → ℝ) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun i => a i < x).card

/-- Away from the numbers the count is locally constant. -/
theorem eventually_countBelow_eq {n : ℕ} {a : Fin n → ℝ} {x : ℝ} (h : ∀ i, a i ≠ x) :
    ∀ᶠ y in 𝓝 x, countBelow a y = countBelow a x := by
  have : ∀ᶠ y in 𝓝 x, ∀ i, a i < y ↔ a i < x := eventually_all.2 fun i => by
    rcases (h i).lt_or_gt with hi | hi
    · exact (eventually_gt_nhds hi).mono fun y hy => iff_of_true hy hi
    · exact (eventually_lt_nhds hi).mono fun y hy => iff_of_false hy.not_gt hi.not_gt
  exact this.mono fun y hy => congrArg Finset.card (Finset.filter_congr fun i _ => hy i)

/-- Near the centre of a hole the centres to the left are those before it, and it as well to
its right. -/
theorem leftCount_near_hole (i : Fin g) {x : ℝ}
    (hx : |x - 3 * (((i : ℕ) : ℝ) + 1)| < 3 / 2) :
    leftCount g x = if 3 * (((i : ℕ) : ℝ) + 1) < x then (i : ℕ) + 1 else i := by
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hx
  split_ifs with h
  · rw [leftCount, show (Finset.univ.filter fun l : Fin g => 3 * (((l : ℕ) : ℝ) + 1) < x) =
      Finset.univ.filter fun l : Fin g => (l : ℕ) < i + 1 from
        Finset.filter_congr fun l _ => ⟨fun hl => ?_, fun hl => ?_⟩, Fin.card_filter_val_lt]
    · omega
    · by_contra hc
      have : ((i : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast not_lt.1 hc
      linarith
    · have : ((l : ℕ) : ℝ) ≤ (i : ℕ) := by exact_mod_cast Nat.lt_succ_iff.1 hl
      linarith
  · rw [leftCount, show (Finset.univ.filter fun l : Fin g => 3 * (((l : ℕ) : ℝ) + 1) < x) =
      Finset.univ.filter fun l : Fin g => (l : ℕ) < i from
        Finset.filter_congr fun l _ => ⟨fun hl => ?_, fun hl => ?_⟩, Fin.card_filter_val_lt]
    · omega
    · by_contra hc
      have : ((i : ℕ) : ℝ) ≤ (l : ℕ) := by exact_mod_cast not_lt.1 hc
      linarith
    · have : ((l : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hl
      linarith

/-- The value of the equator over a horizontal point, in terms of values of the plane: that of a
hole near it, and near the rim that of the segment between the chosen abscissae. -/
def segmentGate (g : ℕ) (a : Fin p → ℝ) (k η v : ℕ → G) (w : G) (q : ℝ × ℝ) : G :=
  if h : ∃ i : Fin g, factor g (some i) !₂[q.1, q.2, 0] < 1 / 4 then η h.choose
  else if 0 < q.2 then
    k (leftCount g q.1) * v (countBelow a q.1) * (k (leftCount g q.1))⁻¹
  else w

/-- At a hole the value is that of the hole. -/
theorem segmentGate_hole {a : Fin p → ℝ} {k η v : ℕ → G} {w : G} {q : ℝ × ℝ} {i : Fin g}
    (hq : factor g (some i) !₂[q.1, q.2, 0] < 1 / 4) : segmentGate g a k η v w q = η i := by
  rw [segmentGate, dif_pos ⟨i, hq⟩]
  congr 1
  by_contra hne
  have h := Exists.choose_spec (p := fun i : Fin g => factor g (some i) !₂[q.1, q.2, 0] < 1 / 4)
    ⟨i, hq⟩
  linarith [half_le_factor (l := some i) (h.trans (by norm_num))
    (fun e => hne (congrArg Fin.val (Option.some.inj e)))]

/-- Away from the holes the value is that of a segment of the rim. -/
theorem segmentGate_rim {a : Fin p → ℝ} {k η v : ℕ → G} {w : G} {q : ℝ × ℝ}
    (hq : factor g none !₂[q.1, q.2, 0] < 1 / 4) :
    segmentGate g a k η v w q =
      if 0 < q.2 then k (leftCount g q.1) * v (countBelow a q.1) * (k (leftCount g q.1))⁻¹
      else w := by
  rw [segmentGate, dif_neg]
  rintro ⟨i, hi⟩
  linarith [half_le_factor (l := some i) (hq.trans (by norm_num : (1 / 4 : ℝ) < 1 / 2)) (by simp)]

/-- A factor of the profile is continuous on the plane. -/
private theorem continuous_factor_plane (g : ℕ) (o : Option (Fin g)) :
    Continuous fun q : ℝ × ℝ => factor g o !₂[q.1, q.2, 0] :=
  (contDiff_factor g o).continuous.comp (by fun_prop)

/-- A neighbourhood of the boundary circles in the plane, of width `β` at the rim, without the
rays upwards over the chosen abscissae. -/
def equatorBand (g : ℕ) (a : Fin p → ℝ) (β : ℝ) : Set (ℝ × ℝ) :=
  (⋃ i : Fin g, {q | factor g (some i) !₂[q.1, q.2, 0] < 1 / 4}) ∪
    ({q | factor g none !₂[q.1, q.2, 0] < β} \ ({q | 0 ≤ q.2} ∩ ⋃ j, {q | q.1 = a j}))

/-- The band is open. -/
theorem isOpen_equatorBand (g : ℕ) (a : Fin p → ℝ) (β : ℝ) : IsOpen (equatorBand g a β) := by
  exact (isOpen_iUnion fun i => isOpen_lt (continuous_factor_plane g _) continuous_const).union
    ((isOpen_lt (continuous_factor_plane g none) continuous_const).sdiff
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_iUnion_of_finite fun j => isClosed_eq continuous_fst continuous_const)))

/-- On the band the value is locally constant off the rays upwards from the centres, and off
those downwards it changes by conjugation with `k`. -/
theorem eventually_segmentGate_eq {a : Fin p → ℝ} {k η v : ℕ → G} {w : G} {β : ℝ}
    (hβ4 : β ≤ 1 / 4) (hβ : ∀ j, β ≤ (3 * (g : ℝ) + 2) ^ 2 - a j ^ 2) (hk : k 0 = 1)
    (hη : ∀ i < g, Commute (η i) (k (i + 1) * (k i)⁻¹)) (hv0 : v 0 = w)
    (hvp : k g * v p * (k g)⁻¹ = w) {x : ℝ × ℝ} (hx : x ∈ equatorBand g a β) :
    ∀ᶠ y in 𝓝 x,
      ((∀ i : Fin g, x.1 = 3 * (((i : ℕ) : ℝ) + 1) → x.2 < 0) →
        segmentGate g a k η v w y = segmentGate g a k η v w x) ∧
      ((∀ i : Fin g, x.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < x.2) →
        (k (leftCount g y.1))⁻¹ * segmentGate g a k η v w y * k (leftCount g y.1) =
          (k (leftCount g x.1))⁻¹ * segmentGate g a k η v w x * k (leftCount g x.1)) := by
  have hcount : ∀ᶠ t in 𝓝 x.1, (∀ i : Fin g, 3 * (((i : ℕ) : ℝ) + 1) ≠ x.1) →
      leftCount g t = leftCount g x.1 := by
    by_cases h : ∀ i : Fin g, 3 * (((i : ℕ) : ℝ) + 1) ≠ x.1
    · exact (eventually_countBelow_eq h).mono fun t ht _ => ht
    · exact .of_forall fun t h' => absurd h' h
  rcases hx with hx | ⟨hx, hxb⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    filter_upwards [(isOpen_lt (continuous_factor_plane g (some i)) continuous_const).mem_nhds hi]
      with y hy
    have hK : ∀ z : ℝ × ℝ, factor g (some i) !₂[z.1, z.2, 0] < 1 / 4 →
        (k (leftCount g z.1))⁻¹ * segmentGate g a k η v w z * k (leftCount g z.1) =
          (k i)⁻¹ * η i * k i := by
      intro z hz
      rw [segmentGate_hole hz]
      simp [factor] at hz
      rw [leftCount_near_hole i
        (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg z.2]) (by norm_num))]
      split_ifs
      · calc (k (i + 1))⁻¹ * η i * k (i + 1)
            = (k (i + 1))⁻¹ * (η i * (k (i + 1) * (k i)⁻¹)) * k i := by group
          _ = (k (i + 1))⁻¹ * ((k (i + 1) * (k i)⁻¹) * η i) * k i := by rw [(hη i i.2).eq]
          _ = (k i)⁻¹ * η i * k i := by group
      · rfl
    exact ⟨fun _ => (segmentGate_hole hy).trans (segmentGate_hole hi).symm,
      fun _ => (hK y hy).trans (hK x hi).symm⟩
  · have hval : ∀ z : ℝ × ℝ, factor g none !₂[z.1, z.2, 0] < β →
        segmentGate g a k η v w z = if 0 < z.2 then
          k (leftCount g z.1) * v (countBelow a z.1) * (k (leftCount g z.1))⁻¹ else w :=
      fun z hz => segmentGate_rim (hz.trans_le hβ4)
    have hband := (isOpen_lt (continuous_factor_plane g none) continuous_const).mem_nhds hx
    rcases lt_trichotomy x.2 0 with hy | hy | hy
    · filter_upwards [hband, continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hy),
        continuous_fst.continuousAt.tendsto.eventually hcount] with y hy1 hy2 hy3
      rw [hval y hy1, hval x hx, if_neg (not_lt.2 (le_of_lt hy2)), if_neg hy.not_gt]
      refine ⟨fun _ => rfl, fun hA => ?_⟩
      rw [hy3 fun i e => (hA i e.symm).not_gt hy]
    · have hsq : (3 * (g : ℝ) + 2) ^ 2 - β < x.1 ^ 2 := by
        simp [factor, hy] at hx
        linarith
      have hne : ∀ i : Fin g, 3 * (((i : ℕ) : ℝ) + 1) ≠ x.1 := fun i e => by
        have : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
        rw [← e] at hsq
        nlinarith
      have hne' : ∀ j, a j ≠ x.1 := fun j e => by
        rw [← e] at hsq
        linarith [hβ j]
      have hval0 : k (leftCount g x.1) * v (countBelow a x.1) * (k (leftCount g x.1))⁻¹ = w := by
        rcases le_or_gt x.1 0 with h0 | h0
        · have hl : leftCount g x.1 = 0 := Finset.card_eq_zero.2
            (Finset.filter_eq_empty_iff.2 fun i _ => not_lt.2 (h0.trans (by positivity)))
          have hc : countBelow a x.1 = 0 := Finset.card_eq_zero.2
            (Finset.filter_eq_empty_iff.2 fun j _ => not_lt.2 (by
              by_contra hc
              nlinarith [hβ j, not_le.1 hc]))
          simp [hl, hc, hk, hv0]
        · have hl : leftCount g x.1 = g := by
            rw [leftCount, Finset.filter_true_of_mem fun i _ => ?_, Finset.card_univ,
              Fintype.card_fin]
            have : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
            by_contra hc
            nlinarith
          have hc : countBelow a x.1 = p := by
            rw [countBelow, Finset.filter_true_of_mem fun j _ => ?_, Finset.card_univ,
              Fintype.card_fin]
            by_contra hc
            nlinarith [hβ j, not_lt.1 hc]
          simp only [hl, hc, hvp]
      filter_upwards [hband,
        continuous_fst.continuousAt.tendsto.eventually (eventually_countBelow_eq hne),
        continuous_fst.continuousAt.tendsto.eventually (eventually_countBelow_eq hne')]
        with y hy1 hy2 hy3
      change leftCount g y.1 = leftCount g x.1 at hy2
      rw [hval y hy1, hy2, hy3, hval0, ite_self, hval x hx, if_neg hy.not_gt]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · have hne : ∀ j, a j ≠ x.1 := fun j e => hxb ⟨hy.le, mem_iUnion.2 ⟨j, e.symm⟩⟩
      filter_upwards [hband, continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hy),
        continuous_fst.continuousAt.tendsto.eventually (eventually_countBelow_eq hne),
        continuous_fst.continuousAt.tendsto.eventually hcount] with y hy1 hy2 hy3 hy4
      rw [hval y hy1, hval x hx, if_pos (mem_Ioi.1 hy2), if_pos hy, hy3]
      refine ⟨fun hB => ?_, fun _ => by group⟩
      rw [hy4 fun i e => (hB i e.symm).not_gt hy]

/-- Small loops of an open part of a manifold are trivial there. -/
private theorem exists_nhds_loop_homotopic {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {A : Set M} (hA : IsOpen A) (x : A) :
    ∃ V ∈ 𝓝 x, ∀ (a : A) (l : Path a a), (∀ t, l t ∈ V) → l.Homotopic (Path.refl a) := by
  let O : Opens M := ⟨A, hA⟩
  obtain ⟨V, hVo, hxV, -, hV⟩ := PathClass.exists_isSimplyConnected_nhd_of_model (X := O) (𝓡 2) x
    univ_mem
  refine ⟨V, hVo.mem_nhds hxV, fun a l hl => Path.Homotopic.Quotient.eq.1 ?_⟩
  refine PathClass.eq_of_range_subset hV (range_subset_iff.2 hl) (range_subset_iff.2 fun t => ?_)
  simpa using l.source ▸ hl 0

/-- **Values on the surface less points of the rim.** The rays downwards and upwards from the
centres of the holes split the plane into two domains; on paths over them the values are read off
from the plane and the segments of the equator. -/
theorem exists_surfaceValue {a : Fin p → ℝ} (ha : ∀ j, |a j| < 3 * (g : ℝ) + 2)
    (k η v : ℕ → G) (w : G) (hk : k 0 = 1) (hη : ∀ i < g, Commute (η i) (k (i + 1) * (k i)⁻¹))
    (hv0 : v 0 = w) (hvp : k g * v p * (k g)⁻¹ = w) (U : Opens (Surface g))
    (hU : (U : Set (Surface g)) = (range fun j => rimPoint g true (a j))ᶜ) :
    ∃ (Φ : ∀ x y : U, Quotient x y → G) (K : U → G),
      (∀ x : U, incl (x : Surface g) 2 = 0 →
        K x = segmentGate g a k η v w (plane (x : Surface g))) ∧
      (∀ (x y z : U) (γ : Quotient x y) (δ : Quotient y z),
        Φ x z (γ.trans δ) = Φ y z δ * Φ x y γ) ∧
      (∀ (x y : U) (γ : Path x y), (∀ t, 0 ≤ incl (γ t : Surface g) 2) →
        ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
            (plane (γ t : Surface g)).2 < 0) → Φ x y (mk γ) = 1) ∧
        ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
            0 < (plane (γ t : Surface g)).2) → Φ x y (mk γ) =
          k (leftCount g (plane (y : Surface g)).1) *
            (k (leftCount g (plane (x : Surface g)).1))⁻¹)) ∧
      ∀ (x y : U) (γ : Path x y), (∀ t, incl (γ t : Surface g) 2 ≤ 0) →
        ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
            (plane (γ t : Surface g)).2 < 0) → Φ x y (mk γ) = K y * (K x)⁻¹) ∧
        ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
            0 < (plane (γ t : Surface g)).2) → Φ x y (mk γ) =
          K y * (k (leftCount g (plane (y : Surface g)).1) *
            (k (leftCount g (plane (x : Surface g)).1))⁻¹) * (K x)⁻¹) := by
  classical
  obtain ⟨β, hβ0, hβ4, hβ⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 4 ∧
      ∀ j, β ≤ (3 * (g : ℝ) + 2) ^ 2 - a j ^ 2 := by
    let β := (Finset.univ : Finset (Option (Fin p))).inf' Finset.univ_nonempty
      fun o => o.elim (1 / 4 : ℝ) fun j => (3 * (g : ℝ) + 2) ^ 2 - a j ^ 2
    refine ⟨β, (Finset.lt_inf'_iff _).2 ?_, Finset.inf'_le _ (Finset.mem_univ none),
      fun j => Finset.inf'_le _ (Finset.mem_univ (some j))⟩
    rintro (_ | j) -
    · norm_num
    · simp only [Option.elim_some]
      nlinarith [ha j, sq_abs (a j), abs_nonneg (a j)]
  -- the value of the plane, with change by `k` along the paths avoiding the rays downwards
  obtain ⟨Ψ, hΨ, hΨA, hΨB⟩ := exists_planeValue (g := g) fun m => (k m)⁻¹
  let π : C(U, PuncturedPlane g) := (planeMap g).comp ⟨Subtype.val, continuous_subtype_val⟩
  let P : U → G := fun x => k (leftCount g (plane (x : Surface g)).1)
  let Θ : ∀ x y : U, Quotient x y → G := fun x y γ => P y * Ψ _ _ (γ.map π) * (P x)⁻¹
  have hΘ : ∀ (x y z : U) (γ : Quotient x y) (δ : Quotient y z),
      Θ x z (γ.trans δ) = Θ y z δ * Θ x y γ := by
    intro x y z γ δ
    induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
    induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
    simp only [Θ, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      Path.map_trans]
    rw [Path.Homotopic.Quotient.mk_trans, hΨ]
    group
  have hΘA : ∀ (x y : U) (γ : Path x y),
      (∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
        0 < (plane (γ t : Surface g)).2) → Θ x y (mk γ) = P y * (P x)⁻¹ := fun x y γ h => by
    simp only [Θ, ← Path.Homotopic.Quotient.mk_map]
    rw [hΨA _ _ _ fun t i hi => h t i hi, mul_one]
  have hΘB : ∀ (x y : U) (γ : Path x y),
      (∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
        (plane (γ t : Surface g)).2 < 0) → Θ x y (mk γ) = 1 := fun x y γ h => by
    simp only [Θ, ← Path.Homotopic.Quotient.mk_map]
    rw [hΨB _ _ _ fun t i hi => h t i hi]
    show k _ * ((k (leftCount g (plane (y : Surface g)).1))⁻¹ *
      ((k (leftCount g (plane (x : Surface g)).1))⁻¹)⁻¹) * (k _)⁻¹ = 1
    group
  -- the band about the equator
  have hpc : Continuous fun x : U => plane (x : Surface g) :=
    continuous_plane.comp continuous_subtype_val
  let N : Set U := (fun x : U => plane (x : Surface g)) ⁻¹' equatorBand g a β
  have hN : IsOpen N := (isOpen_equatorBand g a β).preimage hpc
  let K : U → G := fun x => segmentGate g a k η v w (plane (x : Surface g))
  have heq : ∀ x : U, incl (x : Surface g) 2 = 0 → x ∈ N := by
    intro x hx
    have h0 : profile g (incl (x : Surface g)) = 0 := by rw [← sq_height, hx]; simp
    obtain ⟨o, ho⟩ : ∃ o, factor g o (incl (x : Surface g)) ≤ 0 := by
      by_contra hc
      push Not at hc
      exact (profile_pos_iff.2 hc).ne' h0
    have hfo : factor g o !₂[(plane (x : Surface g)).1, (plane (x : Surface g)).2, 0] = 0 := by
      have := ho.antisymm (factor_incl_nonneg (x : Surface g) o)
      cases o <;> simpa [factor, plane] using this
    cases o with
    | some i => exact Or.inl (mem_iUnion.2 ⟨i, hfo.trans_lt (by norm_num)⟩)
    | none =>
      refine Or.inr ⟨hfo.trans_lt hβ0, ?_⟩
      rintro ⟨hy, hj⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hj
      have hrim : incl (x : Surface g) 1 = rim g (a j) := by
        have hy' : 0 ≤ incl (x : Surface g) 1 := hy
        have hx' : incl (x : Surface g) 0 = a j := hj
        have : incl (x : Surface g) 1 ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - a j ^ 2 := by
          rw [← hx']; simp [factor, plane] at hfo; linarith
        rw [rim, ← this, Real.sqrt_sq hy']
      have hxU : (x : Surface g) ∈ (U : Set (Surface g)) := x.2
      rw [hU] at hxU
      refine hxU ⟨j, isEmbedding_incl.injective ?_⟩
      rw [incl_rimPoint (ha j).le]
      ext l
      fin_cases l
      · exact hj.symm
      · exact hrim.symm
      · exact hx.symm
  -- along the equator the value agrees with the change of `k`
  have hlc : ∀ x ∈ N, ∀ᶠ y in 𝓝 x,
      ((∀ i : Fin g, (plane (x : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
          (plane (x : Surface g)).2 < 0) → K y = K x) ∧
      ((∀ i : Fin g, (plane (x : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
          0 < (plane (x : Surface g)).2) → (P y)⁻¹ * K y * P y = (P x)⁻¹ * K x * P x) :=
    fun x hx => hpc.continuousAt.tendsto.eventually
      (eventually_segmentGate_eq hβ4 hβ hk hη hv0 hvp hx)
  have hS : ∀ (x y : N) (γ : Quotient x y), K (y : U) * Θ _ _ (γ.map ⟨Subtype.val,
      continuous_subtype_val⟩) * (K (x : U))⁻¹ = Θ _ _ (γ.map ⟨Subtype.val,
      continuous_subtype_val⟩) := by
    intro x y γ
    refine PathClass.induction_of_local (X := N) (U := fun b : Bool => {x : N |
        ∀ i : Fin g, (plane ((x : U) : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
          0 < (if b then (1 : ℝ) else -1) * (plane ((x : U) : Surface g)).2})
      (fun b => ?_) (fun z => ?_)
      (R := fun x y γ => K (y : U) * Θ _ _ (γ.map ⟨Subtype.val, continuous_subtype_val⟩) *
        (K (x : U))⁻¹ = Θ _ _ (γ.map ⟨Subtype.val, continuous_subtype_val⟩))
      (fun x y z γ δ h₁ h₂ => ?_) (fun b x y γ hγ => ?_) γ
    · simp only [ofPred_forall]
      refine isOpen_iInter_of_finite fun i => ?_
      simp only [imp_iff_not_or, ofPred_or]
      exact (isOpen_ne_fun (hpc.fst.comp continuous_subtype_val) continuous_const).union
        (isOpen_lt continuous_const (continuous_const.mul (hpc.snd.comp continuous_subtype_val)))
    · by_contra hc
      simp only [mem_ofPred_eq, not_exists, not_forall, not_lt] at hc
      obtain ⟨i, hi, hi'⟩ := hc true
      obtain ⟨l, -, hl'⟩ := hc false
      simp at hi' hl'
      exact (inRegion_plane ((z : U) : Surface g)).ne_centre i
        (Prod.ext hi (le_antisymm hi' hl'))
    · induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
      induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
      rw [← Path.Homotopic.Quotient.mk_map] at h₁ h₂
      simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
        Path.map_trans]
      rw [Path.Homotopic.Quotient.mk_trans, hΘ]
      calc _ = K (z : U) * Θ _ _ (mk (δ.map continuous_subtype_val)) * (K (y : U))⁻¹ *
            (K (y : U) * Θ _ _ (mk (γ.map continuous_subtype_val)) * (K (x : U))⁻¹) := by
              group; rfl
        _ = _ := congrArg₂ (· * ·) h₂ h₁
    · rw [← Path.Homotopic.Quotient.mk_map]
      let γ' : Path (x : U) (y : U) := γ.map continuous_subtype_val
      have hγ' : ∀ t, γ' t ∈ N := fun t => (γ t).2
      have hmem : ∀ t, ∀ i : Fin g, (plane (γ' t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
          0 < (if b then (1 : ℝ) else -1) * (plane (γ' t : Surface g)).2 := fun t =>
        hγ ⟨t, rfl⟩
      show K (y : U) * Θ _ _ (mk γ') * (K (x : U))⁻¹ = Θ _ _ (mk γ')
      cases b with
      | true =>
        have hA : ∀ t, ∀ i : Fin g, (plane (γ' t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
            0 < (plane (γ' t : Surface g)).2 := fun t i hi => by simpa using hmem t i hi
        have hc : IsLocallyConstant fun t => (P (γ' t))⁻¹ * K (γ' t) * P (γ' t) :=
          (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
            (γ'.continuous.continuousAt.tendsto.eventually (hlc _ (hγ' t))).mono fun s hs =>
              hs.2 (hA t)
        have he := hc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (1 : I))
          (mem_univ 0)
        simp only [γ'.source, γ'.target] at he
        rw [hΘA _ _ γ' hA]
        calc K (y : U) * (P (y : U) * (P (x : U))⁻¹) * (K (x : U))⁻¹
            = P (y : U) * ((P (y : U))⁻¹ * K (y : U) * P (y : U)) * (P (x : U))⁻¹ *
              (K (x : U))⁻¹ := by group
          _ = _ := by rw [he]; group
      | false =>
        have hB : ∀ t, ∀ i : Fin g, (plane (γ' t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
            (plane (γ' t : Surface g)).2 < 0 := fun t i hi => by simpa using hmem t i hi
        have hc : IsLocallyConstant fun t => K (γ' t) :=
          (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
            (γ'.continuous.continuousAt.tendsto.eventually (hlc _ (hγ' t))).mono fun s hs =>
              hs.1 (hB t)
        have he := hc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (1 : I))
          (mem_univ 0)
        simp only [γ'.source, γ'.target] at he
        rw [hΘB _ _ γ' hB, he]
        group
  -- the two members
  let Up : Set U := {x | 0 < incl (x : Surface g) 2} ∪ N
  let Dn : Set U := {x | incl (x : Surface g) 2 < 0} ∪ N
  have hz : Continuous fun x : U => incl (x : Surface g) 2 := by
    exact (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp
      (contMDiff_incl.continuous.comp continuous_subtype_val)
  have hUp : IsOpen Up := (isOpen_lt continuous_const hz).union hN
  have hDn : IsOpen Dn := (isOpen_lt hz continuous_const).union hN
  have : LocallyPathConnectedSpace U :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) U
  have hub : ∀ x : U, 0 ≤ incl (x : Surface g) 2 → x ∈ Up := fun x hx =>
    hx.lt_or_eq.elim Or.inl fun e => Or.inr (heq x e.symm)
  have hdb : ∀ x : U, incl (x : Surface g) 2 ≤ 0 → x ∈ Dn := fun x hx =>
    hx.lt_or_eq.elim Or.inl fun e => Or.inr (heq x e)
  obtain ⟨Φ, hΦ, hΦu, hΦd⟩ := exists_pathValue_of_two_open (G := G) hUp hDn
    (fun x => (le_total 0 (incl (x : Surface g) 2)).elim (fun h => Or.inl (hub x h))
      fun h => Or.inr (hdb x h))
    (exists_nhds_loop_homotopic hUp) (exists_nhds_loop_homotopic hDn)
    (fun x y γ => Θ _ _ (γ.map ⟨Subtype.val, continuous_subtype_val⟩))
    (fun x y z γ δ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
      induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
      simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
        Path.map_trans]
      rw [Path.Homotopic.Quotient.mk_trans, hΘ])
    (fun x y γ => K (y : U) * Θ _ _ (γ.map ⟨Subtype.val, continuous_subtype_val⟩) *
      (K (x : U))⁻¹)
    (fun x y z γ δ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
      induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
      simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
        Path.map_trans]
      rw [Path.Homotopic.Quotient.mk_trans, hΘ]
      group)
    (fun x y x' y' γ γ' h => by
      have hN' : ∀ t, (γ t : U) ∈ N := fun t => by
        rcases (γ t).2 with h1 | h1
        · rcases (γ' t).2 with h2 | h2
          · rw [← h t] at h2
            exact absurd (show 0 < incl ((γ t : U) : Surface g) 2 from h1) (lt_asymm h2)
          · rwa [h t]
        · exact h1
      let δ : Path (⟨x, by simpa using hN' 0⟩ : N) ⟨y, by simpa using hN' 1⟩ :=
        { toFun := fun t => ⟨γ t, hN' t⟩
          source' := Subtype.ext (by simp)
          target' := Subtype.ext (by simp) }
      have hx : (x : U) = x' := by simpa using h 0
      have hy : (y : U) = y' := by simpa using h 1
      have e1 : γ'.map continuous_subtype_val =
          (δ.map continuous_subtype_val).cast hx.symm hy.symm :=
        Path.ext (funext fun t => (h t).symm)
      have hcast : ∀ {u v u' v' : U} (e : u' = u) (e' : v' = v) (c : Path u v),
          K v' * Θ u' v' (mk (c.cast e e')) * (K u')⁻¹ = K v * Θ u v (mk c) * (K u)⁻¹ := by
        rintro u v u' v' rfl rfl c; rfl
      simp only [← Path.Homotopic.Quotient.mk_map]
      refine Eq.trans ?_ (hcast hx.symm hy.symm (δ.map continuous_subtype_val)).symm |>.trans ?_
      · refine (hS _ _ (mk δ)).symm.trans ?_
        rw [← Path.Homotopic.Quotient.mk_map]; rfl
      · rw [e1]; rfl)
  refine ⟨Φ, K, fun x hx => rfl, hΦ, fun x y γ hγ => ?_, fun x y γ hγ => ?_⟩
  · let γ' : Path (⟨x, hub x (by simpa using hγ 0)⟩ : Up) ⟨y, hub y (by simpa using hγ 1)⟩ :=
      { toFun := fun t => ⟨γ t, hub _ (hγ t)⟩
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have e := hΦu _ _ (mk γ')
    rw [← Path.Homotopic.Quotient.mk_map,
      show γ'.map continuous_subtype_val = γ from Path.ext rfl] at e
    exact ⟨fun hB => e.trans (hΘB x y γ hB), fun hA => e.trans (hΘA x y γ hA)⟩
  · let γ' : Path (⟨x, hdb x (by simpa using hγ 0)⟩ : Dn) ⟨y, hdb y (by simpa using hγ 1)⟩ :=
      { toFun := fun t => ⟨γ t, hdb _ (hγ t)⟩
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have e := hΦd _ _ (mk γ')
    rw [← Path.Homotopic.Quotient.mk_map,
      show γ'.map continuous_subtype_val = γ from Path.ext rfl] at e
    exact ⟨fun hB => e.trans (show K y * Θ x y (mk γ) * (K x)⁻¹ = _ by rw [hΘB x y γ hB, mul_one]),
      fun hA => e.trans (show K y * Θ x y (mk γ) * (K x)⁻¹ = _ by rw [hΘA x y γ hA])⟩

end Canon.StandardSurface

end
