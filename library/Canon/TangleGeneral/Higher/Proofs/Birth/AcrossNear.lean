import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Tangle.Higher.TangSimplex
import Canon.Lemmas.TangleGeneral.BoxFamily
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossSet
import Canon.TangleGeneral.Higher.Proofs.Birth.ChartCoordinates
import Canon.TangleGeneral.Higher.Proofs.SheetPatch

/-!
# The contracted points near a parameter

Over a compact part of the new boxes and near a parameter the points contracted across the axis
are those of one chart of the family, whose coordinates over that part form a compact set, also
where the scale is `0`: the coordinates across the axis are bounded by the difference to the axis
over the scale, which is injective on the sphere of directions.  So the contracted family is
closed in the new boxes and proper.

## Main results

* `TangleGeneral.Higher.IsBirthChart.exists_le_norm_axisBlow`: the bound across the axis.
* `TangleGeneral.Higher.IsAcrossRoom.exists_chart_near`: the chart near a parameter.
* `TangleGeneral.Higher.IsAcrossRoom.isCompact_acrossSet_inter`, `mem_acrossSet_of_mem_closure`:
  proper and closed.
-/

open Set Filter HigherBord Function
open CobordismGeneral.Generation
open Canon.Bordism (fibreDeriv)
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}


/-- The point of the axis moves continuously with its coordinate. -/
theorem continuous_axisPoint (p : Fin (n + 1)) :
    Continuous fun X : ℝ ↦ (Pi.single p X : Fin (n + 1) → ℝ) :=
  continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p

/-- A point is determined by its horizontal part and its height. -/
theorem eq_of_horizontal_eq {a b : Fin (k + (n + 1)) → ℝ}
    (hH : horizontal k n a = horizontal k n b) (hL : a (Fin.last (k + n)) = b (Fin.last (k + n))) :
    a = b :=
  funext fun i ↦ Fin.lastCases (motive := fun j : Fin (k + n + 1) ↦ a j = b j) hL
    (fun j ↦ congrFun hH j) i

/-- A compact part of an open interval lies in one with ends inside. -/
theorem exists_Ioo_superset_of_isCompact {u v : ℝ} (huv : u < v) {A : Set ℝ} (hA : IsCompact A)
    (hAI : A ⊆ Ioo u v) : ∃ a b, u < a ∧ b < v ∧ A ⊆ Ioo a b := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_between huv
  have hAI' : insert c A ⊆ Ioo u v := insert_subset ⟨hc₁, hc₂⟩ hAI
  obtain ⟨a', ha'⟩ := (hA.insert c).exists_isLeast ⟨c, mem_insert _ _⟩
  obtain ⟨b', hb'⟩ := (hA.insert c).exists_isGreatest ⟨c, mem_insert _ _⟩
  obtain ⟨a, ha₁, ha₂⟩ := exists_between (hAI' ha'.1).1
  obtain ⟨b, hb₁, hb₂⟩ := exists_between (hAI' hb'.1).2
  exact ⟨a, b, ha₁, hb₂, fun x hx ↦
    ⟨ha₂.trans_le (ha'.2 (mem_insert_of_mem _ hx)), (hb'.2 (mem_insert_of_mem _ hx)).trans_lt hb₁⟩⟩

namespace IsBirthChart

variable {M : Set (Total 0 (k + (n + 1)) l)} {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
include h

/-- **The difference to the axis over the scale** is that of the point at the scale, the height
beyond the profile once more times the scale. -/
theorem axisBlow_eq_snoc {x : Fin (n + 1) → ℝ} {w : Fin (l + 1) → ℝ} {t : ℝ}
    (hx : (x, w, t) ∈ blowDom p dom) :
    axisBlow p φ (x, w, t) = Fin.snoc (horizontal k n (acrossPath p φ F t (x, w)) -
        horizontal k n (φ (Pi.single p (x p), w)))
      (t * (acrossPath p φ F t (x, w) (Fin.last (k + n)) - F (Pi.single p (x p), w))) := by
  have hsH : ∀ (u : Fin (k + n) → ℝ) (a : ℝ),
      horizontal k n (Fin.snoc (α := fun _ ↦ ℝ) u a) = u := fun u a ↦ funext fun i ↦ by
    simp [horizontal]
  refine eq_of_horizontal_eq ?_ ?_
  · refine Eq.trans ?_ (hsH _ _).symm
    rw [horizontal_acrossPath, add_sub_cancel_left]
    rcases eq_or_ne t 0 with rfl | ht
    · rw [axisBlow_zero, axisBlow_zero]
      exact (DFunLike.congr_fun ((horizontal k n).hasFDerivAt.comp _
        ((h.contDiffAt_slice hx.1).differentiableAt (by simp)).hasFDerivAt).fderiv _).symm
    · rw [axisBlow_of_ne p ht, axisBlow_of_ne p ht, map_smul, map_sub]
  · refine Eq.trans ?_ (Fin.snoc_last (α := fun _ ↦ ℝ) _ _).symm
    rw [show acrossPath p φ F t (x, w) (Fin.last (k + n)) = acrossHeight p F t (x, w) from
      Fin.snoc_last (α := fun _ ↦ ℝ) _ _]
    rcases eq_or_ne t 0 with rfl | ht
    · rw [axisBlow_zero, zero_mul]
      exact (h.fderiv_coord (x := Pi.single p (x p)) (w := w) hx.1 _
        (fun y hy ↦ h.last_eq _ hy) _).trans ((h.isAxisFunction w).axis _ _ (by simp))
    · have e := height_axisScale h.contDiff_height h.isAxisFunction t (x, w)
      dsimp only at e
      rw [axisBlow_of_ne p ht, Pi.smul_apply, Pi.sub_apply, h.last_eq _ hx.1, h.last_eq _ hx.2, e,
        smul_eq_mul, add_sub_cancel_left]
      field_simp

/-- **The bound across the axis**: over a compact part of the domain the coordinates across the
axis are bounded by the difference to the axis over the scale, uniformly down to scale `0`. -/
theorem exists_le_norm_axisBlow {C : Set ((Fin (n + 1) → ℝ) × ExtSimplex l)} (hC : IsCompact C)
    (hCd : ∀ q ∈ C, (q.1, q.2.1) ∈ dom) :
    ∃ m > 0, ∀ (x : Fin (n + 1) → ℝ) (s : ExtSimplex l) (t : ℝ),
      (Pi.single p (x p), s) ∈ C → (axisScale p t x, s) ∈ C →
        m * ‖axisCross p x‖ ≤ ‖axisBlow p φ (x, s.1, t)‖ := by
  let S : Set ((Fin (n + 1) → ℝ) × ExtSimplex l × ℝ) :=
    {z | ‖axisCross p z.1‖ = 1 ∧ (Pi.single p (z.1 p), z.2.1) ∈ C ∧
      (axisScale p z.2.2 z.1, z.2.1) ∈ C}
  have hsc : Continuous fun z : (Fin (n + 1) → ℝ) × ExtSimplex l × ℝ ↦ axisScale p z.2.2 z.1 := by
    simp only [axisScale_apply]
    exact (((continuous_axisPoint p).comp ((continuous_apply p).comp continuous_fst))).add
      (continuous_snd.snd.smul ((axisCross p).continuous.comp continuous_fst))
  have hS : IsCompact S := by
    obtain ⟨A, hA⟩ := (hC.image continuous_fst).isBounded.exists_norm_le
    refine ((isCompact_closedBall (0 : Fin (n + 1) → ℝ) (A + 1)).prod
      ((hC.image continuous_snd).prod
        (isCompact_Icc (a := -(2 * A)) (b := 2 * A)))).of_isClosed_subset
        ?_ fun z hz ↦ ?_
    · exact (isClosed_eq (by fun_prop) continuous_const).inter
        ((hC.isClosed.preimage (((continuous_axisPoint p).comp
          ((continuous_apply p).comp continuous_fst)).prodMk continuous_snd.fst)).inter
            (hC.isClosed.preimage (hsc.prodMk continuous_snd.fst)))
    · obtain ⟨h₁, h₂, h₃⟩ := hz
      have n₁ := hA _ (mem_image_of_mem Prod.fst h₂)
      have n₂ := hA _ (mem_image_of_mem Prod.fst h₃)
      refine ⟨?_, mem_image_of_mem Prod.snd h₂, abs_le.1 ?_⟩
      · rw [mem_closedBall_zero_iff, ← single_add_axisCross p z.1]
        refine (norm_add_le _ _).trans ?_
        rw [h₁]
        exact add_le_add_left n₁ _
      · have e : z.2.2 • axisCross p z.1 = axisScale p z.2.2 z.1 - Pi.single p (z.1 p) := by
          rw [axisScale_apply, add_sub_cancel_left]
        calc |z.2.2| = ‖z.2.2 • axisCross p z.1‖ := by rw [norm_smul, h₁, mul_one, Real.norm_eq_abs]
          _ ≤ _ := by rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  let g : (Fin (n + 1) → ℝ) × ExtSimplex l × ℝ → Fin (k + (n + 1)) → ℝ := fun z ↦
    axisBlow p φ (z.1, z.2.1.1, z.2.2)
  have hg : ContinuousOn g S :=
    (contDiffOn_axisBlow h.isOpen h.contDiffOn).continuousOn.comp
      (by fun_prop : Continuous fun z : (Fin (n + 1) → ℝ) × ExtSimplex l × ℝ ↦
        (z.1, z.2.1.1, z.2.2)).continuousOn fun z hz ↦ ⟨hCd _ hz.2.1, hCd _ hz.2.2⟩
  have hg0 : ∀ z ∈ S, 0 < ‖g z‖ := by
    rintro ⟨x, s, t⟩ ⟨h₁, h₂, h₃⟩
    refine norm_pos_iff.2 fun h0 ↦ ?_
    have hne : axisCross p x ≠ 0 := fun e ↦ by simp [e] at h₁
    rcases eq_or_ne t 0 with rfl | ht
    · simp only [g, axisBlow_zero, fibreDeriv] at h0
      exact hne ((injective_iff_map_eq_zero _).1 (h.injective_fderiv _ (hCd _ h₂)) _ h0)
    · simp only [g, axisBlow_of_ne p ht, smul_eq_zero, inv_eq_zero, ht, false_or,
        sub_eq_zero] at h0
      have e := (Prod.mk.inj (h.injOn (hCd _ h₃) (hCd _ h₂) (Prod.ext h0 rfl))).1
      rw [axisScale_apply, add_eq_left, smul_eq_zero] at e
      exact hne (e.resolve_left ht)
  obtain ⟨m, hm, hmS⟩ : ∃ m > 0, ∀ z ∈ S, m ≤ ‖g z‖ := by
    obtain hS' | hS' := S.eq_empty_or_nonempty
    · exact ⟨1, one_pos, by simp [hS']⟩
    · obtain ⟨z, hz, hzm⟩ := hS.exists_isMinOn hS' hg.norm
      exact ⟨_, hg0 z hz, hzm⟩
  refine ⟨m, hm, fun x s t hax hsx ↦ ?_⟩
  rcases eq_or_ne (axisCross p x) 0 with h0 | h0
  · simp [h0]
  set r := ‖axisCross p x‖
  have hr : r ≠ 0 := norm_ne_zero_iff.2 h0
  let e : Fin (n + 1) → ℝ := Pi.single p (x p) + r⁻¹ • axisCross p x
  have hep : e p = x p := by simp [e]
  have hec : axisCross p e = r⁻¹ • axisCross p x := by
    simp [e, map_add, map_smul, axisCross_eq_self p (axisCross_self p x)]
  have hscale : axisScale p (t * r) e = axisScale p t x := by
    simp [axisScale_apply, hep, hec, smul_smul, mul_assoc, mul_inv_cancel₀ hr]
  have heq : axisBlow p φ (x, s.1, t) = r • axisBlow p φ (e, s.1, t * r) := by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [zero_mul, axisBlow_zero, axisBlow_zero, hep, hec, map_smul, smul_smul,
        mul_inv_cancel₀ hr, one_smul]
    · rw [axisBlow_of_ne p ht, axisBlow_of_ne p (mul_ne_zero ht hr), hscale, hep, smul_smul]
      congr 1
      field_simp
  have he : (e, s, t * r) ∈ S := ⟨by
    dsimp only
    rw [hec, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr], show (Pi.single p (e p), s) ∈ C by
      rwa [hep], show (axisScale p (t * r) e, s) ∈ C by rwa [hscale]⟩
  rw [heq, norm_smul, norm_norm, mul_comm m]
  exact mul_le_mul_of_nonneg_left (hmS _ he) (norm_nonneg _)

/-- **The scaled point** is read off the point at the scale, the point of the axis and the
profile there. -/
theorem apply_axisScale {x : Fin (n + 1) → ℝ} {w : Fin (l + 1) → ℝ} {t : ℝ}
    (hx : (x, w, t) ∈ blowDom p dom) :
    φ (axisScale p t x, w) = update (φ (Pi.single p (x p), w) +
        t • (acrossPath p φ F t (x, w) - φ (Pi.single p (x p), w))) (Fin.last (k + n))
      (F (Pi.single p (x p), w) + t ^ 2 *
        (acrossPath p φ F t (x, w) (Fin.last (k + n)) - F (Pi.single p (x p), w))) := by
  refine eq_of_horizontal_eq ?_ ?_
  · refine (horizontal_axisScale (p := p) (φ := φ) (F := F) t (x, w)).trans (funext fun i ↦ ?_)
    simp [horizontal]
  · rw [h.last_eq _ hx.2, height_axisScale h.contDiff_height h.isAxisFunction t (x, w)]
    refine Eq.trans ?_ (update_self (β := fun _ ↦ ℝ) _ _ _).symm
    simp [acrossPath]

variable {K : Fin (k + (n + 1)) → ℕ} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}

/-- **Compact coordinates**: the coordinates at the scales of the points in a compact part,
whose point of the axis and scaled point lie in a compact part of the family which is in the
chart, form a compact set. -/
theorem isCompact_acrossCoords (hM : M ⊆ σ.M) {T : (Fin (l + 1) → ℝ) → ℝ} (hT : Continuous T)
    {N : Set (ExtSimplex l)} (hN : IsCompact N)
    {C₀ Q : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)} (hC₀ : IsCompact C₀)
    (hC₀I : C₀ ⊆ boxFamily σ.I)
    (hcov : ∀ y ∈ σ.M, y.2.2 ∈ N → y.2 ∈ C₀ → y ∈ M) (hQ : IsCompact Q) :
    IsCompact {q : (Fin (n + 1) → ℝ) × ExtSimplex l | q.2 ∈ N ∧
      (q.1, q.2.1) ∈ acrossDom p dom T ∧ (φ (Pi.single p (q.1 p), q.2.1), q.2) ∈ C₀ ∧
        (φ (axisScale p (T q.2.1) q.1, q.2.1), q.2) ∈ C₀ ∧
          (acrossPath p φ F (T q.2.1) (q.1, q.2.1), q.2) ∈ Q} := by
  let C₁ := C₀ ∩ univ ×ˢ N
  have hσ : IsCompact (σ.M ∩ Prod.snd ⁻¹' C₁) := σ.proper _ (inter_subset_left.trans hC₀I)
    (hC₀.inter_right (isClosed_univ.prod hN.isClosed))
  have hcoord : ∀ y ∈ σ.M ∩ Prod.snd ⁻¹' C₁, ∃ x, (x, y.2.2.1) ∈ dom ∧
      φ (x, y.2.2.1) = y.2.1 := fun y hy ↦ by
    have e : y = ((0 : Fin 0 → ℝ), y.2.1, y.2.2) := Prod.ext (Subsingleton.elim _ _) rfl
    exact (h.mem_iff _ _).1 (e ▸ hcov y hy.1 hy.2.2.2 hy.2.1)
  choose! cd hcd hcde using hcoord
  let C := (fun y ↦ (cd y, y.2.2)) '' (σ.M ∩ Prod.snd ⁻¹' C₁)
  have hcdc : ContinuousOn cd (σ.M ∩ Prod.snd ⁻¹' C₁) := fun y hy ↦ by
    refine tendsto_def.2 fun U hU ↦ ?_
    have hev := h.eventually_coord_mem hM (hcd y hy) (N := U ×ˢ univ)
      (prod_mem_nhds hU univ_mem)
    rw [hcde y hy] at hev
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((continuous_snd.tendsto y).eventually hev)] with y' hy' hev'
    exact (hev' _ (hcd y' hy') (hcde y' hy')).1
  have hC : IsCompact C :=
    hσ.image_of_continuousOn (hcdc.prodMk continuous_snd.snd.continuousOn)
  have hCd : ∀ q ∈ C, (q.1, q.2.1) ∈ dom := by
    rintro _ ⟨y, hy, rfl⟩
    exact hcd y hy
  have hCiff : ∀ e (s : ExtSimplex l),
      ((e, s) ∈ C ↔ (e, s.1) ∈ dom ∧ s ∈ N ∧ (φ (e, s.1), s) ∈ C₀) := fun e s ↦ by
    refine ⟨?_, fun ⟨he, hs, hK⟩ ↦ ?_⟩
    · rintro ⟨y, hy, hye⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hye
      refine ⟨hcd y hy, hy.2.2.2, ?_⟩
      rw [hcde y hy]
      exact hy.2.1
    · have hy : ((0 : Fin 0 → ℝ), φ (e, s.1), s) ∈ σ.M ∩ Prod.snd ⁻¹' C₁ :=
        ⟨hM ((h.mem_iff _ s).2 ⟨e, he, rfl⟩), hK, trivial, hs⟩
      refine ⟨_, hy, Prod.ext ?_ rfl⟩
      exact (Prod.mk.inj (h.injOn (hcd _ hy) he (Prod.ext (hcde _ hy) rfl))).1
  obtain ⟨m, hm, hbound⟩ := h.exists_le_norm_axisBlow hC hCd
  -- the difference to the axis is bounded
  let Q₂ := {w : ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l) × ℝ |
    w.1 ∈ Q ∧ (Pi.single p w.2, w.1.2) ∈ C}
  have hQ₂ : IsCompact Q₂ := by
    refine (hQ.prod (hC.image ((continuous_apply p).comp continuous_fst))).of_isClosed_subset
      ((hQ.isClosed.preimage continuous_fst).inter (hC.isClosed.preimage
        (((continuous_axisPoint p).comp continuous_snd).prodMk
          continuous_fst.snd)))
      fun w hw ↦ ⟨hw.1, _, hw.2, ?_⟩
    simp
  let G₂ : ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l) × ℝ → Fin (k + (n + 1)) → ℝ := fun w ↦
    Fin.snoc (horizontal k n w.1.1 - horizontal k n (φ (Pi.single p w.2, w.1.2.1)))
      (T w.1.2.1 * (w.1.1 (Fin.last (k + n)) - F (Pi.single p w.2, w.1.2.1)))
  have hG₂ : ContinuousOn G₂ Q₂ := by
    have hax : Continuous fun w : ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l) × ℝ ↦
        ((Pi.single p w.2 : Fin (n + 1) → ℝ), w.1.2.1) :=
      ((continuous_axisPoint p).comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst.snd)
    refine continuousOn_pi.2 fun i ↦
      Fin.lastCases (motive := fun j : Fin (k + n + 1) ↦ ContinuousOn (fun w ↦ G₂ w j) Q₂) ?_
        (fun j ↦ ?_) i
    · refine ((hT.comp (continuous_subtype_val.comp continuous_fst.snd)).mul
        (((continuous_apply (Fin.last (k + n))).comp continuous_fst.fst).sub
          (h.contDiff_height.continuous.comp hax))).continuousOn.congr fun w _ ↦ ?_
      exact Fin.snoc_last (α := fun _ ↦ ℝ) _ _
    · refine ((((continuous_apply j).comp ((horizontal k n).continuous.comp
        continuous_fst.fst)).continuousOn (s := Q₂)).sub ((continuous_apply j).comp_continuousOn
          ((horizontal k n).continuous.comp_continuousOn
            (h.contDiffOn.continuousOn.comp hax.continuousOn fun w hw ↦ hCd _ hw.2)))).congr
              fun w _ ↦ ?_
      exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ _
  obtain ⟨B, hB⟩ := (hQ₂.image_of_continuousOn hG₂).isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := (hC.image continuous_fst).isBounded.exists_norm_le
  let E := {q : (Fin (n + 1) → ℝ) × ExtSimplex l |
    (Pi.single p (q.1 p), q.2) ∈ C ∧ (axisScale p (T q.2.1) q.1, q.2) ∈ C}
  have hsc : Continuous fun q : (Fin (n + 1) → ℝ) × ExtSimplex l ↦ axisScale p (T q.2.1) q.1 := by
    simp only [axisScale_apply]
    exact ((continuous_axisPoint p).comp
      ((continuous_apply p).comp continuous_fst)).add
        ((hT.comp (continuous_subtype_val.comp continuous_snd)).smul
          ((axisCross p).continuous.comp continuous_fst))
  have hEc : IsClosed E := (hC.isClosed.preimage (((continuous_single
      (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp
      ((continuous_apply p).comp continuous_fst)).prodMk continuous_snd)).inter
    (hC.isClosed.preimage (hsc.prodMk continuous_snd))
  have hpath : ContinuousOn (fun q : (Fin (n + 1) → ℝ) × ExtSimplex l ↦
      (acrossPath p φ F (T q.2.1) (q.1, q.2.1), q.2)) E :=
    (h.contDiffOn_acrossPath.continuousOn.comp
      (by fun_prop : Continuous fun q : (Fin (n + 1) → ℝ) × ExtSimplex l ↦
        (q.1, q.2.1, T q.2.1)).continuousOn fun q hq ↦ ⟨hCd _ hq.1, hCd _ hq.2⟩).prodMk
          continuousOn_snd
  refine ((isCompact_closedBall (0 : Fin (n + 1) → ℝ) (R + B / m)).prod hN).of_isClosed_subset
    ?_ fun q hq ↦ ?_
  · convert hpath.preimage_isClosed_of_isClosed hEc hQ.isClosed using 1
    ext q
    constructor
    · rintro ⟨hs, hd, h₁, h₂, h₃⟩
      exact ⟨⟨(hCiff _ _).2 ⟨hd.1, hs, h₁⟩, (hCiff _ _).2 ⟨hd.2, hs, h₂⟩⟩, h₃⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      obtain ⟨hd₁, hs, hk₁⟩ := (hCiff _ _).1 h₁
      obtain ⟨hd₂, -, hk₂⟩ := (hCiff _ _).1 h₂
      exact ⟨hs, ⟨hd₁, hd₂⟩, hk₁, hk₂, h₃⟩
  · obtain ⟨hs, hd, hk₁, hk₂, hqQ⟩ := hq
    refine ⟨?_, hs⟩
    have hax := (hCiff _ _).2 ⟨hd.1, hs, hk₁⟩
    have h₁' := hbound q.1 q.2 (T q.2.1) hax ((hCiff _ _).2 ⟨hd.2, hs, hk₂⟩)
    rw [h.axisBlow_eq_snoc hd] at h₁'
    have h₂' := hB _ ⟨((acrossPath p φ F (T q.2.1) (q.1, q.2.1), q.2), q.1 p),
      ⟨hqQ, hax⟩, rfl⟩
    rw [mem_closedBall_zero_iff, ← single_add_axisCross p q.1]
    refine (norm_add_le _ _).trans (add_le_add (hR _ (mem_image_of_mem Prod.fst hax)) ?_)
    rw [le_div_iff₀ hm, mul_comm]
    exact h₁'.trans h₂'

/-- **The point of the axis** is that of a chart of the whole member. -/
theorem axisPoint_member (hn : 1 ≤ n) (hM : M ⊆ σ.M) {s : ExtSimplex l} {X : ℝ}
    {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg)
    (hX : (Pi.single p X, s.1) ∈ dom) :
    (Pi.single p X, pointParam) ∈ D ∧ ψ (Pi.single p X, pointParam) = φ (Pi.single p X, s.1) ∧
      G (Pi.single p X, pointParam) = F (Pi.single p X, s.1) := by
  obtain ⟨x', hx', -, he⟩ := h.exists_acrossPath_member hn hM g (x := Pi.single p X) (t := 0)
    ⟨by simpa using hX, by simpa using hX⟩
  simp only [axisScale_zero, Pi.single_eq_same] at he
  have e₁ := g.axis_row hn hx'.1
  have e₂ := h.axis_row hn hX
  dsimp only at e₁
  dsimp only at e₂
  rw [he, e₂, Pi.single_eq_same, Pi.single_eq_same] at e₁
  rw [← e₁] at he
  exact ⟨e₁ ▸ hx'.1, he, by rw [← g.last_eq _ (e₁ ▸ hx'.1), ← h.last_eq _ hX, he]⟩

end IsBirthChart

namespace IsAcrossRoom

variable {K K' : Fin (k + (n + 1)) → ℕ} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {J : ∀ i, IntSimplex (K' i) l} {T : (Fin (l + 1) → ℝ) → ℝ} (hroom : IsAcrossRoom p σ J)
  (hn : 1 ≤ n) {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ}
include hroom hn

/-- Every chart of a part gives points of the contracted family. -/
theorem mem_acrossSet (h : IsBirthChart p M dom φ F sh) (hM : M ⊆ σ.M)
    {z : Total 0 (k + (n + 1)) l} (hz : z.2 ∈ boxFamily J) {x : Fin (n + 1) → ℝ}
    (hx : (x, z.2.2.1) ∈ acrossDom p dom T)
    (he : acrossPath p φ F (T z.2.2.1) (x, z.2.2.1) = z.2.1) : z ∈ acrossSet p σ.M T J := by
  obtain ⟨D, ψ, G, sg, g, -⟩ := hroom.exists_chart z.2.2
  obtain ⟨x', hx', he', -⟩ := h.exists_acrossPath_member hn hM g hx
  exact ⟨hz, D, ψ, G, sg, g, x', hx', he'.trans he⟩

variable (hT : Continuous T) (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
include hT hT01

/-- **Where the points come from**: over a compact part of the new boxes and near a parameter
the point of the axis and the scaled point under a contracted point lie in a compact part of the
old boxes. -/
theorem exists_compact_sources (s₀ : ExtSimplex l)
    {Q : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)} (hQ : IsCompact Q) (hQJ : Q ⊆ boxFamily J) :
    ∃ N ∈ 𝓝 s₀, IsCompact N ∧ ∃ C₀ : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l),
      IsCompact C₀ ∧ C₀ ⊆ boxFamily σ.I ∧
        ∀ (D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ)))
          (ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ)
          (G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ) (sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ),
          ∀ s ∈ N, ∀ x, IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg →
            (x, pointParam, T s.1) ∈ blowDom p D →
            (acrossPath p ψ G (T s.1) (x, pointParam), s) ∈ Q →
              (ψ (Pi.single p (x p), pointParam), s) ∈ C₀ ∧
                (ψ (axisScale p (T s.1) x, pointParam), s) ∈ C₀ := by
  set d := axisDir k n
  have hrow := axisDir_eq_row (k := k) p (by omega)
  set lo := fun s : ExtSimplex l ↦ (J d).a 0 s
  set hi := fun s : ExtSimplex l ↦ (J d).b (Fin.last _) s
  have hlo : Continuous lo := ExtSimplex.IsSmooth.continuous ((J d).smooth_a _)
  have hhi : Continuous hi := ExtSimplex.IsSmooth.continuous ((J d).smooth_b _)
  -- the span of the axis over the compact part
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : ℝ, lo s₀ < a ∧ b < hi s₀ ∧
      ∀ z ∈ Q, z.2 = s₀ → z.1 d ∈ Ioo a b := by
    have hne : lo s₀ < hi s₀ := ((J d).lt 0 s₀).trans_le ((J d).b_mono _ _ (Fin.zero_le _) s₀)
    obtain ⟨a, b, ha, hb, hsub⟩ := exists_Ioo_superset_of_isCompact hne
      (((hQ.inter_right (isClosed_eq continuous_snd continuous_const)).image
        ((continuous_apply d).comp continuous_fst)))
      (image_subset_iff.2 fun z (hz : z ∈ Q ∩ {z | z.2 = s₀}) ↦ by
        show z.1 d ∈ Ioo (lo s₀) (hi s₀)
        rw [← show z.2 = s₀ from hz.2]
        exact mem_Ioo.2 (hQJ hz.1 d))
    exact ⟨a, b, ha, hb, fun z hz hs ↦ hsub ⟨z, ⟨hz, hs⟩, rfl⟩⟩
  -- a chart around the axis there
  obtain ⟨D₀, ψ₀, G₀, sg₀, g₀, hg₀⟩ := hroom.exists_chart s₀
  have hspan : ∀ X ∈ Icc a b, (Pi.single p X, pointParam) ∈ D₀ := fun X hX ↦
    hg₀ X ⟨ha.trans_le hX.1, hX.2.trans_lt hb⟩
  let C₀ : Set (Fin (k + (n + 1)) → ℝ) := (fun X ↦ ψ₀ (Pi.single p X, pointParam)) '' Icc a b
  have hC₀ : IsCompact C₀ := isCompact_Icc.image_of_continuousOn
    (g₀.contDiffOn.continuousOn.comp
      (f := fun X : ℝ ↦ ((Pi.single p X : Fin (n + 1) → ℝ), pointParam))
      (((continuous_axisPoint p).prodMk continuous_const).continuousOn) hspan)
  have hC₀M : ∀ y ∈ C₀, ((0 : Fin 0 → ℝ), y, s₀) ∈ σ.M := by
    rintro _ ⟨X, hX, rfl⟩
    exact (g₀.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hspan X hX, rfl⟩
  obtain ⟨V₁, dom₁, φ₁, F₁, sh₁, -, hV₁, -, h₁, -, -, -, hφ₁⟩ :=
    exists_isBirthChart_near σ isOpen_univ (W₀ := univ) (by simpa using g₀) hC₀
      (subset_univ _) hC₀M
  have hspan₁ : ∀ X ∈ Icc a b, (Pi.single p X, s₀.1) ∈ dom₁ := fun X hX ↦
    (h₁.mem_dom_of_slice g₀ hφ₁ (hspan X hX)
      ⟨hC₀M _ (mem_image_of_mem _ hX), hV₁ _ (mem_image_of_mem _ hX)⟩).1
  -- a compact neighbourhood
  have := ExtSimplex.isLocallyCompactSpace l
  have hQab : IsClosed ((fun z : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l ↦ z.2) ''
      (Q \ {z | z.1 d ∈ Ioo a b})) :=
    ((hQ.diff (isOpen_Ioo.preimage ((continuous_apply d).comp continuous_fst))).image
      continuous_snd).isClosed
  obtain ⟨N₁, hN₁, hN₁sub, hN₁c⟩ := local_compact_nhds (x := s₀)
    (inter_mem (inter_mem ((hlo.tendsto s₀).eventually_lt_const ha)
      ((hhi.tendsto s₀).eventually_const_lt hb))
      (inter_mem (isCompact_Icc.eventually_forall_of_forall_eventually
          (P := fun (s : ExtSimplex l) (X : ℝ) ↦ ((Pi.single p X : Fin (n + 1) → ℝ), s.1) ∈ dom₁)
          fun X hX ↦ (((continuous_axisPoint p).comp
            continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst)).continuousAt
              |>.preimage_mem_nhds (h₁.isOpen.mem_nhds (hspan₁ X hX)))
        (hQab.isOpen_compl.mem_nhds (by
          rintro ⟨z, hz, hzs⟩
          exact hz.2 (hab z hz.1 hzs)))))
  have hloN : ∀ s ∈ N₁, ∀ X ∈ Icc a b, X ∈ Ioo (lo s) (hi s) := fun s hs X hX ↦
    ⟨(hN₁sub hs).1.1.trans_le hX.1, hX.2.trans_lt (hN₁sub hs).1.2⟩
  have hdom₁ : ∀ s ∈ N₁, ∀ X ∈ Icc a b, (Pi.single p X, s.1) ∈ dom₁ := fun s hs ↦
    (hN₁sub hs).2.1
  have hQN : ∀ z ∈ Q, z.2 ∈ N₁ → z.1 d ∈ Icc a b := fun z hz hs ↦
    Ioo_subset_Icc_self (not_not.1 fun hne ↦ (hN₁sub hs).2.2 ⟨z, ⟨hz, hne⟩, rfl⟩)
  -- the axis and the scaled points
  let cc : ℝ × ExtSimplex l → Fin (k + (n + 1)) → ℝ := fun z ↦ φ₁ (Pi.single p z.1, z.2.1)
  let gg : ℝ × ExtSimplex l → ℝ := fun z ↦ F₁ (Pi.single p z.1, z.2.1)
  let back : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l → (Fin (k + (n + 1)) → ℝ) × ExtSimplex l :=
    fun z ↦ (update (cc (z.1 d, z.2) + T z.2.1 • (z.1 - cc (z.1 d, z.2))) (Fin.last (k + n))
      (gg (z.1 d, z.2) + T z.2.1 ^ 2 * (z.1 (Fin.last (k + n)) - gg (z.1 d, z.2))), z.2)
  let axis : ℝ × ExtSimplex l → (Fin (k + (n + 1)) → ℝ) × ExtSimplex l := fun z ↦ (cc z, z.2)
  have hcc : ContinuousOn cc (Icc a b ×ˢ N₁) := h₁.contDiffOn.continuousOn.comp
    (((continuous_axisPoint p).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousOn
    fun z hz ↦ hdom₁ _ hz.2 _ hz.1
  have hgg : Continuous gg := h₁.contDiff_height.continuous.comp
    (((continuous_axisPoint p).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  let Q₁ := Q ∩ univ ×ˢ N₁
  have hQ₁ : IsCompact Q₁ := hQ.inter_right (isClosed_univ.prod hN₁c.isClosed)
  have hback : ContinuousOn back Q₁ := by
    have hz : ContinuousOn (fun z : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l ↦ cc (z.1 d, z.2)) Q₁ :=
      hcc.comp ((((continuous_apply d).comp continuous_fst).prodMk continuous_snd).continuousOn)
        fun z hz ↦ ⟨hQN z hz.1 hz.2.2, hz.2.2⟩
    have ht : Continuous fun z : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l ↦ T z.2.1 :=
      hT.comp (continuous_subtype_val.comp continuous_snd)
    have hg : Continuous fun z : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l ↦ gg (z.1 d, z.2) :=
      hgg.comp (((continuous_apply d).comp continuous_fst).prodMk continuous_snd)
    exact ((continuous_fst.update (Fin.last (k + n)) continuous_snd).comp_continuousOn
      ((hz.add (ht.continuousOn.smul (continuousOn_fst.sub hz))).prodMk
        (hg.add ((ht.pow 2).mul
          (((continuous_apply _).comp continuous_fst).sub hg))).continuousOn)).prodMk
            continuousOn_snd
  let K₀ := back '' Q₁ ∪ axis '' Icc a b ×ˢ N₁
  have hK₀ : IsCompact K₀ := (hQ₁.image_of_continuousOn hback).union
    ((isCompact_Icc.prod hN₁c).image_of_continuousOn (hcc.prodMk continuousOn_snd))
  have hccM : ∀ s ∈ N₁, ∀ X ∈ Icc a b, ((0 : Fin 0 → ℝ), cc (X, s), s) ∈ σ.M :=
    fun s hs X hX ↦ ((h₁.mem_iff _ s).2 ⟨_, hdom₁ s hs X hX, rfl⟩).1
  have hK₀I : K₀ ⊆ boxFamily σ.I := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · intro i
      have hc := σ.subset_box _ (hccM _ hz.2.2 _ (hQN z hz.1 hz.2.2))
      have hy := hroom.box (hQJ hz.1)
      have ht := hT01 z.2
      rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
      · have hcl : cc (z.1 d, z.2) (Fin.last (k + n)) = gg (z.1 d, z.2) :=
          h₁.last_eq _ (hdom₁ _ hz.2.2 _ (hQN z hz.1 hz.2.2))
        have hl := mem_Ioo.2 (hc (Fin.last (k + n)))
        dsimp only at hl
        rw [hcl] at hl
        simpa [back] using (convex_Ioo _ _).add_smul_sub_mem hl
          (mem_Ioo.2 (hy (Fin.last (k + n))))
          (t := T z.2.1 ^ 2) ⟨sq_nonneg _, pow_le_one₀ ht.1 ht.2⟩
      · simpa [back, hi] using
          (convex_Ioo _ _).add_smul_sub_mem (mem_Ioo.2 (hc i)) (mem_Ioo.2 (hy i)) ht
    · exact σ.subset_box _ (hccM _ hz.2 _ hz.1)
  refine ⟨N₁, hN₁, hN₁c, K₀, hK₀, hK₀I, fun D ψ G sg s hs x g hx hxQ ↦ ?_⟩
  have hX : acrossPath p ψ G (T s.1) (x, pointParam) d = x p := by
    show acrossPath p ψ G (T s.1) (x, pointParam) (axisDir k n) = x p
    rw [← hrow]
    exact g.acrossPath_axis hn hx
  have hXab : x p ∈ Icc a b := hX ▸ hQN _ hxQ hs
  obtain ⟨-, he, hG⟩ := h₁.axisPoint_member hn inter_subset_left g (hdom₁ s hs _ hXab)
  refine ⟨Or.inr ⟨(x p, s), ⟨hXab, hs⟩, Prod.ext he.symm rfl⟩,
    Or.inl ⟨(acrossPath p ψ G (T s.1) (x, pointParam), s), ⟨hxQ, trivial, hs⟩, Prod.ext ?_ rfl⟩⟩
  rw [g.apply_axisScale hx, he, hG]
  simp only [back, hX, cc, gg]

/-- **One chart near a parameter**: over a compact part of the new boxes the contracted points
near the parameter are those of a chart of a part of the family, with compact coordinates. -/
theorem exists_chart_near (s₀ : ExtSimplex l) {Q : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}
    (hQ : IsCompact Q) (hQJ : Q ⊆ boxFamily J) :
    ∃ N ∈ 𝓝 s₀, ∃ (M : Set (Total 0 (k + (n + 1)) l))
      (dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
      (φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
      (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
      (sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ),
      M ⊆ σ.M ∧ IsBirthChart p M dom φ F sh ∧
      IsCompact {q : (Fin (n + 1) → ℝ) × ExtSimplex l | q.2 ∈ N ∧
        (q.1, q.2.1) ∈ acrossDom p dom T ∧
          (acrossPath p φ F (T q.2.1) (q.1, q.2.1), q.2) ∈ Q} ∧
      ∀ z : Total 0 (k + (n + 1)) l, z.2.2 ∈ N → z.2 ∈ Q →
        (z ∈ acrossSet p σ.M T J ↔ ∃ x, (x, z.2.2.1) ∈ acrossDom p dom T ∧
          acrossPath p φ F (T z.2.2.1) (x, z.2.2.1) = z.2.1) := by
  obtain ⟨N₁, hN₁, hN₁c, C₀, hC₀, hC₀I, hsrc⟩ :=
    hroom.exists_compact_sources hn hT hT01 s₀ hQ hQJ
  obtain ⟨D₀, ψ₀, G₀, sg₀, g₀, -⟩ := hroom.exists_chart s₀
  have hσ : IsCompact (σ.M ∩ Prod.snd ⁻¹' (C₀ ∩ univ ×ˢ N₁)) :=
    σ.proper _ (inter_subset_left.trans hC₀I)
      (hC₀.inter_right (isClosed_univ.prod hN₁c.isClosed))
  let C : Set (Fin (k + (n + 1)) → ℝ) :=
    (fun y ↦ y.2.1) '' (σ.M ∩ Prod.snd ⁻¹' (C₀ ∩ univ ×ˢ N₁) ∩ {y | y.2.2 = s₀})
  have hCM : ∀ y ∈ C, ((0 : Fin 0 → ℝ), y, s₀) ∈ σ.M := by
    rintro _ ⟨⟨e, y, s⟩, ⟨⟨hy, -⟩, hs⟩, rfl⟩
    obtain rfl : s = s₀ := hs
    obtain rfl : e = 0 := Subsingleton.elim _ _
    exact hy
  obtain ⟨V, dom, φ, F, sh, hV, hCV, -, h, -, -, -, -⟩ :=
    exists_isBirthChart_near σ isOpen_univ (W₀ := univ) (by simpa using g₀)
      ((hσ.inter_right (isClosed_eq continuous_snd.snd continuous_const)).image
        continuous_snd.fst) (subset_univ _) hCM
  obtain ⟨O, hO, hs₀O, hcov⟩ := exists_isOpen_covering σ (Z := C₀) hN₁ hσ hV fun y hy hyC ↦
    hCV y ⟨((0 : Fin 0 → ℝ), y, s₀), ⟨⟨hy, hyC, trivial, mem_of_mem_nhds hN₁⟩, rfl⟩, rfl⟩
  have := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨N, hN, hNsub, hNc⟩ := local_compact_nhds (x := s₀)
    (inter_mem hN₁ ((hO.preimage continuous_subtype_val).mem_nhds hs₀O))
  have hKM : ∀ y ∈ σ.M, y.2.2 ∈ N → y.2 ∈ C₀ → y ∈ σ.M ∩ {y | (y.2.1, y.2.2.1) ∈ V} :=
    fun y hy hs hK ↦ ⟨hy, hcov _ hy (hNsub hs).2 hK⟩
  refine ⟨N, hN, _, dom, φ, F, sh, inter_subset_left, h, ?_, fun z hs hzQ ↦
    ⟨fun hz ↦ ?_, fun ⟨x, hx, he⟩ ↦ hroom.mem_acrossSet hn h inter_subset_left (hQJ hzQ) hx he⟩⟩
  · convert h.isCompact_acrossCoords inter_subset_left hT hNc hC₀ hC₀I hKM hQ using 1
    ext q
    refine ⟨fun ⟨hqN, hq, hqQ⟩ ↦ ?_, fun ⟨hqN, hq, _, _, hqQ⟩ ↦ ⟨hqN, hq, hqQ⟩⟩
    obtain ⟨Dm, ψ, G, sg, g, -⟩ := hroom.exists_chart q.2
    obtain ⟨x', hx', he', hs'⟩ := h.exists_acrossPath_member hn inter_subset_left g hq
    obtain ⟨hk₁, hk₂⟩ := hsrc _ ψ G sg q.2 (hNsub hqN).1 x' g hx' (he'.symm ▸ hqQ)
    obtain ⟨-, hea, -⟩ := h.axisPoint_member hn inter_subset_left g hq.1
    have hp : x' p = q.1 p :=
      (g.acrossPath_axis hn hx').symm.trans ((congrFun he' _).trans (h.acrossPath_axis hn hq))
    rw [hp, hea] at hk₁
    rw [hs'] at hk₂
    exact ⟨hqN, hq, hk₁, hk₂, hqQ⟩
  · obtain ⟨-, D, ψ, G, sg, g, x, hx, he⟩ := hz
    obtain ⟨hk₁, hk₂⟩ := hsrc D ψ G sg z.2.2 (hNsub hs).1 x g hx (he.symm ▸ hzQ)
    have hm : ∀ e, (e, pointParam) ∈ D →
        ((0 : Fin 0 → ℝ), ψ (e, pointParam), z.2.2) ∈ σ.M := fun e he ↦
      (g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨e, he, rfl⟩
    obtain ⟨x', hx', he', -⟩ := h.exists_acrossPath_of_member hn inter_subset_left g hx
      (hKM _ (hm _ hx.1) hs hk₁) (hKM _ (hm _ hx.2) hs hk₂)
    exact ⟨x', hx', he'.trans he⟩

/-- **The contracted family is proper.** -/
theorem isCompact_acrossSet_inter {Q : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}
    (hQJ : Q ⊆ boxFamily J) (hQ : IsCompact Q) :
    IsCompact (acrossSet p σ.M T J ∩ Prod.snd ⁻¹' Q) := by
  have := ExtSimplex.isLocallyCompactSpace l
  choose N hN M dom φ F sh hM h hD hiff using
    fun s₀ ↦ hroom.exists_chart_near hn hT hT01 s₀ hQ hQJ
  obtain ⟨I, -, hI⟩ := (hQ.image continuous_snd).elim_nhds_subcover N fun s _ ↦ hN s
  have e : acrossSet p σ.M T J ∩ Prod.snd ⁻¹' Q = ⋃ s₀ ∈ I,
      (fun q : (Fin (n + 1) → ℝ) × ExtSimplex l ↦
        ((0 : Fin 0 → ℝ), acrossPath p (φ s₀) (F s₀) (T q.2.1) (q.1, q.2.1), q.2)) ''
      {q | q.2 ∈ N s₀ ∧ (q.1, q.2.1) ∈ acrossDom p (dom s₀) T ∧
        (acrossPath p (φ s₀) (F s₀) (T q.2.1) (q.1, q.2.1), q.2) ∈ Q} := by
    ext z
    simp only [mem_iUnion, mem_image, exists_prop]
    constructor
    · rintro ⟨hz, hzQ⟩
      obtain ⟨s₀, hs₀, hzN⟩ := mem_iUnion₂.1 (hI (mem_image_of_mem Prod.snd hzQ))
      obtain ⟨x, hx, he⟩ := (hiff s₀ z hzN hzQ).1 hz
      exact ⟨s₀, hs₀, (x, z.2.2), ⟨hzN, hx,
        show (acrossPath p _ _ _ _, z.2.2) ∈ Q by rw [he]; exact hzQ⟩,
        Prod.ext (Subsingleton.elim _ _) (Prod.ext he rfl)⟩
    · rintro ⟨s₀, -, q, ⟨hqN, hq, hqQ⟩, rfl⟩
      exact ⟨(hiff s₀ _ hqN hqQ).2 ⟨q.1, hq, rfl⟩, hqQ⟩
  rw [e]
  refine I.isCompact_biUnion fun s₀ _ ↦ (hD s₀).image_of_continuousOn ?_
  exact continuousOn_const.prodMk (((h s₀).contDiffOn_acrossPath.continuousOn.comp
    (by fun_prop : Continuous fun q : (Fin (n + 1) → ℝ) × ExtSimplex l ↦
      (q.1, q.2.1, T q.2.1)).continuousOn fun q hq ↦ hq.2.1).prodMk continuousOn_snd)

/-- **The contracted family is closed in the new boxes.** -/
theorem mem_acrossSet_of_mem_closure {z : Total 0 (k + (n + 1)) l}
    (hz : z ∈ closure (acrossSet p σ.M T J)) (hbox : z.2 ∈ boxFamily J) :
    z ∈ acrossSet p σ.M T J := by
  obtain ⟨Q, hQ, hQs, hQc⟩ :=
    exists_compact_nhds_subset ((isOpen_boxes J).mem_nhds hbox)
  have hmem : z ∈ closure (acrossSet p σ.M T J ∩ Prod.snd ⁻¹' Q) :=
    mem_closure_iff_nhds.2 fun O hO ↦ by
      obtain ⟨y, ⟨hyO, hyQ⟩, hy⟩ := mem_closure_iff_nhds.1 hz _
        (inter_mem hO (continuous_snd.continuousAt hQ))
      exact ⟨y, hyO, hy, hyQ⟩
  exact ((hroom.isCompact_acrossSet_inter hn hT hT01 hQs hQc).isClosed.closure_subset hmem).1

end IsAcrossRoom

end TangleGeneral.Higher
