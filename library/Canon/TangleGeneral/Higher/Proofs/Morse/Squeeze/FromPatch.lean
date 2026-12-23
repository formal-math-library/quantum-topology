import Canon.TangleGeneral.Continuous.Proofs.SubmanifoldSubspace
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Exists
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Trim
import Canon.TangleGeneral.Higher.Proofs.StepLocal.PatchOpen

/-!
# Morse forms from Morse patches

The times of a family of tangles without heights form a fibrewise submanifold, closed in the open
boxes.  So the shares of the intervals at which a member has an aligned Morse patch on its trimmed
box form an open set, which with a share contains the smaller ones and, when there is a patch on
the centred box, small positive shares.  A patch on a trimmed box is a Morse form about a
horizontal point of the last time, which lies inside that box.

## Main results

* `TangleGeneral.Higher.isFibrewiseSubmanifold_times_pBord`: the times of a family.
* `TangleGeneral.Higher.isOpen_setOf_patch_trim`: the shares form an open set.
* `TangleGeneral.Higher.exists_pos_hasMorsePatchOn_trim`: small shares are allowed.
* `TangleGeneral.Higher.exists_isFormAt_of_patch`: a Morse form at one parameter.
-/

open Set Filter HigherBord
open Canon.Bordism (IsFibrewiseSubmanifold)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {n d l : ℕ}

/-- **The times of a family without heights** form a fibrewise submanifold. -/
theorem isFibrewiseSubmanifold_times_pBord {K : Fin d → ℕ} (σ : PBordSimplex 0 n d K l) :
    IsFibrewiseSubmanifold n
      {p : (Fin d → ℝ) × ExtSimplex l | ((0 : Fin 0 → ℝ), p.1, p.2) ∈ σ.M} := by
  refine Continuous.isFibrewiseSubmanifold_of_image
    (ContinuousLinearMap.inr ℝ (Fin 0 → ℝ) (Fin d → ℝ)) (ContinuousLinearMap.snd ℝ _ _)
    (fun _ ↦ rfl) ?_
  convert isFibrewiseSubmanifold_of_submersion σ.submersion using 1
  ext ⟨⟨z, y⟩, s⟩
  obtain rfl : z = 0 := Subsingleton.elim _ _
  exact ⟨fun ⟨q, hq, he⟩ ↦ by
    obtain ⟨h₁, rfl⟩ := Prod.mk.inj he
    obtain rfl := congrArg Prod.snd h₁
    exact hq, fun h ↦ ⟨(y, s), h, rfl⟩⟩

/-- Inside the boxes the times are closed in each family. -/
theorem eventually_times_notMem {K : Fin d → ℕ} (σ : PBordSimplex 0 n d K l)
    {p : (Fin d → ℝ) × ExtSimplex l} (hp : p ∈ boxFamily σ.I)
    (h : ((0 : Fin 0 → ℝ), p.1, p.2) ∉ σ.M) :
    ∀ᶠ q in 𝓝 p, ((0 : Fin 0 → ℝ), q.1, q.2) ∉ σ.M :=
  ((continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousAt.eventually
      (isClosed_closure.isOpen_compl.mem_nhds fun hc ↦ h (σ.isClosed _ hc hp))).mono
    fun _ hq hm ↦ hq (subset_closure hm)

variable {k j m : ℕ} {K : Fin (k + n + 1) → ℕ} (σ : PBordSimplex 0 (n + 1) (k + n + 1) K l)

/-- The member at a parameter has a patch on the box trimmed by a share. -/
def HasPatchAtShare (j : ℕ) (s : ExtSimplex l) (e : ℝ) : Prop :=
  HasMorsePatchOn (k := k) (n := n) j (timesSlice (k := k) (n := n) σ.M s)
    (Icc (trimLower σ.I (fun _ ↦ e) s) (trimUpper σ.I (fun _ ↦ e) s))

variable {σ}

/-- A patch at a share is one at each smaller share. -/
theorem HasPatchAtShare.mono {s : ExtSimplex l} {e e' : ℝ} (h : HasPatchAtShare σ j s e')
    (he : e ≤ e') : HasPatchAtShare σ j s e := by
  refine h.anti (Icc_subset_Icc (fun i ↦ ?_) fun i ↦ ?_) <;>
    simp only [trimLower, trimUpper]
  · nlinarith [(σ.I i).lt 0 s]
  · nlinarith [(σ.I i).lt (Fin.last _) s]

/-- The shares at one parameter form an interval. -/
theorem ordConnected_setOf_patch_trim (s : ExtSimplex l) :
    OrdConnected {e | e ∈ Ioo (0 : ℝ) (1 / 2) ∧ HasPatchAtShare σ j s e} :=
  ⟨fun _ ha _ hb _ hc ↦
    ⟨⟨ha.1.1.trans_le hc.1, hc.2.trans_lt hb.1.2⟩, hb.2.mono hc.2⟩⟩

variable (σ)

/-- **The shares with a patch form an open set.** -/
theorem isOpen_setOf_patch_trim (j : ℕ) :
    IsOpen {p : ExtSimplex l × ℝ | p.2 < 1 / 2 ∧ HasPatchAtShare σ j p.1 p.2} := by
  let O : Set (ExtSimplex l × ℝ) := {p | p.2 < 1 / 2}
  have hO : IsOpen O := isOpen_lt continuous_snd continuous_const
  let u : O → ExtSimplex l := fun p ↦ p.1.1
  have hu : Continuous u := continuous_fst.comp continuous_subtype_val
  have he : Continuous fun p : O ↦ p.1.2 := continuous_snd.comp continuous_subtype_val
  have hends : Continuous (fun p : O ↦ trimLower σ.I (fun _ ↦ p.1.2) (u p)) ∧
      Continuous fun p : O ↦ trimUpper σ.I (fun _ ↦ p.1.2) (u p) := by
    constructor <;> refine continuous_pi fun i ↦ ?_
    · exact ((continuous_const.add he).mul (((σ.I i).continuous_a 0).comp hu)).add
        ((continuous_const.sub he).mul (((σ.I i).continuous_b 0).comp hu))
    · exact ((continuous_const.sub he).mul (((σ.I i).continuous_a _).comp hu)).add
        ((continuous_const.add he).mul (((σ.I i).continuous_b _).comp hu))
  have hopen := isOpen_setOf_hasMorsePatchOn (k := k) (n := n) (j := j) hends.1 hends.2
    ((isFibrewiseSubmanifold_times_pBord σ).preimage hu) fun x y hy hx ↦ by
      refine ((continuous_fst.prodMk (hu.comp continuous_snd)).tendsto (y, x)).eventually
        (eventually_times_notMem σ (p := (y, u x)) (fun i ↦ ?_) hx)
      have hlt := fun i ↦ trimLower_trimUpper_mem (I := σ.I) (η := fun _ ↦ x.1.2) (s := u x) x.2 i
      exact ⟨(hlt i).1.trans_le (hy.1 i), (hy.2 i).trans_lt (hlt i).2⟩
  convert hO.isOpenMap_subtype_val _ hopen using 1
  ext p
  exact ⟨fun h ↦ ⟨⟨p, h.1⟩, h.2, rfl⟩, fun ⟨q, hq, hqp⟩ ↦ hqp ▸ ⟨q.2, hq⟩⟩

/-- The positive shares with a patch form an open set. -/
theorem isOpen_setOf_patch_trim_Ioo (j : ℕ) :
    IsOpen {p : ExtSimplex l × ℝ | p.2 ∈ Ioo 0 (1 / 2) ∧ HasPatchAtShare σ j p.1 p.2} := by
  convert (isOpen_setOf_patch_trim σ j).inter (isOpen_lt continuous_const continuous_snd) using 1
  ext p
  exact ⟨fun h ↦ ⟨⟨h.1.2, h.2⟩, h.1.1⟩, fun h ↦ ⟨⟨h.2, h.1.1⟩, h.1.2⟩⟩

/-- **With a patch on the centred box small positive shares have patches.** -/
theorem exists_pos_hasMorsePatchOn_trim {s : ExtSimplex l}
    (h : HasMorsePatchOn (k := k) (n := n) j (timesSlice (k := k) (n := n) σ.M s)
      (centredBox (fun i a ↦ (σ.I i).a a s) fun i a ↦ (σ.I i).b a s)) :
    ∃ e ∈ Ioo (0 : ℝ) (1 / 2), HasPatchAtShare σ j s e := by
  have h₀ : HasPatchAtShare σ j s 0 := h.anti fun y hy i _ ↦ by
    refine ⟨le_trans (le_of_eq ?_) (hy.1 i), (hy.2 i).trans (le_of_eq ?_)⟩ <;>
      simp only [trimLower, trimUpper] <;> ring
  obtain ⟨e, he, he'⟩ :=
    ((((Continuous.prodMk_right s).tendsto (0 : ℝ)).eventually
        ((isOpen_setOf_patch_trim σ j).mem_nhds ⟨by norm_num, h₀⟩)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
  exact ⟨e, ⟨he', he.1⟩, he.2⟩

/-- **A horizontal point of the last time is inside each trimmed box.** -/
theorem horizontal_mem_Ioo_trim {η : ExtSimplex l → ℝ} {c : ExtSimplex l → Fin (k + n + 1) → ℝ}
    {s : ExtSimplex l} (h0 : 0 < η s) (h1 : η s ≤ 1 / 2)
    (hx : ((0 : Fin 0 → ℝ), c s, s) ∈ σ.M)
    (hh : ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), c s, s), v.2 (Fin.last (k + n)) = 0)
    (i : Fin (k + n + 1)) : c s i ∈ Ioo (trimLower σ.I η s i) (trimUpper σ.I η s i) :=
  mem_boxFamily_trimTimes_of_horizontal σ (fun _ ↦ η s) (ExtSimplex.isSmooth_const _)
    (fun _ ↦ h0) (fun _ ↦ h1) hx hh i

variable {σ}

/-- **A patch on a trimmed box is a Morse form** about the horizontal point inside it. -/
theorem exists_isFormAt_of_patch {η : ExtSimplex l → ℝ}
    {c : ExtSimplex l → Fin (k + n + 1) → ℝ} {s : ExtSimplex l} (h0 : 0 < η s) (h1 : η s ≤ 1 / 2)
    (h : HasPatchAtShare σ j s (η s)) (hx : ((0 : Fin 0 → ℝ), c s, s) ∈ σ.M)
    (hh : ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), c s, s), v.2 (Fin.last (k + n)) = 0) :
    ∃ dom φ F, IsFormAt σ j (trimLower σ.I η) (trimUpper σ.I η) c s dom φ F := by
  obtain ⟨W, domU, φU, FU, -, hTW, hc⟩ := h
  refine ⟨{p | (p, ()) ∈ domU}, fun p ↦ φU (p, ()), fun p ↦ FU (p, ()), ?_⟩
  exact
    { isOpen := hc.isOpen.preimage (Continuous.prodMk_left ())
      contDiffOn := fun p hp ↦ (hc.smooth.1 (p, ()) hp).contDiffWithinAt
      mem := fun p hp ↦ ((hc.mem_iff _ () trivial).2 ⟨p, hp, rfl⟩).1
      covers := by
        rintro ⟨x, y, t⟩ hy hys hbox
        obtain rfl : x = 0 := Subsingleton.elim _ _
        obtain rfl : t = s := hys
        exact (hc.mem_iff y () trivial).1
          ⟨hy, hTW ⟨hy, fun i ↦ (hbox i).1, fun i ↦ (hbox i).2⟩⟩
      contDiff_height := contDiff_iff_contDiffAt.2 fun p ↦ hc.smooth_height.1 (p, ()) trivial
      mem_morseForms := fun p ↦ hc.mem_morseForms (p, ())
      last_eq := fun p hp ↦ hc.last_eq (p, ()) hp
      row_eq := fun p hp hj i ↦ hc.row_eq (p, ()) hp hj i
      centre_mem_Icc := fun i ↦ Ioo_subset_Icc_self (horizontal_mem_Ioo_trim σ h0 h1 hx hh i)
      centre_mem := hx
      horizontal := hh }

/-- **Patches at shares pull back.** -/
theorem hasPatchAtShare_spatial (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) (e : ℝ) :
    HasPatchAtShare (σ.spatial f) j s e ↔ HasPatchAtShare σ j (ExtSimplex.map f s) e :=
  Iff.rfl

end TangleGeneral.Higher
