import Canon.Topology.MappingClassGroup.Torelli
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Set Topology

noncomputable section

namespace Braid

/-- The closed unit disc `D = {z : ℂ | ‖z‖ ≤ 1}` as a topological space. The source's disc is not
fixed to be this one; this library takes the closed unit disc (a choice).
See more: bigelow-braid-groups-linear, §1.1, p. 1.
Catalogue: qt-def-braid-group. -/
abbrev Disc : Type := Metric.closedBall (0 : ℂ) 1

/-- The group `H(D, P)`: the homeomorphisms `h` of the disc with `h(P) = P` that fix the boundary
circle `‖z‖ = 1` pointwise. The print asks `P` to be `n` points of the interior; here `P` is any
finite set of points of `D` (wider; the standard points lie in the interior).
See more: bigelow-braid-groups-linear, §1.1, p. 1.
Catalogue: qt-def-braid-group. -/
def discHomeo (P : Finset Disc) : Subgroup (Disc ≃ₜ Disc) where
  carrier := {h | h '' (P : Set Disc) = P ∧ ∀ z : Disc, ‖(z : ℂ)‖ = 1 → h z = z}
  one_mem' := ⟨image_id _, fun _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨hfP, hf⟩ ⟨hgP, hg⟩
    refine ⟨?_, fun z hz => ?_⟩
    · change (f ∘ g) '' (P : Set Disc) = P
      rw [image_comp, hgP, hfP]
    · change f (g z) = z
      rw [hg z hz, hf z hz]
  inv_mem' := by
    rintro f ⟨hfP, hf⟩
    refine ⟨?_, fun z hz => ?_⟩
    · change f.symm '' (P : Set Disc) = P
      conv_lhs => rw [← hfP]
      rw [← image_comp]
      simp
    · change f.symm z = z
      conv_lhs => rw [← hf z hz]
      exact f.symm_apply_apply z

/-- Isotopy to the identity relative to `P ∪ ∂D`: a homotopy from the identity to `h` through
homeomorphisms (as in `Homeomorph.Isotopic`), every stage of which fixes each point of `P` and of
the boundary circle. The print's `I(D, P)` is the set of these members of `H(D, P)`.
See more: bigelow-braid-groups-linear, §1.1, p. 1.
Catalogue: qt-def-braid-group. -/
def IsotopicRel (P : Finset Disc) (h : discHomeo P) : Prop :=
  ∃ H : ContinuousMap.Homotopy ((Homeomorph.refl Disc : Disc ≃ₜ Disc) : C(Disc, Disc))
      ((h : Disc ≃ₜ Disc) : C(Disc, Disc)),
    (∀ t, IsHomeomorph fun x => H (t, x)) ∧
      ∀ t, ∀ z : Disc, (z ∈ P ∨ ‖(z : ℂ)‖ = 1) → H (t, z) = z

/-- The braid group `H(D, P) / I(D, P)` of the disc with the points `P`: `H(D, P)` modulo the
normal closure of the set `I(D, P)` of members isotopic to the identity relative to `P ∪ ∂D`. The
print's `I(D, P)` is that set itself; that it is already a normal subgroup is a lemma, not part of
this definition.
See more: bigelow-braid-groups-linear, §1.1, p. 1.
Catalogue: qt-def-braid-group. -/
abbrev DiscMappingClass (P : Finset Disc) : Type :=
  discHomeo P ⧸ Subgroup.normalClosure {h : discHomeo P | IsotopicRel P h}

/-- The `k`-th standard point `(2k - n + 1) / (2n)` of the real axis, `k = 0, …, n - 1`; all lie
in the open disc of radius `1/2`. The choice of the `n` points is this library's.
See more: bigelow-braid-groups-linear, §1.1, p. 1.
Catalogue: qt-def-braid-group. -/
def standardPoint (n : ℕ) (k : Fin n) : Disc :=
  ⟨(((2 * (k : ℝ) - n + 1) / (2 * n) : ℝ) : ℂ), by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos k)
    have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * n), div_le_one (by positivity), abs_le]
    constructor <;> linarith⟩

/-- The standard set `P` of `n` points of the disc: the points `standardPoint n k`. The choice of
the `n` points is this library's.
See more: bigelow-braid-groups-linear, §1.1, p. 1.
Catalogue: qt-def-braid-group. -/
def standardPoints (n : ℕ) : Finset Disc :=
  open Classical in Finset.univ.image (standardPoint n)

/-- The braid group on `n` strands in geometric form: the mapping class group `H(D, P)/I(D, P)` of
the disc with the `n` standard points. The choice of the points is this library's.
See more: bigelow-braid-groups-linear, §1.1, p. 1.
Catalogue: qt-def-braid-group. -/
abbrev MappingClassBraidGroup (n : ℕ) : Type := DiscMappingClass (standardPoints n)

/-- The radius profile `t ↦ 7/8 + t / (8 (1 + |t|))`, a homeomorphism of `ℝ` onto `(3/4, 1)`,
increasing (this library's choice of collar coordinate).
See more: bigelow-braid-groups-linear, §3.3, p. 10.
Catalogue: qt-def-full-twist-braid. -/
def collarRadius (t : ℝ) : ℝ := 7 / 8 + t / (1 + |t|) / 8

/-- The inverse of `collarRadius` on `(3/4, 1)`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.
Catalogue: qt-def-full-twist-braid. -/
def collarRadiusInv (s : ℝ) : ℝ := (8 * s - 7) / (1 - |8 * s - 7|)

/-- `collarRadius` takes its values in `(3/4, 1)`. -/
theorem collarRadius_mem (t : ℝ) : 3 / 4 < collarRadius t ∧ collarRadius t < 1 := by
  have h : 0 < 1 + |t| := by positivity
  have ha : |t / (1 + |t|)| < 1 := by
    rw [abs_div, abs_of_pos h, div_lt_one h]
    linarith
  have := abs_lt.1 ha
  unfold collarRadius
  constructor <;> linarith

/-- `collarRadiusInv` is a left inverse of `collarRadius`. -/
theorem collarRadiusInv_collarRadius (t : ℝ) : collarRadiusInv (collarRadius t) = t := by
  have h : 0 < 1 + |t| := by positivity
  unfold collarRadiusInv collarRadius
  rw [show 8 * (7 / 8 + t / (1 + |t|) / 8) - 7 = t / (1 + |t|) by ring, abs_div, abs_of_pos h,
    show 1 - |t| / (1 + |t|) = 1 / (1 + |t|) by field_simp; ring]
  field_simp

/-- `collarRadiusInv` is a right inverse of `collarRadius` on `(3/4, 1)`. -/
theorem collarRadius_collarRadiusInv {s : ℝ} (h1 : 3 / 4 < s) (h2 : s < 1) :
    collarRadius (collarRadiusInv s) = s := by
  have hu : |8 * s - 7| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hd : 0 < 1 - |8 * s - 7| := by linarith
  unfold collarRadiusInv collarRadius
  rw [abs_div, abs_of_pos hd,
    show 1 + |8 * s - 7| / (1 - |8 * s - 7|) = 1 / (1 - |8 * s - 7|) by field_simp; ring]
  field_simp
  ring

/-- The point `z / ‖z‖` of the unit circle, for `z ≠ 0`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.
Catalogue: qt-def-full-twist-braid. -/
def circlePoint (z : ℂ) (hz : ‖z‖ ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self hz]⟩

/-- The value of `circlePoint`. -/
theorem coe_circlePoint (z : ℂ) (hz : ‖z‖ ≠ 0) : (circlePoint z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

/-- The open collar `3/4 < ‖z‖ < 1` of the boundary circle (this library's choice of the print's
collar neighbourhood of `∂D`).
Declared: the open annulus has `∂D` removed, so it is not a neighbourhood of `∂D`; it carries the
twist chart. The twist's core is parallel to the printed curve, not equal to it. The `3/4` is
unprinted; the print allows punctures beyond it, and `fullTwist` excludes them by hypothesis.
See more: bigelow-braid-groups-linear, §3.3, p. 10.
Catalogue: qt-def-full-twist-braid. -/
def collar : Set Disc := {z | 3 / 4 < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 1}

/-- Points of the collar are not `0`. -/
theorem norm_ne_zero_of_mem_collar (z : collar) : ‖((z : Disc) : ℂ)‖ ≠ 0 := by
  have h : 3 / 4 < ‖((z : Disc) : ℂ)‖ := z.2.1
  linarith

/-- The norm of `r e^{2πiθ}` is `r` for `r > 0`. -/
theorem norm_collarRadius_mul (t : ℝ) (θ : UnitAddCircle) :
    ‖(collarRadius t : ℂ) * (AddCircle.toCircle θ : ℂ)‖ = collarRadius t := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [(collarRadius_mem t).1])]

/-- The model annulus `S¹ × ℝ` onto the collar: `(θ, t) ↦ r(t) e^{2πiθ}` with `r = collarRadius`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.
Catalogue: qt-def-full-twist-braid. -/
def collarHomeo : UnitAddCircle × ℝ ≃ₜ collar where
  toFun p := ⟨⟨(collarRadius p.2 : ℂ) * (AddCircle.toCircle p.1 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_collarRadius_mul]
      exact (collarRadius_mem p.2).2.le⟩, by
      change 3 / 4 < ‖_‖ ∧ ‖_‖ < 1
      rw [norm_collarRadius_mul]
      exact collarRadius_mem p.2⟩
  invFun z := ((AddCircle.homeomorphCircle one_ne_zero).symm
      (circlePoint _ (norm_ne_zero_of_mem_collar z)), collarRadiusInv ‖((z : Disc) : ℂ)‖)
  left_inv p := by
    obtain ⟨θ, t⟩ := p
    have hr : 0 < collarRadius t := by linarith [(collarRadius_mem t).1]
    refine Prod.ext ?_ ?_
    · change (AddCircle.homeomorphCircle one_ne_zero).symm (circlePoint _ _) = θ
      rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply]
      apply Circle.ext
      rw [coe_circlePoint, norm_collarRadius_mul, mul_div_right_comm,
        div_self (by exact_mod_cast hr.ne'), one_mul]
    · change collarRadiusInv ‖(collarRadius t : ℂ) * (AddCircle.toCircle θ : ℂ)‖ = t
      rw [norm_collarRadius_mul, collarRadiusInv_collarRadius]
  right_inv z := by
    have h : 3 / 4 < ‖((z : Disc) : ℂ)‖ ∧ ‖((z : Disc) : ℂ)‖ < 1 := z.2
    have hr := norm_ne_zero_of_mem_collar z
    apply Subtype.ext
    apply Subtype.ext
    change (collarRadius (collarRadiusInv _) : ℂ) *
      (AddCircle.toCircle ((AddCircle.homeomorphCircle one_ne_zero).symm
        (circlePoint _ hr)) : ℂ) = _
    rw [collarRadius_collarRadiusInv h.1 h.2, ← AddCircle.homeomorphCircle_apply one_ne_zero,
      Homeomorph.apply_symm_apply, coe_circlePoint, mul_div_cancel₀ _ (by exact_mod_cast hr)]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (Complex.continuous_ofReal.comp ((continuous_const.add
      ((continuous_snd.div (continuous_const.add continuous_snd.abs)
        fun p => (by positivity : (0 : ℝ) < 1 + |p.2|).ne').div_const _)))).mul
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst))
  continuous_invFun := by
    have hc : Continuous fun z : collar => ‖((z : Disc) : ℂ)‖ := by fun_prop
    refine Continuous.prodMk ((AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
      (Continuous.subtype_mk ?_ _)) ?_
    · exact (by fun_prop : Continuous fun z : collar => ((z : Disc) : ℂ)).div
        (Complex.continuous_ofReal.comp hc) fun z => by
          exact_mod_cast norm_ne_zero_of_mem_collar z
    · refine ((continuous_const.mul hc).sub continuous_const).div
        (continuous_const.sub ((continuous_const.mul hc).sub continuous_const).abs) fun z => ?_
      have h : 3 / 4 < ‖((z : Disc) : ℂ)‖ ∧ ‖((z : Disc) : ℂ)‖ < 1 := z.2
      have := abs_lt.2 (⟨by linarith [h.1], by linarith [h.2]⟩ :
        -1 < 8 * ‖((z : Disc) : ℂ)‖ - 7 ∧ 8 * ‖((z : Disc) : ℂ)‖ - 7 < 1)
      linarith

/-- The collar is open. -/
theorem isOpen_collar : IsOpen collar := by
  have hc : Continuous fun z : Disc => ‖(z : ℂ)‖ := by fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- The collar annulus as an open embedding of `S¹ × ℝ` into the disc. -/
theorem isOpenEmbedding_collar :
    IsOpenEmbedding (fun p => ((collarHomeo p : collar) : Disc)) :=
  isOpen_collar.isOpenEmbedding_subtypeVal.comp collarHomeo.isOpenEmbedding

namespace DiscMappingClass

variable {P : Finset Disc}

/-- The permutation of `P` induced by a member of `H(D, P)`.
See more: bigelow-braid-groups-linear, §1.1, p. 1.
Catalogue: qt-def-braid-group. -/
def homeoPerm (P : Finset Disc) : discHomeo P →* Equiv.Perm P where
  toFun h :=
    { toFun := fun x => ⟨(h : Disc ≃ₜ Disc) x, by
        have := h.2.1 ▸ mem_image_of_mem (h : Disc ≃ₜ Disc) (Finset.mem_coe.2 x.2)
        exact Finset.mem_coe.1 this⟩
      invFun := fun x => ⟨(h⁻¹ : discHomeo P).1 x, by
        have := (h⁻¹ : discHomeo P).2.1 ▸
          mem_image_of_mem (h⁻¹ : discHomeo P).1 (Finset.mem_coe.2 x.2)
        exact Finset.mem_coe.1 this⟩
      left_inv := fun x => Subtype.ext ((h : Disc ≃ₜ Disc).symm_apply_apply x)
      right_inv := fun x => Subtype.ext ((h : Disc ≃ₜ Disc).apply_symm_apply x) }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The permutation of `P` induced by a mapping class: members isotopic to the identity relative
to `P ∪ ∂D` fix `P` pointwise, so they act trivially.
See more: bigelow-braid-groups-linear, §1.1, p. 1.
Catalogue: qt-def-braid-group. -/
def perm (P : Finset Disc) : DiscMappingClass P →* Equiv.Perm P :=
  QuotientGroup.lift _ (homeoPerm P) <| Subgroup.normalClosure_le_normal <| by
    rintro h ⟨H, -, hH⟩
    refine MonoidHom.mem_ker.2 (Equiv.ext fun x => Subtype.ext ?_)
    exact (H.apply_one x).symm.trans (hH 1 x (Or.inl x.2))

/-- The class of `h` moves each point of `P` as `h` does. -/
@[simp]
theorem perm_mk (h : discHomeo P) (x : P) :
    ((perm P (QuotientGroup.mk h) x : P) : Disc) = (h : Disc ≃ₜ Disc) x :=
  rfl

/-- The Dehn twist about the collar fixes every point outside the collar. -/
theorem dehnTwist_collar_apply (z : Disc) (hz : z ∉ collar) :
    Homeomorph.dehnTwist isOpenEmbedding_collar z = z :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hz (hp ▸ (collarHomeo p).2)

/-- The Dehn twist about the collar lies in `H(D, P)` when `P` lies in `‖z‖ ≤ 3/4`. -/
theorem dehnTwist_collar_mem (hP : ∀ z ∈ P, ‖(z : ℂ)‖ ≤ 3 / 4) :
    Homeomorph.dehnTwist isOpenEmbedding_collar ∈ discHomeo P := by
  refine ⟨?_, fun z hz => dehnTwist_collar_apply z fun h => (ne_of_lt h.2) hz⟩
  refine (image_congr fun z hz => ?_).trans (image_id _)
  exact dehnTwist_collar_apply z fun h => absurd (hP z hz) (not_le.2 h.1)

/-- The full twist `Δ²`: the class of the Dehn twist about the collar `3/4 < ‖z‖ < 1` of the
boundary circle, for `P` inside `‖z‖ ≤ 3/4`. The print does not state the direction of the twist:
here it is `Homeomorph.annulusTwist`'s own, through the collar map `(θ, t) ↦ r(t) e^{2πiθ}` with
`r` increasing, i.e. the positive (left) twist for the counter-clockwise orientation of `ℂ` (a
choice of this library). The collar and the bound `3/4` on `P` are also this library's choice.
See more: bigelow-braid-groups-linear, §3.3, p. 10.
Catalogue: qt-def-full-twist-braid. -/
def fullTwist (P : Finset Disc) (hP : ∀ z ∈ P, ‖(z : ℂ)‖ ≤ 3 / 4) : DiscMappingClass P :=
  QuotientGroup.mk ⟨Homeomorph.dehnTwist isOpenEmbedding_collar, dehnTwist_collar_mem hP⟩

end DiscMappingClass

end Braid
