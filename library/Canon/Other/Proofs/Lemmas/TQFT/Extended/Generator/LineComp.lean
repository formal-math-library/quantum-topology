import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Band
import Canon.Other.Proofs.TQFT.Extended.Point
import Canon.Other.Proofs.TQFT.Extended.Sum

/-!
# Objects and composites on the line

Finite objects on the first axis are the zeros of functions of position; the composite of the
bordisms of two curve profiles is the bordism of a profile with the signs of the first and, from
its length on, those of the translated second one.

## Main results

* `Bord2.IsLineEnd.of_hasSign`, `Bord2.isLineEnd_pair`, `Bord2.isLineEnd_empty`.
* `Bord2.CurveProfile.bordism_comp`, `Bord2.CurveProfile.bordism_id`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

variable {ε : Type*} [InvolutiveNeg ε] {X Y Z : BordismPoints ε} {a : ε}

theorem normalDet_positionBasis (n : ℝ) (v : Fin 0 → ℝ) : normalDet positionBasis n v = n := by
  simp [normalDet, positionBasis, Module.Basis.det_apply,
    Module.Basis.toMatrix_apply]

/-- An object whose points are the zeros on the first axis of a function with non-zero derivative
there, with sign `a` where it increases and `-a` where it decreases, is their object. -/
theorem IsLineEnd.of_hasSign {p : ℝ → ℝ} (hp : IsRegularFunction p) (hc : IsCompact {y | p y = 0})
    (hcar : X.toSubmanifold.carrier = (· • firstAxis) '' {y | p y = 0})
    (hsign : ∀ y, p y = 0 → ∃ (v : Fin 0 → BordismAmbient) (c : ε),
      X.toSubmanifold.HasSign (y • firstAxis) v c ∧
        (0 < deriv p y ∧ c = a ∨ deriv p y < 0 ∧ c = -a)) : IsLineEnd X p a := by
  refine ⟨hp, hc, ?_⟩
  refine BordismPoints.ext (SignedSubmanifold.eq_of_agreeOn_univ ?_)
  refine SignedSubmanifold.agreeOn_of_hasSign isOpen_univ (fun q _ ↦ ?_) fun q _ hq ↦ ?_
  · rw [hcar]
    exact Iff.rfl
  obtain ⟨y, hy, rfl⟩ := hq
  obtain ⟨v, c, hv, hd⟩ := hsign y hy
  refine ⟨v, c, ?_, hv⟩
  have hw : (zeroSet positionBasis hp a).HasSign y (fun i ↦ i.elim0) c := by
    refine ⟨⟨hy, linearIndependent_empty_type, fun i ↦ i.elim0⟩, deriv p y, ?_, ?_⟩
    · have hne : deriv p y ≠ 0 := by rcases hd with ⟨h, -⟩ | ⟨h, -⟩; exacts [h.ne', h.ne]
      have : fderiv ℝ p y (deriv p y) = deriv p y * deriv p y := by
        rw [← toSpanSingleton_deriv]
        simp
      rw [this]
      exact mul_self_pos.2 hne
    · rw [normalDet_positionBasis]
      exact hd
  have := lineTag.hasSign_map_apply (subset_univ (zeroSet positionBasis hp a).carrier) hw
  rwa [show (fderiv ℝ lineTag.toFun y ∘ fun i : Fin 0 ↦ i.elim0) = v from
    funext fun i ↦ i.elim0] at this

theorem deriv_pairFn (y : ℝ) : deriv pairFn y = 4 * (2 * y - 1) :=
  (((((hasDerivAt_id' y).const_mul 2).sub_const 1).pow 2).sub_const 1).deriv.trans (by ring)

theorem contDiff_pairFn : ContDiff ℝ ∞ pairFn :=
  (((contDiff_const.mul contDiff_id).sub contDiff_const).pow 2).sub contDiff_const

theorem isRegularFunction_pairFn : IsRegularFunction pairFn :=
  ⟨contDiff_pairFn, fun y hy h ↦ by
    have h' : deriv pairFn y = 0 := by
      rw [← fderiv_apply_one_eq_deriv, h]
      rfl
    rw [deriv_pairFn] at h'
    rcases pairFn_eq_zero_iff.1 hy with rfl | rfl <;> norm_num at h'⟩

theorem isCompact_pairFn : IsCompact {y | pairFn y = 0} := by
  rw [show {y | pairFn y = 0} = {0, 1} from Set.ext fun y ↦ pairFn_eq_zero_iff]
  exact (toFinite _).isCompact

/-- Two points of opposite signs, as zeros on the first axis. -/
theorem isLineEnd_pair (a : ε) :
    IsLineEnd ((BordismPoints.point a).disjUnion (BordismPoints.point (-a))) pairFn (-a) := by
  have hl : pointTags.left.toFun 0 = (0 : ℝ) • firstAxis := by
    simp [pointTags, coordTag_apply]
  have hr : pointTags.right.toFun 0 = (1 : ℝ) • firstAxis := by
    simp [pointTags, coordTag_apply]
  refine .of_hasSign isRegularFunction_pairFn isCompact_pairFn ?_ fun y hy ↦ ?_
  · rw [show {y | pairFn y = 0} = {0, 1} from Set.ext fun y ↦ pairFn_eq_zero_iff, image_pair,
      ← hl, ← hr]
    ext q
    constructor
    · rintro (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [Or.inl ⟨0, rfl, rfl⟩, Or.inr ⟨0, rfl, rfl⟩]
  · have hpt : ∀ c : ε, (BordismPoints.point c).toSubmanifold.HasSign 0 (fun i ↦ i.elim0) c :=
      fun _ ↦ ⟨rfl, rfl⟩
    rcases pairFn_eq_zero_iff.1 hy with rfl | rfl
    · exact ⟨_, a, hl ▸ Or.inl (pointTags.left.hasSign_map_apply (pointTags.subset_left _) (hpt a)),
        Or.inr ⟨by rw [deriv_pairFn]; norm_num, (neg_neg a).symm⟩⟩
    · exact ⟨_, -a,
        hr ▸ Or.inr (pointTags.right.hasSign_map_apply (pointTags.subset_right _) (hpt (-a))),
        Or.inl ⟨by rw [deriv_pairFn]; norm_num, rfl⟩⟩

theorem isRegularFunction_emptyFn : IsRegularFunction emptyFn :=
  ⟨(((contDiff_const.mul contDiff_id).sub contDiff_const).pow 2).add contDiff_const,
    fun y hy ↦ absurd hy (emptyFn_pos y).ne'⟩

/-- The empty object, as the zeros of a positive function. -/
theorem isLineEnd_empty (a : ε) : IsLineEnd (BordismPoints.empty (ε := ε)) emptyFn a := by
  have h : {y | emptyFn y = 0} = ∅ := eq_empty_of_forall_notMem fun y ↦ (emptyFn_pos y).ne'
  refine .of_hasSign isRegularFunction_emptyFn (h ▸ isCompact_empty) ?_
    fun y hy ↦ absurd hy (emptyFn_pos y).ne'
  rw [h, image_empty]
  rfl

namespace CurveProfile

variable {p q r : ℝ → ℝ}

/-- The cylinder of length zero on the zeros of a function of position. -/
def id {p : ℝ → ℝ} (hp : IsRegularFunction p) (hB : ∃ B : ℝ, ∀ y, p y = 0 → |y| ≤ B) :
    CurveProfile p p where
  fn x := p x.2
  length := 0
  length_nonneg := le_rfl
  regular := hp.comp_snd
  exists_bound := hB.imp fun _ h x ↦ h x.2
  exists_collar := ⟨1, one_pos, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem bordism_id (hX : IsLineEnd X p a) (hB : ∃ B : ℝ, ∀ y, p y = 0 → |y| ≤ B) :
    (CurveProfile.id hX.regular hB).bordism hX hX = MooreBordism.id X :=
  MooreBordism.ext rfl hX.cylinder_eq.symm

/-- A profile with the signs of `γ` and, from its length on, of the translate of `δ` gives the
composite of their bordisms. -/
theorem bordism_comp (γ : CurveProfile p q) (δ : CurveProfile q r) (μ : CurveProfile p r)
    (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a) (hZ : IsLineEnd Z r a)
    (hlen : γ.length + δ.length = μ.length)
    (h : ∃ η > 0,
      (∀ t y, t < γ.length + η → SignType.sign (μ.fn (t, y)) = SignType.sign (γ.fn (t, y))) ∧
      ∀ t y, γ.length - η < t →
        SignType.sign (μ.fn (t, y)) = SignType.sign (δ.fn (t - γ.length, y))) :
    (γ.bordism hX hY).comp (δ.bordism hY hZ) = μ.bordism hX hZ := by
  obtain ⟨η, hη, hl, hr⟩ := h
  obtain ⟨η', hη', gl, gr⟩ := (γ.bordism hX hY).comp_agreeOn_left (δ.bordism hY hZ)
  refine MooreBordism.ext hlen (SignedSubmanifold.eq_of_agreeOn_univ fun x _ ↦ ?_)
  have hsh : IsRegularFunction fun x : ℝ × ℝ ↦ δ.fn (x.1 - γ.length, x.2) := by
    refine ⟨δ.regular.contDiff.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd),
      fun x hx h0 ↦ δ.regular.fderiv_ne_zero (x.1 - γ.length, x.2) hx ?_⟩
    rwa [show (fun x : ℝ × ℝ ↦ δ.fn (x.1 - γ.length, x.2)) = fun x ↦ δ.fn (x - (γ.length, 0)) from
      funext fun x ↦ congrArg δ.fn (Prod.ext rfl (sub_zero _).symm), fderiv_comp_sub,
      show x - (γ.length, (0 : ℝ)) = (x.1 - γ.length, x.2) by simp [Prod.ext_iff]] at h0
  rcases le_or_gt x.1 γ.length with hx | hx
  · exact ((gl.mono fun z hz ↦ ⟨(mem_Iio.1 hz.1).trans_le (add_le_add_right (min_le_right η η') _),
      trivial⟩).trans ((agreeOn_lineCurve γ.regular μ.regular a isOpen_Iio fun t ht y ↦
        (hl t y (ht.trans_le (add_le_add_right (min_le_left η η') _))).symm))) x
        ⟨hx.trans_lt (lt_add_of_pos_right _ (lt_min hη hη')), trivial⟩
  · have e : lineCurve hsh a = (lineCurve δ.regular a).translate γ.length :=
      lineCurve_translate δ.regular hsh γ.length (fun z ↦ by simp) a
    have hag := agreeOn_lineCurve hsh μ.regular a
      (isOpen_Ioi (a := γ.length - min η η')) fun t ht y ↦
        (hr t y (lt_of_le_of_lt (sub_le_sub_left (min_le_left η η') _) ht)).symm
    rw [e] at hag
    exact ((gr.mono fun z hz ↦ ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_right η η') _) hz.1,
      trivial⟩).trans hag) x ⟨(sub_lt_self _ (lt_min hη hη')).trans hx, trivial⟩

end CurveProfile

end Canon.Bord2
