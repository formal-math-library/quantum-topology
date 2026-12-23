import Canon.Lemmas.TangleGeneral.ContractMap
import Canon.TangleGeneral.Higher.Proofs.Birth.Chart
import Canon.TangleGeneral.Higher.Proofs.Birth.Straighten
import Canon.TangleGeneral.Higher.Proofs.Members

/-!
# Contracting birth charts to affine positions

About a centre on the axis which moves smoothly with the parameter, the horizontal part of a
birth chart is rescaled: its value at the centre plus the increment to the shrunk point divided by
the scale, which at scale `0` is affine.  The height becomes its restriction to the axis plus half
the Hessian across the axis at the shrunk point of the axis.  So the restriction stays, the
Hessian across the axis is read at the shrunk point, and at scale `1` only the height changes, by
the flattening.  The rows stay the coordinates moved along the axis.

## Main definitions

* `TangleGeneral.Higher.contractHeight`: the height at a scale.
* `TangleGeneral.Higher.contractShift`, `TangleGeneral.Higher.contractPath`: rows and points.

## Main results

* `TangleGeneral.Higher.isAxisFunction_contractHeight`, `hessian_contractHeight`: the data.
* `TangleGeneral.Higher.IsBirthChart.contractPath_one`, `contractPath_zero`: the ends.
* `TangleGeneral.Higher.IsBirthChart.contract`: the contracted charts.
-/

open Set Filter HigherBord
open CobordismGeneral (IsAxisFunction axisRestriction)
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Height

variable {N : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : Fin N}
  {F : (Fin N → ℝ) × P → ℝ} {ζ : P → ℝ}

/-- The height at scale `t`: the restriction to the axis plus the form across it at the shrunk
point of the axis. -/
def contractHeight (p : Fin N) (F : (Fin N → ℝ) × P → ℝ) (ζ : P → ℝ) (t : ℝ)
    (q : (Fin N → ℝ) × P) : ℝ :=
  F (Pi.single p (q.1 p), q.2) + axisForm p F (shrinkPoint ζ t (q.1 p, q.2), q.2) q.1 q.1

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- At scale `1` it is the flattened height. -/
theorem contractHeight_one (q : (Fin N → ℝ) × P) :
    contractHeight p F ζ 1 q = axisQuadratic p F q := by
  simp [contractHeight, axisQuadratic, shrinkPoint]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The restriction to the axis is kept. -/
theorem axisRestriction_contractHeight (t : ℝ) (s : P) :
    axisRestriction (fun y ↦ contractHeight p F ζ t (y, s)) p =
      axisRestriction (fun y ↦ F (y, s)) p := by
  funext X
  simp [axisRestriction, contractHeight, axisForm, CobordismGeneral.Generation.axisCross_single]

variable (hF : ContDiff ℝ ∞ F)
include hF

/-- It is smooth jointly in the scale, the point and the parameter. -/
theorem contDiff_contractHeight (hζ : ContDiff ℝ ∞ ζ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t : E → ℝ} {r : E → (Fin N → ℝ) × P} (ht : ContDiff ℝ ∞ t)
    (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ fun x ↦ contractHeight p F ζ (t x) (r x) := by
  have hX : ContDiff ℝ ∞ fun x ↦ (r x).1 p := (contDiff_apply ℝ ℝ p).comp hr.fst
  have hs : ContDiff ℝ ∞ fun x ↦ shrinkPoint ζ (t x) ((r x).1 p, (r x).2) :=
    (hζ.comp hr.snd).add (ht.smul (hX.sub (hζ.comp hr.snd)))
  exact ((contDiff_comp_axisPoint hF p).comp hr).add
    ((((contDiff_axisForm hF p).comp (hs.prodMk hr.snd)).clm_apply hr.fst).clm_apply hr.fst)

/-- Its derivatives across the axis. -/
theorem fderiv_contractHeight (t : ℝ) (s : P) (x : Fin N → ℝ) {v w : Fin N → ℝ} (hv : v p = 0)
    (hw : w p = 0) :
    fderiv ℝ (fun y ↦ contractHeight p F ζ t (y, s)) x v =
        fderiv ℝ (fderiv ℝ fun y ↦ F (y, s))
          (Pi.single p (shrinkPoint ζ t (x p, s)))
            (CobordismGeneral.Generation.axisCross p x) v ∧
      fderiv ℝ (fderiv ℝ fun y ↦ contractHeight p F ζ t (y, s)) x v w =
        fderiv ℝ (fderiv ℝ fun y ↦ F (y, s))
          (Pi.single p (shrinkPoint ζ t (x p, s))) v w := by
  have hμ : ContDiff ℝ 2 fun X : ℝ ↦ F (Pi.single p X, s) :=
    (CobordismGeneral.contDiff_axisRestriction (p := p) (contDiff_height_slice hF s)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hA : ContDiff ℝ 2 fun X : ℝ ↦ axisForm p F (shrinkPoint ζ t (X, s), s) :=
    ((contDiff_axisForm hF p).comp (((contDiff_const (c := ζ s)).add
      ((contDiff_id.sub (contDiff_const (c := ζ s))).const_smul t)).prodMk
        (contDiff_const (c := s)))).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hs := ((contDiff_height_slice hF s).contDiffAt
    (x := Pi.single p (shrinkPoint ζ t (x p, s)))).isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  obtain ⟨e₁, e₂⟩ := fderiv_profileForm hμ hA x hv hw
  refine ⟨e₁.trans ?_, e₂.trans ?_⟩
  · simp only [axisForm, smul_apply, ContinuousLinearMap.bilinearComp_apply, smul_eq_mul,
      CobordismGeneral.Generation.axisCross_eq_self p hv,
      hs v (CobordismGeneral.Generation.axisCross p x)]
    ring
  · simp only [axisForm, smul_apply, ContinuousLinearMap.bilinearComp_apply, smul_eq_mul,
      CobordismGeneral.Generation.axisCross_eq_self p hv,
      CobordismGeneral.Generation.axisCross_eq_self p hw, hs w v]
    ring

/-- **It has the axis as a fold.** -/
theorem isAxisFunction_contractHeight {s : P} (h : IsAxisFunction (fun y ↦ F (y, s)) p) (t : ℝ) :
    IsAxisFunction (fun y ↦ contractHeight p F ζ t (y, s)) p where
  neg x v hv hz := by
    rw [(fderiv_contractHeight hF t s x (hz p le_rfl) (hz p le_rfl)).2]
    exact h.neg _ v hv hz
  pos x v hv hz := by
    rw [(fderiv_contractHeight hF t s x (hz p le_rfl) (hz p le_rfl)).2]
    exact h.pos _ v hv hz
  axis X v hv := by
    rw [(fderiv_contractHeight hF t s _ hv hv).1, CobordismGeneral.Generation.axisCross_single,
      map_zero]
    rfl
  third X := by rw [axisRestriction_contractHeight]; exact h.third X

/-- **The Hessian on the axis**: the block across it at the shrunk point and the second derivative
of the restriction along it. -/
theorem hessian_contractHeight (hζ : ContDiff ℝ ∞ ζ) {s : P}
    (h : IsAxisFunction (fun y ↦ F (y, s)) p) (t X : ℝ) (v w : Fin N → ℝ) :
    fderiv ℝ (fderiv ℝ fun y ↦ contractHeight p F ζ t (y, s)) (Pi.single p X) v w =
      fderiv ℝ (fderiv ℝ fun y ↦ F (y, s)) (Pi.single p (shrinkPoint ζ t (X, s)))
          (Function.update v p 0) (Function.update w p 0) +
        v p * w p * deriv (deriv (axisRestriction (fun y ↦ F (y, s)) p)) X := by
  rw [(isAxisFunction_contractHeight hF h t).hessian_eq
      ((contDiff_contractHeight hF hζ contDiff_const
        (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top)),
    (fderiv_contractHeight hF t s _ (by simp) (by simp)).2, axisRestriction_contractHeight,
    Pi.single_eq_same]

end Height

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- The centre on the axis. -/
def axisCentre (p : Fin (n + 1)) (ζ : (Fin (l + 1) → ℝ) → ℝ) (w : Fin (l + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  Pi.single p (ζ w)

/-- The shift of the rows at scale `t`. -/
def contractShift (sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ)
    (ζ T : (Fin (l + 1) → ℝ) → ℝ) (z : ℝ × (Fin (l + 1) → ℝ)) : Fin (n + 1) → ℝ :=
  contractAbout sh ζ (T z.2) z

/-- The points at scale `T`. -/
def contractPath (p : Fin (n + 1))
    (φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (ζ T : (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) : Fin (k + (n + 1)) → ℝ :=
  Fin.snoc (contractAbout (fun r ↦ horizontal k n (φ r)) (axisCentre p ζ) (T q.2) q)
    (contractHeight p F ζ (T q.2) q)

/-- The centre is smooth. -/
theorem contDiff_axisCentre {ζ : (Fin (l + 1) → ℝ) → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (axisCentre p ζ) :=
  (contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p).comp hζ

namespace IsBirthChart

variable {M M' : Set (Total 0 (k + (n + 1)) l)}
  {dom D : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
  {ζ T : (Fin (l + 1) → ℝ) → ℝ} (hζ : ContDiff ℝ ∞ ζ)
include h hζ

omit hζ in
/-- The horizontal part is smooth on the core about the centre. -/
theorem contDiffOn_horizontalPart :
    ContDiffOn ℝ ∞ (fun r ↦ horizontal k n (φ r)) (starCore dom (axisCentre p ζ)) :=
  (horizontal k n).contDiff.comp_contDiffOn (h.contDiffOn.mono starCore_subset)

/-- The core about the centre is open. -/
theorem isOpen_core : IsOpen (starCore dom (axisCentre p ζ)) :=
  isOpen_starCore h.isOpen (contDiff_axisCentre hζ).continuous

/-- **The rows are the coordinates moved along the axis.** -/
theorem contractPath_row {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)}
    (hq : (shrinkPoint (axisCentre p ζ) (T q.2) q, q.2) ∈ starCore dom (axisCentre p ζ))
    (i : Fin (n + 1)) (hi : i ≤ p) (hi' : (p : ℕ) + 1 ≤ n + i) :
    contractPath p φ F ζ T q ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ =
      q.1 i + contractShift sh ζ T (q.1 p, q.2) i := by
  have hr : k + n + i - ((p : ℕ) + 1) < k + n := by
    have := Fin.le_def.1 hi
    omega
  set r : Fin (k + n) := ⟨k + n + i - ((p : ℕ) + 1), hr⟩
  have hz := contDiff_axisCentre (p := p) hζ
  have hU := h.isOpen_core hζ
  have hf := (h.contDiffOn_horizontalPart (ζ := ζ))
  have hstar : ∀ x ∈ starCore dom (axisCentre p ζ), ∀ a ∈ Icc (0 : ℝ) 1,
      (shrinkPoint (axisCentre p ζ) a x, x.2) ∈ starCore dom (axisCentre p ζ) := fun _ hx _ ha ↦
    shrinkPoint_mem_starCore hx ha
  have hzp : axisCentre p ζ q.2 p = ζ q.2 := by simp [axisCentre]
  have h0 : (axisCentre p ζ q.2, q.2) ∈ starCore dom (axisCentre p ζ) := by
    simpa [shrinkPoint] using hstar _ hq 0 (left_mem_Icc.2 zero_le_one)
  have hrow : ∀ x ∈ starCore dom (axisCentre p ζ),
      horizontal k n (φ x) r = x.1 i + sh (x.1 p, x.2) i := fun x hx ↦
    h.row_eq x (starCore_subset hx) i hi hi'
  show Fin.snoc (α := fun _ ↦ ℝ) _ _ r.castSucc = _
  rw [Fin.snoc_castSucc, contractShift]
  rcases eq_or_ne (T q.2) 0 with ht | ht
  · rw [ht, contractAbout_zero hU hz hf h0, contractAbout_zero isOpen_univ hζ
      h.contDiff_shift.contDiffOn (mem_univ _)]
    have hd := hasFDerivAt_pi'.1
      ((hf.differentiableOn (by simp) _ h0).differentiableAt (hU.mem_nhds h0)).hasFDerivAt r
    have hl : HasFDerivAt (fun x : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦ (x.1 p, x.2))
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p).comp
          (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) (Fin (l + 1) → ℝ))).prod
            (ContinuousLinearMap.snd ℝ (Fin (n + 1) → ℝ) (Fin (l + 1) → ℝ)))
        (axisCentre p ζ q.2, q.2) :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p).comp
          (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) (Fin (l + 1) → ℝ))).prod
            (ContinuousLinearMap.snd ℝ (Fin (n + 1) → ℝ) (Fin (l + 1) → ℝ))).hasFDerivAt
    have hsh : HasFDerivAt sh (fderiv ℝ sh (ζ q.2, q.2))
        ((fun x : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦ (x.1 p, x.2))
          (axisCentre p ζ q.2, q.2)) := by
      simp only [hzp]
      exact ((h.contDiff_shift.differentiable (by simp)) _).hasFDerivAt
    let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i
    have hd' : HasFDerivAt (fun x : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
        x.1 i + sh (x.1 p, x.2) i) _ (axisCentre p ζ q.2, q.2) :=
      ((π.comp (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) (Fin (l + 1) → ℝ))).hasFDerivAt).add
        (π.hasFDerivAt.comp (axisCentre p ζ q.2, q.2) (hsh.comp (axisCentre p ζ q.2, q.2) hl))
    have e := DFunLike.congr_fun (hd.unique (hd'.congr_of_eventuallyEq
      (eventuallyEq_of_mem (hU.mem_nhds h0) hrow))) (q.1 - axisCentre p ζ q.2, 0)
    simp only [Pi.add_apply]
    rw [hrow _ h0]
    simp only [hzp]
    simp only [π, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_snd', Pi.sub_apply, hzp] at e
    rw [e]
    ring
  · rw [contractAbout_eq hU hz hstar hf ht hq,
      contractAbout_eq isOpen_univ hζ (fun _ _ _ _ ↦ mem_univ _) h.contDiff_shift.contDiffOn ht
        (mem_univ _)]
    rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hrow _ h0, hrow _ hq]
    simp only [shrinkPoint, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hzp]
    field_simp
    ring

/-- **At scale `1` only the height changes**, by the flattening. -/
theorem contractPath_one {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)}
    (hq : q ∈ starCore dom (axisCentre p ζ)) (hT : T q.2 = 1) :
    contractPath p φ F ζ T q = Fin.snoc (horizontal k n (φ q)) (axisQuadratic p F q) := by
  rw [contractPath, hT, contractHeight_one, contractAbout_one (h.isOpen_core hζ)
    (contDiff_axisCentre hζ) (fun _ hx _ ha ↦ shrinkPoint_mem_starCore hx ha)
    ((h.contDiffOn_horizontalPart (ζ := ζ))) hq]

/-- **At scale `0` the horizontal part is affine and the form across the axis is that at the
centre.** -/
theorem contractPath_zero {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)}
    (h0 : (axisCentre p ζ q.2, q.2) ∈ starCore dom (axisCentre p ζ)) (hT : T q.2 = 0) :
    contractPath p φ F ζ T q =
      Fin.snoc (horizontal k n (φ (axisCentre p ζ q.2, q.2)) +
          fderiv ℝ (fun r ↦ horizontal k n (φ r)) (axisCentre p ζ q.2, q.2)
            (q.1 - axisCentre p ζ q.2, 0))
        (F (Pi.single p (q.1 p), q.2) + axisForm p F (ζ q.2, q.2) q.1 q.1) := by
  rw [contractPath, hT, contractAbout_zero (h.isOpen_core hζ) (contDiff_axisCentre hζ)
    ((h.contDiffOn_horizontalPart (ζ := ζ))) h0, contractHeight]
  simp [shrinkPoint]

/-- **The contracted charts.** The horizontal part must be an injective immersion on the core
about the centre. -/
theorem contract (hT : ContDiff ℝ ∞ T) (hD : IsOpen D)
    (hDdom : ∀ q ∈ D,
      (shrinkPoint (axisCentre p ζ) (T q.2) q, q.2) ∈ starCore dom (axisCentre p ζ))
    (hinj : ∀ w, InjOn (fun x ↦ horizontal k n (φ (x, w)))
      {x | (x, w) ∈ starCore dom (axisCentre p ζ)})
    (himm : ∀ q ∈ starCore dom (axisCentre p ζ), Function.Injective
      (fderiv ℝ (fun x ↦ horizontal k n (φ (x, (q : _ × _).2))) q.1))
    (hM : ∀ (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l),
      ((0 : Fin 0 → ℝ), y, s) ∈ M' ↔ ∃ x, (x, s.1) ∈ D ∧ contractPath p φ F ζ T (x, s.1) = y) :
    IsBirthChart p M' D (contractPath p φ F ζ T) (fun q ↦ contractHeight p F ζ (T q.2) q)
      (contractShift sh ζ T) := by
  have hz := contDiff_axisCentre (p := p) hζ
  have hU := h.isOpen_core hζ
  have hf := (h.contDiffOn_horizontalPart (ζ := ζ))
  have hstar : ∀ x ∈ starCore dom (axisCentre p ζ), ∀ a ∈ Icc (0 : ℝ) 1,
      (shrinkPoint (axisCentre p ζ) a x, x.2) ∈ starCore dom (axisCentre p ζ) := fun _ hx _ ha ↦
    shrinkPoint_mem_starCore hx ha
  have hheight : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      contractHeight p F ζ (T q.2) q :=
    contDiff_contractHeight h.contDiff_height hζ (hT.comp contDiff_snd) contDiff_id
  exact
    { isOpen := hD
      contDiffOn := contDiffOn_pi.2 fun j ↦ by
        cases j using Fin.lastCases with
        | last => simpa [contractPath] using hheight.contDiffOn
        | cast j =>
          simpa [contractPath] using contDiffOn_pi.1 (contDiffOn_contractAbout hU hz hstar hf
            (hT.comp contDiff_snd).contDiffOn contDiffOn_id hDdom) j
      injective_fderiv := fun ⟨x, w⟩ hq ↦ by
        have hH := hasFDerivAt_contractAbout hU hz hstar hf (T w) (τ := x) (s := w) (hDdom _ hq)
        have hh : DifferentiableAt ℝ (fun y ↦ contractHeight p F ζ (T w) (y, w)) x :=
          ((hheight.comp (contDiff_id.prodMk (contDiff_const (c := w)))).differentiable
            (by simp)) x
        have hpath : DifferentiableAt ℝ (fun y ↦ contractPath p φ F ζ T (y, w)) x :=
          differentiableAt_pi.2 fun j ↦ by
            cases j using Fin.lastCases with
            | last => simpa [contractPath] using hh
            | cast j =>
              simpa [contractPath] using differentiableAt_pi.1 hH.differentiableAt j
        have hc := (horizontal k n).hasFDerivAt.comp x hpath.hasFDerivAt
        have e : (horizontal k n) ∘ (fun y ↦ contractPath p φ F ζ T (y, w)) =
            fun y ↦ contractAbout (fun r ↦ horizontal k n (φ r)) (axisCentre p ζ) (T w) (y, w) :=
          funext fun y ↦ funext fun j ↦ by simp [horizontal, contractPath]
        rw [e] at hc
        intro u u' he
        refine himm _ (hDdom _ hq) ?_
        rw [← hH.unique hc |>.symm]
        exact congrArg (horizontal k n) he
      injOn := fun ⟨x, w⟩ hq ⟨x', w'⟩ hq' he ↦ by
        obtain ⟨hφ, rfl : w = w'⟩ := Prod.mk.inj he
        have h0 : ((axisCentre p ζ) w, w) ∈ starCore dom (axisCentre p ζ) := by
          simpa [shrinkPoint] using hstar _ (hDdom _ hq) 0 (left_mem_Icc.2 zero_le_one)
        refine Prod.ext ?_ rfl
        refine injOn_contractAbout hU hz hstar hf (hinj w) (himm _ h0) (T w)
          (hDdom _ hq) (hDdom _ hq') ?_
        funext j
        simpa [contractPath] using congrFun hφ j.castSucc
      mem_iff := hM
      contDiff_height := hheight
      isAxisFunction := fun w ↦
        isAxisFunction_contractHeight h.contDiff_height (h.isAxisFunction w) (T w)
      contDiff_shift := contDiffOn_univ.1 (contDiffOn_contractAbout isOpen_univ hζ
        (fun _ _ _ _ ↦ mem_univ _) h.contDiff_shift.contDiffOn (hT.comp contDiff_snd).contDiffOn
        contDiffOn_id fun _ _ ↦ mem_univ _)
      shift_axis := fun x ↦ by
        rw [contractShift]
        rcases eq_or_ne (T x.2) 0 with ht | ht
        · rw [ht, contractAbout_zero isOpen_univ hζ h.contDiff_shift.contDiffOn (mem_univ _)]
          have hd := hasFDerivAt_pi'.1
            ((h.contDiff_shift.differentiable (by simp)) (ζ x.2, x.2)).hasFDerivAt p
          simp only [h.shift_axis] at hd
          have e := DFunLike.congr_fun (hd.unique (hasFDerivAt_const (0 : ℝ) _))
            (x.1 - ζ x.2, 0)
          simpa [h.shift_axis] using e
        · rw [contractAbout_eq isOpen_univ hζ (fun _ _ _ _ ↦ mem_univ _)
            h.contDiff_shift.contDiffOn ht (mem_univ _)]
          simp [h.shift_axis]
      last_eq := fun q _ ↦ Fin.snoc_last _ _
      row_eq := fun q hq i hi hi' ↦ h.contractPath_row hζ (hDdom q hq) i hi hi' }

end IsBirthChart

end TangleGeneral.Higher
