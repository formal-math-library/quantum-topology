import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.TQFT.Extended.Cylinder
import Canon.Other.Proofs.TQFT.Extended.Diffeomorphism
import Canon.Other.Proofs.TQFT.Extended.Transport
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Determinant

/-!
# Regular zero sets as signed submanifolds

The zero set of a smooth function on a finite-dimensional space whose differential does not vanish
there is a submanifold. A sign and a basis of the space orient it: a frame has that sign if the
frame followed by a vector along which the function increases is positive for the basis.

## Main definitions

* `Bord2.IsRegularFunction G`: `G` is smooth and regular on its zero set.
* `Bord2.zeroSet b hG a`: the signed zero set.

## Main results

* `Bord2.agreeOn_zeroSet`: functions with the same sign near a set give zero sets agreeing there.
* `Bord2.isSignedMap_zeroSet`: a diffeomorphism of positive determinant carrying the sign of one
  function to that of another is a signed map of the zero sets.
-/

open Set Filter Topology Module
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- A smooth function whose differential is nowhere zero on its zero set. -/
structure IsRegularFunction (G : E → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ G
  fderiv_ne_zero : ∀ p, G p = 0 → fderiv ℝ G p ≠ 0

variable {G H : E → ℝ} {p : E} {v : Fin d → E} {b : Basis (Fin (d + 1)) ℝ E}

/-- An alternating form of degree `d` on a family is multiplied by the determinant of a change of
the family. -/
theorem map_frameComb_eq_det_smul (f : E [⋀^Fin d]→ₗ[ℝ] ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → E) : f (frameComb A v) = A.det * f v := by
  set L : (Fin d → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ v
  have hL : ∀ i, L (A i) = frameComb A v i := fun i ↦ by
    simp [L, Fintype.linearCombination_apply, frameComb]
  have h := congrArg (fun g ↦ g (fun i ↦ A i))
    ((f.compLinearMap L).eq_smul_basis_det (Pi.basisFun ℝ (Fin d)))
  simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at h
  have hv : (fun i ↦ L (Pi.basisFun ℝ (Fin d) i)) = v := funext fun i ↦ by
    simp [L, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
  rw [hv, Pi.basisFun_det_apply] at h
  rw [show frameComb A v = fun i ↦ L (A i) from funext fun i ↦ (hL i).symm]
  rw [h]
  exact mul_comm _ _

/-- The oriented volume of a frame followed by a vector. -/
def normalDet (b : Basis (Fin (d + 1)) ℝ E) (n : E) (v : Fin d → E) : ℝ :=
  (-1) ^ d * b.det (Fin.cons n v)

theorem normalDet_frameComb (b : Basis (Fin (d + 1)) ℝ E) (n : E) (A : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → E) : normalDet b n (frameComb A v) = A.det * normalDet b n v := by
  have h : b.det (Fin.cons n (frameComb A v)) = A.det * b.det (Fin.cons n v) :=
    map_frameComb_eq_det_smul (b.det.curryLeft n) A v
  simp only [normalDet]
  linear_combination (-1 : ℝ) ^ d * h

theorem normalDet_add (b : Basis (Fin (d + 1)) ℝ E) (n n' : E) (v : Fin d → E) :
    normalDet b (n + n') v = normalDet b n v + normalDet b n' v := by
  simp only [normalDet, ← mul_add]
  congr 1
  exact b.det.toMultilinearMap.cons_add v n n'

theorem normalDet_smul (b : Basis (Fin (d + 1)) ℝ E) (c : ℝ) (n : E) (v : Fin d → E) :
    normalDet b (c • n) v = c * normalDet b n v := by
  simp only [normalDet]
  rw [show b.det (Fin.cons (c • n) v) = c • b.det (Fin.cons n v) from
    b.det.toMultilinearMap.cons_smul v c n]
  simp only [smul_eq_mul]
  ring

theorem normalDet_eq_zero_of_mem_span (b : Basis (Fin (d + 1)) ℝ E) {n : E}
    (hn : n ∈ Submodule.span ℝ (range v)) : normalDet b n v = 0 := by
  have : ¬ LinearIndependent ℝ (Fin.cons n v) := fun h ↦ (linearIndependent_finCons.1 h).2 hn
  simp [normalDet, AlternatingMap.map_linearDependent _ _ this]

theorem normalDet_ne_zero (b : Basis (Fin (d + 1)) ℝ E) {n : E} (hv : LinearIndependent ℝ v)
    (hn : n ∉ Submodule.span ℝ (range v)) : normalDet b n v ≠ 0 := by
  have hli := linearIndependent_finCons.2 ⟨hv, hn⟩
  have hu := b.isUnit_det (basisOfLinearIndependentOfCardEqFinrank hli
    (Module.finrank_eq_card_basis b).symm)
  rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hu
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hu.ne_zero

/-- A chart of a regular zero set at each of its points, whose domain has the dimension of the
kernel of the differential. -/
theorem exists_chart_zeroSet [FiniteDimensional ℝ E] (hd : finrank ℝ E = d + 1)
    (hG : IsRegularFunction G) (hp : G p = 0) :
    ∃ c : SubmanifoldChart d {q | G q = 0}, p ∈ c.source := by
  set L : E →ₗ[ℝ] ℝ := (fderiv ℝ G p).toLinearMap
  have hL : L ≠ 0 := fun h ↦ hG.fderiv_ne_zero p hp (ContinuousLinearMap.coe_inj.1 h)
  obtain ⟨n, hn⟩ : ∃ n, L n = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
      by_contra! h
      exact hL (LinearMap.ext h)
    exact ⟨(L w)⁻¹ • w, by simp [hw]⟩
  have hker : finrank ℝ (LinearMap.ker L) = d := by
    have := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 (fun r ↦ ⟨r • n, by simp [hn]⟩), finrank_top, finrank_self,
      hd] at this
    omega
  set e : LinearMap.ker L ≃ₗ[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.ofFinrankEq _ _ (by rw [hker, Module.finrank_fin_fun]))
  set P : E →ₗ[ℝ] (Fin d → ℝ) := e.toLinearMap ∘ₗ
    ((LinearMap.id : E →ₗ[ℝ] E) - L.smulRight n).codRestrict (LinearMap.ker L) fun w ↦ by simp [hn]
  set f : E → (Fin d → ℝ) × ℝ := fun q ↦ (LinearMap.toContinuousLinearMap P q, G q)
  have hf : ContDiff ℝ ∞ f := (LinearMap.toContinuousLinearMap P).contDiff.prodMk hG.contDiff
  have hfd : fderiv ℝ f p = (LinearMap.toContinuousLinearMap P).prod (fderiv ℝ G p) :=
    ((LinearMap.toContinuousLinearMap P).hasFDerivAt.prodMk
      (hG.contDiff.differentiable (by simp) p).hasFDerivAt).fderiv
  have hinj : Function.Injective (fderiv ℝ f p) := by
    rw [hfd, injective_iff_map_eq_zero]
    intro w hw
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hw
    have hLw : L w = 0 := hw.2
    have h1 : ((LinearMap.id : E →ₗ[ℝ] E) - L.smulRight n) w = 0 := by
      have := hw.1
      simp only [P, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, LinearEquiv.map_eq_zero_iff] at this
      exact congrArg Subtype.val this
    simpa [hLw] using h1
  have hbij : Function.Bijective (fderiv ℝ f p) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ f p).toLinearMap) (by simp [hd])).1 hinj⟩
  obtain ⟨ψ, hpψ, -, hψf, hψ, hψ'⟩ := exists_smoothChart isOpen_univ hf.contDiffOn (mem_univ p) hbij
  have hzero : ∀ q ∈ ψ.source, G q = (ψ q).2 := fun q hq ↦ by rw [hψf hq]
  have hdom : IsOpen {x : Fin d → ℝ | (x, (0 : ℝ)) ∈ ψ.target} :=
    ψ.open_target.preimage (continuous_id.prodMk continuous_const)
  have hval : ∀ x, (x, (0 : ℝ)) ∈ ψ.target → G (ψ.symm (x, 0)) = 0 ∧
      ψ.symm (x, 0) ∈ ψ.source ∧ (ψ (ψ.symm (x, 0))).1 = x := fun x hx ↦ by
    refine ⟨?_, ψ.map_target hx, by rw [ψ.right_inv hx]⟩
    rw [hzero _ (ψ.map_target hx), ψ.right_inv hx]
  refine ⟨{
    domain := {x | (x, (0 : ℝ)) ∈ ψ.target}
    source := ψ.source ∩ (fun q ↦ ((ψ q).1, (0 : ℝ))) ⁻¹' ψ.target
    param := fun x ↦ ψ.symm (x, 0)
    coord := fun q ↦ (ψ q).1
    isOpen_domain := hdom
    isOpen_source := (hψ.continuousOn.fst.prodMk continuousOn_const).isOpen_inter_preimage
      ψ.open_source ψ.open_target
    contDiffOn_param := hψ'.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx ↦ hx
    contDiffOn_coord := hψ.fst.mono inter_subset_left
    param_mem := fun x hx ↦ ⟨(hval x hx).1, (hval x hx).2.1, ?_⟩
    coord_mem := fun q hq ↦ hq.2
    coord_param := fun x hx ↦ (hval x hx).2.2
    param_coord := fun q hq ↦ ?_ }, hpψ, ?_⟩
  · show ((ψ (ψ.symm (x, 0))).1, (0 : ℝ)) ∈ ψ.target
    rwa [(hval x hx).2.2]
  · show ψ.symm ((ψ q).1, 0) = q
    rw [show (0 : ℝ) = (ψ q).2 by rw [← hzero q hq.2.1]; exact hq.1.symm, Prod.mk.eta,
      ψ.left_inv hq.2.1]
  · show ((ψ p).1, (0 : ℝ)) ∈ ψ.target
    rw [show (0 : ℝ) = (ψ p).2 by rw [← hzero p hpψ, hp], Prod.mk.eta]
    exact ψ.map_source hpψ

/-- The tangent vectors of a regular zero set are killed by the differential. -/
theorem fderiv_eq_zero_of_tangent (hG : IsRegularFunction G) (hp : G p = 0) {w : E}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ {q | G q = 0} p)) : fderiv ℝ G p w = 0 := by
  have h : HasFDerivWithinAt G (0 : E →L[ℝ] ℝ) {q | G q = 0} p :=
    (hasFDerivWithinAt_const (0 : ℝ) p _).congr (fun q hq ↦ hq) hp
  have h' := (hG.contDiff.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt
    (s := {q | G q = 0})
  induction hw using Submodule.span_induction with
  | mem x hx => simpa using h'.unique_on h hx
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- The differential kills the span of a tangent frame. -/
theorem fderiv_eq_zero_of_mem_span (hG : IsRegularFunction G)
    (hv : IsTangentFrame {q | G q = 0} p v) {w : E} (hw : w ∈ Submodule.span ℝ (range v)) :
    fderiv ℝ G p w = 0 :=
  fderiv_eq_zero_of_tangent hG hv.1
    (Submodule.span_le.2 (range_subset_iff.2 hv.2.2) hw)

/-- The kernel of the differential is spanned by any tangent frame. -/
theorem mem_span_of_fderiv_eq_zero (b : Basis (Fin (d + 1)) ℝ E) (hG : IsRegularFunction G)
    (hv : IsTangentFrame {q | G q = 0} p v) {w : E} (hw : fderiv ℝ G p w = 0) :
    w ∈ Submodule.span ℝ (range v) := by
  have := Module.Finite.of_basis b
  by_contra h
  have hli := linearIndependent_finCons.2 ⟨hv.2.1, h⟩
  have hcard : Fintype.card (Fin (d + 1)) = finrank ℝ E :=
    (Module.finrank_eq_card_basis b).symm
  have hspan := hli.span_eq_top_of_card_eq_finrank hcard
  refine hG.fderiv_ne_zero p hv.1 (ContinuousLinearMap.ext fun x ↦ ?_)
  have hx : x ∈ Submodule.span ℝ (range (Fin.cons w v : Fin (d + 1) → E)) := hspan ▸ trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hw
    · simpa using fderiv_eq_zero_of_tangent hG hv.1 (hv.2.2 j)
  | zero => simp
  | add y z _ _ hy hz => simp_all
  | smul c y _ hy => simp_all

/-- Vectors on which the differential is positive give the volumes of one sign. -/
theorem normalDet_mul_pos (hG : IsRegularFunction G) (hv : IsTangentFrame {q | G q = 0} p v)
    {n n' : E} (hn : 0 < fderiv ℝ G p n) (hn' : 0 < fderiv ℝ G p n') :
    0 < normalDet b n v * normalDet b n' v := by
  set r := fderiv ℝ G p n' / fderiv ℝ G p n with hr
  have hr0 : 0 < r := div_pos hn' hn
  have hk : fderiv ℝ G p (n' - r • n) = 0 := by
    simp [hr, div_mul_cancel₀ _ hn.ne']
  have hsplit : normalDet b n' v = r * normalDet b n v := by
    conv_lhs => rw [← sub_add_cancel n' (r • n), normalDet_add,
      normalDet_eq_zero_of_mem_span b (mem_span_of_fderiv_eq_zero b hG hv hk), zero_add,
      normalDet_smul]
  have hne : normalDet b n v ≠ 0 := by
    exact normalDet_ne_zero b hv.2.1 fun hmem ↦ hn.ne' (fderiv_eq_zero_of_mem_span hG hv hmem)
  rw [hsplit, mul_left_comm, ← sq]
  positivity

theorem exists_fderiv_pos (hG : IsRegularFunction G) (hp : G p = 0) :
    ∃ n, 0 < fderiv ℝ G p n := by
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ G p w ≠ 0 := by
    by_contra! h
    exact hG.fderiv_ne_zero p hp (ContinuousLinearMap.ext h)
  exact ⟨fderiv ℝ G p w • w, by simpa using mul_self_pos.2 hw⟩

variable {ε : Type*} [InvolutiveNeg ε] [FiniteDimensional ℝ E]

/-- The zero set of a regular function, signed: a frame has the sign `a` if the frame followed
by a vector along which the function increases is positive for `b`. -/
def zeroSet (b : Basis (Fin (d + 1)) ℝ E) (hG : IsRegularFunction G) (a : ε) :
    SignedSubmanifold ε d E where
  carrier := {q | G q = 0}
  HasSign q w c := IsTangentFrame {x | G x = 0} q w ∧ ∃ n, 0 < fderiv ℝ G q n ∧
    (0 < normalDet b n w ∧ c = a ∨ normalDet b n w < 0 ∧ c = -a)
  isSubmanifold q hq :=
    exists_chart_zeroSet (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]) hG hq
  isTangentFrame h := h.1
  existsUnique_hasSign {q w} hw := by
    obtain ⟨n, hn⟩ := exists_fderiv_pos hG hw.1
    rcases (mul_pos_iff.1 (normalDet_mul_pos (b := b) hG hw hn hn)) with ⟨h, -⟩ | ⟨h, -⟩
    · refine ⟨a, ⟨hw, n, hn, Or.inl ⟨h, rfl⟩⟩, ?_⟩
      rintro c ⟨-, n', hn', ⟨-, rfl⟩ | ⟨h', -⟩⟩
      · rfl
      · nlinarith [normalDet_mul_pos (b := b) hG hw hn hn']
    · refine ⟨-a, ⟨hw, n, hn, Or.inr ⟨h, rfl⟩⟩, ?_⟩
      rintro c ⟨-, n', hn', ⟨h', -⟩ | ⟨-, rfl⟩⟩
      · nlinarith [normalDet_mul_pos (b := b) hG hw hn hn']
      · rfl
  hasSign_of_det_pos {q w c A} := by
    rintro ⟨hw, n, hn, h⟩ hA
    refine ⟨⟨hw.1, linearIndependent_frameComb hw.2.1 hA.ne',
      fun i ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hw.2.2 j)⟩, n, hn, ?_⟩
    rw [normalDet_frameComb]
    exact h.imp (fun h ↦ ⟨mul_pos hA h.1, h.2⟩) fun h ↦ ⟨mul_neg_of_pos_of_neg hA h.1, h.2⟩
  hasSign_of_det_neg {q w c A} := by
    rintro ⟨hw, n, hn, h⟩ hA
    refine ⟨⟨hw.1, linearIndependent_frameComb hw.2.1 hA.ne,
      fun i ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hw.2.2 j)⟩, n, hn, ?_⟩
    rw [normalDet_frameComb]
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact Or.inr ⟨mul_neg_of_neg_of_pos hA h, rfl⟩
    · exact Or.inl ⟨mul_pos_of_neg_of_neg hA h, neg_neg a⟩
  eventually_hasSign {q w c} := by
    rintro ⟨hw, n, hn, h⟩
    rw [eventually_nhdsWithin_iff]
    have h1 : ∀ᶠ x : E × (Fin d → E) in 𝓝 (q, w), 0 < fderiv ℝ G x.1 n :=
      ((((hG.contDiff.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
        continuous_const).tendsto _).eventually (eventually_gt_nhds hn)
    have h2 : Continuous fun x : E × (Fin d → E) ↦ normalDet b n x.2 := by
      unfold normalDet
      refine continuous_const.mul (Continuous.comp
        (g := fun u : Fin (d + 1) → E ↦ b.det u) ?_ ?_)
      · simp only [Basis.det_apply]
        refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
        exact ((b.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)
      · exact continuous_const.finCons continuous_snd
    rcases h with ⟨h, hc⟩ | ⟨h, hc⟩
    · filter_upwards [h1, (h2.tendsto _).eventually (eventually_gt_nhds h)] with x hx1 hx2 hx
      exact ⟨hx, n, hx1, Or.inl ⟨hx2, hc⟩⟩
    · filter_upwards [h1, (h2.tendsto _).eventually (eventually_lt_nhds h)] with x hx1 hx2 hx
      exact ⟨hx, n, hx1, Or.inr ⟨hx2, hc⟩⟩

omit [FiniteDimensional ℝ E] in
/-- A function with the sign of a regular one near a zero has differential non-negative where
that one's is positive. -/
theorem fderiv_nonneg_of_sign (hH : Differentiable ℝ H) (hG : IsRegularFunction G) (hp : G p = 0)
    (h : ∀ᶠ q in 𝓝 p, SignType.sign (H q) = SignType.sign (G q)) {n : E}
    (hn : 0 < fderiv ℝ G p n) : 0 ≤ fderiv ℝ H p n := by
  set γ : ℝ → E := fun r ↦ p + r • n
  have hγ : HasDerivAt γ n 0 := by
    simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const n |>.const_add p
  have hγ0 : γ 0 = p := by simp [γ]
  have hHp : H p = 0 := by simpa [hp] using h.self_of_nhds
  have hdG : HasDerivAt (fun r ↦ G (γ r)) (fderiv ℝ G p n) 0 := by
    exact HasFDerivAt.comp_hasDerivAt (l := G) 0
      (by rw [hγ0]; exact (hG.contDiff.differentiable (by simp) p).hasFDerivAt) hγ
  have hdH : HasDerivAt (fun r ↦ H (γ r)) (fderiv ℝ H p n) 0 := by
    exact HasFDerivAt.comp_hasDerivAt (l := H) 0 (by rw [hγ0]; exact (hH p).hasFDerivAt) hγ
  have hslope := hdG.tendsto_slope.eventually (eventually_gt_nhds hn)
  have hev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), SignType.sign (H (γ r)) = SignType.sign (G (γ r)) :=
    (hγ.continuousAt.eventually (show ∀ᶠ q in 𝓝 (γ 0),
      SignType.sign (H q) = SignType.sign (G q) by rwa [hγ0])).filter_mono nhdsWithin_le_nhds
  refine ge_of_tendsto hdH.tendsto_slope ?_
  filter_upwards [hslope, hev, self_mem_nhdsWithin] with r hr hs hr0
  simp only [slope_def_field, sub_zero, hγ0, hp, hHp] at hr ⊢
  rcases lt_or_gt_of_ne (mem_compl_singleton_iff.1 hr0) with hneg | hpos
  · have hG0 : G (γ r) < 0 := by
      by_contra! hge
      exact (div_nonpos_of_nonneg_of_nonpos hge hneg.le).not_gt hr
    rw [sign_neg hG0] at hs
    exact div_nonneg_of_nonpos (sign_eq_neg_one_iff.1 hs).le hneg.le
  · have hG0 : 0 < G (γ r) := (div_pos_iff_of_pos_right hpos).1 hr
    rw [sign_pos hG0] at hs
    exact div_nonneg (sign_eq_one_iff.1 hs).le hpos.le

omit [FiniteDimensional ℝ E] in
/-- A function with the sign of a regular one near a zero has positive differential where that
one's is positive, if it is regular too. -/
theorem fderiv_pos_of_sign (hH : IsRegularFunction H) (hG : IsRegularFunction G) (hp : G p = 0)
    (h : ∀ᶠ q in 𝓝 p, SignType.sign (H q) = SignType.sign (G q)) {n : E}
    (hn : 0 < fderiv ℝ G p n) : 0 < fderiv ℝ H p n := by
  have hd := hH.contDiff.differentiable (by simp)
  refine lt_of_le_of_ne (fderiv_nonneg_of_sign hd hG hp h hn) fun h0 ↦ ?_
  have hHp : H p = 0 := by simpa [hp] using h.self_of_nhds
  obtain ⟨w, hw⟩ := exists_fderiv_pos hH hHp
  set r := fderiv ℝ G p n / (2 * (|fderiv ℝ G p w| + 1))
  have hr : 0 < r := div_pos hn (by positivity)
  have hpos : 0 < fderiv ℝ G p (n - r • w) := by
    simp only [map_sub, map_smul, smul_eq_mul, sub_pos]
    calc r * fderiv ℝ G p w ≤ r * (|fderiv ℝ G p w| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self (fderiv ℝ G p w)]) hr.le
      _ = fderiv ℝ G p n / 2 := by simp only [r]; field_simp
      _ < _ := half_lt_self hn
  have := fderiv_nonneg_of_sign hd hG hp h hpos
  simp only [map_sub, map_smul, smul_eq_mul, ← h0, zero_sub, neg_nonneg] at this
  exact (mul_pos hr hw).not_ge this

/-- Regular functions with the same sign near each point of a set give zero sets that agree
there. -/
theorem agreeOn_zeroSet (hG : IsRegularFunction G) (hH : IsRegularFunction H) (a : ε) {U : Set E}
    (hU : IsOpen U) (h : ∀ q ∈ U, SignType.sign (G q) = SignType.sign (H q)) :
    SignedSubmanifold.AgreeOn U (zeroSet b hG a) (zeroSet b hH a) := by
  have hmem : ∀ q ∈ U, (G q = 0 ↔ H q = 0) := fun q hq ↦ by
    rw [← sign_eq_zero_iff, h q hq, sign_eq_zero_iff]
  intro q hq
  have hev : ∀ᶠ x in 𝓝 q, x ∈ {x | G x = 0} ↔ x ∈ {x | H x = 0} :=
    mem_of_superset (hU.mem_nhds hq) hmem
  have hsg : ∀ᶠ x in 𝓝 q, SignType.sign (H x) = SignType.sign (G x) :=
    mem_of_superset (hU.mem_nhds hq) fun x hx ↦ (h x hx).symm
  refine ⟨hmem q hq, fun w c ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hw, n, hn, hc⟩
    exact ⟨(isTangentFrame_congr hev).1 hw, n, fderiv_pos_of_sign hH hG hw.1 hsg hn, hc⟩
  · rintro ⟨hw, n, hn, hc⟩
    exact ⟨(isTangentFrame_congr hev).2 hw, n,
      fderiv_pos_of_sign hG hH hw.1 (hsg.mono fun _ hx ↦ hx.symm) hn, hc⟩

/-- A diffeomorphism which carries the sign of a multiple of one regular function to that of
another, the factor having the sign of its determinant, is a signed map between their zero
sets. -/
theorem isSignedMap_zeroSet_of_factor (hG : IsRegularFunction G) (hH : IsRegularFunction H) (a : ε)
    {k : ℝ} (θ : E ≃ₜ E) (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ.symm)
    (hdet : ∀ q, G q = 0 → 0 < k * LinearMap.det (fderiv ℝ θ q).toLinearMap)
    (h : ∀ q, SignType.sign (H (θ q)) = SignType.sign (k * G q)) (hk : k ≠ 0) :
    SignedSubmanifold.IsSignedMap θ (zeroSet b hG a) (zeroSet b hH a) := by
  have hHG : IsRegularFunction (H ∘ θ) := by
    refine ⟨hH.contDiff.comp hθ, fun q hq h0 ↦ hH.fderiv_ne_zero (θ q) hq
      (ContinuousLinearMap.ext fun w ↦ ?_)⟩
    have hid : fderiv ℝ θ q (fderiv ℝ θ.symm (θ q) w) = w := by
      have h1 := (hθ.differentiable (by simp) (θ.symm (θ q))).hasFDerivAt.comp (θ q)
        (hθ'.differentiable (by simp) (θ q)).hasFDerivAt
      rw [θ.symm_apply_apply] at h1
      have h2 : HasFDerivAt (θ ∘ θ.symm) (ContinuousLinearMap.id ℝ E) (θ q) := by
        simpa [Homeomorph.self_comp_symm] using hasFDerivAt_id (θ q)
      exact DFunLike.congr_fun (h1.unique h2) w
    rw [fderiv_comp q (hH.contDiff.differentiable (by simp) _)
      (hθ.differentiable (by simp) q)] at h0
    simpa [hid] using DFunLike.congr_fun h0 (fderiv ℝ θ.symm (θ q) w)
  refine ⟨fun q (hq : G q = 0) ↦ show H (θ q) = 0 by simpa [hq] using h q, hθ.contDiffOn, ?_⟩
  rintro q w c ⟨hw, n, hn, hc⟩
  have hq : G q = 0 := hw.1
  have hHq : H (θ q) = 0 := by simpa [hq] using h q
  have himg : θ '' {x | G x = 0} = {x | H x = 0} := by
    ext x
    rw [← θ.apply_symm_apply x, θ.injective.mem_set_image]
    show G (θ.symm x) = 0 ↔ H (θ (θ.symm x)) = 0
    rw [← mul_eq_zero_iff_left hk, ← sign_eq_zero_iff, ← h, sign_eq_zero_iff]
  set R : SignedSubmanifold.Retractable E E := SignedSubmanifold.Retractable.ofHomeomorph θ hθ hθ'
  have hpush : fderivWithin ℝ θ {x | G x = 0} q ∘ w = fderiv ℝ θ q ∘ w :=
    funext fun i ↦ HasFDerivWithinAt.fderivWithin_apply
      (hθ.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt (hw.2.2 i)
  have hback : fderiv ℝ θ.symm (θ q) ∘ (fderiv ℝ θ q ∘ w) = w :=
    funext fun i ↦ R.fderiv_inv_fderiv (x := q) trivial (w i)
  have hframe : IsTangentFrame {x | H x = 0} (θ q) (fderiv ℝ θ q ∘ w) := by
    have := R.isTangentFrame_iff (S := {x | G x = 0}) (subset_univ _) hw.1
      (w := fderiv ℝ θ q ∘ w)
    rw [show R.toFun = θ from rfl, himg] at this
    refine this.2 ⟨?_, ?_⟩ <;> rw [show R.invFun = θ.symm from rfl, hback]
    exact hw
  show (zeroSet b hH a).HasSign (θ q) (fderivWithin ℝ θ {x | G x = 0} q ∘ w) c
  rw [hpush]
  have hnd : normalDet b (fderiv ℝ θ q n) (fderiv ℝ θ q ∘ w) =
      LinearMap.det (fderiv ℝ θ q).toLinearMap * normalDet b n w := by
    have hcomp : (fderiv ℝ θ q).toLinearMap ∘ (Fin.cons n w : Fin (d + 1) → E) =
        Fin.cons (fderiv ℝ θ q n) (fderiv ℝ θ q ∘ w) := by
      funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    have := b.det_comp (fderiv ℝ θ q).toLinearMap (Fin.cons n w)
    rw [hcomp] at this
    simp only [normalDet, this]
    ring
  have hkG : IsRegularFunction fun x ↦ k * G x :=
    ⟨contDiff_const.mul hG.contDiff, fun x hx h0 ↦ hG.fderiv_ne_zero x
      ((mul_eq_zero.1 hx).resolve_left hk) (by
        rw [fderiv_const_mul (hG.contDiff.differentiable (by simp) x)] at h0
        exact (smul_eq_zero.1 h0).resolve_left hk)⟩
  have hkn : 0 < fderiv ℝ (fun x ↦ k * G x) q (k • n) := by
    rw [fderiv_const_mul (hG.contDiff.differentiable (by simp) q)]
    simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul]
    rw [← mul_assoc]
    exact mul_pos (mul_self_pos.2 hk) hn
  refine ⟨hframe, fderiv ℝ θ q (k • n), ?_, ?_⟩
  · have := fderiv_pos_of_sign hHG hkG (p := q) (by rw [hq, mul_zero]) (Eventually.of_forall h) hkn
    rwa [fderiv_comp q (hH.contDiff.differentiable (by simp) _)
      (hθ.differentiable (by simp) q)] at this
  · rw [map_smul, normalDet_smul, hnd, ← mul_assoc]
    exact hc.imp (fun h' ↦ ⟨mul_pos (hdet q hw.1) h'.1, h'.2⟩)
      fun h' ↦ ⟨mul_neg_of_pos_of_neg (hdet q hw.1) h'.1, h'.2⟩

/-- A diffeomorphism of positive determinant which carries the sign of one regular function to
that of another is a signed map between their zero sets. -/
theorem isSignedMap_zeroSet (hG : IsRegularFunction G) (hH : IsRegularFunction H) (a : ε)
    (θ : E ≃ₜ E) (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ.symm)
    (hdet : ∀ q, G q = 0 → 0 < LinearMap.det (fderiv ℝ θ q).toLinearMap)
    (h : ∀ q, SignType.sign (H (θ q)) = SignType.sign (G q)) :
    SignedSubmanifold.IsSignedMap θ (zeroSet b hG a) (zeroSet b hH a) :=
  isSignedMap_zeroSet_of_factor hG hH a θ hθ hθ' (k := 1)
    (fun q hq ↦ by rw [one_mul]; exact hdet q hq) (fun q ↦ by rw [one_mul]; exact h q) one_ne_zero

end Canon.Bord2
