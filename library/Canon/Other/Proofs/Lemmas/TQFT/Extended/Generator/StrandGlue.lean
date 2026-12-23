import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Conj
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Cubic
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Glue
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.SheetCells
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SquareCalculus

/-!
# A band beside a strand as a cubic

Two points of opposite signs beside a third are moved onto the zeros of `-y ^ 3 + y` by translations
and, for the reflected position, a reflection. The same map of positions carries the union of a
band with a strand to a cubic, in every dimension, so a cell of a band beside a strand is conjugate,
past the arcs over this bijection, to the cell of a cubic.

## Main definitions

* `Bord2.triplePoints a`: the three points on the line.
* `Bord2.strandEquiv a hρ`: the bijection onto them, `ρ` being `1` or `-1`.

## Main results

* `Bord2.isConj_strand`.
-/

open Set Filter Topology Module CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

open SignedSubmanifold SymmetricMonoidalBicategoryData

universe u

/-- A translation followed by a change of scale of the line. -/
def lineMove (k : ℝ) (hk : k ≠ 0) (d : ℝ) : ℝ ≃ₜ ℝ :=
  (Homeomorph.addRight d).trans (Homeomorph.mulLeft₀ k hk)

theorem lineMove_apply (k : ℝ) (hk : k ≠ 0) (d y : ℝ) : lineMove k hk d y = k * (y + d) := rfl

theorem contDiff_lineMove (k : ℝ) (hk : k ≠ 0) (d : ℝ) :
    ContDiff ℝ ∞ (lineMove k hk d) ∧ ContDiff ℝ ∞ (lineMove k hk d).symm :=
  ⟨contDiff_const.mul (contDiff_id.add contDiff_const),
    (contDiff_const.mul contDiff_id).add contDiff_const⟩

theorem det_fderiv_lineMove (k : ℝ) (hk : k ≠ 0) (d y : ℝ) :
    LinearMap.det (fderiv ℝ (lineMove k hk d) y).toLinearMap = k := by
  have h : HasFDerivAt (lineMove k hk d) (k • ContinuousLinearMap.id ℝ ℝ) y :=
    (((hasFDerivAt_id y).add_const d).const_mul k)
  rw [h.fderiv, ContinuousLinearMap.toLinearMap_smul]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_refl_prodCongr (θ : E ≃ₜ E) (h : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ ((Homeomorph.refl ℝ).prodCongr θ) :=
  contDiff_fst.prodMk (h.comp contDiff_snd)

theorem det_fderiv_refl_prodCongr [FiniteDimensional ℝ E] (θ : E ≃ₜ E) (h : ContDiff ℝ ∞ θ)
    (x : ℝ × E) : LinearMap.det (fderiv ℝ ((Homeomorph.refl ℝ).prodCongr θ) x).toLinearMap =
      LinearMap.det (fderiv ℝ θ x.2).toLinearMap := by
  have hd : HasFDerivAt ((Homeomorph.refl ℝ).prodCongr θ)
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ θ x.2)) x :=
    (hasFDerivAt_id x.1).prodMap x (h.differentiable (by simp) x.2).hasFDerivAt
  rw [hd.fderiv]
  exact (LinearMap.det_prodMap _ _).trans (by simp)

/-- A multiple of a regular function moved by a diffeomorphism is regular. -/
theorem IsRegularFunction.comp_homeomorph {G : E → ℝ} (hG : IsRegularFunction G) (θ : E ≃ₜ E)
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ.symm) {k : ℝ} (hk : k ≠ 0) :
    IsRegularFunction fun x ↦ k * G (θ x) := by
  refine ⟨contDiff_const.mul (hG.contDiff.comp hθ), fun q hq h0 ↦ ?_⟩
  refine hG.fderiv_ne_zero (θ q) ((mul_eq_zero.1 hq).resolve_left hk) ?_
  have hd := ((hG.contDiff.differentiable (by simp) (θ q)).hasFDerivAt.comp q
    (hθ.differentiable (by simp) q).hasFDerivAt).const_mul k
  have h := hd.fderiv.symm.trans h0
  have h' := (smul_eq_zero.1 h).resolve_left hk
  have hinv : (fderiv ℝ θ q).comp (fderiv ℝ θ.symm (θ q)) = ContinuousLinearMap.id ℝ E := by
    have h1 := (hθ.differentiable (by simp) (θ.symm (θ q))).hasFDerivAt.comp (θ q)
      (hθ'.differentiable (by simp) (θ q)).hasFDerivAt
    rw [θ.symm_apply_apply] at h1
    exact h1.unique (by simpa [Homeomorph.self_comp_symm] using hasFDerivAt_id (θ q))
  rw [← ContinuousLinearMap.comp_id (fderiv ℝ G (θ q)), ← hinv, ← ContinuousLinearMap.comp_assoc,
    h', ContinuousLinearMap.zero_comp]

/-- Signs of a band and of a line beside it against those of their cubic. -/
theorem strand_sign {ρ g : ℝ} (hρ : ρ = 1 ∨ ρ = -1) (hg : g ≤ 1) (y : ℝ) :
    (ρ * y < 1 / 2 → SignType.sign (-y ^ 3 + (3 + g) / 4 * y + ρ * ((1 - g) / 4)) =
      SignType.sign (ρ * ((2 * (ρ * y + 1) - 1) ^ 2 - g))) ∧
    (1 / 2 < ρ * y → SignType.sign (-y ^ 3 + (3 + g) / 4 * y + ρ * ((1 - g) / 4)) =
      SignType.sign (ρ - y)) ∧
    ((2 * (ρ * y + 1) - 1) ^ 2 - g = 0 → ρ * y < 1 / 2) ∧
    (-y ^ 3 + (3 + g) / 4 * y + ρ * ((1 - g) / 4) = 0 → ρ * y ≠ 1 / 2) := by
  have hpos : ∀ {r z : ℝ}, 0 < r → SignType.sign (r * z) = SignType.sign z := fun hr ↦ by
    rw [sign_mul, sign_pos hr, one_mul]
  set w := (2 * (ρ * y + 1) - 1) ^ 2 - g
  have hρ2 : ρ * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
  have e : -y ^ 3 + (3 + g) / 4 * y + ρ * ((1 - g) / 4) = (1 - ρ * y) / 4 * (ρ * w) := by
    simp only [w]
    rcases hρ with rfl | rfl <;> ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h0 h ↦ ?_⟩
  · rw [e, hpos (by linarith)]
  · have hw : 0 < w := by simp only [w]; nlinarith
    rw [e, show (1 - ρ * y) / 4 * (ρ * w) = w / 4 * (ρ - ρ * ρ * y) by ring, hρ2, one_mul,
      hpos (by linarith)]
  · by_contra! h'
    nlinarith
  · rw [e, h] at h0
    have : ρ * w = 0 := by linarith
    have hw : w = 0 := (mul_eq_zero.1 this).resolve_left (by rcases hρ with rfl | rfl <;> norm_num)
    simp only [w, h] at hw
    linarith

variable [FiniteDimensional ℝ E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
  {b : Basis (Fin (d + 1)) ℝ E} {ε : Type u} [InvolutiveNeg ε] {ρ : ℝ}

theorem ne_zero_of_sign (hρ : ρ = 1 ∨ ρ = -1) : ρ ≠ 0 := by
  rcases hρ with rfl | rfl <;> norm_num

/-- The map of a space carried by a map of coordinates on it. -/
abbrev pushMap (G : Retractable E V) (θ : E → E) : V → V := G.toFun ∘ θ ∘ G.invFun

/-- A band with a strand beside it is diffeomorphic to a cubic, by moving each in position. -/
theorem strand_spec (a : ε) (G : Retractable E V) (hG : G.source = univ) (hGi : Continuous G.invFun)
    (T : Tagging V V) {w g : E → ℝ} (hw : Continuous w) (hρ : ρ = 1 ∨ ρ = -1)
    {F₁ F₂ F : E → ℝ} (hF₁ : IsRegularFunction F₁) (hF₂ : IsRegularFunction F₂)
    (hF : IsRegularFunction F) (e₁ : ∀ x, F₁ x = (2 * w x - 1) ^ 2 - g x)
    (e₂ : ∀ x, F₂ x = -w x)
    (e : ∀ x, F x = -w x ^ 3 + (3 + g x) / 4 * w x + ρ * ((1 - g x) / 4)) (hg : ∀ x, g x ≤ 1)
    (θ₁ θ₂ : E ≃ₜ E) (h₁ : ContDiff ℝ ∞ θ₁ ∧ ContDiff ℝ ∞ θ₁.symm)
    (h₂ : ContDiff ℝ ∞ θ₂ ∧ ContDiff ℝ ∞ θ₂.symm)
    (d₁ : ∀ x, LinearMap.det (fderiv ℝ θ₁ x).toLinearMap = ρ)
    (d₁' : ∀ x, LinearMap.det (fderiv ℝ θ₁.symm x).toLinearMap = ρ)
    (d₂ : ∀ x, 0 < LinearMap.det (fderiv ℝ θ₂ x).toLinearMap)
    (d₂' : ∀ x, 0 < LinearMap.det (fderiv ℝ θ₂.symm x).toLinearMap)
    (w₁ : ∀ x, w (θ₁ x) = ρ * (w x - 1)) (g₁ : ∀ x, g (θ₁ x) = g x)
    (w₂ : ∀ x, w (θ₂ x) = w x + ρ) :
    IsSignedMap (T.desc (pushMap G θ₁) (pushMap G θ₂))
        (T.union ((zeroSet b hF₁ (-a)).map G (hG.symm ▸ subset_univ _))
          ((zeroSet b hF₂ (-a)).map G (hG.symm ▸ subset_univ _)))
        ((zeroSet b hF (-a)).map G (hG.symm ▸ subset_univ _)) ∧
      IsSignedMap (T.mergeMap (G.invFun ⁻¹' {x | ρ * w x < 1 / 2}) (pushMap G θ₁.symm)
          (pushMap G θ₂.symm))
        ((zeroSet b hF (-a)).map G (hG.symm ▸ subset_univ _))
        (T.union ((zeroSet b hF₁ (-a)).map G (hG.symm ▸ subset_univ _))
          ((zeroSet b hF₂ (-a)).map G (hG.symm ▸ subset_univ _))) ∧
      LeftInvOn (T.mergeMap (G.invFun ⁻¹' {x | ρ * w x < 1 / 2}) (pushMap G θ₁.symm)
          (pushMap G θ₂.symm)) (T.desc (pushMap G θ₁) (pushMap G θ₂))
        (T.union ((zeroSet b hF₁ (-a)).map G (hG.symm ▸ subset_univ _))
          ((zeroSet b hF₂ (-a)).map G (hG.symm ▸ subset_univ _))).carrier ∧
      LeftInvOn (T.desc (pushMap G θ₁) (pushMap G θ₂))
        (T.mergeMap (G.invFun ⁻¹' {x | ρ * w x < 1 / 2}) (pushMap G θ₁.symm)
          (pushMap G θ₂.symm))
        ((zeroSet b hF (-a)).map G (hG.symm ▸ subset_univ _)).carrier := by
  have hρ0 := ne_zero_of_sign hρ
  have hρ2 : ρ * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
  have hH₁ := hF₁.comp_homeomorph θ₁.symm h₁.2 (by simpa using h₁.1) hρ0
  have hH₂ := hF₂.comp_homeomorph θ₂.symm h₂.2 (by simpa using h₂.1) (one_ne_zero (α := ℝ))
  have v₁ : ∀ x, w (θ₁.symm x) = ρ * w x + 1 := fun x ↦ by
    have := w₁ (θ₁.symm x)
    rw [θ₁.apply_symm_apply] at this
    rw [this, ← mul_assoc, hρ2, one_mul, sub_add_cancel]
  have u₁ : ∀ x, g (θ₁.symm x) = g x := fun x ↦ by rw [← g₁, θ₁.apply_symm_apply]
  have v₂ : ∀ x, w (θ₂.symm x) = w x - ρ := fun x ↦ by
    have := w₂ (θ₂.symm x)
    rw [θ₂.apply_symm_apply] at this
    linarith
  have hc : Continuous fun x ↦ ρ * w x := continuous_const.mul hw
  have hmap : ∀ {F₀ : E → ℝ} (h₀ : IsRegularFunction F₀),
      (zeroSet b h₀ (-a)).carrier ⊆ G.source := fun _ ↦ hG.symm ▸ subset_univ _
  have hmem : ∀ {F₀ : E → ℝ} (h₀ : IsRegularFunction F₀) {q : V},
      q ∈ ((zeroSet b h₀ (-a)).map G (hmap h₀)).carrier → F₀ (G.invFun q) = 0 :=
    fun h₀ q hq ↦ ((G.mem_map_iff (hmap h₀)).1 hq).2
  refine T.desc_spec (U₁ := G.invFun ⁻¹' {x | ρ * w x < 1 / 2})
    (U₂ := G.invFun ⁻¹' {x | 1 / 2 < ρ * w x}) (N₁ := (zeroSet b hH₁ (-a)).map G (hmap hH₁))
    (N₂ := (zeroSet b hH₂ (-a)).map G (hmap hH₂))
    ((isOpen_lt hc continuous_const).preimage hGi) ((isOpen_lt continuous_const hc).preimage hGi)
    (disjoint_left.2 fun q h h' ↦ lt_asymm (show ρ * w (G.invFun q) < 1 / 2 from h)
      (show 1 / 2 < ρ * w (G.invFun q) from h')) (fun q hq ↦ ?_)
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h0 := (mul_eq_zero.1 (hmem hH₁ hq)).resolve_left hρ0
    rw [e₁, v₁, u₁] at h0
    exact (strand_sign hρ (hg _) _).2.2.1 h0
  · have h0 := hmem hH₂ hq
    rw [one_mul, e₂, v₂] at h0
    show 1 / 2 < ρ * w (G.invFun q)
    rw [show w (G.invFun q) = ρ by linarith, hρ2]
    norm_num
  · have h0 := hmem hF hq
    rw [e] at h0
    exact ((strand_sign hρ (hg _) _).2.2.2 h0).lt_or_gt
  · exact G.agreeOn_map (hmap hF) (hmap hH₁) (agreeOn_zeroSet hF hH₁ (-a)
      (isOpen_lt hc continuous_const) fun x hx ↦ by
        rw [e, e₁, v₁, u₁]
        exact (strand_sign hρ (hg x) _).1 hx)
  · exact G.agreeOn_map (hmap hF) (hmap hH₂) (agreeOn_zeroSet hF hH₂ (-a)
      (isOpen_lt continuous_const hc) fun x hx ↦ by
        rw [e, one_mul, e₂, v₂, neg_sub]
        exact (strand_sign hρ (hg x) _).2.1 hx)
  · exact (isSignedMap_map G _).comp ((isSignedMap_zeroSet_of_factor hF₁ hH₁ (-a) θ₁ h₁.1 h₁.2
      (fun x _ ↦ by rw [d₁, hρ2]; norm_num) (fun x ↦ by rw [θ₁.symm_apply_apply]) hρ0).comp
        (isSignedMap_map_inv G _))
  · exact (isSignedMap_map G _).comp ((isSignedMap_zeroSet_of_factor hH₁ hF₁ (-a) θ₁.symm h₁.2
      (by simpa using h₁.1) (fun x _ ↦ by rw [d₁', hρ2]; norm_num)
      (fun x ↦ by rw [← mul_assoc, hρ2, one_mul]) hρ0).comp (isSignedMap_map_inv G _))
  · intro q hq
    obtain ⟨hq₁, -⟩ := (G.mem_map_iff (hmap hF₁)).1 hq
    simp [pushMap, G.left_inv _ (hG.symm ▸ mem_univ _), hq₁]
  · intro q hq
    obtain ⟨hq₁, -⟩ := (G.mem_map_iff (hmap hH₁)).1 hq
    simp [pushMap, G.left_inv _ (hG.symm ▸ mem_univ _), hq₁]
  · exact (isSignedMap_map G _).comp ((isSignedMap_zeroSet hF₂ hH₂ (-a) θ₂ h₂.1 h₂.2
      (fun x _ ↦ d₂ x) fun x ↦ by rw [θ₂.symm_apply_apply, one_mul]).comp (isSignedMap_map_inv G _))
  · exact (isSignedMap_map G _).comp ((isSignedMap_zeroSet hH₂ hF₂ (-a) θ₂.symm h₂.2
      (by simpa using h₂.1) (fun x _ ↦ d₂' x) fun x ↦ by rw [one_mul]).comp
        (isSignedMap_map_inv G _))
  · intro q hq
    obtain ⟨hq₁, -⟩ := (G.mem_map_iff (hmap hF₂)).1 hq
    simp [pushMap, G.left_inv _ (hG.symm ▸ mem_univ _), hq₁]
  · intro q hq
    obtain ⟨hq₁, -⟩ := (G.mem_map_iff (hmap hH₂)).1 hq
    simp [pushMap, G.left_inv _ (hG.symm ▸ mem_univ _), hq₁]

theorem det_fderiv_lineMove_symm (k : ℝ) (hk : k ≠ 0) (d y : ℝ) :
    LinearMap.det (fderiv ℝ (lineMove k hk d).symm y).toLinearMap = k⁻¹ := by
  have h : HasFDerivAt (lineMove k hk d).symm (k⁻¹ • ContinuousLinearMap.id ℝ ℝ) y :=
    (((hasFDerivAt_id y).const_mul k⁻¹).add_const (-d))
  rw [h.fderiv, ContinuousLinearMap.toLinearMap_smul]
  simp

theorem isRegularFunction_cubicEnd {c : ℝ} (hc : c ≠ 0) : IsRegularFunction (cubicEnd c) := by
  have hd : ∀ y, HasDerivAt (cubicEnd c) (-(3 * y ^ 2) + c) y := fun y ↦
    (((hasDerivAt_id' y).pow 3).neg.add ((hasDerivAt_id' y).const_mul c)).congr_deriv (by simp)
  refine ⟨((contDiff_id.pow 3).neg).add (contDiff_const.mul contDiff_id), fun y hy h0 ↦ hc ?_⟩
  have h : -(3 * y ^ 2) + c = 0 := by
    rw [← (hd y).deriv, ← fderiv_apply_one_eq_deriv, h0]
    rfl
  have : y * (c - y ^ 2) = 0 := by rw [cubicEnd] at hy; linarith
  rcases mul_eq_zero.1 this with h' | h'
  · rw [h'] at h; linarith
  · linarith

theorem isCompact_cubicEnd {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    IsCompact {y | cubicEnd c y = 0} := by
  refine (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).of_isClosed_subset
    (isClosed_eq (by unfold cubicEnd; fun_prop) continuous_const) fun y hy ↦ ?_
  exact abs_le.1 (abs_le_two_of_cubic hc (k := 0) (by norm_num) (by
    rw [add_zero]; exact hy))

/-- Three points on the line, of signs `a`, `-a` and `a`. -/
abbrev triplePoints (a : ε) : BordismPoints ε :=
  linePoints (isRegularFunction_cubicEnd one_ne_zero) (isCompact_cubicEnd (by norm_num)) (-a)

theorem isLineEnd_triple (a : ε) : IsLineEnd (triplePoints a) (cubicEnd 1) (-a) :=
  ⟨_, _, rfl⟩

theorem isLineEnd_point_of_eq (a : ε) {p : ℝ → ℝ} (hp : IsRegularFunction p)
    (h : ∀ y, p y = 0 ↔ y = 0) (hd : deriv p 0 < 0) :
    IsLineEnd (BordismPoints.point a) p (-a) := by
  have hset : {y | p y = 0} = {0} := Set.ext h
  refine .of_hasSign hp (hset ▸ isCompact_singleton) ?_ fun y hy ↦ ?_
  · rw [hset, image_singleton, zero_smul]
    rfl
  · obtain rfl := (h y).1 hy
    exact ⟨fun i ↦ i.elim0, a, by rw [zero_smul]; exact ⟨rfl, rfl⟩, Or.inr ⟨hd, (neg_neg a).symm⟩⟩

theorem isLineEnd_point (a : ε) : IsLineEnd (BordismPoints.point a) (fun y ↦ -y) (-a) :=
  isLineEnd_point_of_eq a
    ⟨contDiff_id.neg, fun y _ h ↦ by
      have := DFunLike.congr_fun h 1
      rw [fderiv_apply_one_eq_deriv, deriv_neg] at this
      norm_num at this⟩
    (fun y ↦ neg_eq_zero) (by rw [deriv_neg]; norm_num)

theorem isLineEnd_point_cubic (a : ε) :
    IsLineEnd (BordismPoints.point a) (cubicEnd (-1)) (-a) := by
  refine isLineEnd_point_of_eq a (isRegularFunction_cubicEnd (by norm_num)) (fun y ↦ ⟨fun h ↦ ?_,
    fun h ↦ by simp [h, cubicEnd]⟩) ?_
  · have h' : y * (y ^ 2 + 1) = 0 := by rw [cubicEnd] at h; linarith
    exact (mul_eq_zero.1 h').resolve_right (by positivity)
  · have h : HasDerivAt (cubicEnd (-1)) (-(3 * (0 : ℝ) ^ 2) + -1) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).pow 3).neg.add
        ((hasDerivAt_id' (0 : ℝ)).const_mul (-1))).congr_deriv
        (by simp)
    rw [h.deriv]
    norm_num

variable (hρ : ρ = 1 ∨ ρ = -1)

/-- The motion of the pair of points. -/
abbrev pairMove : ℝ ≃ₜ ℝ := lineMove ρ (ne_zero_of_sign hρ) (-1)

/-- The motion of the single point. -/
abbrev pointMove (ρ : ℝ) : ℝ ≃ₜ ℝ := lineMove 1 one_ne_zero ρ

/-- The motion of the positions of a pair and a point beside it. -/
def strandMap : BordismAmbient → BordismAmbient :=
  pointTags.desc (pushMap lineTag (pairMove hρ)) (pushMap lineTag (pointMove ρ))

/-- The motion back. -/
def strandInvMap : BordismAmbient → BordismAmbient :=
  pointTags.mergeMap (lineTag.invFun ⁻¹' {y | ρ * y < 1 / 2}) (pushMap lineTag (pairMove hρ).symm)
    (pushMap lineTag (pointMove ρ).symm)

theorem strandMap_points (a : ε) :
    IsSignedMap (strandMap hρ) (((BordismPoints.point a).disjUnion
        (BordismPoints.point (-a))).disjUnion (BordismPoints.point a)).toSubmanifold
        (triplePoints a).toSubmanifold ∧
      IsSignedMap (strandInvMap hρ) (triplePoints a).toSubmanifold
        (((BordismPoints.point a).disjUnion
          (BordismPoints.point (-a))).disjUnion (BordismPoints.point a)).toSubmanifold ∧
      LeftInvOn (strandInvMap hρ) (strandMap hρ) (((BordismPoints.point a).disjUnion
        (BordismPoints.point (-a))).disjUnion (BordismPoints.point a)).toSubmanifold.carrier ∧
      LeftInvOn (strandMap hρ) (strandInvMap hρ) (triplePoints a).toSubmanifold.carrier := by
  have hne := ne_zero_of_sign hρ
  have hinv : ρ⁻¹ = ρ := by rcases hρ with rfl | rfl <;> norm_num
  have hp := isLineEnd_pair a
  have ho := isLineEnd_point a
  have key := strand_spec (b := positionBasis) a lineTag rfl firstCoord.continuous pointTags
    (w := fun y ↦ y) (g := fun _ ↦ 1) continuous_id hρ hp.regular ho.regular
    (isRegularFunction_cubicEnd one_ne_zero) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun y ↦ by simp only [cubicEnd]; ring) (fun _ ↦ le_rfl) (pairMove hρ) (pointMove ρ)
    (contDiff_lineMove _ _ _) (contDiff_lineMove _ _ _) (det_fderiv_lineMove _ _ _)
    (fun y ↦ (det_fderiv_lineMove_symm _ _ _ y).trans hinv)
    (fun y ↦ by rw [det_fderiv_lineMove]; norm_num)
    (fun y ↦ by rw [det_fderiv_lineMove_symm]; norm_num)
    (fun y ↦ by rw [lineMove_apply, sub_eq_add_neg]) (fun _ ↦ rfl)
    (fun y ↦ by rw [lineMove_apply, one_mul])
  have e : (((BordismPoints.point a).disjUnion (BordismPoints.point (-a))).disjUnion
      (BordismPoints.point a)).toSubmanifold =
      pointTags.union (linePoints hp.regular hp.isCompact (-a)).toSubmanifold
        (linePoints ho.regular ho.isCompact (-a)).toSubmanifold := by
    rw [hp.eq_linePoints, ho.eq_linePoints]
    rfl
  rw [e]
  exact key

/-- The bijection of a pair and a point beside it onto the three points of a line. -/
def strandEquiv (a : ε) :
    (((BordismPoints.point a).disjUnion (BordismPoints.point (-a))).disjUnion
      (BordismPoints.point a)).DiffeoRep (triplePoints a) where
  toFun := strandMap hρ
  invFun := strandInvMap hρ
  isSignedMap_toFun := (strandMap_points hρ a).1
  isSignedMap_invFun := (strandMap_points hρ a).2.1
  left_inv := (strandMap_points hρ a).2.2.1
  right_inv := (strandMap_points hρ a).2.2.2

theorem map_id_desc {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (T : Tagging W W)
    (f g : W → W) :
    T.prodId.desc (Prod.map id f) (Prod.map id g) = Prod.map id (T.desc f g) := by
  funext ⟨t, q⟩
  by_cases h : q ∈ T.left.target <;>
    simp [Tagging.desc, Tagging.prodId, Retractable.prodId, h]

theorem map_id_mergeMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (T : Tagging W W)
    (U : Set W) (f g : W → W) :
    T.prodId.mergeMap (Prod.snd ⁻¹' U) (Prod.map id f) (Prod.map id g) =
      Prod.map id (T.mergeMap U f g) := by
  funext ⟨t, q⟩
  by_cases h : q ∈ U <;> simp [Tagging.mergeMap, Tagging.prodId, Retractable.prodId, h]

theorem strandMap_curve (a : ε) (γ : CurveProfile pairFn pairFn) (Γ : CubicBand 1 1) (g : ℝ → ℝ)
    (hg : ∀ t, g t ≤ 1) (hγ : γ.fn = band g)
    (hΓ : ∀ t, Γ.linTerm t = (3 + g t) / 4 ∧ Γ.constTerm t = ρ * ((1 - g t) / 4)) :
    let M := (γ.bordism (isLineEnd_pair a) (isLineEnd_pair a)).disjUnion
      (MooreBordism.id (BordismPoints.point a))
    let N := Γ.profile.bordism (isLineEnd_triple a) (isLineEnd_triple a)
    IsSignedMap (Prod.map id (strandMap hρ)) M.toSubmanifold N.toSubmanifold ∧
      IsSignedMap (Prod.map id (strandInvMap hρ)) N.toSubmanifold M.toSubmanifold ∧
      LeftInvOn (Prod.map id (strandInvMap hρ)) (Prod.map id (strandMap hρ))
        M.toSubmanifold.carrier ∧
      LeftInvOn (Prod.map id (strandMap hρ)) (Prod.map id (strandInvMap hρ))
        N.toSubmanifold.carrier := by
  intro M N
  have hne := ne_zero_of_sign hρ
  have hinv : ρ⁻¹ = ρ := by rcases hρ with rfl | rfl <;> norm_num
  have hL := contDiff_lineMove ρ hne (-1)
  have hR := contDiff_lineMove 1 one_ne_zero ρ
  have key := strand_spec (b := curveBasis) a lineTag.prodId lineTag_prodId_source
    (continuous_fst.prodMk (firstCoord.continuous.comp continuous_snd)) pointTags.prodId
    (w := fun x : ℝ × ℝ ↦ x.2) (g := fun x ↦ g x.1) continuous_snd hρ γ.regular
    (isLineEnd_point a).regular.comp_snd Γ.profile.regular (fun x ↦ by rw [hγ]; rfl) (fun _ ↦ rfl)
    (fun x ↦ by simp only [CubicBand.profile, CubicBand.fn, cubicFn, (hΓ x.1).1, (hΓ x.1).2])
    (fun x ↦ hg x.1) ((Homeomorph.refl ℝ).prodCongr (pairMove hρ))
    ((Homeomorph.refl ℝ).prodCongr (pointMove ρ))
    ⟨contDiff_refl_prodCongr _ hL.1, contDiff_refl_prodCongr _ hL.2⟩
    ⟨contDiff_refl_prodCongr _ hR.1, contDiff_refl_prodCongr _ hR.2⟩
    (fun x ↦ (det_fderiv_refl_prodCongr _ hL.1 x).trans (det_fderiv_lineMove _ _ _ _))
    (fun x ↦ (det_fderiv_refl_prodCongr _ hL.2 x).trans
      ((det_fderiv_lineMove_symm _ _ _ _).trans hinv))
    (fun x ↦ ((det_fderiv_refl_prodCongr _ hR.1 x).trans
      (det_fderiv_lineMove _ _ _ _)).symm ▸ one_pos)
    (fun x ↦ ((det_fderiv_refl_prodCongr _ hR.2 x).trans
      ((det_fderiv_lineMove_symm _ _ _ _).trans inv_one)).symm ▸ one_pos)
    (fun x ↦ show lineMove ρ hne (-1) x.2 = _ by rw [lineMove_apply, sub_eq_add_neg]) (fun _ ↦ rfl)
    (fun x ↦ show lineMove 1 one_ne_zero ρ x.2 = _ by rw [lineMove_apply, one_mul])
  have e : M.toSubmanifold = pointTags.prodId.union (lineCurve γ.regular (-a))
      (lineCurve (isLineEnd_point a).regular.comp_snd (-a)) := by
    rw [← (isLineEnd_point a).cylinder_eq]
    rfl
  have eU : (fun q : ℝ × BordismAmbient ↦ lineTag.prodId.invFun q) ⁻¹'
      {x | ρ * x.2 < 1 / 2} = Prod.snd ⁻¹' (lineTag.invFun ⁻¹' {y | ρ * y < 1 / 2}) := rfl
  rw [strandMap, strandInvMap, ← map_id_desc, ← map_id_mergeMap, ← eU, e]
  exact key

theorem strandMap_surface (a : ε) {γ γ' : CurveProfile pairFn pairFn} {Γ Γ' : CubicBand 1 1}
    (S : SurfaceProfile γ γ') (T : SurfaceProfile Γ.profile Γ'.profile) (g : ℝ × ℝ → ℝ)
    (hg : ∀ x, g x ≤ 1) (hS : S.fn = sheet g)
    (hT : ∀ s t y, T.fn (s, t, y) = -y ^ 3 + (3 + g (s, t)) / 4 * y + ρ * ((1 - g (s, t)) / 4)) :
    let S' := (S.bordism (isLineEnd_pair a) (isLineEnd_pair a)).disjUnion
      (TwoBordism.id (MooreBordism.id (BordismPoints.point a)))
    let T' := T.bordism (isLineEnd_triple a) (isLineEnd_triple a)
    IsSignedMap (Prod.map id (Prod.map id (strandMap hρ))) S'.toSubmanifold T'.toSubmanifold ∧
      IsSignedMap (Prod.map id (Prod.map id (strandInvMap hρ))) T'.toSubmanifold S'.toSubmanifold ∧
      LeftInvOn (Prod.map id (Prod.map id (strandInvMap hρ)))
        (Prod.map id (Prod.map id (strandMap hρ))) S'.toSubmanifold.carrier ∧
      LeftInvOn (Prod.map id (Prod.map id (strandMap hρ)))
        (Prod.map id (Prod.map id (strandInvMap hρ))) T'.toSubmanifold.carrier := by
  intro S' T'
  have hne := ne_zero_of_sign hρ
  have hinv : ρ⁻¹ = ρ := by rcases hρ with rfl | rfl <;> norm_num
  have hL := contDiff_lineMove ρ hne (-1)
  have hR := contDiff_lineMove 1 one_ne_zero ρ
  have hL₁ := contDiff_refl_prodCongr _ hL.1
  have hL₂ := contDiff_refl_prodCongr _ hL.2
  have hR₁ := contDiff_refl_prodCongr _ hR.1
  have hR₂ := contDiff_refl_prodCongr _ hR.2
  have key := strand_spec (b := surfaceBasis) a lineTag.prodId.prodId lineTag_prodId_prodId_source
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (firstCoord.continuous.comp (continuous_snd.comp continuous_snd)))) pointTags.prodId.prodId
    (w := fun x : ℝ × ℝ × ℝ ↦ x.2.2) (g := fun x ↦ g (x.1, x.2.1)) continuous_snd.snd hρ S.regular
    (isLineEnd_point a).regular.comp_snd.comp_snd T.regular (fun x ↦ by rw [hS]; rfl)
    (fun _ ↦ rfl) (fun x ↦ hT x.1 x.2.1 x.2.2) (fun x ↦ hg _)
    ((Homeomorph.refl ℝ).prodCongr ((Homeomorph.refl ℝ).prodCongr (pairMove hρ)))
    ((Homeomorph.refl ℝ).prodCongr ((Homeomorph.refl ℝ).prodCongr (pointMove ρ)))
    ⟨contDiff_refl_prodCongr _ hL₁, contDiff_refl_prodCongr _ hL₂⟩
    ⟨contDiff_refl_prodCongr _ hR₁, contDiff_refl_prodCongr _ hR₂⟩
    (fun x ↦ (det_fderiv_refl_prodCongr _ hL₁ x).trans
      ((det_fderiv_refl_prodCongr _ hL.1 _).trans (det_fderiv_lineMove _ _ _ _)))
    (fun x ↦ (det_fderiv_refl_prodCongr _ hL₂ x).trans
      ((det_fderiv_refl_prodCongr _ hL.2 _).trans ((det_fderiv_lineMove_symm _ _ _ _).trans hinv)))
    (fun x ↦ ((det_fderiv_refl_prodCongr _ hR₁ x).trans
      ((det_fderiv_refl_prodCongr _ hR.1 _).trans (det_fderiv_lineMove _ _ _ _))).symm ▸ one_pos)
    (fun x ↦ ((det_fderiv_refl_prodCongr _ hR₂ x).trans
      ((det_fderiv_refl_prodCongr _ hR.2 _).trans
        ((det_fderiv_lineMove_symm _ _ _ _).trans inv_one))).symm ▸ one_pos)
    (fun x ↦ show lineMove ρ hne (-1) x.2.2 = _ by rw [lineMove_apply, sub_eq_add_neg])
    (fun _ ↦ rfl)
    (fun x ↦ show lineMove 1 one_ne_zero ρ x.2.2 = _ by rw [lineMove_apply, one_mul])
  have e : S'.toSubmanifold = pointTags.prodId.prodId.union (lineSurface S.regular (-a))
      (lineSurface (isLineEnd_point a).regular.comp_snd.comp_snd (-a)) := by
    rw [← (isLineEnd_point a).sheet_eq]
    rfl
  have eU : (fun q : ℝ × ℝ × BordismAmbient ↦ lineTag.prodId.prodId.invFun q) ⁻¹'
      {x | ρ * x.2.2 < 1 / 2} =
        Prod.snd ⁻¹' (Prod.snd ⁻¹' (lineTag.invFun ⁻¹' {y | ρ * y < 1 / 2})) := rfl
  rw [strandMap, strandInvMap, ← map_id_desc, ← map_id_desc, ← map_id_mergeMap,
    ← map_id_mergeMap, ← eU, e]
  exact key

variable (a : ε) (γ : CurveProfile pairFn pairFn) (Γ : CubicBand 1 1) {g : ℝ → ℝ}
  (hg : ∀ t, g t ≤ 1) (hγ : γ.fn = band g)
  (hΓ : ∀ t, Γ.linTerm t = (3 + g t) / 4 ∧ Γ.constTerm t = ρ * ((1 - g t) / 4))
  (hlen : γ.length = Γ.length)

/-- A band with a point beside it, as a 1-morphism. -/
abbrev besidePoint : tensorObj (tensorObj (BordismPoints.point a) (BordismPoints.point (-a)))
      (BordismPoints.point a) ⟶
    tensorObj (tensorObj (BordismPoints.point a) (BordismPoints.point (-a)))
      (BordismPoints.point a) :=
  BordismPoints.sumHom (γ.bordism (isLineEnd_pair a) (isLineEnd_pair a))
    (𝟙 (BordismPoints.point a))

/-- The cubic bordism between triples of points. -/
abbrev tripleHom : triplePoints a ⟶ triplePoints a :=
  Γ.profile.bordism (isLineEnd_triple a) (isLineEnd_triple a)

/-- A band beside a point, relabelled as a cubic. -/
def strandRelabelling : MooreBordism.Relabelling (besidePoint a γ) (tripleHom a Γ) :=
  ⟨((Prod.map id (strandMap hρ), Prod.map id (strandInvMap hρ)),
      strandEquiv hρ a, strandEquiv hρ a),
    (strandMap_curve hρ a γ Γ g hg hγ hΓ).1,
    (strandMap_curve hρ a γ Γ g hg hγ hΓ).2.1,
    (strandMap_curve hρ a γ Γ g hg hγ hΓ).2.2.1,
    (strandMap_curve hρ a γ Γ g hg hγ hΓ).2.2.2,
    fun _ _ => rfl,
    (max_eq_left γ.length_nonneg).trans hlen,
    ⟨1, one_pos, fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩⟩

/-- The arcs onto the triple of points. -/
abbrev strandArcs : tensorObj (tensorObj (BordismPoints.point a) (BordismPoints.point (-a)))
      (BordismPoints.point a) ⟶ triplePoints a :=
  BordismPoints.arcsHom (strandEquiv hρ a)

/-- The frame of a band beside a point and its cubic. -/
def strandFrame : BordismPoints.SquareFrame (strandArcs hρ a) (strandArcs hρ a) (besidePoint a γ)
    (tripleHom a Γ) where
  left := MooreBordism.Relabelling.arcs (strandEquiv hρ a)
  right := MooreBordism.Relabelling.arcs (strandEquiv hρ a)
  map := strandRelabelling hρ a γ Γ hg hγ hΓ hlen
  left_source _ _ := rfl
  right_source _ _ := rfl
  map_source _ _ := rfl
  map_target _ _ := rfl

include hg hγ hΓ hlen in
/-- The cell of a band beside a point is conjugate, past the arcs, to that of its cubic. -/
theorem isConj_strand {γ' : CurveProfile pairFn pairFn} {Γ' : CubicBand 1 1} {g' : ℝ → ℝ}
    {G : ℝ × ℝ → ℝ} (hg' : ∀ t, g' t ≤ 1) (hγ' : γ'.fn = band g')
    (hΓ' : ∀ t, Γ'.linTerm t = (3 + g' t) / 4 ∧ Γ'.constTerm t = ρ * ((1 - g' t) / 4))
    (hlen' : γ'.length = Γ'.length) (S : SurfaceProfile γ γ')
    (T : SurfaceProfile Γ.profile Γ'.profile) (hG : ∀ x, G x ≤ 1) (hS : S.fn = sheet G)
    (hT : ∀ s t y, T.fn (s, t, y) = -y ^ 3 + (3 + G (s, t)) / 4 * y + ρ * ((1 - G (s, t)) / 4)) :
    TwoCell.IsConj (BordismPoints.sumHom₂
        (TwoCell.mk (S.bordism (isLineEnd_pair a) (isLineEnd_pair a)))
        (𝟙 (𝟙 (BordismPoints.point a))) ▷ strandArcs hρ a)
      (strandArcs hρ a ◁ (TwoCell.mk (T.bordism (isLineEnd_triple a) (isLineEnd_triple a)) :
        tripleHom a Γ ⟶ tripleHom a Γ')) := by
  have hc : TwoCell.Corresponds (strandFrame hρ a γ Γ hg hγ hΓ hlen).map
      (strandFrame hρ a γ' Γ' hg' hγ' hΓ' hlen').map
      (BordismPoints.sumHom₂ (TwoCell.mk (S.bordism (isLineEnd_pair a) (isLineEnd_pair a)))
        (𝟙 (𝟙 (BordismPoints.point a))))
      (TwoCell.mk (T.bordism (isLineEnd_triple a) (isLineEnd_triple a))) := by
    refine ⟨_, _, (TwoCell.disjUnion_mk _ _).symm, rfl, _, _,
      (strandMap_surface hρ a S T G hG hS hT).1, (strandMap_surface hρ a S T G hG hS hT).2.1,
      (strandMap_surface hρ a S T G hG hS hT).2.2.1, (strandMap_surface hρ a S T G hG hS hT).2.2.2,
      TwoBordism.hasBoundary_map_position _ _, TwoBordism.hasBoundary_map_position _ _⟩
  exact ⟨(BordismPoints.squareIso (strandFrame hρ a γ Γ hg hγ hΓ hlen)).hom,
    (BordismPoints.squareIso (strandFrame hρ a γ' Γ' hg' hγ' hΓ' hlen')).hom,
    TwoCell.isSweep_squareIso _,
    TwoCell.isSweep_squareIso _, BordismPoints.IsSquareAlong.natural
      (BordismPoints.isSquareAlong_squareIso _) (BordismPoints.isSquareAlong_squareIso _) hc
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl⟩

end Canon.Bord2
