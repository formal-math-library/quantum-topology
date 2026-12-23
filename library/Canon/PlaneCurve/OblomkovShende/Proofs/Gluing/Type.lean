/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Gluing.Ideals

/-!
# A glued ideal modulo the coordinate

For a branch of contact `N ≥ 2 n` with the line `x = 0`, a glued ideal `I` taken modulo `x I` and
the union is, with the action of `y`, the fibre product of `V = J / (x J + (p))` and the series
modulo `T ^ (N + n + t')` over the gluing map into the series modulo `T ^ (n + t')`: the terms
coming from `x` on the branch lie above `T ^ N` and can be absorbed by a linear correction.  So
this module depends only on the module `V` and the gluing map on it.

## Main results

* `SkeinStructure.PlaneCurve.Gluing.exists_correction`.
* `SkeinStructure.PlaneCurve.Gluing.exists_coordinates`.
-/

open PowerSeries

noncomputable section

namespace SkeinStructure.PlaneCurve.Gluing

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

variable (k) in
/-- Division by `T ^ m`, discarding the lower terms. -/
def shiftDown (m : ℕ) : k⟦X⟧ →ₗ[k] k⟦X⟧ where
  toFun f := PowerSeries.mk fun i => coeff (i + m) f
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

/-- Shifting down inverts multiplication by a power of `X`. -/
theorem X_pow_mul_shiftDown {m : ℕ} {f : k⟦X⟧} (hf : X ^ m ∣ f) :
    X ^ m * shiftDown k m f = f := by
  obtain ⟨g, rfl⟩ := hf
  congr 1
  ext i
  simp [shiftDown]

variable (k) in
/-- The terms below `T ^ m`, as a series: `PowerSeries.trunc m`, read as a series. -/
def lowPart (m : ℕ) : k⟦X⟧ →ₗ[k] k⟦X⟧ where
  toFun f := PowerSeries.mk fun i => if i < m then coeff i f else 0
  map_add' f g := by ext i; by_cases h : i < m <;> simp [h]
  map_smul' c f := by ext i; by_cases h : i < m <;> simp [h]

/-- The low part agrees with the series modulo `X ^ m`. -/
theorem dvd_lowPart_sub (m : ℕ) (f : k⟦X⟧) : X ^ m ∣ lowPart k m f - f :=
  X_pow_dvd_iff.2 fun i hi => by simp [lowPart, hi]

/-- The low part vanishes exactly on the multiples of `X ^ m`. -/
theorem lowPart_eq_zero_iff {m : ℕ} {f : k⟦X⟧} : lowPart k m f = 0 ↔ X ^ m ∣ f := by
  rw [X_pow_dvd_iff, PowerSeries.ext_iff]
  refine forall_congr' fun i => ?_
  by_cases h : i < m <;> simp [lowPart, h]

/-- A linear map that kills the kernel of another factors through it. -/
theorem exists_comp_eq_of_ker_le {V W P : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup P] [Module k P] (f : V →ₗ[k] W) (g : V →ₗ[k] P)
    (h : LinearMap.ker f ≤ LinearMap.ker g) : ∃ e : W →ₗ[k] P, ∀ a, e (f a) = g a := by
  obtain ⟨e, he⟩ := LinearMap.exists_extend
    ((LinearMap.ker f).liftQ g h ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
  refine ⟨e, fun a => ?_⟩
  have e1 := LinearMap.congr_fun he ⟨f a, LinearMap.mem_range_self f a⟩
  simpa [LinearMap.quotKerEquivRange_symm_apply_image] using e1

variable {B : Branch k A} {J : Ideal A} {hp : B.p ∈ J} {t' : ℕ} {Φ : J →ₗ[k] k⟦X⟧}

/-- The values of a gluing map are divisible by `T ^ t'` when the intersection number kills `J`
modulo `x J + (p)`. -/
theorem IsGluing.dvd_apply (h : IsGluing B J hp t' Φ) (hN : B.n < B.N)
    (hyJ : ∀ a : J, ∃ (j : J) (z : A), B.y ^ B.n • a = B.x • j + z • ⟨B.p, hp⟩) (a : J) :
    X ^ t' ∣ Φ a := by
  suffices ∀ m ≤ t', ∀ c : J, X ^ m ∣ Φ c from this t' le_rfl a
  intro m
  induction m with
  | zero => intro _ c; simp
  | succ m ih =>
    intro hm c
    obtain ⟨j, z, e⟩ := hyJ c
    have hy := h.smul_sub_dvd (B.y ^ B.n) c
    have hx := h.smul_sub_dvd B.x j
    rw [e, map_add, map_pow, B.res_y] at hy
    obtain ⟨q, hq⟩ := ih (Nat.le_of_succ_le hm) j
    have hxj : X ^ (B.n + (m + 1)) ∣ B.res B.x * Φ j := by
      rw [B.res_x, hq]
      exact (pow_dvd_pow X (show B.n + (m + 1) ≤ B.N + m by omega)).trans
        ⟨B.u * q, by rw [pow_add]; ring⟩
    have hle : X ^ (B.n + (m + 1)) ∣ (X : k⟦X⟧) ^ (B.n + t') := pow_dvd_pow X (by omega)
    have := dvd_sub (dvd_add (dvd_add (hle.trans hx) hxj) (hle.trans (h.mul_germ_dvd z)))
      (hle.trans hy)
    rw [← mul_dvd_mul_iff_left (pow_ne_zero B.n (PowerSeries.X_ne_zero (R := k))), ← pow_add]
    convert this using 1
    ring

/-- A gluing map kills `x J`. -/
theorem IsGluing.dvd_apply_smul_x (h : IsGluing B J hp t' Φ) (hN : B.n < B.N)
    (hyJ : ∀ a : J, ∃ (j : J) (z : A), B.y ^ B.n • a = B.x • j + z • ⟨B.p, hp⟩) (a : J) :
    X ^ (B.n + t') ∣ Φ (B.x • a) := by
  obtain ⟨q, hq⟩ := h.dvd_apply hN hyJ a
  have hxa : X ^ (B.n + t') ∣ B.res B.x * Φ a := by
    rw [B.res_x, hq]
    exact (pow_dvd_pow X (show B.n + t' ≤ B.N + t' by omega)).trans
      ⟨B.u * q, by rw [pow_add]; ring⟩
  simpa using dvd_add (h.smul_sub_dvd B.x a) hxa

/-- The correction of the restriction: it is small, is linear over `y`, kills the germ and is
`T ^ N u Φ` on the multiples of `x`. -/
theorem exists_correction (h : IsGluing B J hp t' Φ) (hN : B.n < B.N) (h2N : 2 * B.n ≤ B.N)
    (hyJ : ∀ a : J, ∃ (j : J) (z : A), B.y ^ B.n • a = B.x • j + z • ⟨B.p, hp⟩) :
    ∃ L : J →ₗ[k] k⟦X⟧,
      (∀ a, X ^ (B.n + t') ∣ L a) ∧
      (∀ a, X ^ (B.N + (B.n + t')) ∣ L (B.y • a) - X * L a) ∧
      (∀ z : A, X ^ (B.N + (B.n + t')) ∣ L (z • ⟨B.p, hp⟩)) ∧
      ∀ a, X ^ (B.N + (B.n + t')) ∣ L (B.x • a) - B.res B.x * Φ a := by
  let P : J := ⟨B.p, hp⟩
  let ξ : J →ₗ[k] J := (LinearMap.lsmul A J B.x).restrictScalars k
  let η : J →ₗ[k] J := (LinearMap.lsmul A J B.y).restrictScalars k
  let f : J × A →ₗ[k] J := ξ ∘ₗ LinearMap.fst k J A +
    (LinearMap.toSpanSingleton A J P).restrictScalars k ∘ₗ LinearMap.snd k J A
  have hf : ∀ j z, f (j, z) = B.x • j + z • P := fun j z => rfl
  let Φ₁ : J →ₗ[k] k⟦X⟧ := shiftDown k t' ∘ₗ Φ
  have hΦ₁ : ∀ a, X ^ t' * Φ₁ a = Φ a := fun a => X_pow_mul_shiftDown (h.dvd_apply hN hyJ a)
  have hcancel : ∀ g : k⟦X⟧, X ^ (B.n + t') ∣ X ^ t' * g → X ^ B.n ∣ g := fun g hg => by
    rwa [add_comm, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero _ (PowerSeries.X_ne_zero (R := k)))] at hg
  have hlin : ∀ a, X ^ B.n ∣ Φ₁ (B.y • a) - X * Φ₁ a := fun a => hcancel _ (by
    have e := h.smul_sub_dvd B.y a
    rw [← hΦ₁, ← hΦ₁, B.res_y] at e
    convert e using 1
    ring)
  have hgerm : ∀ z : A, X ^ B.n ∣ Φ₁ (z • P) := fun z => hcancel _ (by
    rw [hΦ₁]; exact h.mul_germ_dvd z)
  -- the map on `x J + (p)`, extended to `J`
  let g : J × A →ₗ[k] k⟦X⟧ :=
    lowPart k B.n ∘ₗ LinearMap.mulLeft k (B.u : k⟦X⟧) ∘ₗ Φ₁ ∘ₗ LinearMap.fst k J A
  have hfg : LinearMap.ker f ≤ LinearMap.ker g := fun ⟨j, z⟩ hjz => by
    have e : B.x * (j : A) + z * B.p = 0 := congrArg Subtype.val (hjz : f (j, z) = 0)
    obtain ⟨c, hc⟩ := B.regular (j : A) ⟨-z, by linear_combination e⟩
    have hj : j = c • P := Subtype.ext (by simpa [P, mul_comm] using hc)
    exact lowPart_eq_zero_iff.2 ((hj ▸ hgerm c).mul_left _)
  obtain ⟨L₀, hL₀⟩ := exists_comp_eq_of_ker_le f g hfg
  have hL₀x : ∀ j z, X ^ B.n ∣ L₀ (B.x • j + z • P) - (B.u : k⟦X⟧) * Φ₁ j := fun j z => by
    rw [← hf, hL₀]
    exact dvd_lowPart_sub _ _
  -- the defect of linearity over `y` vanishes on `x J + (p)`
  let δ : J →ₗ[k] k⟦X⟧ := L₀ ∘ₗ η - LinearMap.mulLeft k X ∘ₗ L₀
  have hδW : ∀ w ∈ LinearMap.range f, X ^ B.n ∣ δ w := by
    rintro _ ⟨⟨j, z⟩, rfl⟩
    have e : η (f (j, z)) = B.x • (B.y • j) + (B.y * z) • P := by
      show B.y • (B.x • j + z • P) = _
      rw [smul_add, smul_comm B.y B.x j, mul_smul]
    have := dvd_add (dvd_sub (hL₀x (B.y • j) (B.y * z)) ((hL₀x j z).mul_left X))
      ((hlin j).mul_left (B.u : k⟦X⟧))
    convert this using 1
    simp only [δ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, e]
    rw [hf]
    ring
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let π : J →ₗ[k] J := C.projection (LinearMap.range f) hC.symm
  have hπW : ∀ w ∈ LinearMap.range f, π w = 0 := fun w hw =>
    (Submodule.projection_apply_eq_zero_iff _).2 hw
  have hπsub : ∀ a, a - π a ∈ LinearMap.range f := fun a => by
    rw [← Submodule.projection_apply_eq_zero_iff hC.symm, map_sub, sub_eq_zero]
    exact (Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ a)).symm
  have hyW : ∀ i, ∀ w ∈ LinearMap.range f, B.y ^ i • w ∈ LinearMap.range f := by
    rintro i _ ⟨⟨j, z⟩, rfl⟩
    exact ⟨(B.y ^ i • j, B.y ^ i * z), by rw [hf, hf, smul_add, smul_comm, mul_smul]⟩
  let pw : ℕ → J →ₗ[k] J := fun i => (LinearMap.lsmul A J (B.y ^ i)).restrictScalars k
  let ψ : J →ₗ[k] k⟦X⟧ := LinearMap.mulLeft k (X ^ (B.N + t' - B.n)) ∘ₗ
    ∑ i ∈ Finset.range B.n, LinearMap.mulLeft k (X ^ (B.n - 1 - i)) ∘ₗ δ ∘ₗ π ∘ₗ pw i
  have hψ : ∀ a, ψ a = X ^ (B.N + t' - B.n) *
      ∑ i ∈ Finset.range B.n, X ^ (B.n - 1 - i) * δ (π (B.y ^ i • a)) := fun a => by
    simp [ψ, pw, Finset.mul_sum]
  have hψW : ∀ w ∈ LinearMap.range f, ψ w = 0 := fun w hw => by
    rw [hψ, Finset.sum_eq_zero, mul_zero]
    intro i _
    rw [hπW _ (hyW i w hw), map_zero, mul_zero]
  have hψy : ∀ a, X * ψ a - ψ (B.y • a) = X ^ (B.N + t') * δ (π a) := fun a => by
    have hn : δ (π (B.y ^ B.n • a)) = 0 := by
      obtain ⟨j, z, e⟩ := hyJ a
      rw [e, hπW _ (⟨(j, z), rfl⟩ : B.x • j + z • P ∈ LinearMap.range f), map_zero]
    let F : ℕ → k⟦X⟧ := fun i => X ^ (B.n - i) * δ (π (B.y ^ i • a))
    have hsum : X * ∑ i ∈ Finset.range B.n, X ^ (B.n - 1 - i) * δ (π (B.y ^ i • a)) -
        ∑ i ∈ Finset.range B.n, X ^ (B.n - 1 - i) * δ (π (B.y ^ i • B.y • a)) =
        X ^ B.n * δ (π a) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl (g := fun i => F i - F (i + 1)), Finset.sum_range_sub']
      · simp [F, hn]
      · intro i hi
        have hi' := Finset.mem_range.1 hi
        simp only [F]
        rw [show B.n - (i + 1) = B.n - 1 - i by omega,
          show B.n - i = (B.n - 1 - i) + 1 by omega, pow_succ' X (B.n - 1 - i), smul_smul,
          ← pow_succ]
        ring
    rw [hψ, hψ, show B.N + t' = (B.N + t' - B.n) + B.n by omega, pow_add, mul_assoc _ _ (δ (π a)),
      ← hsum, show B.N + t' - B.n + B.n - B.n = B.N + t' - B.n by omega]
    ring
  refine ⟨LinearMap.mulLeft k (X ^ (B.N + t')) ∘ₗ L₀ + ψ, fun a => ?_, fun a => ?_, fun z => ?_,
    fun a => ?_⟩
  · refine dvd_add ?_ ?_
    · exact (pow_dvd_pow X (by omega)).trans (dvd_mul_right _ _)
    · rw [hψ]
      exact (pow_dvd_pow X (by omega)).trans (dvd_mul_right _ _)
  · have e : X ^ (B.N + (B.n + t')) ∣ X ^ (B.N + t') * δ (a - π a) := by
      rw [show B.N + (B.n + t') = (B.N + t') + B.n by omega, pow_add]
      exact mul_dvd_mul_left _ (hδW _ (hπsub a))
    convert e using 1
    rw [map_sub δ, mul_sub, ← hψy]
    simp [δ, η]
    ring
  · rw [LinearMap.add_apply, hψW _ ⟨(0, z), by simp [hf, P]⟩, add_zero,
      show B.N + (B.n + t') = (B.N + t') + B.n by omega, pow_add]
    have e := hL₀x 0 z
    rw [smul_zero, zero_add, map_zero, mul_zero, sub_zero] at e
    exact mul_dvd_mul_left _ e
  · rw [LinearMap.add_apply, hψW _ ⟨(a, 0), by simp [hf, P]⟩, add_zero, ← hΦ₁ a,
      show B.N + (B.n + t') = (B.N + t') + B.n by omega, pow_add]
    refine (mul_dvd_mul_left _ (by simpa using hL₀x a 0)).trans (dvd_of_eq ?_)
    simp [B.res_x, pow_add]
    ring

/-- Modulo `x I + (p b)` a glued ideal is the fibre product of `V` and the series modulo
`T ^ (N + n + t')` over the gluing map, compatibly with the action of `y`. -/
theorem exists_coordinates (h : IsGluing B J hp t' Φ) (hN : B.n < B.N) (h2N : 2 * B.n ≤ B.N)
    (hyJ : ∀ a : J, ∃ (j : J) (z : A), B.y ^ B.n • a = B.x • j + z • ⟨B.p, hp⟩)
    {V : Type*} [AddCommGroup V] [Module k V] (q : J →ₗ[k] V) (hq : Function.Surjective q)
    (hqker : ∀ a, q a = 0 ↔ ∃ (j : J) (z : A), a = B.x • j + z • ⟨B.p, hp⟩)
    (yV : V →ₗ[k] V) (hqy : ∀ a, q (B.y • a) = yV (q a))
    (φ : V →ₗ[k] k⟦X⟧) (hφ : ∀ a, X ^ (B.n + t') ∣ Φ a - φ (q a)) :
    ∃ Θ : glued h →ₗ[k] V × (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧) ^ (B.N + (B.n + t'))}),
      (∀ a, Θ a = 0 ↔ (a : A) ∈ Ideal.span {B.x} * glued h ⊔ Ideal.span {B.p * B.b}) ∧
      (∀ a, Θ (B.y • a) = (yV (Θ a).1, Ideal.Quotient.mk _ X * (Θ a).2)) ∧
      ∀ w g, (w, Ideal.Quotient.mk _ g) ∈ LinearMap.range Θ ↔ X ^ (B.n + t') ∣ g - φ w := by
  obtain ⟨L, hsmall, hLy, hLp, hLx⟩ := exists_correction h hN h2N hyJ
  let P : J := ⟨B.p, hp⟩
  set T := B.N + (B.n + t') with hT
  let mkT : k⟦X⟧ →ₗ[k] k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧) ^ T} :=
    (Ideal.Quotient.mkₐ k _).toLinearMap
  have hmk : ∀ f g : k⟦X⟧, mkT f = mkT g ↔ X ^ T ∣ f - g := fun f g =>
    Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.trans Ideal.mem_span_singleton
  let ι : glued h →ₗ[k] J := (Submodule.inclusion (glued_le h)).restrictScalars k
  let Θ : glued h →ₗ[k] V × (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧) ^ T}) := (q ∘ₗ ι).prod
    (mkT ∘ₗ (B.res.toLinearMap ∘ₗ (glued h).subtype.restrictScalars k - L ∘ₗ ι))
  have hΘ : ∀ a, Θ a = (q (ι a), mkT (B.res (a : A) - L (ι a))) := fun _ => rfl
  have hmem : ∀ a : glued h, X ^ (B.n + t') ∣ B.res (a : A) - Φ (ι a) := fun a =>
    (mem_glued h (a := ι a)).1 a.2
  have hxI : ∀ a : glued h, X ^ T ∣ B.res B.x * B.res (a : A) - L (B.x • ι a) := fun a => by
    have e : X ^ T ∣ B.res B.x * (B.res (a : A) - Φ (ι a)) := by
      rw [B.res_x, hT, pow_add, mul_assoc]
      exact mul_dvd_mul_left _ ((hmem a).mul_left _)
    convert dvd_sub e (hLx (ι a)) using 1
    ring
  refine ⟨Θ, fun a => ⟨fun ha => ?_, fun ha => ?_⟩, fun a => ?_, fun w g => ⟨?_, fun hg => ?_⟩⟩
  · rw [hΘ, Prod.mk_eq_zero, hqker, ← map_zero mkT, hmk, sub_zero] at ha
    obtain ⟨⟨j, z, e⟩, ha⟩ := ha
    obtain ⟨w, hw⟩ := exists_sub_germ_mem_glued h j
    let j' : glued h := ⟨_, hw⟩
    have e' : ι a = B.x • ι j' + (z + B.x * w) • P := by
      rw [e]
      ext
      simp [ι, j', P]
      ring
    have ea : (a : A) = B.x * ((j : A) - B.p * w) + (z + B.x * w) * B.p :=
      congrArg Subtype.val e'
    rw [e', map_add L, ea, map_add, map_mul B.res B.x, map_mul B.res _ B.p] at ha
    have hz := dvd_sub (dvd_add ha (hLp (z + B.x * w))) (hxI j')
    have hz' : X ^ T ∣ B.res (B.p * (z + B.x * w)) := by
      convert hz using 1
      simp [j', P]
      ring
    rw [show T = B.n + (B.N + t') by omega, dvd_res_germ_mul_iff] at hz'
    obtain ⟨c₀, hc₀⟩ := hz'
    obtain ⟨c, hc⟩ := B.res_surjective (X ^ t' * ((↑B.u⁻¹ : k⟦X⟧) * c₀))
    obtain ⟨d, hd⟩ := (B.res_eq_zero (z + B.x * w - B.x * c)).1 (by
      rw [map_sub, hc₀, map_mul, B.res_x, hc, pow_add]
      linear_combination (-(X ^ B.N * X ^ t' * c₀) : k⟦X⟧) * B.u.mul_inv)
    rw [Submodule.mem_sup]
    refine ⟨B.x * ((j : A) - B.p * w + B.p * c), Ideal.mul_mem_mul
      (Ideal.mem_span_singleton_self _) ((glued h).add_mem hw
        ((germ_mul_mem_glued_iff h c).2 (hc ▸ dvd_mul_right _ _))), B.p * B.b * d,
      Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _), ?_⟩
    linear_combination -ea - B.p * hd
  · obtain ⟨c, hc, d, hd, e⟩ := Submodule.mem_sup.1 ha
    obtain ⟨i, hi, rfl⟩ := Ideal.mem_span_singleton_mul.1 hc
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hd
    have e' : ι a = B.x • ι ⟨i, hi⟩ + (B.b * d) • P := by
      ext
      simp [ι, P, ← e]
      ring
    rw [hΘ, Prod.mk_eq_zero]
    refine ⟨(hqker _).2 ⟨_, _, e'⟩, ?_⟩
    rw [← map_zero mkT, hmk, sub_zero, e', map_add L]
    have hb : B.res B.b = 0 := (B.res_eq_zero _).2 dvd_rfl
    convert dvd_sub (hxI ⟨i, hi⟩) (hLp (B.b * d)) using 1
    simp [← e, hb, P]
    ring
  · have e : ι (B.y • a) = B.y • ι a := rfl
    rw [hΘ, hΘ, e, hqy]
    refine Prod.ext rfl ?_
    show mkT _ = mkT (X * _)
    rw [hmk, ← dvd_neg]
    convert hLy (ι a) using 1
    simp [B.res_y]
    ring
  · rintro ⟨a, ha⟩
    rw [hΘ, Prod.ext_iff] at ha
    obtain ⟨rfl, ha⟩ := ha
    have hle : X ^ (B.n + t') ∣ (X : k⟦X⟧) ^ T := pow_dvd_pow X (by omega)
    convert dvd_add (dvd_sub (dvd_add (hmem a) (hφ (ι a))) (hsmall (ι a)))
      (dvd_neg.2 (hle.trans ((hmk _ g).1 ha))) using 1
    ring
  · obtain ⟨j, rfl⟩ := hq w
    obtain ⟨z, hz⟩ := exists_sub_germ_mem_glued h j
    let i : glued h := ⟨_, hz⟩
    have ei : ι i = j - z • P := by
      ext
      simp [ι, i, P, mul_comm]
    have hqi : q (ι i) = q j := by
      rw [ei, map_sub, (hqker (z • P)).2 ⟨0, z, by simp [P]⟩, sub_zero]
    have hi : X ^ (B.n + t') ∣ g - (B.res (i : A) - L (ι i)) := by
      rw [← hqi] at hg
      convert dvd_add (dvd_sub hg (dvd_add (hmem i) (hφ (ι i)))) (hsmall (ι i)) using 1
      ring
    obtain ⟨r, hr⟩ := hi
    obtain ⟨z', hz'⟩ := B.res_surjective (X ^ t' * ((↑B.v⁻¹ : k⟦X⟧) * r))
    have hmem' : B.p * z' ∈ glued h := (germ_mul_mem_glued_iff h z').2 (hz' ▸ dvd_mul_right _ _)
    refine ⟨i + ⟨_, hmem'⟩, ?_⟩
    have ep : ι ⟨_, hmem'⟩ = z' • P := by
      ext
      simp [ι, P, mul_comm]
    rw [hΘ, map_add ι, ep, map_add q, hqi, (hqker (z' • P)).2 ⟨0, z', by simp [P]⟩, add_zero]
    refine Prod.ext rfl ((hmk _ g).2 ?_)
    convert dvd_neg.2 (hLp z') using 1
    rw [map_add L, Submodule.coe_add, map_add, map_mul, B.res_p, hz']
    linear_combination (X ^ B.n * X ^ t' * r : k⟦X⟧) * B.v.mul_inv - hr -
      r * pow_add (X : k⟦X⟧) B.n t'

end SkeinStructure.PlaneCurve.Gluing
