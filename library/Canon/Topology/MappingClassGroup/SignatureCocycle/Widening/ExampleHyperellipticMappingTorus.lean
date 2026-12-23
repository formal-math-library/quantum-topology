import Canon.Topology.MappingClassGroup.SignatureCocycle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.AddCircle.Real

open Set Topology Real

noncomputable section

namespace MappingClassGroup.SignatureCocycleWidening.HyperellipticMappingTorus

/-- The hyperelliptic involution `−1` of the torus `T² = ℝ² / ℤ²`, `(x, y) ↦ (−x, −y)`: the
linear action of `τ = −I ∈ SL(2, ℤ)`, as a self-homeomorphism.
See more: ours (the monodromy of the example; BDSV §7.5 defines `M_τ` for `τ ∈ SL(2, ℤ)` acting on
the torus).
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
def negOne : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₜ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
    where
  toFun p := (-p.1, -p.2)
  invFun p := (-p.1, -p.2)
  left_inv p := Prod.ext (neg_neg p.1) (neg_neg p.2)
  right_inv p := Prod.ext (neg_neg p.1) (neg_neg p.2)
  continuous_toFun := continuous_fst.neg.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.neg.prodMk continuous_snd.neg

/-- At `x = 1/4 ∈ ℝ / ℤ`, `sin (2π x) = 1`: the point `1/4` goes to `i` on the unit circle.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem im_toCircle_quarter :
    ((AddCircle.toCircle ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ).im = 1 := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have h : 2 * π / 1 * (1 / 4) = π / 2 := by ring
  rw [h, Real.sin_pi_div_two]

/-- The height `((x, y), t) ↦ sin (2π x) · cos (π t)` on `T² × [0, 1]`.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
def height (p : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) × unitInterval) : ℝ :=
  ((AddCircle.toCircle p.1.1 : Circle) : ℂ).im * Real.cos (π * (p.2 : ℝ))

/-- The height is continuous.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem continuous_height : Continuous height :=
  (Complex.continuous_im.comp (continuous_subtype_val.comp
      (AddCircle.continuous_toCircle.comp (continuous_fst.comp continuous_fst)))).mul
    (Real.continuous_cos.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))

/-- The height respects the gluing `(x, 0) ∼ (−x, 1)` of the mapping torus of `−1`: at the
gluing `sin (2π x)` and `cos (π t)` both change sign.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem height_glue (p q : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) × unitInterval)
    (h : p.2 = 0 ∧ q.2 = 1 ∧ q.1 = negOne p.1) : height p = height q := by
  obtain ⟨ht, hs, hq⟩ := h
  unfold height
  rw [ht, hs, hq]
  change ((AddCircle.toCircle p.1.1 : Circle) : ℂ).im * Real.cos (π * 0) =
    ((AddCircle.toCircle (-p.1.1) : Circle) : ℂ).im * Real.cos (π * 1)
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, Complex.conj_im, mul_zero, Real.cos_zero,
    mul_one, mul_one π, Real.cos_pi]
  ring

/-- The height on the mapping torus `M_{−1}` of the torus, `[(x, y), t] ↦ sin (2π x) · cos (π t)`.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
def heightOn : negOne.MappingTorus → ℝ :=
  Quot.lift height height_glue

/-- The height on `M_{−1}` is continuous for the quotient topology.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem continuous_heightOn : Continuous heightOn :=
  continuous_quot_lift _ continuous_height

/-- Non-degenerate: in the torus bundle `M_{−1}` (`τ = −I`), the two ends `((1/4, 0), 0)` and
`((1/4, 0), 1)` of the fibre over `(1/4, 0)` are distinct points (the height takes the values `1`
and `−1` there), whereas in the mapping torus of the identity of the same torus they are one
point.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem fibre_ends_ne_refl_ends_eq :
    (Quot.mk _ ((((1 / 4 : ℝ) : AddCircle (1 : ℝ)), 0), 0) : negOne.MappingTorus) ≠
        Quot.mk _ ((((1 / 4 : ℝ) : AddCircle (1 : ℝ)), 0), 1) ∧
      (Quot.mk _ ((((1 / 4 : ℝ) : AddCircle (1 : ℝ)), 0), 0) :
          (Homeomorph.refl (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))).MappingTorus) =
        Quot.mk _ ((((1 / 4 : ℝ) : AddCircle (1 : ℝ)), 0), 1) := by
  refine ⟨fun h => ?_, Quot.sound ⟨rfl, rfl, rfl⟩⟩
  have := congrArg heightOn h
  change ((AddCircle.toCircle ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ).im *
      Real.cos (π * 0) =
    ((AddCircle.toCircle ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ).im *
      Real.cos (π * 1) at this
  rw [im_toCircle_quarter, mul_zero, Real.cos_zero, mul_one, mul_one π, Real.cos_pi] at this
  norm_num at this

/-- The monodromy is not the identity: `−1` moves the point `(1/4, 0)` of the torus.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem negOne_ne_refl : negOne ≠ Homeomorph.refl (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := by
  intro h
  have := congrArg (fun g : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₜ
      (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) =>
    ((AddCircle.toCircle (g (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), 0)).1 : Circle) : ℂ).im) h
  change ((AddCircle.toCircle (-((1 / 4 : ℝ) : AddCircle (1 : ℝ))) : Circle) : ℂ).im =
    ((AddCircle.toCircle ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ).im at this
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, Complex.conj_im, im_toCircle_quarter] at this
  norm_num at this

/-- The coordinate `(x, t) ↦ (x, t mod 1)` of `X × [0, 1]` in `X × ℝ / ℤ`.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
def reflCoord {X : Type*} [TopologicalSpace X] (p : X × unitInterval) : X × AddCircle (1 : ℝ) :=
  (p.1, ((p.2 : ℝ) : AddCircle (1 : ℝ)))

/-- The coordinate `(x, t) ↦ (x, t mod 1)` is continuous.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem continuous_reflCoord {X : Type*} [TopologicalSpace X] :
    Continuous (reflCoord (X := X)) :=
  continuous_fst.prodMk
    ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp continuous_snd))

/-- The coordinate respects the gluing `(x, 0) ∼ (x, 1)` of the mapping torus of the identity.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem reflCoord_glue {X : Type*} [TopologicalSpace X] (p q : X × unitInterval)
    (h : p.2 = 0 ∧ q.2 = 1 ∧ q.1 = Homeomorph.refl X p.1) : reflCoord p = reflCoord q := by
  obtain ⟨ht, hs, hq⟩ := h
  unfold reflCoord
  rw [ht, hs, hq]
  refine Prod.ext rfl ?_
  change ((0 : ℝ) : AddCircle (1 : ℝ)) = ((1 : ℝ) : AddCircle (1 : ℝ))
  rw [AddCircle.coe_period]
  exact QuotientAddGroup.mk_zero _

/-- The map `M_id → X × ℝ / ℤ`, `[(x, t)] ↦ (x, t mod 1)`, on the mapping torus of the identity.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
def reflToProd {X : Type*} [TopologicalSpace X] :
    (Homeomorph.refl X).MappingTorus → X × AddCircle (1 : ℝ) :=
  Quot.lift reflCoord reflCoord_glue

/-- The map `M_id → X × ℝ / ℤ` is continuous for the quotient topology.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem continuous_reflToProd {X : Type*} [TopologicalSpace X] :
    Continuous (reflToProd (X := X)) :=
  continuous_quot_lift _ continuous_reflCoord

/-- The map `M_id → X × ℝ / ℤ` is injective: two points of `X × [0, 1]` with the same image
are equal or are the two ends `(x, 0)`, `(x, 1)` that the gluing identifies.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem reflToProd_injective {X : Type*} [TopologicalSpace X] :
    Function.Injective (reflToProd (X := X)) := by
  intro a b hab
  induction a using Quot.ind with | mk p => ?_
  induction b using Quot.ind with | mk q => ?_
  obtain ⟨x, t⟩ := p
  obtain ⟨y, s⟩ := q
  change (x, ((t : ℝ) : AddCircle (1 : ℝ))) = (y, ((s : ℝ) : AddCircle (1 : ℝ))) at hab
  obtain ⟨hxy, hts⟩ := Prod.mk.inj hab
  subst hxy
  have h0 : (((t : ℝ) - s : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.2 hts
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
  rw [zsmul_eq_mul, mul_one] at hn
  have ht := t.2
  have hs := s.2
  simp only [Set.mem_Icc] at ht hs
  have hn1 : (n : ℝ) ≤ 1 := by linarith
  have hn2 : (-1 : ℝ) ≤ n := by linarith
  have hn1' : n ≤ 1 := by exact_mod_cast hn1
  have hn2' : -1 ≤ n := by exact_mod_cast hn2
  have hn3 : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases hn3 with rfl | rfl | rfl
  · simp only [Int.cast_neg, Int.cast_one] at hn
    have h1 : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith)
    have h2 : s = 1 := Subtype.ext (by change (s : ℝ) = 1; linarith)
    exact Quot.sound ⟨h1, h2, rfl⟩
  · simp only [Int.cast_zero] at hn
    have hts' : t = s := Subtype.ext (by linarith)
    rw [hts']
  · simp only [Int.cast_one] at hn
    have h1 : t = 1 := Subtype.ext (by change (t : ℝ) = 1; linarith)
    have h2 : s = 0 := Subtype.ext (by change (s : ℝ) = 0; linarith)
    exact (Quot.sound ⟨h2, h1, rfl⟩).symm

/-- The map `M_id → X × ℝ / ℤ` is surjective: `(x, r mod 1)` is the image of `(x, r')` with
`r' ∈ [0, 1)` the representative of `r`.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem reflToProd_surjective {X : Type*} [TopologicalSpace X] :
    Function.Surjective (reflToProd (X := X)) := by
  rintro ⟨x, y⟩
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hr := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 r
  have hx : ((toIcoMod (one_pos : (0 : ℝ) < 1) 0 r : ℝ) : AddCircle (1 : ℝ)) =
      (r : AddCircle (1 : ℝ)) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨-toIcoDiv (one_pos : (0 : ℝ) < 1) 0 r, by rw [toIcoMod_sub_self, neg_smul]⟩
  simp only [Set.mem_Ico, zero_add] at hr
  refine ⟨Quot.mk _ (x, ⟨toIcoMod (one_pos : (0 : ℝ) < 1) 0 r, hr.1, hr.2.le⟩), ?_⟩
  change (x, ((toIcoMod (one_pos : (0 : ℝ) < 1) 0 r : ℝ) : AddCircle (1 : ℝ))) =
    (x, (r : AddCircle (1 : ℝ)))
  rw [hx]

/-- The map `M_id → X × ℝ / ℤ` as a bijection.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
def reflEquiv {X : Type*} [TopologicalSpace X] :
    (Homeomorph.refl X).MappingTorus ≃ X × AddCircle (1 : ℝ) :=
  Equiv.ofBijective reflToProd ⟨reflToProd_injective, reflToProd_surjective⟩

/-- For `X` compact Hausdorff, the mapping torus of the identity is the product with a circle:
`M_id ≃ₜ X × ℝ / ℤ` (a continuous bijection from a compact space onto a Hausdorff one).
See more: ours (the standard computation `M_id = X × S¹`).
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
def reflHomeomorph {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (Homeomorph.refl X).MappingTorus ≃ₜ X × AddCircle (1 : ℝ) :=
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  Continuous.homeoOfEquivCompactToT2 (f := reflEquiv) continuous_reflToProd

/-- At the torus: the mapping torus of the identity of `T² = ℝ² / ℤ²` is the 3-torus
`T² × ℝ / ℤ` (the torus bundle `M_τ` at `τ = I`).
See more: ours (the standard computation `M_id = X × S¹`, at `X = T²`).
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
def torusReflHomeomorph :
    (Homeomorph.refl (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))).MappingTorus ≃ₜ
      (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) × AddCircle (1 : ℝ) :=
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  reflHomeomorph

end MappingClassGroup.SignatureCocycleWidening.HyperellipticMappingTorus
