/-
Products and twisted products over annuli, bands and planar pieces of the space of fibres.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertSphere.PuncturedProduct
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.Bundle

/-!
# Products over pieces of the space of fibres

Over a band round a two-sided circle of fibres with local products a Seifert fibration is a
product, and over a band round a one-sided circle it is the twisted product, the manifold being
oriented.  Over the plane without finitely many points it is a product.

## Main results

* `Manifold3.SeifertFibration.exists_annulus_param`
* `Manifold3.SeifertFibration.exists_torus_collar`
* `Manifold3.SeifertFibration.exists_mobius_param`
* `Manifold3.SeifertFibration.exists_planar_param`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold

namespace Manifold3

variable {M : Type} [TopologicalSpace M]

/-- A parametrisation of all fibres over a compact piece of the base is a homeomorphism onto
their union. -/
theorem nonempty_homeomorph_preimage_of_param {E B X : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace X] [CompactSpace X] {p : E → B} {f : X → B} (hf : Injective f)
    {P : X × Circle → E} (hP : Continuous P) (hp : ∀ a, p (P a) = f a.1)
    (hinj : ∀ x, Injective fun v => P (x, v)) (hsurj : ∀ x m, p m = f x → ∃ v, P (x, v) = m) :
    Nonempty (X × Circle ≃ₜ ↥(p ⁻¹' range f)) := by
  let h : X × Circle → ↥(p ⁻¹' range f) := fun a => ⟨P a, a.1, (hp a).symm⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h ⟨?_, ?_⟩)
    (hP.subtype_mk _)⟩
  · rintro ⟨x, v⟩ ⟨x', v'⟩ hxx
    have h' : P (x, v) = P (x', v') := congrArg Subtype.val hxx
    obtain rfl : x = x' := hf (by rw [← hp (x, v), h', hp])
    exact Prod.ext rfl (hinj x h')
  · rintro ⟨m, x, hx⟩
    obtain ⟨v, hv⟩ := hsurj x m hx.symm
    exact ⟨(x, v), Subtype.ext hv⟩

variable (S : SeifertFibration M)

/-- The map of the reals onto the interval `(-1/4, 1/4)` used for small loops. -/
private def shrink (y : ℝ) : ℝ := y / (4 * (1 + |y|))

private theorem continuous_shrink : Continuous shrink :=
  continuous_id.div (by fun_prop) fun y => by positivity

private theorem shrink_neg (y : ℝ) : shrink (-y) = -shrink y := by simp [shrink, neg_div]

private theorem abs_shrink (y : ℝ) : |shrink y| < 1 / 4 := by
  rw [shrink, abs_div, abs_of_pos (show 0 < 4 * (1 + |y|) by positivity),
    div_lt_iff₀ (by positivity)]
  linarith

private theorem shrink_injective : Injective shrink := by
  intro y z h
  simp only [shrink, div_eq_div_iff (show 4 * (1 + |y|) ≠ 0 by positivity)
    (show 4 * (1 + |z|) ≠ 0 by positivity)] at h
  rcases le_total 0 y with hy | hy <;> rcases le_total 0 z with hz | hz <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hy, hz] at h <;> nlinarith

private theorem shrink_eq_of_exp_eq {c : ℝ} (hc : 1 ≤ c) {x y : ℝ} (hxy : |x| < 1 / 4)
    (hy : |y| < 1 / 4) (h : Circle.exp (c * x) = Circle.exp (c * y)) (hcπ : c ≤ 4 * Real.pi) :
    x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 := abs_lt.1 hxy
  have h2 := abs_lt.1 hy
  have h3 : |(m : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    have : |(m : ℝ) * (2 * Real.pi)| < 1 * (2 * Real.pi) := by
      rw [show (m : ℝ) * (2 * Real.pi) = c * (x - y) by linarith, abs_mul,
        abs_of_pos (by linarith : 0 < c)]
      calc c * |x - y| < c * (1 / 2) := by
            refine mul_lt_mul_of_pos_left ?_ (by linarith)
            rw [abs_lt]; constructor <;> linarith
        _ ≤ 1 * (2 * Real.pi) := by linarith
    rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at this
  have h4 : |m| < 1 := by
    exact_mod_cast (lt_of_mul_lt_mul_right h3 (by positivity) : |(m : ℝ)| < 1)
  obtain rfl : m = 0 := Int.abs_lt_one_iff.1 h4
  rw [Int.cast_zero, zero_mul, add_zero] at hm
  exact mul_left_cancel₀ (by linarith : c ≠ 0) hm

/-- A loop of embedded cells in the interior does not come back reflected. -/
private theorem false_of_reflected_interior (hMo : IsOrientableManifold M) (F : unitInterval × EuclideanSpace ℝ (Fin 3) → M)
    (hF : Continuous F) (hint : ∀ a, F a ∉ TopManifold.boundary 3 M)
    (hinj : ∀ u, Injective fun x => F (u, x)) (i : Fin 3)
    (hloop : ∀ x, F (1, x) = F (0, SphereDegree.coordReflection i x)) : False := by
  obtain ⟨N, _, _, _, _, o, ι, hι, hr⟩ := exists_oriented_interior hMo
  let G : unitInterval × EuclideanSpace ℝ (Fin 3) → N := fun a =>
    hι.isEmbedding.toHomeomorph.symm ⟨F a, hr ▸ hint a⟩
  have hG : ∀ a, ι (G a) = F a := fun a =>
    congrArg Subtype.val (hι.isEmbedding.toHomeomorph.apply_symm_apply ⟨F a, hr ▸ hint a⟩)
  refine o.false_of_reflected_loop G
    (hι.isEmbedding.toHomeomorph.symm.continuous.comp (hF.subtype_mk _))
    (fun u x y h => hinj u (show F (u, x) = F (u, y) by rw [← hG, ← hG]; exact congrArg ι h))
    (SphereDegree.coordReflection i).toLinearIsometry.toContinuousLinearMap
    (lt_of_eq_of_lt (SphereDegree.det_coordReflection i) (by norm_num)) fun x => hι.injective ?_
  rw [hG, hG]
  exact hloop x

/-- Over an annulus of fibres with local products, part of which is embedded in the interior, the
fibration is a product. -/
theorem SeifertFibration.exists_annulus_param {w : Circle × ℝ → Quotient S.fibres}
    (hw : Continuous w)
    (htriv : ∀ z, ∃ A ∈ 𝓝 (w z), ∃ (Φ : M × Quotient S.fibres → Circle)
      (Ψ : Quotient S.fibres × Circle → M), IsTrivialPullback S.fibreMk id A Φ Ψ)
    {a b : ℝ} (hab : a < b) (hinj : InjOn w (univ ×ˢ Ioo a b))
    (hint : ∀ x, S.fibreMk x ∈ w '' (univ ×ˢ Ioo a b) → x ∉ TopManifold.boundary 3 M) :
    ∃ P : (Circle × ℝ) × Circle → M, Continuous P ∧ (∀ q, S.fibreMk (P q) = w q.1) ∧
      (∀ z, Injective fun v => P (z, v)) ∧ ∀ z x, S.fibreMk x = w z → ∃ v, P (z, v) = x := by
  let f : ℝ × ℝ → Quotient S.fibres := fun c => w (Circle.exp (2 * Real.pi * c.1), c.2)
  have hf : Continuous f := hw.comp
    ((Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).prodMk continuous_snd)
  have hper : ∀ s t, f (s + 1, t) = f (s, t) := fun s t => by simp [f, mul_add, Circle.exp_add]
  obtain ⟨J, P, hJ, hPc, hPp, hPJ, hPi, hPs⟩ := exists_twisted_param (p := S.fibreMk) hper
    fun c => by
      obtain ⟨A, hA, Φ, Ψ, h⟩ := htriv (Circle.exp (2 * Real.pi * c.1), c.2)
      exact ⟨_, hf.continuousAt.preimage_mem_nhds hA, _, _, h.comp hf⟩
  rcases hJ with rfl | rfl
  · obtain ⟨e, hec, hee⟩ := exists_descend_annulus hPc hPJ
    have key : ∀ z : Circle × ℝ, ∃ c : ℝ × ℝ, f c = w z ∧ ∀ v, e (z, v) = P (c, v) := by
      rintro ⟨u, t⟩
      obtain ⟨x, rfl⟩ := Circle.exp_surjective u
      refine ⟨(x / (2 * Real.pi), t), ?_, fun v => ?_⟩
      · simp only [f]; rw [show 2 * Real.pi * (x / (2 * Real.pi)) = x by field_simp]
      · rw [← hee, show 2 * Real.pi * (x / (2 * Real.pi)) = x by field_simp]
    refine ⟨e, hec, fun q => ?_, fun z v v' hv => ?_, fun z x hx => ?_⟩
    · obtain ⟨c, h1, h2⟩ := key q.1
      rw [show q = (q.1, q.2) from rfl, h2, hPp, h1]
    · obtain ⟨c, -, h2⟩ := key z
      simp only [h2] at hv
      exact hPi c hv
    · obtain ⟨c, h1, h2⟩ := key z
      obtain ⟨v, hv⟩ := hPs c x (hx.trans h1.symm)
      exact ⟨v, (h2 v).trans hv⟩
  · exfalso
    let m : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => (a + b) / 2 + (b - a) * shrink (x 1)
    have hm : ∀ x, m x ∈ Ioo a b := fun x => by
      have h := abs_lt.1 (abs_shrink (x 1))
      constructor <;> simp only [m] <;> nlinarith
    let F : unitInterval × EuclideanSpace ℝ (Fin 3) → M := fun c =>
      P (((c.1 : ℝ) + shrink (c.2 0), m c.2), Circle.exp (shrink (c.2 2)))
    have hsc := continuous_shrink
    refine false_of_reflected_interior S.isOrientableManifold F (hPc.comp (by fun_prop))
      (fun c => hint _ ⟨_, ⟨trivial, hm c.2⟩, (hPp _).symm⟩) (fun u x y h => ?_) 2 fun x => ?_
    · have h0 := congrArg S.fibreMk h
      simp only [F] at h0 h
      rw [hPp, hPp] at h0
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinj ⟨trivial, hm x⟩ ⟨trivial, hm y⟩ h0)
      simp only [mul_add, Circle.exp_add, mul_right_inj] at h1
      have e0 : x 0 = y 0 := shrink_injective (shrink_eq_of_exp_eq
        (by linarith [Real.two_le_pi]) (abs_shrink _) (abs_shrink _) h1
        (by linarith [Real.pi_pos]))
      have e1 : x 1 = y 1 := shrink_injective (mul_left_cancel₀ (sub_ne_zero.2 hab.ne')
        (add_left_cancel h2))
      simp only [m, e0, e1] at h
      have e2 : x 2 = y 2 := shrink_injective (shrink_eq_of_exp_eq le_rfl (abs_shrink _)
        (abs_shrink _) (by simpa using hPi _ h) (by linarith [Real.two_le_pi]))
      ext i
      fin_cases i <;> assumption
    · simp only [F, m, SphereDegree.coordReflection_apply, Set.Icc.coe_zero, Set.Icc.coe_one,
        if_neg (show ¬(0 : Fin 3) = 2 by decide), if_neg (show ¬(1 : Fin 3) = 2 by decide),
        if_true, zero_add, shrink_neg, Circle.exp_neg]
      rw [add_comm (1 : ℝ), hPJ]

/-- Over an embedded band of fibres with local products in the interior there is a collar of a
torus made of fibres. -/
theorem SeifertFibration.exists_torus_collar {w : Circle × ℝ → Quotient S.fibres}
    (hw : IsOpenEmbedding w)
    (htriv : ∀ z, ∃ A ∈ 𝓝 (w z), ∃ (Φ : M × Quotient S.fibres → Circle)
      (Ψ : Quotient S.fibres × Circle → M), IsTrivialPullback S.fibreMk id A Φ Ψ)
    (hint : ∀ x, S.fibreMk x ∈ range w → x ∉ TopManifold.boundary 3 M) :
    ∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧
      (∀ q, S.fibreMk (c q) = w (q.1.1, q.2)) ∧
      ∀ I : Set ℝ, c '' {q | q.2 ∈ I} = S.fibreMk ⁻¹' (w '' {z | z.2 ∈ I}) := by
  have := S.isOrientableManifold.t2Space
  obtain ⟨P, hPc, hPp, hPi, hPs⟩ := S.exists_annulus_param hw.continuous htriv (a := -1) (b := 1)
    (by norm_num) hw.injective.injOn fun x hx => hint x (image_subset_range _ _ hx)
  obtain ⟨hP, -⟩ := isOpenEmbedding_of_comp_eq S.continuous_fibreMk hw hPc hPp hPi hPs
  let r : (Circle × Circle) × ℝ ≃ₜ (Circle × ℝ) × Circle :=
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨P ∘ r, hP.comp r.isOpenEmbedding, fun q => hPp _, fun I => ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, hq, (hPp _).symm⟩
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨v, hv⟩ := hPs z x hzx.symm
    exact ⟨((z.1, v), z.2), hz, hv⟩

/-- Over a band round a one-sided circle of fibres with local products in the interior the
fibration is the twisted product. -/
theorem SeifertFibration.exists_mobius_param {μ : Circle × ℝ → Quotient S.fibres}
    (hμ : Continuous μ) (hflip : ∀ u t, μ (-u, -t) = μ (u, t))
    (htriv : ∀ z, ∃ A ∈ 𝓝 (μ z), ∃ (Φ : M × Quotient S.fibres → Circle)
      (Ψ : Quotient S.fibres × Circle → M), IsTrivialPullback S.fibreMk id A Φ Ψ)
    {ε : ℝ} (hε : 0 < ε)
    (hinj : ∀ z z', |z.2| < ε → |z'.2| < ε → μ z = μ z' → z' = z ∨ z' = (-z.1, -z.2))
    (hint : ∀ x z, |z.2| < ε → S.fibreMk x = μ z → x ∉ TopManifold.boundary 3 M) :
    ∃ P : (Circle × ℝ) × Circle → M, Continuous P ∧ (∀ q, S.fibreMk (P q) = μ q.1) ∧
      (∀ u t v, P ((-u, -t), v⁻¹) = P ((u, t), v)) ∧
      (∀ z, Injective fun v => P (z, v)) ∧ ∀ z x, S.fibreMk x = μ z → ∃ v, P (z, v) = x := by
  let f : ℝ × ℝ → Quotient S.fibres := fun c => μ (Circle.exp (Real.pi * c.1), c.2)
  have hf : Continuous f := hμ.comp
    ((Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).prodMk continuous_snd)
  have hπ : ∀ s : ℝ, Circle.exp (Real.pi * (s + 1)) = -Circle.exp (Real.pi * s) := fun s => by
    ext
    simp [mul_add, Circle.exp_add]
  have hper : ∀ s t, f (s + 1, -t) = f (s, t) := fun s t => by simp only [f, hπ, hflip]
  obtain ⟨J, P, hJ, hPc, hPp, hPJ, hPi, hPs⟩ :=
    exists_twisted_param_involutive (p := S.fibreMk) continuous_neg neg_neg hper fun c => by
      obtain ⟨A, hA, Φ, Ψ, h⟩ := htriv (Circle.exp (Real.pi * c.1), c.2)
      exact ⟨_, hf.continuousAt.preimage_mem_nhds hA, _, _, h.comp hf⟩
  rcases hJ with rfl | rfl
  · exfalso
    let m : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ε * shrink (x 1)
    have hm : ∀ x, |m x| < ε := fun x => by
      simp only [m, abs_mul, abs_of_pos hε]
      nlinarith [abs_shrink (x 1)]
    let F : unitInterval × EuclideanSpace ℝ (Fin 3) → M := fun c =>
      P (((c.1 : ℝ) + shrink (c.2 0), m c.2), Circle.exp (shrink (c.2 2)))
    have hsc := continuous_shrink
    refine false_of_reflected_interior S.isOrientableManifold F (hPc.comp (by fun_prop))
      (fun c => hint _ _ (hm c.2) (hPp _)) (fun u x y h => ?_) 1 fun x => ?_
    · have h0 := congrArg S.fibreMk h
      simp only [F] at h0 h
      rw [hPp, hPp] at h0
      rcases hinj _ _ (hm x) (hm y) h0 with h1 | h1
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h1
        simp only [mul_add, Circle.exp_add, mul_right_inj] at h1
        have e0 : x 0 = y 0 := (shrink_injective (shrink_eq_of_exp_eq
          (by linarith [Real.two_le_pi]) (abs_shrink _) (abs_shrink _) h1
          (by linarith [Real.pi_pos]))).symm
        have e1 : x 1 = y 1 := (shrink_injective (mul_left_cancel₀ hε.ne' h2)).symm
        simp only [m, e0, e1] at h
        have e2 : x 2 = y 2 := shrink_injective (shrink_eq_of_exp_eq le_rfl (abs_shrink _)
          (abs_shrink _) (by simpa using hPi _ h) (by linarith [Real.two_le_pi]))
        ext i
        fin_cases i <;> assumption
      · exfalso
        have h3 := congrArg Prod.fst h1
        simp only [mul_add, Circle.exp_add] at h3
        have h4 : Circle.exp (Real.pi * shrink (y 0)) =
            Circle.exp (Real.pi * shrink (x 0) + Real.pi) := by
          refine mul_left_cancel (a := Circle.exp (Real.pi * (u : ℝ))) ?_
          rw [h3, Circle.exp_add]
          ext
          simp
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h4
        have h5 : shrink (y 0) - shrink (x 0) = 2 * n + 1 := by
          refine mul_left_cancel₀ Real.pi_ne_zero ?_
          linarith
        have ha := abs_lt.1 (abs_shrink (x 0))
        have hb := abs_lt.1 (abs_shrink (y 0))
        rcases le_or_gt 0 n with hn0 | hn0
        · have : (0 : ℝ) ≤ n := Int.cast_nonneg hn0
          linarith
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
          linarith
    · simp only [F, m, SphereDegree.coordReflection_apply, Set.Icc.coe_zero, Set.Icc.coe_one,
        if_neg (show ¬(0 : Fin 3) = 1 by decide), if_neg (show ¬(2 : Fin 3) = 1 by decide),
        if_true, zero_add, shrink_neg, mul_neg]
      rw [add_comm (1 : ℝ)]
      conv_lhs => rw [← neg_neg (ε * shrink (x 1))]
      exact hPJ _ _ _
  · obtain ⟨e, hec, hee⟩ := exists_descend_annulus
      (P := fun x => P ((2 * x.1.1, x.1.2), x.2)) (hPc.comp (by fun_prop)) fun s t v => by
        show P ((2 * (s + 1), t), v) = P ((2 * s, t), v)
        rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring, ← neg_neg t, hPJ, hPJ, neg_neg]
        simp only [inv_inv]
    have heP : ∀ s t v, e ((Circle.exp (Real.pi * s), t), v) = P ((s, t), v) := fun s t v => by
      have := hee (s / 2) t v
      rwa [show 2 * Real.pi * (s / 2) = Real.pi * s by ring,
        show 2 * (s / 2) = s by ring] at this
    have hsurj : ∀ u : Circle, ∃ s, Circle.exp (Real.pi * s) = u := fun u => by
      obtain ⟨x, rfl⟩ := Circle.exp_surjective u
      exact ⟨x / Real.pi, by field_simp⟩
    refine ⟨e, hec, ?_, fun u t v => ?_, ?_, ?_⟩
    · rintro ⟨⟨u, t⟩, v⟩
      obtain ⟨s, rfl⟩ := hsurj u
      rw [heP, hPp]
    · obtain ⟨s, rfl⟩ := hsurj u
      rw [← hπ, heP, heP, hPJ]
      simp only [inv_inv]
    · rintro ⟨u, t⟩ v v' hv
      obtain ⟨s, rfl⟩ := hsurj u
      simp only [heP] at hv
      exact hPi _ hv
    · rintro ⟨u, t⟩ x hx
      obtain ⟨s, rfl⟩ := hsurj u
      obtain ⟨v, hv⟩ := hPs (s, t) x hx
      exact ⟨v, (heP s t v).trans hv⟩

/-- Over a copy of the plane without finitely many points, with local products in the interior,
the fibration is a product. -/
theorem SeifertFibration.exists_planar_param {n : ℕ}
    {g : Canon.AxisPunctures.complement n → Quotient S.fibres} (hgc : Continuous g)
    (hgi : Injective g)
    (htriv : ∀ z, ∃ A ∈ 𝓝 (g z), ∃ (Φ : M × Quotient S.fibres → Circle)
      (Ψ : Quotient S.fibres × Circle → M), IsTrivialPullback S.fibreMk id A Φ Ψ)
    (hint : ∀ x, S.fibreMk x ∈ range g → x ∉ TopManifold.boundary 3 M) :
    ∃ P : Canon.AxisPunctures.complement n × Circle → M, Continuous P ∧
      (∀ q, S.fibreMk (P q) = g q.1) ∧ (∀ z, Injective fun v => P (z, v)) ∧
      ∀ z x, S.fibreMk x = g z → ∃ v, P (z, v) = x := by
  obtain ⟨N, _, _, _, _, o, ι, hι, hr⟩ := exists_oriented_interior S.isOrientableManifold
  have hmem : ∀ x, x ∉ TopManifold.boundary 3 M → x ∈ range ι := fun x hx => hr.symm ▸ hx
  have : Nonempty N := by
    obtain ⟨x, hx⟩ := S.fibreMk_surjective
      (g ⟨Complex.I, Canon.AxisPunctures.mem_complement_of_im_ne_zero (by simp)⟩)
    exact ⟨(hmem x (hint x ⟨_, hx.symm⟩)).choose⟩
  obtain ⟨Φ', Ψ', h⟩ := exists_isTrivialPullback_compl_nat (p := S.fibreMk ∘ ι) o n hgi fun z => by
    obtain ⟨A, hA, Φ, Ψ, h⟩ := htriv z
    have h' := h.comp hgc
    have hN : ∀ q : Canon.AxisPunctures.complement n × Circle, q.1 ∈ g ⁻¹' A →
        ι (invFun ι (Ψ (g q.1, q.2))) = Ψ (g q.1, q.2) := fun q hq =>
      invFun_eq (hmem _ (hint _ ⟨q.1, (h'.proj_param _ hq q.2).symm⟩))
    refine ⟨g ⁻¹' A, hgc.continuousAt.preimage_mem_nhds hA, fun x => Φ (ι x.1, g x.2),
      fun q => invFun ι (Ψ (g q.1, q.2)), ?_, ?_, ?_, ?_, ?_⟩
    · exact h'.continuousOn_coord.comp
        ((hι.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn fun x hx => hx
    · rw [continuousOn_iff_continuous_domRestrict, hι.isEmbedding.continuous_iff]
      exact (h'.continuousOn_param.domRestrict).congr fun q => (hN q.1 q.2.1).symm
    · exact fun b hb v => (congrArg S.fibreMk (hN (b, v) hb)).trans (h'.proj_param b hb v)
    · intro b hb v
      show Φ (ι (invFun ι (Ψ (g b, v))), g b) = v
      rw [hN (b, v) hb]
      exact h'.coord_param b hb v
    · intro x b hb hx
      refine hι.injective ((hN (b, _) hb).trans ?_)
      exact h'.param_coord (ι x) b hb hx
  refine ⟨fun q => ι (Ψ' q), hι.continuous.comp ?_, fun q => h.proj_param q.1 (mem_univ _) q.2,
    fun z v v' hv => ?_, fun z x hx => ?_⟩
  · rw [← continuousOn_univ, ← univ_prod_univ]
    exact h.continuousOn_param
  · have := congrArg (fun y => Φ' (y, z)) (hι.injective hv)
    simpa only [h.coord_param _ (mem_univ _)] using this
  · obtain ⟨y, rfl⟩ := hmem x (hint x ⟨z, hx.symm⟩)
    exact ⟨_, congrArg ι (h.param_coord y z (mem_univ _) hx)⟩

end Manifold3

end
