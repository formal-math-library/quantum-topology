/-
The manifold over a Möbius band of regular fibres, cut along two tori.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.BandFoldDiscs
import Canon.Lemmas.Manifold3.SeifertFibred.BandFoldProduct
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.TopManifold.Basic
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.Products

/-!
# The twisted bundle over a Möbius band

Over a Möbius band of regular fibres a Seifert fibred manifold is the twisted interval bundle over
the Klein bottle.  Its other fibration, over a disc with two singular values, cuts it along two
tori into two solid tori and a pair of pants times the circle.

## Main results

* `Manifold3.SeifertFibration.exists_fold_cut`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold

namespace Manifold3

open BandFold (fold height)

/-- A continuous injective map of finitely many cylinders over tori into the interior of a
3-manifold is an open embedding. -/
theorem isOpenEmbedding_of_torusCylinders {M : Type} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) {N : ℕ}
    {c : (Fin N × (Circle × Circle)) × ℝ → M} (hc : Continuous c) (hi : Injective c)
    (hint : ∀ a, c a ∉ TopManifold.boundary 3 M) : IsOpenEmbedding c := by
  refine .of_continuous_injective_isOpenMap hc hi fun U hU => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨⟨j, u, v⟩, t⟩, hp, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      c ((j, u, v), t) ∈ Φ.source := by
    by_contra h
    exact hint _ ((hM.mem_boundary_iff _).2 h)
  let E : (ℝ × ℝ) × ℝ → (Fin N × (Circle × Circle)) × ℝ := fun z =>
    ((j, u * Circle.exp (Real.arctan z.1.1), v * Circle.exp (Real.arctan z.1.2)), t + z.2)
  have hEc : Continuous E := by fun_prop
  have hexp : ∀ {a b : ℝ}, Circle.exp (Real.arctan a) = Circle.exp (Real.arctan b) → a = b :=
    fun {a b} h => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    obtain rfl : k = 0 := by
      have b1 := Real.arctan_lt_pi_div_two a
      have b2 := Real.neg_pi_div_two_lt_arctan a
      have b3 := Real.arctan_lt_pi_div_two b
      have b4 := Real.neg_pi_div_two_lt_arctan b
      have h5 : ((k : ℤ) : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h6 : (-1 : ℝ) < (k : ℤ) := by nlinarith [Real.pi_pos]
      have h5' : k < 1 := by exact_mod_cast h5
      have h6' : -1 < k := by exact_mod_cast h6
      omega
    exact Real.arctan_injective (by simpa using hk)
  have hEi : Injective E := fun z z' h => by
    simp only [E, Prod.mk.injEq, true_and, mul_right_inj, add_right_inj] at h
    exact Prod.ext (Prod.ext (hexp h.1.1) (hexp h.1.2)) h.2
  have hE0 : E ((0, 0), 0) = ((j, u, v), t) := by simp [E]
  set W : Set ((ℝ × ℝ) × ℝ) := E ⁻¹' (U ∩ c ⁻¹' Φ.source)
  have hW : IsOpen W := (hU.inter (Φ.open_source.preimage hc)).preimage hEc
  have himg : IsOpen ((Φ ∘ c ∘ E) '' W) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) hW
      (Φ.continuousOn.comp (hc.comp hEc).continuousOn fun z hz => hz.2)
      fun z hz z' hz' h => hEi (hi (Φ.injOn hz.2 hz'.2 h))
  have hopen : IsOpen (Φ.symm '' ((Φ ∘ c ∘ E) '' W)) :=
    Φ.isOpen_image_symm_of_subset_target himg (by
      rintro _ ⟨z, hz, rfl⟩
      exact Φ.map_source hz.2)
  refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
  · have h0W : ((0, 0), 0) ∈ W := by
      show E ((0, 0), 0) ∈ U ∩ c ⁻¹' Φ.source
      rw [hE0]
      exact ⟨hp, hΦ⟩
    refine ⟨_, mem_image_of_mem _ h0W, ?_⟩
    show Φ.symm (Φ (c (E ((0, 0), 0)))) = _
    rw [hE0, Φ.left_inv hΦ]
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨E z, hz.1, (Φ.left_inv hz.2).symm⟩

/-- The radii of the collars of the two tori: between `7/32` and `11/32`, and between `1/4` and
`5/16` on the unit interval. -/
private def radius (x : ℝ) : ℝ := 9 / 32 + x / (16 * (1 + |x|))

private theorem continuous_radius : Continuous radius :=
  continuous_const.add (continuous_id.div (by fun_prop) fun x => by positivity)

private theorem radius_mem (x : ℝ) : 7 / 32 < radius x ∧ radius x < 11 / 32 := by
  have h0 : 0 < 16 * (1 + |x|) := by positivity
  have h : |x / (16 * (1 + |x|))| < 1 / 16 := by
    rw [abs_div, abs_of_pos h0, div_lt_iff₀ h0]
    linarith
  constructor <;> (rw [radius]; linarith [abs_lt.1 h])

private theorem radius_strictMono : StrictMono radius := fun x y hxy => by
  have hx : 0 < 16 * (1 + |x|) := by positivity
  have hy : 0 < 16 * (1 + |y|) := by positivity
  rw [radius, radius, add_lt_add_iff_left, div_lt_div_iff₀ hx hy]
  rcases le_total 0 x with h | h <;> rcases le_total 0 y with h' | h' <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h, h'] <;>
    first
      | nlinarith [mul_nonpos_of_nonneg_of_nonpos h h']
      | nlinarith [mul_nonpos_of_nonneg_of_nonpos h' h]
      | nlinarith

private theorem radius_one : radius 1 = 5 / 16 ∧ radius (-1) = 1 / 4 := by
  constructor <;> norm_num [radius]

private theorem exists_radius {r : ℝ} (h1 : 1 / 4 < r) (h2 : r < 5 / 16) :
    ∃ x ∈ Ioo (-1 : ℝ) 1, radius x = r := by
  obtain ⟨x, hx, hxr⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
    continuous_radius.continuousOn (show r ∈ Ioo (radius (-1)) (radius 1) by
      rw [radius_one.1, radius_one.2]; exact ⟨h1, h2⟩)
  exact ⟨x, hx, hxr⟩

/-- Near the singular values the band coordinate is below `3/4`. -/
private theorem abs_div_height_lt {q : ℝ × Circle} (h : Real.cosh q.1 ≤ 2) :
    |q.1 / height q.2| < 3 / 4 := by
  have hh := BandFold.height_pos q.2
  rw [abs_div, abs_of_pos hh, div_lt_iff₀ hh]
  have key : |4 / 3 * q.1| < |height q.2| := by
    rw [← Real.cosh_lt_cosh, BandFold.cosh_height]
    have h1 : Real.cosh (4 / 3 * q.1) ≤ Real.cosh (3 * (q.1 / 2)) := by
      rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_div q.1]
      norm_num
      linarith [abs_nonneg q.1]
    rw [Real.cosh_three_mul] at h1
    have hc := Real.one_le_cosh (q.1 / 2)
    have h2 : Real.cosh (q.1 / 2) ^ 2 ≤ 3 / 2 := by
      have e := Real.cosh_two_mul (q.1 / 2)
      rw [show 2 * (q.1 / 2) = q.1 by ring, Real.sinh_sq] at e
      linarith
    have h3 : Real.cosh (q.1 / 2) ≤ 5 / 4 := by nlinarith
    nlinarith [(BandFold.re_mem q.2).1]
  rw [abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)] at key
  linarith

/-- A closed round disc of radius `2` less two round discs is a pair of pants. -/
private theorem isOfType_two_holes {cc : Fin 2 → ℂ} (h0 : cc 0 = 0)
    (h1 : cc 1 = ((3 / 4 : ℝ) : ℂ)) :
    Surface.IsOfType ↥(closedBall (0 : ℂ) 2 \ ⋃ i, ball (cc i) (5 / 16)) 0 3 0 := by
  let h : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.smulOfNeZero (α := ℂ) ((1 / 2 : ℝ)) (by norm_num)).trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hd : ∀ z w, dist (h z) (h w) = dist z w / 2 := fun z w => by
    show dist (Complex.orthonormalBasisOneI.repr ((1 / 2 : ℝ) • z))
      (Complex.orthonormalBasisOneI.repr ((1 / 2 : ℝ) • w)) = _
    rw [LinearIsometryEquiv.dist_map, dist_smul₀, Real.norm_of_nonneg (by norm_num)]
    ring
  have hz : h 0 = 0 := by simp [h]
  have e : ↥(closedBall (0 : ℂ) 2 \ ⋃ i, ball (cc i) (5 / 16)) ≃ₜ
      ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ⋃ i, ball (h (cc i)) (5 / 32)) :=
    h.subtype fun z => by
      simp only [mem_sdiff, mem_closedBall, mem_iUnion, mem_ball, hd, ← hz, not_exists, not_lt]
      exact and_congr ⟨fun h => by linarith, fun h => by linarith⟩
        (forall_congr' fun i => ⟨fun h => by linarith, fun h => by linarith⟩)
  refine (Surface.isOfType_closedBall_diff_balls _ _ (fun _ => by norm_num) (fun i => ?_)
    fun i j hij => ?_).of_homeomorph e.symm
  · intro y hy
    rw [mem_ball, ← hz]
    have h2 : dist (h (cc i)) (h 0) ≤ 3 / 8 := by
      rw [hd, dist_zero_right]
      fin_cases i
      · simp [h0]; norm_num
      · simp [h1]; norm_num
    linarith [dist_triangle y (h (cc i)) (h 0), mem_closedBall.1 hy]
  · refine closedBall_disjoint_closedBall ?_
    rw [hd, dist_eq_norm]
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

variable {M : Type} [TopologicalSpace M] (S : SeifertFibration M)

/-- **The piece over a Möbius band.**  Two tori, whose collars lie over the inner part of the
band, cut the manifold over the closed band into solid tori and pants times the circle. -/
theorem SeifertFibration.exists_fold_cut {μ : Circle × ℝ → Quotient S.fibres}
    (hμ : Continuous μ) (hflip : ∀ u t, μ (-u, -t) = μ (u, t))
    (htriv : ∀ z, ∃ A ∈ 𝓝 (μ z), ∃ (Φ : M × Quotient S.fibres → Circle)
      (Ψ : Quotient S.fibres × Circle → M), IsTrivialPullback S.fibreMk id A Φ Ψ)
    (hinj : ∀ z z', |z.2| < 3 → |z'.2| < 3 → μ z = μ z' → z' = z ∨ z' = (-z.1, -z.2))
    (hint : ∀ x z, |z.2| < 3 → S.fibreMk x = μ z → x ∉ TopManifold.boundary 3 M)
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    ∃ (c : (Fin 2 × (Circle × Circle)) × ℝ → M) (V : Fin 3 → Set M), IsOpenEmbedding c ∧
      (∀ a, ∃ z : Circle × ℝ, |z.2| < 3 / 4 ∧ S.fibreMk (c a) = μ z) ∧
      (∀ i, IsClosed (V i)) ∧ (Pairwise fun i j => Disjoint (V i) (V j)) ∧
      ⋃ i, V i = S.fibreMk ⁻¹' (μ '' {z | |z.2| ≤ 1}) \ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ∧
      ∀ i, ∃ (Z : Set ℂ) (k : ℕ), Surface.IsOfType ↥Z 0 (k + 1) 0 ∧
        Nonempty (↥(V i) ≃ₜ ↥Z × Circle) := by
  have := S.isOrientableManifold.t2Space
  obtain ⟨P, hPc, hPp, hPflip, hPi, hPs⟩ :=
    S.exists_mobius_param hμ hflip htriv three_pos hinj hint
  let Θ : Circle × (ℝ × Circle) → M := fun x => P ((x.1, x.2.1 / height x.2.2), x.2.2)
  have hΘc : Continuous Θ := by
    refine hPc.comp ((continuous_fst.prodMk ?_).prodMk (continuous_snd.comp continuous_snd))
    exact (continuous_fst.comp continuous_snd).div
      (BandFold.continuous_height.comp (continuous_snd.comp continuous_snd))
      fun x => (BandFold.height_pos _).ne'
  have hΘp : ∀ x, S.fibreMk (Θ x) = μ (x.1, x.2.1 / height x.2.2) := fun x => hPp _
  have hΘt : ∀ x : ℝ × Circle, ‖fold x‖ ≤ 2 → |x.1 / height x.2| < 3 := fun x hx => by
    rw [abs_div, abs_of_pos (BandFold.height_pos _), div_lt_iff₀ (BandFold.height_pos _)]
    linarith [(BandFold.norm_fold_le_two_iff x).1 hx, BandFold.height_pos x.2]
  have hΘflip : ∀ σ x, Θ (-σ, BandFold.flip x) = Θ (σ, x) := fun σ x => by
    simp only [Θ, BandFold.flip, BandFold.height_inv, neg_div, hPflip]
  have hΘ : ∀ x y : Circle × (ℝ × Circle), ‖fold x.2‖ ≤ 2 → ‖fold y.2‖ ≤ 2 →
      (Θ x = Θ y ↔ y = x ∨ y = (-x.1, BandFold.flip x.2)) := by
    rintro ⟨σ, T, v⟩ ⟨σ', T', v'⟩ hx hy
    refine ⟨fun h => ?_, ?_⟩
    · have hb := congrArg S.fibreMk h
      rw [hΘp, hΘp] at hb
      rcases hinj _ _ (hΘt _ hx) (hΘt _ hy) hb with e | e <;>
        simp only [Prod.mk.injEq] at e <;> obtain ⟨e1, e2⟩ := e
      · subst e1
        simp only [Θ, e2] at h
        obtain rfl := hPi _ h
        exact Or.inl (by rw [(div_left_inj' (BandFold.height_pos _).ne').1 e2])
      · subst e1
        simp only [Θ, e2] at h
        rw [← hPflip] at h
        obtain rfl : v' = v⁻¹ := (hPi _ h).symm
        rw [BandFold.height_inv, ← neg_div,
          div_left_inj' (BandFold.height_pos _).ne'] at e2
        exact Or.inr (by rw [e2, BandFold.flip])
    · rintro (h | h)
      · rw [h]
      · rw [h]
        exact (hΘflip _ _).symm
  have hfold : ∀ x y : Circle × (ℝ × Circle), ‖fold x.2‖ ≤ 2 → ‖fold y.2‖ ≤ 2 → Θ x = Θ y →
      fold x.2 = fold y.2 := fun x y hx hy h => by
    rcases (hΘ x y hx hy).1 h with rfl | rfl
    · rfl
    · exact (BandFold.fold_flip _).symm
  -- centres
  let cc : Fin 2 → ℂ := ![0, ((3 / 4 : ℝ) : ℂ)]
  have hcn : ∀ i, ‖cc i‖ ≤ 3 / 4 := fun i => by fin_cases i <;> (simp [cc]; try norm_num)
  have hcd : ∀ i j, i ≠ j → 3 / 4 ≤ ‖cc i - cc j‖ := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [cc]
  have hnear : ∀ {i j} {z : ℂ} {a b : ℝ}, ‖z - cc i‖ ≤ a → ‖z - cc j‖ ≤ b → a + b < 3 / 4 →
      i = j := fun {i j z a b} hi hj hab => by
    by_contra hij
    have := norm_sub_le_norm_sub_add_norm_sub (cc i) z (cc j)
    rw [norm_sub_rev] at hi
    linarith [hcd i j hij]
  have htwo : ∀ {i} {z : ℂ}, ‖z - cc i‖ ≤ 1 / 2 → ‖z‖ ≤ 2 := fun {i z} hz => by
    linarith [norm_le_norm_add_norm_sub' z (cc i), hcn i]
  have hlow : ∀ {i} {x : ℝ × Circle}, ‖fold x - cc i‖ ≤ 3 / 8 → |x.1 / height x.2| < 3 / 4 :=
    fun {i x} hx => abs_div_height_lt <| by
      fin_cases i
      · simp only [cc, Fin.zero_eta, Matrix.cons_val_zero, sub_zero, BandFold.norm_fold] at hx
        linarith [(BandFold.re_mem x.2).2]
      · simp only [cc, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          BandFold.norm_fold_sub] at hx
        linarith [(BandFold.re_mem x.2).1]
  -- the product away from the centres
  set Z₀ : Set ℂ := closedBall 0 2 \ ⋃ i, ball (cc i) (1 / 5)
  have hZ₀ : IsCompact Z₀ :=
    (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)
  obtain ⟨j, hj, hjr, hjm⟩ := BandFold.exists_product_chart hZ₀
    (fun z hz => mem_closedBall_zero_iff.1 hz.1)
    (fun h => h.2 (mem_iUnion.2 ⟨0, by simp [cc]⟩))
    (fun h => h.2 (mem_iUnion.2 ⟨1, by simp [cc]⟩)) hΘc hΘ
  have hcir : ∀ (i : Fin 2) (x : ℝ) (u : Circle),
      ‖cc i + (radius x : ℂ) * (u : ℂ) - cc i‖ = radius x := fun i x u => by
    rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [radius_mem x])]
  have hcirZ : ∀ (i : Fin 2) (x : ℝ) (u : Circle), cc i + (radius x : ℂ) * (u : ℂ) ∈ Z₀ :=
    fun i x u => by
    refine ⟨mem_closedBall_zero_iff.2 (htwo (i := i) (by rw [hcir]; linarith [radius_mem x])),
      fun h => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    rw [mem_ball_iff_norm] at hk
    obtain rfl := hnear (i := i) (hcir i x u).le hk.le (by linarith [radius_mem x])
    linarith [hcir i x u, radius_mem x]
  let c : (Fin 2 × (Circle × Circle)) × ℝ → M := fun a =>
    j (⟨cc a.1.1 + (radius a.2 : ℂ) * (a.1.2.1 : ℂ), hcirZ _ _ _⟩, a.1.2.2)
  have hcx : ∀ a, ∃ x : Circle × (ℝ × Circle), c a = Θ x ∧
      ‖fold x.2 - cc a.1.1‖ = radius a.2 := fun a => by
    obtain ⟨x, hx, he⟩ := hjr (⟨_, hcirZ a.1.1 a.2 a.1.2.1⟩, a.1.2.2)
    exact ⟨x, he, by rw [hx]; exact hcir _ _ _⟩
  have hcμ : ∀ a, ∃ z : Circle × ℝ, |z.2| < 3 / 4 ∧ S.fibreMk (c a) = μ z := fun a => by
    obtain ⟨x, hx, hn⟩ := hcx a
    exact ⟨(x.1, x.2.1 / height x.2.2), hlow (i := a.1.1) (by linarith [radius_mem a.2]),
      hx ▸ hΘp x⟩
  have hc : IsOpenEmbedding c := by
    refine isOpenEmbedding_of_torusCylinders hM ?_ (fun a b h => ?_) fun a => ?_
    · refine hj.continuous.comp ((Continuous.subtype_mk ?_ _).prodMk (by fun_prop))
      exact ((continuous_of_discreteTopology (f := cc)).comp (by fun_prop)).add
        ((Complex.continuous_ofReal.comp (continuous_radius.comp continuous_snd)).mul
          (by fun_prop))
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hj.injective h)
      have h1' : cc a.1.1 + (radius a.2 : ℂ) * (a.1.2.1 : ℂ) =
          cc b.1.1 + (radius b.2 : ℂ) * (b.1.2.1 : ℂ) := congrArg Subtype.val h1
      obtain ⟨⟨i, u, τ⟩, x⟩ := a
      obtain ⟨⟨i', u', τ'⟩, x'⟩ := b
      obtain rfl : i = i' := hnear (i := i) (hcir i x u).le (by rw [h1', hcir])
        (show radius x + radius x' < 3 / 4 by linarith [radius_mem x, radius_mem x'])
      have hr : radius x = radius x' := by rw [← hcir i x u, h1', hcir]
      obtain rfl := radius_strictMono.injective hr
      have hu : u = u' := Circle.ext (mul_left_cancel₀
        (Complex.ofReal_ne_zero.2 (by linarith [radius_mem x] : radius x ≠ 0))
        (add_left_cancel h1'))
      obtain rfl : τ = τ' := h2
      rw [hu]
    · obtain ⟨z, hz, hcz⟩ := hcμ a
      exact hint _ z (by linarith) hcz
  -- the solid tori
  have hsolid : ∀ i, ∃ φ : closedBall (0 : ℂ) 1 × Circle → M, IsClosedEmbedding φ ∧
      range φ = Θ '' {x | ‖fold x.2 - cc i‖ ≤ 1 / 4} := fun i => by
    have hQ : ∀ x y : Circle × (ℝ × Circle), ‖fold x.2 - cc i‖ ≤ 1 / 4 →
        ‖fold y.2 - cc i‖ ≤ 1 / 4 → (Θ x = Θ y ↔ y = x ∨ y = (-x.1, BandFold.flip x.2)) :=
      fun x y hx hy => hΘ x y (htwo (i := i) (by linarith)) (htwo (i := i) (by linarith))
    obtain ⟨φ, hφ, hφr, hφv⟩ : ∃ φ : closedBall (0 : ℂ) 1 × Circle → M, IsClosedEmbedding φ ∧
        (∀ x : Circle × (ℝ × Circle), ‖fold x.2 - cc i‖ ≤ 1 / 4 → Θ x ∈ range φ) ∧
        ∀ a, ∃ x : Circle × (ℝ × Circle), φ a = Θ x ∧
          4 * starRingEnd ℂ (fold x.2 - cc i) = (a.1 : ℂ) ^ 2 * (a.2 : ℂ) := by
      fin_cases i
      · exact BandFold.exists_disc_chart (ω := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩)
          continuous_id (fun _ => rfl) (fun _ => rfl) (fun x => by simp [cc]) hΘc hQ
      · refine BandFold.exists_disc_chart (ω := 1) (μ := fun x => (x.1, -x.2))
          (continuous_fst.prodMk continuous_snd.neg) (fun x => by simp)
          (fun x => Prod.ext rfl (Circle.ext (by simp [BandFold.flip]))) (fun x => ?_) hΘc hQ
        apply Complex.ext <;> simp [cc, fold]
        ring
    refine ⟨φ, hφ, Subset.antisymm ?_ fun y ⟨x, hx, he⟩ => he ▸ hφr x hx⟩
    rintro _ ⟨a, rfl⟩
    obtain ⟨x, hx, hv⟩ := hφv a
    refine ⟨x, ?_, hx.symm⟩
    have h := congrArg norm hv
    simp only [norm_mul, norm_pow, Circle.norm_coe, mul_one, Complex.norm_conj,
      Complex.norm_ofNat] at h
    show ‖fold x.2 - cc i‖ ≤ 1 / 4
    nlinarith [norm_nonneg (a.1 : ℂ), mem_closedBall_zero_iff.1 a.1.2]
  choose φ hφ hφr using hsolid
  -- the pants
  set Z₁ : Set ℂ := closedBall 0 2 \ ⋃ i, ball (cc i) (5 / 16)
  have hZ₁ : IsCompact Z₁ :=
    (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)
  have hsub : Z₁ ⊆ Z₀ :=
    fun z hz => ⟨hz.1, fun h => hz.2 (iUnion_mono (fun i => ball_subset_ball (by norm_num)) h)⟩
  have : CompactSpace ↥Z₁ := isCompact_iff_compactSpace.1 hZ₁
  let p : ↥Z₁ × Circle → M := fun y => j (inclusion hsub y.1, y.2)
  have hp : IsClosedEmbedding p := (hj.continuous.comp
    (((continuous_inclusion hsub).comp continuous_fst).prodMk continuous_snd)).isClosedEmbedding
      (hj.injective.comp ((inclusion_injective hsub).prodMap injective_id))
  have hpr : range p = Θ '' {x | fold x.2 ∈ Z₁} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, τ⟩, rfl⟩
      obtain ⟨x, hx, he⟩ := hjr (inclusion hsub z, τ)
      exact ⟨x, show fold x.2 ∈ Z₁ by rw [hx]; exact z.2, he.symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨τ, hτ⟩ := hjm ⟨fold x.2, hsub hx⟩ x rfl
      exact ⟨(⟨fold x.2, hx⟩, τ), hτ.symm⟩
  refine ⟨c, ![range (φ 0), range (φ 1), range p], hc, hcμ, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    exacts [(hφ 0).isClosed_range, (hφ 1).isClosed_range, hp.isClosed_range]
  · have h01 : Disjoint (range (φ 0)) (range (φ 1)) := by
      rw [hφr, hφr, disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      have hx' : ‖fold x.2 - cc 0‖ ≤ 1 / 4 := hx
      have hy' : ‖fold y.2 - cc 1‖ ≤ 1 / 4 := hy
      rw [hfold y x (htwo (i := 1) (by linarith)) (htwo (i := 0) (by linarith)) he] at hy'
      exact zero_ne_one (hnear hx' hy' (by norm_num))
    have hp' : ∀ i, Disjoint (range (φ i)) (range p) := fun i => by
      rw [hφr, hpr, disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      have hx' : ‖fold x.2 - cc i‖ ≤ 1 / 4 := hx
      have hy' : fold y.2 ∈ Z₁ := hy
      rw [hfold y x (mem_closedBall_zero_iff.1 hy'.1) (htwo (i := i) (by linarith)) he] at hy'
      exact hy'.2 (mem_iUnion.2 ⟨i, mem_ball_iff_norm.2 (by linarith)⟩)
    intro i k hik
    fin_cases i <;> fin_cases k <;>
      first
        | exact absurd rfl hik
        | exact h01
        | exact h01.symm
        | exact hp' 0
        | exact hp' 1
        | exact (hp' 0).symm
        | exact (hp' 1).symm
  · apply Subset.antisymm
    · intro y hy
      have hy' : ∃ x : Circle × (ℝ × Circle), y = Θ x ∧ ‖fold x.2‖ ≤ 2 ∧
          ((∃ i, ‖fold x.2 - cc i‖ ≤ 1 / 4) ∨ fold x.2 ∈ Z₁) := by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        fin_cases i
        all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Matrix.cons_val] at hi
        · rw [hφr] at hi
          obtain ⟨x, hx, rfl⟩ := hi
          exact ⟨x, rfl, htwo (i := 0) (le_trans hx (by norm_num)), Or.inl ⟨0, hx⟩⟩
        · rw [hφr] at hi
          obtain ⟨x, hx, rfl⟩ := hi
          exact ⟨x, rfl, htwo (i := 1) (le_trans hx (by norm_num)), Or.inl ⟨1, hx⟩⟩
        · rw [hpr] at hi
          obtain ⟨x, hx, rfl⟩ := hi
          exact ⟨x, rfl, mem_closedBall_zero_iff.1 hx.1, Or.inr hx⟩
      obtain ⟨x, rfl, hx2, hx⟩ := hy'
      refine ⟨⟨(x.1, x.2.1 / height x.2.2), ?_, (hΘp x).symm⟩, ?_⟩
      · show |x.2.1 / height x.2.2| ≤ 1
        rw [abs_div, abs_of_pos (BandFold.height_pos _), div_le_one (BandFold.height_pos _)]
        exact (BandFold.norm_fold_le_two_iff _).1 hx2
      · rintro ⟨a, ha, he⟩
        obtain ⟨y, hy, hn⟩ := hcx a
        have hr1 := radius_mem a.2
        rw [hy] at he
        rw [hfold y x (htwo (i := a.1.1) (by linarith)) hx2 he] at hn
        have hlt : 1 / 4 < radius a.2 ∧ radius a.2 < 5 / 16 :=
          ⟨radius_one.2 ▸ radius_strictMono ha.1, radius_one.1 ▸ radius_strictMono ha.2⟩
        rcases hx with ⟨i, hi⟩ | hx
        · obtain rfl := hnear hi hn.le (by linarith)
          linarith
        · exact hx.2 (mem_iUnion.2 ⟨a.1.1, mem_ball_iff_norm.2 (by linarith)⟩)
    · rintro y ⟨⟨⟨u, t⟩, ht, hμy⟩, hyc⟩
      obtain ⟨v, rfl⟩ := hPs (u, t) y hμy.symm
      have hvh := BandFold.height_pos v
      set x : Circle × (ℝ × Circle) := (u, (t * height v, v))
      have hxy : Θ x = P ((u, t), v) := by
        simp only [x, Θ, mul_div_cancel_right₀ _ hvh.ne']
      have h2 : ‖fold x.2‖ ≤ 2 := by
        rw [BandFold.norm_fold_le_two_iff, abs_mul, abs_of_pos hvh]
        exact mul_le_of_le_one_left hvh.le ht
      rw [← hxy] at hyc ⊢
      by_cases hZ : fold x.2 ∈ Z₁
      · exact mem_iUnion.2 ⟨2, show Θ x ∈ range p from hpr ▸ mem_image_of_mem Θ hZ⟩
      obtain ⟨i, hi⟩ : ∃ i, ‖fold x.2 - cc i‖ < 5 / 16 := by
        by_contra h
        refine hZ ⟨mem_closedBall_zero_iff.2 h2, fun h' => h ?_⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 h'
        exact ⟨i, mem_ball_iff_norm.1 hi⟩
      rcases le_or_gt ‖fold x.2 - cc i‖ (1 / 4) with h4 | h4
      · have hin : Θ x ∈ range (φ i) := hφr i ▸ mem_image_of_mem Θ h4
        fin_cases i
        · exact mem_iUnion.2 ⟨0, hin⟩
        · exact mem_iUnion.2 ⟨1, hin⟩
      · refine absurd ?_ hyc
        obtain ⟨s, hs, hsr⟩ := exists_radius h4 hi
        set z := fold x.2 - cc i
        let w : Circle := ⟨z / (‖z‖ : ℂ), by
          simp [Submonoid.unitSphere, (lt_trans (by norm_num) h4 : (0 : ℝ) < ‖z‖).ne']⟩
        have hw : cc i + (radius s : ℂ) * (w : ℂ) = fold x.2 := by
          show cc i + (radius s : ℂ) * (z / (‖z‖ : ℂ)) = fold x.2
          rw [hsr, mul_div_cancel₀ _
            (Complex.ofReal_ne_zero.2 (lt_trans (by norm_num) h4 : (0 : ℝ) < ‖z‖).ne'),
            add_sub_cancel]
        obtain ⟨τ, hτ⟩ := hjm ⟨_, hcirZ i s w⟩ x hw.symm
        exact ⟨((i, (w, τ)), s), hs, hτ.symm⟩
  · intro i
    fin_cases i
    · exact ⟨closedBall 0 1, 0, Surface.isOfType_closedBall_complex,
        ⟨(hφ 0).isEmbedding.toHomeomorph.symm⟩⟩
    · exact ⟨closedBall 0 1, 0, Surface.isOfType_closedBall_complex,
        ⟨(hφ 1).isEmbedding.toHomeomorph.symm⟩⟩
    · exact ⟨Z₁, 2, isOfType_two_holes (by simp [cc]) (by simp [cc]),
        ⟨hp.isEmbedding.toHomeomorph.symm⟩⟩

end Manifold3

end
