/-
The bottom and the top slab of the picture of the S-move, built from curves.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Analysis.Seeley.Segment
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Levels
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.PlanarStar

/-!
# A slab with one coupon

Rising curves in the plane `x = 1 / 2`, framed to the side of the viewer, from a base of a square
with horizontal level lines to a level on that side, vertical there, form a diagram in the slab
up to this level.  Its value is the colour of the square.  The curves are given only on their
intervals: they are run over the unit interval and continued smoothly, and the framings are made
horizontal, which keeps the figure.

## Main definitions

* `BordismPresentation.ModularFunctor.IsStarData`: the conditions on the curves and the square.

## Main results

* `BordismPresentation.ModularFunctor.exists_unitInterval_ribbon`, `exists_rising_ribbon`: a
  ribbon given on an interval as a smooth ribbon over the unit interval.
* `BordismPresentation.ModularFunctor.exists_starSlab_bottom`, `exists_starSlab_top`: the slabs.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open LatticeConjectures.Skein.LabelledLanes (rowComparison)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- **A ribbon given on an interval** is one of smooth maps over the unit interval. -/
theorem exists_unitInterval_ribbon {C : Type u} [Category.{v} C] {a b : ℝ} (hab : a < b)
    {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ∀ s ∈ Icc a b, ContDiffAt ℝ ∞ γ s)
    (hν : ∀ s ∈ Icc a b, ContDiffAt ℝ ∞ ν s) :
    ∃ g n : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ n ∧
      (∀ u ∈ Icc (0 : ℝ) 1, g u = γ (a + (b - a) * u) ∧ n u = ν (a + (b - a) * u) ∧
        deriv g u = (b - a) • deriv γ (a + (b - a) * u)) ∧
      ∀ (σ : ℝ) (X : C), curveFigureOn (Icc 0 1) g n σ X = curveFigureOn (Icc a b) γ ν σ X := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, a + (b - a) * u ∈ Icc a b := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have ext : ∀ f : ℝ → ℝ × ℝ × ℝ, (∀ s ∈ Icc a b, ContDiffAt ℝ ∞ f s) →
      ∃ g : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ g ∧ ∀ u ∈ Icc (0 : ℝ) 1,
        g u = f (a + (b - a) * u) ∧ deriv g u = (b - a) • deriv f (a + (b - a) * u) := by
    intro f hf
    set F : ℝ → ℝ × ℝ × ℝ := fun u => f (a + (b - a) * u)
    have haff : ContDiff ℝ ∞ fun u : ℝ => a + (b - a) * u := by fun_prop
    have hF : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ F u := fun u hu =>
      (hf _ (hmem u hu)).comp u haff.contDiffAt
    have hF' : ContDiffOn ℝ ∞ F (Icc 0 1) := fun u hu => (hF u hu).contDiffWithinAt
    obtain ⟨g1, hg1, e1⟩ := Skein.KRel.exists_contDiff_extension_Icc zero_lt_one hF'.fst
    obtain ⟨g2, hg2, e2⟩ := Skein.KRel.exists_contDiff_extension_Icc zero_lt_one hF'.snd.fst
    obtain ⟨g3, hg3, e3⟩ := Skein.KRel.exists_contDiff_extension_Icc zero_lt_one hF'.snd.snd
    have he : EqOn (fun u => (g1 u, g2 u, g3 u)) F (Icc 0 1) := fun u hu =>
      Prod.ext (e1 u hu) (Prod.ext (e2 u hu) (e3 u hu))
    have hg : ContDiff ℝ ∞ fun u => (g1 u, g2 u, g3 u) := hg1.prodMk (hg2.prodMk hg3)
    refine ⟨_, hg, fun u hu => ⟨he hu, ?_⟩⟩
    rw [RibbonGraphB.deriv_eq_of_eqOn_Icc zero_lt_one (hg.differentiable (by simp) u)
      ((hF u hu).differentiableAt (by simp)) he hu]
    exact (((hf _ (hmem u hu)).differentiableAt (by simp)).hasDerivAt.scomp u
      ((((hasDerivAt_id u).const_mul (b - a)).const_add a).congr_deriv (mul_one _))).deriv
  obtain ⟨g, hg, hgu⟩ := ext γ hγ
  obtain ⟨n, hn, hnu⟩ := ext ν hν
  refine ⟨g, n, hg, hn, fun u hu => ⟨(hgu u hu).1, (hnu u hu).1, (hgu u hu).2⟩, fun σ X => ?_⟩
  have himg : (fun u => (b - a) * u + a) '' Icc (0 : ℝ) 1 = Icc a b := by
    rw [Set.image_affine_Icc' (sub_pos.2 hab)]
    congr 1 <;> ring
  rw [← himg, ← curveFigureOn_comp_affine_of_pos _ _ _ _ _ (sub_pos.2 hab)]
  have hd : ∀ u, deriv (fun u => γ ((b - a) * u + a)) u = (b - a) • deriv γ (a + (b - a) * u) :=
    fun u => by rw [deriv_comp_affine, add_comm]
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    refine ⟨s, hs, x, hx, y, hy, e, ?_⟩
    rw [hd, ← (hgu s hs).2, (hgu s hs).1, (hnu s hs).1, add_comm a]
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    refine ⟨s, hs, x, hx, y, hy, e, ?_⟩
    rw [hd, ← (hgu s hs).2, (hgu s hs).1, (hnu s hs).1, add_comm a]

/-- **A rising ribbon given on an interval**, in a plane `x = x₀` and framed to the side of the
viewer, is a smooth ribbon over the unit interval with horizontal framing. -/
theorem exists_rising_ribbon {C : Type u} [Category.{v} C] {a b x₀ : ℝ} (hab : a < b)
    {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ∀ s ∈ Icc a b, ContDiffAt ℝ ∞ γ s)
    (hν : ∀ s ∈ Icc a b, ContDiffAt ℝ ∞ ν s) (hx : ∀ s ∈ Icc a b, (γ s).1 = x₀)
    (hrise : ∀ s ∈ Icc a b, 0 < (deriv γ s).2.2) (hside : ∀ s ∈ Icc a b, 0 < (ν s).1) :
    ∃ (g : ℝ → ℝ × ℝ × ℝ) (w : ℝ → ℝ), ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ w ∧
      (∀ u ∈ Icc (0 : ℝ) 1, g u = γ (a + (b - a) * u) ∧ (deriv g u).1 = 0 ∧
        0 < (deriv g u).2.2 ∧
        ((deriv g u).2.1 = 0 → (ν (a + (b - a) * u)).2.1 = 0 → w u = 0)) ∧
      ∀ (σ : ℝ) (X : C), curveFigureOn (Icc 0 1) g (fun u => (1, w u, 0)) σ X =
        curveFigureOn (Icc a b) γ ν σ X := by
  obtain ⟨g, n, hg, hn, hu, hfig⟩ := exists_unitInterval_ribbon (C := C) hab hγ hν
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, a + (b - a) * u ∈ Icc a b := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hd1 : ∀ u ∈ Icc (0 : ℝ) 1, (deriv g u).1 = 0 := fun u hu' =>
    LatticeConjectures.Skein.apply_deriv_eq_zero_of_eqOn (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
      (b := x₀) (hg.differentiable (by simp) u) hu' fun v hv => by
        simp [(hu v hv).1, hx _ (hmem v hv)]
  have hT : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (deriv g u).2.2 := fun u hu' => by
    rw [(hu u hu').2.2, Prod.smul_snd, Prod.smul_snd, smul_eq_mul]
    exact mul_pos (sub_pos.2 hab) (hrise _ (hmem u hu'))
  have hn1 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (n u).1 := fun u hu' => by
    rw [(hu u hu').2.1]; exact hside _ (hmem u hu')
  set w₀ : ℝ → ℝ := fun u =>
    ((n u).2.1 - (n u).2.2 / (deriv g u).2.2 * (deriv g u).2.1) / (n u).1
  have hdg : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have hw₀ : ContDiffOn ℝ ∞ w₀ (Icc 0 1) :=
    (hn.snd.fst.contDiffOn.sub ((hn.snd.snd.contDiffOn.div hdg.snd.snd.contDiffOn
      fun u hu' => (hT u hu').ne').mul hdg.snd.fst.contDiffOn)).div hn.fst.contDiffOn
        fun u hu' => (hn1 u hu').ne'
  obtain ⟨w, hw, hww⟩ := Skein.KRel.exists_contDiff_extension_Icc zero_lt_one hw₀
  refine ⟨g, w, hg, hw, fun u hu' => ⟨(hu u hu').1, hd1 u hu', hT u hu', fun h1 h2 => ?_⟩,
    fun σ X => (?_ : _ = _).trans (hfig σ X)⟩
  · rw [hww u hu']
    simp [w₀, h1, (hu u hu').2.1, h2]
  refine (curveFigureOn_eq_of_forwards (g := g) (φ := id) zero_le_one continuousOn_id
    (fun s _ => hg.differentiable (by simp) s) (fun s _ => ⟨differentiableAt_id, by simp⟩)
    (fun s _ => Eventually.of_forall fun _ => rfl) (fun s hs => ?_) σ X).trans rfl
  refine ⟨((n s).1)⁻¹, inv_pos.2 (hn1 s hs), -((n s).2.2 / (deriv g s).2.2) / (n s).1, ?_⟩
  have h1 := (hn1 s hs).ne'
  have h3 := (hT s hs).ne'
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [hd1 s hs]
    field_simp
  · simp [hww s hs, w₀]
    field_simp
    ring
  · simp
    field_simp
    ring


section Slab

variable {n : ℕ}

/-- The graph of a star: `n` ribbons upwards from or to the base `top` of one coupon. -/
def starGraph (n : ℕ) (top : Bool) : RibbonGraphB where
  ribbons := n
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ t := if t = top then List.ofFn fun k => (k, !top) else []
  legs_nodup _ t := by
    split_ifs
    · exact List.nodup_ofFn.2 fun i j h => congrArg Prod.fst h
    · exact List.nodup_nil
  legs_disjoint c t c' t' hne := by
    obtain rfl := Subsingleton.elim (α := Fin 1) c c'
    split_ifs with h h'
    · exact (hne (by rw [h, h'])).elim
    all_goals simp [List.disjoint_left]
  annular_not_leg _ _ _ _ h := by simp at h

/-- **The data of a slab with one coupon**: the square `κ`, rising curves `γ k` on the intervals
`[a k, b k]`, framed by `ν k`, from the places `x k` on its base `top` to the level
`m + l * level top`, and the levels `m` and `m + l` of the slab. -/
structure IsStarData (top : Bool) (a b : Fin n → ℝ) (γ ν : Fin n → ℝ → ℝ × ℝ × ℝ)
    (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (x : Fin n → ℝ) (m l : ℝ) : Prop where
  depth_pos : 0 < l
  lt : ∀ k, a k < b k
  contDiffAt_curve : ∀ k, ∀ s ∈ Icc (a k) (b k), ContDiffAt ℝ ∞ (γ k) s
  contDiffAt_framing : ∀ k, ∀ s ∈ Icc (a k) (b k), ContDiffAt ℝ ∞ (ν k) s
  contDiffAt_square : ∀ q ∈ unitSquare, ContDiffAt ℝ ∞ κ q
  curve_centred : ∀ k, ∀ s ∈ Icc (a k) (b k), (γ k s).1 = 1 / 2
  rises : ∀ k, ∀ s ∈ Icc (a k) (b k), 0 < (deriv (γ k) s).2.2
  framed : ∀ k, ∀ s ∈ Icc (a k) (b k), 0 < (ν k s).1
  curve_mem : ∀ k, ∀ s ∈ Icc (a k) (b k), (γ k s).2.1 ∈ Ioo (0 : ℝ) 1
  injective : ∀ k k', ∀ s ∈ Icc (a k) (b k), ∀ s' ∈ Icc (a k') (b k'),
    γ k s = γ k' s' → k = k'
  square_centred : ∀ q ∈ unitSquare, (κ q).1 = 1 / 2
  square_level : ∀ q ∈ unitSquare, (κ q).2.2 = (κ (0, q.2)).2.2
  square_rises : ∀ q ∈ unitSquare, 0 < (fderiv ℝ κ q (0, 1)).2.2
  square_across : ∀ q ∈ unitSquare, 0 < (fderiv ℝ κ q (1, 0)).2.1
  square_mem : ∀ q ∈ unitSquare, (κ q).2.1 ∈ Ioo (0 : ℝ) 1 ∧ (κ q).2.2 ∈ Ioo m (m + l)
  strictMono : StrictMono x
  mem : ∀ k, x k ∈ Ioo (0 : ℝ) 1
  attached : ∀ k, γ k (if top then a k else b k) = κ (x k, level top)
  face : ∀ k, (γ k (if top then b k else a k)).2.2 = m + l * level top
  straight : ∀ k, ∀ᶠ s in 𝓝[Icc (a k) (b k)] (if top then b k else a k),
    (γ k s).2.1 = (γ k (if top then b k else a k)).2.1 ∧ (ν k s).2.1 = 0

variable {top : Bool} {a b : Fin n → ℝ} {γ ν : Fin n → ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ}
  {x : Fin n → ℝ} {m l : ℝ}

/-- A square smooth on the unit square continues smoothly, with the same derivatives there. -/
theorem exists_contDiff_square (hκ : ∀ q ∈ unitSquare, ContDiffAt ℝ ∞ κ q) :
    ∃ K : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ K ∧
      ∀ q ∈ unitSquare, K q = κ q ∧ fderiv ℝ K q = fderiv ℝ κ q := by
  set F : ℝ × ℝ → ℝ × ℝ × ℝ := fun z => κ (z.1, (z.2 + 1) / 2) with hF
  have haff : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1, (z.2 + 1) / 2) := by fun_prop
  obtain ⟨G, hG, hGF⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn F
    fun z hz => ((hκ (z.1, (z.2 + 1) / 2)
      ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩).comp z
      haff.contDiffAt).contDiffWithinAt
  have hK : ContDiff ℝ ∞ fun q : ℝ × ℝ => G (q.1, 2 * q.2 - 1) := hG.comp (by fun_prop)
  have he : EqOn (fun q : ℝ × ℝ => G (q.1, 2 * q.2 - 1)) κ unitSquare := fun q hq => by
    simp only
    rw [hGF (q.1, 2 * q.2 - 1) ⟨hq.1, by constructor <;> linarith [hq.2.1, hq.2.2]⟩, hF]
    simp
  refine ⟨_, hK, fun q hq => ⟨he hq, ?_⟩⟩
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  refine hu.eq ((hK.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt) ?_
  exact (((hκ q hq).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt).congr he (he hq)

/-- The square of the data runs along its level lines in the plane of the centres. -/
theorem IsStarData.fderiv_square (h : IsStarData top a b γ ν κ x m l) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    (fderiv ℝ κ q (1, 0)).1 = 0 ∧ (fderiv ℝ κ q (1, 0)).2.2 = 0 ∧
      (fderiv ℝ κ q (0, 1)).1 = 0 :=
  fderiv_planeSquare hq ((h.contDiffAt_square q hq).differentiableAt (by simp)) h.square_centred
    h.square_level

/-- A function constant near an end of the unit interval, inside it, has no velocity there. -/
theorem eventually_deriv_eq_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f) {c p : ℝ}
    (h : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] p, f u = c) :
    ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] p, deriv f u = 0 := by
  filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with u hu hmem
  rw [← (hf u).derivWithin (uniqueDiffOn_Icc zero_lt_one u hmem),
    Filter.EventuallyEq.derivWithin_eq (f := fun _ => c) hu (hu.self_of_nhdsWithin hmem)]
  simp

/-- **The data run over the unit interval and scaled to the unit cube** are smooth data, whose
ribbons and square the height map of the slab moves to those given. -/
theorem IsStarData.exists_normal (h : IsStarData top a b γ ν κ x m l) (C : Type u)
    [Category.{v} C] :
    ∃ (G : Fin n → ℝ → ℝ × ℝ × ℝ) (w : Fin n → ℝ → ℝ) (K : ℝ × ℝ → ℝ × ℝ × ℝ),
      IsStarData top (fun _ => 0) (fun _ => 1) G (fun k u => (1, w k u, 0)) K x 0 1 ∧
      (∀ k, ContDiff ℝ ∞ (G k)) ∧ (∀ k, ContDiff ℝ ∞ (w k)) ∧ ContDiff ℝ ∞ K ∧
      (∀ k, (G k (level top)).2.1 = (γ k (if top then b k else a k)).2.1) ∧
      (∀ q ∈ unitSquare, heightMap (fun t => m + l * t) (K q) = κ q) ∧
      ∀ (k : Fin n) (σ : ℝ) (X : C),
        (curveFigureOn (Icc 0 1) (G k) (fun u => (1, w k u, 0)) σ X).map
            (heightMap fun t => m + l * t) =
          curveFigureOn (Icc (a k) (b k)) (γ k) (ν k) σ X := by
  have hl := h.depth_pos
  choose g w hg hw hgu hfig using fun k => exists_rising_ribbon (C := C) (h.lt k)
    (h.contDiffAt_curve k) (h.contDiffAt_framing k) (h.curve_centred k) (h.rises k) (h.framed k)
  obtain ⟨K₀, hK₀, hK₀q⟩ := exists_contDiff_square h.contDiffAt_square
  have hsc : ContDiff ℝ ∞ fun t : ℝ => (t - m) / l := by fun_prop
  have hd : Differentiable ℝ (heightMap fun t => (t - m) / l) :=
    (contDiff_heightMap hsc).differentiable (by simp)
  have hlin : ∀ t, deriv (fun t => (t - m) / l) t = l⁻¹ := fun t => by
    rw [(((hasDerivAt_id' t).sub_const m).div_const l).deriv, one_div]
  set G : Fin n → ℝ → ℝ × ℝ × ℝ := fun k u => heightMap (fun t => (t - m) / l) (g k u) with hG
  set K : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => heightMap (fun t => (t - m) / l) (K₀ q) with hK
  have hGc : ∀ k, ContDiff ℝ ∞ (G k) := fun k => (contDiff_heightMap hsc).comp (hg k)
  have hdG : ∀ k u, deriv (G k) u = heightLin l⁻¹ (deriv (g k) u) := fun k u => by
    rw [show G k = heightMap (fun t => (t - m) / l) ∘ g k from rfl,
      fderiv_comp_deriv u (hd _) ((hg k).differentiable (by simp) u),
      fderiv_heightMap (hsc.differentiable (by simp) _), hlin]
  have hdK : ∀ q ∈ unitSquare, ∀ v, fderiv ℝ K q v = heightLin l⁻¹ (fderiv ℝ κ q v) :=
    fun q hq v => by
      rw [show K = heightMap (fun t => (t - m) / l) ∘ K₀ from rfl,
        fderiv_comp q (hd _) (hK₀.differentiable (by simp) q), ContinuousLinearMap.comp_apply,
        fderiv_heightMap (hsc.differentiable (by simp) _), hlin, (hK₀q q hq).2]
  have hmem : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, a k + (b k - a k) * u ∈ Icc (a k) (b k) := fun k u hu =>
    ⟨by nlinarith [hu.1, h.lt k], by nlinarith [hu.2, h.lt k]⟩
  have hGe : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, G k u = ((γ k (a k + (b k - a k) * u)).1,
      (γ k (a k + (b k - a k) * u)).2.1, ((γ k (a k + (b k - a k) * u)).2.2 - m) / l) :=
    fun k u hu => by simp [hG, heightMap, (hgu k u hu).1]
  have hKe : ∀ q ∈ unitSquare, K q = ((κ q).1, (κ q).2.1, ((κ q).2.2 - m) / l) := fun q hq => by
    simp [hK, heightMap, (hK₀q q hq).1]
  have hend : ∀ k, a k + (b k - a k) * (if top then (0 : ℝ) else 1) =
        (if top then a k else b k) ∧
      a k + (b k - a k) * (if top then (1 : ℝ) else 0) = (if top then b k else a k) := fun k => by
    cases top <;> simp
  have hif : ∀ t : Bool, (if t then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun t => by
    cases t <;> simp
  have hif' : ∀ t : Bool, (if t then (0 : ℝ) else 1) ∈ Icc (0 : ℝ) 1 := fun t => by
    cases t <;> simp
  refine ⟨G, w, K, ⟨one_pos, fun _ => zero_lt_one, fun k u _ => (hGc k).contDiffAt,
    fun k u _ => (contDiff_const.prodMk ((hw k).prodMk contDiff_const)).contDiffAt,
    fun q _ => ((contDiff_heightMap hsc).comp hK₀).contDiffAt, fun k u hu => ?_,
    fun k u hu => ?_, fun _ _ _ => zero_lt_one, fun k u hu => ?_, fun k k' u hu u' hu' e => ?_,
    fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_,
    h.strictMono, h.mem, fun k => ?_, fun k => ?_, fun k => ?_⟩,
    hGc, hw, (contDiff_heightMap hsc).comp hK₀, fun k => ?_, fun q hq => ?_, ?_⟩
  · rw [hGe k u hu]; exact h.curve_centred k _ (hmem k u hu)
  · rw [hdG, heightLin_apply]; exact mul_pos (inv_pos.2 hl) (hgu k u hu).2.2.1
  · rw [hGe k u hu]; exact h.curve_mem k _ (hmem k u hu)
  · rw [hGe k u hu, hGe k' u' hu'] at e
    simp only [Prod.mk.injEq, div_left_inj' hl.ne', sub_left_inj] at e
    exact h.injective k k' _ (hmem k u hu) _ (hmem k' u' hu')
      (Prod.ext e.1 (Prod.ext e.2.1 e.2.2))
  · rw [hKe q hq]; exact h.square_centred q hq
  · rw [hKe q hq, hKe (0, q.2) ⟨by simp, hq.2⟩]
    simp [h.square_level q hq]
  · rw [hdK q hq, heightLin_apply]; exact mul_pos (inv_pos.2 hl) (h.square_rises q hq)
  · rw [hdK q hq, heightLin_apply]; exact h.square_across q hq
  · rw [hKe q hq]
    obtain ⟨h0, h1, h2⟩ := h.square_mem q hq
    refine ⟨h0, ?_, ?_⟩
    · show 0 < ((κ q).2.2 - m) / l
      exact div_pos (by linarith) hl
    · show ((κ q).2.2 - m) / l < 0 + 1
      rw [zero_add, div_lt_one hl]; linarith
  · rw [hGe k _ (hif' top), (hend k).1, h.attached k,
      hKe _ ⟨Ioo_subset_Icc_self (h.mem k), level_mem_Icc top⟩]
  · rw [hGe k _ (hif top), (hend k).2, h.face k]
    field_simp
    ring
  · have hmapsto : Tendsto (fun u => a k + (b k - a k) * u)
        (𝓝[Icc (0 : ℝ) 1] (if top then (1 : ℝ) else 0))
        (𝓝[Icc (a k) (b k)] (if top then b k else a k)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall (hmem k)⟩
      rw [← (hend k).2]
      exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) _)
    have hev := hmapsto.eventually (h.straight k)
    have hy : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] (if top then (1 : ℝ) else 0),
        (g k u).2.1 = (γ k (if top then b k else a k)).2.1 := by
      filter_upwards [hev, self_mem_nhdsWithin] with u h1 hu
      rw [(hgu k u hu).1]
      exact h1.1
    have hzero := eventually_deriv_eq_zero (((hg k).snd.fst).differentiable (by simp)) hy
    filter_upwards [hev, hzero, self_mem_nhdsWithin] with u h1 h2 hu
    refine ⟨?_, (hgu k u hu).2.2.2 ?_ h1.2⟩
    · rw [hGe k u hu, hGe k _ (hif top), (hend k).2]
      exact h1.1
    · exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u
          ((hg k).differentiable (by simp) u).hasDerivAt).deriv.symm.trans h2
  · rw [show level top = if top then (1 : ℝ) else 0 from rfl, hGe k _ (hif top), (hend k).2]
  · simp [hKe q hq, heightMap, mul_div_cancel₀ _ hl.ne']
  · intro k σ X
    have hsm : Differentiable ℝ (heightMap fun t => m + l * t) :=
      (contDiff_heightMap (by fun_prop)).differentiable (by simp)
    rw [curveFigureOn_map hsm ((hGc k).differentiable (by simp)), ← hfig k σ X]
    congr 1
    · funext u
      simp [hG, heightMap, mul_div_cancel₀ _ hl.ne']
    · funext u
      rw [fderiv_heightMap (by fun_prop)]
      simp [heightLin_apply]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points over the ends of the curves at the face form a boundary. -/
theorem IsStarData.exists_boundary (h : IsStarData top a b γ ν κ x m l) (col : Fin n → C) :
    ∃ P : Boundary C, P.IsCentred ∧ P.pts = range fun k =>
      (((1 : ℝ) / 2, (γ k (if top then b k else a k)).2.1), ((1 : ℝ), (0 : ℝ)), col k, true) := by
  have he : ∀ k, (if top then b k else a k) ∈ Icc (a k) (b k) := fun k => by
    cases top <;> simp [(h.lt k).le]
  refine ⟨⟨_, finite_range _, ?_, ?_, ?_⟩, ?_, rfl⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨⟨by norm_num, by norm_num⟩, h.curve_mem k _ (he k)⟩
  · rintro _ ⟨k, rfl⟩
    simp
  · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ e
    obtain rfl : k = k' := h.injective k k' _ (he k) _ (he k') (Prod.ext
      ((h.curve_centred k _ (he k)).trans (h.curve_centred k' _ (he k')).symm)
      (Prod.ext (congrArg Prod.snd e) ((h.face k).trans (h.face k').symm)))
    rfl
  · rintro _ ⟨k, rfl⟩
    exact ⟨rfl, rfl⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Smooth data in the unit cube are a planar star.**  Their colour is its value. -/
theorem IsStarData.exists_smooth_diagram [NeZero n] {G : Fin n → ℝ → ℝ × ℝ × ℝ}
    {w : Fin n → ℝ → ℝ} {K : ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : IsStarData top (fun _ => 0) (fun _ => 1) G (fun k u => (1, w k u, 0)) K x 0 1)
    (hGc : ∀ k, ContDiff ℝ ∞ (G k)) (hw : ∀ k, ContDiff ℝ ∞ (w k)) (hKc : ContDiff ℝ ∞ K)
    (hθ : TensorCat.IsRibbon θ) (col : Fin n → C) {R S : FreeMonoidalCategory (C × Bool)}
    (hR : RibbonDiagramB.endObjs R = if top then [] else List.ofFn col)
    (hS : RibbonDiagramB.endObjs S = if top then List.ofFn col else [])
    (φ : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj S) {A B : Boundary C} (hA : A.IsCentred)
    (hB : B.IsCentred)
    (hpts : ∀ t, (if t then B else A).pts = if t = top then range (fun k =>
      (((1 : ℝ) / 2, (G k (level top)).2.1), ((1 : ℝ), (0 : ℝ)), col k, true)) else ∅) :
    ∃ (D : Diagram A B) (eA : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
      (eB : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs S),
      D.figure = (⨆ k, curveFigureOn (Icc 0 1) (G k) (fun u => (1, w k u, 0)) 1 (col k)) ⊔
          (∅, {(unitSquare.domRestrict K, Arrow.mk ((RibbonDiagramB.rowIso R).hom ≫ φ ≫
            (RibbonDiagramB.rowIso S).inv))}) ∧
      D.presentedVal hθ hA hB =
        (rowComparison A R eA).hom ≫ φ ≫ (rowComparison B S eB).inv := by
  have hatt : ∀ k : Fin n, G k (level (!top)) = K (x k, level top) := fun k => by
    refine Eq.trans ?_ (h.attached k)
    cases top <;> rfl
  have hface : ∀ k : Fin n, G k (level top) = (1 / 2, (G k (level top)).2.1, level top) :=
    fun k => by
      have e := h.face k
      simp only [one_mul, zero_add] at e
      exact Prod.ext (h.curve_centred k _ (level_mem_Icc top)) (Prod.ext rfl e)
  have hmono : ∀ k : Fin n, StrictMonoOn (fun u => (G k u).2.2) (Icc 0 1) := fun k =>
    strictMonoOn_coordinate heightProj ((hGc k).differentiable (by simp)) (h.rises k)
  have hKd := hKc.differentiable (by simp)
  have hηmono : StrictMonoOn (fun t => (K (0, t)).2.2) (Icc 0 1) := by
    refine strictMonoOn_coordinate heightProj (g := fun t => K (0, t))
      (fun t => (hasDerivAt_squareRise (q := (0, t)) (hKd _)).differentiableAt) fun t ht => ?_
    rw [(hasDerivAt_squareRise (q := (0, t)) (hKd _)).deriv]
    exact h.square_rises (0, t) ⟨by simp, ht⟩
  have hKy : ∀ t ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun y => (K (y, t)).2.1) (Icc 0 1) := by
    intro t ht
    refine strictMonoOn_coordinate sideProj (g := fun y => K (y, t))
      (fun y => (hasDerivAt_squareLine (q := (y, t)) (hKd _)).differentiableAt) fun y hy => ?_
    rw [(hasDerivAt_squareLine (q := (y, t)) (hKd _)).deriv]
    exact h.square_across (y, t) ⟨hy, ht⟩
  have hKz : ∀ q ∈ unitSquare, (K q).2.2 ∈ Ioo (0 : ℝ) 1 := fun q hq => by
    simpa using (h.square_mem q hq).2
  have hbase : ∀ k : Fin n, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
      (G k u).2.2 = (K q).2.2 → u = level (!top) ∧ q.2 = level top := by
    intro k u hu q hq e
    rw [h.square_level q hq] at e
    have e' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hatt k)
    simp only [h.square_level (x k, level top)
      ⟨Ioo_subset_Icc_self (h.mem k), level_mem_Icc top⟩] at e'
    cases top
    · simp only [level, Bool.not_false, if_true, Bool.false_eq_true, if_false] at e' ⊢
      have h1 : (G k u).2.2 ≤ (G k 1).2.2 := (hmono k).monotoneOn hu (by simp) hu.2
      have h2 : (K (0, 0)).2.2 ≤ (K (0, q.2)).2.2 := hηmono.monotoneOn (by simp) hq.2 hq.2.1
      exact ⟨(hmono k).injOn hu (by simp) (show (G k u).2.2 = (G k 1).2.2 by linarith),
        hηmono.injOn hq.2 (by simp) (show (K (0, q.2)).2.2 = (K (0, 0)).2.2 by linarith)⟩
    · simp only [level, Bool.not_true, if_true, Bool.false_eq_true, if_false] at e' ⊢
      have h1 : (G k 0).2.2 ≤ (G k u).2.2 := (hmono k).monotoneOn (by simp) hu hu.1
      have h2 : (K (0, q.2)).2.2 ≤ (K (0, 1)).2.2 := hηmono.monotoneOn hq.2 (by simp) hq.2.2
      exact ⟨(hmono k).injOn hu (by simp) (show (G k u).2.2 = (G k 0).2.2 by linarith),
        hηmono.injOn hq.2 (by simp) (show (K (0, q.2)).2.2 = (K (0, 1)).2.2 by linarith)⟩
  have hinside : ∀ k : Fin n, ∀ u ∈ Icc (0 : ℝ) 1, u ≠ level top → G k u ∈ openCube := by
    intro k u hu hne
    have e1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hatt k)
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hface k)
    have hin := hKz (x k, level top) ⟨Ioo_subset_Icc_self (h.mem k), level_mem_Icc top⟩
    refine ⟨⟨?_, h.curve_mem k u hu⟩, ?_⟩
    · show (G k u).1 ∈ Ioo (0 : ℝ) 1
      rw [h.curve_centred k u hu]; norm_num
    · cases top
      · simp only [level, Bool.not_false, if_true, Bool.false_eq_true, if_false]
          at e1 e2 hne hin
        have h1 : (G k 0).2.2 < (G k u).2.2 := hmono k (by simp) hu (hu.1.lt_of_ne' hne)
        have h2 : (G k u).2.2 ≤ (G k 1).2.2 := (hmono k).monotoneOn hu (by simp) hu.2
        exact ⟨by linarith, by linarith [hin.2]⟩
      · simp only [level, Bool.not_true, if_true, Bool.false_eq_true, if_false] at e1 e2 hne hin
        have h1 : (G k u).2.2 < (G k 1).2.2 := hmono k hu (by simp) (hu.2.lt_of_ne hne)
        have h2 : (G k 0).2.2 ≤ (G k u).2.2 := (hmono k).monotoneOn (by simp) hu hu.1
        exact ⟨by linarith [hin.1], by linarith⟩
  have hindep : ∀ k : Fin n, ∀ u ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv (G k) u, ((1 : ℝ), w k u, (0 : ℝ))] := fun k u hu => by
    rw [LinearIndependent.pair_iff]
    intro r r' e
    have h0 : (deriv (G k) u).1 = 0 := LatticeConjectures.Skein.apply_deriv_eq_zero_of_eqOn
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (b := 1 / 2) ((hGc k).differentiable (by simp) u) hu
      (h.curve_centred k)
    have e1 := congrArg Prod.fst e
    have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero, h0, mul_zero, zero_add, mul_one, add_zero] at e1 e3
    exact ⟨(mul_eq_zero.1 e3).resolve_right (h.rises k u hu).ne', e1⟩
  have himm : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ K q) := fun q hq => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨v1, v2⟩ := v
    have e : ((v1, v2) : ℝ × ℝ) = v1 • ((1 : ℝ), (0 : ℝ)) + v2 • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [e, map_add, map_smul, map_smul] at hv
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hv
    have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero, (h.fderiv_square hq).2.1, mul_zero, zero_add] at e2 e3
    obtain rfl : v2 = 0 := (mul_eq_zero.1 e3).resolve_right (h.square_rises q hq).ne'
    simp only [zero_mul, add_zero] at e2
    simp [(mul_eq_zero.1 e2).resolve_right (h.square_across q hq).ne']
  have hleg : ∀ k : Fin n,
      IsLegAt (G k) (fun u => (1, w k u, 0)) K (!top) top (x k) := fun k => by
    have hq : (x k, level top) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self (h.mem k), level_mem_Icc top⟩
    obtain ⟨hz1, hz2, hz3⟩ := h.fderiv_square hq
    have hA₁ := h.square_across _ hq
    have hB₁ := h.square_rises _ hq
    have h0 : (deriv (G k) (level (!top))).1 = 0 :=
      LatticeConjectures.Skein.apply_deriv_eq_zero_of_eqOn
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (b := 1 / 2) ((hGc k).differentiable (by simp) _)
        (level_mem_Icc _) (h.curve_centred k)
    refine ⟨hatt k, ?_, ?_⟩
    · set A₁ := (fderiv ℝ K (x k, level top) (1, 0)).2.1
      set A₂ := (fderiv ℝ K (x k, level top) (0, 1)).2.1
      set B₁ := (fderiv ℝ K (x k, level top) (0, 1)).2.2
      set dy := (deriv (G k) (level (!top))).2.1
      set dz := (deriv (G k) (level (!top))).2.2
      have hout : -outward (!top) = outward top := by cases top <;> simp [outward]
      rw [hout]
      refine ⟨(outward top * dy - dz / B₁ * outward top * A₂) / A₁, dz / B₁,
        div_pos (h.rises k _ (level_mem_Icc _)) hB₁, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · simp [h0, hz1, hz3]
      · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        field_simp
        ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, hz2]
        field_simp
        ring
    · simp only [det3, hz1, hz2, hz3, mul_zero, mul_one, zero_mul]
      nlinarith [mul_pos hA₁ hB₁]
  have hcol : ∀ t : Bool, (starGraph n top).baseColour col (0 : Fin 1) t =
      tensorList (RibbonDiagramB.endObjs (if t then S else R)) := fun t => by
    refine congrArg tensorList ?_
    show List.map _ (if t = top then List.ofFn (fun k : Fin n => (k, !top)) else []) = _
    cases t <;> cases top <;>
      simp [hR, hS, starGraph, RibbonGraphB.legColour, RibbonGraphB.upward, List.map_ofFn,
        Function.comp_def]
  have hattached : ∀ (k : Fin n) (c : Fin 1), (k, !top) ∈ (starGraph n top).legs c top :=
    fun k _ => by
      show (k, !top) ∈ (if top = top then List.ofFn (fun k : Fin n => (k, !top)) else [])
      rw [if_pos rfl]
      exact List.mem_ofFn.2 ⟨k, rfl⟩
  have hfree : ∀ (k : Fin n) (e : Bool), (starGraph n top).IsFree (k, e) ↔ e = top := by
    intro k e
    refine ⟨fun hf => ?_, fun he => ⟨rfl, fun c t => ?_⟩⟩
    · by_contra he
      obtain rfl : e = !top := by revert he; cases e <;> cases top <;> simp
      exact hf.2 (0 : Fin 1) top (hattached k 0)
    · show (k, e) ∉ (if t = top then List.ofFn (fun k : Fin n => (k, !top)) else [])
      split_ifs <;> simp [he]
  have hlegs : ∀ t, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ y ∈ xs, y ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun (p : Fin n × Bool) y =>
        IsLegAt (G p.1) (fun u => (1, w p.1 u, 0)) K p.2 t y)
        (if t = top then List.ofFn (fun k : Fin n => (k, !top)) else []) xs := fun t => by
    by_cases ht : t = top
    swap
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, by simp [ht]⟩
    subst ht
    refine ⟨List.ofFn x, List.sortedLT_iff_pairwise.2
      (List.pairwise_ofFn.2 fun i j hij => h.strictMono hij), fun y hy => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy
      exact h.mem k
    rw [if_pos rfl]
    refine List.forall₂_iff_get.2 ⟨by simp, fun i hi hi' => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact hleg ⟨i, by simpa using hi⟩
  have hfreeEnd : ∀ k : Fin n, IsVerticalEnd (G k) (fun u => (1, w k u, 0)) top top
      (1 / 2, (G k (level top)).2.1) (1, 0) := fun k => by
    have hs : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] (level top),
        (G k u).2.1 = (G k (level top)).2.1 ∧ w k u = 0 := h.straight k
    have h0 := hs.self_of_nhdsWithin (level_mem_Icc top)
    refine ⟨hface k, by simp [h0.2], ?_⟩
    filter_upwards [hs, self_mem_nhdsWithin] with u h1 hu
    exact ⟨h.curve_centred k u hu, h1.1, by simp [h1.2, h0.2]⟩
  let D : Diagram A B :=
    { graph := starGraph n top
      colouring :=
        { ribbon := col
          coupon := fun c => eqToHom ((congrArg
              (fun c => (starGraph n top).baseColour col c false)
                (Subsingleton.elim (α := Fin 1) c 0)).trans (hcol false)) ≫
            ((RibbonDiagramB.rowIso R).hom ≫ φ ≫ (RibbonDiagramB.rowIso S).inv) ≫
            eqToHom ((congrArg (fun c => (starGraph n top).baseColour col c true)
                (Subsingleton.elim (α := Fin 1) c 0)).trans (hcol true)).symm }
      strand := G
      framing := fun k u => (1, w k u, 0)
      plaque := fun _ => K
      boundary_covered := fun t p hp => by
        rw [hpts] at hp
        by_cases ht : t = top
        · subst ht
          rw [if_pos rfl] at hp
          obtain ⟨k, rfl⟩ := hp
          exact ⟨(k, t), (hfree k t).2 rfl, hface k⟩
        · rw [if_neg ht] at hp
          exact absurd hp (Set.notMem_empty _)
      plaque_upward := fun _ => h.square_rises
      strand_contDiff := hGc
      framing_contDiff := fun k => contDiff_const.prodMk ((hw k).prodMk contDiff_const)
      plaque_contDiff := fun _ => hKc
      framing_independent := hindep
      plaque_immersion := fun _ => himm
      annular_periodic := fun _ hr => by simp [starGraph] at hr
      strand_injective := fun k k' u u' hu hu' e => by
        obtain rfl : k = k' := h.injective k k' u hu u' hu' e
        exact ⟨rfl, Or.inl ((hmono k).injOn hu hu' (congrArg (fun p => p.2.2) e))⟩
      plaque_injective := fun c c' q q' hq hq' e => by
        refine ⟨Subsingleton.elim (α := Fin 1) c c', ?_⟩
        have e3 : q.2 = q'.2 := hηmono.injOn hq.2 hq'.2 (by
          show (K (0, q.2)).2.2 = (K (0, q'.2)).2.2
          rw [← h.square_level q hq, ← h.square_level q' hq', e])
        refine Prod.ext ((hKy q.2 hq.2).injOn hq.1 hq'.1 ?_) e3
        show (K (q.1, q.2)).2.1 = (K (q'.1, q.2)).2.1
        rw [show ((q'.1, q.2) : ℝ × ℝ) = q' from Prod.ext rfl e3, Prod.mk.eta, e]
      strand_plaque := fun k c u q hu hq e => ⟨!top, top, hattached k c,
        hbase k u hu q hq (congrArg (fun p => p.2.2) e)⟩
      legs_attached := fun _ => hlegs
      strand_mem_openCube := fun k u hu hf => hinside k u hu (hf top ((hfree k top).2 rfl))
      plaque_mem_openCube := fun _ q hq => ⟨⟨by
        show (K q).1 ∈ Ioo (0 : ℝ) 1
        rw [h.square_centred q hq]; norm_num, (h.square_mem q hq).1⟩, hKz q hq⟩
      free_end := fun ⟨k, e⟩ hp => by
        obtain rfl : e = top := (hfree k e).1 hp
        refine ⟨e, (((1 : ℝ) / 2, (G k (level e)).2.1), ((1 : ℝ), (0 : ℝ)), col k, true), ?_, rfl,
          ?_, hfreeEnd k⟩
        · rw [hpts, if_pos rfl]
          exact ⟨k, rfl⟩
        · show true = ((e == true) == e)
          cases e <;> rfl }
  have hstar : IsPlanarStar D (0 : Fin 1) top :=
    { coupon_eq := fun c => Subsingleton.elim (α := Fin 1) c 0
      leg := fun k => hattached k 0
      ribbon := ⟨(0 : Fin n)⟩
      strand_centred := h.curve_centred
      rises := h.rises
      framed := fun _ _ _ => zero_lt_one
      plaque_centred := h.square_centred
      plaque_level := h.square_level }
  have hy : StrictMono fun k => (G k (level top)).2.1 := fun k k' hkk => by
    have hsep : 0 < ((G k' (level top)).2.1 - (G k (level top)).2.1) *
        ((G k' (level (!top))).2.1 - (G k (level (!top))).2.1) :=
      hstar.separated hkk.ne (level_mem_Icc (!top)) (level_mem_Icc (!top))
        ((hstar.height_base k).trans (hstar.height_base k').symm)
    rw [hatt k, hatt k'] at hsep
    have := hKy _ (level_mem_Icc top) (Ioo_subset_Icc_self (h.mem k))
      (Ioo_subset_Icc_self (h.mem k')) (h.strictMono hkk)
    exact sub_pos.1 ((pos_iff_pos_of_mul_pos hsep).2 (sub_pos.2 this))
  have hlist : ∀ t : Bool, (if t then B else A).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (if t then S else R) := by
    intro t
    have hp := hpts t
    by_cases ht : t = top
    · rw [if_pos ht] at hp
      rw [← Boundary.eq_pointList _ (l := List.ofFn fun k => (((1 : ℝ) / 2,
        (G k (level top)).2.1), ((1 : ℝ), (0 : ℝ)), col k, true))
        (List.pairwise_ofFn.2 fun i j hij => Or.inl (hy hij))
        (fun p => by rw [hp, List.mem_ofFn, mem_range]), List.map_ofFn]
      cases t <;> subst ht <;> simp [hR, hS, Boundary.ptObj, Function.comp_def]
    · rw [if_neg ht] at hp
      rw [← Boundary.eq_pointList _ (l := []) List.Pairwise.nil (fun p => by simp [hp])]
      cases t <;> cases top <;> first | exact absurd rfl ht | simp [hR, hS]
  refine ⟨D, hlist false, hlist true, ?_, presentedVal_eq_of_arrow hθ hA hB (hlist false)
    (hlist true) ((arrow_presentedVal_of_planarStar hθ hA hB hstar).trans
      (RibbonGraphB.Assembly.arrow_mk_eqToHom _ _ _))⟩
  refine Prod.ext ?_ ?_
  · show D.strandFigure = _
    simp only [Prod.fst_sup, Prod.fst_iSup, sup_eq_union, union_empty, iSup_eq_iUnion]
    refine Set.ext fun z => ?_
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, u, hu, r, hr, r', hr', e, rfl⟩
      exact ⟨k, u, hu, r, hr, r', hr', e, by simp [D, starGraph, outward]⟩
    · rintro ⟨k, u, hu, r, hr, r', hr', e, rfl⟩
      exact ⟨k, u, hu, r, hr, r', hr', e, by simp [D, starGraph, outward]⟩
  · show D.couponFigure = _
    simp only [Prod.snd_sup, Prod.snd_iSup, sup_eq_union, curveFigureOn_snd, iSup_eq_iUnion,
      iUnion_empty, empty_union]
    have : Nonempty (Fin D.graph.coupons) := ⟨(0 : Fin 1)⟩
    refine (congrArg range (funext fun c => ?_)).trans range_const
    exact Prod.ext rfl (RibbonGraphB.Assembly.arrow_mk_eqToHom _ _ _)

/-- **The slab with one coupon.**  The data give a diagram between the boundary of the points
over the face and the empty one, whose figure in the slab is that of the curves and the square
and whose value is the colour `φ` of the square. -/
theorem IsStarData.exists_diagram [NeZero n] (h : IsStarData top a b γ ν κ x m l)
    (hθ : TensorCat.IsRibbon θ) (col : Fin n → C) {R S : FreeMonoidalCategory (C × Bool)}
    (hR : RibbonDiagramB.endObjs R = if top then [] else List.ofFn col)
    (hS : RibbonDiagramB.endObjs S = if top then List.ofFn col else [])
    (φ : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj S) {A B : Boundary C} (hA : A.IsCentred)
    (hB : B.IsCentred)
    (hpts : ∀ t, (if t then B else A).pts = if t = top then range (fun k =>
      (((1 : ℝ) / 2, (γ k (if top then b k else a k)).2.1), ((1 : ℝ), (0 : ℝ)), col k, true))
      else ∅) :
    ∃ (D : Diagram A B) (eA : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
      (eB : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs S),
      D.figure.map (heightMap fun t => m + l * t) =
        (⨆ k, curveFigureOn (Icc (a k) (b k)) (γ k) (ν k) 1 (col k)) ⊔
          (∅, {(unitSquare.domRestrict κ, Arrow.mk ((RibbonDiagramB.rowIso R).hom ≫ φ ≫
            (RibbonDiagramB.rowIso S).inv))}) ∧
      D.presentedVal hθ hA hB =
        (rowComparison A R eA).hom ≫ φ ≫ (rowComparison B S eB).inv := by
  obtain ⟨G, w, K, hn, hGc, hw, hKc, hend, hsq, hfig⟩ := h.exists_normal C
  obtain ⟨D, eA, eB, hD, hval⟩ := hn.exists_smooth_diagram hGc hw hKc hθ col hR hS φ hA hB
    (by simpa only [hend] using hpts)
  refine ⟨D, eA, eB, ?_, hval⟩
  rw [hD]
  refine Prod.ext ?_ ?_
  · show _ '' _ = _
    simp only [Prod.fst_sup, Prod.fst_iSup, sup_eq_union, union_empty, iSup_eq_iUnion,
      image_iUnion]
    exact iUnion_congr fun k => congrArg Prod.fst (hfig k 1 (col k))
  · show _ '' _ = _
    simp only [Prod.snd_sup, Prod.snd_iSup, sup_eq_union, curveFigureOn_snd, iSup_eq_iUnion,
      iUnion_empty, empty_union, image_singleton]
    exact congrArg (fun f => {(f, _)}) (funext fun q => hsq q.1 q.2)

/-- **The bottom slab**: the curves leave the top base of the square for the level `m + l`. -/
theorem exists_starSlab_bottom [NeZero n] (h : IsStarData true a b γ ν κ x m l)
    (hθ : TensorCat.IsRibbon θ) (col : Fin n → C) {R : FreeMonoidalCategory (C × Bool)}
    (hR : RibbonDiagramB.endObjs R = List.ofFn col)
    (u : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj R) :
    ∃ (B : Boundary C) (hB : B.IsCentred)
      (eB : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
      (D : Diagram Boundary.empty B),
      B.pts = range (fun k =>
        (((1 : ℝ) / 2, (γ k (b k)).2.1), ((1 : ℝ), (0 : ℝ)), col k, true)) ∧
      D.figure.map (heightMap fun t => m + l * t) =
        (⨆ k, curveFigureOn (Icc (a k) (b k)) (γ k) (ν k) 1 (col k)) ⊔
          (∅, {(unitSquare.domRestrict κ, Arrow.mk ((RibbonDiagramB.rowIso
            FreeMonoidalCategory.unit).hom ≫ u ≫ (RibbonDiagramB.rowIso R).inv))}) ∧
      D.presentedVal hθ Boundary.isCentred_empty hB =
        (rowComparison Boundary.empty .unit map_ptObj_empty).hom ≫ u ≫
          (rowComparison B R eB).inv := by
  obtain ⟨B, hB, hpts⟩ := h.exists_boundary col
  obtain ⟨D, eA, eB, hfig, hval⟩ := h.exists_diagram hθ col (R := .unit) rfl
    (by simpa using hR) u Boundary.isCentred_empty hB fun t => by
      cases t <;> simp [hpts, Boundary.empty]
  exact ⟨B, hB, eB, D, hpts, hfig, hval⟩

/-- **The top slab**: the curves come from the level `m` to the bottom base of the square. -/
theorem exists_starSlab_top [NeZero n] (h : IsStarData false a b γ ν κ x m l)
    (hθ : TensorCat.IsRibbon θ) (col : Fin n → C) {R : FreeMonoidalCategory (C × Bool)}
    (hR : RibbonDiagramB.endObjs R = List.ofFn col)
    (φ : RibbonDiagramB.obj R ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) :
    ∃ (A : Boundary C) (hA : A.IsCentred)
      (eA : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
      (D : Diagram A Boundary.empty),
      A.pts = range (fun k =>
        (((1 : ℝ) / 2, (γ k (a k)).2.1), ((1 : ℝ), (0 : ℝ)), col k, true)) ∧
      D.figure.map (heightMap fun t => m + l * t) =
        (⨆ k, curveFigureOn (Icc (a k) (b k)) (γ k) (ν k) 1 (col k)) ⊔
          (∅, {(unitSquare.domRestrict κ, Arrow.mk ((RibbonDiagramB.rowIso R).hom ≫ φ ≫
            (RibbonDiagramB.rowIso FreeMonoidalCategory.unit).inv))}) ∧
      D.presentedVal hθ hA Boundary.isCentred_empty = (rowComparison A R eA).hom ≫ φ ≫
        (rowComparison Boundary.empty .unit map_ptObj_empty).inv := by
  obtain ⟨A, hA, hpts⟩ := h.exists_boundary col
  obtain ⟨D, eA, eB, hfig, hval⟩ := h.exists_diagram hθ col (S := .unit) (by simpa using hR)
    rfl φ hA Boundary.isCentred_empty fun t => by
      cases t <;> simp [hpts, Boundary.empty]
  exact ⟨A, hA, eA, D, hpts, hfig, hval⟩

end Slab

end BordismPresentation.ModularFunctor
