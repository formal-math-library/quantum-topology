import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CapCircle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CubeReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.EncircledCube
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumBase
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumCollar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumValue
import Canon.Other.Proofs.QuantumGroup.Unrolled.KirbyColour
import Mathlib.Analysis.Convex.Topology

/-!
# Self-sums varied in a column of the collar

The self-sums that differ from one in the cube of a thin column across the glued sphere are read
by one link beside the unit circle. A motion turns the circle into a flat one round the column,
so their invariants are one linear function of an encircling followed by the drawing in the cube:
a combination of drawings that all encirclings by Kirby colours kill gives a relation of the
invariants.

## Main results

* `Canon.ColouredTriple.IsSelfSum.sum_mul_eq_zero_of_column`
-/

noncomputable section

open CategoryTheory Set Function Metric Filter
open scoped Real Manifold ContDiff Topology

namespace Canon

open Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace Skein

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon}

/-- Maps that agree on the cube move a picture in the cube in the same way. -/
private lemma RibbonPicture.map_congr_closedBox {f g : E3 → E3} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (h : EqOn f g closedBox)
    (hv : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj) (hP : P.points ⊆ closedBox) :
    (P.map f : SpacePicture κ Coupon) = P.map g := by
  have hconv : Convex ℝ (closedBox : Set E3) := by
    intro u hu w hw a b ha hb hab k
    have e : (a • u + b • w) k = a * u k + b * w k := by simp
    obtain ⟨u1, u2⟩ := abs_le.1 (hu k)
    obtain ⟨w1, w2⟩ := abs_le.1 (hw k)
    rw [e, abs_le]
    constructor <;> nlinarith
  have hint : (interior (closedBox : Set E3)).Nonempty := ⟨0, mem_interior.2
    ⟨ball 0 1, fun z hz k => ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le z k)).trans
      (mem_ball_zero_iff.1 hz).le, isOpen_ball, mem_ball_self one_pos⟩⟩
  have hfd : ∀ z ∈ P.points, fderiv ℝ f z = fderiv ℝ g z := fun z hz =>
    (uniqueDiffOn_convex hconv hint z (hP hz)).eq (hf z).hasFDerivAt.hasFDerivWithinAt
      ((hg z).hasFDerivAt.hasFDerivWithinAt.congr h (h (hP hz)))
  have key : ∀ v : TangentBundle (𝓡 3) E3, v.proj ∈ P.points →
      tangentMap (𝓡 3) (𝓡 3) f v = tangentMap (𝓡 3) (𝓡 3) g v := fun v hv => by
    refine Bundle.TotalSpace.ext (h (hP hv)) (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) f v.proj v.2 = mfderiv (𝓡 3) (𝓡 3) g v.proj v.2
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, hfd _ hv]
    rfl
  refine Prod.ext ?_ ?_
  · refine image_congr fun d hd => ?_
    have hd' : d.framed.proj ∈ P.points := .inl ⟨d, hd, rfl⟩
    exact Prod.ext (key _ hd') (Prod.ext (key _ ((hv d hd).symm ▸ hd')) rfl)
  · exact image_congr fun c hc => Prod.ext
      (funext fun p => h (hP (.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩)))) rfl

variable {k : ℝ}

private lemma narrow_pos (hk : 0 < k) : ∀ i : Fin 3, 0 < ![k, 1, k] i := fun i => by
  fin_cases i <;> simp [hk]

/-- A straight row inside the column stays one in narrower and shifted coordinates. -/
private lemma IsStraightRow.map_narrow {s : List (TangleEnd κ)} {x : Fin s.length → ℝ} {a b : ℝ}
    (hP : IsStraightRow P s x a b) (hpts : ∀ z ∈ P.points, |z 0| ≤ 1 ∧ |z 2| ≤ 1)
    (hk : k ∈ Ioc (0 : ℝ) 1) (h : ℝ) :
    IsStraightRow (P.map (axisAffine ![k, 1, k] !₂[0, h, 0])) s (fun j => k * x j) (a + h)
      (b + h) := by
  set f := axisAffine ![k, 1, k] !₂[0, h, 0]
  have hpre : ∀ z ∈ P.points, f z ∈ columnBox (a + h) (b + h) → z ∈ columnBox a b := fun z hz hm =>
    ⟨(hpts z hz).1, (hpts z hz).2, by
      have := hm.2.2.1
      simp [f] at this
      linarith, by
      have := hm.2.2.2
      simp [f] at this
      linarith⟩
  refine ⟨fun i j hij => mul_lt_mul_of_pos_left (hP.strictMono hij) hk.1, fun j => ?_, ?_,
    fun j y hy => ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hk.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk.2).trans_lt (hP.abs_lt j)
  · refine eq_empty_of_forall_notMem fun q hq => ?_
    obtain ⟨⟨q', hq', rfl⟩, p, hp⟩ := hq
    exact hP.coupons.subset
      ⟨hq', p, hpre _ (.inr (mem_iUnion₂.2 ⟨q', hq', p, rfl⟩)) hp⟩
  · obtain ⟨d, hd, e⟩ := hP.covered j (y - h) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨_, mem_image_of_mem _ hd, ?_⟩
    show f d.framed.proj = _
    rw [show d.framed.proj = _ from e]
    ext i
    fin_cases i <;> simp [f]
  · rintro _ ⟨d, hd, rfl⟩ hm
    obtain ⟨j, h0, h2, ⟨hl0, hl⟩, ⟨hc, hs⟩, hd0, hd2⟩ :=
      hP.straight d hd (hpre _ (.inl ⟨d, hd, rfl⟩) hm)
    have hco : ∀ (i : Fin 3) (v : TangentBundle (𝓡 3) E3),
        coord i (tangentMap (𝓡 3) (𝓡 3) f v) = ![k, 1, k] i * coord i v := fun i v =>
      (congrArg (coord i) (tangentMap_axisAffine _ _ v.proj v.2)).trans (axisScale_apply _ v.2 i)
    refine ⟨j, ?_, ?_, ⟨?_, ?_⟩, ⟨hc, ?_⟩, ?_, ?_⟩
    · show f d.framed.proj 0 = _
      simp [f, h0]
    · show f d.framed.proj 2 = _
      simp [f, h2]
    · exact (hco _ _).trans (by simp [show coord 2 d.framed = 0 from hl0])
    · simp only [RibbonPoint.framed, RibbonPoint.direction] at hl ⊢
      simp only [hco]
      simp
      nlinarith [mul_pos hk.1 hl]
    · revert hs
      simp only [RibbonPoint.direction, hco]
      cases (s.get j).2 <;> simp
    · exact (hco _ _).trans (by simp [hd0])
    · exact (hco _ _).trans (by simp [hd2])

/-- A drawing stays one in narrower coordinates. -/
private lemma IsDrawing.map_narrow {s t : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}
    (h : IsDrawing P d) (hk : k ∈ Ioc (0 : ℝ) 1) :
    IsDrawing (P.map (axisAffine ![k, 1, k] 0)) d := by
  have hmem : ∀ z ∈ P.points, z 1 ∈ Icc (-1 : ℝ) 1 := fun z hz => abs_le.1 (h.1 z hz).2.1
  have hle : ∀ u : ℝ, |u| < 1 → |k * u| < 1 := fun u hu => by
    rw [abs_mul, abs_of_pos hk.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk.2).trans_lt hu
  have := isDrawing_map_axisAffine (P := P) (narrow_pos hk.1) 0 (D := d) (a := -1) (b := 1)
    (by simp) (by simp)
    (fun z hz _ => ⟨by simpa using hle _ (h.1 z hz).1, by simpa using hle _ (h.1 z hz).2.2⟩)
    (fun q hq p p' _ => hmem _ (.inr (mem_iUnion₂.2 ⟨q, hq, p', rfl⟩))) h.2.1
    (by rw [RibbonPicture.restrict_eq_self (U := {z : E3 | z 1 ∈ Icc (-1 : ℝ) 1}) hmem]; exact
      h.2.2)
  rwa [RibbonPicture.restrict_eq_self] at this
  rw [RibbonPicture.points_map]
  rintro _ ⟨z, hz, rfl⟩
  simpa using hmem z hz

/-- A picture that is a straight row off a set and on the part of the column in the set is one. -/
private lemma IsStraightRow.glue {P₀ R : SpacePicture κ Coupon} {s : List (TangleEnd κ)}
    {x : Fin s.length → ℝ} {a b a' b' : ℝ} {K : Set E3} (h₀ : IsStraightRow P₀ s x a b)
    (hoff : P.restrict Kᶜ = P₀.restrict Kᶜ) (hin : P.restrict K = R)
    (hR : IsStraightRow R s x a' b') (hK : ∀ z ∈ K, z ∈ columnBox a b → z ∈ columnBox a' b') :
    IsStraightRow P s x a b := by
  subst hin
  refine ⟨h₀.strictMono, h₀.abs_lt, eq_empty_of_forall_notMem fun q hq => ?_, fun j y hy => ?_,
    fun d hd hm => ?_⟩
  · obtain ⟨hq, p, hp⟩ := hq
    by_cases hpK : q.1 p ∈ K
    · exact hR.coupons.subset ⟨⟨hq, p, hpK⟩, p, hK _ hpK hp⟩
    · exact h₀.coupons.subset
        ⟨((congrArg RibbonPicture.coupons hoff).subset ⟨hq, p, hpK⟩).1, p, hp⟩
  · by_cases hzK : (!₂[x j, y, 0] : E3) ∈ K
    · obtain ⟨d, hd, e⟩ := hR.covered j y (by
        simpa using (hK _ hzK (h₀.mem_columnBox j hy)).2.2)
      exact ⟨d, hd.1, e⟩
    · obtain ⟨d, hd, e⟩ := h₀.covered j y hy
      refine ⟨d, ((congrArg RibbonPicture.ribbons hoff).superset ⟨hd, ?_⟩).1, e⟩
      rw [show d.framed.proj = _ from e]
      exact hzK
  · by_cases hdK : d.framed.proj ∈ K
    · exact hR.straight d ⟨hd, hdK⟩ (hK _ hdK hm)
    · exact h₀.straight d ((congrArg RibbonPicture.ribbons hoff).subset ⟨hd, hdK⟩).1 hm

end Skein

namespace ColouredTriple

open CircleSurgery UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}

/-- The stack over the narrowed cube is the cube of the column. -/
private lemma capStack_narrow {c : ℝ} {z : E3} (hz : z ∈ closedBox) :
    capStack (4 / 3 * c) (axisAffine ![3 / 4, 1, 3 / 4] !₂[0, 3, 0] z) = capColumn c z := by
  have hb : ∀ u : ℝ, |u| ≤ 1 → |3 / 4 * u| ≤ 1 := fun u hu => by
    rw [abs_mul]
    norm_num
    linarith
  have h1 := abs_le.1 (hz 1)
  have h := capStack_eq_capColumn (c := c) (c' := 4 / 3 * c) (k := 3 / 4) (by ring)
    (z := !₂[z 0, z 1 + 3, z 2]) (by simpa using hb _ (hz 0))
    ⟨by simpa using show (2 : ℝ) ≤ z 1 + 3 by linarith,
      by simpa using show z 1 + 3 ≤ 4 by linarith⟩
    (by simpa using hb _ (hz 2))
  convert h using 2 <;> ext i <;> fin_cases i <;> simp

/-- The cube of the column is below the radii of the circle round the stack. -/
private lemma norm_capColumn_cube {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 20)) {z : E3}
    (hz : z ∈ closedBox) : ‖capColumn c z‖ ≤ 2 * (27 / 25 * (11 / 10)) := by
  obtain ⟨h1, h1'⟩ := abs_le.1 (hz 1)
  rw [capColumn_apply c (by linarith)]
  set w := 26 / 25 - z 1 / 50 with hw
  have hn : ‖(11 / 5 : ℝ) • (!₂[c * z 0 * w, z 1 / 50 - 26 / 25, c * z 2] : E3)‖ ^ 2 =
      121 / 25 * ((c * z 0 * w) ^ 2 + w ^ 2 + (c * z 2) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, hw, mul_pow, sq_abs]
    ring
  have hb : ∀ u : ℝ, |u| ≤ 1 → (c * u) ^ 2 ≤ (1 / 20) ^ 2 := fun u hu => by
    refine sq_le_sq' ?_ ?_ <;> nlinarith [abs_le.1 hu, hc.1, hc.2]
  have hwl : 0 ≤ w := by linarith
  have hwu : w ≤ 53 / 50 := by linarith
  have hw2 : w ^ 2 ≤ (53 / 50) ^ 2 := pow_le_pow_left₀ hwl hwu 2
  have hxw : (c * z 0 * w) ^ 2 ≤ (1 / 20) ^ 2 * (53 / 50) ^ 2 := by
    rw [mul_pow (c * z 0) w 2]
    exact mul_le_mul (hb _ (hz 0)) hw2 (sq_nonneg _) (by norm_num)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
  rw [hn]
  linarith [hb _ (hz 2)]

/-- **Relations of self-sums.** Self-sums that vary one in the cube of a thin column across the
glued sphere have invariants with a linear relation, if every encircling by a Kirby colour of
non-integral degree kills that combination of the drawings in the cube. -/
theorem IsSelfSum.sum_mul_eq_zero_of_column
    (h : X.IsSelfSum Y φ₁ φ₂ e t x) (hconn : ConnectedSpace Y.manifold.carrier)
    (hY : Y.IsCompatible)
    (hoff : ∃ e₀, ∃ s ∈ interior (Y.graph.domain e₀),
      Y.graph.curve e₀ s ∉ φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4 ∧
      ∀ g, weightDegree g (Y.graph.strandColour e₀) → g ∉ integralDegrees)
    (hP : ∃ q ∈ t, Projective q.1) {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 20))
    {x' : Fin t.length → ℝ} (hx : ∀ j, x j = c * x' j) {δ : ℝ} (hδ : 0 < δ)
    {χ : E3 → X.manifold.carrier} (hχ : IsPositiveEmbedding X.manifold.orientation χ)
    (hχe : ∀ z ∈ columnBox (-(1 + δ)) (1 + δ), χ z = e (φ₁ (capColumn c z))) {n : ℕ}
    {d : Fin n → SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t}
    {P : Fin n → SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    {a : Fin n → ℂ}
    (hzero : ∀ α : ℂ, (∀ m : ℤ, α ≠ m) →
      ((kirbyColour r α).sum fun U z =>
          z • (SlicedTangle.encircling true t U).eval id fun _ _ f => f) ≫
        ∑ i, a i • (d i).eval id (fun _ _ f => f) = 0)
    (G : Fin n → EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier)
    (hG : ∀ i, (G i).numEnds = 0)
    (η : ∀ i, singularHomology 1 ↥(G i).imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hshow : ∀ i, ShowsInCube χ (G i) (d i) δ x' x' (P i))
    (hsame : ∀ i, (RibbonPicture.ofGraph (G i)).restrict (χ '' closedBox)ᶜ =
      (RibbonPicture.ofGraph X.graph).restrict (χ '' closedBox)ᶜ)
    (hclass : ∀ i, X.AgreesOutside (G i) (η i) (χ '' closedBox))
    (v : Fin n → ℂ) (hv : ∀ i, IsCGPInvariant ⟨X.manifold, G i, hG i, η i⟩ (v i)) :
    ∑ i, a i * v i = 0 := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₁⟩⟩
  · simp
  have hxlt : ∀ j, |x' j| < 1 := (hshow i₁).below.abs_lt
  -- the reading beside the circle
  obtain ⟨L, U, hap, τ, ψ, σ, G₀, g, ⟨hU1, hUc, hUf⟩, hτ, hg, hR, hG₀, hgi, hcore, hpole, hwin⟩ :=
    h.exists_circleReading (fun X hX _ => X.exists_surgery_isReadBy hX) hconn hY hoff
  let J := L.join U hap
  set F := ψ ∘ toSphereThree with hF
  set V := J.toLink.imageᶜ
  have hinj : InjOn F V := hg.injOn_comp_toSphereThree
  have hFd : ∀ z ∈ V, MDifferentiableAt (𝓡 3) (𝓡 3) F z := fun z hz =>
    (hg.isLocalDiffeomorphAt_comp_toSphereThree hz).mdifferentiableAt (by simp)
  have hFinj : ∀ z ∈ V, Injective (mfderiv (𝓡 3) (𝓡 3) F z) := fun z hz =>
    (bijective_differential (hg.isLocalDiffeomorphAt_comp_toSphereThree hz) (by simp)).injective
  -- the stack
  set c' := 4 / 3 * c with hc'd
  have hc' : c' ∈ Ioc (0 : ℝ) (1 / 15) :=
    ⟨mul_pos (by norm_num) hc.1, by linarith [hc.2, hc'd]⟩
  set C' := capStack c'
  set E := windowMap ∘ C' with hE
  have hpos := isPositiveEmbedding_windowMap_capStack hc'
  have hr : ∀ z, C' z ∈ range boxShell := capStack_mem_range_boxShell (Ioc_subset_Icc_self hc')
  have hn3 : ∀ z, ‖C' z‖ ∈ Ioo (2 : ℝ) 3 := norm_capStack_mem (Ioc_subset_Icc_self hc')
  have hshell : ∀ z, C' z ∈ collarShell := fun z =>
    ⟨by linarith [(hn3 z).1], by linarith [(hn3 z).2]⟩
  set f := e ∘ φ₁ with hf
  have hEV : ∀ z, E z ∈ V := fun z => (hwin _ (hr z) (hn3 z).2.le).1
  have hFE : ∀ z, F (E z) = f (C' z) := fun z => (hwin _ (hr z) (hn3 z).2.le).2
  have hfd : ∀ u ∈ collarShell, MDifferentiableAt (𝓡 3) (𝓡 3) f u := fun u hu =>
    MDifferentiableAt.comp u
      ((h.exterior.isLocalDiffeomorphAt _ (h.collar₁ hu)).mdifferentiableAt (by simp))
      ((h.chart₁.isLocalDiffeomorph u).mdifferentiableAt (by simp))
  have hCd : Differentiable ℝ C' := (contDiff_capStack c').differentiable (by simp)
  have hEd : ∀ z, MDifferentiableAt (𝓡 3) (𝓡 3) E z := fun z =>
    hpos.2.1.mdifferentiableAt (by simp)
  have hpull : ∀ {H : SpaceRibbonGraph r}, H.1.image ⊆ V → ∀ {S : Set E3}, S ⊆ V →
      (((RibbonPicture.ofGraph H.1).restrict S).map F : RibbonPicture (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier) =
        (((RibbonPicture.ofGraph H.1).map F : RibbonPicture (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier)).restrict (F '' S) :=
    fun {H} hH {S} hS => by
    rw [RibbonPicture.restrict_map]
    refine congrArg _ (RibbonPicture.restrict_congr _ fun z hz => ?_)
    rw [RibbonPicture.points_ofGraph] at hz
    exact (hinj.mem_image_iff hS (hH hz)).symm
  have hG₀V : G₀.1.image ⊆ V := fun z hz => disjoint_right.1 hR.disjoint hz
  -- the collar
  obtain ⟨P₀, hP₀, hP₀d, hP₀e⟩ := h.exists_restrict_collar
  have hP₀U : ∀ {S : Set E3}, ∀ z ∈ (P₀.restrict S).points, z ∈ S := by
    rintro S z (⟨q, hq, rfl⟩ | hz)
    · exact hq.2
    · obtain ⟨q, hq, -⟩ := mem_iUnion₂.1 hz
      exact (eq_empty_iff_forall_notMem.1 hP₀.coupons q hq.1).elim
  have hopen : IsOpen (range boxShell) :=
    IsLocalDiffeomorph.isOpen_range (f := boxShell) fun u => isLocalDiffeomorphAt_boxShell u
  have hgerm : ∀ u ∈ range boxShell, ‖u‖ < 3 → F ∘ windowMap =ᶠ[𝓝 u] f := fun u hu hu3 => by
    filter_upwards [(hopen.inter isOpen_ball).mem_nhds ⟨hu, mem_ball_zero_iff.2 hu3⟩] with w hw
      using (hwin w hw.1 (mem_ball_zero_iff.1 hw.2).le).2
  have hwd : ∀ u ∈ range boxShell, MDifferentiableAt (𝓡 3) (𝓡 3) windowMap u := fun u hu =>
    (isLocalDiffeomorphAt_windowMap hu).mdifferentiableAt (by simp)
  have hG₀S : ∀ S : Set E3, (RibbonPicture.ofGraph G₀.1).restrict (E '' S) =
      (P₀.restrict (C' '' S)).map windowMap := fun S => by
    refine RibbonPicture.eq_of_map_eq hinj hFinj
      ((RibbonPicture.points_restrict_subset _ _).trans
        ((RibbonPicture.points_ofGraph _).le.trans hG₀V)) ?_
      (fun q hq => RibbonPicture.direction_proj G₀.1 q hq.1) ?_ ?_
    · rw [RibbonPicture.points_map]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, -, rfl⟩ := hP₀U z hz
      exact hEV w
    · rintro _ ⟨q, hq, rfl⟩
      exact congrArg windowMap (hP₀d q hq.1)
    · rw [hpull hG₀V (image_subset_iff.2 fun z _ => hEV z), hG₀,
        RibbonPicture.map_map_of_eventuallyEq (P := P₀.restrict (C' '' S)) (g := windowMap)
          (f := F) (k := f) (fun q hq => hP₀d q hq.1)
          (fun z hz => by
            obtain ⟨w, -, rfl⟩ := hP₀U z hz
            exact hgerm _ (hr w) (hn3 w).2)
          (fun z hz => by
            obtain ⟨w, -, rfl⟩ := hP₀U z hz
            exact hwd _ (hr w))
          (fun z hz => by
            obtain ⟨w, -, rfl⟩ := hP₀U z hz
            exact hFd _ (hEV w)),
        ← hP₀e _ (image_subset_iff.2 fun z _ => hshell z), image_image, image_image]
      exact congrArg _ (image_congr fun z _ => hFE z)
  -- the cube
  set A := axisAffine (![3 / 4, 1, 3 / 4] : Fin 3 → ℝ) !₂[0, 3, 0] with hA
  have hAd : Differentiable ℝ A := (contDiff_axisAffine _ _).differentiable (by simp)
  set K₀ := A '' (closedBox : Set E3)
  have hbox : (closedBox : Set E3) ⊆ columnBox (-(1 + δ)) (1 + δ) :=
    closedBox_subset_columnBox hδ.le
  have hcomp : IsCompact (closedBox : Set E3) := by
    rw [closedBox_eq_columnBox]
    exact isCompact_columnBox _ _
  have hCA₀ : ∀ z ∈ closedBox, C' (A z) = capColumn c z := fun z hz => capStack_narrow hz
  have hK : IsCompact (E '' K₀) :=
    (hcomp.image hAd.continuous).image hpos.2.1.continuous
  have hKV : E '' K₀ ⊆ V := image_subset_iff.2 fun z _ => hEV z
  have hFK : F '' (E '' K₀) = χ '' closedBox := by
    rw [image_image, image_image]
    exact image_congr fun z hz => by rw [hFE, hCA₀ z hz, hχe z (hbox hz)]; rfl
  -- the members
  have hmem : ∀ i, ∃ (H : SpaceRibbonGraph r)
      (g' : Fin J.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      (⟨X.manifold, G i, hG i, η i⟩ : ColouredTriple r).IsReadBy J ψ H g' ∧
      (RibbonPicture.ofGraph H.1).map F = RibbonPicture.ofGraph (G i) ∧
      (RibbonPicture.ofGraph H.1).restrict (E '' K₀)ᶜ =
        (RibbonPicture.ofGraph G₀.1).restrict (E '' K₀)ᶜ ∧
      H.1.image ⊆ G₀.1.image ∪ E '' K₀ ∧ g' = g := fun i => by
    obtain ⟨H, g', hRi, hPi, hoi, hsub, hdeg, -⟩ :=
      hR.exists_cubeReading hg hG₀ hcore hpole hK (disjoint_right.2 fun z hz => hKV hz) (G i)
        (hG i) (η i) (by rw [hFK]; exact hsame i) (S := ∅) fun p q hpq hq => by
          obtain ⟨j, j', hj, hj', hjη⟩ := hclass i
          let γ : C(Circle, ↥(X.graph.image ∪ χ '' closedBox)ᶜ) :=
            ⟨fun u => ⟨p u, fun hm => hm.elim (p u).2 fun hm => hq u
              (.inl (hFK.symm ▸ hpq u ▸ hm))⟩,
              (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
          have := hjη (loopHomologyClass γ)
          rw [singularHomologyMap_loopHomologyClass, singularHomologyMap_loopHomologyClass,
            show j'.comp γ = q from ContinuousMap.ext fun u =>
              Subtype.ext ((hj' (γ u)).trans (hpq u)),
            show j.comp γ = p from ContinuousMap.ext fun u => Subtype.ext (hj (γ u))] at this
          exact this
    exact ⟨H, g', hRi, hPi, hoi, hsub,
      funext fun k => hdeg k univ isOpen_univ (subset_univ _) (disjoint_empty _)⟩
  choose H g' hRi hPi hoi hsub hg' using hmem
  obtain rfl : g' = fun _ => g := funext hg'
  have hHV : ∀ i, (H i).1.image ⊆ V := fun i z hz => disjoint_right.1 (hRi i).disjoint hz
  -- the motions
  set F₁ := L.toLink.image ∪ (G₀.1.image ∪ E '' K₀)
  have hJimg : J.toLink.image = L.toLink.image ∪ U.toLink.image :=
    SpatialFramedLink.image_join hap
  have hF₁ : IsClosed F₁ :=
    L.toLink.isCompact_image.isClosed.union (G₀.1.isCompact_image.isClosed.union hK.isClosed)
  have hpage : ∀ u ∈ range boxShell, 2 * (27 / 25 * (11 / 10)) < ‖u‖ → ‖u‖ < 3 →
      windowMap u ∈ F₁ → ∃ (j : Fin t.length) (s : ℝ), 0 < s ∧ u = s • !₂[c * x' j, -1, 0] := by
    intro u hu hlo hhi hm
    obtain ⟨hnot, hval⟩ := hwin u hu hhi.le
    rcases hm with hm | hm | ⟨z, ⟨w, hw, rfl⟩, hz⟩
    · exact (hnot (hJimg ▸ .inl hm)).elim
    · have hu' : u ∈ collarShell := ⟨by linarith, by linarith⟩
      have hmX : f u ∈ ((RibbonPicture.ofGraph X.graph).restrict (f '' {u})).points := by
        refine Skein.RibbonPicture.mem_points_restrict ?_ (mem_image_of_mem f rfl)
        rw [← hG₀, RibbonPicture.points_map]
        exact ⟨windowMap u, (RibbonPicture.points_ofGraph _).symm.subset hm, hval⟩
      rw [hP₀e {u} (singleton_subset_iff.2 hu'), RibbonPicture.points_map] at hmX
      obtain ⟨w, hw, -⟩ := hmX
      obtain rfl : w = u := hP₀U w hw
      rcases RibbonPicture.points_restrict_subset _ _ hw with ⟨q, hq, hqe⟩ | hw'
      · obtain ⟨-, j, s, k, hs, he, -⟩ := hP₀.straight q hq
        exact ⟨j, s, hs, hqe.symm.trans (he.trans (by rw [hx j]))⟩
      · simp [hP₀.coupons] at hw'
    · have e' : C' (A w) = u := windowMap_injOn (hr _) hu hz
      rw [← e', hCA₀ w hw] at hlo
      linarith [norm_capColumn_cube hc hw]
  have hUV : ∀ k s, U.curve k s ∉ V := fun k s hm =>
    hm (hJimg ▸ .inr (mem_iUnion.2 ⟨k, s, rfl⟩))
  have hcirc : Disjoint F₁ (Link.unlink 1).image := disjoint_right.2 fun z hz hm => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
    let k₀ : Fin U.numComponents := ⟨0, hU1 ▸ Nat.zero_lt_one⟩
    have hz' : (Link.unlink 1).curve i s = U.curve k₀ (-s) := by
      rw [hUc]
      fin_cases i
      ext j
      fin_cases j <;> simp [Link.unlink, Link.unitCircleAt]
    rw [hz'] at hm
    rcases hm with hm | hm | hm
    · obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
      exact hap l k₀ u (-s) hu
    · exact hUV k₀ (-s) (hG₀V hm)
    · exact hUV k₀ (-s) (hKV hm)
  obtain ⟨Φ, hΦF, hΦU⟩ := exists_ambientIsotopy_capCircle hc hxlt hF₁ hpage hcirc
  obtain ⟨Ψ, hΨ⟩ := exists_ambientIsotopy_eqOn_id hpos (isCompact_closedBall (0 : E3) 8)
  have hΨg : ∀ z ∈ ball (0 : E3) 8, Ψ.toFun 1 ∘ E =ᶠ[𝓝 z] id := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hΨ w (ball_subset_closedBall hw)
  have hΨd : Differentiable ℝ (Ψ.toFun 1) := (Ψ.smooth_at 1).differentiable (by simp)
  have hback : ∀ {R : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))},
      (∀ q ∈ R.ribbons, q.direction.proj = q.framed.proj) → R.points ⊆ ball 0 8 →
      ((R.map E : SpacePicture _ _).map (Ψ.toFun 1) : SpacePicture _ _) = R := by
    intro R hd hb
    rw [RibbonPicture.map_map_of_eventuallyEq (g := E) (f := Ψ.toFun 1) (k := id) hd
      (fun z hz => hΨg z (hb hz)) (fun z _ => hEd z) (fun z _ => (hΨd _).mdifferentiableAt),
      RibbonPicture.map_id_self]
  have hpre : ∀ {S : Set E3}, S ⊆ ball 0 8 → Ψ.toFun 1 ⁻¹' S = E '' S := fun {S} hS =>
    Set.ext fun z => ⟨fun hz => ⟨Ψ.toFun 1 z, hz, Ψ.injective_at 1
      (hΨ _ (ball_subset_closedBall (hS hz)))⟩, by
      rintro ⟨w, hw, rfl⟩
      show Ψ.toFun 1 (E w) ∈ S
      rwa [hΨ w (ball_subset_closedBall (hS hw))]⟩
  have hcol8 : columnBox (-2) 5 ⊆ ball (0 : E3) 8 := fun z hz => by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_le.1 hz.1, abs_le.1 hz.2.1, hz.2.2.1, hz.2.2.2]
  set J₂ := (J.stage Φ 1).stage Ψ 1
  have hmove : ∀ T : SpaceRibbonGraph r, T.1.image ⊆ G₀.1.image ∪ E '' K₀ →
      ∃ T₂ : SpaceRibbonGraph r,
        RibbonPicture.ofGraph T₂.1 = (RibbonPicture.ofGraph T.1).map (Ψ.toFun 1) ∧
        T₂.1.image = Ψ.toFun 1 '' (Φ.toFun 1 '' T.1.image) ∧
        ∀ Ω, T₂.valueWithLoops J₂.toFramedLink Ω = T.valueWithLoops J.toFramedLink Ω := by
    intro T hT
    obtain ⟨T₁, hT₁, hT₁i, hT₁v⟩ := T.exists_moved_valueWithLoops Φ
    obtain ⟨T₂, hT₂, hT₂i, hT₂v⟩ := T₁.exists_moved_valueWithLoops Ψ
    refine ⟨T₂, ?_, by rw [hT₂i, hT₁i], fun Ω => (hT₂v (J.stage Φ 1) Ω).trans (hT₁v J Ω)⟩
    have hid := RibbonPicture.map_map_of_eventuallyEq (g := id) (f := Φ.toFun 1) (k := id)
      (RibbonPicture.direction_proj T.1)
      (fun z hz => hΦF z (.inr (hT ((RibbonPicture.points_ofGraph _).le hz))))
      (fun z _ => mdifferentiableAt_id)
      (fun z _ => ((Φ.smooth_at 1).differentiable (by simp) _).mdifferentiableAt)
    rw [RibbonPicture.map_id_self] at hid
    rw [hT₂, hT₁, hid]
  obtain ⟨Q₀, hQ₀, -, -⟩ := hmove G₀ subset_union_left
  choose Q hQ hQi hQv using fun i => hmove (H i) (hsub i)
  -- the row of the self-sum
  set x'' := fun j => 3 / 4 * x' j
  have hx'' : ∀ j, |x'' j| < 3 / 4 := fun j => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    linarith [hxlt j]
  have hrow₀ : IsStraightRow (RibbonPicture.ofGraph Q₀.1) t x'' (-2) 5 := by
    refine hP₀.isStraightRow_capStack hc' (fun j => by rw [hx, hc'd]; ring)
      (fun j => (hx'' j).trans (by norm_num)) (RibbonPicture.direction_proj Q₀.1) ?_
    have hQB : (RibbonPicture.ofGraph Q₀.1).restrict (columnBox (-2) 5) =
        ((P₀.restrict (C' '' columnBox (-2) 5)).map windowMap : SpacePicture _ _).map
          (Ψ.toFun 1) := by
      rw [hQ₀, RibbonPicture.restrict_map, hpre hcol8, hG₀S]
    have hQB8 : ((RibbonPicture.ofGraph Q₀.1).restrict (columnBox (-2) 5)).points ⊆ ball 0 8 := by
      rw [hQB, RibbonPicture.points_map, RibbonPicture.points_map]
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hP₀U z hz
      show Ψ.toFun 1 (E w) ∈ ball 0 8
      rw [hΨ w (ball_subset_closedBall (hcol8 hw))]
      exact hcol8 hw
    have hEB : ((RibbonPicture.ofGraph Q₀.1).restrict (columnBox (-2) 5)).map E =
        (RibbonPicture.ofGraph G₀.1).restrict (E '' columnBox (-2) 5) := by
      refine RibbonPicture.eq_of_map_eq (V := univ) (Ψ.injective_at 1).injOn
        (fun z _ => Ψ.injective_mfderiv_toFun 1 z) (subset_univ _) (subset_univ _) ?_
        (fun q hq => RibbonPicture.direction_proj G₀.1 q hq.1) ?_
      · rintro _ ⟨q, hq, rfl⟩
        exact congrArg E (RibbonPicture.direction_proj Q₀.1 q hq.1)
      · rw [hback (R := (RibbonPicture.ofGraph Q₀.1).restrict (columnBox (-2) 5))
          (fun q hq => RibbonPicture.direction_proj Q₀.1 q hq.1) hQB8, hQ₀,
          RibbonPicture.restrict_map, hpre hcol8]
    refine RibbonPicture.eq_of_map_eq (f := windowMap) (V := range boxShell) windowMap_injOn
      (fun z hz => (bijective_differential (isLocalDiffeomorphAt_windowMap hz) (by simp)).injective)
      ?_ (fun z hz => ?_) ?_ (fun q hq => hP₀d q hq.1) ?_
    · rw [RibbonPicture.points_map]
      rintro _ ⟨z, -, rfl⟩
      exact hr z
    · obtain ⟨w, -, rfl⟩ := hP₀U z hz
      exact hr w
    · rintro _ ⟨q, hq, rfl⟩
      exact congrArg C' (RibbonPicture.direction_proj Q₀.1 q hq.1)
    · rw [RibbonPicture.map_map_of_eventuallyEq
        (P := (RibbonPicture.ofGraph Q₀.1).restrict (columnBox (-2) 5))
        (g := C') (f := windowMap) (k := E) (fun q hq => RibbonPicture.direction_proj Q₀.1 q hq.1)
        (fun z _ => Eventually.of_forall fun _ => rfl) (fun z _ => (hCd z).mdifferentiableAt)
        (fun z _ => hwd _ (hr z)), hEB, hG₀S]
  have hK₀ : K₀ ⊆ columnBox 2 4 := by
    rintro _ ⟨w, hw, rfl⟩
    have h0 := abs_le.1 (hw 0)
    have h1 := abs_le.1 (hw 1)
    have h2 := abs_le.1 (hw 2)
    refine ⟨abs_le.2 ?_, abs_le.2 ?_, ?_⟩ <;> simp [hA] <;> constructor <;> linarith
  have hVcol : columnBox 2 4 ⊆ columnBox (-2) 5 := columnBox_subset (by norm_num) (by norm_num)
  have hEinj : Injective E := hpos.1.injective
  have hQoff : ∀ i, (RibbonPicture.ofGraph (Q i).1).restrict K₀ᶜ =
      (RibbonPicture.ofGraph Q₀.1).restrict K₀ᶜ := fun i => by
    rw [hQ i, hQ₀, RibbonPicture.restrict_map, RibbonPicture.restrict_map, preimage_compl,
      hpre ((hK₀.trans hVcol).trans hcol8), hoi i]
  -- the cube of a member
  set R := fun i => (P i).restrict (closedBox : Set E3)
  have hRbox : ∀ i, (R i).points ⊆ closedBox := fun i z hz => by
    obtain ⟨h0, h1, h2⟩ := (hshow i).isDrawing.1 z hz
    intro k
    fin_cases k
    exacts [h0.le, h1, h2.le]
  have hPd : ∀ i, ∀ q ∈ (P i).ribbons, q.direction.proj = q.framed.proj := fun i q hq => by
    have hm := (congrArg RibbonPicture.ribbons (hshow i).restrict_eq).superset ⟨q, hq, rfl⟩
    exact hχ.1.injective (RibbonPicture.direction_proj (G i) _ hm.1 :)
  have hQin : ∀ i, (RibbonPicture.ofGraph (Q i).1).restrict K₀ = (R i).map A := fun i => by
    have hRd : ∀ q ∈ (R i).ribbons, q.direction.proj = q.framed.proj := fun q hq => hPd i q hq.1
    have hAR : ∀ q ∈ ((R i).map A : SpacePicture _ _).ribbons,
        q.direction.proj = q.framed.proj := by
      rintro _ ⟨q, hq, rfl⟩
      exact congrArg A (hRd q hq)
    have hin : (RibbonPicture.ofGraph (H i).1).restrict (E '' K₀) =
        ((R i).map A : SpacePicture _ _).map E := by
      refine RibbonPicture.eq_of_map_eq hinj hFinj
        ((RibbonPicture.points_restrict_subset _ _).trans
          ((RibbonPicture.points_ofGraph _).le.trans (hHV i))) ?_
        (fun q hq => RibbonPicture.direction_proj (H i).1 q hq.1) ?_ ?_
      · rw [RibbonPicture.points_map]
        rintro _ ⟨z, -, rfl⟩
        exact hEV z
      · rintro _ ⟨q, hq, rfl⟩
        exact congrArg E (hAR q hq)
      · have hz : ∀ z ∈ (R i).points, z ∈ {z : E3 | |z 0| < 1} ∩ ({z | |z 2| < 1} ∩
            {z | z 1 ∈ Ioo (-(1 + δ)) (1 + δ)}) := fun z hz => by
          obtain ⟨h0, h1, h2⟩ := (hshow i).isDrawing.1 z hz
          obtain ⟨h1, h1'⟩ := abs_le.1 h1
          exact ⟨h0, h2, by linarith, by linarith⟩
        have hO : IsOpen ({z : E3 | |z 0| < 1} ∩ ({z | |z 2| < 1} ∩
            {z | z 1 ∈ Ioo (-(1 + δ)) (1 + δ)})) :=
          (isOpen_lt (by fun_prop) continuous_const).inter
            ((isOpen_lt (by fun_prop) continuous_const).inter
              (isOpen_Ioo.preimage (by fun_prop)))
        have hcd : Differentiable ℝ (capColumn c) :=
          (contDiff_capColumn c).differentiable (by simp)
        have hCA : Differentiable ℝ (C' ∘ A) := hCd.comp hAd
        have hcs : ∀ z ∈ (R i).points, capColumn c z ∈ collarShell := fun z hz => by
          rw [← capStack_narrow (c := c) (hRbox i hz)]
          exact hshell _
        rw [hpull (hHV i) hKV, hPi i, hFK,
          RibbonPicture.restrict_image_of_subset hχ.1.injective (hshow i).restrict_eq hbox,
          RibbonPicture.map_map_of_eventuallyEq (g := E) (f := F) (k := f ∘ C') hAR
            (fun z _ => Eventually.of_forall fun w => hFE w) (fun z _ => hEd z)
            (fun z _ => hFd _ (hEV z)),
          RibbonPicture.map_map_of_eventuallyEq (g := A) (f := f ∘ C') (k := f ∘ (C' ∘ A)) hRd
            (fun z _ => Eventually.of_forall fun _ => rfl) (fun z _ => (hAd z).mdifferentiableAt)
            (fun z _ => (hfd _ (hshell _)).comp _ (hCd _).mdifferentiableAt),
          ← RibbonPicture.map_map_of_eventuallyEq (g := C' ∘ A) (f := f) (k := f ∘ (C' ∘ A)) hRd
            (fun z _ => Eventually.of_forall fun _ => rfl) (fun z _ => (hCA z).mdifferentiableAt)
            (fun z _ => hfd _ (hshell _)),
          RibbonPicture.map_congr_closedBox hCA hcd hCA₀ hRd (hRbox i),
          RibbonPicture.map_map_of_eventuallyEq (g := capColumn c) (f := f) (k := χ) hRd
            (fun z hz' => by
              filter_upwards [hO.mem_nhds (hz z hz')] with w hw using
                (hχe w ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩).symm)
            (fun z _ => (hcd z).mdifferentiableAt) fun z hz' => hfd _ (hcs z hz')]
    rw [hQ i, RibbonPicture.restrict_map, hpre ((hK₀.trans hVcol).trans hcol8), hin,
      hback hAR]
    rw [RibbonPicture.points_map]
    exact (image_mono (hRbox i)).trans ((hK₀.trans hVcol).trans hcol8)
  have hRrow : ∀ i {a b : ℝ}, IsStraightRow (R i) t x' a b →
      IsStraightRow ((R i).map A) t x'' (a + 3) (b + 3) := fun i a b hrow =>
    hrow.map_narrow (fun z hz => ⟨hRbox i hz 0, hRbox i hz 2⟩)
      ⟨by norm_num, by norm_num⟩ 3
  have hlevel : ∀ {y : ℝ}, |y| ≤ 1 → columnBox y y ⊆ (closedBox : Set E3) := fun {y} hy z hz k => by
    have : z 1 = y := le_antisymm hz.2.2.2 hz.2.2.1
    fin_cases k
    exacts [hz.1, this ▸ hy, hz.2.1]
  have hlow : ∀ i, IsStraightRow (RibbonPicture.ofGraph (Q i).1) t x'' (-2) 2 := fun i => by
    have hb := hRrow i ((hshow i).below.restrict (a' := -1) (b' := -1) (by linarith) le_rfl
      (hlevel (by norm_num)))
    refine (hrow₀.mono le_rfl (by norm_num)).glue (hQoff i) (hQin i) hb fun z hzK hz => ?_
    obtain ⟨-, -, hzl, -⟩ := hK₀ hzK
    exact ⟨hz.1, hz.2.1, by linarith, by linarith [hz.2.2.2]⟩
  have htop : ∀ i, IsStraightRow (RibbonPicture.ofGraph (Q i).1) t x'' 4 5 := fun i => by
    have hb := hRrow i ((hshow i).above.restrict (a' := 1) (b' := 1) le_rfl (by linarith)
      (hlevel (by norm_num)))
    refine (hrow₀.mono (by norm_num) le_rfl).glue (hQoff i) (hQin i) hb fun z hzK hz => ?_
    obtain ⟨-, -, -, hzu⟩ := hK₀ hzK
    exact ⟨hz.1, hz.2.1, by linarith [hz.2.2.1], by linarith⟩
  have hQV : ∀ i, (RibbonPicture.ofGraph (Q i).1).restrict (columnBox 2 4) = (R i).map A :=
    fun i => by
    rw [← hQin i]
    refine RibbonPicture.restrict_congr _ fun z hz => ⟨fun hzV => ?_, fun hzK => hK₀ hzK⟩
    by_contra hzK
    have hm := RibbonPicture.mem_points_restrict hz (U := K₀ᶜ) hzK
    rw [hQoff i] at hm
    rcases RibbonPicture.points_restrict_subset _ _ hm with hm | hm
    · obtain ⟨j, hj⟩ := hrow₀.exists_place hm (hVcol hzV)
      refine hzK ⟨!₂[x' j, z 1 - 3, 0], fun k => ?_, ?_⟩
      · fin_cases k
        · simpa using (hxlt j).le
        · simpa [abs_le] using And.intro (show (-1 : ℝ) ≤ z 1 - 3 by linarith [hzV.2.2.1])
            (show z 1 - 3 ≤ 1 by linarith [hzV.2.2.2])
        · simp
      · rw [hj]
        ext k
        fin_cases k <;> simp [hA, x'']
    · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hm
      exact hrow₀.coupons.subset ⟨hq, p, hVcol hzV⟩
  have hdraw : ∀ i, IsDrawing (((RibbonPicture.ofGraph (Q i).1).restrict (columnBox 2 4)).map
      (axisAffine (fun _ => 1) !₂[0, -3, 0])) (d i) := fun i => by
    rw [hQV i, RibbonPicture.map_map_of_eventuallyEq (P := R i) (g := A)
      (k := axisAffine (![3 / 4, 1, 3 / 4] : Fin 3 → ℝ) 0) (fun q hq => hPd i q hq.1)
      (fun z _ => Eventually.of_forall fun w => ?_) (fun z _ => (hAd z).mdifferentiableAt)
      (fun z _ => ((contDiff_axisAffine _ _).differentiable (by simp) _).mdifferentiableAt)]
    · exact (hshow i).isDrawing.map_narrow ⟨by norm_num, by norm_num⟩
    · ext k
      fin_cases k <;> simp [hA]
  -- the link
  set L₂ := (L.stage Φ 1).stage Ψ 1
  set C := (U.stage Φ 1).stage Ψ 1
  have himg : ∀ (M : SpatialFramedLink) (B : AmbientIsotopy),
      (M.stage B 1).toFramedLink.image = B.toFun 1 '' M.toFramedLink.image := fun M B => by
    rw [SpatialFramedLink.toFramedLink_image_eq, SpatialFramedLink.toFramedLink_image_eq]
    simp only [Link.image, image_iUnion, ← range_comp]
    rfl
  have hC : ∀ k u, C.curve k u =
      !₂[3 / 4 * Real.cos (2 * π * u), 0, -(3 / 4 * Real.sin (2 * π * u))] := fun k u => by
    show Ψ.toFun 1 (Φ.toFun 1 (U.curve k u)) = _
    rw [show U.curve k u = _ from hUc k u, hΦU]
    refine hΨ _ (ball_subset_closedBall (hcol8 ⟨?_, ?_, ?_⟩))
    · simp [abs_mul]
      nlinarith [Real.abs_cos_le_one (2 * π * u)]
    · simp [abs_mul]
      nlinarith [Real.abs_sin_le_one (2 * π * u)]
    · norm_num
  have hCf : ∀ k, C.framingNumber k = 0 := fun k => by
    have e₁ := SpatialFramedLink.framingNumber_eq_of_isotopy (F := U) (G := U.stage Φ 1)
      (Equiv.refl _) Φ (fun _ => .id) (fun _ _ => rfl)
      (fun k => ((U.stage Φ 1).isFraming k).homotopic_refl) k
    have e₂ := SpatialFramedLink.framingNumber_eq_of_isotopy (F := U.stage Φ 1) (G := C)
      (Equiv.refl _) Ψ (fun _ => .id) (fun _ _ => rfl)
      (fun k => (C.isFraming k).homotopic_refl) k
    exact e₂.trans (e₁.trans (hUf k))
  have hL₂ : Disjoint L₂.toFramedLink.image (columnBox (-2) 5) := disjoint_left.2 fun z hz hb => by
    rw [himg, himg, SpatialFramedLink.toFramedLink_image_eq] at hz
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
    rw [(hΦF w (.inl hw)).self_of_nhds] at hb
    have : E (Ψ.toFun 1 w) = w := Ψ.injective_at 1 (hΨ _ (ball_subset_closedBall (hcol8 hb)))
    exact hEV _ (by rw [this]; exact hJimg ▸ .inl hw)
  let eL : Fin J₂.toFramedLink.numComponents ≃
      Fin C.toFramedLink.numComponents ⊕ Fin L₂.toFramedLink.numComponents :=
    finSumFinEquiv.symm.trans (Equiv.sumComm (Fin L.numComponents) (Fin U.numComponents))
  have hband : ∀ i, J₂.toFramedLink.band i =
      Sum.elim C.toFramedLink.band L₂.toFramedLink.band (eL i) := fun i => by
    induction i using Fin.addCases with
    | left i =>
      show _ = Sum.elim C.toFramedLink.band L₂.toFramedLink.band
        (Sum.swap (finSumFinEquiv.symm (Fin.castAdd U.numComponents i)))
      erw [finSumFinEquiv_symm_apply_castAdd]
      funext s
      show (⟨Ψ.toFun 1 (Φ.toFun 1 ((L.join U hap).curve _ s)),
        fderiv ℝ (Ψ.toFun 1) (Φ.toFun 1 ((L.join U hap).curve _ s)) (fderiv ℝ (Φ.toFun 1)
          ((L.join U hap).curve _ s) ((L.join U hap).framing _ s))⟩ : TangentBundle (𝓡 3) E3) = _
      rw [SpatialFramedLink.join_curve_left, SpatialFramedLink.join_framing_left]
      rfl
    | right j =>
      show _ = Sum.elim C.toFramedLink.band L₂.toFramedLink.band
        (Sum.swap (finSumFinEquiv.symm (Fin.natAdd L.numComponents j)))
      erw [finSumFinEquiv_symm_apply_natAdd]
      funext s
      show (⟨Ψ.toFun 1 (Φ.toFun 1 ((L.join U hap).curve _ s)),
        fderiv ℝ (Ψ.toFun 1) (Φ.toFun 1 ((L.join U hap).curve _ s)) (fderiv ℝ (Φ.toFun 1)
          ((L.join U hap).curve _ s) ((L.join U hap).framing _ s))⟩ : TangentBundle (𝓡 3) E3) = _
      rw [SpatialFramedLink.join_curve_right, SpatialFramedLink.join_framing_right]
      rfl
  -- the colours
  choose α hα using fun i => QuotientAddGroup.mk_surjective (g i)
  have hαn : ∀ i (m : ℤ), α i ≠ m := fun i m he =>
    notMem_integralDegrees.1 (hgi i) m (by rw [← hα i, he])
  set Ω : Fin J.numComponents → UnrolledWeightModule r →₀ ℂ := fun i => kirbyColour r (α i)
  let i₀ : Fin C.toFramedLink.numComponents := ⟨0, show 0 < U.numComponents by omega⟩
  obtain ⟨W, hW⟩ := SpaceRibbonGraph.exists_linearMap_encircledCube hx'' hP Q₀ C hU1 hC hCf
    L₂.toFramedLink hL₂ fun j => Ω (eL.symm (.inr j))
  set k₀ := eL.symm (.inl i₀)
  set D : (endsObject id t ⟶ endsObject id t) := (kirbyColour r (α k₀)).sum fun U z =>
    z • (SlicedTangle.encircling true t U).eval id fun _ _ f => f
  have hvi : ∀ i, v i = J.normalizedValue r (W (D ≫ (d i).eval id fun _ _ f => f)) := fun i => by
    have hproj : (H i).HasProjectiveStrand := by
      obtain ⟨q, hq, hqp⟩ := hP
      obtain ⟨j, rfl⟩ := List.get_of_mem hq
      obtain ⟨p, hp, hpe⟩ := (hlow i).covered j 0 ⟨by norm_num, by norm_num⟩
      have hcolour := ((hlow i).isEnd ⟨by norm_num, by norm_num⟩ hp hpe).1
      rw [hQ i] at hp
      obtain ⟨p₀, ⟨e', u, -, ρ, -, rfl⟩, rfl⟩ := hp
      exact ⟨e', by rwa [show (H i).1.strandColour e' = _ from hcolour]⟩
    rw [(hv i).eq_normalizedValue hτ hg (hRi i) (fun k => notMem_integralDegrees.1 (hgi k)) hproj
      (Ω := Ω) fun k => ⟨α k, hαn k, hα k, rfl⟩, ← hQv i Ω]
    refine congrArg _ ?_
    have hJH : Disjoint J.toFramedLink.image (H i).1.image := by
      rw [SpatialFramedLink.toFramedLink_image_eq]
      exact disjoint_right.2 fun z hz => hHV i hz
    have hJC : ∀ M : SpatialFramedLink, M.toLink.image ⊆ J.toLink.image →
        Disjoint ((M.stage Φ 1).stage Ψ 1).toFramedLink.image (Q i).1.image := fun M hM => by
      rw [himg, himg, hQi i, disjoint_image_iff (Ψ.injective_at 1),
        disjoint_image_iff (Φ.injective_at 1), SpatialFramedLink.toFramedLink_image_eq]
      exact disjoint_of_subset_left hM (disjoint_right.2 fun z hz => hHV i hz)
    have hCQ := hJC U (hJimg ▸ subset_union_right)
    have hVoff : (RibbonPicture.ofGraph (Q i).1).restrict (columnBox 2 4)ᶜ =
        (RibbonPicture.ofGraph Q₀.1).restrict (columnBox 2 4)ᶜ := by
      rw [← RibbonPicture.restrict_restrict _ (compl_subset_compl.2 hK₀), hQoff i,
        RibbonPicture.restrict_restrict _ (compl_subset_compl.2 hK₀)]
    rw [SpaceRibbonGraph.valueWithLoops_eq_sum_single eL hband hU1 i₀ hCQ
      (hJC L (hJimg ▸ subset_union_left)) Ω]
    show ∑ z ∈ (Ω k₀).support, _ = _
    simp only [(hW (Q i) (d i) hVoff (hdraw i) (hlow i) (htop i)).2 _ hCQ]
    simp only [D, Finsupp.sum, Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul,
      smul_eq_mul]
    rfl
  simp only [hvi, SpatialFramedLink.normalizedValue, ← mul_div_assoc, ← Finset.sum_div]
  rw [show ∑ i, a i * W (D ≫ (d i).eval id fun _ _ f => f) =
      W (D ≫ ∑ i, a i • (d i).eval id fun _ _ f => f) by
    simp only [Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, smul_eq_mul],
    hzero _ (hαn k₀), map_zero, zero_div]

end ColouredTriple

end Canon

end
