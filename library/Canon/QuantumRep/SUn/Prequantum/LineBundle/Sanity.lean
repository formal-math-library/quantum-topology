/-
Tests for the line bundles over the moduli space of flat SU(n)-connections.
-/
import Canon.Lemmas.Supplements.PrequantumIntegrality.Generator
import Canon.Lemmas.Supplements.PrequantumIntegrality.Power
import Canon.QuantumRep.SUn.Moduli.Sanity
import Canon.QuantumRep.SUn.Prequantum.LineBundle
import Canon.StatementNotions.PublishedConnection
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Tests for `Supplements.ModuliLineBundle`

The projection is onto, every fibre is a circle and near every point of the whole moduli space the
bundle has a continuous section: it is the circle bundle of a line bundle.  Tangent vectors have
unique horizontal lifts, the bracket of two horizontal fields has the vertical part that the Chern
form says, and every point over the start of a smooth family of representations, reducible ones
included, begins a continuous lift of the family that is horizontal over the irreducible locus.

The Chern forms other than zero that are multiples of the form `ω` of the moduli space are the
integral multiples of `(2n / gcd(n, d))ω`.  Over the irreducible locus the bundles with such a form
are the prequantum line bundles `StatementNotions.PrequantumCircleBundle` for it.
-/

noncomputable section

namespace Supplements.LineBundle.Sanity

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff Real

variable {g n : ℕ} {d : ZMod n} (L : ModuliLineBundle g n d)

/-- The bundle lies over every point of the moduli space. -/
theorem proj_surjective : Function.Surjective L.proj :=
  L.isQuotientMap_proj.surjective

/-- The projection is invariant under the rotations. -/
theorem proj_smul (c : Circle) (p : L.Total) : L.proj (c • p) = L.proj p :=
  ((L.proj_eq_iff p (c • p)).2 ⟨c, rfl⟩).symm

/-- The fibre through a point is a circle: `c ↦ c • p` is a closed embedding onto it. -/
theorem isClosedEmbedding_orbit (p : L.Total) :
    Topology.IsClosedEmbedding (fun c : Circle => c • p) ∧
      Set.range (fun c : Circle => c • p) = L.proj ⁻¹' {L.proj p} := by
  refine ⟨(continuous_id.smul continuous_const).isClosedEmbedding fun c c' h => ?_, ?_⟩
  · change c • p = c' • p at h
    have h1 : (c'⁻¹ * c) • p = p := by
      rw [mul_smul, h, ← mul_smul, inv_mul_cancel, one_smul]
    exact (inv_mul_eq_one.1 (L.free _ p h1)).symm
  · ext q
    simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨c, hc⟩ => hc ▸ proj_smul L c p, fun h => (L.proj_eq_iff p q).1 h.symm⟩

/-- Near every point there is a continuous function that is multiplied by `c` under the rotation
by `c` and is not zero at the point: the average of an extension of `c • p ↦ c`. -/
theorem exists_equivariant_function (p : L.Total) :
    ∃ F : L.Total → ℂ, Continuous F ∧ F p ≠ 0 ∧
      ∀ (c : Circle) (q : L.Total), F (c • q) = c * F q := by
  obtain ⟨F₀, hF₀⟩ := ContinuousMap.exists_extension (isClosedEmbedding_orbit L p).1
    (⟨fun c => (c : ℂ), continuous_subtype_val⟩ : C(Circle, ℂ))
  have h0 : ∀ c : Circle, F₀ (c • p) = c := fun c => DFunLike.congr_fun hF₀ c
  let f : L.Total → ℝ → ℂ := fun q t => ((Circle.exp t)⁻¹ : Circle) * F₀ (Circle.exp t • q)
  have hf : Continuous f.uncurry := by
    refine (continuous_subtype_val.comp ((Circle.exp.continuous.comp continuous_snd).inv)).mul
      (F₀.continuous.comp ?_)
    exact (Circle.exp.continuous.comp continuous_snd).smul continuous_fst
  refine ⟨fun q => ∫ t in (0 : ℝ)..2 * π, f q t,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 (2 * π), ?_, ?_⟩
  · have h1 : ∀ t, f p t = 1 := fun t => by
      simp only [f, h0, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero _)]
    simp only [h1, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    exact_mod_cast Real.two_pi_pos.ne'
  · intro c q
    obtain ⟨s, rfl⟩ := Circle.exp_surjective c
    have h1 : ∀ t, f (Circle.exp s • q) t = (Circle.exp s : ℂ) * f q (t + s) := fun t => by
      simp only [f, Circle.exp_add, mul_smul, mul_inv_rev, Circle.coe_mul, Circle.coe_inv]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]
    have hp : Function.Periodic (f q) (2 * π) := fun t => by
      simp only [f, Circle.exp_add, Circle.exp_two_pi, mul_one]
    simp only [h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (f q) s, zero_add]
    rw [add_comm (2 * π) s, hp.intervalIntegral_add_eq s 0, zero_add]

/-- The bundle is locally trivial over the whole moduli space, reducible points included: near
every point it has a continuous section. -/
theorem exists_local_section (m : SpecialUnitaryModuli g n d) :
    ∃ U : Set (SpecialUnitaryModuli g n d), IsOpen U ∧ m ∈ U ∧
      ∃ σ : U → L.Total, Continuous σ ∧ ∀ x : U, L.proj (σ x) = x := by
  obtain ⟨p, rfl⟩ := proj_surjective L m
  obtain ⟨F, hF, hFp, hFc⟩ := exists_equivariant_function L p
  let V : Set L.Total := {q | F q ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun hF continuous_const
  have hsat : ∀ (c : Circle) (q : L.Total), q ∈ V → c • q ∈ V := fun c q h => by
    simp only [V, Set.mem_ofPred_eq, hFc]
    exact mul_ne_zero (Circle.coe_ne_zero c) h
  let U : Set (SpecialUnitaryModuli g n d) := L.proj '' V
  have hpre : L.proj ⁻¹' U = V := by
    refine Set.Subset.antisymm (fun q hq => ?_) (Set.subset_preimage_image L.proj V)
    obtain ⟨r, hr, hrq⟩ := hq
    obtain ⟨c, rfl⟩ := (L.proj_eq_iff r q).1 hrq
    exact hsat c r hr
  have hU : IsOpen U := L.isQuotientMap_proj.isOpen_preimage.1 (hpre ▸ hV)
  have hu : ∀ q : V, F q / (‖F q‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun q => by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 q.2)]
  let u : V → Circle := fun q => ⟨_, hu q⟩
  have huc : Continuous u := by
    refine Continuous.subtype_mk ((hF.comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp (hF.comp continuous_subtype_val).norm) fun q => ?_) _
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 q.2)
  let s : V → L.Total := fun q => (u q)⁻¹ • q.1
  have hs : Continuous s := huc.inv.smul continuous_subtype_val
  have hinv : ∀ q r : V, L.proj q.1 = L.proj r.1 → s q = s r := fun q r h => by
    obtain ⟨c, hc⟩ := (L.proj_eq_iff q.1 r.1).1 h
    have hur : u r = c * u q := Subtype.ext (by
      change F r / (‖F r‖ : ℂ) = c * (F q / (‖F q‖ : ℂ))
      rw [← hc, hFc, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc])
    change (u q)⁻¹ • q.1 = (u r)⁻¹ • r.1
    rw [hur, ← hc, mul_inv_rev, mul_smul, ← mul_smul c⁻¹, inv_mul_cancel, one_smul]
  have hex : ∀ x : U, ∃ q : V, L.proj q.1 = x := fun x => by
    obtain ⟨q, hq, hqx⟩ := x.2
    exact ⟨⟨q, hq⟩, hqx⟩
  choose r hr using hex
  refine ⟨U, hU, ⟨p, hFp, rfl⟩, s ∘ r, ?_, fun x => (proj_smul L _ _).trans (hr x)⟩
  have hmem : ∀ q : V, L.proj q.1 ∈ U := fun q => ⟨q.1, q.2, rfl⟩
  refine continuous_def.2 fun W hW => ?_
  obtain ⟨S, hS, hSW⟩ := isOpen_induced_iff.1 (hW.preimage hs)
  have hpreS : L.proj ⁻¹' (L.proj '' (S ∩ V)) = S ∩ V := by
    refine Set.Subset.antisymm (fun q hq => ?_) (Set.subset_preimage_image _ _)
    obtain ⟨z, ⟨hzS, hzV⟩, hzq⟩ := hq
    have hqV : q ∈ V := hpre ▸ Set.mem_preimage.2 ⟨z, hzV, hzq⟩
    have hzW : s ⟨z, hzV⟩ ∈ W := (Set.ext_iff.1 hSW ⟨z, hzV⟩).1 hzS
    rw [hinv ⟨z, hzV⟩ ⟨q, hqV⟩ hzq] at hzW
    exact ⟨(Set.ext_iff.1 hSW ⟨q, hqV⟩).2 hzW, hqV⟩
  refine isOpen_induced_iff.2
    ⟨L.proj '' (S ∩ V), L.isQuotientMap_proj.isOpen_preimage.1 (hpreS.symm ▸ hS.inter hV), ?_⟩
  ext x
  simp only [Set.mem_preimage, Function.comp_apply]
  constructor
  · rintro ⟨z, ⟨hzS, hzV⟩, hzx⟩
    have hzW : s ⟨z, hzV⟩ ∈ W := (Set.ext_iff.1 hSW ⟨z, hzV⟩).1 hzS
    rwa [hinv ⟨z, hzV⟩ (r x) (hzx.trans (hr x).symm)] at hzW
  · exact fun h => ⟨(r x).1, ⟨(Set.ext_iff.1 hSW (r x)).2 h, (r x).2⟩, hr x⟩

/-- The part of the circle bundle over the irreducible locus, a manifold. -/
abbrev Irr : Type :=
  {p : L.Total // L.proj p ∈ irreducibleModuli g n d}

/-- The rotation by an angle. -/
def rotation (t : ℝ) (p : Irr L) : Irr L :=
  ⟨Circle.exp t • p.1, by rw [proj_smul]; exact p.2⟩

theorem contMDiff_rotation : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) (𝓡 (moduliDim g n + 1))
    ∞ fun q : ℝ × Irr L => rotation L q.1 q.2 :=
  L.contMDiff_rotation

theorem rotation_zero (p : Irr L) : rotation L 0 p = p :=
  Subtype.ext (by simp [rotation])

/-- The velocity of the rotation of a point. -/
def vertical (p : Irr L) : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) :=
  mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (fun t => rotation L t p) 0 (1 : ℝ)

/-- The connection form is `1` on the velocity of the rotation. -/
theorem θ_vertical (p : Irr L) : L.θ p (vertical L p) = 1 :=
  L.θ_vertical p

/-- The point of the irreducible locus under a point of the bundle. -/
def base (p : Irr L) : irreducibleModuli g n d :=
  ⟨L.proj p.1, p.2⟩

/-- The differential of the projection. -/
def dproj (p : Irr L) :
    EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  letI := (moduliAtlas L.two_le_genus n d).1
  mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) (base L) p

/-- The symplectic form of the moduli space. -/
def omega (hg : 2 ≤ g) (m : irreducibleModuli g n d)
    (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) : ℝ :=
  letI := (moduliAtlas hg n d).1
  (moduliForm hg n d).1 m v w

/-- The rotation is vertical. -/
theorem dproj_vertical (p : Irr L) : dproj L p (vertical L p) = 0 := by
  let := (moduliAtlas L.two_le_genus n d).1
  have hd : MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (fun t => rotation L t p) (0 : ℝ) :=
    ((contMDiff_rotation L).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hb : MDifferentiable (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) (base L) :=
    L.contMDiff_proj.mdifferentiable (by simp)
  have h := mfderiv_comp_apply_of_eq (I' := 𝓡 (moduliDim g n + 1)) (0 : ℝ) (hb p) hd
    (rotation_zero L p) (1 : ℝ)
  have hconst : base L ∘ (fun t => rotation L t p) = fun _ => base L p :=
    funext fun t => Subtype.ext (proj_smul L (Circle.exp t) p.1)
  rw [hconst, mfderiv_const] at h
  exact h.symm

/-- The bundle is the circle bundle of a line bundle with a connection: a tangent vector of the
moduli space has exactly one horizontal lift at a point of the bundle. -/
theorem existsUnique_horizontal (p : Irr L) (v : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    ∃! w, dproj L p w = v ∧ L.θ p w = 0 := by
  let θ : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℝ := L.θ p
  have hu := dproj_vertical L p
  have hθ : θ (vertical L p) = 1 := L.θ_vertical p
  have hD : Function.Surjective (dproj L p) := L.surjective_mfderiv_proj p
  have hker : ∀ x, dproj L p x = 0 → θ x = 0 → x = 0 := by
    intro x hx hx0
    have h1 : Module.finrank ℝ (LinearMap.ker (dproj L p).toLinearMap) = 1 := by
      have h := (dproj L p).toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 hD, finrank_top, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin] at h
      omega
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h1 (x := ⟨vertical L p, hu⟩)
      (fun h => by simp [show vertical L p = 0 from congrArg Subtype.val h] at hθ) ⟨x, hx⟩
    have hc' : c • vertical L p = x := congrArg Subtype.val hc
    rw [← hc', map_smul, hθ, smul_eq_mul, mul_one] at hx0
    rw [← hc', hx0, zero_smul]
  obtain ⟨w, hw⟩ := hD v
  refine ⟨w - θ w • vertical L p, ⟨?_, ?_⟩, fun w' hw' => sub_eq_zero.1 (hker _ ?_ ?_)⟩
  · rw [map_sub, map_smul, hu, smul_zero, sub_zero, hw]
  · exact (map_sub θ _ _).trans (by rw [map_smul, hθ, smul_eq_mul, mul_one, sub_self])
  · rw [map_sub, map_sub, map_smul, hu, smul_zero, sub_zero, hw]
    exact sub_eq_zero.2 hw'.1
  · rw [map_sub, map_sub, map_smul, hθ, smul_eq_mul, mul_one, sub_self, sub_zero]
    exact hw'.2

/-- Smoothness of a vector field on the bundle over the irreducible locus. -/
def IsSmoothField (X : Π p : Irr L, TangentSpace (𝓡 (moduliDim g n + 1)) p) : Prop :=
  ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)).tangent ∞
    fun p => (⟨p, X p⟩ : TangentBundle (𝓡 (moduliDim g n + 1)) (Irr L))

/-- For a one-form with the curvature form `F`, the bracket of two fields that it annihilates has the
value `2πF`. -/
theorem bracket_eq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
    [IsManifold I ∞ P] {θ : Π p : P, TangentSpace I p →L[ℝ] ℝ}
    {F : Π p : P, TangentSpace I p → TangentSpace I p → ℝ} (h : HasCurvatureForm I θ F)
    {X Y : Π p : P, TangentSpace I p}
    (hX : ContMDiff I I.tangent ∞ fun p => (⟨p, X p⟩ : TangentBundle I P))
    (hY : ContMDiff I I.tangent ∞ fun p => (⟨p, Y p⟩ : TangentBundle I P))
    (hX₀ : ∀ p, θ p (X p) = 0) (hY₀ : ∀ p, θ p (Y p) = 0) (p : P) :
    θ p (VectorField.mlieBracket I X Y p) = 2 * π * F p (X p) (Y p) := by
  have h := h X Y hX hY p
  rw [show (fun q => θ q (Y q)) = fun _ => (0 : ℝ) from funext hY₀,
    show (fun q => θ q (X q)) = fun _ => (0 : ℝ) from funext hX₀] at h
  erw [mfderiv_const, sub_self, zero_sub] at h
  rw [← neg_inj, ← neg_mul]
  exact h

variable {L} in
/-- **The curvature** of a bundle with the Chern form `rω`: the bracket of two horizontal fields has
the vertical part `2πrω`. -/
theorem horizontal_bracket {r : ℝ} (h : L.HasChernForm r)
    (X Y : Π p : Irr L, TangentSpace (𝓡 (moduliDim g n + 1)) p) (hX : IsSmoothField L X)
    (hY : IsSmoothField L Y) (hX₀ : ∀ p, L.θ p (X p) = 0) (hY₀ : ∀ p, L.θ p (Y p) = 0)
    (p : Irr L) : L.θ p (VectorField.mlieBracket (𝓡 (moduliDim g n + 1)) X Y p) =
      2 * π * (r * omega L.two_le_genus (base L p) (dproj L p (X p)) (dproj L p (Y p))) :=
  bracket_eq h hX hY hX₀ hY₀ p

/-- Rotations take horizontal curves to horizontal curves. -/
theorem isHorizontalAt_rotation (s t : ℝ) (q : ℝ → Irr L)
    (h : IsHorizontalAt (𝓡 (moduliDim g n + 1)) L.θ q t) :
    IsHorizontalAt (𝓡 (moduliDim g n + 1)) L.θ (fun r => rotation L s (q r)) t := by
  have hd : MDifferentiableAt (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) (rotation L s)
      (q t) :=
    ((contMDiff_rotation L).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  refine ⟨hd.comp t h.1, ?_⟩
  rw [show (fun r => rotation L s (q r)) = rotation L s ∘ q from rfl, mfderiv_comp t hd h.1]
  exact (L.θ_invariant s (q t) _).trans h.2

/-- **Parallel transport**: every point over the start of a smooth family of representations,
reducible ones included, begins a continuous lift of the family that is horizontal wherever the
family is irreducible. -/
theorem exists_lift_through (γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d))
    (hγ : ∀ (x : Fin g × Fin 2) (i j : Fin n), ContDiff ℝ ∞ fun t => ((γ t).1 (some x)).1 i j)
    (p : L.Total) (hp : L.proj p = Quotient.mk'' (γ 0)) :
    ∃ c : ℝ → L.Total, Continuous c ∧ c 0 = p ∧ (∀ t, L.proj (c t) = Quotient.mk'' (γ t)) ∧
      ∀ (t : ℝ) (q : ℝ → Irr L), (∀ᶠ s in nhds t, (q s).1 = c s) →
        IsHorizontalAt (𝓡 (moduliDim g n + 1)) L.θ q t := by
  obtain ⟨c, hc, hproj, hh⟩ := L.exists_horizontal_lift γ hγ
  obtain ⟨e, he⟩ := (L.proj_eq_iff (c 0) p).1 ((hproj 0).trans hp.symm)
  obtain ⟨s, rfl⟩ := Circle.exp_surjective e
  refine ⟨fun t => Circle.exp s • c t, hc.const_smul _, he,
    fun t => (proj_smul L _ (c t)).trans (hproj t), fun t q hq => ?_⟩
  have h1 := isHorizontalAt_rotation L s t _ (hh t (fun r => rotation L (-s) (q r)) (by
    filter_upwards [hq] with r hr
    change Circle.exp (-s) • (q r).1 = c r
    rw [hr, ← mul_smul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, one_smul]))
  rwa [show (fun r => rotation L s (rotation L (-s) (q r))) = q from funext fun r =>
    Subtype.ext (by
      change Circle.exp s • Circle.exp (-s) • (q r).1 = (q r).1
      rw [← mul_smul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_smul])] at h1

/-- **The Chern forms over the moduli space**: those that are multiples of `ω`, other than zero, are
the integral multiples of `(2n / gcd(n, d))ω`. -/
theorem exists_hasChernForm_iff (hg : 2 ≤ g) (hn : 2 ≤ n) {r : ℝ} (hr : r ≠ 0) :
    (∃ L : ModuliLineBundle g n d, L.HasChernForm r) ↔
      ∃ k : ℤ, r = k * (2 * ampleMultiple n d) := by
  refine ⟨fun ⟨L, hL⟩ => hL.exists_int hn, ?_⟩
  rintro ⟨k, rfl⟩
  obtain ⟨L, hL⟩ := exists_hasChernForm hg (by omega : n ≠ 0) d
  obtain ⟨L', hL'⟩ := L.exists_power (k := k) (by rintro rfl; simp at hr)
  exact ⟨L', (hL' _).2 hL⟩

/-- The line bundles exist in every genus at least two, for every positive rank and every degree:
not for the torus, nor for `SU(0)`. -/
theorem nonempty_moduliLineBundle_iff : ∀ (g n : ℕ) (d : ZMod n),
    Nonempty (ModuliLineBundle g n d) ↔ 2 ≤ g ∧ n ≠ 0 :=
  fun _ _ d => ⟨fun ⟨L⟩ => ⟨L.two_le_genus, L.out⟩,
    fun h => let ⟨L, _⟩ := exists_hasChernForm h.1 h.2 d; ⟨L⟩⟩

/-- **Example, with all Chern forms**: in rank two, genus two and odd degree the moduli space is a
manifold of dimension six.  It has a line bundle with the Chern form `4ω` and one with `-4ω`, and the
Chern forms that are multiples of `ω` are integral multiples of these: none is `ω` itself. -/
theorem hasChernForm_two_two_one :
    (∃ L : ModuliLineBundle 2 2 1, L.HasChernForm 4) ∧
      (∃ L : ModuliLineBundle 2 2 1, L.HasChernForm (-4)) ∧
        (∀ (L : ModuliLineBundle 2 2 1) (r : ℝ), L.HasChernForm r → ∃ k : ℤ, r = 4 * k) ∧
          ¬ ∃ L : ModuliLineBundle 2 2 1, L.HasChernForm 1 := by
  have h4 : (2 * ampleMultiple 2 (1 : ZMod 2) : ℝ) = 4 := by
    rw [show ampleMultiple 2 (1 : ZMod 2) = 2 from rfl]
    norm_num
  obtain ⟨L, hL⟩ := exists_hasChernForm (g := 2) le_rfl two_ne_zero (1 : ZMod 2)
  rw [h4] at hL
  have h : ∀ (L : ModuliLineBundle 2 2 1) (r : ℝ), L.HasChernForm r → ∃ k : ℤ, r = 4 * k :=
    fun L r hr => (hr.exists_int le_rfl).imp fun k hk => by rw [hk, h4, mul_comm]
  obtain ⟨L', hL'⟩ := L.exists_power (k := -1) (by decide)
  refine ⟨⟨L, hL⟩, ⟨L', by simpa using (hL' 4).2 hL⟩, h, fun ⟨L, hL⟩ => ?_⟩
  obtain ⟨k, hk⟩ := h L 1 hL
  have : (1 : ℤ) = 4 * k := by exact_mod_cast hk
  omega

variable {L} in
/-- **A line bundle with the Chern form `rω` is a prequantum line bundle** for the two-form `2πrω`
of the irreducible locus, in the sense of `StatementNotions.PrequantumCircleBundle`. -/
theorem exists_prequantumCircleBundle {r : ℝ} (h : L.HasChernForm r) :
    letI := (moduliAtlas L.two_le_genus n d).1
    ∃ K : StatementNotions.PrequantumCircleBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)
        (𝓡 (moduliDim g n + 1)) (Irr L),
      K.proj = base L ∧ K.θ = L.θ ∧
        (∀ t p, letI := K.action; Circle.exp t • p = rotation L t p) ∧
          ∀ m v w, K.form m v w = 2 * π * (r * omega L.two_le_genus m v w) := by
  let := (moduliAtlas L.two_le_genus n d).1
  let Ω := (moduliForm L.two_le_genus n d).1
  let : MulAction Circle (Irr L) :=
    { smul := fun c p => ⟨c • p.1, by rw [proj_smul]; exact p.2⟩
      one_smul := fun p => Subtype.ext (one_smul Circle p.1)
      mul_smul := fun a b p => Subtype.ext (mul_smul a b p.1) }
  refine ⟨
    { form := fun m => ((2 * π * r) • (Ω m : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
        EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ))
      free := fun c p h => L.free c p.1 (congrArg Subtype.val h)
      contMDiff_rotation := L.contMDiff_rotation
      proj := base L
      surjective_proj := fun m => by
        obtain ⟨p, hp⟩ := proj_surjective L m.1
        exact ⟨⟨p, hp ▸ m.2⟩, Subtype.ext hp⟩
      proj_eq_iff := fun p q => Subtype.ext_iff.trans ((L.proj_eq_iff _ _).trans
        (exists_congr fun c => ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩))
      contMDiff_proj := L.contMDiff_proj
      surjective_mfderiv_proj := L.surjective_mfderiv_proj
      θ := L.θ
      contMDiff_θ := L.contMDiff_θ
      θ_vertical := L.θ_vertical
      θ_invariant := fun c p v => by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective c
        exact L.θ_invariant t p v
      curvature := fun X Y hX hY p => (h X Y hX hY p).trans <| congrArg (-(2 * π) * ·) ?_ },
    rfl, rfl, fun _ _ => rfl, fun m v w => ?_⟩
  · rw [eq_div_iff Real.two_pi_pos.ne', mul_comm, ← mul_assoc]
    rfl
  · exact mul_assoc _ _ _

/-- The velocity of the rotation of a point, at any angle. -/
theorem mfderiv_rotation (p : Irr L) (t : ℝ) : (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1))
    (fun t => rotation L t p) t (1 : ℝ) : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) =
      vertical L (rotation L t p) := by
  have hd : MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (fun s => rotation L s p) t :=
    ((contMDiff_rotation L).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ)) (0 : ℝ) (f := fun s : ℝ => s + t) hd
    (differentiable_id.add_const t).differentiableAt.mdifferentiableAt (zero_add t) (1 : ℝ)
  have h1 : (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => s + t) 0 (1 : ℝ) : ℝ) = 1 := by
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) ((fderiv_add_const t).trans fderiv_fun_id)
  have h2 : (fun s => rotation L s p) ∘ (fun s => s + t) = fun s => rotation L s (rotation L t p) :=
    funext fun s => Subtype.ext (by
      change Circle.exp (s + t) • p.1 = Circle.exp s • Circle.exp t • p.1
      rw [Circle.exp_add, mul_smul])
  rw [h2] at h
  exact ((congrArg (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (fun t => rotation L t p) t)
    h1).symm.trans h.symm)

/-- The connection form has the integral `2π` over every fibre. -/
theorem integral_fibre (p : Irr L) : ∫ t in (0 : ℝ)..2 * π, (L.θ (rotation L t p) (mfderiv 𝓘(ℝ)
    (𝓡 (moduliDim g n + 1)) (fun t => rotation L t p) t (1 : ℝ)) : ℝ) = 2 * π := by
  have h : ∀ t : ℝ, (L.θ (rotation L t p) (mfderiv 𝓘(ℝ)
      (𝓡 (moduliDim g n + 1)) (fun t => rotation L t p) t (1 : ℝ)) : ℝ) = 1 := fun t =>
    (congrArg (L.θ (rotation L t p)) (mfderiv_rotation L p t)).trans (θ_vertical L _)
  simp only [h, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-! ### The symplectic form, the curvature form and the horizontal curves -/

/-- The velocity of a curve of representations in the moduli space. -/
def tangent (hg : 2 ≤ g) (γ : ℝ → IrreducibleRep g n d) : EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  letI := (moduliAtlas hg n d).1
  mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ)

/-- Two curves of representations in rank two, genus two and odd degree, which start at one point:
one generator of the second handle turns in the torus. -/
def twist (i : Fin 2) (t : ℝ) : IrreducibleRep 2 2 1 :=
  ⟨⟨Deformation.deformationValue i t, Deformation.deformationValue_mem i t⟩,
    Deformation.deformationValue_irreducible i t⟩

/-- The pairing `∫ {φ₁ ∧ φ₂}` of the velocities of these curves has the value `-1/4π²`, and so has the
symplectic form of the moduli space. -/
theorem exists_values : ∃ (h₀ : IsSmoothRepCurve (twist 0)) (h₁ : IsSmoothRepCurve (twist 1))
    (h : twist 1 0 = twist 0 0),
    atiyahBottPairing (h₀.velocityCocycle rfl) (h₁.velocityCocycle h) = -(1 / (4 * π ^ 2)) ∧
      omega le_rfl (twist 0 0).toModuli (tangent le_rfl (twist 0)) (tangent le_rfl (twist 1)) =
        -(1 / (4 * π ^ 2)) := by
  obtain ⟨h₀, h₁, h, hval⟩ := Moduli.Sanity.atiyahBottPairing_deformation
  exact ⟨h₀, h₁, h, hval, ((moduliForm le_rfl 2 1).2.2 (twist 0) (twist 1) h₀ h₁ h.symm).trans hval⟩

/-- Example: there is a line bundle with a fibre over the irreducible locus, on which the connection
form has the integral `2π`. -/
theorem exists_integral_fibre : ∃ (L : ModuliLineBundle 2 2 1) (p : Irr L),
    ∫ t in (0 : ℝ)..2 * π, (L.θ (rotation L t p) (vertical L (rotation L t p)) : ℝ) = 2 * π := by
  obtain ⟨L, -⟩ := hasChernForm_two_two_one.1
  obtain ⟨p, hp⟩ := proj_surjective L (twist 0 0).toModuli.1
  refine ⟨L, ⟨p, hp ▸ (twist 0 0).toModuli.2⟩, ?_⟩
  simp only [← mfderiv_rotation]
  exact integral_fibre L _

/-- In rank six and degree four the Chern forms are the integral multiples of `6ω`. -/
theorem hasChernForm_two_six_four : ampleMultiple 6 4 = 3 ∧
    ∀ (L : ModuliLineBundle 2 6 4) (r : ℝ), L.HasChernForm r → ∃ k : ℤ, r = 6 * k :=
  ⟨rfl, fun _ _ h => (h.exists_int (by norm_num)).imp fun k hk => by
    rw [hk, show ampleMultiple 6 4 = 3 from rfl]
    push_cast
    ring⟩

/-- The area form of the plane. -/
def area : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight Complex.imCLM - Complex.imCLM.smulRight Complex.reCLM

theorem area_apply (v w : ℂ) : area v w = v.re * w.im - v.im * w.re := by
  simp [area]

/-- The rotation-invariant primitive `π (x dy - y dx)` of `2π dx ∧ dy`, at a point. -/
def primitive (z : ℂ) : ℂ →L[ℝ] ℝ :=
  π • area z

/-- The form `π (x dy - y dx)` has the curvature form `-dx ∧ dy`. -/
theorem hasCurvatureForm_primitive :
    HasCurvatureForm 𝓘(ℝ, ℂ) (P := ℂ) primitive fun _ v w => area w v := by
  intro X Y hX hY p
  rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
  have hd : ∀ (Z : ℂ → ℂ), DifferentiableAt ℝ Z p → ∀ v : ℂ,
      fderiv ℝ (fun q => primitive q (Z q)) p v =
        π * area v (Z p) + π * area p (fderiv ℝ Z p v) := by
    intro Z hZ v
    have h := ((π • area).hasFDerivAt (x := p)).clm_apply hZ.hasFDerivAt
    rw [show (fun q => primitive q (Z q)) = fun q => (π • area) q (Z q) from rfl, h.fderiv]
    simp
    ring
  have e1 : (id (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun q => primitive q (Y q)) p (X p)) : ℝ) =
      π * area (X p) (Y p) + π * area p (fderiv ℝ Y p (X p)) := by
    rw [mfderiv_eq_fderiv]
    exact hd Y ((hY.differentiable (by simp)) p) (X p)
  have e2 : (id (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun q => primitive q (X q)) p (Y p)) : ℝ) =
      π * area (Y p) (X p) + π * area p (fderiv ℝ X p (Y p)) := by
    rw [mfderiv_eq_fderiv]
    exact hd X ((hX.differentiable (by simp)) p) (Y p)
  have e3 : VectorField.mlieBracket 𝓘(ℝ, ℂ) X Y p = fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p) := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change fderivWithin ℝ (id Y : ℂ → ℂ) Set.univ p (X p) -
      fderivWithin ℝ (id X : ℂ → ℂ) Set.univ p (Y p) = _
    rw [fderivWithin_univ, fderivWithin_univ]
    rfl
  erw [e1, e2, e3]
  have key : ∀ a b u v : ℂ, π * area a b + π * area p u - (π * area b a + π * area p v) -
      π * area p (u - v) = -(2 * π) * area b a := fun a b u v => by
    simp only [area_apply, Complex.sub_re, Complex.sub_im]
    ring
  exact key _ _ _ _

/-- For the form `dt` of the line the constant curves are horizontal and the identity is not. -/
theorem isHorizontalAt_line :
    IsHorizontalAt 𝓘(ℝ) (P := ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => 1) 0 ∧
      ¬ IsHorizontalAt 𝓘(ℝ) (P := ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ) id 0 := by
  refine ⟨⟨mdifferentiableAt_const, ?_⟩, fun h => ?_⟩
  · rw [mfderiv_const]
    rfl
  · have h1 := h.2
    rw [mfderiv_id] at h1
    exact one_ne_zero h1

/-- A horizontal curve is differentiable: the corner of the absolute value is not horizontal. -/
theorem not_isHorizontalAt_abs : ¬ IsHorizontalAt 𝓘(ℝ) (P := ℝ)
    (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun t => |t|) 0 := fun h =>
  not_differentiableAt_abs_zero h.1.differentiableAt

end Supplements.LineBundle.Sanity

end
