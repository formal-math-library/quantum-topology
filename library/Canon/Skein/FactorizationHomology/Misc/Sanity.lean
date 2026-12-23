import Canon.Skein.FactorizationHomology.Misc

noncomputable section

open Set unitInterval CategoryTheory Limits
open scoped Manifold

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)
local notation "𝔸" => Circle × Icc (-1 : ℝ) 1

namespace FactorizationHomologyMiscSanity

/-- One triangle with sides `0, 1, 2` counter-clockwise, all three boundary edges. -/
abbrev triangle : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by
    have h : Nat.card {p : Unit × Fin 3 // p.2 = e} = 1 := Nat.card_eq_one_iff_unique.2
      ⟨⟨fun a b => Subtype.ext (Prod.ext rfl (a.2.trans b.2.symm))⟩, ⟨⟨((), e), rfl⟩⟩⟩
    change Nat.card {p : Unit × Fin 3 // p.2 = e} ∈ [1, 2]
    rw [h]
    simp

/-- The Weil–Petersson form of the triangle: `Σ_i k(i) l(i+1) - k(i+1) l(i)`. -/
theorem triangle_weilPetersson (k l : Fin 3 → ℤ) : triangle.weilPetersson k l =
    k 0 * l 1 - k 1 * l 0 + (k 1 * l 2 - k 2 * l 1) + (k 2 * l 0 - k 0 * l 2) := by
  simp only [CombinatorialTriangulation.weilPetersson, LinearMap.sum_apply, LinearMap.sub_apply]
  simp [Fin.sum_univ_three]
  ring

/-- The edge map `k_e = 2·δ_e` pairs evenly with every balanced map: `k_e ∈ K_Δ^0` for `N = 2`. -/
theorem edgeBalanced_mem_balancedKernel_two :
    triangle.edgeBalanced (0 : Fin 3) ∈ triangle.balancedKernel 2 := by
  simp only [CombinatorialTriangulation.balancedKernel, LinearMap.BilinForm.leftKernelMod,
    AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
  intro l
  change ((triangle.weilPetersson (triangle.edgeBalanced (0 : Fin 3)).1 l.1 : ℤ) : ZMod 2) = 0
  rw [triangle_weilPetersson, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨l.1 1 - l.1 2, by simp [CombinatorialTriangulation.edgeBalanced]; ring⟩

/-- `(1, 1, 0) ∉ K_Δ^0` for `N = 2`: it pairs to `1` with the balanced map `(0, 1, 1)`. -/
theorem not_mem_balancedKernel_two :
    (⟨![1, 1, 0], fun _ => ⟨1, rfl⟩⟩ : triangle.balancedMaps) ∉ triangle.balancedKernel 2 := by
  simp only [CombinatorialTriangulation.balancedKernel, LinearMap.BilinForm.leftKernelMod,
    AddSubgroup.mem_iInf, AddMonoidHom.mem_ker, not_forall]
  refine ⟨⟨![0, 1, 1], fun _ => ⟨1, rfl⟩⟩, ?_⟩
  change ((triangle.weilPetersson ![1, 1, 0] ![0, 1, 1] : ℤ) : ZMod 2) ≠ 0
  have h : triangle.weilPetersson ![1, 1, 0] ![0, 1, 1] = 1 := by
    rw [triangle_weilPetersson]; rfl
  rw [h, Int.cast_one]
  exact one_ne_zero

/-- `k_e ∉ K_Δ^0` for `N = 3`: it pairs to `4` with the balanced map `(0, 1, -1)`. -/
theorem edgeBalanced_not_mem_balancedKernel_three :
    triangle.edgeBalanced (0 : Fin 3) ∉ triangle.balancedKernel 3 := by
  simp only [CombinatorialTriangulation.balancedKernel, LinearMap.BilinForm.leftKernelMod,
    AddSubgroup.mem_iInf, AddMonoidHom.mem_ker, not_forall]
  refine ⟨⟨![0, 1, -1], fun _ => ⟨0, rfl⟩⟩, ?_⟩
  change ((triangle.weilPetersson (triangle.edgeBalanced (0 : Fin 3)).1 ![0, 1, -1] : ℤ) :
    ZMod 3) ≠ 0
  have h : triangle.weilPetersson (triangle.edgeBalanced (0 : Fin 3)).1 ![0, 1, -1] = 4 := by
    rw [triangle_weilPetersson]; rfl
  rw [h, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  decide

/-- Degenerate case `N = 1`: every pairing vanishes in `ZMod 1`, so `K_Δ^0 = K_Δ`.
Catalogue: qt-not-the-sublattice-k-0-of-balanced-maps. -/
theorem balancedKernel_one (Δ : CombinatorialTriangulation) : Δ.balancedKernel 1 = ⊤ := by
  ext k
  simp only [AddSubgroup.mem_top, iff_true, CombinatorialTriangulation.balancedKernel,
    LinearMap.BilinForm.leftKernelMod, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
  exact fun _ => Subsingleton.elim _ _

/-- Degenerate case `N = 0` (`ZMod 0 = ℤ`): `K_Δ^0` is the exact kernel of the form on `K_Δ`.
Catalogue: qt-not-the-sublattice-k-0-of-balanced-maps. -/
theorem mem_balancedKernel_zero_iff (Δ : CombinatorialTriangulation) (k : Δ.balancedMaps) :
    k ∈ Δ.balancedKernel 0 ↔ ∀ k' : Δ.balancedMaps, Δ.weilPetersson k k' = 0 := by
  simp only [CombinatorialTriangulation.balancedKernel, LinearMap.BilinForm.leftKernelMod,
    AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
  rfl

/-- The annulus embeds in `T_punc`: gluing the handle identifies no two points of `A`. -/
theorem ofAnnulus_injective : Function.Injective AnnulusIOPuncturedTorus.ofAnnulus := by
  classical
  let f : 𝔸 ⊕ (I × I) → 𝔸 := fun x => x.elim id fun p =>
    if p.1 = 0 then annulusIOHandleFoot false p.2 else annulusIOHandleFoot true p.2
  have key : ∀ x y, Relation.EqvGen annulusIOHandleGlue x y → f x = f y := by
    intro x y hxy
    induction hxy with
    | rel x y hr =>
      obtain ⟨outer, w, rfl, rfl⟩ := hr
      cases outer <;> simp [f]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro a b h
  exact key _ _ (Quot.eqvGen_exact h)

/-- The core `β` of the handle runs from `P₁ = (0,1)` to `P₂ = (0,2)`, the marked points of
`A_io` (the bases of its end segments). -/
theorem handle_core_ends (s : I) :
    AnnulusIOPuncturedTorus.handle (0, ½) =
        AnnulusIOPuncturedTorus.ofAnnulus (annulusIOEnd false s).1 ∧
      AnnulusIOPuncturedTorus.handle (1, ½) =
        AnnulusIOPuncturedTorus.ofAnnulus (annulusIOEnd true s).1 := by
  have hfoot : ∀ outer, annulusIOHandleFoot outer ½ = (annulusIOEnd outer s).1 := fun outer =>
    Prod.ext (by simp [annulusIOHandleFoot, annulusIOEnd]) rfl
  exact ⟨(Quot.sound ⟨false, ½, by rw [hfoot], rfl⟩).symm,
    (Quot.sound ⟨true, ½, by rw [hfoot], rfl⟩).symm⟩

/-- A point of the unit circle: `(Re z)² + (Im z)² = 1`. -/
theorem circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  nlinarith [this]

/-- The radial coordinate `c(z) = (1 - Re z)/2` of the closure of `e`: `0` at `z = 1`, `1` at
`z = -1`. -/
def eClosureCoord (z : Circle) : I :=
  ⟨(1 - (z : ℂ).re) / 2, by nlinarith [circle_re_sq_add_im_sq z, sq_nonneg ((z : ℂ).im)],
    by nlinarith [circle_re_sq_add_im_sq z, sq_nonneg ((z : ℂ).im)]⟩

/-- `c` is continuous. -/
theorem continuous_eClosureCoord : Continuous eClosureCoord :=
  Continuous.subtype_mk (by fun_prop) _

/-- The point `(exp((v-½)/4), 2c - 1)` of `𝔸` in `T_punc`. -/
def eClosureAnnulus (c v : I) : AnnulusIOPuncturedTorus :=
  AnnulusIOPuncturedTorus.ofAnnulus (Circle.exp (((v : ℝ) - 1 / 2) / 4),
    ⟨2 * (c : ℝ) - 1, by constructor <;> linarith [c.2.1, c.2.2]⟩)

/-- At `c = 0` and `c = 1` the annulus point is the handle point: the seams of the closure. -/
theorem eClosureAnnulus_eq_handle (c v : I) (hc : c = 0 ∨ c = 1) :
    eClosureAnnulus c v = AnnulusIOPuncturedTorus.handle (c, v) := by
  rcases hc with rfl | rfl
  · exact Quot.sound ⟨false, v, congrArg Sum.inl (Prod.ext rfl (Subtype.ext (by
      show 2 * (0 : ℝ) - 1 = -1; norm_num))), rfl⟩
  · exact Quot.sound ⟨true, v, congrArg Sum.inl (Prod.ext rfl (Subtype.ext (by
      show 2 * (1 : ℝ) - 1 = 1; norm_num))), rfl⟩

/-- The surface part of the closure of `e`: radially through `𝔸` on the upper half circle, back
through the handle on the lower half. -/
def eClosureSurface (x : Circle × I) : AnnulusIOPuncturedTorus :=
  if 0 ≤ (x.1 : ℂ).im then eClosureAnnulus (eClosureCoord x.1) x.2
  else AnnulusIOPuncturedTorus.handle (eClosureCoord x.1, x.2)

/-- On the real axis (`z = ±1`) the radial coordinate is `0` or `1`. -/
theorem eClosureCoord_eq_zero_or_one {z : Circle} (h : (z : ℂ).im = 0) :
    eClosureCoord z = 0 ∨ eClosureCoord z = 1 := by
  have h1 := circle_re_sq_add_im_sq z
  rw [h] at h1
  have : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
    have : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h2 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases this with h2 | h2
  · exact Or.inl (Subtype.ext (by simp [eClosureCoord, h2]))
  · exact Or.inr (Subtype.ext (by simp [eClosureCoord, h2]))

/-- The surface part of the closure is continuous: its two halves agree at `z = ±1`. -/
theorem continuous_eClosureSurface : Continuous eClosureSurface := by
  refine continuous_if_le continuous_const (by fun_prop) ?_ ?_ ?_
  · exact (AnnulusIOPuncturedTorus.ofAnnulus.continuous.comp (by
      refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)
      exact (continuous_const.mul (continuous_subtype_val.comp
        (continuous_eClosureCoord.comp continuous_fst))).sub continuous_const)).continuousOn
  · exact (AnnulusIOPuncturedTorus.handle.continuous.comp
      ((continuous_eClosureCoord.comp continuous_fst).prodMk continuous_snd)).continuousOn
  · intro x hx
    exact eClosureAnnulus_eq_handle _ _ (eClosureCoord_eq_zero_or_one hx.symm)

/-- On the upper half circle the closure runs through `𝔸`. -/
theorem eClosureSurface_of_nonneg {x : Circle × I} (h : 0 ≤ (x.1 : ℂ).im) :
    eClosureSurface x = eClosureAnnulus (eClosureCoord x.1) x.2 := if_pos h

/-- On the lower half circle the closure runs through the handle. -/
theorem eClosureSurface_of_nonpos {x : Circle × I} (h : (x.1 : ℂ).im ≤ 0) :
    eClosureSurface x = AnnulusIOPuncturedTorus.handle (eClosureCoord x.1, x.2) := by
  rcases h.lt_or_eq with h | h
  · exact if_neg (not_le.2 h)
  · rw [eClosureSurface_of_nonneg h.ge]
    exact eClosureAnnulus_eq_handle _ _ (eClosureCoord_eq_zero_or_one h)

/-- Glue-invariant coordinates on `𝔸 ⊔ I × I`: the radial coordinate, the angle of the foot, and
the distance of a handle point from the ends of the handle. -/
def glueInvariant : 𝔸 ⊕ (I × I) → ℝ × Circle × ℝ
  | .inl p => (((p.2 : ℝ) + 1) / 2, p.1, 0)
  | .inr p => ((p.1 : ℝ), Circle.exp (((p.2 : ℝ) - 1 / 2) / 4), min (p.1 : ℝ) (1 - p.1))

/-- `glueInvariant` is constant on glued points. -/
theorem glueInvariant_rel (x y : 𝔸 ⊕ (I × I)) (h : annulusIOHandleGlue x y) :
    glueInvariant x = glueInvariant y := by
  obtain ⟨outer, w, rfl, rfl⟩ := h
  cases outer <;> simp [glueInvariant, annulusIOHandleFoot]

/-- `glueInvariant` on `T_punc`. -/
def glueInvariantLift : AnnulusIOPuncturedTorus → ℝ × Circle × ℝ :=
  Quot.lift glueInvariant glueInvariant_rel

/-- `glueInvariant` at an annulus point of the closure. -/
theorem glueInvariant_annulus (c v : I) :
    glueInvariantLift (eClosureAnnulus c v) =
      ((c : ℝ), Circle.exp (((v : ℝ) - 1 / 2) / 4), 0) := by
  show ((2 * (c : ℝ) - 1 + 1) / 2, _, _) = _
  congr 1
  ring

/-- `glueInvariant` at a handle point of the closure. -/
theorem glueInvariant_handle (c v : I) :
    glueInvariantLift (AnnulusIOPuncturedTorus.handle (c, v)) =
      ((c : ℝ), Circle.exp (((v : ℝ) - 1 / 2) / 4), min (c : ℝ) (1 - c)) := rfl

/-- The thickening of the closure of `e`: `(z, u, v) ↦ (eClosureSurface (z, v), u - ½)`. -/
def eClosureToFun : C(Circle × I × I, AnnulusIOPuncturedTorus × Icc (-1 : ℝ) 1) :=
  ⟨fun x => (eClosureSurface (x.1, x.2.2), ⟨(x.2.1 : ℝ) - 1 / 2, by
      constructor <;> linarith [x.2.1.2.1, x.2.1.2.2]⟩),
    (continuous_eClosureSurface.comp (continuous_fst.prodMk
      (continuous_snd.comp continuous_snd))).prodMk
      (Continuous.subtype_mk ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd)).sub continuous_const) fun x =>
          ⟨by dsimp; linarith [x.2.1.2.1], by dsimp; linarith [x.2.1.2.2]⟩)⟩

/-- The thickening of the closure of `e` is injective. -/
theorem eClosureToFun_injective : Function.Injective eClosureToFun := by
  rintro ⟨z, u, v⟩ ⟨z', u', v'⟩ h
  simp only [eClosureToFun, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨hT, hu⟩ := h
  obtain rfl : u = u' := Subtype.ext (by
    have := congrArg Subtype.val hu; dsimp at this; linarith)
  have hΦ := congrArg glueInvariantLift hT
  have hfst : ∀ w : Circle × I, (glueInvariantLift (eClosureSurface w)).1 = eClosureCoord w.1 ∧
      (glueInvariantLift (eClosureSurface w)).2.1 = Circle.exp (((w.2 : ℝ) - 1 / 2) / 4) := by
    intro w
    by_cases hw : 0 ≤ (w.1 : ℂ).im
    · rw [eClosureSurface_of_nonneg hw, glueInvariant_annulus]; exact ⟨rfl, rfl⟩
    · rw [eClosureSurface_of_nonpos (not_le.1 hw).le, glueInvariant_handle]; exact ⟨rfl, rfl⟩
  have hpos : ∀ w : Circle × I, 0 ≤ (w.1 : ℂ).im →
      (glueInvariantLift (eClosureSurface w)).2.2 = 0 := by
    intro w hw
    rw [eClosureSurface_of_nonneg hw, glueInvariant_annulus]
  have hneg : ∀ w : Circle × I, (w.1 : ℂ).im ≤ 0 →
      (glueInvariantLift (eClosureSurface w)).2.2 =
        min (eClosureCoord w.1 : ℝ) (1 - eClosureCoord w.1) := by
    intro w hw
    rw [eClosureSurface_of_nonpos hw, glueInvariant_handle]
  have hc : (eClosureCoord z : ℝ) = eClosureCoord z' := by
    rw [← (hfst (z, v)).1, ← (hfst (z', v')).1, hΦ]
  have hθ : Circle.exp (((v : ℝ) - 1 / 2) / 4) = Circle.exp (((v' : ℝ) - 1 / 2) / 4) := by
    rw [← (hfst (z, v)).2, ← (hfst (z', v')).2, hΦ]
  have hre : (z : ℂ).re = (z' : ℂ).re := by
    simp only [eClosureCoord] at hc; linarith
  obtain rfl : v = v' := by
    have := Circle.exp_injOn_Icc (a := -1 / 8) (b := 1 / 8) (by linarith [Real.two_le_pi])
      ⟨by linarith [v.2.1], by linarith [v.2.2]⟩ ⟨by linarith [v'.2.1], by linarith [v'.2.2]⟩ hθ
    exact Subtype.ext (by linarith)
  have hsq : (z : ℂ).im ^ 2 = (z' : ℂ).im ^ 2 := by
    have h1 := circle_re_sq_add_im_sq z
    have h2 := circle_re_sq_add_im_sq z'
    rw [hre] at h1
    linarith
  have hend : ∀ w : Circle, min (eClosureCoord w : ℝ) (1 - eClosureCoord w) = 0 →
      (w : ℂ).im = 0 := by
    intro w hw
    have h1 := circle_re_sq_add_im_sq w
    simp only [eClosureCoord] at hw
    rcases min_eq_iff.1 hw with ⟨hw, -⟩ | ⟨hw, -⟩
    · have : (w : ℂ).re = 1 := by linarith
      rw [this] at h1; nlinarith
    · have : (w : ℂ).re = -1 := by linarith
      rw [this] at h1; nlinarith
  have him : (z : ℂ).im = (z' : ℂ).im := by
    rcases le_total 0 (z : ℂ).im with h0 | h0 <;> rcases le_total 0 (z' : ℂ).im with h1 | h1
    · nlinarith
    · have := hend z' (by rw [← hneg (z', v) h1, ← hΦ, hpos (z, v) h0])
      nlinarith
    · have := hend z (by rw [← hneg (z, v) h0, hΦ, hpos (z', v) h1])
      nlinarith
    · nlinarith
  obtain rfl : z = z' := Circle.ext (Complex.ext hre him)
  rfl

/-- The closure `e ∪ β` of Lê's arc `e = annulusIOArc 0`: the thickening `(z, u, v) ↦`
`((exp((v-½)/4), 2c - 1), u - ½)` through `𝔸` for `Im z ≥ 0` and `(handle(c, v), u - ½)` back
through the handle for `Im z ≤ 0`, `c = (1 - Re z)/2`. -/
def eClosure : FramedLink (AnnulusIOPuncturedTorus × Icc (-1 : ℝ) 1) where
  ι := Unit
  toFun _ := eClosureToFun
  injective _ _ h := Prod.ext (Subsingleton.elim _ _) (eClosureToFun_injective h)

/-- `exp(± arccos(1 - 2t))` has radial coordinate `t`. -/
theorem eClosureCoord_exp_arccos (t : I) (a : ℝ) (ha : a = 1 ∨ a = -1) :
    eClosureCoord (Circle.exp (a * Real.arccos (1 - 2 * t))) = t := by
  apply Subtype.ext
  have h : Real.cos (a * Real.arccos (1 - 2 * t)) = 1 - 2 * t := by
    rcases ha with rfl | rfl
    · rw [one_mul, Real.cos_arccos (by linarith [t.2.2]) (by linarith [t.2.1])]
    · rw [neg_one_mul, Real.cos_neg, Real.cos_arccos (by linarith [t.2.2]) (by linarith [t.2.1])]
  show (1 - (Complex.exp (↑(a * Real.arccos (1 - 2 * t)) * Complex.I)).re) / 2 = t
  rw [Complex.exp_ofReal_mul_I_re, h]
  ring

/-- The imaginary part of `exp(a · arccos(1 - 2t))`. -/
theorem im_exp_arccos (t : I) (a : ℝ) :
    ((Circle.exp (a * Real.arccos (1 - 2 * t)) : ℂ)).im =
      Real.sin (a * Real.arccos (1 - 2 * t)) :=
  Complex.exp_ofReal_mul_I_im _

/-- Lê's arc `e` has a closure `e ∪ β`, and it is a knot (one component): `IsClosure` is
satisfiable, so the law `map_closure` of the closure map is not vacuous. The closure is an
embedded thickened annulus, which forces the handle to be untwisted. -/
theorem exists_isClosure_annulusIOArc_zero :
    ∃ K' : FramedLink (AnnulusIOPuncturedTorus × Icc (-1 : ℝ) 1),
      AnnulusIOPuncturedTorus.IsClosure (annulusIOArc 0) K' ∧ Nat.card K'.ι = 1 := by
  refine ⟨eClosure, ?_, Nat.card_eq_one_iff_unique.2 ⟨inferInstanceAs (Subsingleton Unit), ⟨()⟩⟩⟩
  have harc : ∀ s t : I, Prod.map AnnulusIOPuncturedTorus.ofAnnulus id
      ((annulusIOArc 0).arc.toFun (FramedLink.band s, t, ½)) =
        (eClosureAnnulus t ½, ⟨(FramedLink.band s : ℝ) - 1 / 2, by
          constructor <;> linarith [(FramedLink.band s).2.1, (FramedLink.band s).2.2]⟩) := by
    intro s t
    refine Prod.ext (congrArg AnnulusIOPuncturedTorus.ofAnnulus (Prod.ext ?_ rfl)) rfl
    show Circle.exp ((((½ : I) : ℝ) - 1 / 2) / 4 - 2 * Real.pi * ((0 : ℤ) : ℝ) * t) =
      Circle.exp ((((½ : I) : ℝ) - 1 / 2) / 4)
    simp
  ext x
  simp only [FramedLink.ribbon, RelativeFramedLink.ribbon,
    SpecialFramedArc.band, AnnulusIOPuncturedTorus.coreRibbon, Set.mem_union, Set.mem_image,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, θ, s, rfl⟩
    by_cases hθ : 0 ≤ ((θ : ℂ)).im
    · refine Or.inl ⟨_, Or.inl ⟨s, eClosureCoord θ, rfl⟩, ?_⟩
      rw [harc]
      exact Prod.ext (eClosureSurface_of_nonneg (x := (θ, ½)) hθ).symm rfl
    · exact Or.inr ⟨s, eClosureCoord θ, Prod.ext
        (eClosureSurface_of_nonpos (x := (θ, ½)) (not_le.1 hθ).le).symm rfl⟩
  · rintro (⟨y, (⟨s, t, rfl⟩ | ⟨k, -⟩), rfl⟩ | ⟨s, t, rfl⟩)
    · refine ⟨(), Circle.exp (1 * Real.arccos (1 - 2 * t)), s, ?_⟩
      rw [harc]
      refine Prod.ext ?_ rfl
      have h0 : 0 ≤ ((Circle.exp (1 * Real.arccos (1 - 2 * t)) : ℂ)).im := by
        rw [im_exp_arccos, one_mul, Real.sin_arccos]
        exact Real.sqrt_nonneg _
      show eClosureSurface (_, ½) = _
      rw [eClosureSurface_of_nonneg h0, eClosureCoord_exp_arccos t 1 (Or.inl rfl)]
    · exact k.elim
    · refine ⟨(), Circle.exp (-1 * Real.arccos (1 - 2 * t)), s, Prod.ext ?_ rfl⟩
      have h0 : ((Circle.exp (-1 * Real.arccos (1 - 2 * t)) : ℂ)).im ≤ 0 := by
        rw [im_exp_arccos, neg_one_mul, Real.sin_neg, Real.sin_arccos, neg_nonpos]
        exact Real.sqrt_nonneg _
      show eClosureSurface (_, ½) = _
      rw [eClosureSurface_of_nonpos h0, eClosureCoord_exp_arccos t (-1) (Or.inr rfl)]

/-- A closure `K ∪ β` keeps the closed components of `K` and contains the core `β`. -/
theorem isClosure_link_subset {K : RelativeFramedLink
      (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 1) (𝓡∂ 1)) (𝓡∂ 1))
      (annulusIOEnd false) (annulusIOEnd true)}
    {K' : FramedLink (AnnulusIOPuncturedTorus × Icc (-1 : ℝ) 1)}
    (h : AnnulusIOPuncturedTorus.IsClosure K K') :
    Prod.map AnnulusIOPuncturedTorus.ofAnnulus id '' K.link.ribbon ⊆ K'.ribbon ∧
      AnnulusIOPuncturedTorus.coreRibbon ⊆ K'.ribbon := by
  rw [h]
  exact ⟨subset_union_of_subset_left (image_mono subset_union_right) _, subset_union_right⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IT : ModelWithCorners ℝ E H} {T : Type*} [TopologicalSpace T]
  [ChartedSpace H T] [IsManifold IT ((⊤ : ℕ∞) : WithTop ℕ∞) T] [SecondCountableTopology T]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (((𝓡 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) (𝔸 × Icc (-1 : ℝ) 1))
  (φ : T ≃ₜ AnnulusIOPuncturedTorus)
  (oT : ManifoldOrientation (IT.prod (𝓡∂ 1)) (T × Icc (-1 : ℝ) 1)) {R : Type*} [CommRing R]
  (A : Rˣ)

/-- Once every relative link has a closure (a framed link of `T × [-1,1]` whose image in the glued
space is a closure), the closure map is unique. -/
theorem closureMap_unique (f g : Kauffman.AnnulusIOClosureMap o φ oT R A)
    (h : ∀ K, ∃ K' : FramedLink (T × Icc (-1 : ℝ) 1),
      AnnulusIOPuncturedTorus.IsClosure K (K'.map (φ.prodCongr (Homeomorph.refl _)))) :
    f.toLinearMap = g.toLinearMap := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun c b => ?_)
  induction c using Quot.ind with
  | mk K =>
    obtain ⟨K', hK⟩ := h K
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [f.map_closure K K' hK, g.map_closure K K' hK]

end FactorizationHomologyMiscSanity

