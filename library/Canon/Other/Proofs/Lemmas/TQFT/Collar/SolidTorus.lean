import Canon.Other.Proofs.Lemmas.Manifold.InjectiveImmersion
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Manifold.SolidTorus
import Canon.Other.Proofs.Skein.Interval
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The collar of an open solid torus of revolution

The open solid torus of radii `2` and `1` about the third axis is collared by the tori at distance
`t` from its core circle, `t` between `0` and `1`; its half-plane section is a meridian disc, and
it retracts along the segments to the core circle.
-/

noncomputable section

open Set Metric Topology Module
open scoped Manifold ContDiff

namespace Canon.SolidTorusCollar

/-- The space of the example. -/
abbrev V : Type := EuclideanSpace ℝ (Fin 3)

/-- The distance from the third axis. -/
def axisDist (p : V) : ℝ := √(p 0 ^ 2 + p 1 ^ 2)

/-- The distance from the circle of radius `2` about the third axis. -/
def coreDist (p : V) : ℝ := √((axisDist p - 2) ^ 2 + p 2 ^ 2)

theorem continuous_coreDist : Continuous coreDist := by unfold coreDist axisDist; fun_prop

/-- The open solid torus of radii `2` and `1`. -/
def solidTorus : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{p | coreDist p < 1}, isOpen_lt continuous_coreDist continuous_const⟩

/-- The point at distance `t` from the core with angles `v` around the core and `u` along it. -/
def point (t : ℝ) (v u : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + t * v.re) * u.re, (2 + t * v.re) * u.im, t * v.im]

theorem normSq_circle (v : Circle) : (v : ℂ).re ^ 2 + (v : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe v
  rw [Complex.normSq_apply] at this
  linarith

theorem axisDist_point {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 2) (v u : Circle) :
    axisDist (point t v u) = 2 + t * (v : ℂ).re := by
  have hv := normSq_circle v
  have hpos : 0 ≤ 2 + t * (v : ℂ).re := by
    have : -1 ≤ (v : ℂ).re := by nlinarith
    nlinarith
  rw [axisDist, Real.sqrt_eq_iff_eq_sq (by positivity) hpos]
  simp [point]
  linear_combination (2 + t * (v : ℂ).re) ^ 2 * normSq_circle u

theorem coreDist_point {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 2) (v u : Circle) :
    coreDist (point t v u) = t := by
  rw [coreDist, axisDist_point h0 h1, Real.sqrt_eq_iff_eq_sq (by positivity) h0]
  simp [point]
  linear_combination t ^ 2 * normSq_circle v

/-- The collar by the tori about the core circle. -/
def collar (q : Torus × openUnitInterval) : solidTorus :=
  ⟨point q.2 q.1.1 q.1.2, show coreDist _ < 1 by
    rw [coreDist_point q.2.2.1.le (by linarith [q.2.2.2])]; exact q.2.2.2⟩

theorem coreDist_collar (q : Torus × openUnitInterval) : coreDist (collar q).1 = q.2 :=
  coreDist_point q.2.2.1.le (by linarith [q.2.2.2]) _ _

theorem axisDist_pos {p : V} (hp : coreDist p < 1) : 0 < axisDist p := by
  rw [coreDist, Real.sqrt_lt' one_pos] at hp
  nlinarith [sq_nonneg (p 2)]

/-- The angle around the core circle. -/
def around (p : V) : ℂ :=
  ⟨(axisDist p - 2) / coreDist p, p 2 / coreDist p⟩

/-- The angle along the core circle. -/
def along (p : V) : ℂ := ⟨p 0 / axisDist p, p 1 / axisDist p⟩

theorem around_collar (q : Torus × openUnitInterval) : around (collar q).1 = q.1.1 := by
  have h := coreDist_collar q
  have h' := axisDist_point q.2.2.1.le (by linarith [q.2.2.2]) q.1.1 q.1.2
  have ht : (q.2 : ℝ) ≠ 0 := q.2.2.1.ne'
  rw [around, h, collar, h']
  apply Complex.ext <;> simp [point] <;> field_simp

theorem along_collar (q : Torus × openUnitInterval) : along (collar q).1 = q.1.2 := by
  have h := axisDist_point q.2.2.1.le (by linarith [q.2.2.2]) q.1.1 q.1.2
  have hp := axisDist_pos (collar q).2
  rw [collar] at hp
  rw [h] at hp
  rw [along, collar, h]
  apply Complex.ext <;> simp [point] <;> field_simp

theorem injective_collar : Function.Injective collar := fun a b e => by
  refine Prod.ext (Prod.ext (Circle.ext ?_) (Circle.ext ?_)) (Subtype.ext ?_)
  · rw [← around_collar a, ← around_collar b, e]
  · rw [← along_collar a, ← along_collar b, e]
  · rw [← coreDist_collar a, ← coreDist_collar b, e]

theorem contDiff_point :
    ContDiff ℝ ∞ fun q : ℝ × ℂ × ℂ => point q.1 q.2.1 q.2.2 := by
  rw [contDiff_piLp]
  intro i
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  fin_cases i <;> simp [point] <;> fun_prop

theorem contMDiff_collar :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ collar := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact contDiff_point.contMDiff.comp
    ((contMDiff_subtype_val.comp contMDiff_snd).prodMk_space
      (((contMDiff_coe_sphere.comp contMDiff_fst).comp contMDiff_fst).prodMk_space
        ((contMDiff_coe_sphere.comp contMDiff_snd).comp contMDiff_fst)))

theorem bijective_differential_collar (q : Torus × openUnitInterval) :
    Function.Bijective
      (differential (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) collar q) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let p : V := (collar q).1
  have hr : 0 < axisDist p := axisDist_pos (collar q).2
  have hρ : 0 < coreDist p := by rw [coreDist_collar]; exact q.2.2.1
  have hr' : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := fun h => by simp [axisDist, h] at hr
  have hρ' : (axisDist p - 2) ^ 2 + p 2 ^ 2 ≠ 0 := fun h => by simp [coreDist, h] at hρ
  have hc (i : Fin 3) : ContDiffAt ℝ ∞ (fun x : V => x i) p :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.contDiffAt
  have ha : ContDiffAt ℝ ∞ axisDist p := (((hc 0).pow 2).add ((hc 1).pow 2)).sqrt hr'
  have hd : ContDiffAt ℝ ∞ coreDist p :=
    (((ha.sub contDiffAt_const).pow 2).add ((hc 2).pow 2)).sqrt hρ'
  have hmk : ∀ {f g : V → ℝ}, ContDiffAt ℝ ∞ f p → ContDiffAt ℝ ∞ g p →
      ContDiffAt ℝ ∞ (fun x => (⟨f x, g x⟩ : ℂ)) p :=
    fun hf hg => Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p (hf.prodMk hg)
  have hA : ContDiffAt ℝ ∞ around p :=
    hmk ((ha.sub contDiffAt_const).div hd hρ.ne') ((hc 2).div hd hρ.ne')
  have hB : ContDiffAt ℝ ∞ along p :=
    hmk ((hc 0).div ha hr.ne') ((hc 1).div ha hr.ne')
  have hv : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : solidTorus → V) (collar q) :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have hq : MDifferentiableAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) collar q :=
    contMDiff_collar.mdifferentiableAt (by simp)
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) := contMDiff_coe_sphere
  have hfst : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      ((fun z : Circle => (z : ℂ)) ∘ Prod.fst : Torus → ℂ) := hcoe.comp contMDiff_fst
  have hsnd : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      ((fun z : Circle => (z : ℂ)) ∘ Prod.snd : Torus → ℂ) := hcoe.comp contMDiff_snd
  have eA := mfderiv_comp q ((hA.contMDiffAt.mdifferentiableAt (by simp)).comp (collar q) hv) hq
  have eB := mfderiv_comp q ((hB.contMDiffAt.mdifferentiableAt (by simp)).comp (collar q) hv) hq
  have eT := mfderiv_comp q ((hd.contMDiffAt.mdifferentiableAt (by simp)).comp (collar q) hv) hq
  rw [Function.comp_assoc,
    show around ∘ Subtype.val ∘ collar = ((fun z : Circle => (z : ℂ)) ∘ Prod.fst) ∘ Prod.fst from
      funext around_collar,
    mfderiv_comp (I' := (𝓡 1).prod (𝓡 1)) q
      (hfst.mdifferentiableAt (by simp))
      mdifferentiableAt_fst,
    mfderiv_comp (I' := 𝓡 1) q.1 (hcoe.mdifferentiableAt (by simp))
      mdifferentiableAt_fst, mfderiv_fst, mfderiv_fst] at eA
  rw [Function.comp_assoc,
    show along ∘ Subtype.val ∘ collar = ((fun z : Circle => (z : ℂ)) ∘ Prod.snd) ∘ Prod.fst from
      funext along_collar,
    mfderiv_comp (I' := (𝓡 1).prod (𝓡 1)) q
      (hsnd.mdifferentiableAt (by simp))
      mdifferentiableAt_fst,
    mfderiv_comp (I' := 𝓡 1) q.1 (hcoe.mdifferentiableAt (by simp))
      mdifferentiableAt_snd, mfderiv_fst, mfderiv_snd] at eB
  rw [Function.comp_assoc,
    show coreDist ∘ Subtype.val ∘ collar = (Subtype.val : openUnitInterval → ℝ) ∘ Prod.snd from
      funext coreDist_collar,
    mfderiv_comp (I' := 𝓘(ℝ)) q (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      mdifferentiableAt_snd, mfderiv_snd, mfderiv_opens_val] at eT
  have hinj : Function.Injective
      (differential (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) collar q) := by
    intro v w hvw
    refine Prod.ext (Prod.ext (injective_mvfderiv_subtypeVal_sphere q.1.1 ?_)
      (injective_mvfderiv_subtypeVal_sphere q.1.2 ?_)) ?_
    · exact (congrArg (fun T => T v) eA).trans
        ((congrArg _ hvw).trans (congrArg (fun T => T w) eA).symm)
    · exact (congrArg (fun T => T v) eB).trans
        ((congrArg _ hvw).trans (congrArg (fun T => T w) eB).symm)
    · exact (congrArg (fun T => T v) eT).trans
        ((congrArg _ hvw).trans (congrArg (fun T => T w) eT).symm)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod])
      (f := (differential (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) collar q).toLinearMap)).1 hinj⟩

theorem isOpenEmbedding_collar : Topology.IsOpenEmbedding collar := by
  refine Topology.IsOpenEmbedding.of_comp collar solidTorus.isOpenEmbedding'
    (isOpenEmbedding_of_bijective_mfderiv (contMDiff_subtype_val.comp contMDiff_collar)
      (Subtype.val_injective.comp injective_collar) fun x => ?_)
  rw [mfderiv_comp x (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (contMDiff_collar.mdifferentiableAt (by simp))]
  exact (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) _ (collar x)).comp
    (bijective_differential_collar x)

theorem mem_image_collar {x : solidTorus} {t : openUnitInterval} :
    x ∈ collar '' (univ ×ˢ Ioi t) ↔ (t : ℝ) < coreDist x.1 := by
  constructor
  · rintro ⟨q, ⟨-, hq⟩, rfl⟩
    rw [coreDist_collar]
    exact hq
  intro h
  have hρ : 0 < coreDist x.1 := t.2.1.trans h
  have hr : 0 < axisDist x.1 := axisDist_pos x.2
  have hρ2 : coreDist x.1 ^ 2 = (axisDist x.1 - 2) ^ 2 + x.1 2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hr2 : axisDist x.1 ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := Real.sq_sqrt (by positivity)
  have mem : ∀ (a b c : ℝ), 0 < c → c ^ 2 = a ^ 2 + b ^ 2 →
      (⟨a / c, b / c⟩ : ℂ) ∈ sphere (0 : ℂ) 1 := fun a b c hc e => by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    field_simp
    linarith
  let v : Circle := ⟨_, mem _ _ _ hρ hρ2⟩
  let u : Circle := ⟨_, mem _ _ _ hr hr2⟩
  refine ⟨((v, u), ⟨coreDist x.1, hρ, x.2⟩), ⟨mem_univ _, h⟩, Subtype.ext ?_⟩
  ext i
  fin_cases i <;> simp [collar, point, v, u] <;> field_simp <;> ring

theorem isCompact_compl_upper (t : openUnitInterval) :
    IsCompact (collar '' (univ ×ˢ Ioi t))ᶜ := by
  have e : (collar '' (univ ×ˢ Ioi t))ᶜ = Subtype.val ⁻¹' {p : V | coreDist p ≤ t} := by
    ext x; simp only [mem_compl_iff, mem_image_collar, not_lt]; rfl
  rw [e, Subtype.isCompact_iff]
  erw [Subtype.image_preimage_coe,
    inter_eq_right.2 fun p (hp : coreDist p ≤ t) => (hp.trans_lt t.2.2 : coreDist p < 1)]
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_coreDist continuous_const)
    ((isBounded_closedBall (x := (0 : V)) (r := 4)).subset fun p (hp : coreDist p ≤ t) => ?_)
  have h1 : coreDist p < 1 := hp.trans_lt t.2.2
  rw [coreDist, Real.sqrt_lt' one_pos] at h1
  have hr2 : axisDist p ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  simp [Fin.sum_univ_three]
  nlinarith [sq_nonneg (p 2)]

theorem exists_disjoint_upper (K : Set solidTorus) (hK : IsCompact K) :
    ∃ t : openUnitInterval, Disjoint K (collar '' (univ ×ˢ Ioi t)) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⟨1 / 2, by constructor <;> norm_num⟩, empty_disjoint _⟩
  obtain ⟨x₀, -, hmax⟩ := hK.exists_isMaxOn hne
    (continuous_coreDist.comp continuous_subtype_val).continuousOn
  have hm : max (coreDist x₀.1) (1 / 2) < 1 := max_lt x₀.2 (by norm_num)
  refine ⟨⟨max (coreDist x₀.1) (1 / 2),
    lt_of_lt_of_le (by norm_num) (le_max_right _ _), hm⟩, Set.disjoint_left.2 fun x hx hx' => ?_⟩
  exact absurd (mem_image_collar.1 hx') (not_lt.2 ((hmax hx).trans (le_max_left _ _)))

/-- The section by the half-plane `p 1 = 0`, `0 < p 0`. -/
def sectionDisc (w : ball (0 : EuclideanSpace ℝ (Fin 2)) 1) : solidTorus :=
  ⟨!₂[2 + (w : EuclideanSpace ℝ (Fin 2)) 0, 0, (w : EuclideanSpace ℝ (Fin 2)) 1],
    show coreDist _ < 1 by
    have h := mem_ball_zero_iff.1 w.2
    have h0 := PiLp.norm_apply_le (w : EuclideanSpace ℝ (Fin 2)) 0
    rw [Real.norm_eq_abs] at h0
    have h2 := neg_le_of_abs_le h0
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h
    simpa [coreDist, axisDist, Real.sqrt_sq (show 0 ≤ 2 + (w : EuclideanSpace ℝ (Fin 2)) 0 by
      linarith [mem_ball_zero_iff.1 w.2])] using h⟩

/-- The half-plane coordinates of a point of the solid torus. -/
def sectionCoord (x : solidTorus) : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨!₂[axisDist x.1 - 2, x.1 2], mem_ball_zero_iff.2 (by
    have h : coreDist x.1 < 1 := x.2
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, coreDist] using h)⟩

theorem axisDist_sectionDisc (w : ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    axisDist (sectionDisc w).1 = 2 + (w : EuclideanSpace ℝ (Fin 2)) 0 := by
  have h0 := PiLp.norm_apply_le (w : EuclideanSpace ℝ (Fin 2)) 0
  rw [Real.norm_eq_abs] at h0
  simp [axisDist, sectionDisc,
    Real.sqrt_sq (show 0 ≤ 2 + (w : EuclideanSpace ℝ (Fin 2)) 0 by
      linarith [neg_le_of_abs_le h0, mem_ball_zero_iff.1 w.2])]

theorem sectionCoord_sectionDisc : Function.LeftInverse sectionCoord sectionDisc := fun w => by
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [sectionCoord, axisDist_sectionDisc]
  simp [sectionDisc]

theorem along_sectionDisc (w : ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    along (sectionDisc w).1 = 1 := by
  have h := axisDist_pos (sectionDisc w).2
  rw [axisDist_sectionDisc] at h
  rw [along, axisDist_sectionDisc]
  apply Complex.ext <;> simp [sectionDisc, h.ne']

theorem sectionDisc_smooth :
    ContMDiff (𝓡 2) (𝓡 3) ∞ (fun w : (⟨ball 0 1, isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) => sectionDisc w) ∧
    (∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) (fun w : (⟨ball 0 1, isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) => sectionDisc w) x)) ∧
    Topology.IsClosedEmbedding (fun w : (⟨ball 0 1, isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) => sectionDisc w) := by
  let D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  let d : D → solidTorus := fun w => sectionDisc w
  let B : solidTorus → D := fun x => sectionCoord x
  have hA : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => !₂[2 + v 0, (0 : ℝ), v 1] := by
    rw [contDiff_piLp]
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hs : ContMDiff (𝓡 2) (𝓡 3) ∞ d := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact hA.contMDiff.comp contMDiff_subtype_val
  have hBs : ContMDiff (𝓡 3) (𝓡 2) ∞ B := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro x
    have hr : x.1 0 ^ 2 + x.1 1 ^ 2 ≠ 0 := fun h => by
      simpa [axisDist, h] using axisDist_pos x.2
    have hb : ContDiffAt ℝ ∞ (fun p : V => !₂[axisDist p - 2, p 2]) x.1 := by
      rw [contDiffAt_piLp]
      have hc (i : Fin 3) : ContDiffAt ℝ ∞ (fun y : V => y i) x.1 :=
        (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.contDiffAt
      intro i
      fin_cases i
      · simpa [axisDist] using (((hc 0).pow 2).add ((hc 1).pow 2)).sqrt hr |>.sub
          (contDiffAt_const (c := (2 : ℝ)))
      · simpa using hc 2
    exact hb.contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt
  have hBA : Function.LeftInverse B d := sectionCoord_sectionDisc
  refine ⟨hs, fun x v w hvw => ?_, hBA.isClosedEmbedding hBs.continuous hs.continuous⟩
  have e := mfderiv_comp x ((hBs _).mdifferentiableAt (by simp))
    ((hs x).mdifferentiableAt (by simp))
  rw [hBA.comp_eq_id, mfderiv_id] at e
  exact (congrArg (fun T => T v) e).trans
    ((congrArg _ hvw).trans (congrArg (fun T => T w) e).symm)

/-- The section meets every collar torus in the circle of the points whose second angle is `1`. -/
theorem range_sectionDisc_inter (t : openUnitInterval) :
    range sectionDisc ∩ collar '' (univ ×ˢ Ioi t) = collar '' ({z : Torus | z.2 = 1} ×ˢ Ioi t) := by
  ext x
  constructor
  · rintro ⟨⟨w, rfl⟩, ⟨q, ⟨-, hq⟩, he⟩⟩
    refine ⟨q, ⟨Circle.ext ?_, hq⟩, he⟩
    rw [← along_collar q, he, along_sectionDisc]
    rfl
  · rintro ⟨q, ⟨hu, hq⟩, rfl⟩
    refine ⟨⟨⟨!₂[(q.2 : ℝ) * (q.1.1 : ℂ).re, (q.2 : ℝ) * (q.1.1 : ℂ).im], ?_⟩,
      Subtype.ext ?_⟩, ⟨q, ⟨mem_univ _, hq⟩, rfl⟩⟩
    · rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]
      simp [Fin.sum_univ_two]
      have := normSq_circle q.1.1
      nlinarith [q.2.2.1, q.2.2.2, mul_lt_mul'' q.2.2.2 q.2.2.2 q.2.2.1.le q.2.2.1.le]
    · have hu : q.1.2 = 1 := hu
      ext i
      fin_cases i <;> simp [sectionDisc, collar, point, hu]

/-- The core circle. -/
def core : C(unitInterval, solidTorus) :=
  ⟨fun s => ⟨!₂[2 * Real.cos (2 * Real.pi * s), 2 * Real.sin (2 * Real.pi * s), 0],
    show coreDist _ < 1 by
    have h :
        axisDist !₂[2 * Real.cos (2 * Real.pi * s), 2 * Real.sin (2 * Real.pi * s), 0] = 2 := by
      rw [axisDist, Real.sqrt_eq_iff_eq_sq (by positivity) zero_le_two]
      simp
      linear_combination 4 * Real.cos_sq_add_sin_sq (2 * Real.pi * (s : ℝ))
    simp [coreDist, h]⟩, by fun_prop⟩

/-- The solid torus retracts along straight segments to its core circle. -/
theorem exists_retraction_core : ∃ H : C(unitInterval × solidTorus, solidTorus),
    (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) ∈ range core) ∧ ∀ a ∈ range core, H (1, a) = a := by
  let k : unitInterval × solidTorus → ℝ := fun q => (1 - (q.1 : ℝ)) + 2 * q.1 / axisDist q.2.1
  let f : unitInterval × solidTorus → V := fun q =>
    !₂[k q * q.2.1 0, k q * q.2.1 1, (1 - (q.1 : ℝ)) * q.2.1 2]
  have hk : ∀ q : unitInterval × solidTorus, 0 ≤ k q := fun q =>
    add_nonneg (by linarith [q.1.2.2]) (div_nonneg (by linarith [q.1.2.1]) (Real.sqrt_nonneg _))
  have hax : ∀ q, axisDist (f q) = (1 - (q.1 : ℝ)) * axisDist q.2.1 + 2 * q.1 := fun q => by
    have hr := axisDist_pos q.2.2
    have hr2 : axisDist q.2.1 ^ 2 = q.2.1 0 ^ 2 + q.2.1 1 ^ 2 := Real.sq_sqrt (by positivity)
    have e : k q * axisDist q.2.1 = (1 - (q.1 : ℝ)) * axisDist q.2.1 + 2 * q.1 := by
      simp only [k]; field_simp
    rw [← e, axisDist, Real.sqrt_eq_iff_eq_sq (by positivity)
      (mul_nonneg (hk q) hr.le)]
    simp [f]
    linear_combination (-(k q) ^ 2) * hr2
  have hmem : ∀ q, coreDist (f q) < 1 := fun q => by
    have h2 : coreDist q.2.1 < 1 := q.2.2
    rw [coreDist, Real.sqrt_lt' one_pos] at h2
    rw [coreDist, hax, Real.sqrt_lt' one_pos]
    simp [f]
    nlinarith [q.1.2.1, q.1.2.2, mul_nonneg (mul_nonneg q.1.2.1 (show (0 : ℝ) ≤ 2 - q.1 by
      linarith [q.1.2.2])) (add_nonneg (sq_nonneg (axisDist q.2.1 - 2)) (sq_nonneg (q.2.1 2)))]
  have hcont : Continuous fun q => (⟨f q, hmem q⟩ : solidTorus) := by
    have hr : ∀ q : unitInterval × solidTorus, axisDist q.2.1 ≠ 0 :=
      fun q => (axisDist_pos q.2.2).ne'
    have ha : Continuous fun q : unitInterval × solidTorus => axisDist q.2.1 := by
      unfold axisDist; fun_prop
    refine Continuous.subtype_mk ?_ _
    simp only [f, k]
    fun_prop (disch := exact hr)
  refine ⟨⟨_, hcont⟩, fun x => Subtype.ext ?_, fun x => ?_, ?_⟩
  · ext i; fin_cases i <;> simp [f, k]
  · have hr := axisDist_pos x.2
    let z : ℂ := ⟨x.1 0, x.1 1⟩
    have hz : ‖z‖ = axisDist x.1 := by
      rw [Complex.norm_def, Complex.normSq_apply, axisDist]; congr 1; ring
    have hz0 : -z ≠ 0 := neg_ne_zero.2 (norm_pos_iff.1 (hz ▸ hr))
    have hl := Complex.neg_pi_lt_arg (-z)
    have hu := Complex.arg_le_pi (-z)
    refine ⟨⟨(Complex.arg (-z) + Real.pi) / (2 * Real.pi),
      div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).2 (by linarith)⟩, Subtype.ext ?_⟩
    ext i
    fin_cases i <;> simp [core, f, k, mul_div_cancel₀, Real.pi_ne_zero, Real.cos_add_pi,
      Real.sin_add_pi, Complex.cos_arg hz0, Complex.sin_arg, norm_neg, hz, z] <;> field_simp
  · rintro _ ⟨s, rfl⟩
    have h : axisDist (core s).1 = 2 := by
      rw [axisDist, Real.sqrt_eq_iff_eq_sq (by positivity) zero_le_two]
      simp [core]
      linear_combination 4 * Real.cos_sq_add_sin_sq (2 * Real.pi * (s : ℝ))
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [f, k, h]
    simp [core]

end Canon.SolidTorusCollar
