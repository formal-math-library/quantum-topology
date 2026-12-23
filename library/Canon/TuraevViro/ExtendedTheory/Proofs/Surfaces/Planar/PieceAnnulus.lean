/-
The cylinder over the circle with its incoming end bent, as an annulus with arcs of the twist.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Bicategory
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.PlanarDomain.Annulus
import Canon.Lemmas.ShortProofs.TuraevViro.TwistArcs.Proofs.Lift
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.ArcTriangulation

/-!
# The cylinder as a surface of a piece

A product of the circle with the segment is carried by `(u, w) ↦ (1 + u) w` onto the annulus of
the twist, the incoming circle to the inner and the outgoing one to the outer circle.  With the
incoming circle bent to the outgoing side the two loops, the outgoing one first, run round the
circles of radius `2` and `1` from their rightmost points, so the arcs of the twist fulfil the
hypotheses of triangulations through arcs.

## Main definitions

* `ShortProofs.TuraevViroExtended.annulusModel`: the map to the plane.
* `ShortProofs.TuraevViroExtended.annulusLoops`: the loops of the bent cylinder.

## Main results

* `ShortProofs.TuraevViroExtended.circleCurve_annulusLoops`: the loops in the annulus.
* `ShortProofs.TuraevViroExtended.exists_twistTriangulation`: triangulations of the bent cylinder
  through the arcs of the twist.
-/

open Function Set BordismB TuraevViro TuraevViro.Surfaces
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

attribute [local instance] finrank_real_complex_fact'

/-- The point `(u, w)` of the cylinder in the annulus. -/
def annulusPoint (p : Icc (0 : ℝ) 1 × Circle) : ℂ := ((1 + p.1 : ℝ) : ℂ) * (p.2 : ℂ)

theorem norm_annulusPoint (p : Icc (0 : ℝ) 1 × Circle) : ‖annulusPoint p‖ = 1 + p.1 := by
  rw [annulusPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [p.1.2.1])]

theorem range_annulusPoint : range annulusPoint = twistAnnulus := by
  ext z
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨p, rfl⟩
    show 1 ≤ ‖annulusPoint p‖ ∧ ‖annulusPoint p‖ ≤ 2
    rw [norm_annulusPoint]
    constructor <;> linarith [p.1.2.1, p.1.2.2]
  · obtain ⟨h1, h2⟩ : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := hz
    refine ⟨(⟨‖z‖ - 1, by linarith, by linarith⟩, Circle.exp (Complex.arg z)), ?_⟩
    show ((1 + (‖z‖ - 1) : ℝ) : ℂ) * _ = z
    rw [add_sub_cancel, Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I z

theorem injective_annulusPoint : Injective annulusPoint := fun p q h => by
  have h1 : (1 + p.1 : ℝ) = 1 + q.1 := by
    rw [← norm_annulusPoint, ← norm_annulusPoint, h]
  have h0 : ((1 + p.1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by linarith [p.1.2.1] : (0 : ℝ) < 1 + p.1).ne'
  refine Prod.ext (Subtype.ext (by linarith)) (Circle.ext ?_)
  exact mul_left_cancel₀ h0 (h.trans (by rw [annulusPoint, h1]))

theorem contMDiff_annulusPoint :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ annulusPoint := by
  have hu : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ) ∞ fun p : Icc (0 : ℝ) 1 × Circle =>
      (p.1 : ℝ) := contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hw : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p : Icc (0 : ℝ) 1 × Circle =>
      (p.2 : ℂ) := Manifold.contMDiff_circle_coe.comp contMDiff_snd
  exact (ContDiff.contMDiff (f := fun p : ℝ × ℂ => ((1 + p.1 : ℝ) : ℂ) * p.2)
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_fst)).mul contDiff_snd)).comp
      (hu.prodMk_space hw)

/-- At every point the derivative of the map to the annulus is injective. -/
theorem injective_mfderiv_annulusPoint (p : Icc (0 : ℝ) 1 × Circle) :
    Injective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) annulusPoint p) := by
  have hp : annulusPoint p ≠ 0 := fun h => by
    have := norm_annulusPoint p
    rw [h, norm_zero] at this
    linarith [p.1.2.1]
  have hG := contMDiff_annulusPoint.mdifferentiableAt (x := p) (by simp)
  have hn : DifferentiableAt ℝ (fun z : ℂ => ‖z‖ - 1) (annulusPoint p) :=
    ((contDiffAt_norm ℝ hp (n := 1)).differentiableAt one_ne_zero).sub_const 1
  have hd : DifferentiableAt ℝ (fun z : ℂ => ‖z‖⁻¹ • z) (annulusPoint p) :=
    (((contDiffAt_norm ℝ hp (n := 1)).differentiableAt one_ne_zero).inv
      (norm_ne_zero_iff.2 hp)).smul differentiableAt_id
  intro v v' h
  have h1 : (fun z : ℂ => ‖z‖ - 1) ∘ annulusPoint =
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ Prod.fst :=
    funext fun q => by simp [norm_annulusPoint]
  have h2 : (fun z : ℂ => ‖z‖⁻¹ • z) ∘ annulusPoint = fun q => (q.2 : ℂ) := by
    funext q
    have : (1 + q.1 : ℝ) ≠ 0 := by linarith [q.1.2.1]
    show ‖annulusPoint q‖⁻¹ • annulusPoint q = (q.2 : ℂ)
    rw [norm_annulusPoint, annulusPoint, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ this, Complex.ofReal_one, one_mul]
  have e1 := mfderiv_comp p hn.mdifferentiableAt hG
  have e2 := mfderiv_comp p hd.mdifferentiableAt hG
  rw [h1, mfderiv_comp p ((contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero)
    mdifferentiableAt_fst, mfderiv_fst] at e1
  have h2' : mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ)
      (fun q : Icc (0 : ℝ) 1 × Circle => (q.2 : ℂ)) p =
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2).comp
        (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡 1) Prod.snd p) :=
    mfderiv_comp p ((Manifold.contMDiff_circle_coe (n := 1) p.2).mdifferentiableAt one_ne_zero)
      mdifferentiableAt_snd
  rw [h2] at e2
  replace e2 := h2'.symm.trans e2
  rw [mfderiv_snd] at e2
  refine Prod.ext (Manifold.injective_mfderiv_subtypeVal_Icc p.1 ?_)
    (Manifold.injective_mfderiv_coe_sphere (E := ℂ) p.2 ?_)
  · have a := DFunLike.congr_fun e1 v
    have b := DFunLike.congr_fun e1 v'
    exact a.trans ((congrArg _ h).trans b.symm)
  · have a := DFunLike.congr_fun e2 v
    have b := DFunLike.congr_fun e2 v'
    exact a.trans ((congrArg _ h).trans b.symm)

variable {S : BordismB circle circle} {f : circle.carrier → circle.carrier}
  {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier}

/-- The planar model of a product of the circle with the segment. -/
def annulusModel (c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯
    S.carrier) : S.carrier → ℂ :=
  annulusPoint ∘ c.symm

theorem injective_annulusModel : Injective (annulusModel c) :=
  injective_annulusPoint.comp c.symm.injective

theorem range_annulusModel : range (annulusModel c) = twistAnnulus :=
  (c.symm.surjective.range_comp _).trans range_annulusPoint

theorem contMDiff_annulusModel : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 (annulusModel c) :=
  (contMDiff_annulusPoint.comp c.symm.contMDiff).of_le (by exact_mod_cast le_top)

theorem bijective_mfderiv_annulusModel (x : S.carrier) :
    Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (annulusModel c) x) := by
  have hinj : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (annulusModel c) x) := by
    rw [annulusModel, mfderiv_comp x (contMDiff_annulusPoint.mdifferentiableAt (by simp))
      (c.symm.mdifferentiable (by simp) x)]
    exact (injective_mfderiv_annulusPoint _).comp
      (c.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := ℝ) (V := EuclideanSpace ℝ (Fin 2)) (V₂ := ℂ)
    (f := (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (annulusModel c) x).toLinearMap)
    (finrank_euclideanSpace_fin.trans Complex.finrank_real_complex.symm)).1 hinj⟩

/-- The model preserves the orientation. -/
theorem preserves_annulusModel (h : IsProduct S f c) :
    S.orientation.Preserves PlanarDomain.planeOrientation (annulusModel c) := by
  intro x
  have hρ : ContDiff ℝ ∞ fun u : ℝ => 1 + u := contDiff_const.add contDiff_id
  have hA : annulusPoint = PlanarDomain.annulusMap fun u => 1 + u := rfl
  have h1 : ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation).Preserves
      PlanarDomain.planeOrientation annulusPoint := hA ▸
    PlanarDomain.preserves_annulusMap hρ (fun u => by simp) (by norm_num)
  have h2 := (Manifold.Orientation.Preserves.diffeomorph_symm h.1) x
  exact (h1 _).comp h2 (contMDiff_annulusPoint.mdifferentiableAt (by simp))
    (c.symm.mdifferentiable (by simp) x)

/-- The loop `t ↦ exp (2π t)` on each circle of the bent cylinder, the outgoing one first. -/
def annulusLoops : Fin 2 → ℝ → (circle.sum circle.reverse).carrier :=
  ![fun t => Sum.inl (Circle.exp (2 * Real.pi * t)),
    fun t => Sum.inr (Circle.exp (2 * Real.pi * t))]

theorem isCircleLoops_annulusLoops : IsCircleLoops annulusLoops :=
  isCircleLoops_exp.append (M := circle.reverse)
    (ℓ' := fun (_ : Fin 1) (t : ℝ) => Circle.exp (2 * Real.pi * t))
    ⟨isCircleLoops_exp.eq_iff, isCircleLoops_exp.exists_eq, isCircleLoops_exp.contMDiff,
      isCircleLoops_exp.injective_mfderiv⟩
    (fun i t => by fin_cases i; rfl) fun i t => by fin_cases i; rfl

/-- **The loops in the annulus.** -/
theorem circleCurve_annulusLoops (h : IsProduct S f c) (hf : ∀ x, f x = x) (j : Fin 2) (t : ℝ) :
    circleCurve (S := S.bendIn) (annulusModel c) annulusLoops j t =
      ((![2, 1] : Fin 2 → ℝ) j : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  obtain ⟨-, hi, ho⟩ := h
  let z : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩
  set x := Circle.exp (2 * Real.pi * t) with hx
  rw [← Circle.coe_exp, ← hx]
  fin_cases j
  · show annulusPoint (c.symm (S.outCollar (z, x))) = _
    conv_lhs => rw [← hf x]
    rw [ho z x ⟨1, by norm_num⟩ (by simp [z]), c.symm_apply_apply]
    simp [annulusPoint]
    norm_num
  · show annulusPoint (c.symm (S.inCollar (z, x))) = _
    rw [hi z x ⟨0, by norm_num⟩ (by simp [z]), c.symm_apply_apply]
    simp [annulusPoint]

/-- At the marked points the loops are vertical. -/
theorem re_deriv_circleCurve_annulusLoops (h : IsProduct S f c) (hf : ∀ x, f x = x) (j : Fin 2) :
    (deriv (circleCurve (S := S.bendIn) (annulusModel c) annulusLoops j) 0).re = 0 := by
  rw [funext (circleCurve_annulusLoops h hf j)]
  have h1 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi * 1 : ℝ) : ℂ) * Complex.I) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I
  rw [(h1.cexp.const_mul ((![2, 1] : Fin 2 → ℝ) j : ℂ)).deriv]
  simp

/-- **Triangulations of the bent cylinder through the arcs of the twist.**  The two arcs, read in
the annulus, are `twistArc`; they run from the marked point of the incoming circle to that of the
outgoing one.  Any numbering of the marked points is allowed and the triangulations are of class
`C¹`.  The positive triangles are counterclockwise once straightened with the division points fixed. -/
theorem exists_twistTriangulation (h : IsProduct S f c) (hf : ∀ x, f x = x) {κ : Type}
    {q : κ → (circle.sum circle.reverse).carrier} (e : κ ≃ Fin 2)
    (hq : ∀ x, q x = annulusLoops (e x) 0) :
    ∃ γ : Fin 2 → ℝ → S.bendIn.carrier,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, twistArc i t = annulusModel c (γ i t)) ∧
      (∀ i, γ i 0 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0) ∧
        γ i 1 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 0 0)) ∧
      ∃ N₀, ∀ N, N₀ ≤ N → 0 < N ∧ ∃ U : SurfaceTriangulation false S.bendIn q,
        U.IsChordFree ∧ ∃ (φ : Fin (2 * N) → Fin U.triangulation.numVertices)
          (v : Fin 2 → ℕ → Fin U.triangulation.numVertices),
          IsCutThrough U annulusLoops γ N φ v ∧ U.triangulation.IsOfClass (𝓡∂ 2) 1 ∧
          ∃ p : Fin U.triangulation.numVertices → ℂ, IsStraight U.triangulation p ∧
            (∀ x y z, x ≠ y → x ≠ z → y ≠ z → {x, y, z} ∈ U.triangulation.faces →
              (U.triangulation.IsPositiveOrdering S.bendIn.orientation ![x, y, z] ↔
                0 < area p x y z)) ∧
            (∀ i (a : ℕ), a ≤ N → p (v i a) = twistArc i (a / N)) ∧
            ∀ j (a : Fin N), p (φ (finProdFinEquiv (j, a))) =
              circleCurve (S := S.bendIn) (annulusModel c) annulusLoops j ((a : ℕ) / N) := by
  have hi := injective_annulusModel (c := c)
  obtain ⟨γ, hγ, hin, hends, hmeet, htrans⟩ :=
    exists_twistArcs contMDiff_annulusModel.continuous hi (range_annulusModel (c := c))
  have hloop : ∀ j, annulusModel c (S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops j 0)) =
      ((![2, 1] : Fin 2 → ℝ) j : ℂ) := fun j =>
    (circleCurve_annulusLoops h hf j 0).trans (by simp)
  have hend : ∀ i, γ i 0 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0) ∧
      γ i 1 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 0 0) := fun i =>
    ⟨hi ((hends i).1.trans (by rw [hloop]; simp)), hi ((hends i).2.trans (by rw [hloop]; simp))⟩
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  have : ConnectedSpace (Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have : ConnectedSpace S.bendIn.carrier := c.toHomeomorph.surjective.connectedSpace c.continuous
  have hbd : ∀ i t, t = 0 ∨ t = 1 →
      ∃ j, γ i t = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops j 0) := by
    rintro i t (rfl | rfl)
    exacts [⟨_, (hend i).1⟩, ⟨_, (hend i).2⟩]
  obtain ⟨N₀, hN₀⟩ := exists_chordFree_through_arcs (S := S.bendIn)
    (contMDiff_annulusModel (c := c)) hi bijective_mfderiv_annulusModel
    isCircleLoops_annulusLoops e hq γ twistArc
    (fun i => (contDiff_twistArc i).of_le (by exact_mod_cast le_top)) hγ
    (fun i t _ => deriv_twistArc_ne_zero i t) hbd hin hmeet
    fun i t j ht _ => htrans i t ht _ (re_deriv_circleCurve_annulusLoops h hf j)
  refine ⟨γ, hγ, hend, N₀, fun N hN => ?_⟩
  obtain ⟨hN, U, hU, φ, v, hcut, hcls, hplane⟩ := hN₀ N hN
  exact ⟨hN, U, hU, φ, v, hcut, hcls, hplane (preserves_annulusModel h)⟩

end ShortProofs.TuraevViroExtended
