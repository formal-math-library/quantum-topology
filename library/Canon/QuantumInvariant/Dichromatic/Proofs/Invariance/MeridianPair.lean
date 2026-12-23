/-
A component with a meridian in a pre-modular category.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.MeridianWeight

/-!
# Components with meridians in a pre-modular category

A meridian of any radius on the tubes of a component in a simple colour, framed along the component
and in weights that agree on dual classes, is deleted for the weighted sum of the scalars of the
loops round that colour.

## Main results

* `HandleCalculus.valueWithLoops_meridian_tube`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff
open Canon Canon.RibbonValue
open Skein.RibbonLevel
open Skein.Encircled (side)
open CylinderProfile (point)

namespace HandleCalculus

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

omit [Canon.IsFusionCategory k C] in
/-- A meridian of any radius on the tubes of a component in a simple colour, run either way and
framed along it, in weights that are the same on dual classes multiplies the value by the weighted
scalars of the loops round that colour. -/
theorem valueWithLoops_meridian_tube [HasScalarEnd_o k (𝟙_ C)]
    (t : SimpleClass C ≃ SimpleClass C) (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C)))
    {T : Link} {τ : Fin T.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : T.IsOpenTubeFamily τ) (i : Fin T.numComponents) (R : ClosedGraph C)
    (hE : R.1.numEdges = 0) (hP : R.1.numCoupons = 0) (hR : ∀ q, τ i q ∉ R.1.image)
    (D : SpatialFramedLink) (hD : D.numComponents = 1)
    (hcore : ∀ j u, D.curve j u = T.curve i u) (hdD : Disjoint D.toFramedLink.image R.1.image)
    (a : SimpleClass C) (w : SimpleClass C → k) (hw : ∀ s, w (t s) = w s) (L : SpatialFramedLink)
    (hL : L.numComponents = 1) {c σ e : ℝ} (hc : 0 < c) (hσ : σ = 1 ∨ σ = -1) (he : e ≠ 0)
    (hmer : ∀ j u, L.curve j u = τ i (0, c • unitPoint (σ * u)))
    (hframe : ∀ j u, L.framing j u = fderiv ℝ (τ i) (0, c • unitPoint (σ * u)) (e, 0)) :
    valueWithLoops k (withLoops R D.toFramedLink (fun _ => a.rep) hdD) L.toFramedLink
        (fun s : SimpleClass C => s.rep) (fun _ => w) =
      (∑ U : SimpleClass C, w U * loopScalar k a.rep U.rep) *
        value k (withLoops R D.toFramedLink (fun _ => a.rep) hdD) := by
  -- tubes rescaled to the radius of the meridian
  let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hA : ∀ p, A p = (p.1, c • p.2) := fun p => rfl
  let τ' : Fin T.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i => τ i ∘ A
  have hd' : ∀ i p, fderiv ℝ (τ' i) p = (fderiv ℝ (τ i) (A p)).comp A := fun i p => by
    rw [fderiv_comp _ ((h.smooth i).differentiable (by simp) _) A.differentiableAt, A.fderiv]
  have hAb : Bijective A := ⟨fun p q e => by
      rw [hA, hA, Prod.mk.injEq] at e
      exact Prod.ext e.1 (smul_right_injective ℂ hc.ne' e.2),
    fun p => ⟨(p.1, c⁻¹ • p.2),
      (hA _).trans (Prod.ext rfl (smul_inv_smul₀ hc.ne' p.2))⟩⟩
  have h' : T.IsOpenTubeFamily τ' :=
    ⟨fun i => (h.smooth i).comp A.contDiff, fun i s z => h.periodic i s (c • z),
      fun i p => by rw [hd']; exact (h.deriv_bijective i _).comp hAb,
      fun i j p q e => by
        obtain ⟨h1, h2, h3⟩ := h.eq_imp i j _ _ e
        exact ⟨h1, smul_right_injective ℂ hc.ne' h2, h3⟩,
      fun i s => by simp [τ', hA, h.core]⟩
  have hR' : ∀ q, τ' i q ∉ R.1.image := fun q => hR _
  have hmer' : ∀ j u, L.curve j u = τ' i (0, unitPoint (σ * u)) := hmer
  have hframe' : ∀ j u, L.framing j u = fderiv ℝ (τ' i) (0, unitPoint (σ * u)) (e, 0) :=
    fun j u => (hframe j u).trans (by simp [hd', hA])
  obtain ⟨ε, hε, hdet⟩ := h'.exists_det_pos i
  obtain ⟨hloc, hinj, hor, hmem, haxis⟩ :=
    h'.axisChart_tube i (show ε ≠ 0 by rcases hε with rfl | rfl <;> norm_num) hdet
  set φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x => τ' i (arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)
  let o : Bool := decide (ε = σ)
  have hpoint : ∀ u z : ℝ, (⟨point o (2 * π * u) z 0, ε * point o (2 * π * u) z 1⟩ : ℂ) =
      unitPoint (σ * u) := fun u z => by
    have hu : unitPoint (σ * u) = ⟨cos (2 * π * (σ * u)), sin (2 * π * (σ * u))⟩ := by
      rw [unitPoint, Circle.coe_exp]
      exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
    rw [hu]
    rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;>
      simp [o, point, side, show ¬((-1 : ℝ) = 1) by norm_num,
        show ¬((1 : ℝ) = -1) by norm_num]
  let S := withLoops R D.toFramedLink (fun _ => a.rep) hdD
  let α : S.1.Strand := .inl (Fin.castAdd R.1.numLoops (⟨0, hD ▸ one_pos⟩ : Fin D.numComponents))
  have himD : D.toFramedLink.image = range (T.curve i) := by
    rw [image_toFramedLink D]
    ext x
    refine ⟨fun hx => ?_, fun ⟨u, hu⟩ =>
      mem_iUnion.2 ⟨⟨0, hD ▸ one_pos⟩, u, (hcore _ u).trans hu⟩⟩
    obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hx
    exact ⟨u, (hcore j u).symm⟩
  have him : S.1.image = range (T.curve i) ∪ R.1.image := by rw [image_withLoops, himD]
  have hax : ∀ x, φ x ∈ S.1.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    rw [him]
    refine ⟨?_, fun hx => .inl ⟨arctan (x 2) / (2 * π), ?_⟩⟩
    · rintro (⟨u, hu⟩ | hx)
      · exact (hmem x).1 (mem_iUnion.2 ⟨i, u, hu⟩)
      · exact absurd hx (hR' _)
    · rw [← haxis]
      refine congrArg φ ?_
      ext j; fin_cases j <;> simp [hx.1, hx.2]
  have hφp : ∀ u, φ (point o (2 * π * u) 0) = τ' i (0, unitPoint (σ * u)) := fun u => by
    show τ' i (arctan (point o (2 * π * u) 0 2) / (2 * π), _) = _
    rw [hpoint]
    simp [point]
  refine valueWithLoops_meridian_weight S (show 0 + R.1.numEdges = 0 by rw [hE])
    (show 0 + R.1.numCoupons = 0 by rw [hP]) α a ?_ t ht w hw o L hL hloc hinj hor
    hax (s := fun z => arctan z / (2 * π)) (.inl (arctan_strictMono.div_const two_pi_pos))
    (by fun_prop) (fun z => mem_univ _) (fun z => ?_) (fun j u => (hmer' j u).trans (hφp u).symm)
    (mul_ne_zero two_pi_pos.ne' he) (fun j u => ?_) ?_
  · exact Fin.append_left (fun _ => a.rep) R.1.loopColour _
  · refine (haxis z).trans ?_
    refine (hcore ⟨0, hD ▸ one_pos⟩ _).symm.trans ?_
    exact (congrArg Bundle.TotalSpace.proj (congrFun (Fin.append_left D.toFramedLink.band R.1.loop
      (⟨0, hD ▸ one_pos⟩ : Fin D.numComponents)) _)).symm
  · refine (hframe' j u).trans ?_
    set p := point o (2 * π * u) 0
    have h1 : HasDerivAt (fun s : ℝ => (arctan (2 * π * e * s) / (2 * π), (unitPoint (σ * u) : ℂ)))
        ((e, 0) : ℝ × ℂ) 0 := by
      have h0 := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * π * e)).arctan).div_const (2 * π)).prodMk
        (hasDerivAt_const (0 : ℝ) (unitPoint (σ * u) : ℂ))
      convert h0 using 2
      simp
      field_simp
      simp
    have h2 : HasDerivAt (fun s : ℝ => p + s • ((2 * π * e) • EuclideanSpace.single 2 1))
        ((2 * π * e) • EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        ((2 * π * e) • EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))).const_add p
    have h3 := ((h'.smooth i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h4 := ((hloc p).mdifferentiableAt
      (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) h2 (by simp)
    refine (Eq.trans ?_ (h3.unique (h4.congr_of_eventuallyEq ?_)))
    · simp
    · refine .of_forall fun s => ?_
      show τ' i (_, _) = φ (p + s • ((2 * π * e) • EuclideanSpace.single 2 1))
      simp only [φ]
      have hq : p + s • ((2 * π * e) • EuclideanSpace.single 2 1) =
          point o (2 * π * u) (2 * π * e * s) := by
        ext j; fin_cases j <;> simp [p, point]; ring
      rw [hq, hpoint]
      simp [point]
  · rw [him, image_toFramedLink L]
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hx
    have hx₀ : τ' i (0, unitPoint (σ * u)) ∈ range (T.curve i) ∪ R.1.image := hmer' j u ▸ hx'
    rcases hx₀ with ⟨s, hs⟩ | hx₀
    · rw [← h'.core] at hs
      exact Circle.coe_ne_zero _ (h'.eq_imp i i _ _ hs).2.1.symm
    · exact hR' _ hx₀

end HandleCalculus

end
