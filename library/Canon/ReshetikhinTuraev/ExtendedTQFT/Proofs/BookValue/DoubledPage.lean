/-
The result of a surgery on a framed closed pure braid as the double of a surface.
-/
import Canon.Lemmas.BordismPresentation.Model.BubbleShape
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SurgeryBook
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SurgeryDiffeomorph

/-!
# The double of a page

The open book of a surgery on a framed closed pure braid, read on a surface with a homeomorphism
onto the page, is the surface times the interval with the two ends glued by the monodromy and the
segments over the boundary collapsed.

## Main definitions

* `ReshetikhinTuraev.BookValue.timePlane`: the coordinates of the page and the time, run backwards.
* `ReshetikhinTuraev.BookValue.doubledPage χ Φ`: the open book read on a surface.

## Main results

* `ReshetikhinTuraev.BookValue.exists_isDoubledMap`: the result of a surgery is the double of a
  surface.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Filter Set Braid DefectTQFT.SurgeryHQFT.OpenBook BordismB
open Module (Basis finrank)
open Manifold (halfLineMk)
open BordismPresentation.Fold (left right)
open BordismPresentation.Model (IsDoubledMap)

noncomputable section

namespace ReshetikhinTuraev.BookValue

/-- The coordinates of the page and the time which runs backwards. -/
def timePlane (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x.2.re, x.2.im, 1 - x.1]

theorem contDiff_timePlane : ContDiff ℝ ∞ timePlane := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd
  · exact contDiff_const.sub contDiff_fst

theorem fderiv_timePlane (x v : ℝ × ℂ) :
    fderiv ℝ timePlane x v = !₂[v.2.re, v.2.im, -v.1] := by
  have h : ∀ i, HasFDerivAt (fun y => timePlane y i)
      ((EuclideanSpace.proj i).comp (fderiv ℝ timePlane x)) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      (contDiff_timePlane.differentiable (by simp) x).hasFDerivAt
  ext i
  fin_cases i
  · exact congrArg (fun T : ℝ × ℂ →L[ℝ] ℝ => T v)
      ((h 0).unique (Complex.reCLM.hasFDerivAt.comp x hasFDerivAt_snd))
  · exact congrArg (fun T : ℝ × ℂ →L[ℝ] ℝ => T v)
      ((h 1).unique (Complex.imCLM.hasFDerivAt.comp x hasFDerivAt_snd))
  · exact congrArg (fun T : ℝ × ℂ →L[ℝ] ℝ => T v) ((h 2).unique (hasFDerivAt_fst.const_sub 1))

/-- The standard orientation of the plane as that of a basis. -/
theorem complexOrientation_eq : PlanarDomain.complexOrientation =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation := by
  rw [PlanarDomain.complexOrientation, Basis.orientation_reindex]
  rfl

theorem hasMFDerivAt_timePlane (x : ℝ × ℂ) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) timePlane x (fderiv ℝ timePlane x) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (contDiff_timePlane.differentiable (by simp) x).hasFDerivAt.hasMFDerivAt

theorem contMDiff_timePlane :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ timePlane := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contDiff_timePlane.contMDiff

/-- The page times the interval which runs backwards has the opposite orientation. -/
theorem preservesAt_timePlane (x : ℝ × ℂ) :
    (Manifold.lineOrientation.prod PlanarDomain.planeOrientation).PreservesAt
      (-Manifold.Orientation.euclidean 3) timePlane x := by
  have h3 : finrank ℝ (ℝ × ℂ) = 3 := by simp [Complex.finrank_real_complex]
  set B : Basis (Fin 3) ℝ (ℝ × ℂ) :=
    ((Basis.singleton (Fin 1) ℝ).prod Complex.basisOneI).reindex finSumFinEquiv with hB
  have hs : ∀ s, B (finSumFinEquiv s) = (Basis.singleton (Fin 1) ℝ).prod Complex.basisOneI s :=
    fun s => by rw [hB, Basis.reindex_apply, Equiv.symm_apply_apply]
  have h0 : B 0 = (1, 0) := (hs (Sum.inl 0)).trans (by simp)
  have h1 : B 1 = (0, 1) := (hs (Sum.inr 0)).trans (by simp)
  have h2 : B 2 = (0, I) := (hs (Sum.inr 1)).trans (by simp)
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg h3 finrank_euclideanSpace_fin B
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ?_ (Basis.orientation_reindex _ _).symm ?_
  · exact (congrArg (Orientation.prod (R := ℝ) (E := ℝ) (F := ℂ) _) complexOrientation_eq).trans
      (Orientation.prod_reindex_orientation (Module.finrank_self ℝ) Complex.finrank_real_complex
        (Basis.singleton (Fin 1) ℝ) Complex.basisOneI h3.symm)
  · have hdet : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i =>
        fderiv ℝ timePlane x (B i)) < 0 := by
      rw [Basis.det_apply, Matrix.det_fin_three]
      simp only [Basis.toMatrix_apply, h0, h1, h2]
      simp [fderiv_timePlane]
    refine (congrArg (fun v : Fin 3 → EuclideanSpace ℝ (Fin 3) =>
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v < 0) (funext fun i => ?_)).mpr hdet
    exact congrArg (fun T : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T (B i))
      (hasMFDerivAt_timePlane x).mfderiv

section Double

variable {M N : ClosedOrientedManifold 1} {S : BordismB M N} {L : CollarDiffeo S S} {n : ℕ}
  {w : List (Fin (n - 1) × Bool)} {κ : Fin n → ℤ} {χ : S.carrier → ℂ} {Y : Type*}
  [TopologicalSpace Y] {Φ : ℂ × ℝ → Y}

/-- The open book read on a surface, with the time backwards. -/
def doubledPage (χ : S.carrier → ℂ) (Φ : ℂ × ℝ → Y) (a : Icc (0 : ℝ) 1 × S.carrier) : Y :=
  Φ (χ a.2, 1 - a.1)

theorem isDoubledMap_doubledPage (hχ : Function.Injective χ) (hr : ∀ p, χ p ∈ page n)
    (hb : ∀ p, χ p ∈ pageInterior n ↔ ∀ x, S.inCollar (halfLineMk 0, x) ≠ p)
    (hL : ∀ p, χ (L p) = framedMonodromy w κ (χ p)) (hΦ : IsBookMap n (framedMonodromy w κ) Φ) :
    IsDoubledMap L (doubledPage χ Φ) := by
  intro a b
  have hI : ∀ s : Icc (0 : ℝ) 1, 1 - (s : ℝ) ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
  have hglue : ∀ a b : Icc (0 : ℝ) 1 × S.carrier,
      (1 - (a.1 : ℝ) = 1 ∧ (χ b.2, 1 - (b.1 : ℝ)) = (framedMonodromy w κ (χ a.2), 0)) ↔
        (a.1 = left ∧ b = (right, L a.2)) := fun a b => by
    rw [Prod.ext_iff, Prod.ext_iff, ← hL, hχ.eq_iff, Subtype.ext_iff, Subtype.ext_iff, sub_eq_self,
      sub_eq_zero, eq_comm (a := (1 : ℝ)), and_comm (a := b.2 = L a.2)]
  rw [doubledPage, doubledPage, hΦ.eq_iff ⟨hr _, hI _⟩ ⟨hr _, hI _⟩]
  refine or_congr ?_ (or_congr ?_ (or_congr (hglue a b) (hglue b a)))
  · rw [Prod.ext_iff, Prod.ext_iff, hχ.eq_iff, sub_right_inj, ← Subtype.ext_iff, and_comm]
  · rw [hχ.eq_iff, hb]
    push Not
    exact ⟨fun ⟨e, x, hx⟩ => ⟨x, hx.symm, e ▸ hx.symm⟩,
      fun ⟨x, h₁, h₂⟩ => ⟨h₁.trans h₂.symm, x, h₁.symm⟩⟩

theorem continuous_doubledPage {φ : ℂ → ℂ} (hχ : Continuous χ) (hr : ∀ p, χ p ∈ page n)
    (hΦ : IsBookMap n φ Φ) : Continuous (doubledPage χ Φ) :=
  hΦ.continuousOn.comp_continuous (by fun_prop) fun a =>
    ⟨hr _, by linarith [a.1.2.2], by linarith [a.1.2.1]⟩

theorem surjective_doubledPage {φ : ℂ → ℂ} (hr : page n ⊆ range χ) (hΦ : IsBookMap n φ Φ) :
    Function.Surjective (doubledPage χ Φ) := fun y => by
  obtain ⟨⟨p, t⟩, ⟨hp, ht⟩, e⟩ := hΦ.exists_eq y
  obtain ⟨q, rfl⟩ := hr hp
  exact ⟨(⟨1 - t, by linarith [ht.2], by linarith [ht.1]⟩, q),
    (congrArg (fun r => Φ (χ q, r)) (sub_sub_cancel _ _)).trans e⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H Y] [IsManifold J ∞ Y]
  {o : Manifold.Orientation J Y}
  {U : Set (EuclideanSpace ℝ (Fin 3))}

/-- Where the open book is smooth and reverses the orientation of the page times the interval, the
double is a local diffeomorphism which preserves the orientation. -/
theorem isLocalDiffeomorphAt_doubledPage (hU : IsOpen U)
    (hs : ∀ y ∈ U, ContMDiffAt (𝓡 3) J ∞ (fun y => Φ (slab y)) y)
    (ho : ∀ y ∈ U, (Manifold.Orientation.euclidean 3).PreservesAt (-o) (fun y => Φ (slab y)) y)
    {p : S.carrier} (hp : (𝓡∂ (1 + 1)).IsInteriorPoint p)
    (hχ : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) ∞ χ q)
    (hχo : S.orientation.PreservesAt PlanarDomain.planeOrientation χ p) {s : Icc (0 : ℝ) 1}
    (h0 : s ≠ left) (h1 : s ≠ right) (hsU : timePlane (s, χ p) ∈ U) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) J ∞ (doubledPage χ Φ) (s, p) ∧
      ((Manifold.Orientation.icc 0 1).prod S.orientation).PreservesAt o (doubledPage χ Φ)
        (s, p) := by
  have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun e => h0 (Subtype.ext e.symm)
  have hs1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun e => h1 (Subtype.ext e)
  set G : Icc (0 : ℝ) 1 × S.carrier → EuclideanSpace ℝ (Fin 3) :=
    timePlane ∘ Prod.map Subtype.val χ with hG
  have hval : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    contMDiff_subtypeVal_Icc
  have hprod : ∀ᶠ a in 𝓝 (s, p), ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ (Prod.map Subtype.val χ) a := by
    filter_upwards [continuousAt_snd.eventually hχ] with a ha using hval.contMDiffAt.prodMap' ha
  have hGs : ∀ᶠ a in 𝓝 (s, p), ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡 3) ∞ G a := by
    filter_upwards [hprod] with a ha using contMDiff_timePlane.contMDiffAt.comp a ha
  have hGU : ∀ᶠ a in 𝓝 (s, p), G a ∈ U :=
    hGs.self_of_nhds.continuousAt.eventually_mem (hU.mem_nhds hsU)
  have hor : ((Manifold.Orientation.icc 0 1).prod S.orientation).PreservesAt o
      (doubledPage χ Φ) (s, p) := by
    have h₁ : ((Manifold.Orientation.icc 0 1).prod S.orientation).PreservesAt
        (Manifold.lineOrientation.prod PlanarDomain.planeOrientation) (Prod.map Subtype.val χ)
          (s, p) :=
      Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_subtypeVal_icc hs1)
        hχo (hval.mdifferentiableAt (by simp)) (hχ.self_of_nhds.mdifferentiableAt (by simp))
    have h₂ : ((Manifold.Orientation.icc 0 1).prod S.orientation).PreservesAt
        (-Manifold.Orientation.euclidean 3) G (s, p) :=
      (preservesAt_timePlane _).comp h₁ (contMDiff_timePlane.mdifferentiableAt (by simp))
        (hprod.self_of_nhds.mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp (g := fun y => Φ (slab y)) (f := G) (x := (s, p))
      (Manifold.Orientation.preservesAt_neg_left_iff.2 (ho _ hsU)) h₂
      ((hs _ hsU).mdifferentiableAt (by simp)) (hGs.self_of_nhds.mdifferentiableAt (by simp))
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_ ?_
    (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt hor), hor⟩
  · have : (s, p) ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).interior (Icc (0 : ℝ) 1 × S.carrier) := by
      rw [ModelWithCorners.interior_prod]
      exact ⟨Icc_isInteriorPoint_interior ⟨hs0, hs1⟩, hp⟩
    exact this
  · filter_upwards [hGs, hGU] with a ha hb using (hs _ hb).comp a ha

/-- **The double of a surface with a homeomorphism onto the page** is the result of surgery on the
framed closure of a pure word, where the two ends are glued by the monodromy. -/
theorem exists_isDoubledMap {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hK : IsClosedBraidFrom w id K) (hw : strandPerm w = 1) {E H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace H Y] [IsManifold J ∞ Y]
    [BoundarylessManifold J Y] {o : Manifold.Orientation J Y}
    (hY : Kirby.IsSurgery ⟨K.toSphere, κ⟩ Y o) (hχ : Continuous χ) (hχi : Function.Injective χ)
    (hr : range χ = page n)
    (hb : ∀ p, χ p ∈ pageInterior n ↔ ∀ x, S.inCollar (halfLineMk 0, x) ≠ p)
    (hL : ∀ p, χ (L p) = framedMonodromy w κ (χ p)) {p : S.carrier}
    (hp : (𝓡∂ (1 + 1)).IsInteriorPoint p) (hpi : χ p ∈ pageInterior n)
    (hpk : ∀ k : Fin n, 1 / 12 < ‖χ p - k.val‖)
    (hχs : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) ∞ χ q)
    (hχo : S.orientation.PreservesAt PlanarDomain.planeOrientation χ p) :
    ∃ Φ : Icc (0 : ℝ) 1 × S.carrier → Y, Continuous Φ ∧ Function.Surjective Φ ∧
      IsDoubledMap L Φ ∧ ∀ s, s ≠ left → s ≠ right →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) J ∞ Φ (s, p) ∧
          ((Manifold.Orientation.icc 0 1).prod S.orientation).PreservesAt o Φ (s, p) := by
  obtain ⟨M₀, _, _, _, _, o₀, Φ, hM₀, hΦ, hΦs⟩ := exists_isSurgery_isBookMap hK hw κ
  obtain ⟨F, hF⟩ := hM₀.exists_diffeomorph hY
  have hr' : ∀ p, χ p ∈ page n := fun p => hr ▸ mem_range_self p
  set U : Set (EuclideanSpace ℝ (Fin 3)) := {y | (slab y).1 ∈ pageInterior n ∧
    (∀ k : Fin n, 1 / 12 < ‖(slab y).1 - k.val‖) ∧ (slab y).2 ∈ Ioo (0 : ℝ) 1} with hUdef
  have hfar : IsOpen {y | ∀ k : Fin n, 1 / 12 < ‖(slab y).1 - k.val‖} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const
      (continuous_slab.fst.sub continuous_const).norm
  have hU : IsOpen U := ((isOpen_pageInterior n).preimage continuous_slab.fst).inter
    (hfar.inter (isOpen_Ioo.preimage continuous_slab.snd))
  have hFo : (-o₀).Preserves (-o) F := Manifold.Orientation.preserves_neg_neg_iff.2 hF
  refine ⟨F ∘ doubledPage χ Φ, F.continuous.comp (continuous_doubledPage hχ hr' hΦ),
    F.surjective.comp (surjective_doubledPage hr.ge hΦ), fun a b => F.injective.eq_iff.trans
      (isDoubledMap_doubledPage hχi hr' hb hL hΦ a b), fun s h0 h1 => ?_⟩
  exact isLocalDiffeomorphAt_doubledPage (Φ := F ∘ Φ) hU
    (fun y hy => F.contMDiff.contMDiffAt.comp y (hΦs y hy.1 hy.2.1 hy.2.2).1)
    (fun y hy => Manifold.Orientation.PreservesAt.comp (g := F) (f := fun y => Φ (slab y)) (hFo _)
      (hΦs y hy.1 hy.2.1 hy.2.2).2 (F.contMDiff.mdifferentiableAt (by simp))
      ((hΦs y hy.1 hy.2.1 hy.2.2).1.mdifferentiableAt (by simp))) hp hχs hχo h0 h1
    ⟨hpi, hpk, by
      have h0' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun e => h0 (Subtype.ext e.symm)
      have h1' : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun e => h1 (Subtype.ext e)
      exact ⟨sub_pos.2 h1', sub_lt_self 1 h0'⟩⟩

end Double

end ReshetikhinTuraev.BookValue

end
