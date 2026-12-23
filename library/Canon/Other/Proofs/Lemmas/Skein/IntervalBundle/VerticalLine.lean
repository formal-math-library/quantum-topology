import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Lemmas.Skein.Diagram.FramedLiftExistence
import Canon.Other.Proofs.Skein.IntervalBundle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The lines along the fibres of a submersion onto a surface

At each point the kernel of the differential of a submersion with one-dimensional fibres is a
line, and near each point it is spanned by a vector which varies continuously.
-/

noncomputable section

open Bundle Filter Function Module Set
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

namespace Skein

variable (I J) in
/-- A smooth submersion with one-dimensional fibres. -/
structure IsLineFibred (p : M → F) : Prop where
  contMDiff : ContMDiff J I ∞ p
  surjective : ∀ x, Surjective (mfderiv J I p x)
  finrank_eq : M → finrank ℝ E' = finrank ℝ E + 1

open Classical in
variable (I J) in
/-- A nonzero vector at `x` along the fibre, if there is one. -/
def verticalVector (p : M → F) (x : M) : E' :=
  if h : ∃ u : E', u ≠ 0 ∧ differential J I p x u = 0 then h.choose else 0

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {p : M → F}

omit [FiniteDimensional ℝ E'] in
/-- At each point some nonzero vector is killed by the projection. -/
lemma IsLineFibred.exists_vertical (h : IsLineFibred I J p) (x : M) :
    ∃ u : E', u ≠ 0 ∧ differential J I p x u = 0 := by
  by_contra hn
  push Not at hn
  have hinj : Injective (differential J I p x).toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun u hu => by_contra fun h0 => hn u h0 hu
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [h.finrank_eq x] at this
  omega

omit [FiniteDimensional ℝ E'] in
/-- The vertical vector is not zero. -/
lemma IsLineFibred.verticalVector_ne_zero (h : IsLineFibred I J p) (x : M) :
    verticalVector I J p x ≠ 0 := by
  rw [verticalVector, dif_pos (h.exists_vertical x)]
  exact (h.exists_vertical x).choose_spec.1

omit [FiniteDimensional ℝ E'] in
/-- The vertical vector is killed by the projection. -/
lemma IsLineFibred.differential_verticalVector (h : IsLineFibred I J p) (x : M) :
    differential J I p x (verticalVector I J p x) = 0 := by
  rw [verticalVector, dif_pos (h.exists_vertical x)]
  exact (h.exists_vertical x).choose_spec.2

omit [FiniteDimensional ℝ E] in
/-- The vectors along the fibre are the multiples of one of them. -/
lemma IsLineFibred.exists_smul_eq (h : IsLineFibred I J p) {x : M} {u v : E'} (hu : u ≠ 0)
    (hu' : differential J I p x u = 0) (hv : differential J I p x v = 0) :
    ∃ k : ℝ, k • u = v := by
  set D : E' →ₗ[ℝ] E := (differential J I p x).toLinearMap
  have hk : finrank ℝ (LinearMap.ker D) = 1 := by
    have h1 := D.finrank_range_add_finrank_ker
    rw [show LinearMap.range D = ⊤ from LinearMap.range_eq_top.2 (h.surjective x), finrank_top,
      h.finrank_eq x] at h1
    omega
  obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_nonzero' (⟨u, LinearMap.mem_ker.2 hu'⟩ : LinearMap.ker D)
    (by simpa [Subtype.ext_iff] using hu)).1 hk ⟨v, LinearMap.mem_ker.2 hv⟩
  exact ⟨k, congrArg Subtype.val hk⟩

variable [IsManifold I ∞ F] [IsManifold J ∞ M]

/-- Near each point the vectors along the fibres are spanned by one which, read in the chart at
the point, varies continuously. -/
theorem IsLineFibred.exists_continuousAt_vertical (h : IsLineFibred I J p) (x₀ : M) :
    ∃ c : M → E', ContinuousAt c x₀ ∧ ∀ᶠ y in 𝓝 x₀, c y ≠ 0 ∧
      ∃ k : ℝ, k ≠ 0 ∧ tangentCoordChange J x₀ y y (c y) = k • verticalVector I J p y := by
  set A : E' →L[ℝ] E := differential J I p x₀
  obtain ⟨u, hu, huA⟩ := h.exists_vertical x₀
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu
  set D := inTangentCoordinates J I id p (mfderiv J I p) x₀
  have hDc : ContinuousAt D x₀ :=
    ((h.contMDiff x₀).mfderiv_const (m := 0) (by simp)).continuousAt
  have hD₀ : D x₀ = A := by
    rw [show D x₀ = _ from (eventually_inTangentCoordinates_eq (I := J) (J := I)
      (h.contMDiff x₀).continuousAt).self_of_nhds]
    ext v
    show tangentCoordChange I (p x₀) (p x₀) (p x₀)
      (differential J I p x₀ (tangentCoordChange J x₀ x₀ x₀ v)) = differential J I p x₀ v
    rw [tangentCoordChange_self (I := J) (mem_extChartAt_source (I := J) x₀),
      tangentCoordChange_self (I := I) (mem_extChartAt_source (I := I) (p x₀))]
  have hinj : Injective (A.prod l) := (injective_iff_map_eq_zero _).2 fun v hv => by
    obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ (show (A v, l v) = (0, 0) from hv)
    obtain ⟨k, rfl⟩ := h.exists_smul_eq hu huA h1
    simp [hl] at h2
    simp [h2]
  let e : E' ≃L[ℝ] E × ℝ := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective (A.prod l).toLinearMap ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [h.finrank_eq x₀])).1 hinj⟩)
  have he : (e : E' →L[ℝ] E × ℝ) = A.prod l := rfl
  set G : M → E' →L[ℝ] E × ℝ := fun y => (D y).prod l with hG
  have hGc : ContinuousAt G x₀ :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp
      (hDc.prodMk continuousAt_const)
  have hG₀ : G x₀ = e := by rw [hG, he]; simp only [hD₀]
  have hinv : ContinuousAt (fun y => (G y).inverse) x₀ := by
    have h1 : ContinuousAt (ContinuousLinearMap.inverse : (E' →L[ℝ] E × ℝ) → _) (G x₀) := by
      rw [hG₀]; exact (contDiffAt_map_inverse (n := 0) e).continuousAt
    exact h1.comp hGc
  refine ⟨fun y => (G y).inverse (0, 1), hinv.clm_apply continuousAt_const, ?_⟩
  have hopen : ∀ᶠ y in 𝓝 x₀, ∃ e' : E' ≃L[ℝ] E × ℝ, (e' : E' →L[ℝ] E × ℝ) = G y :=
    (hGc.preimage_mem_nhds ((ContinuousLinearEquiv.isOpen).mem_nhds ⟨e, hG₀.symm⟩))
  filter_upwards [hopen, eventually_inTangentCoordinates_eq (I := J) (J := I)
    (h.contMDiff x₀).continuousAt,
    (chartAt H' x₀).open_source.mem_nhds (mem_chart_source H' x₀),
    (h.contMDiff x₀).continuousAt.preimage_mem_nhds
      ((chartAt H (p x₀)).open_source.mem_nhds (mem_chart_source H (p x₀)))]
    with y ⟨e', he'⟩ hy hys hys'
  have hc : G y ((G y).inverse (0, 1)) = (0, 1) := by
    rw [← he', ContinuousLinearMap.inverse_equiv]; simp
  set w := (G y).inverse (0, 1)
  have hw : w ≠ 0 := fun h0 => by
    rw [h0, map_zero, Prod.ext_iff] at hc
    exact zero_ne_one hc.2
  refine ⟨hw, ?_⟩
  set v := tangentCoordChange J x₀ y y w
  have hv : v ≠ 0 := fun h0 => hw <| by
    rw [← tangentCoordChange_symm (I := J) (mem_chart_source H' y) hys w]
    show tangentCoordChange J y x₀ y v = 0
    simp [h0]
  have hD : D y w = 0 := congrArg Prod.fst hc
  have hv0 : differential J I p y v = 0 := by
    rw [show D y = _ from hy] at hD
    change tangentCoordChange I (p y) (p x₀) (p y) (differential J I p y v) = 0 at hD
    rw [← tangentCoordChange_symm (I := I) hys' (mem_chart_source H (p y))
      (differential J I p y v), hD, map_zero]
  obtain ⟨k, hk⟩ := h.exists_smul_eq (h.verticalVector_ne_zero y)
    (h.differential_verticalVector y) hv0
  exact ⟨k, fun h0 => hv (by rw [← hk, h0, zero_smul]), hk.symm⟩

end Skein

/-- The projection of an interval bundle is a submersion with one-dimensional fibres. -/
theorem IsIntervalBundleWithZeroSection.isLineFibred [FiniteDimensional ℝ E]
    [IsManifold I ∞ F] [IsManifold J ∞ M]
    {p : M → F} {s : F → M} (h : IsIntervalBundleWithZeroSection I J p s) :
    Skein.IsLineFibred I J p := by
  refine ⟨h.choose, fun x => ?_, fun x => h.finrank_eq (p x)⟩
  obtain ⟨hp, -, -, htriv⟩ := h
  obtain ⟨U, e, hx, he, -⟩ := htriv (p x)
  let V : TopologicalSpace.Opens M := ⟨p ⁻¹' U, U.isOpen.preimage hp.continuous⟩
  let x' : V := ⟨x, hx⟩
  have hcomp : (p ∘ Subtype.val : V → F) = Subtype.val ∘ Prod.fst ∘ e := by
    funext y
    exact (he y).symm
  have hfst : MDifferentiableAt (I.prod 𝓘(ℝ)) I (Prod.fst : U × openUnitInterval → U) (e x') :=
    mdifferentiableAt_fst
  have hei : MDifferentiableAt J (I.prod 𝓘(ℝ)) e x' := e.contMDiff.mdifferentiableAt (by simp)
  have hd : differential J I (p ∘ Subtype.val : V → F) x' =
      differential J I (Subtype.val ∘ Prod.fst ∘ e) x' := by rw [hcomp]
  rw [differential, differential, mfderiv_comp x' (hp.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
    mfderiv_comp x' ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hfst.comp x' hei), mfderiv_comp x' hfst hei, mfderiv_fst] at hd
  intro w
  obtain ⟨a, ha⟩ := (ManifoldOrientation.bijective_differential_val (I := I) U (e x').1).2 w
  obtain ⟨v, hv⟩ := (e.mfderivToContinuousLinearEquiv (by simp) x').surjective
    ((a, 0) : E × ℝ)
  refine ⟨mfderiv J J (Subtype.val : V → M) x' v, (DFunLike.congr_fun hd v).trans ?_⟩
  show differential I I (Subtype.val : U → F) (e x').1
    ((mfderiv J (I.prod 𝓘(ℝ)) e x' v : E × ℝ).1) = w
  rw [show (mfderiv J (I.prod 𝓘(ℝ)) e x' v : E × ℝ) = (a, 0) from hv, ha]

end Canon
