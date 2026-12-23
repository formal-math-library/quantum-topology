import Canon.Skein.PoissonLie.Dressing
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions


namespace FactorizableDouble

section InverseFunction

open scoped Manifold ContDiff Topology
open Set

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {HF : Type*} [TopologicalSpace HF] {J : ModelWithCorners 𝕜 F HF}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HF N] [IsManifold J n N]

theorem isLocalDiffeomorphAt_of_mfderiv_eq (hn : 1 ≤ n) {f : M → N} (hf : ContMDiff I J n f)
    {x : M} (e : E ≃L[𝕜] F) (he : mfderiv I J f x = (e : E →L[𝕜] F)) :
    IsLocalDiffeomorphAt I J n f x := by
  have hn0 : n ≠ 0 := (lt_of_lt_of_le zero_lt_one hn).ne'
  set φ := extChartAt I x with hφ
  set ψ := extChartAt J (f x) with hψ
  set g : E → F := ψ ∘ f ∘ φ.symm with hg
  set O : Set E := φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source) with hOdef
  have hO : IsOpen O := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) ((isOpen_extChartAt_source (f x)).preimage hf.continuous)
  have ha : φ x ∈ O := by
    refine ⟨mem_extChartAt_target x, ?_⟩
    show f (φ.symm (φ x)) ∈ ψ.source
    rw [extChartAt_to_inv x]
    exact mem_extChartAt_source (f x)
  have hgO : ContDiffOn 𝕜 n g O := (contMDiff_iff.1 hf).2 x (f x)
  have hgd : ∀ z ∈ O, ContDiffAt 𝕜 n g z := fun z hz => hgO.contDiffAt (hO.mem_nhds hz)
  have hfd : HasFDerivAt g (e : E →L[𝕜] F) (φ x) := by
    have hmd : MDifferentiableAt I J f x := hf.contMDiffAt.mdifferentiableAt hn0
    have hm := hmd.mfderiv
    rw [I.range_eq_univ, fderivWithin_univ] at hm
    have hdiff : DifferentiableAt 𝕜 g (φ x) := (hgd _ ha).differentiableAt hn0
    rw [← he, hm]
    exact hdiff.hasFDerivAt
  let L := (hgd _ ha).toOpenPartialHomeomorph g hfd hn0
  set U : Set E := O ∩ fderiv 𝕜 g ⁻¹' range ((↑) : (E ≃L[𝕜] F) → E →L[𝕜] F) with hUdef
  have hU : IsOpen U := (hgO.continuousOn_fderiv_of_isOpen hO hn).isOpen_inter_preimage hO
    ContinuousLinearEquiv.isOpen
  have haU : φ x ∈ U := ⟨ha, e, hfd.fderiv.symm⟩
  let L' := L.restrOpen U hU
  have hxs : φ x ∈ L'.source :=
    ⟨(hgd _ ha).mem_toOpenPartialHomeomorph_source hfd hn0, haU⟩
  have hsymm : ContDiffOn 𝕜 n L'.symm L'.target := by
    intro y hy
    have hy' : L'.symm y ∈ L'.source := L'.map_target hy
    obtain ⟨e', he'⟩ := hy'.2.2
    have hcd : ContDiffAt 𝕜 n g (L'.symm y) := hgd _ hy'.2.1
    have hder : HasFDerivAt g (e' : E →L[𝕜] F) (L'.symm y) := by
      rw [he']
      exact (hcd.differentiableAt hn0).hasFDerivAt
    exact (L'.contDiffAt_symm hy hder hcd).contDiffWithinAt
  have hS : ∀ y ∈ φ.source ∩ φ ⁻¹' L'.source, f y ∈ ψ.source ∧ ψ (f y) = g (φ y) := by
    intro y hy
    have hyO : φ y ∈ O := hy.2.2.1
    have hyy : φ.symm (φ y) = y := φ.left_inv hy.1
    refine ⟨?_, ?_⟩
    · have h2 : f (φ.symm (φ y)) ∈ ψ.source := hyO.2
      rwa [hyy] at h2
    · show ψ (f y) = ψ (f (φ.symm (φ y)))
      rw [hyy]
  let P : PartialDiffeomorph I J M N n :=
    { toFun := f
      invFun := φ.symm ∘ L'.symm ∘ ψ
      source := φ.source ∩ φ ⁻¹' L'.source
      target := ψ.source ∩ ψ ⁻¹' L'.target
      map_source' := fun y hy => by
        refine ⟨(hS y hy).1, ?_⟩
        show ψ (f y) ∈ L'.target
        rw [(hS y hy).2]
        exact L'.map_source hy.2
      map_target' := fun w hw => by
        have hz : L'.symm (ψ w) ∈ L'.source := L'.map_target hw.2
        have hzφ : L'.symm (ψ w) ∈ φ.target := hz.2.1.1
        refine ⟨φ.map_target hzφ, ?_⟩
        show φ (φ.symm (L'.symm (ψ w))) ∈ L'.source
        rw [φ.right_inv hzφ]
        exact hz
      left_inv' := fun y hy => by
        show φ.symm (L'.symm (ψ (f y))) = y
        rw [(hS y hy).2, show g (φ y) = L' (φ y) from rfl, L'.left_inv hy.2, φ.left_inv hy.1]
      right_inv' := fun w hw => by
        have hz : L'.symm (ψ w) ∈ L'.source := L'.map_target hw.2
        have hzO : L'.symm (ψ w) ∈ O := hz.2.1
        have h1 : L' (L'.symm (ψ w)) = ψ w := L'.right_inv hw.2
        show f (φ.symm (L'.symm (ψ w))) = w
        exact ψ.injOn hzO.2 hw.1 h1
      open_source := isOpen_extChartAt_preimage' x L'.open_source
      open_target := isOpen_extChartAt_preimage' (f x) L'.open_target
      contMDiffOn_toFun := hf.contMDiffOn
      contMDiffOn_invFun := by
        refine (contMDiffOn_extChartAt_symm x).comp
          ((contMDiffOn_iff_contDiffOn.2 hsymm).comp
            ((contMDiffOn_extChartAt (x := f x)).mono ?_) ?_) ?_
        · intro w hw
          have := hw.1
          rwa [extChartAt_source] at this
        · intro w hw
          exact hw.2
        · intro w hw
          exact (L'.map_target hw.2).2.1.1 }
  exact ⟨P, ⟨mem_extChartAt_source x, hxs⟩, fun y _ => rfl⟩

end InverseFunction

end FactorizableDouble

namespace Subgroup

open Function

section Algebra

variable {D : Type*} [Group D] {A B : Type*} [Group A] [Group B]

theorem bijective_mul_iff_isComplement'_range (a : A →* D) (b : B →* D) (ha : Injective a)
    (hb : Injective b) :
    Bijective (fun p : A × B => a p.1 * b p.2) ↔ a.range.IsComplement' b.range := by
  rw [IsComplement', isComplement_iff_bijective]
  let e : A × B ≃ Prod ↥(a.range : Set D) ↥(b.range : Set D) :=
    (MonoidHom.ofInjective ha).toEquiv.prodCongr (MonoidHom.ofInjective hb).toEquiv
  rw [← e.bijective_comp]
  rfl

theorem isFactorizable_range_iff_bijective (i : A →* D) (j : B →* D) (hi : Injective i)
    (hj : Injective j) :
    i.range.IsExactFactorization j.range ↔
      Bijective (fun p : A × B => i p.1 * j p.2) ∧ Bijective (fun p : B × A => j p.1 * i p.2) := by
  rw [bijective_mul_iff_isComplement'_range i j hi hj,
    bijective_mul_iff_isComplement'_range j i hj hi]
  rfl

end Algebra

section Smooth

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I n G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'}
  {Gs : Type*} [Group Gs] [TopologicalSpace Gs] [ChartedSpace H' Gs] [LieGroup I' n Gs]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {HD : Type*} [TopologicalSpace HD]
  {J : ModelWithCorners 𝕜 F HD}
  {D : Type*} [Group D] [TopologicalSpace D] [ChartedSpace HD D] [LieGroup J n D]

theorem exists_diffeomorph_of_isLocalDiffeomorph_of_bijective
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace HD N] {f : M → N} (hf : IsLocalDiffeomorph I J n f) (hb : Bijective f) :
    ∃ Φ : Diffeomorph I J M N n, ⇑Φ = f := by
  let e : M ≃ N := Equiv.ofBijective f hb
  refine ⟨{ toEquiv := e, contMDiff_toFun := hf.contMDiff, contMDiff_invFun := ?_ }, rfl⟩
  intro y
  have hx : f (e.symm y) = y := Equiv.ofBijective_apply_symm_apply f hb y
  have hl := (hf (e.symm y)).localInverse_contMDiffAt
  have heq : (e.symm : N → M) =ᶠ[nhds (f (e.symm y))] (hf (e.symm y)).localInverse := by
    filter_upwards [(hf (e.symm y)).localInverse_eventuallyEq_right] with z hz
    apply hb.1
    rw [Equiv.ofBijective_apply_symm_apply f hb z]
    exact hz.symm
  rw [hx] at hl heq
  exact hl.congr_of_eventuallyEq heq

theorem isLocalDiffeomorph_mul_of_isLocalDiffeomorphAt_one (i : G →* D) (j : Gs →* D)
    (h₁ : IsLocalDiffeomorphAt (I.prod I') J n (fun p : G × Gs => i p.1 * j p.2) (1, 1)) :
    IsLocalDiffeomorph (I.prod I') J n (fun p : G × Gs => i p.1 * j p.2) := by
  rintro ⟨g, h⟩
  let T : Diffeomorph (I.prod I') (I.prod I') (G × Gs) (G × Gs) n :=
    { toEquiv := (Equiv.mulLeft g).prodCongr (Equiv.mulRight h)
      contMDiff_toFun := (contMDiff_mul_left.comp contMDiff_fst).prodMk
        (contMDiff_mul_right.comp contMDiff_snd)
      contMDiff_invFun := (contMDiff_mul_left.comp contMDiff_fst).prodMk
        (contMDiff_mul_right.comp contMDiff_snd) }
  let L : Diffeomorph J J D D n :=
    { toEquiv := (Equiv.mulLeft (i g)).trans (Equiv.mulRight (j h))
      contMDiff_toFun := contMDiff_mul_right.comp contMDiff_mul_left
      contMDiff_invFun := contMDiff_mul_left.comp contMDiff_mul_right }
  have hfun : (fun p : G × Gs => i p.1 * j p.2) =
      L ∘ (fun p : G × Gs => i p.1 * j p.2) ∘ T.symm := by
    funext ⟨a, b⟩
    show i a * j b = i g * (i (g⁻¹ * a) * j (b * h⁻¹)) * j h
    simp [mul_assoc]
  have hp : T.symm (g, h) = (1, 1) := by
    show (g⁻¹ * g, h * h⁻¹) = (1, 1)
    simp
  have h1 : IsLocalDiffeomorphAt (I.prod I') J n (fun p : G × Gs => i p.1 * j p.2)
      (T.symm (g, h)) := by rw [hp]; exact h₁
  rw [hfun]
  exact ((T.symm.isLocalDiffeomorph (g, h)).comp _ _ h1).comp _ _ (L.isLocalDiffeomorph _)

theorem isLocalDiffeomorphAt_mul_swap_one (i : G →* D) (j : Gs →* D)
    (h₁ : IsLocalDiffeomorphAt (I.prod I') J n (fun p : G × Gs => i p.1 * j p.2) (1, 1)) :
    IsLocalDiffeomorphAt (I'.prod I) J n (fun p : Gs × G => j p.1 * i p.2) (1, 1) := by
  let S : Diffeomorph (I'.prod I) (I.prod I') (Gs × G) (G × Gs) n :=
    { toEquiv := (Equiv.prodComm Gs G).trans ((Equiv.inv G).prodCongr (Equiv.inv Gs))
      contMDiff_toFun := ((contMDiff_inv I n).comp contMDiff_snd).prodMk
        ((contMDiff_inv I' n).comp contMDiff_fst)
      contMDiff_invFun := ((contMDiff_inv I' n).comp contMDiff_snd).prodMk
        ((contMDiff_inv I n).comp contMDiff_fst) }
  let V : Diffeomorph J J D D n :=
    { toEquiv := Equiv.inv D
      contMDiff_toFun := contMDiff_inv J n
      contMDiff_invFun := contMDiff_inv J n }
  have hfun : (fun p : Gs × G => j p.1 * i p.2) =
      V ∘ (fun p : G × Gs => i p.1 * j p.2) ∘ S := by
    funext ⟨b, a⟩
    show j b * i a = (i a⁻¹ * j b⁻¹)⁻¹
    simp
  have hp : S (1, 1) = (1, 1) := by
    show ((1 : G)⁻¹, (1 : Gs)⁻¹) = (1, 1)
    simp
  have h1 : IsLocalDiffeomorphAt (I.prod I') J n (fun p : G × Gs => i p.1 * j p.2)
      (S (1, 1)) := by rw [hp]; exact h₁
  rw [hfun]
  exact ((S.isLocalDiffeomorph (1, 1)).comp _ _ h1).comp _ _ (V.isLocalDiffeomorph _)

theorem isFactorizable_range_iff_exists_diffeomorph (i : G →* D) (j : Gs →* D)
    (hi : Injective i) (hj : Injective j)
    (h₁ : IsLocalDiffeomorphAt (I.prod I') J n (fun p : G × Gs => i p.1 * j p.2) (1, 1)) :
    i.range.IsExactFactorization j.range ↔
      (∃ Φ : Diffeomorph (I.prod I') J (G × Gs) D n, ⇑Φ = fun p : G × Gs => i p.1 * j p.2) ∧
      ∃ Φ : Diffeomorph (I'.prod I) J (Gs × G) D n, ⇑Φ = fun p : Gs × G => j p.1 * i p.2 := by
  rw [isFactorizable_range_iff_bijective i j hi hj]
  have l₁ := isLocalDiffeomorph_mul_of_isLocalDiffeomorphAt_one i j h₁
  have l₂ := isLocalDiffeomorph_mul_of_isLocalDiffeomorphAt_one j i
    (isLocalDiffeomorphAt_mul_swap_one i j h₁)
  constructor
  · rintro ⟨b₁, b₂⟩
    exact ⟨exists_diffeomorph_of_isLocalDiffeomorph_of_bijective l₁ b₁,
      exists_diffeomorph_of_isLocalDiffeomorph_of_bijective l₂ b₂⟩
  · rintro ⟨⟨Φ₁, hΦ₁⟩, ⟨Φ₂, hΦ₂⟩⟩
    exact ⟨hΦ₁ ▸ Φ₁.toEquiv.bijective, hΦ₂ ▸ Φ₂.toEquiv.bijective⟩

omit [LieGroup I n G] [LieGroup I' n Gs] in
theorem mfderiv_mul_one (hn : n ≠ 0) (i : G →* D) (j : Gs →* D)
    (hi : ContMDiff I J n i) (hj : ContMDiff I' J n j) :
    mfderiv (I.prod I') J (fun p : G × Gs => i p.1 * j p.2) (1, 1) =
      (mfderiv I J i 1).coprod (mfderiv I' J j 1) := by
  have hΨ : MDifferentiableAt (I.prod I') J (fun p : G × Gs => i p.1 * j p.2) (1, 1) :=
    ((hi.comp contMDiff_fst).mul (hj.comp contMDiff_snd)).mdifferentiableAt hn
  have h1 : (fun z : G => i z * j 1) = ⇑i := by
    funext z
    simp
  have h2 : (fun z : Gs => i 1 * j z) = ⇑j := by
    funext z
    simp
  rw [mfderiv_prod_eq_add_comp hΨ]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h1, h2]
  rfl

end Smooth

section LieAlgebra

open scoped Manifold ContDiff

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I n G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [I'.Boundaryless]
  {Gs : Type*} [Group Gs] [TopologicalSpace Gs] [ChartedSpace H' Gs] [LieGroup I' n Gs]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {HD : Type*} [TopologicalSpace HD] {J : ModelWithCorners 𝕜 F HD}
  {D : Type*} [Group D] [TopologicalSpace D] [ChartedSpace HD D] [LieGroup J n D]

theorem isFactorizable_range_iff_exists_diffeomorph_of_lieAlgebra (hn : 1 ≤ n)
    (i : G →* D) (j : Gs →* D) (hi_inj : Injective i) (hj_inj : Injective j)
    (hi : ContMDiff I J n i) (hj : ContMDiff I' J n j)
    (hlie : Bijective ((mfderiv I J i 1).coprod (mfderiv I' J j 1))) :
    i.range.IsExactFactorization j.range ↔
      (∃ Φ : Diffeomorph (I.prod I') J (G × Gs) D n, ⇑Φ = fun p : G × Gs => i p.1 * j p.2) ∧
      ∃ Φ : Diffeomorph (I'.prod I) J (Gs × G) D n, ⇑Φ = fun p : Gs × G => j p.1 * i p.2 := by
  have hn0 : n ≠ 0 := (lt_of_lt_of_le zero_lt_one hn).ne'
  apply isFactorizable_range_iff_exists_diffeomorph i j hi_inj hj_inj
  let d : E × E' →L[𝕜] F := mfderiv (I.prod I') J (fun p : G × Gs => i p.1 * j p.2) (1, 1)
  have hdb : Bijective d := by
    show Bijective (mfderiv (I.prod I') J (fun p : G × Gs => i p.1 * j p.2) (1, 1))
    rw [mfderiv_mul_one hn0 i j hi hj]
    exact hlie
  refine FactorizableDouble.isLocalDiffeomorphAt_of_mfderiv_eq hn
    ((hi.comp contMDiff_fst).mul (hj.comp contMDiff_snd))
    (ContinuousLinearEquiv.ofBijective d ?_ ?_) ?_
  · exact LinearMap.ker_eq_bot.2 hdb.1
  · exact LinearMap.range_eq_top.2 hdb.2
  · exact (ContinuousLinearEquiv.coe_ofBijective d _ _).symm

theorem isFactorizable_range_iff_exists_diffeomorph_fst_of_lieAlgebra (hn : 1 ≤ n)
    (i : G →* D) (j : Gs →* D) (hi_inj : Injective i) (hj_inj : Injective j)
    (hi : ContMDiff I J n i) (hj : ContMDiff I' J n j)
    (hlie : Bijective ((mfderiv I J i 1).coprod (mfderiv I' J j 1))) :
    i.range.IsExactFactorization j.range ↔
      ∃ Φ : Diffeomorph (I.prod I') J (G × Gs) D n, ⇑Φ = fun p : G × Gs => i p.1 * j p.2 := by
  have key := isFactorizable_range_iff_exists_diffeomorph_of_lieAlgebra hn i j hi_inj hj_inj hi
    hj hlie
  refine ⟨fun h => (key.1 h).1, fun h => ?_⟩
  obtain ⟨Φ, hΦ⟩ := h
  have hc := (bijective_mul_iff_isComplement'_range i j hi_inj hj_inj).1
    (hΦ ▸ Φ.toEquiv.bijective)
  exact ⟨hc, hc.symm⟩

end LieAlgebra

end Subgroup
