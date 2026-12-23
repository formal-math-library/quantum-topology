import Canon.Published3.Manifold3.TorusCollar
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Lemmas.Manifold.FlatTorus
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic

/-!
# Tests for the collars of embedded tori
-/

namespace Published3

open Manifold
open scoped Manifold ContDiff

/-- Example.  The flat three-torus contains a horizontal torus with a collar of width `1/2` on each
side: the covering of the flat torus by `ℝ³`, with the first two unit vectors as periods. -/
theorem isTorusCollar_flatTorus :
    IsTorusCollar (𝓡 3) ![Pi.single 0 1, Pi.single 1 1] (1 / 2)
      fun x => FlatTorus.proj (WithLp.toLp 2 x) := by
  refine ⟨by norm_num, ⟨?_, ?_⟩, fun x => ?_, fun x y hx hy => ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · intro i
    fin_cases i <;> simp
  · exact IsLocalDiffeomorphAt.comp (𝓡 3) _
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toDiffeomorph.isLocalDiffeomorph x.1)
      (FlatTorus.isLocalDiffeomorph_proj ∞ _)
  · rw [FlatTorus.proj_eq_proj_iff]
    constructor
    · intro h
      obtain ⟨a, ha⟩ := h 0
      obtain ⟨b, hb⟩ := h 1
      obtain ⟨c, hc⟩ := h 2
      have hc0 : c = 0 := by
        simp only at hc
        have h1 : |(c : ℝ)| < 1 := by
          rw [← hc]
          rw [abs_lt] at hx hy ⊢
          constructor <;> linarith
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      refine ⟨![a, b], ?_⟩
      ext i
      fin_cases i
      · simp at ha ⊢
        linarith
      · simp at hb ⊢
        linarith
      · simp [hc0] at hc ⊢
        linarith
    · rintro ⟨m, rfl⟩ i
      fin_cases i
      · exact ⟨m 0, by simp⟩
      · exact ⟨m 1, by simp⟩
      · exact ⟨0, by simp⟩

/-- Property.  The height is well defined on a collar: the periods are horizontal, so two points of
the slab with the same image have the same height. -/
theorem IsTorusCollar.apply_two_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {P : Fin 2 → Fin 3 → ℝ} {r : ℝ} {f : (Fin 3 → ℝ) → M}
    (h : IsTorusCollar I P r f) {x y : Fin 3 → ℝ} (hx : |x 2| < r) (hy : |y 2| < r)
    (hxy : f x = f y) : y 2 = x 2 := by
  obtain ⟨m, rfl⟩ := (h.2.2.2 x y hx hy).1 hxy
  simp [h.2.1.2]

/-- Property.  Only the values on the slab matter: a map that agrees there with a collar is a
collar, whatever it does outside. -/
theorem IsTorusCollar.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {P : Fin 2 → Fin 3 → ℝ} {r : ℝ} {f g : (Fin 3 → ℝ) → M}
    (h : IsTorusCollar I P r f) (hg : ∀ x, |x 2| < r → g x = f x) : IsTorusCollar I P r g := by
  refine ⟨h.1, h.2.1, fun x => (h.2.2.1 x).congr_of_eventuallyEq ?_, fun x y hx hy => ?_⟩
  · filter_upwards [(isOpen_lt (continuous_apply 2).abs continuous_const).mem_nhds x.2] with y hy
    exact hg y hy
  · rw [hg x hx, hg y hy]
    exact h.2.2.2 x y hx hy

open Set Topology in
/-- Property.  A collar `f` induces an open embedding of the product of the torus and an interval:
the point with the coordinates `a`, `b` modulo `1` along the periods and with the height `c` goes to
`f (a P₀ + b P₁ + c e₂)`. -/
theorem IsTorusCollar.exists_isOpenEmbedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {P : Fin 2 → Fin 3 → ℝ} {r : ℝ} {f : (Fin 3 → ℝ) → M}
    (h : IsTorusCollar I P r f) :
    ∃ F : (UnitAddCircle × UnitAddCircle) × Ioo (-r) r → M, IsOpenEmbedding F ∧
      ∀ (a b : ℝ) (c : Ioo (-r) r),
        F ((a, b), c) = f (a • P 0 + b • P 1 + (c : ℝ) • Pi.single 2 1) := by
  obtain ⟨hr, ⟨hP, hP2⟩, hf, hxy⟩ := h
  let L : (ℝ × ℝ) × Ioo (-r) r → Fin 3 → ℝ := fun p =>
    p.1.1 • P 0 + p.1.2 • P 1 + (p.2 : ℝ) • Pi.single 2 1
  have hL2 (p) : L p 2 = p.2 := by simp [L, hP2]
  have hLr (p) : |L p 2| < r := by rw [hL2, abs_lt]; exact p.2.2
  let q : (ℝ × ℝ) × Ioo (-r) r → (UnitAddCircle × UnitAddCircle) × Ioo (-r) r :=
    Prod.map (Prod.map (↑) (↑)) id
  have hq : IsOpenQuotientMap q :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
      QuotientAddGroup.isOpenQuotientMap_mk).prodMap .id
  have key (p p') : q p = q p' ↔ f (L p) = f (L p') := by
    rw [hxy _ _ (hLr p) (hLr p')]
    obtain ⟨⟨a, b⟩, c⟩ := p
    obtain ⟨⟨a', b'⟩, c'⟩ := p'
    simp only [q, Prod.map_apply, Prod.mk.injEq, id_eq, QuotientAddGroup.eq,
      AddSubgroup.mem_zmultiples_iff, zsmul_one]
    constructor
    · rintro ⟨⟨⟨m, hm⟩, n, hn⟩, rfl⟩
      refine ⟨![m, n], funext fun j => ?_⟩
      simp only [L, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul,
        Pi.mul_apply, Pi.intCast_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -(P 0 j) * hm - (P 1 j) * hn
    · rintro ⟨m, hm⟩
      have hc : (c' : ℝ) = c := by
        have h2 := congrFun hm 2
        simpa [hL2, hP2] using h2
      have h0 : (-a + a' - m 0) • P 0 + (-b + b' - m 1) • P 1 = 0 := by
        funext j
        have h1 := congrFun hm j
        simp only [L, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul,
          Pi.mul_apply, Pi.intCast_apply, hc] at h1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination h1
      have hi := LinearIndependent.pair_iff.1
        ((show P = ![P 0, P 1] by ext i j; fin_cases i <;> rfl) ▸ hP) _ _ h0
      exact ⟨⟨⟨m 0, by linarith [hi.1]⟩, m 1, by linarith [hi.2]⟩, Subtype.ext hc.symm⟩
  have hLo : IsOpenMap L := by
    let A : (ℝ × ℝ) × ℝ →ₗ[ℝ] Fin 3 → ℝ := ((LinearMap.toSpanSingleton ℝ _ (P 0)).coprod
      (LinearMap.toSpanSingleton ℝ _ (P 1))).coprod (LinearMap.toSpanSingleton ℝ _ (Pi.single 2 1))
    have hA : Function.Injective A := by
      refine (injective_iff_map_eq_zero A).2 fun p hp => ?_
      have h2 : p.2 = 0 := by simpa [A, hP2] using congrFun hp 2
      have h0 : p.1.1 • P 0 + p.1.2 • P 1 = 0 := by simpa [A, h2] using hp
      have hi := LinearIndependent.pair_iff.1
        ((show P = ![P 0, P 1] by ext i j; fin_cases i <;> rfl) ▸ hP) _ _ h0
      exact Prod.ext (Prod.ext hi.1 hi.2) h2
    have hA' := (LinearEquiv.ofInjectiveOfFinrankEq A hA
      (by simp)).toContinuousLinearEquiv.toHomeomorph.isOpenMap
    exact hA'.comp (IsOpenMap.id.prodMap isOpen_Ioo.isOpenMap_subtype_val)
  have hfL (p) : IsLocalDiffeomorphAt 𝓘(ℝ, Fin 3 → ℝ) I ∞ f (L p) := hf ⟨L p, hLr p⟩
  have hfo : IsOpenMap (f ∘ L) := isOpenMap_iff_nhds_le.2 fun p => by
    rw [← Filter.map_map]
    exact (hf.isLocalHomeomorphOn.map_nhds_eq (hLr p)).ge.trans (Filter.map_mono (hLo.nhds_le p))
  have hfc : Continuous (f ∘ L) := continuous_iff_continuousAt.2 fun p =>
    (hfL p).contMDiffAt.continuousAt.comp (by fun_prop)
  refine ⟨fun y => f (L (Function.surjInv hq.surjective y)), ?_, fun a b c => ?_⟩
  · have e : (fun y => f (L (Function.surjInv hq.surjective y))) ∘ q = f ∘ L := funext fun p =>
      (key _ _).1 (Function.surjInv_eq hq.surjective (q p))
    refine .of_continuous_injective_isOpenMap (hq.isQuotientMap.continuous_iff.2 (e ▸ hfc)) ?_ ?_
    · intro y y' hy
      have h1 := (key _ _).2 hy
      rwa [Function.surjInv_eq hq.surjective, Function.surjInv_eq hq.surjective] at h1
    · exact hq.isOpenMap_iff.2 (e ▸ hfo)
  · exact (key _ ((a, b), c)).1 (Function.surjInv_eq hq.surjective _)

/-- Non-example.  The collar of the flat three-torus cannot be wider: with the width `1` two points
of different height have the same image. -/
theorem not_isTorusCollar_flatTorus_one :
    ¬ IsTorusCollar (𝓡 3) ![Pi.single 0 1, Pi.single 1 1] 1
      fun x => FlatTorus.proj (WithLp.toLp 2 x) := by
  intro h
  have h1 := h.apply_two_eq (x := Pi.single 2 (-1 / 2)) (y := Pi.single 2 (1 / 2))
    (by norm_num [abs_of_neg]) (by norm_num [abs_of_pos])
    (FlatTorus.proj_eq_proj_iff.2 fun i => ⟨if i = 2 then 1 else 0, by
      fin_cases i <;> (simp; try norm_num)⟩)
  norm_num at h1

/-- Non-example.  The identity of space is not the collar of a torus: it has no periods. -/
theorem not_isTorusCollar_id (P : Fin 2 → Fin 3 → ℝ) (r : ℝ) :
    ¬ IsTorusCollar 𝓘(ℝ, Fin 3 → ℝ) P r (id : (Fin 3 → ℝ) → Fin 3 → ℝ) := by
  rintro ⟨hr, ⟨hP, hP2⟩, -, h⟩
  have h1 := (h 0 (P 0) (by simpa) (by simpa [hP2])).2 ⟨Pi.single 0 1, by simp⟩
  exact hP.ne_zero 0 h1.symm

/-- Non-example.  A map that flattens the collar along the torus, by the cube of the height, is not
a local diffeomorphism there. -/
theorem not_isTorusCollar_cube (P : Fin 2 → Fin 3 → ℝ) (r : ℝ) :
    ¬ IsTorusCollar (𝓡 3) P r
      fun x => FlatTorus.proj (WithLp.toLp 2 ![x 0, x 1, x 2 ^ 3]) := by
  rintro ⟨hr, -, h, -⟩
  let g : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun x => WithLp.toLp 2 ![x 0, x 1, x 2 ^ 3]
  have hg : DifferentiableAt ℝ g 0 := by
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiableAt).comp _
      (differentiableAt_pi.2 fun i => ?_)
    fin_cases i
    · exact differentiableAt_apply 0 _
    · exact differentiableAt_apply 1 _
    · exact (differentiableAt_apply 2 _).pow 3
  have hg0 : fderiv ℝ g 0 (Pi.single 2 1) = 0 := by
    rw [← hg.lineDeriv_eq_fderiv, lineDeriv]
    have h1 : (fun t : ℝ => g (0 + t • Pi.single 2 1)) = fun t => t ^ 3 • g (Pi.single 2 1) := by
      funext t
      ext i
      fin_cases i <;> simp [g]
    rw [h1]
    simpa using ((hasDerivAt_pow 3 (0 : ℝ)).smul_const (g (Pi.single 2 1))).deriv
  have h2 := (h ⟨0, by simpa⟩ : IsLocalDiffeomorphAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞
    (FlatTorus.proj ∘ g) 0)
  have h3 : mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (FlatTorus.proj ∘ g) 0 (Pi.single 2 1) = 0 := by
    rw [mfderiv_comp 0 ((FlatTorus.contMDiff_proj 1).mdifferentiable one_ne_zero _)
      hg.mdifferentiableAt, mfderiv_eq_fderiv]
    exact (congrArg (mfderiv (𝓡 3) (𝓡 3) FlatTorus.proj (g 0)) hg0).trans (map_zero _)
  have h4 := (h2.mfderivToContinuousLinearEquiv (by simp)).injective (h3.trans (map_zero _).symm)
  have h5 : (Pi.single 2 1 : Fin 3 → ℝ) 2 = 0 := congrFun h4 2
  simp at h5

end Published3
