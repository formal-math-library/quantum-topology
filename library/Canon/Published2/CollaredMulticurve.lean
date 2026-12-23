/-
The multicurve of finitely many disjoint annular bands, with its collar.
-/
import Canon.Published2.DehnTwist.Band
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Multicurves with a collar

The cores of finitely many disjoint annular bands in a surface are disjoint simple closed curves.
Together they are a two-sided multicurve: the open bands are a collar of it on both sides.

## Main definitions

* `Published2.CollaredMulticurve.curves`: the cores of the bands, as one map of circles.
* `Published2.CollaredMulticurve.bicollar`: the collar that the bands make.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Published2.CollaredMulticurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}

/-- The *multicurve* of the annular bands `b 0, …, b (n - 1)` in a surface: the `n` core curves of
the bands, as one map of `n` circles to the surface.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Definition 6.3.19
Convention: any bands are allowed; the curves are a multicurve when the bands are disjoint. -/
def curves (b : Fin n → DehnTwist.AnnularBand I S) : C(Fin n × Circle, S) where
  toFun p := (b p.1).core p.2
  continuous_toFun := continuous_prod_of_discrete_left.2 fun i =>
    (b i).contMDiff.continuous.comp (by fun_prop)

/-- An annular band maps the open annulus to an open subset of the surface. -/
theorem isOpenMap_band (b : DehnTwist.AnnularBand I S) :
    IsOpenMap fun p : Circle × ℝ => b (p.1, unitInterval.sigmoid p.2) := by
  have : FiniteDimensional ℝ E := by
    let p₀ : Circle × Icc (0 : ℝ) 1 := (1, ⊥)
    let A : TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p₀ →ₗ[ℝ] TangentSpace I (b p₀) :=
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I b p₀).toLinearMap
    have hA : FiniteDimensional ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p₀) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
    exact (LinearEquiv.ofBijective A (b.bijective_mfderiv p₀)).finiteDimensional
  have hσ : IsOpenEmbedding unitInterval.sigmoid :=
    ⟨isEmbedding_sigmoid, by rw [unitInterval.range_sigmoid]; exact isOpen_Ioo⟩
  refine isOpenMap_iff_nhds_le.2 fun p => ?_
  have hp : IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡∂ 1)) I ∞ b (p.1, unitInterval.sigmoid p.2) :=
    Surface.AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint b.contMDiff
      (Surface.AnnulusExtension.isInteriorPoint_annulus (Real.sigmoid_pos _)
        (Real.sigmoid_lt_one _)) (b.bijective_mfderiv _)
  have h₁ := (IsLocalDiffeomorphOn.isLocalHomeomorphOn (s := {(p.1, unitInterval.sigmoid p.2)})
    fun x => by obtain ⟨x, rfl⟩ := x; exact hp).map_nhds_eq rfl
  have h₂ := (IsOpenEmbedding.id.prodMap hσ).map_nhds_eq p
  rw [← h₁]
  exact (congrArg (Filter.map b) h₂).ge

/-- Disjoint annular bands make an open embedding of the disjoint union of open annuli. -/
theorem isOpenEmbedding_bands (b : Fin n → DehnTwist.AnnularBand I S)
    (hb : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) :
    IsOpenEmbedding fun p : (Fin n × Circle) × ℝ => b p.1.1 (p.1.2, unitInterval.sigmoid p.2) := by
  let f : Fin n × (Circle × ℝ) → S := fun q => b q.1 (q.2.1, unitInterval.sigmoid q.2.2)
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap (continuous_prod_of_discrete_left.2 fun i => ?_) ?_ ?_
    · have := unitInterval.continuous_sigmoid
      exact (b i).contMDiff.continuous.comp (by fun_prop)
    · rintro ⟨i, z, t⟩ ⟨j, w, s⟩ h
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hb hij) (mem_range_self _) ⟨_, h.symm⟩
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((b i).isEmbedding.injective h)
      exact Prod.ext rfl (Prod.ext h₁ (unitInterval.sigmoid_injective h₂))
    · refine isOpenMap_iff_nhds_le.2 fun q => ?_
      rw [← Prod.mk.eta (p := q), nhds_prod_eq, nhds_discrete (Fin n), Filter.pure_prod, Filter.map_map]
      exact (isOpenMap_band (b q.1)).nhds_le q.2
  exact hf.comp (Homeomorph.prodAssoc (Fin n) Circle ℝ).isOpenEmbedding

/-- The *collar* of the multicurve of `n` disjoint annular bands: the curve `b i (z, 1/2)` is pushed
off itself across the open band, to the curves `b i (z, s)` with `0 < s < 1`.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Definition 6.3.19
Convention: the height `s` runs through the open unit interval as the logistic function of the real collar parameter. -/
def bicollar (b : Fin n → DehnTwist.AnnularBand I S)
    (hb : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) : (curves b).Bicollar where
  toFun :=
    ⟨fun p => b p.1.1 (p.1.2, unitInterval.sigmoid p.2), (isOpenEmbedding_bands b hb).continuous⟩
  isOpenEmbedding := isOpenEmbedding_bands b hb
  zero p := congrArg (fun s => b p.1 (p.2, s)) (Subtype.ext (Real.sigmoid_zero.trans (one_div 2).symm))

end Published2.CollaredMulticurve
