/-
Tests for maximal cut systems.
-/
import Canon.Surface.MaximalCutSystem
import Canon.Lemmas.Torus.MeridianMaximal
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.CutSystem

/-!
# Tests for `Surface.IsMaximalCutSystem`

* Example: a meridian of the torus is a maximal cut system.
* Non-examples: the empty family on the torus, and two parallel meridians.
* Link: the classes of the curves of the example form a `Surface.CutSystem` of the torus.
* Properties: the order of the curves does not matter; `g` different classes of such curves on a
  surface of genus `g` always form a `Surface.CutSystem`.
-/

namespace Surface

open scoped Manifold ContDiff
open Set Function

namespace MaximalCutSystemTest

/-- Example. A meridian of the torus is a maximal cut system. -/
theorem isMaximalCutSystem_meridian :
    IsMaximalCutSystem ((𝓡 1).prod (𝓡 1)) (fun (_ : Fin 1) (z : Circle) => (z, (1 : Circle))) := by
  refine ⟨fun _ => Torus.isSmoothEmbedding_prodMk_one,
    fun i j h => absurd (Subsingleton.elim i j) h, ?_, ?_⟩
  · simp only [iUnion_const, Torus.range_prodMk_one]
    exact Circle.isConnected_compl_univ_prod_singleton Circle 1
  · intro δ hδ hd
    simp only [iUnion_const, Torus.range_prodMk_one] at hd ⊢
    exact Torus.not_isConnected_compl_meridian_union hδ.isEmbedding.continuous
      hδ.isEmbedding.injective hd

/-- Link. The curve of the example gives a cut system of the torus in the sense of
`Surface.CutSystem`. -/
theorem exists_cutSystem_meridian :
    ∃ (s : CutSystem (Circle × Circle) 1)
      (hc : IsSimpleClosedCurve (range fun z : Circle => ((z, 1) : Circle × Circle))),
      CurveClass.mk _ hc ∈ s.curves := by
  have hc : IsSimpleClosedCurve (range fun z : Circle => ((z, 1) : Circle × Circle)) :=
    ⟨_, Torus.isSmoothEmbedding_prodMk_one.isEmbedding, rfl⟩
  refine ⟨⟨{CurveClass.mk _ hc}, isOfType_torus, ncard_singleton _,
    fun _ => range fun z : Circle => ((z, 1) : Circle × Circle), fun _ => hc,
    fun i j h => absurd (Subsingleton.elim i j) h, ?_, range_const.symm⟩, hc, rfl⟩
  simp only [iUnion_const, Torus.range_prodMk_one]
  exact Circle.isConnected_compl_univ_prod_singleton Circle 1

/-- Non-example. On the torus the empty family is not maximal. -/
theorem not_isMaximalCutSystem_empty :
    ¬ IsMaximalCutSystem ((𝓡 1).prod (𝓡 1)) (Fin.elim0 : Fin 0 → Circle → Circle × Circle) := by
  rintro ⟨-, -, -, h⟩
  refine h _ Torus.isSmoothEmbedding_prodMk_one (by simp) ?_
  simp only [iUnion_of_empty, empty_union, Torus.range_prodMk_one]
  exact Circle.isConnected_compl_univ_prod_singleton Circle 1

/-- Non-example. A curve listed twice is no cut system: the curves are disjoint. -/
theorem not_isMaximalCutSystem_twice :
    ¬ IsMaximalCutSystem ((𝓡 1).prod (𝓡 1))
      (fun (_ : Fin 2) (z : Circle) => (z, (1 : Circle))) := by
  rintro ⟨-, h, -⟩
  exact Set.disjoint_left.1 (h (show (0 : Fin 2) ≠ 1 by decide)) (mem_range_self (1 : Circle))
    (mem_range_self (1 : Circle))

/-- Non-example. Two parallel meridians separate the torus, so they are no cut system. -/
theorem not_isMaximalCutSystem_parallel :
    ¬ IsMaximalCutSystem ((𝓡 1).prod (𝓡 1))
      (fun (i : Fin 2) (z : Circle) => (z, if i = 0 then (1 : Circle) else -1)) := by
  rintro ⟨-, -, h, -⟩
  have hne : (-1 : Circle) ≠ 1 := fun e => by
    have := congrArg (Subtype.val : Circle → ℂ) e
    norm_num at this
  refine Torus.not_isConnected_compl_meridian_union (δ := fun z => (z, -1)) (by fun_prop)
    (fun _ _ e => congrArg Prod.fst e) ?_ ?_
  · rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨-, hz⟩
    exact hne hz
  · convert h using 2
    rw [← Torus.range_prodMk_one]
    ext x
    simp [Fin.exists_fin_two, eq_comm]

/-- Property. The order of the curves does not matter. -/
theorem isMaximalCutSystem_comp_equiv {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] {ι κ : Type*} (σ : κ ≃ ι) {γ : ι → Circle → S} :
    IsMaximalCutSystem J (γ ∘ σ) ↔ IsMaximalCutSystem J γ := by
  have hU : (⋃ i, range ((γ ∘ σ) i)) = ⋃ i, range (γ i) :=
    σ.surjective.iUnion_comp fun i => range (γ i)
  simp only [IsMaximalCutSystem, hU]
  refine and_congr ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩ (and_congr ?_ Iff.rfl)
  exact ⟨fun h i j hij => by simpa [onFun] using h (σ.symm.injective.ne hij),
    fun h i j hij => h (σ.injective.ne hij)⟩

/-- Link. A maximal cut system of `g` pairwise non-isotopic curves on a closed connected surface of
genus `g` represents a `Surface.CutSystem`, the classes of its curves. -/
theorem exists_cutSystem {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] {g : ℕ} (hS : IsOfType S g 0 0) {γ : Fin g → Circle → S}
    (h : IsMaximalCutSystem J γ) (hc : ∀ i, IsSimpleClosedCurve (range (γ i)))
    (hinj : Injective fun i => CurveClass.mk (range (γ i)) (hc i)) :
    ∃ s : CutSystem S g, s.curves = range fun i => CurveClass.mk (range (γ i)) (hc i) :=
  ⟨⟨_, hS, by simp [ncard_range_of_injective hinj], ⟨_, hc, h.2.1, h.2.2.1, rfl⟩⟩, rfl⟩

end MaximalCutSystemTest

end Surface
