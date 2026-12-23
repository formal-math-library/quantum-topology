/-
Tests for dual tori.
-/
import Canon.Lemmas.FundamentalGroup.NullhomotopicMap
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Links3.FourManifold.TorusTube
import Canon.Lemmas.Links3.FourManifold.WhitneySheets
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Published3.FourManifold.DualTorus

/-!
# Tests for `Published3.IsDualTori`

The examples lie in `ℂ²`, except where another manifold is named.

* Two discs, the sheets, cross in two points.  A Whitney disc is attached to them, and each sheet
  has a dual sphere.  The Clifford torus around one of the two points is a dual torus of the Whitney
  disc.
* It is no dual torus off one of the axes: one of its standard circles links the axis.
* It is no dual torus off a disc that it meets, nor of a disc that it misses.
* Two tori that both meet both discs, or that meet each other, are no dual tori.
* A torus with self-intersections is no dual torus.
* A dual torus can be pushed off itself, and the manifold has dimension `4`.  So a torus in a
  manifold of dimension `5` is no dual torus.
* Every closed curve on a dual torus is null-homotopic in the complement of the surfaces, so another
  parametrisation of the tori gives dual tori again.
-/

namespace Published3.DualTorusSanity

open scoped Manifold ContDiff
open DualTorusModel TopologicalFour Set

/-- Example: the Clifford torus around a double point of two sheets is dual to their Whitney disc.
The disc is attached to the sheets by `isAttachedTo_whitneyDisc`, and the sheets have dual spheres
by `exists_isGeometricDual_sheet`. -/
theorem isDualTori_clifford :
    IsDualTori ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) sheet (fun _ : Unit => whitneyDisc)
      fun _ => torus fun z => z :=
  ⟨fun _ => exists_framing_torus, fun i k h => absurd (Subsingleton.elim i k) h,
    fun _ => torus_notMem_sheets, fun _ => isGeometricDual_whitneyDisc,
    fun _ => nullhomotopic_of_sheets⟩

/-- Non-example: off one of the two axes the Clifford torus is not dual to the disc, because one of
its standard circles links this axis. -/
theorem not_isDualTori_axis (j : Fin 2) :
    ¬ IsDualTori ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun _ : Unit => axis j)
      (fun _ : Unit => whitneyDisc) fun _ => torus fun z => z := by
  have hT : Continuous (torus fun z => z) := by
    unfold torus
    fun_prop
  revert j
  refine Fin.forall_fin_two.2 ⟨fun h => ?_, fun h => ?_⟩
  · refine not_nullhomotopic_of_map ⟨fun z => ⟨torus (fun z => z) (1, z), h.notMem () _⟩,
      (hT.comp (by fun_prop)).subtype_mk _⟩ (fun p => p.1.2) (by fun_prop) (fun p hp => p.2 ?_)
      (fun _ => rfl) (h.nullhomotopic () _ (.inr fun _ => rfl))
    exact mem_iUnion.2 ⟨(), p.1.1, Prod.ext rfl hp.symm⟩
  · refine not_nullhomotopic_of_map ⟨fun z => ⟨torus (fun z => z) (z, 1), h.notMem () _⟩,
      (hT.comp (by fun_prop)).subtype_mk _⟩ (fun p => p.1.1) (by fun_prop) (fun p hp => p.2 ?_)
      (fun _ => rfl) (h.nullhomotopic () _ (.inl fun _ => rfl))
    exact mem_iUnion.2 ⟨(), p.1.2, Prod.ext hp.symm rfl⟩

/-- Non-example: the Clifford torus is not dual to the Whitney disc off a disc that it meets. -/
theorem not_isDualTori_crossed :
    ¬ IsDualTori ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun _ : Unit => realDisc 1)
      (fun _ : Unit => whitneyDisc) fun _ => torus fun z => z := fun h =>
  h.notMem () (1, 1) (mem_iUnion.2 ⟨(), .mk 0 (by simp), by simp [realDisc, torus]⟩)

/-- Non-example: the Clifford torus is not dual to the disc about `(5, 1)`, which it misses. -/
theorem not_isDualTori_missed :
    ¬ IsDualTori (𝓡∂ 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) sheet (fun _ : Unit => realDisc 5)
      fun _ => torus fun z => z := by
  intro h
  obtain ⟨⟨s, a, b⟩, hs, -⟩ := (h.isGeometricDual ()).existsUnique
  have h1 : ((5 + s.val.re / 2 : ℝ) : ℂ).re = (a : ℂ).re := congrArg (fun p : ℂ × ℂ => p.1.re) hs
  have h2 := neg_le_of_abs_le ((Complex.abs_re_le_norm s.val).trans s.norm_val_le)
  have h3 := (Complex.re_le_norm (a : ℂ)).trans a.norm_coe.le
  rw [Complex.ofReal_re] at h1
  linarith

/-- Non-example: two disjoint tori that both meet two copies of a disc are not dual to them. -/
theorem not_isDualTori_copies :
    ¬ IsDualTori (𝓡∂ 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun _ : Unit => realDisc 9)
      (fun _ : Fin 2 => realDisc 1) fun i => torus (circleAbout 0 (1 - i / 4)) := fun h =>
  (h.isGeometricDual 0).ne_of_ne 1 one_ne_zero (.mk 0 (by simp)) (1, 1)
    (by simp [realDisc, torus, circleAbout])

/-- Non-example: two tori that meet are no dual tori, though each is dual to its own disc. -/
theorem not_isDualTori_meeting :
    ¬ IsDualTori (𝓡∂ 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun _ : Unit => realDisc 9)
      (fun i : Fin 2 => realDisc (1 + 6 / 5 * i)) fun i => torus (circleAbout (6 / 5 * i) 1) := by
  intro h
  have hn (s : ℝ) (hs : s ^ 2 = 9 / 25) : ‖(⟨s, 4 / 5⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    linarith
  refine disjoint_left.1 (h.disjoint 0 1 zero_ne_one)
    ⟨(⟨_, mem_sphere_zero_iff_norm.2 (hn (3 / 5) (by norm_num))⟩, 1), rfl⟩
    ⟨(⟨_, mem_sphere_zero_iff_norm.2 (hn (-3 / 5) (by norm_num))⟩, 1), ?_⟩
  refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [torus, circleAbout]
  norm_num

/-- Non-example: the torus over a limaçon meets itself. -/
theorem not_isDualTori_limacon :
    ¬ IsDualTori (𝓡∂ 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun _ : Unit => realDisc 9)
      (fun _ : Unit => realDisc 2) fun _ => torus limacon := fun h => by
  obtain ⟨F, -, hF, hF0⟩ := h.framed ()
  refine not_injective_limacon fun a b hab => ?_
  have h1 : F ((a, 1), 0) = F ((b, 1), 0) := by
    rw [hF0, hF0]
    exact Prod.ext hab rfl
  exact congrArg (fun q : (Circle × Circle) × ℂ => q.1.1) (hF h1)

section Properties

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {κ : Type*} {S : κ → Type*} {f : ∀ j, S j → M}
  {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)] [∀ i, ChartedSpace HA (A i)]
  {D : ∀ i, A i → M} {T : ι → Circle × Circle → M}

/-- Dual tori are smooth maps. -/
theorem contMDiff (h : IsDualTori IA I f D T) (i : ι) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) I ∞ (T i) := by
  obtain ⟨F, hF, -, hF0⟩ := h.framed i
  rw [← funext hF0]
  exact hF.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

/-- A manifold with dual tori has dimension `4`, because these are framed by a plane. -/
theorem finrank_eq_four (h : IsDualTori IA I f D T) (i : ι) : Module.finrank ℝ E = 4 := by
  obtain ⟨F, hF, -, -⟩ := h.framed i
  have e := (hF.mfderivToContinuousLinearEquiv (by simp) ((1, 1), 0)).toLinearEquiv.finrank_eq
  refine e.symm.trans ?_
  change Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℂ) = 4
  simp

/-- A dual torus can be pushed off itself. -/
theorem exists_homotopic_disjoint (h : IsDualTori IA I f D T) (i : ι) :
    ∃ t t' : C(Circle × Circle, M), t = T i ∧ t.Homotopic t' ∧ Disjoint (range t) (range t') := by
  obtain ⟨F, hF, hinj, hF0⟩ := h.framed i
  have hF1 : Continuous F := hF.contMDiff.continuous
  refine ⟨⟨fun p => F (p, 0), by fun_prop⟩, ⟨fun p => F (p, 1), by fun_prop⟩, funext hF0, ⟨?_⟩,
    disjoint_left.2 ?_⟩
  · exact
      { toFun := fun q => F (q.2, ((q.1 : ℝ) : ℂ))
        continuous_toFun := by fun_prop
        map_zero_left := fun p => by simp
        map_one_left := fun p => by simp }
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact one_ne_zero (congrArg Prod.snd (hinj hq))

/-- Every closed curve on a dual torus is null-homotopic in the complement of the surfaces. -/
theorem nullhomotopic_of_closedCurve (h : IsDualTori IA I f D T) (i : ι)
    (u : C(Circle, Circle × Circle)) (c : C(Circle, ((⋃ j, range (f j))ᶜ : Set M)))
    (hc : ∀ z, (c z : M) = T i (u z)) : c.Nullhomotopic := by
  have hT : Continuous (T i) := (contMDiff h i).continuous
  let t : C(Circle × Circle, ((⋃ j, range (f j))ᶜ : Set M)) :=
    ⟨fun p => ⟨T i p, h.notMem i p⟩, hT.subtype_mk _⟩
  have hl (y : Circle) : (t.comp (FundamentalGroup.sliceLeft y)).Nullhomotopic := by
    obtain ⟨m, hm⟩ := h.nullhomotopic i (t.comp (FundamentalGroup.sliceLeft 1)) (.inl fun _ => rfl)
    let γ : Path y 1 := PathConnectedSpace.somePath y 1
    refine ⟨m, .trans ⟨?_⟩ hm⟩
    exact
      { toFun := fun q => t (q.2, γ q.1)
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by simp [FundamentalGroup.sliceLeft]
        map_one_left := fun z => by simp [FundamentalGroup.sliceLeft] }
  have hr (x : Circle) : (t.comp (FundamentalGroup.sliceRight x)).Nullhomotopic := by
    obtain ⟨m, hm⟩ := h.nullhomotopic i (t.comp (FundamentalGroup.sliceRight 1)) (.inr fun _ => rfl)
    let γ : Path x 1 := PathConnectedSpace.somePath x 1
    refine ⟨m, .trans ⟨?_⟩ hm⟩
    exact
      { toFun := fun q => t (γ q.1, q.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by simp [FundamentalGroup.sliceRight]
        map_one_left := fun z => by simp [FundamentalGroup.sliceRight] }
  have ht (x y : Circle) (g : FundamentalGroup (Circle × Circle) (x, y)) :
      FundamentalGroup.map t (x, y) g = 1 := by
    let g₁ : FundamentalGroup (Circle × Circle) (x, y) :=
      FundamentalGroup.map (FundamentalGroup.sliceLeft y) x (FundamentalGroup.prodMulEquiv x y g).1
    let g₂ : FundamentalGroup (Circle × Circle) (x, y) :=
      FundamentalGroup.map (FundamentalGroup.sliceRight x) y (FundamentalGroup.prodMulEquiv x y g).2
    have hg : g = g₁ * g₂ := by
      apply (FundamentalGroup.prodMulEquiv x y).injective
      rw [map_mul, FundamentalGroup.prodMulEquiv_map_inl, FundamentalGroup.prodMulEquiv_map_inr]
      simp
    have h₁ : FundamentalGroup.map t (x, y) g₁ = 1 :=
      (FundamentalGroup.map_comp_apply t (FundamentalGroup.sliceLeft y) x _).symm.trans
        (FundamentalGroup.map_eq_one_of_nullhomotopic _ (hl y) x _)
    have h₂ : FundamentalGroup.map t (x, y) g₂ = 1 :=
      (FundamentalGroup.map_comp_apply t (FundamentalGroup.sliceRight x) y _).symm.trans
        (FundamentalGroup.map_eq_one_of_nullhomotopic _ (hr x) y _)
    rw [hg, map_mul, h₁, h₂, one_mul]
  have hcu : c = t.comp u := ContinuousMap.ext fun z => Subtype.ext (hc z)
  rw [hcu]
  exact ((FundamentalGroup.representsLoop_circleClass u).map t).eq_one_iff_nullhomotopic.1
    (ht _ _ _)

/-- Dual tori are dual tori in every parametrisation. -/
theorem isDualTori_comp_diffeomorph (h : IsDualTori IA I f D T)
    (φ : ι → Diffeomorph ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (Circle × Circle)
      (Circle × Circle) ∞) : IsDualTori IA I f D fun i => T i ∘ φ i := by
  have hr (i : ι) : range (T i ∘ φ i) = range (T i) := (φ i).surjective.range_comp (T i)
  refine ⟨fun i => ?_, fun i k hik => ?_, fun i p => h.notMem i _, fun i =>
    ⟨fun a p hp m => ?_, ?_, fun j hj a p => (h.isGeometricDual i).ne_of_ne j hj a _⟩,
    fun i c hc => ?_⟩
  · obtain ⟨F, hF, hinj, hF0⟩ := h.framed i
    have hΨ := (φ i).isLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph
    exact ⟨F ∘ Prod.map (φ i) id, fun q => (hΨ q).comp I M (hF _),
      hinj.comp ((φ i).injective.prodMap Function.injective_id), fun p => hF0 _⟩
  · rw [hr, hr]
    exact h.disjoint i k hik
  · obtain ⟨⟨u, v⟩, rfl⟩ := (h.isGeometricDual i).transverse a (φ i p) hp m
    have h1 : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) I (T i) (φ i p) :=
      (contMDiff h i).mdifferentiableAt (by simp)
    obtain ⟨v', rfl⟩ := ((φ i).mfderivToContinuousLinearEquiv (by simp) p).surjective v
    have h2 := mfderiv_comp p h1 ((φ i).contMDiff.mdifferentiableAt (by simp))
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] E =>
      L v') h2
    exact ⟨(u, v'), congrArg₂ (fun x y : E => x + y) rfl h3⟩
  · obtain ⟨⟨a, p⟩, hp, hu⟩ := (h.isGeometricDual i).existsUnique
    refine ⟨(a, (φ i).symm p), by simpa using hp, fun q hq => ?_⟩
    have h1 := hu (q.1, φ i q.2) hq
    exact Prod.ext (Prod.ext_iff.1 h1).1 ((φ i).injective (by simpa using (Prod.ext_iff.1 h1).2))
  · rcases hc with hc | hc
    · exact nullhomotopic_of_closedCurve h i ⟨fun z => φ i (z, 1),
        (φ i).continuous.comp (by fun_prop)⟩ c hc
    · exact nullhomotopic_of_closedCurve h i ⟨fun z => φ i (1, z),
        (φ i).continuous.comp (by fun_prop)⟩ c hc

end Properties

/-- Non-example: in dimension `5` a torus that meets a submanifold once is not framed by a plane. -/
theorem not_isDualTori_line :
    ¬ IsDualTori 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℝ))
      (fun (j : Empty) (_ : Unit) => (j.elim : ℂ × ℂ × ℝ))
      (fun (_ : Unit) (u : ℝ × ℝ × ℝ) => ((Real.exp u.1 : ℂ), (Real.exp u.2.1 : ℂ), u.2.2))
      fun _ p => ((p.1 : ℂ), (p.2 : ℂ), 0) := fun h => by
  simpa using finrank_eq_four h ()

end Published3.DualTorusSanity
