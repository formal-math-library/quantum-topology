/-
Tests for the degree filtration of the skein algebra of a closed surface, of
`Canon.Skein.ClosedDegreeFiltration`.
-/
import Canon.Skein.ClosedDegreeFiltration
import Canon.Skein.IntersectionFiltration
import Canon.Skein.Torus.Sanity
import Canon.Skein.TorusMulticurve.Sanity
import Canon.Surface.PantsDecomposition.Sanity
import Canon.Lemmas.Checks.SurfaceCurves.SmoothIsotopic
import Canon.Lemmas.Skein.ClosedDegreeFiltration
import Canon.Lemmas.Skein.IntersectionFiltrationProduct
import Canon.Lemmas.Skein.TorusMeridianFiltration
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.TorusMulticurveClass

/-!
# Tests for `Skein.closedDegreeFiltration`

* Lists of loops: on the torus the meridian, the longitude and the diagonal determine the simple
  diagrams, and the meridian comes first, a pants decomposition.  The meridian alone does not
  determine them, nor do the meridian and the longitude; no list is long enough without a loop; a
  list must not begin with a contractible loop; and the plane, which is not closed, has no list.
* Properties: `F_0` consists of the scalars, since only the empty diagram has the intersection
  number `0` with all the loops.  `F_k` is the least subspace which contains the class of every
  simple diagram of degree at most `k`; `F_k ⊆ F_{k+1}`; the order of the loops does not matter; for
  a list of distinct loops the terms are those of the filtration `Skein.intersectionFiltration`
  associated to the set of the loops.
* Closed surfaces, of any genus: finitely many simple diagrams, one from each isotopy class of
  degree at most `k`, are a basis of `F_k`; the union of the terms is the whole skein algebra; and
  `F_j F_k ⊆ F_{j+k}`.
* The torus with the three loops: the class of the link labelled by `(p, q)` lies in
  `F_{|q| + |p| + |p - q|}`; the class of the longitude, which meets the meridian and the diagonal
  once, lies in `F_2` and not in `F_1`; the union of the terms is the whole skein algebra; and the
  product of the classes of two curves which cross once lies in the term of the sum of the degrees.
-/

noncomputable section

namespace Skein

namespace ClosedDegreeFiltrationSanity

open scoped Manifold ContDiff

open Set Surface

/-! ### Lists of loops -/

/-- **Three loops that determine the simple diagrams.**  On the torus the intersection numbers
with the meridian `Circle × {1}`, the longitude `{1} × Circle` and the diagonal determine a simple
diagram up to isotopy, and the meridian is a pants decomposition. -/
theorem determinesDiagrams_torus :
    DeterminesDiagrams ![{x : Circle × Circle | x.2 = 1}, {x : Circle × Circle | x.1 = 1},
      {x : Circle × Circle | x.1 = x.2}] :=
  isPantsDecomposition_and_isotopicB_torus rfl

/-- Non-example: the meridian alone does not determine the simple diagrams of the torus.  It can be
moved off itself, so it has the same intersection number with itself as the empty diagram. -/
theorem not_determinesDiagrams_torus_meridian :
    ¬ DeterminesDiagrams ![{x : Circle × Circle | x.2 = 1}] := by
  intro h
  have h1 := h.2.2 _ ∅ isMulticurve_torus_meridian isMulticurve_empty fun i => by
    fin_cases i
    exact geometricIntersection_torus_meridian_self.trans (geometricIntersection_empty_left _).symm
  have h2 : (1 : Circle × Circle) ∈ (∅ : Set (Circle × Circle)) :=
    IsotopicB.empty_right_iff.1 h1 ▸ (rfl : (1 : Circle × Circle).2 = 1)
  exact h2

/-- Non-example: the torus has a simple closed curve which bounds no disc, so an empty list of loops
does not determine its simple diagrams. -/
theorem not_determinesDiagrams_torus_of_length_zero (P : Fin 0 → Set (Circle × Circle)) :
    ¬ DeterminesDiagrams P := by
  intro h
  have h1 := h.2.2 _ ∅ isMulticurve_torus_meridian isMulticurve_empty fun i => i.elim0
  have h2 : (1 : Circle × Circle) ∈ (∅ : Set (Circle × Circle)) :=
    IsotopicB.empty_right_iff.1 h1 ▸ (rfl : (1 : Circle × Circle).2 = 1)
  exact h2

/-- Non-example: the meridian and the longitude do not determine the simple diagrams of the torus.
The curves `{x | x.1 = x.2}` and `{x | x.1 = x.2⁻¹}`, of the slopes `1` and `-1`, cross each of them
once and are not isotopic. -/
theorem not_determinesDiagrams_torus_meridian_longitude :
    ¬ DeterminesDiagrams ![{x : Circle × Circle | x.2 = 1}, {x : Circle × Circle | x.1 = 1}] := by
  intro h
  have h1 : IsCoprime (1 : ℤ) 1 := isCoprime_one_left
  have h2 : IsCoprime (1 : ℤ) (-1) := isCoprime_one_left
  have hiso : IsotopicB (torusCurve 1 1) (torusCurve 1 (-1)) := by
    refine h.2.2 _ _ (TorusSanity.isMulticurve_torusCurve h1)
      (TorusSanity.isMulticurve_torusCurve h2) fun i => ?_
    fin_cases i
    · show geometricIntersection _ {x : Circle × Circle | x.2 = 1} =
        geometricIntersection _ {x : Circle × Circle | x.2 = 1}
      rw [← Torus.range_slopeMap_one_zero, torusCurve, torusCurve,
        geometricIntersection_torus_slope h1 isCoprime_one_left,
        geometricIntersection_torus_slope h2 isCoprime_one_left]
      rfl
    · show geometricIntersection _ {x : Circle × Circle | x.1 = 1} =
        geometricIntersection _ {x : Circle × Circle | x.1 = 1}
      rw [← Torus.range_slopeMap_zero_one, torusCurve, torusCurve,
        geometricIntersection_torus_slope h1 isCoprime_one_right,
        geometricIntersection_torus_slope h2 isCoprime_one_right]
      rfl
  -- the product of the coordinates has degree two on the first curve and is constant on the second
  obtain ⟨δ, hδ, hhom⟩ := hiso.exists_homotopic
    (⟨fun z => (z ^ (1 : ℤ), z ^ (1 : ℤ)), by fun_prop⟩ : C(Circle, Circle × Circle))
    fun z => ⟨z, rfl⟩
  let μ : C(Circle × Circle, Circle) := ⟨fun x => x.1 * x.2, by fun_prop⟩
  have h3 := Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl μ).comp hhom)
  have h4 : μ.comp δ = ContinuousMap.const Circle 1 := ContinuousMap.ext fun z => by
    obtain ⟨w, hw⟩ := hδ z
    show (δ z).1 * (δ z).2 = 1
    rw [← hw]
    simp
  have h5 : μ.comp ⟨fun z => (z ^ (1 : ℤ), z ^ (1 : ℤ)), by fun_prop⟩ =
      ⟨fun z : Circle => z ^ (2 : ℤ), continuous_zpow 2⟩ := ContinuousMap.ext fun z => by
    show z ^ (1 : ℤ) * z ^ (1 : ℤ) = z ^ (2 : ℤ)
    rw [← zpow_add]
    rfl
  rw [h4, h5, Circle.degree_const, Circle.degree_zpow] at h3
  exact two_ne_zero h3

/-- Non-example: a list which determines the simple diagrams of the torus does not begin with a
contractible loop. -/
theorem not_isContractibleCurve_of_determinesDiagrams_torus {m : ℕ}
    {P : Fin (m + 1) → Set (Circle × Circle)} (hP : DeterminesDiagrams P) :
    ¬ IsContractibleCurve (P 0) := by
  obtain ⟨-, ⟨n, h, -, hn⟩, -⟩ := hP
  rcases n with _ | n
  · rw [range_eq_empty] at hn
    exact absurd hn PantsDecompositionSanity.not_isPantsDecomposition_empty_torus
  · exact (hn.2.1.1 _ ⟨0, rfl⟩).2

/-- Non-example: the plane is not a closed surface, so no list of loops is allowed there. -/
theorem not_determinesDiagrams_plane {m : ℕ} (P : Fin m → Set ℂ) : ¬ DeterminesDiagrams P := by
  rintro ⟨-, ⟨_, _, -, ⟨g, hg⟩, -⟩, -⟩
  exact not_isOfType_complex_closed g hg

/-! ### Properties -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (ζ : ℂˣ) {m : ℕ} (P : {P : Fin m → Set F // DeterminesDiagrams P})

/-- The class of a simple diagram of degree at most `k` lies in `F_k`. -/
theorem curveClass_mem_closedDegreeFiltration [T2Space F] {k : ℕ} {α : Set F} (hα : IsMulticurve α)
    (h : ∑ i, geometricIntersection α (P.1 i) ≤ k) :
    curveClass o ℂ ζ α ∈ closedDegreeFiltration o ζ P k :=
  Submodule.subset_span ⟨α, ⟨hα, h⟩, rfl⟩

/-- `F_k` is the least complex subspace of the skein algebra which contains the class of every
simple diagram of degree at most `k`. -/
theorem isLeast_closedDegreeFiltration [T2Space F] (k : ℕ) :
    IsLeast {N : Submodule ℂ (SkeinAlgebra o ℂ ζ) | ∀ α : Set F, IsMulticurve α →
        ∑ i, geometricIntersection α (P.1 i) ≤ k → curveClass o ℂ ζ α ∈ N}
      (closedDegreeFiltration o ζ P k) := by
  refine ⟨fun α hα h => curveClass_mem_closedDegreeFiltration o ζ P hα h, fun N hN => ?_⟩
  rw [closedDegreeFiltration, Submodule.span_le]
  rintro _ ⟨α, ⟨hα, h⟩, rfl⟩
  exact hN α hα h

/-- The terms grow with `k`, the first property of the filtration in the source. -/
theorem closedDegreeFiltration_mono [T2Space F] {j k : ℕ} (h : j ≤ k) :
    closedDegreeFiltration o ζ P j ≤ closedDegreeFiltration o ζ P k :=
  Submodule.span_mono (image_mono fun _ hα => ⟨hα.1, hα.2.trans (by exact_mod_cast h)⟩)

/-- **The term `F_0` consists of the scalars.**  A simple diagram whose intersection numbers with
the loops are all `0` is isotopic to the empty diagram, since the loops determine it. -/
theorem closedDegreeFiltration_zero [T2Space F] :
    closedDegreeFiltration o ζ P 0 = Submodule.span ℂ {(1 : SkeinAlgebra o ℂ ζ)} := by
  have h : {α : Set F | IsMulticurve α ∧ ∑ i, geometricIntersection α (P.1 i) ≤ (0 : ℕ)} = {∅} := by
    ext α
    constructor
    · rintro ⟨hα, h⟩
      rw [Nat.cast_zero, nonpos_iff_eq_zero, Finset.sum_eq_zero_iff] at h
      exact IsotopicB.empty_right_iff.1 (P.2.2.2 α ∅ hα isMulticurve_empty fun i =>
        (h i (Finset.mem_univ i)).trans (geometricIntersection_empty_left _).symm)
    · rintro rfl
      exact ⟨isMulticurve_empty, by simp⟩
  rw [closedDegreeFiltration, h, image_singleton,
    curveClass_of_forall_isInteriorPoint o ℂ ζ (C := (∅ : Set F)) (fun _ h => h.elim),
    empty_prod, FramedLink.ofSet_empty]
  rfl

open Classical in
/-- **The filtration associated to a set of curves.**  For a list of distinct loops the terms
are those of the filtration of the skein algebra associated to the finite set of the loops
(`Skein.intersectionFiltration`), over the complex numbers. -/
theorem closedDegreeFiltration_eq_intersectionFiltration [T2Space F]
    (hP : Function.Injective P.1) (k : ℕ) :
    closedDegreeFiltration o ζ P k = intersectionFiltration o ℂ ζ (Finset.univ.image P.1) k := by
  unfold closedDegreeFiltration intersectionFiltration
  simp only [Finset.sum_image fun i _ j _ h => hP h]

/-- The order in which the loops are listed does not matter. -/
theorem closedDegreeFiltration_eq_of_perm [T2Space F]
    {Q : {Q : Fin m → Set F // DeterminesDiagrams Q}} (σ : Equiv.Perm (Fin m))
    (h : Q.1 = P.1 ∘ σ) (k : ℕ) :
    closedDegreeFiltration o ζ Q k = closedDegreeFiltration o ζ P k := by
  unfold closedDegreeFiltration
  congr 2
  ext α
  simp only [h, Function.comp_apply, mem_ofPred_eq]
  rw [Equiv.sum_comp σ fun i => geometricIntersection α (P.1 i)]

end General

/-! ### Closed surfaces -/

section Closed

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] [CompactSpace F] [BoundarylessManifold (𝓡∂ 2) F]
  (o : Manifold.Orientation (𝓡∂ 2) F) (ζ : ℂˣ) {m : ℕ}
  (P : {P : Fin m → Set F // DeterminesDiagrams P})

include o in
/-- On a closed surface the intersection numbers of a simple diagram with the loops are finite, they
are the same for all diagrams of an isotopy class, and they determine the class. -/
theorem exists_injective_geometricIntersection_eq :
    ∃ d : SmoothMulticurveClass F → Fin m → ℕ, Function.Injective d ∧
      ∀ c, ∀ C ∈ c, ∀ i, geometricIntersection C (P.1 i) = d c i := by
  have h i := exists_sum_geometricIntersection_eq o (𝒜 := {P.1 i}) (by simpa using P.2.1 i)
  choose d hd using h
  simp only [Finset.sum_singleton] at hd
  refine ⟨fun c i => d i c, fun c c' h => ?_, fun c C hC i => hd i c C hC⟩
  obtain ⟨C, hC, rfl⟩ := c.exists_mem
  obtain ⟨C', hC', rfl⟩ := c'.exists_mem
  refine Quot.sound ((Checks.smoothIsotopic_iff_isotopicB o hC hC').2
    (P.2.2.2 C C' (hC.isMulticurve o) (hC'.isMulticurve o) fun i => ?_))
  rw [hd i _ C ⟨hC, rfl⟩, hd i _ C' ⟨hC', rfl⟩]
  exact congrArg _ (congrFun h i)

/-- **The simple diagrams of degree at most `k` are a basis of `F_k`**, one from each isotopy class,
and there are finitely many.  So the dimension of `F_k` is their number, as the source says. -/
theorem exists_basis_closedDegreeFiltration (k : ℕ) :
    ∃ S : Finset (SmoothMulticurveClass F),
      (∀ c, ∀ C ∈ c, c ∈ S ↔ ∑ i, geometricIntersection C (P.1 i) ≤ k) ∧
      ∃ b : Module.Basis S ℂ (closedDegreeFiltration o ζ P k),
        ∀ c, ∀ C ∈ c.1, (b c : SkeinAlgebra o ℂ ζ) = curveClass o ℂ ζ C := by
  obtain ⟨d, hinj, hd⟩ := exists_injective_geometricIntersection_eq o P
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o ℂ ζ
  have hfin : {c | ∑ i, d c i ≤ k}.Finite :=
    (Set.Finite.preimage hinj.injOn (Set.finite_Iic fun _ : Fin m => k)).subset fun c hc i =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hc
  have hmem {c : SmoothMulticurveClass F} {C : Set F} (hC : C ∈ c) :
      c ∈ hfin.toFinset ↔ ∑ i, geometricIntersection C (P.1 i) ≤ k := by
    rw [Finset.sum_congr rfl fun i _ => hd c C hC i, ← Nat.cast_sum, Set.Finite.mem_toFinset,
      Nat.cast_le]
    rfl
  have hspan : Submodule.span ℂ (range fun c : hfin.toFinset => b c) =
      closedDegreeFiltration o ζ P k := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨⟨c, hc⟩, rfl⟩
      obtain ⟨C, hC⟩ := c.exists_mem
      exact Submodule.subset_span ⟨C, ⟨(SmoothMulticurveClass.isSmoothMulticurve_of_mem
        hC).isMulticurve o, (hmem hC).1 hc⟩, (hb c C hC).symm⟩
    · rintro _ ⟨α, ⟨hα, hk⟩, rfl⟩
      rcases curveClass_eq_one_or_isSmoothMulticurve o ℂ ζ hα with h1 | h
      · have h0 := curveClass_iUnion_eq_prod o ℂ ζ (c := fun _ : Fin 0 => (∅ : Set F))
          (fun i => i.elim0) fun i => i.elim0
        rw [iUnion_of_empty, List.ofFn_zero, List.prod_nil] at h0
        have hm := (SmoothMulticurveClass.mem_mk_iff isSmoothMulticurve_empty).2
          ⟨isSmoothMulticurve_empty, .refl (∅ : Set F)⟩
        exact Submodule.subset_span ⟨⟨_, (hmem hm).2 (by simp)⟩,
          (hb _ _ hm).trans (h0.trans h1.symm)⟩
      · have hm := (SmoothMulticurveClass.mem_mk_iff h).2 ⟨h, .refl α⟩
        exact Submodule.subset_span ⟨⟨_, (hmem hm).2 hk⟩, hb _ _ hm⟩
  refine ⟨hfin.toFinset, fun c C hC => hmem hC, (Module.Basis.span
    (b.linearIndependent.comp _ Subtype.val_injective)).map (LinearEquiv.ofEq _ _ hspan),
    fun c C hC => ?_⟩
  rw [← hb c C hC]
  simp [Module.Basis.span_apply]

/-- **The union of the terms is the skein algebra**, the second property of the filtration in the
source. -/
theorem iSup_closedDegreeFiltration : ⨆ k, closedDegreeFiltration o ζ P k = ⊤ := by
  obtain ⟨d, -, hd⟩ := exists_injective_geometricIntersection_eq o P
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o ℂ ζ
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  obtain ⟨C, hC⟩ := c.exists_mem
  refine Submodule.mem_iSup_of_mem (∑ i, d c i) (hb c C hC ▸
    curveClass_mem_closedDegreeFiltration o ζ P
      ((SmoothMulticurveClass.isSmoothMulticurve_of_mem hC).isMulticurve o) ?_)
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => (hd c C hC i).le

/-- **The filtration is compatible with the product**: `F_j F_k ⊆ F_{j+k}`, the third property of
the filtration in the source, for distinct loops none of which bounds a disc. -/
theorem mul_mem_closedDegreeFiltration (hP : Function.Injective P.1)
    (hd : ∀ i, ¬ BoundsDisk (P.1 i)) {j k : ℕ} {x y : SkeinAlgebra o ℂ ζ}
    (hx : x ∈ closedDegreeFiltration o ζ P j) (hy : y ∈ closedDegreeFiltration o ζ P k) :
    x * y ∈ closedDegreeFiltration o ζ P (j + k) := by
  rw [closedDegreeFiltration_eq_intersectionFiltration o ζ P hP] at hx hy ⊢
  exact mul_mem_intersectionFiltration o ℂ ζ (by simpa using fun i => ⟨P.2.1 i, hd i⟩) hx hy

end Closed

/-! ### The torus -/

section Torus

variable (ζ : ℂˣ) (hP : DeterminesDiagrams ![{x : Circle × Circle | x.2 = 1},
  {x : Circle × Circle | x.1 = 1}, {x : Circle × Circle | x.1 = x.2}])

/-- On the torus, for the meridian, the longitude and the diagonal, the class of the link labelled
by the pair `(p, q)`, which is made of `gcd (p, q)` parallel curves of slope
`(p, q) / gcd (p, q)`, lies in the term `F_{|q| + |p| + |p - q|}`. -/
theorem curveClass_torusMulticurve_mem (v : ℤ × ℤ) :
    curveClass Surface.torusOrientation ℂ ζ (torusMulticurve v) ∈
      closedDegreeFiltration Surface.torusOrientation ζ ⟨_, hP⟩
        (v.2.natAbs + v.1.natAbs + (v.1 - v.2).natAbs) := by
  refine curveClass_mem_closedDegreeFiltration _ ζ _
    (TorusMulticurveSanity.isMulticurve_torusMulticurve v) ?_
  rw [Fin.sum_univ_three]
  show geometricIntersection (torusMulticurve v) {x : Circle × Circle | x.2 = 1} +
    geometricIntersection (torusMulticurve v) {x : Circle × Circle | x.1 = 1} +
    geometricIntersection (torusMulticurve v) {x : Circle × Circle | x.1 = x.2} ≤ _
  push_cast
  exact add_le_add (add_le_add (geometricIntersection_torusMulticurve_meridian_le v)
    (geometricIntersection_torusMulticurve_longitude_le v))
    (geometricIntersection_torusMulticurve_diagonal_le v)

/-- **The torus.**  The meridian `Circle × {1}`, the longitude `{1} × Circle` and the diagonal
determine the simple diagrams of the torus.  For these three loops the class of the longitude lies
in the term `F_2`: the longitude can be moved off itself, and it meets the meridian and the diagonal
once.  It does not lie in `F_1`: the intersection numbers of a simple diagram with the three loops
have an even sum, so `F_1` consists of the scalars. -/
theorem exists_closedDegreeFiltration_torus :
    ∃ P : {P : Fin 3 → Set (Circle × Circle) // DeterminesDiagrams P},
      P.1 = ![{x | x.2 = 1}, {x | x.1 = 1}, {x | x.1 = x.2}] ∧
        curveClass Surface.torusOrientation ℂ ζ {x : Circle × Circle | x.1 = 1} ∈
          closedDegreeFiltration Surface.torusOrientation ζ P 2 ∧
        curveClass Surface.torusOrientation ℂ ζ {x : Circle × Circle | x.1 = 1} ∉
          closedDegreeFiltration Surface.torusOrientation ζ P 1 := by
  have hl : curveClass Surface.torusOrientation ℂ ζ {x : Circle × Circle | x.1 = 1} =
      curveClass Surface.torusOrientation ℂ ζ (torusMulticurve (0, 1)) := by
    rw [curveClass_torusMulticurve_of_isCoprime ℂ ζ _ isCoprime_one_right, torusCurve,
      Torus.range_slopeMap_zero_one]
  rw [hl]
  refine ⟨⟨_, determinesDiagrams_torus⟩, rfl, curveClass_torusMulticurve_mem ζ _ (0, 1), fun h =>
    curveClass_torusMulticurve_notMem_span ℂ ζ (n := 0) one_pos (Submodule.span_mono ?_ h)⟩
  rintro _ ⟨α, ⟨hα, h⟩, rfl⟩
  rw [Fin.sum_univ_three] at h
  obtain ⟨a, b, h₁, h₂, h₃⟩ := hα.exists_geometricIntersection_torus
  have h' : (b.natAbs : ℕ∞) + a.natAbs + (a - b).natAbs ≤ (1 : ℕ) := by
    rw [← h₁, ← h₂, ← h₃]
    exact h
  norm_cast at h'
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
  have h0 : α = ∅ := IsotopicB.empty_right_iff.1
    (hα.isotopicB_torus_of_geometricIntersection_eq isMulticurve_empty
      (h₁.trans (geometricIntersection_empty_left _).symm)
      (h₂.trans (geometricIntersection_empty_left _).symm)
      (h₃.trans (geometricIntersection_empty_left _).symm))
  exact ⟨0, Nat.le_refl 0, by rw [h0, ← torusMulticurve_zero]⟩

/-- An instance of `F_j F_l ⊆ F_{j+l}`, the third property of the filtration in the source, on the
torus: for two curves of slopes `u` and `w` which cross once, the product of their classes lies in
the term of the sum of their degrees. -/
theorem curveClass_torusMulticurve_mul_mem {u w : ℤ × ℤ} (h : u.1 * w.2 - u.2 * w.1 = 1) :
    curveClass Surface.torusOrientation ℂ ζ (torusMulticurve u) *
        curveClass Surface.torusOrientation ℂ ζ (torusMulticurve w) ∈
      closedDegreeFiltration Surface.torusOrientation ζ ⟨_, hP⟩
        ((u.2.natAbs + u.1.natAbs + (u.1 - u.2).natAbs) +
          (w.2.natAbs + w.1.natAbs + (w.1 - w.2).natAbs)) := by
  rw [curveClass_torusMulticurve_mul_of_det_eq_one ℂ ζ h]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · refine closedDegreeFiltration_mono _ ζ _ ?_ (curveClass_torusMulticurve_mem ζ hP (u + w))
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  · refine closedDegreeFiltration_mono _ ζ _ ?_ (curveClass_torusMulticurve_mem ζ hP (u - w))
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega

/-- **The union of the terms is the skein algebra**, the second property of the filtration in
the source, on the torus with the meridian, the longitude and the diagonal: the classes of the
links labelled by the pairs of integers span the skein algebra of the torus, and each of them
lies in a term. -/
theorem iSup_closedDegreeFiltration_torus :
    ⨆ k, closedDegreeFiltration Surface.torusOrientation ζ ⟨_, hP⟩ k = ⊤ := by
  rw [eq_top_iff, ← span_range_curveClass_torusMulticurve ℂ ζ, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  exact Submodule.mem_iSup_of_mem _ (curveClass_torusMulticurve_mem ζ hP v)

end Torus

end ClosedDegreeFiltrationSanity

end Skein

end
