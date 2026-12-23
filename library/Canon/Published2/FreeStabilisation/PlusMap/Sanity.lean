/-
Tests for the free-stabilisation map.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.RegionCoordinates
import Canon.Lemmas.Links2.FreeStabilisation.SmallPair
import Canon.Published2.FreeStabilisation.PlusMap

/-!
# Tests for the free-stabilisation map

* Of two small circles in a holomorphic coordinate, the common point over `-1` is `θ⁺`.  A class of
  Whitney disks of index one without basepoints leads from it to the other common point.
* Every diagram with a generator has a free stabilisation with exactly one point `θ⁺`.
* The map takes `x` to `x ⊗ θ⁺` and is injective.  It commutes with the differentials and keeps the
  Maslov grading when these behave on the `x ⊗ θ⁺` as for the source.
-/

namespace Published2.FreeStabilisation.PlusMapTest

open Set Metric FloerAnalysis FloerAnalysis.Link HeegaardFloer MvPolynomial
open Published2.Links.FreeStabilisation

variable {D : PointedDiagram}

section Point

variable {c : BoundaryCoordinates D.Surface 1} {τ l : ℝ} (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
  (h : IsFreeScale τ l) (hτ : 0 < τ)

include hτ

/-- Value. For two small circles in a holomorphic coordinate, with centres on the imaginary axis and
the common points `-1` and `1` up to scale, the point over `-1` is `θ⁺`. -/
theorem isTopPoint_smallPair :
    (pairOfData (freePairData hc hdis h)).IsTopPoint (freeCommon hc hdis h true) := fun x => by
  obtain ⟨f, -, hf, -⟩ := exists_isEmptyPolygon_smallPair hc hdis h hτ x
  refine ⟨freeCommon hc hdis h false, f,
    (bijective_freeCommon hc hdis h).1.ne Bool.false_ne_true, ?_⟩
  rwa [tensor_freeCommon, tensor_freeCommon]

/-- The other common point is not `θ⁺`, if the region of the coordinate contains a basepoint. -/
theorem not_isTopPoint_smallPair (x : D.Generator) {m : Fin D.k} (hm : c.point 0 ∈
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w m)) :
    ¬ (pairOfData (freePairData hc hdis h)).IsTopPoint (freeCommon hc hdis h false) := by
  intro H
  obtain ⟨θ', f, hne, hf⟩ := H x
  obtain ⟨b, rfl⟩ := (bijective_freeCommon hc hdis h).2 θ'
  obtain rfl : b = true := by
    cases b
    · exact absurd rfl hne
    · rfl
  rw [tensor_freeCommon, tensor_freeCommon] at hf
  exact not_isEmptyPolygon_smallPair hc hdis h hτ x hm f hf

end Point

/-- The relative grading.  Every point off the circles and the basepoints is the basepoint of a free
pair with a point `θ⁺`, and for every generator `x` a class of Whitney disks of index one without
basepoints leads from `x ⊗ θ⁺` to `x ⊗ θ⁻`. -/
theorem exists_isTopPoint {p : D.Surface}
    (hp : p ∉ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w) :
    ∃ (P : NewPair D) (θ θ' : ↥(range P.lower ∩ range P.upper)),
      P.w = p ∧ P.IsFree ∧ P.IsTopPoint θ ∧ θ' ≠ θ ∧ ∀ x : D.Generator,
        ∃ φ : WhitneyClass (torus (range ∘ P.diagram.lower)) (torus (range ∘ P.diagram.upper))
            (P.tensor x θ).1 (P.tensor x θ').1,
          IsWFree (range ∘ P.diagram.lower) (range ∘ P.diagram.upper) P.diagram.w φ ∧
            IsMaslovIndex (range ∘ P.diagram.lower) (range ∘ P.diagram.upper) φ 1 := by
  obtain ⟨c, rfl, hc, hs⟩ := Stab.exists_coordinates
    (((isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1).union
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)).union
        (finite_range D.w).isClosed).isOpen_compl hp
  have h : IsFreeScale 1 (1 / 8) := ⟨by norm_num, one_ne_zero, by norm_num, by norm_num⟩
  have hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w) :=
    disjoint_left.2 fun _ hz => hs hz
  refine ⟨pairOfData (freePairData hc hdis h), freeCommon hc hdis h true,
    freeCommon hc hdis h false, rfl, isFree_smallPair hc hdis h,
    isTopPoint_smallPair hc hdis h one_pos,
    (bijective_freeCommon hc hdis h).1.ne Bool.false_ne_true, fun x => ?_⟩
  obtain ⟨-, φ, -, hw, hμ⟩ := exists_isEmptyPolygon_smallPair hc hdis h one_pos x
  rw [tensor_freeCommon, tensor_freeCommon]
  exact ⟨φ, hw, hμ⟩

/-- Every diagram with a generator has a free stabilisation with exactly one point `θ⁺`. -/
theorem exists_existsUnique_isTopPoint (x : D.Generator) :
    ∃ P : NewPair D, P.IsFree ∧ ∃! θ, P.IsTopPoint θ := by
  obtain ⟨c, hc, hdis, hm⟩ :=
    FloerTheory.AbsoluteGrading.exists_regionCoordinates D ⟨0, DomainDetermines.one_le_k D⟩
  have h : IsFreeScale 1 (1 / 8) := ⟨by norm_num, one_ne_zero, by norm_num, by norm_num⟩
  refine ⟨_, isFree_smallPair hc hdis h, _, isTopPoint_smallPair hc hdis h one_pos, fun θ hθ => ?_⟩
  obtain ⟨b, rfl⟩ := (bijective_freeCommon hc hdis h).2 θ
  cases b
  · rw [iUnion_union_distrib] at hm
    exact absurd hθ (not_isTopPoint_smallPair hc hdis h one_pos x hm)
  · rfl

section Map

variable {P : NewPair D} (h : P.IsFree) (θ : {θ // P.IsTopPoint θ})

/-- A monomial times a generator `x` goes to the same monomial times `x ⊗ θ⁺`. -/
theorem plusMap_single (m : Fin D.k →₀ ℕ) (x : D.Generator) :
    NewPair.plusMap h θ (.single x (monomial m 1)) =
      .single (P.tensor x θ) (monomial (m.mapDomain Fin.succ) 1) := by
  change (Finsupp.mapRange _ _ _).mapDomain _ = _
  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, rename_monomial]
  rfl

/-- A generator `x` goes to `x ⊗ θ⁺`. -/
theorem plusMap_generator (x : D.Generator) :
    NewPair.plusMap h θ (.single x 1) = .single (P.tensor x θ) 1 :=
  (plusMap_single h θ 0 x).trans (by rw [Finsupp.mapDomain_zero, monomial_zero', C_1])

/-- The map is injective. -/
theorem plusMap_injective : Function.Injective (NewPair.plusMap h θ) :=
  (Finsupp.mapDomain_injective fun _ _ hxy =>
    congrArg Prod.fst ((NewPair.generatorEquiv h).injective hxy)).comp
    (Finsupp.mapRange_injective _ (map_zero _) (rename_injective _ (Fin.succ_injective _)))

/-- The map commutes with the differentials when the differential of `x ⊗ θ⁺` is the one of `x`,
tensored with `θ⁺`. -/
theorem plusMap_comp_differential
    (δ : (D.Generator →₀ MvPolynomial (Fin D.k) (ZMod 2)) →ₗ[MvPolynomial (Fin D.k) (ZMod 2)]
      (D.Generator →₀ _))
    (δ' : (P.diagram.Generator →₀ MvPolynomial (Fin (D.k + 1)) (ZMod 2))
      →ₗ[MvPolynomial (Fin (D.k + 1)) (ZMod 2)] (P.diagram.Generator →₀ _))
    (hδ : ∀ x, δ' (.single (P.tensor x θ) 1) = NewPair.plusMap h θ (δ (.single x 1)))
    (c : D.Generator →₀ MvPolynomial (Fin D.k) (ZMod 2)) :
    δ' (NewPair.plusMap h θ c) = NewPair.plusMap h θ (δ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c c' hc hc' => simp only [map_add, hc, hc']
  | single x f =>
    rw [← mul_one f, ← smul_eq_mul, ← Finsupp.smul_single, (NewPair.plusMap h θ).map_smulₛₗ,
      δ'.map_smul, δ.map_smul, (NewPair.plusMap h θ).map_smulₛₗ, plusMap_generator, hδ]

/-- The map keeps the Maslov grading when `x ⊗ θ⁺` has the grading of `x`. -/
theorem plusMap_mem_maslovPiece {M : D.Generator → ℤ} {M' : P.diagram.Generator → ℤ}
    (hM : ∀ x, M' (P.tensor x θ) = M x) {e : ℤ}
    {c : D.Generator →₀ MvPolynomial (Fin D.k) (ZMod 2)} (hc : c ∈ maslovPiece M e) :
    NewPair.plusMap h θ c ∈ maslovPiece M' e := by
  induction hc using AddSubgroup.closure_induction with
  | mem c hc =>
    obtain ⟨x, m, hm, rfl⟩ := hc
    rw [plusMap_single]
    refine AddSubgroup.subset_closure ⟨P.tensor x θ, _, ?_, rfl⟩
    rw [Fin.sum_univ_succ, Finsupp.mapDomain_of_notMem_range _ _ (by simp), hM]
    simpa [Finsupp.mapDomain_apply (Fin.succ_injective _)] using hm
  | zero => exact (NewPair.plusMap h θ).map_zero ▸ zero_mem _
  | add c c' _ _ hc hc' => exact (NewPair.plusMap h θ).map_add c c' ▸ add_mem hc hc'
  | neg c _ hc => exact (NewPair.plusMap h θ).map_neg c ▸ neg_mem hc

end Map

end Published2.FreeStabilisation.PlusMapTest
