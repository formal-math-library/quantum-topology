/-
Tests for spiders and the Euler structures that they represent.
-/
import Canon.Lemmas.EulerStructure.TorsionFamily
import Canon.Lemmas.Links2.EulerStructure.CircleSpider
import Canon.Lemmas.Links2.EulerStructure.Spider
import Canon.Published2.EulerStructure.Spider

/-!
# Tests for spiders

For a finite CW complex `X` whose Euler characteristic vanishes:

* a fundamental family of cells of a covering of `X` gives rise to an Euler structure, in the sense
  of the library, exactly when the Euler structure is represented by a spider with feet in the cells
  of the family; in a maximal abelian covering it depends only on the family, not on the spider;
* if `X` is path connected, every Euler structure is represented by a spider with feet in the open
  cells of `X`, with any prescribed body;
* the quotient of the Euler structures of two spiders with one body is the alternating sum, over the
  cells, of the homology classes of the loops that run out along a leg of the first spider and back
  along the leg of the second.

On the circle with one vertex and one edge, a spider in the line with one foot at the integer `m`
and one in the interval `(0, 1)` represents the Euler structure of the segment from `1 / 2` to `m`.
-/

namespace Published2.EulerStructure.SpiderSanity

universe u

open Topology Topology.CWComplex AlgebraicTopology

section General

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : CWComplex.Finite (Set.univ : Set X)]

omit fin in
/-- The projection sends the open cells of a fundamental family into the open cells of `X`. -/
theorem mapsTo_openCell {E : Type u} [TopologicalSpace E] {p : C(E, X)} (f : FundamentalFamily p)
    (c : Σ n, RelCWComplex.cell (Set.univ : Set X) n) :
    Set.MapsTo p (f.lift c.1 c.2 '' {v | (v : Fin c.1 → ℝ) ∈ Metric.ball 0 1})
      (RelCWComplex.openCell c.1 c.2) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [f.apply_lift]
  exact ⟨v, hv, rfl⟩

/-- A fundamental family of cells gives rise to an Euler structure `e`, in the sense of the library,
exactly when `e` is represented by a spider with feet in the cells of the family. -/
theorem isFamilyOf_iff {E : Type u} [TopologicalSpace E] {p : C(E, X)} (f : FundamentalFamily p)
    (hX : signedCellSum (fun _ : Σ n, RelCWComplex.cell (Set.univ : Set X) n => (1 : ℤ)) = 0)
    (e : EulerStructure X) :
    IsEulerTorsion.IsFamilyOf f e ↔
      ∃ s : Spider fun c : Σ n, RelCWComplex.cell (Set.univ : Set X) n =>
          f.lift c.1 c.2 '' {v | (v : Fin c.1 → ℝ) ∈ Metric.ball 0 1},
        s.eulerStructure p (mapsTo_openCell f) hX = e := by
  constructor
  · rintro ⟨x, σ, ξ, h0, h1, hξ, rfl⟩
    choose γ hγ using fun c => exists_path_comp_eq (σ c) (h0 c) rfl
    refine ⟨⟨x, fun c => ⟨_, h1 c⟩, γ⟩, congrArg ofChain (EulerChain.eq_of_chain_eq ?_)⟩
    rw [hξ]
    refine congrArg signedCellSum (funext fun c => ?_)
    rw [← hγ]
  · rintro ⟨s, rfl⟩
    have h0 (c) : s.leg c (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) = s.body :=
      (s.leg c).source
    have h1 (c) : s.leg c (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) = s.foot c :=
      (s.leg c).target
    let σ (c) : C(stdSimplex ℝ (Fin 2), E) :=
      (s.leg c).toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _))
    exact ⟨s.body, σ, s.toEulerChain p (mapsTo_openCell f) hX, h0,
      fun c => Set.mem_of_eq_of_mem (h1 c) (s.foot c).2, rfl, rfl⟩

/-- In a maximal abelian covering, the Euler structure represented by a spider depends only on the
fundamental family of cells in which its feet lie. -/
theorem eulerStructure_eq_of_isMaximalAbelianCovering {E : Type u} [TopologicalSpace E]
    {p : C(E, X)} [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
    (h : IsMaximalAbelianCovering p) (f : FundamentalFamily p)
    (hX : signedCellSum (fun _ : Σ n, RelCWComplex.cell (Set.univ : Set X) n => (1 : ℤ)) = 0)
    (s s' : Spider fun c : Σ n, RelCWComplex.cell (Set.univ : Set X) n =>
      f.lift c.1 c.2 '' {v | (v : Fin c.1 → ℝ) ∈ Metric.ball 0 1}) :
    s.eulerStructure p (mapsTo_openCell f) hX = s'.eulerStructure p (mapsTo_openCell f) hX :=
  IsEulerTorsion.IsFamilyOf.unique_of_isMaximalAbelianCovering h
    ((isFamilyOf_iff f hX _).2 ⟨s, rfl⟩) ((isFamilyOf_iff f hX _).2 ⟨s', rfl⟩)

/-- Every Euler structure of a path-connected finite CW complex is represented by a spider with feet
in its open cells and with any prescribed body. -/
theorem exists_eulerStructure_eq [PathConnectedSpace X]
    (hX : signedCellSum (fun _ : Σ n, RelCWComplex.cell (Set.univ : Set X) n => (1 : ℤ)) = 0)
    (e : EulerStructure X) (x : X) :
    ∃ s : Spider fun c : Σ n, RelCWComplex.cell (Set.univ : Set X) n =>
        RelCWComplex.openCell c.1 c.2,
      s.body = x ∧ s.eulerStructure (.id X) (fun _ => Set.mapsTo_id _) hX = e := by
  obtain ⟨ξ, σ, h0, h1, hξ, rfl⟩ := EulerStructure.exists_spider e x
  choose γ hγ using fun c => exists_path_comp_eq (σ c) (h0 c) (h1 c)
  refine ⟨⟨x, fun c => ⟨_, ξ.point_mem c⟩, γ⟩, rfl,
    congrArg ofChain (EulerChain.eq_of_chain_eq ?_)⟩
  rw [hξ]
  refine congrArg signedCellSum (funext fun c => ?_)
  rw [← hγ]
  rfl

/-- The points of the Euler chain of a spider are the projections of its feet. -/
theorem point_toEulerChain {E : Type*} [TopologicalSpace E]
    {C : (Σ n, RelCWComplex.cell (Set.univ : Set X) n) → Set E} (s : Spider C) (p : C(E, X))
    (hp : ∀ c, Set.MapsTo p (C c) (RelCWComplex.openCell c.1 c.2))
    (hX : signedCellSum (fun _ : Σ n, RelCWComplex.cell (Set.univ : Set X) n => (1 : ℤ)) = 0)
    (c : Σ n, RelCWComplex.cell (Set.univ : Set X) n) :
    (s.toEulerChain p hp hX).point c = p (s.foot c) :=
  rfl

/-- **The quotient of two spiders.** Let two spiders have the same body `x`, and let `δ c` be a path
inside the set `C c` from the foot of the first to the foot of the second.  The quotient of their
Euler structures is the alternating sum over the cells `c` of the homology classes of the
projections of the loops that run out along the leg of the first spider, along `δ c` and back along
the leg of the second. -/
theorem quotient_eulerStructure {E : Type*} [TopologicalSpace E]
    {C : (Σ n, RelCWComplex.cell (Set.univ : Set X) n) → Set E} (x : E) {foot foot' : ∀ c, C c}
    (leg : ∀ c, Path x (foot c : E)) (leg' : ∀ c, Path x (foot' c : E))
    (δ : ∀ c, Path (foot c : E) (foot' c : E)) (hδ : ∀ c t, δ c t ∈ C c) (p : C(E, X))
    (hp : ∀ c, Set.MapsTo p (C c) (RelCWComplex.openCell c.1 c.2))
    (hX : signedCellSum (fun _ : Σ n, RelCWComplex.cell (Set.univ : Set X) n => (1 : ℤ)) = 0) :
    quotient ((Spider.mk x foot leg).eulerStructure p hp hX)
        ((Spider.mk x foot' leg').eulerStructure p hp hX) =
      signedCellSum fun c => (Homology.hurewiczMap (p x) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk
          (((leg c).trans ((δ c).trans (leg' c).symm)).map p.continuous)))).toAdd :=
  (EulerStructure.existsUnique_vadd_eq _ _).unique
    (EulerStructure.existsUnique_vadd_eq _ _).choose_spec.1
    ((EulerStructure.vadd_mk_eq_mk_iff _ _ _).2
      (Spider.isQuotient_toEulerChain x leg leg' δ hδ p hp hX))

end General

section Circle

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

/-- The Euler chain of a spider in the line with one foot at the integer `m` and one in the interval
`(0, 1)` has trivial quotient by the Euler chain of the segment of the line from any point `t` of
this interval to `m`. -/
theorem isQuotient_toEulerChain_circle (m : ℤ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (s : Spider fun c : Σ k, RelCWComplex.cell (Set.univ : Set UnitAddCircle) k =>
      if c.1 = 0 then {(m : ℝ)} else Set.Ioo (0 : ℝ) 1) :
    (s.toEulerChain coeMap (Spider.mapsTo_openCell_circle m) signedCellSum_one_circle).IsQuotient
      (arcEulerChain t ht m) 0 :=
  Spider.isQuotient_circle m ht s

/-- The line has a spider with one foot at the integer `m` and one in the interval `(0, 1)`, one for
each of the two cells of the circle; every such spider represents the Euler structure of the segment
of the line from `1 / 2` to `m`. -/
theorem eulerStructure_circle (m : ℤ) :
    Nonempty (Spider fun c : Σ k, RelCWComplex.cell (Set.univ : Set UnitAddCircle) k =>
        if c.1 = 0 then {(m : ℝ)} else Set.Ioo (0 : ℝ) 1) ∧
      ∀ s : Spider fun c : Σ k, RelCWComplex.cell (Set.univ : Set UnitAddCircle) k =>
          if c.1 = 0 then {(m : ℝ)} else Set.Ioo (0 : ℝ) 1,
        s.eulerStructure coeMap (Spider.mapsTo_openCell_circle m) signedCellSum_one_circle =
          ofChain (arcEulerChain 2⁻¹ ⟨by norm_num, by norm_num⟩ m) := by
  refine ⟨⟨⟨0, fun c => ⟨if c.1 = 0 then (m : ℝ) else 2⁻¹, ?_⟩,
    fun c => (PathConnectedSpace.joined 0 _).somePath⟩⟩, fun s =>
    (EulerStructure.mk_eq_mk_iff _ _).2 (Spider.isQuotient_circle m _ s)⟩
  split_ifs
  · rfl
  · exact ⟨by norm_num, by norm_num⟩

end Circle

end Published2.EulerStructure.SpiderSanity
