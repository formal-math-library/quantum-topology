/-
Tests for the isomorphism between cellular and singular homology.
-/
import Canon.AlgebraicTopology.HomologyOrientationB.Sanity
import Canon.EulerStructure.Torsion
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.CWComplex.FilteredMap
import Canon.Published2.CellularHomology

/-!
# Tests for the isomorphism between cellular and singular homology

* For a finite-dimensional CW complex the correspondence is the graph of a linear isomorphism
  `H_n(C_*(X; R)) ≅ H_n(X; R)`, and it is natural for cellular maps.
* **An example.**  On the circle with one vertex and one edge the class of the vertex corresponds
  to the class of a point, and the class of the edge to the fundamental class, not to its opposite.
* A graded basis of the homology of `C_*(X; ℝ)` of a finite complex determines exactly one of two
  opposite homology orientations; two graded bases determine the same one when they correspond to
  graded bases of the singular homology that do.
* On the circle, the classes of the vertex and of the edge determine the orientation of the class
  of a point and the fundamental class.
* The torsion of an Euler structure in the library uses the bases that determine the homology
  orientation.
-/

namespace Published2.CellularHomology.Sanity

open CategoryTheory AlgebraicTopology Topology Set

universe u v

section General

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- **Cellular homology is singular homology.**  For a finite-dimensional CW complex the
correspondence is the graph of a linear isomorphism. -/
theorem corresponds_linearEquiv (R : Type v) [CommRing R]
    [RelCWComplex.FiniteDimensional (univ : Set X)] (n : ℕ) :
    ∃ e : (RelCWComplex.cellularChainComplexB R (id : X → X) (univ : Set X)).homology n ≃ₗ[R]
        (singularChainComplexB R X).homology n,
      ∀ a ξ, Corresponds R n a ξ ↔ e a = ξ :=
  RelCWComplex.exists_linearEquiv_isCellularRepresentative_id R n

/-- **The isomorphism is natural.**  A cellular map carries classes that correspond to each other
to classes that correspond to each other. -/
theorem Corresponds.map (R : Type v) [CommRing R] {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set Y)] (f : C(X, Y))
    (hf : ∀ n : ℕ, MapsTo f (RelCWComplex.liftedSkeletonLT (id : X → X) (univ : Set X) n)
      (RelCWComplex.liftedSkeletonLT (id : Y → Y) (univ : Set Y) n)) {n : ℕ}
    {a : (RelCWComplex.cellularChainComplexB R (id : X → X) (univ : Set X)).homology n}
    {ξ : (singularChainComplexB R X).homology n} (h : Corresponds R n a ξ) :
    Corresponds R n
      ((HomologicalComplex.homologyMap (RelCWComplex.filteredChainComplexMap R (id : X → X)
        (id : Y → Y) (univ : Set X) (univ : Set Y) f hf) n).hom a)
      ((HomologicalComplex.homologyMap (singularChainMap R f) n).hom ξ) :=
  RelCWComplex.IsCellularRepresentative.homologyMap_filtered R f hf h

variable {k : ℕ → ℕ}
  {h : ∀ n, Module.Basis (Fin (k n)) ℝ
    ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (univ : Set X)).homology n)}
  {ω ω' : HomologyOrientation X}

/-- For a finite-dimensional CW complex the graded basis of the singular homology that corresponds
to a graded basis of the cellular homology exists, it is unique, and the second determines a
homology orientation exactly when the first does. -/
theorem determines_iff [RelCWComplex.FiniteDimensional (univ : Set X)]
    (h : ∀ n, Module.Basis (Fin (k n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (univ : Set X)).homology n)) :
    ∃! hS : ∀ n, Module.Basis (Fin (k n)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)),
      (∀ n j, Corresponds ℝ n (h n j) (hS n j)) ∧
      ∀ ω : HomologyOrientation X, Determines h ω ↔ ω.IsPositive hS := by
  choose e he using fun n => corresponds_linearEquiv (X := X) ℝ n
  have huniq : ∀ hS hS' : ∀ n, Module.Basis (Fin (k n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)),
      (∀ n j, Corresponds ℝ n (h n j) (hS n j)) → (∀ n j, Corresponds ℝ n (h n j) (hS' n j)) →
        hS = hS' := by
    intro hS hS' h1 h2
    funext n
    exact Module.Basis.eq_of_apply_eq fun j =>
      ((he n _ _).1 (h1 n j)).symm.trans ((he n _ _).1 (h2 n j))
  let hS : ∀ n, Module.Basis (Fin (k n)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)) := fun n => (h n).map (e n)
  have hhS : ∀ n j, Corresponds ℝ n (h n j) (hS n j) := fun n j =>
    (he n _ _).2 ((h n).map_apply (e n) j).symm
  refine ⟨hS, ⟨hhS, fun ω => ⟨?_, fun hω => ⟨hS, hhS, hω⟩⟩⟩, fun hS' h' => huniq _ _ h'.1 hhS⟩
  rintro ⟨hS', h', hω⟩
  rwa [huniq hS' hS h' hhS] at hω

/-- A graded basis determines at most one homology orientation. -/
theorem Determines.unique [RelCWComplex.FiniteDimensional (univ : Set X)]
    (hω : Determines h ω) (hω' : Determines h ω') : ω = ω' := by
  obtain ⟨hS, ⟨-, hd⟩, -⟩ := determines_iff h
  exact ((hd ω).1 hω).unique ((hd ω').1 hω')

/-- A graded basis with finitely many non-zero degrees determines every homology orientation or its
opposite, and not both. -/
theorem determines_neg_iff [RelCWComplex.FiniteDimensional (univ : Set X)]
    (h : ∀ n, Module.Basis (Fin (k n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (univ : Set X)).homology n))
    (hk : {n | k n ≠ 0}.Finite) (ω : HomologyOrientation X) :
    Determines h (-ω) ↔ ¬ Determines h ω := by
  obtain ⟨hS, ⟨-, hd⟩, -⟩ := determines_iff h
  rw [hd, hd]
  refine ⟨fun h1 h2 => h2.not_neg h1, fun h1 => ?_⟩
  exact (HomologyOrientation.isPositive_or_isPositive_neg hS hk ω).resolve_left h1

end General

section EulerTorsion

open Topology.CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (univ : Set X)]
  [fin : RelCWComplex.Finite (univ : Set X)] {F : Type v} [Field F]

/-- **The sign of the torsion of an Euler structure.**  In the library's torsion `τ^φ(X, e, ω)` of
an Euler structure `e` and a homology orientation `ω`, the homology of the real cellular chain
complex `C_*(X; ℝ)` is based by a graded basis that determines `ω`. -/
theorem eulerTorsion_ofCovering_iff {E : Type u} [TopologicalSpace E]
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
    (p : C(E, X))
    (hp : IsAddQuotientCoveringMap p (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (e : EulerStructure X) (ω : HomologyOrientation X) (t : F) :
    IsEulerTorsion.OfCovering p hp φ e ω t ↔
      ∃ (f : FundamentalFamily p) (N : ℕ → ℕ) (ord : ∀ n, Fin (N n) ≃ cell (univ : Set X) n)
        (ε : ∀ n, cell (univ : Set X) n → ℤˣ)
        (cR : ∀ n, Module.Basis (Fin (N n)) ℝ
          ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (univ : Set X)).X n))
        (k : ℕ → ℕ)
        (hR : ∀ n, Module.Basis (Fin (k n)) ℝ
          ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (univ : Set X)).homology n))
        (m : ℕ) (t₀ : F),
        IsEulerTorsion.IsFamilyOf f e ∧ f.IsTorsion hp.toMultiplicative φ ε ord t₀ ∧
        (∀ n j, cR n j = (((ε n (ord n j) : ℤˣ) : ℤ) : ℝ) •
          RelCWComplex.cellClass ℝ (id : X → X) (univ : Set X) n (p.comp (f.lift n (ord n j)))) ∧
        Determines hR ω ∧ (∀ n, N n ≠ 0 → n ∈ Finset.Iic m) ∧
        t = (SignType.sign (Torsion.signRefinedTorsion m _ cR hR) : F) * t₀ := by
  constructor
  · rintro ⟨f, N, ord, ε, cR, k, hR, hS, m, t₀, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨f, N, ord, ε, cR, k, hR, m, t₀, h1, h2, h3, ⟨hS, h4, h5⟩, h6, h7⟩
  · rintro ⟨f, N, ord, ε, cR, k, hR, m, t₀, h1, h2, h3, ⟨hS, h4, h5⟩, h6, h7⟩
    exact ⟨f, N, ord, ε, cR, k, hR, hS, m, t₀, h1, h2, h3, h4, h5, h6, h7⟩

end EulerTorsion

section Circle

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

/-- On the circle with one vertex and one edge the cellular class of the vertex corresponds to the
singular class of a point. -/
theorem corresponds_vertex (R : Type) [CommRing R]
    (f : C(Metric.closedBall (0 : Fin 0 → ℝ) 1, UnitAddCircle)) (hf : ∀ v, f v = 0) :
    Corresponds R 0 (cycleClass R _ 0 (RelCWComplex.cellClass R (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 0 f)) (pointClass R (0 : UnitAddCircle)) := by
  rw [← cycleClassEquiv_apply R _ (idCellularChainComplex_d R)]
  exact isCellularRepresentative_zero R f hf

/-- On the circle with one vertex and one edge the cellular class of the edge corresponds to the
fundamental class. -/
theorem corresponds_edge (R : Type) [CommRing R]
    (f : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, UnitAddCircle))
    (hf : ∀ v, f v = (((v.1 0 + 1) * 2⁻¹ : ℝ) : UnitAddCircle)) :
    Corresponds R 1 (cycleClass R _ 1 (RelCWComplex.cellClass R (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 1 f)) (fundamentalClass R) := by
  rw [← cycleClassEquiv_apply R _ (idCellularChainComplex_d R)]
  exact isCellularRepresentative_one R f hf

/-- The cellular class of the edge of the circle does not correspond to the opposite of the
fundamental class. -/
theorem not_corresponds_edge_neg
    (f : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, UnitAddCircle))
    (hf : ∀ v, f v = (((v.1 0 + 1) * 2⁻¹ : ℝ) : UnitAddCircle)) :
    ¬ Corresponds ℤ 1 (cycleClass ℤ _ 1 (RelCWComplex.cellClass ℤ
      (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 1 f))
        (-fundamentalClass ℤ) := by
  intro h
  obtain ⟨e, he⟩ := corresponds_linearEquiv (X := UnitAddCircle) ℤ 1
  have h1 := ((he _ _).1 h).symm.trans ((he _ _).1 (corresponds_edge ℤ f hf))
  have h2 := congrArg (homologyOneEquivOfRing ℤ) h1
  rw [map_neg, homologyOneEquivOfRing_fundamentalClass] at h2
  exact absurd h2 (by decide)

/-- **An orientation determined by cells.**  On the circle the graded basis formed by the class of
the vertex and the class of the edge determines the homology orientation of the class of a point
and the fundamental class. -/
theorem determines_circle (k k' : ℕ → ℕ)
    (h : ∀ n, Module.Basis (Fin (k n)) ℝ ((RelCWComplex.cellularChainComplexB ℝ
      (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle)).homology n))
    (f₀ : C(Metric.closedBall (0 : Fin 0 → ℝ) 1, UnitAddCircle)) (hf₀ : ∀ v, f₀ v = 0)
    (f₁ : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, UnitAddCircle))
    (hf₁ : ∀ v, f₁ v = (((v.1 0 + 1) * 2⁻¹ : ℝ) : UnitAddCircle))
    (h0 : ∀ j, h 0 j = cycleClass ℝ _ 0 (RelCWComplex.cellClass ℝ
      (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 0 f₀))
    (h1 : ∀ j, h 1 j = cycleClass ℝ _ 1 (RelCWComplex.cellClass ℝ
      (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 1 f₁))
    (hS : ∀ n, Module.Basis (Fin (k' n)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
    (hS0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (hS1 : ∀ j, hS 1 j = fundamentalClass ℝ) (ω : HomologyOrientation UnitAddCircle)
    (hω : ω.IsPositive hS) : Determines h ω ∧ ¬ Determines h (-ω) := by
  obtain ⟨S, ⟨hc, hd⟩, -⟩ := determines_iff h
  have e0 : ∀ j, S 0 j = pointClass ℝ (0 : UnitAddCircle) := fun j => by
    obtain ⟨e, he⟩ := corresponds_linearEquiv (X := UnitAddCircle) ℝ 0
    have h2 := hc 0 j
    rw [h0] at h2
    exact ((he _ _).1 h2).symm.trans ((he _ _).1 (corresponds_vertex ℝ f₀ hf₀))
  have e1 : ∀ j, S 1 j = fundamentalClass ℝ := fun j => by
    obtain ⟨e, he⟩ := corresponds_linearEquiv (X := UnitAddCircle) ℝ 1
    have h2 := hc 1 j
    rw [h1] at h2
    exact ((he _ _).1 h2).symm.trans ((he _ _).1 (corresponds_edge ℝ f₁ hf₁))
  have hk : ∀ n, k n = k' n := fun n => by
    have h3 := (Module.finrank_eq_card_basis (S n)).symm.trans (Module.finrank_eq_card_basis (hS n))
    simpa using h3
  obtain rfl : k = k' := funext hk
  have key : ω.IsPositive S := hω.of_apply_eq fun n j => by
    match n, j with
    | 0, j => rw [e0, hS0]
    | 1, j => rw [e1, hS1]
    | n + 2, j =>
      have := subsingleton_homology_add_two ℝ n
      exact Subsingleton.elim (α := (singularChainComplexB ℝ UnitAddCircle).homology (n + 2)) _ _
  exact ⟨(hd ω).2 key, fun h4 => key.not_neg ((hd _).1 h4)⟩

end Circle

end Published2.CellularHomology.Sanity
