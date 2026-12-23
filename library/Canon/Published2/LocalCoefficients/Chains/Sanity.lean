import Canon.AlgebraicTopology.LocalCoefficients.FlatSection
import Canon.Lemmas.Links2.LocalCoefficients.RankOne
import Canon.Lemmas.Links2.LocalCoefficients.UniversalCover
import Canon.Lemmas.TwistedAlexander.Circle
import Canon.Published2.LocalCoefficients.Chains
import Canon.Published2.LocalCoefficients.LocalSystem.Sanity

/-!
# Tests for singular chains with local coefficients

* the boundary of a boundary is zero, and the differential of the chain complex is the boundary;
* the boundary of a path with a coefficient, and the boundary for a system of rank one;
* for a path-connected space the homology is the homology of the chains of the universal cover with
  coefficients in the fibre, modulo the fundamental group (Davis and Kirk, Theorem 5.8);
* on the circle, with a unit `a` as monodromy, the homology of degree zero is `R / (a - 1)`; for the
  integers with the sign it is `ℤ / 2`.
-/

namespace Published2.LocalCoefficients.Tests

universe u v w

open CategoryTheory

section General

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- The boundary of a boundary is zero. -/
theorem boundary_boundary (n : ℕ) (c : Chain L (n + 2)) : boundary L n (boundary L (n + 1) c) = 0 :=
  LinearMap.congr_fun (boundary_comp_boundary L n) c

/-- The differential of the chain complex is the boundary. -/
theorem chainComplex_d (n : ℕ) :
    (chainComplex L).d (n + 1) n = ModuleCat.ofHom (boundary L n) :=
  ChainComplex.of_d (fun n => ModuleCat.of R (Chain L n)) (fun n => ModuleCat.ofHom (boundary L n)) n

/-- Every `0`-chain is a cycle. -/
theorem cycles_zero : cycles L 0 = ⊤ :=
  rfl

/-- A chain of positive degree is a cycle exactly when its boundary is zero. -/
theorem mem_cycles_succ (n : ℕ) (c : Chain L (n + 1)) :
    c ∈ cycles L (n + 1) ↔ boundary L n c = 0 :=
  LinearMap.mem_ker

open scoped Classical in
/-- The boundary of a singular simplex of dimension one with a coefficient `a` is its end, with the
transport of `a` along the simplex, minus its beginning, with the coefficient `a`. -/
theorem boundary_edge (σ : C(stdSimplex ℝ (Fin 2), X)) (a : L.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    boundary L 0 (DFinsupp.single σ a) =
      DFinsupp.single (.const _ (σ (stdSimplex.vertex 1)))
        (transport L σ (stdSimplex.vertex 0) (stdSimplex.vertex 1) a) -
      DFinsupp.single (.const _ (σ (stdSimplex.vertex 0))) a := by
  have h (i : Fin 2) : simplexMap i.succAbove = .const _ (stdSimplex.vertex (i.succAbove 0)) :=
    ContinuousMap.ext fun x => by
      rw [Subsingleton.elim x (stdSimplex.vertex 0)]
      exact stdSimplex.map_vertex _ _
  have h₁ := along_single L (m := 0) (.const _ (stdSimplex.vertex 1)) σ a
  have h₀ := along_single L (m := 0) (.const _ (stdSimplex.vertex 0)) σ a
  rw [boundary_apply, Fin.sum_univ_two, h, h]
  refine (congrArg₂ (· + ·) ((one_smul ℤ _).trans h₁) (congrArg ((-1 : ℤ) ^ 1 • ·) h₀)).trans ?_
  rw [pow_one, neg_one_smul, ← sub_eq_add_neg]
  exact congrArg (fun b => _ - (DFinsupp.single (.const _ (σ (stdSimplex.vertex 0))) b : Chain L 0))
    (LinearMap.congr_fun (transport_self (L := L) σ (stdSimplex.vertex 0)) a)

open scoped Classical in
/-- For a system of rank one, given by units, the boundary of a simplex is the usual one but for the
face opposite to the vertex `0`, whose coefficient is multiplied by the unit of the edge from the
vertex `0` to the vertex `1`. -/
theorem boundary_ofUnits (χ : FundamentalGroupoid X ⥤ SingleObj Rˣ) {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) (a : R) :
    boundary (ofUnits χ) n (DFinsupp.single σ a) =
      DFinsupp.single (σ.comp (simplexMap (Fin.succAbove 0)))
        ((unitAlong χ σ (stdSimplex.vertex 0) (stdSimplex.vertex 1) : R) * a : R) +
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i + 1 : ℕ) •
        (DFinsupp.single (σ.comp (simplexMap i.succ.succAbove)) a : Chain (ofUnits χ) n) :=
  boundary_ofUnits_single χ σ a

/-- The boundary is the operator `_root_.LocalCoefficients.boundary` of the library. -/
theorem boundary_eq (L : LocalSystem.{u, v, v} R X) (n : ℕ) :
    boundary L n = _root_.LocalCoefficients.boundary L n := by
  classical
  refine DFinsupp.lhom_ext fun σ a => ?_
  rw [boundary_apply, _root_.LocalCoefficients.boundary]
  refine .trans ?_ (DFinsupp.lsum_single (M := fun σ : C(stdSimplex ℝ (Fin (n + 2)), X) =>
    L.obj ⟨σ (stdSimplex.vertex 0)⟩) R _ σ a).symm
  refine .trans ?_ (LinearMap.sum_apply _ _ _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [along_single, ← map_eq_transport σ (PathConnectedSpace.somePath _ _)]
  refine (Int.cast_smul_eq_zsmul R _ _).symm.trans ?_
  rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

end General

section Homology

/-- For a path-connected space the homology of the chain complex is the homology with local
coefficients in the fibre over the base point, defined by the chains of the universal cover. -/
theorem nonempty_homology_iso {R X : Type u} [CommRing R] [TopologicalSpace X] [PathConnectedSpace X]
    (L : LocalSystem.{u, u, u} R X) (x₀ : X) (n : ℕ) :
    Nonempty ((chainComplex L).homology n ≅
      AlgebraicTopology.localCoefficientHomology R X x₀ (fibreRep L x₀) n) :=
  ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso (universalCoverIso L x₀).symm⟩

/-- For a system of rank one on the circle on which the positive loop acts by the unit `a`, the
homology of degree zero is `R / (a - 1)`. -/
theorem nonempty_circle_homology_zero {R : Type} [CommRing R]
    (χ : FundamentalGroupoid Circle ⥤ SingleObj Rˣ) (z : Circle) (a : Rˣ)
    (ha : χ.map (Circle.positiveGenerator z) = a) :
    Nonempty ((R ⧸ Ideal.span {(a : R) - 1}) ≃ₗ[R] (chainComplex (ofUnits χ)).homology 0) := by
  obtain ⟨e⟩ := nonempty_homology_iso (ofUnits χ) z 0
  exact ⟨(AlgebraicTopology.quotientSpanEquivCircleTwistedHomologyZero z (fibreRep (ofUnits χ) z)
    (LinearEquiv.refl R R) a fun (x : R) => congrArg (fun u : Rˣ => (u : R) * x) ha).trans
      e.symm.toLinearEquiv⟩

/-- There is a system on the circle with the integers as fibres, on which the positive loop acts by
the sign, so that the homology of degree zero is `ℤ / 2`. -/
theorem exists_circle_homology_zero_equiv : ∃ χ : FundamentalGroupoid Circle ⥤ SingleObj ℤˣ,
    Nonempty ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ≃ₗ[ℤ] (chainComplex (ofUnits χ)).homology 0) := by
  obtain ⟨χ, hχ⟩ := exists_map_eq 1
    ((zpowersHom ℤˣ (-1)).comp (Circle.fundamentalGroupEquiv 1).toMonoidHom)
  obtain ⟨e⟩ := nonempty_circle_homology_zero χ 1 (-1) <| (hχ _).trans <| by
    change zpowersHom ℤˣ (-1) (Circle.fundamentalGroupEquiv _ _) = -1
    rw [Circle.fundamentalGroupEquiv_positiveGenerator]
    rfl
  have h : Ideal.span {(((-1 : ℤˣ) : ℤ)) - 1} = Ideal.span {(2 : ℤ)} := by
    rw [← Ideal.span_singleton_neg]
    norm_num
  exact ⟨χ, ⟨(Submodule.quotEquivOfEq _ _ h.symm).trans e⟩⟩

end Homology

end Published2.LocalCoefficients.Tests
