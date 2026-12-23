/-
Mapping spaces of closed manifolds into π-finite spaces: proofs.
-/
import Canon.Topology.Homotopy.HomotopyCardinality.Statements
import Canon.Lemmas.HomotopyFinite.NeighbourhoodExtension
import Canon.Lemmas.HomotopyFinite.RetractFinite
import Canon.Lemmas.HomotopyFinite.Weight
import Canon.Lemmas.TopManifold.Closed

/-!
# Mapping spaces into π-finite spaces: proofs

A closed manifold is a retract of a finite grid complex, so its mapping space into a π-finite
space is π-finite by the counting of extensions over the cells.
-/

open scoped ContinuousMap Topology

namespace Topology

universe u v

/-- For a locally compact domain the homotopy classes of maps are the path components of the
mapping space. -/
theorem zerothHomotopy_mk_eq_of_homotopic {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S]
    {X : Type v} [TopologicalSpace X] {f g : C(S, X)} :
    (Quotient.mk (pathSetoid C(S, X)) f = Quotient.mk (pathSetoid C(S, X)) g) ↔ f.Homotopic g := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨γ⟩
    exact ⟨⟨γ.toContinuousMap.uncurry, fun x => DFunLike.congr_fun γ.source x,
      fun x => DFunLike.congr_fun γ.target x⟩⟩
  · rintro ⟨H⟩
    exact ⟨⟨H.toContinuousMap.curry, ContinuousMap.ext H.apply_zero,
      ContinuousMap.ext H.apply_one⟩⟩

/-- The homotopy cardinality of a mapping space of a closed manifold into a π-finite space is
well defined.

Route: the source gives no proof beyond a spectral sequence remark, and none is used. A closed
manifold is a retract of a finite cubical complex
(`HomotopyFinite.exists_retract_gridComplex_euclidean`), and the homotopy groups of the mapping
space are bounded cell by cell by those of `X` (`HomotopyFinite.hasFiniteTotalHomotopy_of_retract`,
through `HomotopyFinite.exists_finite_classes` and `HomotopyFinite.homotopicOn_of_subsingleton`);
the CW hypothesis is not needed. Finiteness of the factors and invariance of the weight are
`HomotopyFinite.finite_setOf_card_ne_one` and `HomotopyFinite.homotopyWeight_eq_of_joined`. -/
theorem hasFiniteTotalHomotopy_continuousMap_proved (n : ℕ) (M : Type u) [TopologicalSpace M]
    (hM : TopManifold.IsClosedManifold n M)
    (X : Type v) [TopologicalSpace X] (hX : HasFiniteTotalHomotopy X)
    (_hCW : HasCWHomotopyType X) :
    (∀ (Y : Type (max u v)) [TopologicalSpace Y], HasFiniteTotalHomotopy Y →
      ∀ y : Y, {i : ℕ | Nat.card (π_ (i + 1) Y y) ≠ 1}.Finite ∧
        ∀ y' : Y, Joined y y' → homotopyWeight Y y = homotopyWeight Y y') ∧
      HasFiniteTotalHomotopy C(M, X) := by
  refine ⟨fun Y _ hY y => ⟨HomotopyFinite.finite_setOf_card_ne_one hY y,
    fun y' h => HomotopyFinite.homotopyWeight_eq_of_joined h⟩, ?_⟩
  obtain ⟨_, _, ⟨_⟩⟩ := TopManifold.isClosedManifold_iff_nonempty_chartedSpace.1 hM
  obtain ⟨N, K, hK, e, r, hre⟩ := HomotopyFinite.exists_retract_gridComplex_euclidean M n
  exact HomotopyFinite.hasFiniteTotalHomotopy_of_retract hK e r hre hX

/-- The state spaces of Quinn's finite total homotopy theory are finite dimensional.

Route: the source treats `X = BΓ` through bundles on a compact manifold; here finiteness of the
components is the degree zero case of `HomotopyFinite.hasFiniteTotalHomotopy_of_retract`, with
`HomotopyFinite.exists_retract_gridComplex_euclidean`, and homotopy classes are the components by
currying (`Topology.zerothHomotopy_mk_eq_of_homotopic`). -/
theorem finite_zerothHomotopy_continuousMap_proved (n : ℕ) (_hn : 1 ≤ n) (S : Type u)
    [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) S]
    (X : Type v) [TopologicalSpace X] (hX : HasFiniteTotalHomotopy X) :
    Finite (ZerothHomotopy C(S, X)) ∧
      Finite (Quot (ContinuousMap.Homotopic : C(S, X) → C(S, X) → Prop)) ∧
      FiniteDimensional ℂ (ZerothHomotopy C(S, X) → ℂ) ∧
      Module.finrank ℂ (ZerothHomotopy C(S, X) → ℂ) = Nat.card (ZerothHomotopy C(S, X)) := by
  obtain ⟨N, K, hK, e, r, hre⟩ :=
    HomotopyFinite.exists_retract_gridComplex_euclidean S (n - 1)
  obtain ⟨d, hd⟩ := HomotopyFinite.hasFiniteTotalHomotopy_of_retract hK e r hre hX
  have hfin := hd.finite_zerothHomotopy
  refine ⟨hfin, ?_, inferInstance, ?_⟩
  · refine Finite.of_surjective (fun c : ZerothHomotopy C(S, X) => Quot.mk _ c.out) ?_
    rintro ⟨f⟩
    exact ⟨Quotient.mk _ f, Quot.sound
      (zerothHomotopy_mk_eq_of_homotopic.1 (Quotient.out_eq (Quotient.mk (pathSetoid _) f)))⟩
  · have := Fintype.ofFinite (ZerothHomotopy C(S, X))
    rw [Module.finrank_pi, Nat.card_eq_fintype_card]

end Topology
