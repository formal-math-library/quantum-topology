import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal
import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal.Sanity
import Mathlib.Tactic.FinCases

universe u

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval Topology CompleteSegalSanity

namespace QT.Witnesses.AlgebraicTopology.SimplicialSpace.CompleteSegal

/-- The `(n + 1)`-simplex of `codiscrete T` with spine `E`: vertices `E 0 0, …, E n 0, E n 1`. -/
def spineSimplex {T : Type} {n : ℕ} (E : Fin (n + 1) → (codiscrete T) _⦋1⦌) :
    (codiscrete T) _⦋n + 1⦌ :=
  (Fin.snoc (α := fun _ => T) (fun j => (show Fin 2 → T from E j) 0)
    ((show Fin 2 → T from E (Fin.last n)) 1) : Fin (n + 1 + 1) → T)

/-- The vertices `0, …, n` of `spineSimplex E` are the sources of the spine edges. -/
theorem spineSimplex_castSucc {T : Type} {n : ℕ} (E : Fin (n + 1) → (codiscrete T) _⦋1⦌)
    (j : Fin (n + 1)) :
    (show Fin (n + 1 + 1) → T from spineSimplex E) j.castSucc = (show Fin 2 → T from E j) 0 := by
  simp [spineSimplex]

/-- The last vertex of `spineSimplex E` is the target of the last spine edge. -/
theorem spineSimplex_last {T : Type} {n : ℕ} (E : Fin (n + 1) → (codiscrete T) _⦋1⦌) :
    (show Fin (n + 1 + 1) → T from spineSimplex E) (Fin.last (n + 1)) =
      (show Fin 2 → T from E (Fin.last n)) 1 := by
  simp [spineSimplex]

/-- The nerve of the free-living isomorphism on `T` is a Segal space: the Segal map
`X_{n+1} → X₁ ×_{X₀} ⋯ ×_{X₀} X₁` is the bijection `s ↦ (s(0)s(1), s(1)s(2), …)`. -/
theorem isSegalSpace_codiscrete (T : Type) : (codiscrete T).IsSegalSpace := by
  have : ∀ n, DiscreteTopology ((codiscrete T).obj n) := fun _ => ⟨rfl⟩
  refine isSegalSpace_of_bijective _ fun n => ⟨fun s t hst => ?_, fun e => ?_⟩
  · have h := congrArg (fun w => w.1.1) hst
    funext j
    induction j using Fin.lastCases with
    | last => exact congrFun (congrFun h (Fin.last n)) 1
    | cast i => exact congrFun (congrFun h i) 0
  · obtain ⟨⟨E, P⟩, hE⟩ := e
    have hc : ∀ i t, P i t = P i 0 := fun i t =>
      PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) (P i).continuous
    have hm : ∀ i : Fin n,
        (show Fin 2 → T from E i.castSucc) 1 = (show Fin 2 → T from E i.succ) 0 := fun i =>
      congrArg (fun w : (codiscrete T) _⦋0⦌ => (show Fin 1 → T from w) 0)
        ((hE i).1.symm.trans ((hc i 1).symm.trans (hE i).2))
    have h1 : (fun i => (codiscrete T).map (mkOfSucc i).op (spineSimplex E)) = E := by
      funext i
      funext k
      fin_cases k
      · exact spineSimplex_castSucc E i
      · induction i using Fin.lastCases with
        | last => exact spineSimplex_last E
        | cast m => exact (spineSimplex_castSucc E m.succ).trans (hm m).symm
    refine ⟨spineSimplex E, Subtype.ext (Prod.ext h1 ?_)⟩
    funext i
    ext t
    show (codiscrete T).δ 0 ((codiscrete T).map (mkOfSucc i.castSucc).op (spineSimplex E)) = P i t
    rw [hc i t, (hE i).1]
    exact congrArg (fun F => (codiscrete T).δ 0 (F i.castSucc)) h1

/-- Every point of `Map(x, y)` in the codiscrete nerve has endpoints `(x, y)`: paths in the
discrete `X₀ × X₀` are constant. -/
theorem mappingSpace_endpoints {T : Type} {x y : (codiscrete T) _⦋0⦌}
    (w : (codiscrete T).MappingSpace x y) :
    ((codiscrete T).δ 1 w.1.2.1, (codiscrete T).δ 0 w.1.2.1) = (x, y) := by
  have : DiscreteTopology ((codiscrete T) _⦋0⦌) := ⟨rfl⟩
  have hc : w.1.1 0 = w.1.1 1 :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) w.1.1.continuous
  exact w.2.1.symm.trans (hc.trans w.2.2)

/-- Mapping spaces of the codiscrete nerve are points: the path is constant at `(x, y)` and the
edge is `(x, y)`. -/
instance subsingleton_mappingSpace {T : Type} (x y : (codiscrete T) _⦋0⦌) :
    Subsingleton ((codiscrete T).MappingSpace x y) := by
  have : DiscreteTopology ((codiscrete T) _⦋0⦌) := ⟨rfl⟩
  refine ⟨fun p q => Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_)
    (Prod.ext ?_ (Subsingleton.elim (α := PUnit) _ _)))⟩
  · calc p.1.1 t = p.1.1 1 :=
          PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) p.1.1.continuous
      _ = (x, y) := p.2.2
      _ = q.1.1 1 := q.2.2.symm
      _ = q.1.1 t :=
          PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) q.1.1.continuous
  · have hp := mappingSpace_endpoints p
    have hq := mappingSpace_endpoints q
    funext k
    fin_cases k
    · exact (congrArg (fun z => (show Fin 1 → T from z.1) 0) hp).trans
        (congrArg (fun z => (show Fin 1 → T from z.1) 0) hq).symm
    · exact (congrArg (fun z => (show Fin 1 → T from z.2) 0) hp).trans
        (congrArg (fun z => (show Fin 1 → T from z.2) 0) hq).symm

/-- The point of `Map(x, y)` in the codiscrete nerve: the edge `(x, y)` with the constant path. -/
def mappingPoint {T : Type} (x y : (codiscrete T) _⦋0⦌) : (codiscrete T).MappingSpace x y :=
  ContinuousMap.toHomotopyPullback _ _
    ⟨((![(show Fin 1 → T from x) 0, (show Fin 1 → T from y) 0] : Fin 2 → T), PUnit.unit),
      Prod.ext (funext fun k => by fin_cases k; rfl) (funext fun k => by fin_cases k; rfl)⟩

/-- Mapping spaces of the point are points. -/
instance subsingleton_mappingSpace_point (x y : point _⦋0⦌) :
    Subsingleton (point.MappingSpace x y) :=
  ⟨fun _ _ => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => Prod.ext
    (Subsingleton.elim (α := PUnit) _ _) (Subsingleton.elim (α := PUnit) _ _))
    (Prod.ext (Subsingleton.elim (α := PUnit) _ _) (Subsingleton.elim (α := PUnit) _ _)))⟩

/-- The collapse `codiscrete T ⟶ point`, levelwise the discrete map to `PUnit`. -/
def toPoint (T : Type) : codiscrete T ⟶ point where
  app _ := TopCat.discrete.map (TypeCat.ofHom fun _ => PUnit.unit)
  naturality _ _ _ := TopCat.ext fun _ => Subsingleton.elim (α := PUnit) _ _

/-- The collapse to the point is a Dwyer–Kan equivalence: every mapping space of either side is
a point, and the object of `point` is reached by the identity edge from the image of `t`. -/
theorem isDwyerKanEquivalence_toPoint (T : Type) (t : T) :
    SimplicialObject.IsDwyerKanEquivalence (toPoint T) := by
  refine ⟨fun x y => weakHomotopyEquivalences_of_bijective _
    ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨mappingPoint x y, Subsingleton.elim _ _⟩⟩,
    fun y => ⟨fun _ => t, point.σ 0 y, isInvertible_σ _ _,
      CompleteSegalSanity.joined_of_eq (Subsingleton.elim (α := PUnit) _ _),
      CompleteSegalSanity.joined_of_eq (Subsingleton.elim (α := PUnit) _ _)⟩⟩

/-- The completion of the nerve of the free-living isomorphism `0 ≅ 1` (`codiscrete Bool`, a
Segal space which is not complete, `CompleteSegalSanity.not_isComplete_codiscrete`) is the
point: `toPoint Bool` is a Dwyer–Kan equivalence onto the complete Segal space `point`.
See more: Lurie, On the classification of topological field theories, Remark 2.1.24 (the completion
of a Segal space which is not complete); see also "... theory", §14 (the nerve of the walking
isomorphism completes to a point). -/
def codiscreteCompletion : (codiscrete Bool).Completion (isSegalSpace_codiscrete Bool) where
  obj := point
  isCompleteSegalSpace := isCompleteSegalSpace_point
  map := toPoint Bool
  isDwyerKanEquivalence := isDwyerKanEquivalence_toPoint Bool false

end QT.Witnesses.AlgebraicTopology.SimplicialSpace.CompleteSegal
