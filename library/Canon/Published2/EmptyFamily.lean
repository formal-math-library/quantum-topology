import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.Box

/-!
# Empty families of bordisms

Over every family of intervals there is exactly one family of bordisms without points. These empty
families are the units for the disjoint union in the multi-simplicial spaces of bordisms.

* `Published2.EmptyFamily.bordism`: the empty families of bordisms.
* `Published2.EmptyFamily.structured`: the empty families with their tangential structure.
-/

open CategoryTheory Opposite Bundle HigherBord

namespace Published2.EmptyFamily

/-- The empty bordisms in the space of `n`-dimensional bordisms embedded in `ℝ^r × ℝ^d`: each family
of intervals in the `d` directions is sent to the family of bordisms with these intervals all of
whose members are empty. As a map out of the space of intervals, whose levels are contractible,
this is a point of the space of bordisms, and the unit for the disjoint union.

See more: calaque-scheimbauer-infinity-n-cobordisms p.52
Convention: all families of intervals are allowed; the distinguished object of the source is the value at the constant unit intervals. -/
def bordism (r n d : ℕ) : IntN d ⟶ PBordV r n d where
  app K :=
    { app := fun L => TypeCat.ofHom fun I => PBordSimplex.empty r n I
      naturality := fun _ _ _ => rfl }
  naturality K K' g := by
    ext L I : 4
    exact PBordSimplex.ext rfl (Set.empty_inter _).symm

variable {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The empty family of bordisms carries a tangential structure, whose graph is empty. -/
private theorem exists_graphInf_eq_empty (n : ℕ) {d l : ℕ} {k : Fin d → ℕ}
    (I : ∀ i : Fin d, IntSimplex (k i) l) :
    ∃ (r : ℕ) (σ : StrSimplex F E r n d k l), σ.I = I ∧ σ.graphInf = ∅ := by
  have h1 : IsEmpty (PBordSimplex.empty 0 n I).M := ⟨fun x => x.2⟩
  have h2 : IsEmpty (verticalBundle (PBordSimplex.empty 0 n I).M) := ⟨fun p => p.2.1⟩
  exact ⟨0, StrSimplex.ofContinuous (PBordSimplex.empty 0 n I) h1.elim
    continuous_of_discreteTopology (fun x => h1.elim x) continuous_of_discreteTopology, rfl,
    Set.range_eq_empty_iff.2 h2⟩

/-- The empty bordisms in the space of `n`-dimensional bordisms with a tangential structure: each
family of intervals is sent to the empty family of bordisms with these intervals and with the only
structure that it has. This is the unit for the disjoint union of bordisms with a structure.

See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.52
Convention: a tangential structure is a map to the base `X` of a vector bundle `E` with an isomorphism of the tangent bundle with the pullback of `E`. -/
def structured (n d : ℕ) : IntN d ⟶ PBordStr F E n d where
  app K :=
    { app := fun L => TypeCat.ofHom fun I => ⟨(I, ∅), exists_graphInf_eq_empty F E n I⟩
      naturality := fun _ _ _ => rfl }
  naturality K K' g := by
    ext L I : 4
    exact Subtype.ext (Prod.ext rfl (Set.empty_inter _).symm)

end Published2.EmptyFamily
