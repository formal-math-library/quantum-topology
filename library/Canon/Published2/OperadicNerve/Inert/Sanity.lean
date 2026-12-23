import Canon.Lemmas.InfinityCat.OperadicNerveMember
import Canon.Lemmas.InfinityCat.OperadicNerveUnion
import Canon.Published2.OperadicNerve.Inert

/-!
# Tests for inert morphisms
-/

namespace Published2.OperadicNerveSanity

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Published2.OperadicNerve

/-! ### Inert maps of pointed finite sets -/

section Maps

variable {m n k : FinPtd.{u}}

/-- An inert map is given by an injective map in the other direction, which sends each element other
than the base point to its only preimage. -/
theorem isInert_iff (f : m ⟶ n) :
    IsInert f ↔ ∃ β : Fin n.card ↪ Fin m.card, ∀ i j, f i = some j ↔ β j = i := by
  constructor
  · intro h
    choose β hβ hβ' using h
    refine ⟨⟨β, fun j j' h => ?_⟩, fun i j => ⟨fun h => (hβ' j i h).symm, ?_⟩⟩
    · exact Option.some_injective _ ((hβ j).symm.trans ((congrArg f h).trans (hβ j')))
    · rintro rfl
      exact hβ j
  · rintro ⟨β, hβ⟩ j
    exact ⟨β j, (hβ _ j).2 rfl, fun i hi => ((hβ i j).1 hi).symm⟩

/-- The identity is inert. -/
theorem isInert_id (m : FinPtd.{u}) : IsInert (𝟙 m) :=
  fun j => ⟨j, rfl, fun _ h => Option.some_injective _ h⟩

/-- A composite of inert maps is inert. -/
theorem isInert_comp {f : m ⟶ n} {g : n ⟶ k} (hf : IsInert f) (hg : IsInert g) :
    IsInert (f ≫ g) := by
  obtain ⟨β, hβ⟩ := (isInert_iff f).1 hf
  obtain ⟨γ, hγ⟩ := (isInert_iff g).1 hg
  refine (isInert_iff _).2 ⟨γ.trans β, fun i j => ?_⟩
  refine Option.bind_eq_some_iff.trans ⟨?_, ?_⟩
  · rintro ⟨a, ha, hj⟩
    exact (congrArg β ((hγ a j).1 hj)).trans ((hβ i a).1 ha)
  · exact fun h => ⟨γ j, (hβ i _).2 h, (hγ _ j).2 rfl⟩

/-- The map from two elements to one that sends the first to the base point is inert. -/
theorem isInert_forget : IsInert (m := .of 2) (n := .of 1) ![none, some 0] := by
  unfold IsInert FinPtd.IsInert ExistsUnique
  decide

/-- The map from two elements to one that sends both to the element is not inert. -/
theorem not_isInert_fold : ¬ IsInert (m := .of 2) (n := .of 1) ![some 0, some 0] := by
  unfold IsInert FinPtd.IsInert ExistsUnique
  decide

/-- The map from one element to two that leaves out an element is not inert. -/
theorem not_isInert_incl : ¬ IsInert (m := .of 1) (n := .of 2) ![some 0] := by
  unfold IsInert FinPtd.IsInert ExistsUnique
  decide

end Maps

/-! ### Inert morphisms of families -/

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (X : Fam U hC) {n : ℕ} (β : Fin n ↪ Fin X.1)

/-- The member `X (β j)` is sent to the member `j` by the identity. -/
theorem inert_apply (j : Fin n) : (inert X β).1 (β j) = Sum.inr ⟨j, 𝟙 (X.2 (β j))⟩ := by
  refine (dif_pos ⟨j, rfl⟩).trans ?_
  have h (j') (h : β j' = β j) : (Sum.inr ⟨j', eqToHom (congrArg X.2 h.symm)⟩ :
      Fam.Component X (⟨n, fun j => X.2 (β j)⟩ : Fam U hC) (β j)) = Sum.inr ⟨j, 𝟙 _⟩ := by
    obtain rfl := β.injective h
    rfl
  exact h _ (β.left_inv_of_invOfMemRange ⟨β j, j, rfl⟩)

/-- The other members are discarded. -/
theorem inert_apply_of_notMem {i : Fin X.1} (hi : i ∉ Set.range β) :
    (inert X β).1 i = Sum.inl PUnit.unit :=
  dif_neg hi

/-- The map of pointed sets beneath an inert morphism. -/
theorem index_inert_eq_some_iff (i : Fin X.1) (j : Fin n) :
    Fam.Hom.index (inert X β) i = some j ↔ β j = i := by
  by_cases hi : i ∈ Set.range β
  · obtain ⟨j', rfl⟩ := hi
    rw [Fam.Hom.index_of_eq_inr _ (inert_apply X β j'), Option.some_inj, β.injective.eq_iff, eq_comm]
  · rw [Fam.Hom.index_of_eq_inl _ (inert_apply_of_notMem X β hi)]
    exact ⟨(nomatch ·), fun h => absurd ⟨j, h⟩ hi⟩

/-- An inert morphism lies over an inert map of pointed sets. -/
theorem isInert_map_inert : IsInert ((Fam.indexFunctor U hC).map (inert X β)) :=
  (isInert_iff _).2 ⟨β, index_inert_eq_some_iff X β⟩

/-- To pick every member, in the given order, is the identity. -/
theorem inert_refl : inert X (.refl _) = 𝟙 X :=
  Subtype.ext (funext fun i => inert_apply X (.refl _) i)

/-- To pick a single member is the morphism that exhibits the spaces of morphisms as products. -/
theorem inert_single (i : Fin X.1) :
    inert X ⟨fun _ : Fin 1 => i, Function.injective_of_subsingleton _⟩ = Fam.memberHom X i := by
  refine Subtype.ext (funext fun k => ?_)
  by_cases hk : k = i
  · subst hk
    exact (inert_apply X _ 0).trans (Fam.memberHom_apply_self X k).symm
  · exact (inert_apply_of_notMem X _ fun ⟨_, h⟩ => hk h.symm).trans
      (Fam.memberHom_apply_of_ne X hk).symm

/-- A morphism to a family is determined by its composites with the inert morphisms that pick one
member. -/
theorem hom_ext {Y : Fam U hC} {f g : Y ⟶ X}
    (h : ∀ i, f ≫ inert X ⟨fun _ : Fin 1 => i, Function.injective_of_subsingleton _⟩ =
      g ≫ inert X ⟨fun _ : Fin 1 => i, Function.injective_of_subsingleton _⟩) : f = g :=
  Fam.hom_ext_memberHom f g fun i => inert_single X i ▸ h i

include hC in
/-- An object is the disjoint union of one isomorphic object. -/
theorem isDisjointUnion_of_isIso {ι : Type} {M : ι → C} {S : C} (inc : ∀ i, M i ⟶ S) (a : ι)
    (ha : ∀ i, i = a) [IsIso (inc a)] : IsDisjointUnion U M S inc := by
  have hinc : Function.Bijective (U.map (inc a)) := bijective_map_iso (asIso (inc a))
  refine ⟨fun i => ha i ▸ hinc.1, fun i j h => absurd ((ha i).trans (ha j).symm) h, ?_, fun Z => ?_,
    fun Z f _ _ => ⟨inv (inc a) ≫ f a, fun i => ?_⟩⟩
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨a, hinc.2 x⟩
  · have h : Continuous fun F : ∀ i, M i ⟶ Z => inv (inc a) ≫ F a :=
      (continuous_precomp hC (inv (inc a)) Z).comp (continuous_apply a)
    exact Function.LeftInverse.isEmbedding (fun g => IsIso.inv_hom_id_assoc _ g) h
      (continuous_pi fun i => continuous_precomp hC (inc i) Z)
  · obtain rfl := ha i
    exact IsIso.hom_inv_id_assoc _ _

/-- The inert morphisms give coCartesian edges of the operadic nerve. -/
theorem isCoCartesianEdge_edge_inert : IsCoCartesianEdge (proj U hC) (edge (inert X β)) := by
  refine isCoCartesianEdge_edge_of_forall_isDisjointUnion _ fun j inc hinc => ?_
  let a : {i // Fam.Hom.index (inert X β) i = some j} :=
    ⟨β j, (index_inert_eq_some_iff X β _ j).2 rfl⟩
  have h : inc a = 𝟙 (X.2 (β j)) :=
    eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((hinc a).symm.trans (inert_apply X β j)))).2
  have : IsIso (inc a) := h ▸ IsIso.id _
  exact isDisjointUnion_of_isIso (hC := hC) inc a fun i =>
    Subtype.ext ((index_inert_eq_some_iff X β _ j).1 i.2).symm

end Published2.OperadicNerveSanity
