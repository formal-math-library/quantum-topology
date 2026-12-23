import Canon.BarNatan.Cob3
import Canon.BarNatan.ElementaryCobordism
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.BarNatan.CompSearch
import Canon.Lemmas.BarNatan.IntervalGeneration
import Canon.Published3.Frobenius.TwoCob
import Canon.Topology.Knot.Khovanov.TangleOneOne.DisjointUnionAction

/-!
# Tests for the category of two-dimensional cobordisms

* The category is a skeleton of the monoidal category `Cob³(∅)` of all collections of circles.
* The circle is a commutative Frobenius object, with the discs and the pairs of pants for its
  structure maps.
* The twist of two circles is not the identity.
* The endomorphisms of the empty collection are the closed surfaces. They form the free commutative
  monoid on the connected ones, of which there is one for every genus.
-/

namespace Published3.Frobenius.TwoCobTests

open CategoryTheory MonoidalCategory BarNatan

open BarNatan.Smoothing (circles)

/-! ### The skeleton -/

/-- The collections of numbered circles among all collections of circles. -/
def toCob3 : TwoCob ⥤ Cob3 0 :=
  inducedFunctor _

/-- Every collection of circles can be numbered. -/
instance : toCob3.EssSurj where
  mem_essImage O :=
    let e : (Cob3.smoothing O).Iso (circles (Fintype.card (Cob3.smoothing O).Loop)) :=
      Smoothing.circlesIso (Fintype.equivFin _)
    ⟨.of (Fintype.card (Cob3.smoothing O).Loop), ⟨{
      hom := Cob3.homMk (Cobordism.ofIso e.symm)
      inv := Cob3.homMk (Cobordism.ofIso e)
      hom_inv_id := Cobordism.ofIso_symm_comp_ofIso e
      inv_hom_id := Cobordism.ofIso_comp_ofIso_symm e }⟩⟩

/-- The inclusion is an equivalence. -/
instance : toCob3.IsEquivalence where
  faithful := InducedCategory.faithful _
  full := InducedCategory.full _

/-- The numbers of the circles in a disjoint union of three collections. -/
theorem ofIso_numberUnion_assoc (a b c : ℕ) :
    ((Cobordism.ofIso (numberUnion a b)).disjointUnion (Cobordism.id (circles c))).comp
        ((Cobordism.ofIso (numberUnion (b + a) c)).comp
          (Cobordism.ofIso (renumber (finCongr (Nat.add_assoc c b a).symm)))) =
      (Cobordism.ofIso (Smoothing.unionAssoc _ _ _)).comp
        (((Cobordism.id (circles a)).disjointUnion (Cobordism.ofIso (numberUnion b c))).comp
          (Cobordism.ofIso (numberUnion a (c + b)))) := by
  rw [← Cobordism.ofIso_refl, ← Cobordism.ofIso_refl]
  simp only [Cobordism.ofIso_disjointUnion, Cobordism.ofIso_trans]
  exact congrArg Cobordism.ofIso (unionAssoc_trans a b c).symm

/-- The numbers of the circles in a disjoint union with the empty collection. -/
theorem ofIso_emptyUnion (a : ℕ) : Cobordism.ofIso (Smoothing.emptyUnion (circles a)) =
    ((Cobordism.id (circles 0)).disjointUnion (Cobordism.id (circles a))).comp
      ((Cobordism.ofIso (numberUnion 0 a)).comp
        (Cobordism.ofIso (renumber (Equiv.refl (Fin a))))) := by
  rw [Cobordism.disjointUnion_id, Cobordism.id_comp, Cobordism.ofIso_trans]
  refine congrArg Cobordism.ofIso (iso_circles_ext fun i => ?_)
  rcases i with i | i
  · exact Fin.elim0 i
  · exact (Nat.zero_add _).symm

/-- The numbers of the circles in a disjoint union with the empty collection. -/
theorem ofIso_unionEmpty (a : ℕ) : Cobordism.ofIso (Smoothing.unionEmpty (circles a)) =
    ((Cobordism.id (circles a)).disjointUnion (Cobordism.id (circles 0))).comp
      ((Cobordism.ofIso (numberUnion a 0)).comp
        (Cobordism.ofIso (renumber (finCongr (Nat.zero_add a))))) := by
  rw [Cobordism.disjointUnion_id, Cobordism.id_comp, Cobordism.ofIso_trans]
  refine congrArg Cobordism.ofIso (iso_circles_ext fun i => ?_)
  rcases i with i | i
  · rfl
  · exact Fin.elim0 i

/-- The disjoint union of numbered circles is that of `Cob³(∅)`. -/
instance : toCob3.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso l m := Cob3.isoOfRename (numberUnion l.card m.card)
      μIso_hom_natural_left _ _ := (Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ rfl).symm
      μIso_hom_natural_right _ _ := (Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ rfl).symm
      associativity l m n := ofIso_numberUnion_assoc l.card m.card n.card
      left_unitality n := ofIso_emptyUnion n.card
      right_unitality n := ofIso_unionEmpty n.card }

/-- If a cobordism can be undone, every ingoing circle is on a component with an outgoing one. -/
theorem exists_rel_of_comp_eq_id {l m : ℕ} {S : Cobordism (circles l) (circles m)}
    {T : Cobordism (circles m) (circles l)} (h : S.comp T = Cobordism.id _) (i : Fin l) :
    ∃ j : Fin m, S.rel.r (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) := by
  by_contra! hj
  let K (z : Cobordism.Mid (circles l) (circles m) (circles l)) : Prop :=
    ∃ k : Fin l, z = Sum.inr (Sum.inl k) ∧ S.rel.r (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl k))
  have step : ∀ x y, S.glueAdj T x y → K x → K y := by
    rintro _ y (⟨p, hp, q, hq, e⟩ | ⟨p, hp, -⟩) ⟨k, rfl, hk⟩
    · obtain rfl : _ = p := Option.some_injective _ hp
      rcases y with y | y | y | y
      · exact y.elim0
      · obtain rfl : _ = q := Option.some_injective _ hq
        exact ⟨y, rfl, S.rel.trans hk e⟩
      · obtain rfl : _ = q := Option.some_injective _ hq
        exact absurd (S.rel.trans hk e) (hj y)
      · cases hq
    · cases hp
  have key : ∀ x y, (S.glue T).r x y → (K x ↔ K y) := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      exact ⟨step x y h, step y x (S.glueAdj_symm T x y h)⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂
  have h' : (S.comp T).rel.r (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr i)) := by
    rw [h]
    rfl
  obtain ⟨k, hk, -⟩ := (key _ _ h').1 ⟨i, rfl, S.rel.refl _⟩
  cases Sum.inr_injective hk

/-- If a cobordism can be undone, there are at least as many outgoing circles as ingoing ones. -/
theorem le_of_comp_eq_id {l m : ℕ} {S : Cobordism (circles l) (circles m)}
    {T : Cobordism (circles m) (circles l)} (h : S.comp T = Cobordism.id _) : l ≤ m := by
  choose f hf using exists_rel_of_comp_eq_id h
  have hi : Function.Injective f := fun i j hij => by
    have h' : (S.comp T).rel.r (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) :=
      Cobordism.glue_lowPort S T (q := Sum.inr (Sum.inl j))
        (S.rel.trans (hf i) (hij ▸ S.rel.symm (hf j)))
    rw [h] at h'
    exact Sum.inl_injective (Sum.inr_injective h')
  simpa using Fintype.card_le_of_injective f hi

/-- Isomorphic objects are equal. -/
theorem skeletal : Skeletal TwoCob := fun _ _ ⟨e⟩ =>
  le_antisymm (α := ℕ) (le_of_comp_eq_id (congrArg TwoCob.cob e.hom_inv_id))
    (le_of_comp_eq_id (congrArg TwoCob.cob e.inv_hom_id))

/-! ### The circle -/

instance (l m : TwoCob) : DecidableEq (l ⟶ m) := fun S T =>
  decidable_of_iff (TwoCob.cob S = TwoCob.cob T) ⟨congrArg TwoCob.homMk, congrArg TwoCob.cob⟩

/-- The connected surface of genus `0` with `j` ingoing and `i` outgoing circles. -/
def elementary (i j : ℕ) : TwoCob.of j ⟶ TwoCob.of i :=
  TwoCob.homMk (Cobordism.elementary i j)

/-- The circle is a Frobenius object: its unit and its counit are the discs, its multiplication and
its comultiplication are the pairs of pants. -/
instance : FrobeniusObj (TwoCob.of 1) where
  one := elementary 1 0
  mul := elementary 1 2
  counit := elementary 0 1
  comul := elementary 2 1
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  mul_assoc := by decide +kernel
  counit_comul := by decide +kernel
  comul_counit := by decide +kernel
  comul_assoc := by decide +kernel
  mul_comul := by decide +kernel
  mul_comul' := by decide +kernel

/-- The Frobenius object is commutative. -/
instance : IsCommMonObj (TwoCob.of 1) :=
  ⟨by decide +kernel⟩

/-- The twist of two circles is not the identity. -/
theorem braiding_ne_id : (β_ (TwoCob.of 1) (TwoCob.of 1)).hom ≠ 𝟙 _ := by
  decide +kernel

/-! ### Closed surfaces -/

/-- A closed surface is given by the genera of its components. -/
theorem ext_of_closed {S T : Cobordism (circles 0) (circles 0)} (h : S.closed = T.closed) :
    S = T :=
  have : IsEmpty (Port (circles 0) (circles 0)) :=
    inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0 ⊕ Fin 0))
  Cobordism.ext' isEmptyElim isEmptyElim h

/-- The components of two closed surfaces. -/
theorem closed_comp (S T : Cobordism (circles 0) (circles 0)) :
    (S.comp T).closed = S.closed + T.closed := by
  have : IsEmpty (Cobordism.Mid (circles 0) (circles 0) (circles 0)) :=
    inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0 ⊕ Fin 0 ⊕ Fin 0))
  simp [Cobordism.comp]

/-- The endomorphisms of the empty collection are the closed surfaces. They form the free
commutative monoid on the connected ones, of which there is one for every genus. -/
theorem nonempty_end_unit_mulEquiv : Nonempty (End (𝟙_ TwoCob) ≃* Multiplicative (Multiset ℕ)) :=
  ⟨{ toFun S := .ofAdd (TwoCob.cob S).closed
     invFun s := TwoCob.homMk { Cobordism.id (circles 0) with closed := s.toAdd }
     left_inv _ := congrArg TwoCob.homMk (ext_of_closed rfl)
     right_inv _ := rfl
     map_mul' S T :=
       (congrArg _ (closed_comp (TwoCob.cob T) (TwoCob.cob S))).trans (mul_comm _ _) }⟩

end Published3.Frobenius.TwoCobTests
