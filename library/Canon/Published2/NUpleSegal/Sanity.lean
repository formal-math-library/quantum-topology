/-
Tests for the Segal localisation of n-uple simplicial spaces.
-/
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance
import Canon.Lemmas.Links2.NUpleSegal.Examples
import Canon.Lemmas.Links2.NUpleSegal.SegalMaps
import Canon.Lemmas.Links2.NUpleSegal.StrictMaps
import Canon.Lemmas.SSet.KanLifting
import Canon.Published2.NUpleSegal

/-!
# Tests for the Segal localisation of n-uple simplicial spaces

* A simplicial set with discrete levels is a fibrant Segal space exactly when it is strict Segal.
  Without any direction the fibrant Segal spaces are the Kan complexes. A constant simplicial space
  can satisfy the Segal condition without being fibrant.
* Levelwise weak homotopy equivalences and the Segal maps are Segal equivalences, which satisfy the
  two-out-of-three property. The completeness map is no Segal equivalence.
* Fibrant Segal spaces and Segal equivalences are the fibrant objects and the weak equivalences of
  the library's Bousfield localisation at the Segal maps, which uses strict mapping spaces.
-/

namespace Published2.NUpleSegal.SegalSanity

universe u v

open CategoryTheory HigherCat Limits Opposite Simplicial NUpleSimplicialSpace

variable {n : ℕ}

/-! ### Fibrant Segal spaces -/

/-- Value.  A simplicial set, regarded as a simplicial space with discrete levels, is a fibrant
Segal space exactly when it is strict Segal. -/
theorem isFibrantSegal_discreteLevels_iff (Y : SSet.{u}) :
    IsFibrantSegal (discreteLevels.obj Y) ↔ Y.IsStrictSegal :=
  ⟨fun h => (isNUpleSegal_discreteLevels_iff Y).1 h.2,
    fun h => ⟨injectiveFibrations_discreteLevels Y, (isNUpleSegal_discreteLevels_iff Y).2 h⟩⟩

/-- Example.  The nerve of a category is a fibrant Segal space with discrete levels. -/
theorem isFibrantSegal_nerve (C : Type u) [Category.{v} C] :
    IsFibrantSegal (discreteLevels.obj (nerve C)) :=
  (isFibrantSegal_discreteLevels_iff _).2 inferInstance

/-- Non-example.  Two composable arrows without a composite form a fibrant simplicial space that is
no Segal space. -/
theorem not_isFibrantSegal_horn : ¬ IsFibrantSegal (discreteLevels.obj (Λ[2, 1] : SSet.{u})) :=
  fun h => not_isStrictSegal_horn_two_one ((isFibrantSegal_discreteLevels_iff _).1 h)

/-- Value.  Without any direction a fibrant Segal space is a Kan complex. -/
theorem isFibrantSegal_zero_iff (K : SSet.{u}) :
    IsFibrantSegal (NUpleSimplicialSpace.const 0 K) ↔ SSet.KanComplex K := by
  refine ⟨fun h => SSet.KanHomotopy.kanComplex_of_injectiveFibrations_const
    (op (zeroIndex 0)) K h.1, fun h => ⟨?_, fun i => i.elim0⟩⟩
  have t : IsTerminal (op (zeroIndex 0)) := .ofUniqueHom
    (fun _ => Quiver.Hom.op fun i => i.elim0)
    fun _ _ => Quiver.Hom.unop_inj (funext fun i => i.elim0)
  exact SSet.KanHomotopy.injectiveFibrations_const_of_kanComplex t K

/-- Non-example.  The constant simplicial space at a contractible Kan complex with two vertices is a
Segal space, but it is not fibrant. -/
theorem isNUpleSegal_and_not_isFibrantSegal_const (T : Type u) [Nontrivial T] :
    IsNUpleSegal (NUpleSimplicialSpace.const 1 (nerve (Codiscrete T))) ∧
      ¬ IsFibrantSegal (NUpleSimplicialSpace.const 1 (nerve (Codiscrete T))) := by
  have := kanComplex_nerve_codiscrete T
  exact ⟨fun _ _ => isSegalSpace_const (nerve (Codiscrete T)),
    fun h => not_injectiveFibrations_const_codiscrete T h.1⟩

/-- Property.  The levels of a fibrant Segal space are Kan complexes. -/
theorem kanComplex_obj {X : NUpleSimplicialSpace.{u} n} (h : IsFibrantSegal X)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex (X.obj k) :=
  kanComplex_of_injectiveFibrations h.1 k

/-! ### Segal equivalences -/

/-- Property.  A levelwise weak homotopy equivalence is a Segal equivalence. -/
theorem isSegalEquivalence_of_app {A B : NUpleSimplicialSpace.{u} n} (f : A ⟶ B)
    (hf : ∀ k, IsWeakEquivalence (f.app k)) : IsSegalEquivalence f :=
  fun _ hX => HigherFusion.coherentNat.isWeakEquivalence_precomp f hf (kanComplex_obj hX)

/-- Property.  When two of three maps `f`, `g` and `f ≫ g` are Segal equivalences, so is the
third. -/
theorem isSegalEquivalence_comp_iff {A B C : NUpleSimplicialSpace.{u} n} (f : A ⟶ B) (g : B ⟶ C) :
    (IsSegalEquivalence f → (IsSegalEquivalence (f ≫ g) ↔ IsSegalEquivalence g)) ∧
      (IsSegalEquivalence g → (IsSegalEquivalence (f ≫ g) ↔ IsSegalEquivalence f)) := by
  have e := fun X : NUpleSimplicialSpace.{u} n => coherentNat.precomp_comp f g X
  refine ⟨fun hf => ⟨fun h X hX => ?_, fun hg X hX => ?_⟩,
    fun hg => ⟨fun h X hX => ?_, fun hf X hX => ?_⟩⟩
  · exact .of_comp_right (hf X hX) (e X ▸ h X hX)
  · exact e X ▸ (hg X hX).comp (hf X hX)
  · exact .of_comp_left (hg X hX) (e X ▸ h X hX)
  · exact e X ▸ (hg X hX).comp (hf X hX)

/-- Example.  The Segal map, from the union of the first `a` and the last `b` edges in the
direction `i` to the representable of the multi-index with entry `a + b`, is a Segal equivalence. -/
theorem isSegalEquivalence_segalMap (i : Fin n) (k : Fin n → SimplexCategory) (a b : ℕ) :
    IsSegalEquivalence (segalMap.{u} i k a b) :=
  fun _ hX => (isSegalSpace_slice_iff i k (kanComplex_obj hX)).1 (hX.2 i k) a b

/-- Non-example.  Not all Segal maps are levelwise weak homotopy equivalences: there are more Segal
equivalences than levelwise ones. -/
theorem exists_not_isWeakEquivalence_segalMap_app :
    ∃ (a b : ℕ) (k : (Fin 1 → SimplexCategory)ᵒᵖ),
      ¬ IsWeakEquivalence ((segalMap.{u} 0 (zeroIndex 1) a b).app k) := by
  by_contra! h
  have hf := injectiveFibrations_discreteLevels (Λ[2, 1] : SSet.{u})
  have hk := kanComplex_of_injectiveFibrations hf
  refine not_isFibrantSegal_horn.{u} ⟨hf, (isNUpleSegal_ofSimplicial_iff _).2 ?_⟩
  exact (isSegalSpace_slice_iff 0 (zeroIndex 1) hk).2 fun a b =>
    HigherFusion.coherentNat.isWeakEquivalence_precomp _ (h a b) hk

/-- Non-example.  The localisation does not make Segal spaces complete: for a set `T` with two
elements the map from the nerve of the codiscrete category on `T`, with discrete levels, to the
point is no Segal equivalence. -/
theorem not_isSegalEquivalence_codiscrete (T : Type u) [Nontrivial T] :
    ¬ IsSegalEquivalence (discreteLevels.map
      (nerveMap (Codiscrete.functorOfFun fun _ : T => PUnit.unit.{u + 1}))) :=
  fun h => not_surjective_mapπ₀_precomp_codiscrete T
    (h _ (isFibrantSegal_nerve _)).bijective_mapπ₀.2

/-! ### The localisation of the library -/

/-- The Segal maps in all directions. -/
def segalMaps (n : ℕ) : MorphismProperty (NUpleSimplicialSpace.{0} n) :=
  .ofHoms fun p : (Fin n × (Fin n → SimplexCategory)) × ℕ × ℕ =>
    segalMap p.1.1 p.1.2 p.2.1 p.2.2

/-- Link.  The fibrant Segal spaces are the fibrant local objects for the Segal maps, which are
defined with strict simplicial mapping spaces. -/
theorem isFibrantSegal_iff_isLocal (X : NUpleSimplicialSpace.{0} n) :
    IsFibrantSegal X ↔ SimplicialPresheaf.IsLocal (segalMaps n) X := by
  refine and_congr_right fun hX => ?_
  have h := fun i k => isSegalSpace_slice_iff i k (kanComplex_of_injectiveFibrations hX)
  have e := fun i k a b => (isWeakEquivalence_precomp_iff (segalMap i k a b) hX).trans
    (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).symm
  refine ⟨fun hS => ?_, fun hS i k => (h i k).2 fun a b => (e i k a b).2 (hS _ ?_)⟩
  · rintro _ _ _ ⟨⟨⟨i, k⟩, a, b⟩⟩
    exact (e i k a b).1 ((h i k).1 (hS i k) a b)
  · exact ⟨((i, k), a, b)⟩

/-- Link.  The Segal equivalences are the weak equivalences of the left Bousfield localisation of
the injective model structure at the Segal maps. -/
theorem isSegalEquivalence_iff_localWeakEquivalences {A B : NUpleSimplicialSpace.{0} n}
    (f : A ⟶ B) :
    IsSegalEquivalence f ↔ SimplicialPresheaf.localWeakEquivalences (segalMaps n) f :=
  forall_congr' fun X =>
    ⟨fun h hX => (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).2
      ((isWeakEquivalence_precomp_iff f hX.1).1 (h ((isFibrantSegal_iff_isLocal X).2 hX))),
    fun h hX => (isWeakEquivalence_precomp_iff f hX.1).2
      ((SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).1
        (h ((isFibrantSegal_iff_isLocal X).1 hX)))⟩

end Published2.NUpleSegal.SegalSanity
