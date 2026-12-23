import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra.Sanity
import Canon.Published2.InfinityCat.MarkedMaps

/-!
# Tests for the composition of maps of marked simplicial sets

* A vertex goes to its composite with the map, and so does a family of maps with any parameters.
* The identity acts as the identity, and a composite as the composite.
* Over a base with marked edges `E`, a section that inverts `E` goes to its composite with a map of
  coCartesian fibrations.
* For the constant map of an arrow to its source the two constant functors have the same image.
-/

namespace Published2.MarkedMapsSanity

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet Simplicial
  Opposite
open SSet.AlgebraExamples

variable {A C D E K S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} {r : D ⟶ S} {t : E ⟶ S}
  {IA : A _⦋1⦌ → Prop} {IC : C _⦋1⦌ → Prop} {ID : D _⦋1⦌ → Prop} {IE : E _⦋1⦌ → Prop}
  (g : C ⟶ D) (hg : g ≫ r = q) (hm : ∀ e, IC e → ID (g.app _ e))

/-- The underlying family of maps is composed with `g`. -/
theorem markedPostcomp_ι_fst :
    markedPostcomp IA g hg hm ≫ (edgePreservingFunctors f r IA ID).ι ≫ pullback.fst _ _ =
      ((edgePreservingFunctors f q IA IC).ι ≫ pullback.fst _ _) ≫ (ihom A).map g := by
  have h : markedPostcomp IA g hg hm ≫ (edgePreservingFunctors f r IA ID).ι = _ :=
    Subcomplex.lift_ι _ _
  rw [reassoc_of% h, pullback.lift_fst, Category.assoc]

/-- The transpose of a family of maps goes to its composite with `g`. -/
theorem uncurry_markedPostcomp (φ : K ⟶ (edgePreservingFunctors f q IA IC : SSet.{u})) :
    uncurry (φ ≫ markedPostcomp IA g hg hm ≫ (edgePreservingFunctors f r IA ID).ι ≫
        pullback.fst _ _) =
      uncurry (φ ≫ (edgePreservingFunctors f q IA IC).ι ≫ pullback.fst _ _) ≫ g := by
  rw [← uncurry_natural_right, markedPostcomp_ι_fst]
  simp only [Category.assoc]

/-- The map of a vertex goes to its composite with `g`. -/
theorem toHom_markedPostcomp (v : (edgePreservingFunctors f q IA IC : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom ((markedPostcomp IA g hg hm).app _ v).1 =
      relativeFunctorSpace.toHom v.1 ≫ g := by
  refine (toHom_app_family (markedPostcomp IA g hg hm ≫ (edgePreservingFunctors f r IA ID).ι) v).trans
    (Eq.trans ?_ (congrArg (· ≫ g) (toHom_app_family (edgePreservingFunctors f q IA IC).ι v)).symm)
  rw [Category.assoc, Category.assoc, markedPostcomp_ι_fst, uncurry_natural_right]

/-- The identity acts as the identity. -/
theorem markedPostcomp_id (h : 𝟙 C ≫ q = q) (h' : ∀ e, IC e → IC ((𝟙 C : C ⟶ C).app _ e)) :
    markedPostcomp (f := f) IA (𝟙 C) h h' = 𝟙 _ := by
  refine (cancel_mono (edgePreservingFunctors f q IA IC).ι).1 (pullback.hom_ext ?_
    (stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [Category.assoc, markedPostcomp_ι_fst, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp]

/-- A composite acts as the composite. -/
theorem markedPostcomp_comp (k : D ⟶ E) (hk : k ≫ t = r) (hn : ∀ e, ID e → IE (k.app _ e))
    (h : (g ≫ k) ≫ t = q) (h' : ∀ e, IC e → IE ((g ≫ k).app _ e)) :
    markedPostcomp (f := f) IA (g ≫ k) h h' =
      markedPostcomp IA g hg hm ≫ markedPostcomp IA k hk hn := by
  refine (cancel_mono (edgePreservingFunctors f t IA IE).ι).1 (pullback.hom_ext ?_
    (stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine (Category.assoc _ _ _).trans ((markedPostcomp_ι_fst _ h h').trans (Eq.symm ?_))
  rw [Category.assoc, Category.assoc, markedPostcomp_ι_fst, ← Category.assoc, markedPostcomp_ι_fst,
    Category.assoc, ← Functor.map_comp]

/-- A section that sends the edges of `E` to coCartesian edges goes to its composite with a map that
preserves the coCartesian edges. -/
theorem exists_section {I : S _⦋1⦌ → Prop}
    (hc : ∀ e, IsCocartesianEdge q e → IsCocartesianEdge r (g.app _ e)) {s : S ⟶ C} (hs : s ≫ q = 𝟙 S)
    (hI : ∀ e, I e → IsCocartesianEdge q (s.app _ e)) :
    ∃ v : (edgePreservingFunctors (𝟙 S) q I (IsCocartesianEdge q) : SSet.{u}) _⦋0⦌,
      relativeFunctorSpace.toHom v.1 = s ∧
        relativeFunctorSpace.toHom ((markedPostcomp I g hg hc).app _ v).1 = s ≫ g := by
  obtain ⟨v, hv, -⟩ := relativeFunctorSpace.existsUnique_toHom s hs
  refine ⟨⟨v, (mem_edgePreservingFunctors_iff v).2 fun e he => ?_⟩, hv, ?_⟩
  · rw [hv]
    exact hI e he
  · exact (toHom_markedPostcomp g hg hc _).trans (congrArg (· ≫ g) hv)

/-- The functor from the ordered set with two elements to itself that is constant at `i`. -/
abbrev constant (i : Fin 2) : nerve (Fin 2) ⟶ nerve (Fin 2) :=
  nerveMap ((Functor.const (Fin 2)).obj i)

/-- Over a point, composition with the constant functor identifies two functors that invert the
arrow of the ordered set with two elements. -/
theorem not_injective_constant :
    ¬ Function.Injective ((markedPostcomp (f := nerveMap (Functor.star (Fin 2))) (fun _ => True)
      (IC := (· ∈ (nerve (Fin 2)).degenerate 1)) (ID := (· ∈ (nerve (Fin 2)).degenerate 1))
      (q := nerveMap (Functor.star (Fin 2))) (r := nerveMap (Functor.star (Fin 2))) (constant 0) rfl
      (fun _ he => degenerate_app_apply he _)).app (op ⦋0⦌)) := by
  intro h
  have key (i : Fin 2) : ∃ v : (edgePreservingFunctors (nerveMap (Functor.star (Fin 2)))
      (nerveMap (Functor.star (Fin 2))) (fun _ => True) (· ∈ (nerve (Fin 2)).degenerate 1) :
        SSet.{0}) _⦋0⦌, relativeFunctorSpace.toHom v.1 = constant i := by
    obtain ⟨v, hv, -⟩ := relativeFunctorSpace.existsUnique_toHom (f := nerveMap (Functor.star (Fin 2)))
      (q := nerveMap (Functor.star (Fin 2))) (constant i) rfl
    refine ⟨⟨v, (mem_edgePreservingFunctors_iff v).2 fun e _ => ?_⟩, hv⟩
    obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    rw [hv]
    exact σ_mem_degenerate (X := nerve (Fin 2)) 0 (ComposableArrows.mk₀ i)
  obtain ⟨v, hv⟩ := key 0
  obtain ⟨w, hw⟩ := key 1
  have hvw := h (a₁ := v) (a₂ := w) (Subtype.ext ((relativeFunctorSpace.existsUnique_toHom (constant 0)
    rfl).unique ((toHom_markedPostcomp _ _ _ v).trans (congrArg (· ≫ constant 0) hv))
      ((toHom_markedPostcomp _ _ _ w).trans (congrArg (· ≫ constant 0) hw))))
  subst hvw
  have := congrArg (fun F => nerveEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm 0))) (hv.symm.trans hw)
  exact absurd (show (0 : Fin 2) = 1 from this) (by decide)

end Published2.MarkedMapsSanity
