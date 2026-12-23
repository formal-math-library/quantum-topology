import Canon.CategoryTheory.Abelian.ProjectiveClass
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

namespace ModuleCat

open CategoryTheory MonoidalCategory

universe u

variable (k : Type u) [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

variable (A) in
/-- The *`k`-split projective class* on `A`-modules: its epimorphisms are the `A`-linear maps
`p : X ⟶ Y` having a `k`-linear section (split epimorphisms after restricting scalars along
`k → A`), and its projectives, the *relatively projective* `A`-modules, are the modules lifting
against all of them. The relatively free modules `A ⊗_k L` are relatively projective, and the
counit `A ⊗_k X → X` (`a ⊗ x ↦ a x`) is a `k`-split epimorphism onto every `X`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.7.
See more: Kaygun, Jacobi-Zariski exact sequence for Hochschild homology and cyclic (co)homology,
arXiv:1103.4377, §1.1 (relative projective, flat); §1.2 (relative Tor); Barthel–May–Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159, Lemma 4.1.
Catalogue: ht-def-relative-tor-relative-torsion-product. -/
noncomputable def relativeProjectiveClass : ProjectiveClass (ModuleCat.{u} A) :=
  let R := restrictScalars.{u} (algebraMap k A)
  let adj := extendRestrictScalarsAdj.{u} (algebraMap k A)
  let E : MorphismProperty (ModuleCat.{u} A) := fun _ _ p => IsSplitEpi (R.map p)
  let P : ObjectProperty (ModuleCat.{u} A) := fun U =>
    ∀ ⦃X Y : ModuleCat.{u} A⦄ (p : X ⟶ Y), E p →
      ∀ g : U ⟶ Y, ∃ h : U ⟶ X, h ≫ p = g
  have free : ∀ L : ModuleCat.{u} k, P ((extendScalars.{u} (algebraMap k A)).obj L) := by
    intro L X Y p hp g
    have : IsSplitEpi (R.map p) := hp
    refine ⟨(adj.homEquiv _ _).symm (adj.homEquiv _ _ g ≫ section_ (R.map p)), ?_⟩
    rw [← adj.homEquiv_naturality_right_symm, Category.assoc, IsSplitEpi.id, Category.comp_id,
      Equiv.symm_apply_apply]
  { P := P
    E := E
    mem_P_iff := fun _ => Iff.rfl
    mem_E_iff := fun X Y p => ⟨fun hp _ hU g => hU p hp g, fun h => by
      obtain ⟨q, hq⟩ := h _ (free (R.obj Y)) (adj.counit.app Y)
      exact IsSplitEpi.mk' ⟨adj.unit.app (R.obj Y) ≫ R.map q, by
        rw [Category.assoc, ← R.map_comp, hq]
        exact adj.right_triangle_components Y⟩⟩
    exists_mem := fun X => ⟨_, adj.counit.app X, free (R.obj X),
      IsSplitEpi.mk' ⟨adj.unit.app (R.obj X), adj.right_triangle_components X⟩⟩ }

/-- An `A`-module `F` is *relatively flat* (relative to `k`) if `(-) ⊗_A F` is exact on
`k`-split exact sequences: for every short complex `S` of `A`-modules that splits as a complex of
`k`-modules (hence is short exact), `S ⊗_A F` is short exact. Flat modules and the relatively
free modules `A ⊗_k L` are relatively flat.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.7.
See more: Kaygun, Jacobi-Zariski exact sequence for Hochschild homology and cyclic (co)homology,
arXiv:1103.4377, §1.1 (relative projective, flat); §1.2 (relative Tor); Barthel–May–Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159, Lemma 4.1.
Catalogue: ht-def-relative-tor-relative-torsion-product. -/
def IsRelativelyFlat (F : ModuleCat.{u} A) : Prop :=
  ∀ S : ShortComplex (ModuleCat.{u} A),
    Nonempty (S.map (restrictScalars.{u} (algebraMap k A))).Splitting →
      (S.map (tensorRight F)).ShortExact

/-- The *relative torsion product* `Tor^{A;k}_n(-, N)`: the `n`-th relative left derived
functor of `(-) ⊗_A N` with respect to the `k`-split projective class, that is, a functor on
`A`-modules whose value at `M` is identified with `H_n(Ω ⊗_A N)` for a chosen relatively
projective resolution `Ω → M` (`k`-split exact augmented), compatibly with every chain map over
each morphism. Its value `(L.functor).obj M` is `Tor^{A;k}_n(M, N)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.7.
See more: Kaygun, Jacobi-Zariski exact sequence for Hochschild homology and cyclic (co)homology,
arXiv:1103.4377, §1.1 (relative projective, flat); §1.2 (relative Tor); Barthel–May–Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159, Lemma 4.1.
Catalogue: ht-def-relative-tor-relative-torsion-product. -/
abbrev RelativeTor (N : ModuleCat.{u} A) (n : ℕ) : Type (u + 1) :=
  (relativeProjectiveClass k A).LeftDerivedFunctor (tensorRight N) n

end ModuleCat
