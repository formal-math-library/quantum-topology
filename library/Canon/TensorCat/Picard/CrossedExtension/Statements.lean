/-
The classification of braided G-crossed extensions by maps of classifying spaces.
-/
import Canon.AlgebraicTopology.BasedRealization
import Canon.Published5.CrossedExtensionMap
import Canon.Published5.PicardTwoGroup
import Canon.TensorCat.InvertibleClasses
import Canon.TensorCat.Picard
import Canon.TensorCat.Picard.ClassesGroup
import Canon.TensorCat.Picard.CrossedExtension
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Classification of braided G-crossed extensions

* `TensorCat.braidedGCrossedExtensions_classified`: braided `G`-crossed extensions of a braided
  fusion category `C` correspond to based homotopy classes of based maps from `BG` to the
  classifying space of the Picard 2-group of `C`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Published5

open scoped Topology

universe w

/-- Let `k` be algebraically closed of characteristic zero, `G` a finite group and `C` a braided
fusion category over `k`, non-degenerate or not. The braided `G`-crossed extensions of `C`, up to
equivalence fixing `C`, are in bijection with the based homotopy classes of based maps from `BG`,
the realisation of the nerve of the one-object groupoid of `G`, to the classifying space of the
Picard 2-group of `C`, the realisation of its nerve; an extension corresponds to the class of the
map built from its homogeneous components. That space is path connected; its first homotopy group is
the group of equivalence classes of invertible module categories under `⊠_C`, its second that of
isomorphism classes of invertible objects of `C`, its third the units of `k`, and the higher ones
are trivial.

Convention: Like Theorem 7.12 of Etingof, Nikshych and Ostrik this covers every braided fusion category `C`, degenerate ones too; the maps and homotopies keep the base points, because the equivalences fix `C`.
Catalogue: qt-thm-w-eno-classification-of-braided-g-crossed-extensio
First proved or stated (we believe): Etingof, Nikshych, Ostrik (2010), Fusion categories and homotopy theory. -/
theorem braidedGCrossedExtensions_classified {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (G : Type (w + 2)) [Group G] [Finite G] (C : FinTensorCat.{w, w, w + 1} k)
    [BraidedCategory C.carrier] [IsFusion k C.carrier] :
    (PathConnectedSpace (SSet.toTop.obj (picardNerve C)) ∧
      (letI := PicardClasses.group (k := k) (C := C)
      Nonempty (π_ 1 (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C)) ≃*
        PicardClasses k C)) ∧
      Nonempty (π_ 2 (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C)) ≃*
        InvertibleClasses C.carrier) ∧
      Nonempty (π_ 3 (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C)) ≃*
        kˣ) ∧
      ∀ n, 4 ≤ n →
        Subsingleton
          (π_ n (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C)))) ∧
    ∃ e : Quot (BraidedGCrossedExtension.IsEquivalent (k := k) (G := G) (C := C.carrier)) ≃
        AlgebraicTopology.PointedHomotopyClasses (AlgebraicTopology.nerveClassifyingSpace G)
          (SSet.pointedRealization (picardPoint C)),
      ∀ X c, e (Quot.mk _ X) = c ↔ IsCrossedClassifyingClass X c :=
  sorry

end TensorCat
