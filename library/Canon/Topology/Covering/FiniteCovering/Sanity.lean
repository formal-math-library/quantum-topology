import Canon.Topology.Covering.FiniteCovering
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples

open CategoryTheory TopCat

universe u

namespace FiniteCoveringSanity

/-- `ℕ → *`, with `ℕ` discrete. -/
def natToPoint : TopCat.of ℕ ⟶ TopCat.of PUnit.{1} :=
  TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩

/-- The inclusion of a point as `0 ∈ ℝ`. -/
def pointToReal : TopCat.of PUnit.{1} ⟶ TopCat.of ℝ :=
  TopCat.ofHom ⟨fun _ ↦ 0, continuous_const⟩

/-- The universal cover `ℝ → ℝ/ℤ` of the circle. -/
def realToCircle : TopCat.of ℝ ⟶ TopCat.of (AddCircle (1 : ℝ)) :=
  TopCat.ofHom ⟨(↑), AddCircle.continuous_mk' 1⟩

/-- The discrete cover `Fin 3 → Fin 2`, `0 ↦ 0`, `1, 2 ↦ 1`: fibres of sizes `1` and `2`. -/
def threeToTwo : TopCat.of (Fin 3) ⟶ TopCat.of (Fin 2) :=
  TopCat.ofHom ⟨![0, 1, 1], continuous_of_discreteTopology⟩

/-- The deck transformation of `threeToTwo` swapping `1` and `2`. -/
def swapThree : TopCat.of (Fin 3) ⟶ TopCat.of (Fin 3) :=
  TopCat.ofHom ⟨![0, 2, 1], continuous_of_discreteTopology⟩

theorem swapThree_comp_threeToTwo : swapThree ≫ threeToTwo = threeToTwo := by
  ext i
  fin_cases i <;> rfl

theorem isCoveringMap_threeToTwo : IsCoveringMap threeToTwo :=
  IsCoveringMap.of_discreteTopology _

theorem finite_connectedComponents_fin (n : ℕ) : Finite (ConnectedComponents (Fin n)) :=
  Finite.of_surjective _ ConnectedComponents.surjective_coe

/-- The discrete space `ℕ` has infinitely many connected components. -/
theorem infinite_connectedComponents_nat : Infinite (ConnectedComponents ℕ) :=
  Infinite.of_injective (ConnectedComponents.mk : ℕ → _) fun m n h ↦ by
    rwa [ConnectedComponents.coe_eq_coe, connectedComponent_eq_singleton,
      connectedComponent_eq_singleton, Set.singleton_eq_singleton_iff] at h

/-- The fibre of `ℝ → ℝ/ℤ` over `0` is `ℤ`, infinite. -/
theorem infinite_preimage_realToCircle : Infinite (realToCircle ⁻¹' {0}) :=
  Infinite.of_injective (fun n : ℤ ↦ (⟨n, (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩⟩ :
    realToCircle ⁻¹' {0})) fun _ _ h ↦ Int.cast_injective (congrArg Subtype.val h)

/-- A point mapping into `ℝ` is not a covering map: its image `{0}` would be open. -/
theorem not_isCoveringMap_pointToReal : ¬ IsCoveringMap pointToReal := fun h ↦ by
  have := h.isOpenMap Set.univ isOpen_univ
  rw [Set.image_univ] at this
  change IsOpen (Set.range fun _ : PUnit.{1} ↦ (0 : ℝ)) at this
  rw [Set.range_const] at this
  exact not_isOpen_singleton (0 : ℝ) this

/-- The empty cover `∅ → B`. -/
def emptyCover (B : TopCat.{u}) : TopCat.of PEmpty.{u + 1} ⟶ B :=
  TopCat.ofHom ⟨PEmpty.elim, continuous_of_discreteTopology⟩

theorem isCoveringMap_emptyCover (B : TopCat.{u}) : IsCoveringMap (emptyCover B) :=
  IsCoveringMap.of_isEmpty _

theorem finite_connectedComponents_pempty : Finite (ConnectedComponents PEmpty.{u + 1}) :=
  Finite.of_surjective _ ConnectedComponents.surjective_coe

/-- Agreement: `Cov(B)` is Mathlib's full subcategory of `Over B` on the covering maps whose total
space has finitely many connected components. Catches any change of the object condition
(finite fibres instead of finitely many components, a dropped condition).
Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
theorem finiteComponentCovering_eq_fullSubcategory (B : TopCat.{0}) :
    FiniteComponentCovering B = ObjectProperty.FullSubcategory
      (fun Y : Over B ↦ IsCoveringMap Y.hom ∧ Finite (ConnectedComponents Y.left)) :=
  rfl

/-- Non-instance: `𝟙 : ℕ → ℕ` has one-point fibres but infinitely many components, so it is not an
object of `Cov(ℕ)`. Catches Milne's finitely-many-components condition replaced by finite
fibres, or dropped.
Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
theorem isEmpty_finiteComponentCovering_id_nat :
    IsEmpty {Y : FiniteComponentCovering (TopCat.of ℕ) // Y.obj = Over.mk (𝟙 _)} := by
  refine ⟨fun ⟨⟨_, _, hfin⟩, h⟩ ↦ ?_⟩
  subst h
  exact (infinite_connectedComponents_nat.not_finite hfin).elim

/-- The universal cover `ℝ → ℝ/ℤ` (one component, infinite fibres) is an object of `Cov(S¹)`.
Catches finite fibres demanded instead of finitely many components.
Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
theorem nonempty_finiteComponentCovering_realToCircle :
    Nonempty {Y : FiniteComponentCovering (TopCat.of (AddCircle (1 : ℝ))) //
      Y.obj = Over.mk realToCircle} :=
  ⟨⟨⟨Over.mk realToCircle, AddCircle.isCoveringMap_coe (1 : ℝ),
    (Finite.of_subsingleton : Finite (ConnectedComponents ℝ))⟩, rfl⟩⟩

/-- Non-instance: `* → ℝ`, `* ↦ 0` has one component and finite fibres but is not a covering map.
Catches the covering condition dropped.
Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
theorem isEmpty_finiteComponentCovering_pointToReal :
    IsEmpty {Y : FiniteComponentCovering (TopCat.of ℝ) // Y.obj = Over.mk pointToReal} :=
  ⟨fun ⟨⟨_, hcov, _⟩, h⟩ ↦ by subst h; exact not_isCoveringMap_pointToReal hcov⟩

/-- The fibres of `![0, 1, 1] : Fin 3 → Fin 2` over `1` and `0` have `2` and `1`
elements. Catches the whole total space (3 elements) or a one-point set taken as the fibre, or
the complement of the fibre.
Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
theorem natCard_fibre_threeToTwo :
    Nat.card ((FiniteComponentCovering.fibre (1 : TopCat.of (Fin 2))).obj
        ⟨Over.mk threeToTwo, isCoveringMap_threeToTwo, finite_connectedComponents_fin 3⟩) = 2 ∧
      Nat.card ((FiniteComponentCovering.fibre (0 : TopCat.of (Fin 2))).obj
        ⟨Over.mk threeToTwo, isCoveringMap_threeToTwo, finite_connectedComponents_fin 3⟩) = 1 := by
  refine ⟨?_, ?_⟩
  · change Nat.card {e : Fin 3 // ![(0 : Fin 2), 1, 1] e = 1} = 2
    rw [Nat.card_eq_fintype_card]
    decide
  · change Nat.card {e : Fin 3 // ![(0 : Fin 2), 1, 1] e = 0} = 1
    rw [Nat.card_eq_fintype_card]
    decide

/-- The fibre functor on the deck transformation of `![0, 1, 1]` swapping `1` and `2`: it moves
the point `1` of the fibre over `1` to `2`. Catches a fibre functor acting on morphisms by
anything but restriction of the map to the fibre (for instance trivially on automorphisms).
Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
theorem fibre_map_swapThree :
    ((FiniteComponentCovering.fibre (1 : TopCat.of (Fin 2))).map
      (X := ⟨Over.mk threeToTwo, isCoveringMap_threeToTwo, finite_connectedComponents_fin 3⟩)
      (Y := ⟨Over.mk threeToTwo, isCoveringMap_threeToTwo, finite_connectedComponents_fin 3⟩)
      (ObjectProperty.homMk (Over.homMk swapThree swapThree_comp_threeToTwo))
      ⟨(1 : Fin 3), rfl⟩).1 = (2 : Fin 3) :=
  rfl

/-- Degenerate case: the empty cover `∅ → B` is an object of `Cov(B)` for every `B` (covering maps
need not be surjective, and `∅` has no components). Catches surjectivity or a nonempty total
space demanded of the objects, which would cost `Cov(B)` its initial object.
Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
theorem nonempty_finiteComponentCovering_emptyCover (B : TopCat.{u}) :
    Nonempty {Y : FiniteComponentCovering B // Y.obj = Over.mk (emptyCover B)} :=
  ⟨⟨⟨Over.mk (emptyCover B), isCoveringMap_emptyCover B, finite_connectedComponents_pempty⟩, rfl⟩⟩

/-- Degenerate case: the fibre functor sends the empty cover to the empty set, at every point `b`
of every `B`. Catches a fibre functor with a junk or basepoint element in its values.
Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
theorem isEmpty_fibre_emptyCover (B : TopCat.{u}) (b : B) :
    IsEmpty ((FiniteComponentCovering.fibre b).obj
      ⟨Over.mk (emptyCover B), isCoveringMap_emptyCover B, finite_connectedComponents_pempty⟩) :=
  ⟨fun e ↦ PEmpty.elim e.1⟩

/-- Agreement: `FCovers_B` is Mathlib's full subcategory of `Over B` on the covering maps with
finite fibres. Catches any change of the object condition (finitely many components instead of
finite fibres, a dropped condition). Catalogue: nt-con-category-of-covers-with-finite-fibers. -/
theorem finiteCovering_eq_fullSubcategory (B : TopCat.{0}) :
    FiniteCovering B = ObjectProperty.FullSubcategory
      (fun Y : Over B ↦ IsCoveringMap Y.hom ∧ ∀ b : B, Finite (Y.hom ⁻¹' {b})) :=
  rfl

/-- `ℝ → ℝ/ℤ` is a connected covering with fibre `ℤ`, so it is not in `FCovers_{S¹}`.
Catches finitely many components demanded instead of finite fibres, or finiteness dropped.
Catalogue: nt-con-category-of-covers-with-finite-fibers. -/
theorem isEmpty_finiteCovering_realToCircle :
    IsEmpty {Y : FiniteCovering (TopCat.of (AddCircle (1 : ℝ))) // Y.obj = Over.mk realToCircle} :=
  ⟨fun ⟨⟨_, _, hfin⟩, h⟩ ↦ by
    subst h
    exact infinite_preimage_realToCircle.not_finite (hfin (0 : AddCircle (1 : ℝ)))⟩

/-- Non-instance: the trivial cover `ℕ → *` has the infinite fibre `ℕ`.
Catches finiteness of the fibres dropped.
Catalogue: nt-con-category-of-covers-with-finite-fibers. -/
theorem isEmpty_finiteCovering_natToPoint :
    IsEmpty {Y : FiniteCovering (TopCat.of PUnit.{1}) // Y.obj = Over.mk natToPoint} :=
  ⟨fun ⟨⟨_, _, hfin⟩, h⟩ ↦ by
    subst h
    have := (hfin PUnit.unit).of_injective (fun n ↦ (⟨n, rfl⟩ : natToPoint ⁻¹' {PUnit.unit}))
      fun _ _ hn ↦ congrArg Subtype.val hn
    exact not_finite ℕ⟩

/-- Non-instance: `* → ℝ`, `* ↦ 0` has finite fibres but is not a covering map.
Catches the covering condition dropped. Catalogue: nt-con-category-of-covers-with-finite-fibers. -/
theorem isEmpty_finiteCovering_pointToReal :
    IsEmpty {Y : FiniteCovering (TopCat.of ℝ) // Y.obj = Over.mk pointToReal} :=
  ⟨fun ⟨⟨_, hcov, _⟩, h⟩ ↦ by subst h; exact not_isCoveringMap_pointToReal hcov⟩

/-- Degenerate case: the empty cover `∅ → B` is an object of `FCovers_B` for every `B` (covering
maps need not be surjective, and its fibres are empty). Catches surjectivity or nonempty fibres
demanded of the objects, which would cost `FCovers_B` its initial object.
Catalogue: nt-con-category-of-covers-with-finite-fibers. -/
theorem nonempty_finiteCovering_emptyCover (B : TopCat.{u}) :
    Nonempty {Y : FiniteCovering B // Y.obj = Over.mk (emptyCover B)} :=
  ⟨⟨⟨Over.mk (emptyCover B), isCoveringMap_emptyCover B,
    fun _ ↦ @Subtype.finite PEmpty.{u + 1} Finite.of_subsingleton _⟩, rfl⟩⟩

end FiniteCoveringSanity

namespace FiniteCoveringSanity

/-- `isEmpty_finiteCovering_realToCircle` with `ℝ → ℝ/ℤ` written out: the universal cover of the
circle has the infinite fibre `ℤ`, so it is not in `FCovers_{S¹}`.
Catalogue: nt-con-category-of-covers-with-finite-fibers. -/
theorem isEmpty_finiteCovering_ofHom_coe_addCircle :
    IsEmpty {Y : FiniteCovering (TopCat.of (AddCircle (1 : ℝ))) //
      Y.obj = Over.mk (TopCat.ofHom ⟨(↑), AddCircle.continuous_mk' 1⟩ :
        TopCat.of ℝ ⟶ TopCat.of (AddCircle (1 : ℝ)))} :=
  isEmpty_finiteCovering_realToCircle

/-- `isEmpty_finiteCovering_pointToReal` with `* ↦ 0 ∈ ℝ` written out: finite fibres, but not a
covering map, so it is not in `FCovers_ℝ`. Catalogue: nt-con-category-of-covers-with-finite-fibers. -/
theorem isEmpty_finiteCovering_ofHom_const_zero_real :
    IsEmpty {Y : FiniteCovering (TopCat.of ℝ) //
      Y.obj = Over.mk (TopCat.ofHom ⟨fun _ : PUnit.{1} ↦ (0 : ℝ), continuous_const⟩ :
        TopCat.of PUnit.{1} ⟶ TopCat.of ℝ)} :=
  isEmpty_finiteCovering_pointToReal

/-- `isEmpty_finiteComponentCovering_pointToReal` with `* ↦ 0 ∈ ℝ` written out: one component,
but not a covering map, so it is not in `Cov(ℝ)`. Catches the covering condition dropped.
Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
theorem isEmpty_finiteComponentCovering_ofHom_const_zero_real :
    IsEmpty {Y : FiniteComponentCovering (TopCat.of ℝ) //
      Y.obj = Over.mk (TopCat.ofHom ⟨fun _ : PUnit.{1} ↦ (0 : ℝ), continuous_const⟩ :
        TopCat.of PUnit.{1} ⟶ TopCat.of ℝ)} :=
  isEmpty_finiteComponentCovering_pointToReal

/-- `natCard_fibre_threeToTwo` (first half) with `![0, 1, 1] : Fin 3 → Fin 2` written out: the
fibre over `1` has `2` elements. Catches the whole total space (3 elements) taken as the fibre.
Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
theorem natCard_fibre_ofHom_vecThree :
    Nat.card ((FiniteComponentCovering.fibre (1 : TopCat.of (Fin 2))).obj
      ⟨Over.mk (TopCat.ofHom ⟨![(0 : Fin 2), 1, 1], continuous_of_discreteTopology⟩ :
          TopCat.of (Fin 3) ⟶ TopCat.of (Fin 2)),
        IsCoveringMap.of_discreteTopology (E := Fin 3) (X := Fin 2) _,
        Finite.of_surjective (α := Fin 3) _ ConnectedComponents.surjective_coe⟩) = 2 :=
  natCard_fibre_threeToTwo.1

end FiniteCoveringSanity
