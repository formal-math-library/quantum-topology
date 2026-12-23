import Canon.Khovanov.SkewCubeComplex.Sanity
import Canon.Topology.Knot.Khovanov.Complex
import Canon.Topology.Knot.Khovanov.SkewCube.Sanity
import Canon.Topology.Knot.Khovanov.SkewCube.TotalComplex
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the complex of a skew cube

The maps `edge` along the edges of a skew cube: the structure map into `La`, zero into every other
subset and zero when `a` lies in `L`; their sum over `a`.  The objects of the complex: zero in
negative degrees and above the number of elements of the index set, the object at the empty
subset in degree `0`, the object at the whole set in the top degree, the binomial coefficient as
the number of summands.  The components of the
differential, its values on the sign square over the abelian groups, the two-term complex of a
morphism, the complex of a commutative cube twisted by signs and the complex of a plane diagram.
The complex is `KhovanovB.SkewCube.totalComplex` of the same cube.
-/

namespace CategoryTheory.SkewCube.ComplexSanity

universe v w

open CategoryTheory Limits

variable {I : Type} [DecidableEq I] {B : Type v} [Category.{w} B] [Preadditive B]

/-! ### The maps along the edges -/

/-- Along `a`, from `L` to a subset that equals `La`, the map is the structure map `ξ_a(L)`
followed by the identification of the two objects. -/
theorem edge_of_eq (V : SkewCube I B) (a : I) (L L' : Finset I) (ha : a ∉ L)
    (h : insert a L = L') : V.edge a L L' = V.map L a ha ≫ eqToHom (congrArg V.obj h) :=
  dif_pos ⟨ha, h⟩

/-- Along `a`, from `L` to `La`, the map is the structure map `ξ_a(L)`. -/
theorem edge_insert (V : SkewCube I B) (a : I) (L : Finset I) (ha : a ∉ L) :
    V.edge a L (insert a L) = V.map L a ha := by
  rw [edge_of_eq V a L _ ha rfl, eqToHom_refl, Category.comp_id]

/-- Along an element of `L` the map out of `L` is zero. -/
theorem edge_eq_zero_of_mem (V : SkewCube I B) (a : I) (L L' : Finset I) (ha : a ∈ L) :
    V.edge a L L' = 0 :=
  dif_neg fun h => h.1 ha

/-- Along `a` the map from `L` to a subset other than `La` is zero. -/
theorem edge_eq_zero_of_ne (V : SkewCube I B) (a : I) (L L' : Finset I) (h : insert a L ≠ L') :
    V.edge a L L' = 0 :=
  dif_neg fun h' => h h'.2

variable [Fintype I]

/-- From `L` to `La` only the map along `a` counts: the sum of the maps along all elements is
the structure map `ξ_a(L)`. -/
theorem sum_edge_insert (V : SkewCube I B) (a : I) (L : Finset I) (ha : a ∉ L) :
    ∑ b, V.edge b L (insert a L) = V.map L a ha := by
  rw [Finset.sum_eq_single a (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ a) h),
    edge_insert]
  refine dif_neg fun h => ?_
  have hmem : b ∈ insert a L := h.2 ▸ Finset.mem_insert_self b L
  rcases Finset.mem_insert.1 hmem with rfl | hbL
  · exact hb rfl
  · exact h.1 hbL

/-- From `L` to a subset that is not `La` for any `a` outside `L`, the sum of the maps along all
elements is zero. -/
theorem sum_edge_eq_zero (V : SkewCube I B) (L L' : Finset I)
    (h : ∀ a, a ∉ L → insert a L ≠ L') : ∑ a, V.edge a L L' = 0 :=
  Finset.sum_eq_zero fun a _ => dif_neg fun h' => h a h'.1 h'.2

/-! ### The objects of the complex -/

variable [HasFiniteBiproducts B]

/-- The object of the complex in a negative degree is zero. -/
theorem isZero_complexX_of_neg (V : SkewCube I B) (n : ℤ) (hn : n < 0) :
    IsZero (V.complexX n) := by
  have : IsEmpty {L : Finset I // (L.card : ℤ) = n} :=
    ⟨fun L => absurd (L.2 ▸ Int.natCast_nonneg L.1.card) (not_le.2 hn)⟩
  exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun L => isEmptyElim L)

/-- The object of the complex in a degree above the number of elements of the index set is
zero. -/
theorem isZero_complexX_of_card_lt (V : SkewCube I B) (n : ℤ) (hn : (Fintype.card I : ℤ) < n) :
    IsZero (V.complexX n) := by
  have : IsEmpty {L : Finset I // (L.card : ℤ) = n} :=
    ⟨fun L => absurd (L.2 ▸ Int.ofNat_le.2 (Finset.card_le_univ L.1)) (not_le.2 hn)⟩
  exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun L => isEmptyElim L)

/-- In degree `0` the object of the complex is the object at the empty subset. -/
theorem nonempty_complexX_zero_iso (V : SkewCube I B) : Nonempty (V.complexX 0 ≅ V.obj ∅) := by
  let _ : Unique {L : Finset I // (L.card : ℤ) = 0} :=
    ⟨⟨⟨∅, by rw [Finset.card_empty, Nat.cast_zero]⟩⟩, fun L =>
      Subtype.ext (Finset.card_eq_zero.1 (Int.ofNat_eq_zero.1 L.2))⟩
  exact ⟨biproductUniqueIso fun L : {L : Finset I // (L.card : ℤ) = 0} => V.obj L.1⟩

/-- In the top degree, the number of elements of the index set, the object of the complex is the
object at the whole set. -/
theorem nonempty_complexX_card_iso (V : SkewCube I B) :
    Nonempty (V.complexX (Fintype.card I) ≅ V.obj Finset.univ) := by
  let _ : Unique {L : Finset I // (L.card : ℤ) = Fintype.card I} :=
    ⟨⟨⟨Finset.univ, by rw [Finset.card_univ]⟩⟩, fun L =>
      Subtype.ext ((Finset.card_eq_iff_eq_univ L.1).1 (Int.ofNat_inj.1 L.2))⟩
  exact ⟨biproductUniqueIso fun L : {L : Finset I // (L.card : ℤ) = Fintype.card I} =>
    V.obj L.1⟩

/-- The number of summands.  For a cube on `n` indices over the abelian groups with the integers
at every vertex, the object of the complex in degree `k` is free of rank the binomial coefficient
`n` over `k`. -/
theorem finrank_complexX (n k : ℕ) (V : SkewCube (Fin n) (ModuleCat.{0} ℤ))
    (hV : ∀ L, V.obj L = ModuleCat.of ℤ ℤ) : Module.finrank ℤ (V.complexX k) = n.choose k := by
  obtain ⟨obj, map, anticomm⟩ := V
  obtain rfl : obj = fun _ => ModuleCat.of ℤ ℤ := funext hV
  have e := (ModuleCat.biproductIsoPi fun _ : {L : Finset (Fin n) // (L.card : ℤ) = k} =>
    ModuleCat.of ℤ ℤ).toLinearEquiv
  have h : Module.finrank ℤ ((⟨fun _ => ModuleCat.of ℤ ℤ, map, anticomm⟩ :
      SkewCube (Fin n) (ModuleCat.{0} ℤ)).complexX k) =
      Module.finrank ℤ ({L : Finset (Fin n) // (L.card : ℤ) = k} → ℤ) := e.finrank_eq
  rw [h, Module.finrank_fintype_fun_eq_card,
    Fintype.card_congr (Equiv.subtypeEquivRight fun L : Finset (Fin n) =>
      (Nat.cast_inj : ((L.card : ℤ) = k) ↔ L.card = k)), Fintype.card_finset_len, Fintype.card_fin]

/-! ### The components of the differential -/

/-- The objects of the complex are the direct sums `complexX`. -/
theorem complex_X (V : SkewCube I B) (n : ℤ) : V.complex.X n = V.complexX n :=
  rfl

/-- The component of the differential from the summand `V(L)` to the summand `V(L')` is the sum
of the maps along all elements of the index set. -/
theorem ι_complex_d_π (V : SkewCube I B) (n : ℤ) (L : {L : Finset I // (L.card : ℤ) = n})
    (L' : {L : Finset I // (L.card : ℤ) = n + 1}) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => V.obj L.1) L ≫
      V.complex.d n (n + 1) ≫
        biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n + 1} => V.obj L.1) L' =
      ∑ a, V.edge a L.1 L'.1 := by
  have hd : V.complex.d n (n + 1) = V.complexD n := CochainComplex.of_d _ _ _
  have key : biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => V.obj L.1) L ≫
      V.complexD n ≫
        biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n + 1} => V.obj L.1) L' =
      ∑ a, V.edge a L.1 L'.1 := by
    rw [complexD, biproduct.matrix_π, biproduct.ι_desc]
  rw [hd]
  exact key

/-- The component of the differential from the summand `V(L)` to the summand `V(La)` is the
structure map `ξ_a(L)`. -/
theorem ι_complex_d_π_insert (V : SkewCube I B) (n : ℤ)
    (L : {L : Finset I // (L.card : ℤ) = n}) (a : I) (ha : a ∉ L.1) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => V.obj L.1) L ≫
      V.complex.d n (n + 1) ≫
        biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n + 1} => V.obj L.1)
          ⟨insert a L.1, by rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, L.2]⟩ =
      V.map L.1 a ha := by
  rw [ι_complex_d_π, sum_edge_insert]

/-- The component of the differential from the summand `V(L)` to the summand `V(L')` is zero
when `L'` is not `La` for an element `a` outside `L`. -/
theorem ι_complex_d_π_eq_zero (V : SkewCube I B) (n : ℤ)
    (L : {L : Finset I // (L.card : ℤ) = n}) (L' : {L : Finset I // (L.card : ℤ) = n + 1})
    (h : ∀ a, a ∉ L.1 → insert a L.1 ≠ L'.1) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => V.obj L.1) L ≫
      V.complex.d n (n + 1) ≫
        biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n + 1} => V.obj L.1) L' = 0 := by
  rw [ι_complex_d_π, sum_edge_eq_zero V L.1 L'.1 h]

section Abelian

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The setting of the source.  An abelian category is preadditive and has finite direct sums, so
a skew cube over it has its complex, and the component of the differential from the summand
`V(L)` to the summand `V(La)` is the structure map `ξ_a(L)`. -/
theorem abelian_ι_complex_d_π_insert {A : Type v} [Category.{w} A] [Abelian A] (V : SkewCube I A)
    (n : ℤ) (L : {L : Finset I // (L.card : ℤ) = n}) (a : I) (ha : a ∉ L.1) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => V.obj L.1) L ≫
      V.complex.d n (n + 1) ≫
        biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n + 1} => V.obj L.1)
          ⟨insert a L.1, by rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, L.2]⟩ =
      V.map L.1 a ha :=
  ι_complex_d_π_insert V n L a ha

end Abelian

/-- The differential squares to zero. -/
theorem complex_d_comp_d (V : SkewCube I B) (n : ℤ) :
    V.complex.d n (n + 1) ≫ V.complex.d (n + 1) (n + 1 + 1) = 0 :=
  V.complex.d_comp_d _ _ _

/-! ### The other form of the notion -/

/-- The complex of a skew cube is the complex `KhovanovB.SkewCube.totalComplex` of the same
objects and structure maps. -/
theorem totalComplex_equivB (V : SkewCube I B) : (Sanity.equivB V).totalComplex = V.complex :=
  KhovanovB.SkewCubeComplexSanity.totalComplex_eq_complex (Sanity.equivB V)

/-- On the summand `V(L)` the differential is the sum, over the elements `a` outside `L`, of the
structure maps `ξ_a(L)` into the summands `V(La)`. -/
theorem ι_complex_d (V : SkewCube I B) (n : ℤ) (L : {L : Finset I // (L.card : ℤ) = n}) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => V.obj L.1) L ≫
      V.complex.d n (n + 1) = ∑ a : {a : I // a ∉ L.1}, V.map L.1 a.1 a.2 ≫
        biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n + 1} => V.obj L.1)
          ⟨insert a.1 L.1, by rw [Finset.card_insert_of_notMem a.2, Nat.cast_succ, L.2]⟩ := by
  have hd : V.complex.d n (n + 1) = V.complexD n := CochainComplex.of_d _ _ _
  have key : biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => V.obj L.1) L ≫
      V.complexD n = ∑ a : {a : I // a ∉ L.1}, V.map L.1 a.1 a.2 ≫
        biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n + 1} => V.obj L.1)
          ⟨insert a.1 L.1, by rw [Finset.card_insert_of_notMem a.2, Nat.cast_succ, L.2]⟩ := by
    refine biproduct.hom_ext _ _ fun L' => ?_
    rw [Category.assoc, complexD, biproduct.matrix_π, biproduct.ι_desc, Preadditive.sum_comp,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ L.1))) fun a _ ha =>
        edge_eq_zero_of_mem V a L.1 L'.1 (by simpa using ha),
      Finset.sum_subtype (Finset.univ.filter (· ∉ L.1))
        (fun a => by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ a)])
        fun a => V.edge a L.1 L'.1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Category.assoc, biproduct.ι_π]
    by_cases h : insert a.1 L.1 = L'.1
    · rw [dif_pos (Subtype.ext h), edge_of_eq V a.1 L.1 L'.1 a.2 h]
    · rw [dif_neg fun e => h (congrArg Subtype.val e), comp_zero,
        edge_eq_zero_of_ne V a.1 L.1 L'.1 h]
  rw [hd]
  exact key

/-! ### Examples -/

/-- The sign cube at an object `X` on a linearly ordered index set: `X` at every vertex, and on
the edge from `L` to `La` the identity of `X` multiplied by `-1` to the number of elements of `L`
below `a`. -/
def signCube (I : Type) [LinearOrder I] (X : B) : SkewCube I B :=
  Sanity.equivB.symm (KhovanovB.SkewCubeComplexSanity.signCube I X)

/-- The maps along the edges of the sign square over the abelian groups, with the integers at
every vertex: the identity out of the empty subset, `-1` from `{0}` to `{0, 1}` and the identity
from `{1}` to `{0, 1}`. -/
theorem signCube_edge :
    ((signCube (Fin 2) (ModuleCat.of ℤ ℤ)).edge 0 ∅ (insert 0 ∅)).hom (1 : ℤ) = (1 : ℤ) ∧
      ((signCube (Fin 2) (ModuleCat.of ℤ ℤ)).edge 1 ∅ (insert 1 ∅)).hom (1 : ℤ) = (1 : ℤ) ∧
      ((signCube (Fin 2) (ModuleCat.of ℤ ℤ)).edge 1 {0} (insert 1 {0})).hom (1 : ℤ) = (-1 : ℤ) ∧
      ((signCube (Fin 2) (ModuleCat.of ℤ ℤ)).edge 0 {1} (insert 0 {1})).hom (1 : ℤ) = (1 : ℤ) := by
  rw [edge_insert _ _ _ (by decide), edge_insert _ _ _ (by decide),
    edge_insert _ _ _ (by decide), edge_insert _ _ _ (by decide)]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- In the complex of the sign square the component of the differential from the summand at
`{0}` to the summand at `{0, 1}` is multiplication by `-1`, and the component from the summand
at `{1}` is the identity. -/
theorem signCube_ι_complex_d_π :
    (biproduct.ι (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 1} =>
        (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).obj L.1) ⟨{0}, by decide⟩ ≫
      (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).complex.d 1 (1 + 1) ≫
        biproduct.π (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 1 + 1} =>
          (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).obj L.1) ⟨insert 1 {0}, by decide⟩).hom
      (1 : ℤ) = (-1 : ℤ) ∧
    (biproduct.ι (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 1} =>
        (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).obj L.1) ⟨{1}, by decide⟩ ≫
      (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).complex.d 1 (1 + 1) ≫
        biproduct.π (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 1 + 1} =>
          (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).obj L.1) ⟨insert 0 {1}, by decide⟩).hom
      (1 : ℤ) = (1 : ℤ) := by
  rw [ι_complex_d_π_insert (signCube (Fin 2) (ModuleCat.of ℤ ℤ)) 1 ⟨{0}, by decide⟩ 1 (by decide),
    ι_complex_d_π_insert (signCube (Fin 2) (ModuleCat.of ℤ ℤ)) 1 ⟨{1}, by decide⟩ 0 (by decide)]
  exact ⟨rfl, rfl⟩

/-- The complex of a morphism.  For the skew cube of `f : X ⟶ Y` on an index set with one
element, the component of the differential from the summand at the empty subset, which is `X`,
to the summand at the whole set, which is `Y`, is `f`. -/
theorem ofHom_ι_complex_d_π {X Y : B} (f : X ⟶ Y) :
    biproduct.ι (fun L : {L : Finset Unit // (L.card : ℤ) = 0} => (Sanity.ofHom f).obj L.1)
        ⟨∅, by decide⟩ ≫ (Sanity.ofHom f).complex.d 0 (0 + 1) ≫
      biproduct.π (fun L : {L : Finset Unit // (L.card : ℤ) = 0 + 1} => (Sanity.ofHom f).obj L.1)
        ⟨insert () ∅, by decide⟩ =
      eqToHom (Sanity.ofHom_obj f).1 ≫ f ≫ eqToHom (Sanity.ofHom_obj f).2.symm := by
  rw [ι_complex_d_π_insert (Sanity.ofHom f) 0 ⟨∅, by decide⟩ () (Finset.notMem_empty _)]
  rfl

/-! ### The complexes of the sources -/

/-- The complex of a commutative cube.  A commutative cube `V` with signs `s` on its edges that
make every square anticommute gives a skew cube, and in its complex the component of the
differential from the summand `V(L)` to the summand `V(La)` is the structure map of `V` with its
sign. -/
theorem twist_ι_complex_d_π (V : CommCube I B) (s : Finset I → I → ℤ)
    (hs : ∀ L a b, a ∉ L → b ∉ L → a ≠ b →
      s L a * s (insert a L) b + s L b * s (insert b L) a = 0) (n : ℤ)
    (L : {L : Finset I // (L.card : ℤ) = n}) (a : I) (ha : a ∉ L.1) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => (Khovanov.signTwistCube V s hs).obj L.1)
        L ≫ (Khovanov.signTwistCube V s hs).complex.d n (n + 1) ≫
      biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n + 1} =>
        (Khovanov.signTwistCube V s hs).obj L.1)
          ⟨insert a L.1, by rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, L.2]⟩ =
      s L.1 a • V.structureMap L.1 a :=
  ι_complex_d_π_insert (Khovanov.signTwistCube V s hs) n L a ha

/-- The complex of a link diagram.  The complex of a cube of resolutions `Q` of a plane diagram
`D` is the complex of its skew cube: the component of its differential from the module of the
resolution `L` to the module of the resolution `La` is the map of `Q` along the edge, with the
orientation sign of the edge. -/
theorem cubeOfResolutions_ι_complex_d_π {D : Khovanov.PlaneDiagram} (Q : D.CubeOfResolutions)
    (n : ℤ) (L : {L : Finset D.crossingFinset // (L.card : ℤ) = n}) (a : D.crossingFinset)
    (ha : a ∉ L.1) :
    Q.signedCubeComplex = Q.signedCube.complex ∧
      biproduct.ι (fun L : {L : Finset D.crossingFinset // (L.card : ℤ) = n} =>
          Q.signedCube.obj L.1) L ≫ Q.signedCubeComplex.d n (n + 1) ≫
        biproduct.π (fun L : {L : Finset D.crossingFinset // (L.card : ℤ) = n + 1} =>
          Q.signedCube.obj L.1)
            ⟨insert a L.1, by rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, L.2]⟩ =
      D.crossingOrderSign L.1 a •
        Khovanov.GradedModule.toModuleCat.map (Q.toCommCube.structureMap L.1 a) :=
  ⟨rfl, ι_complex_d_π_insert Q.signedCube n L a ha⟩

end CategoryTheory.SkewCube.ComplexSanity
