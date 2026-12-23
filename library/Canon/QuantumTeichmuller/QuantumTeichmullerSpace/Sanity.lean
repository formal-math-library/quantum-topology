/-
Tests for the quantum Teichmüller space.
-/
import Canon.QuantumTeichmuller.QuantumTeichmullerSpace
import Canon.QuantumTeichmuller.ChekhovFockCoordinateChange
import Canon.QuantumTeichmuller.ClusterSeed.Sanity
import Canon.Lemmas.QuantumTeichmuller.ScaledCoordinateChange
import Canon.Lemmas.QuantumTeichmuller.QuantumTeichmullerSpace

/-!
# Tests for `FareySet.quantumTeichmullerSpace`

Throughout `x T` is the representative of the element `x` of the quantum Teichmüller space in
the fraction algebra of the triangulation `T`, `Y i` is the generator
`T.innerFractionGen κ i hi` of an inner edge and `Θ` is a family of Chekhov–Fock coordinate
changes.

* Every class has exactly one representative in each fraction algebra: for a triangulation `T`
  and an element `y` of its fraction algebra, exactly one element of the space has
  representative `y` there (`existsUnique_apply_eq`); the elements are the families compatible
  with one family of coordinate changes (`mem_quantumTeichmullerSpace_iff`), that is, with the
  coordinate change isomorphisms (`mem_iff_forall_isChekhovFockCoordinateChange`).
* The chart of a triangulation is an isomorphism of algebras from its fraction algebra onto the
  space, so that the operations of the space are those on the representatives in any one
  triangulation (`exists_algEquiv_apply`), and the space is a division algebra
  (`exists_mul_eq_one`, `one_ne_zero_of_triangulation`).
* The quotient is given back: two pairs `(T, y)` and `(T', y')` give the same element exactly
  when `y = Θ T T' y'` (`eq_iff_apply_eq`), and the space is the quotient of the disjoint union
  of the fraction algebras by this relation (`exists_surjective_sigma`).
* Values: the element with representative `Y i` in a re-indexed triangulation has
  representative `Y (α i)` in the triangulation (`apply_eq_of_apply_reindex_eq`); across a
  diagonal exchange in `i` the element with representative `Y i` has representative `(Y i)⁻¹`
  (`apply_eq_inv_of_isFlip`), and the generators of the exchanged edge are not glued to each other
  (`apply_ne_innerFractionGen_of_isFlip`); the elements with representatives `Y h` and `Y i` in
  one triangulation commute up to `κ ^ (2 * σ h i)` (`mul_eq_smul_mul_of_apply_eq`).
* Example: the torus with one puncture, whose edges are all inner, with the representatives
  across its diagonal exchange (`exists_puncturedTorus_apply`); its space is not commutative
  when `κ ^ 4 ≠ 1` (`puncturedTorus_exists_mul_ne_mul`).
* A surface without ideal triangulations has the zero algebra (`subsingleton_of_isEmpty`), and
  a surface without punctures is one (`subsingleton_of_isEmpty_cusps`).
* The classical limit: when `κ ^ 2 = 1`, in particular at `q = 1`, the space is commutative
  (`mul_comm_of_sq_eq_one`).
-/

namespace FareySet

namespace QuantumTeichmullerSpaceSanity

open IdealTriangulation

variable {X : Type*} [TopologicalSpace X] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → X} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  [IsDomain R] {κ : Rˣ}
  {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}
  {T T' : IdealTriangulation G p cusp ι} {i h : ι}

/-! ### Representatives -/

/-- The elements of the quantum Teichmüller space are the families of elements of the fraction
algebras that are compatible with one family of coordinate changes. -/
theorem mem_quantumTeichmullerSpace_iff (hΘ : IsCoordinateChange κ Θ)
    (x : ∀ T : IdealTriangulation G p cusp ι, T.InnerFractionAlgebra R κ) :
    x ∈ quantumTeichmullerSpace G p cusp ι κ ↔ ∀ T T', x T = Θ T T' (x T') :=
  quantumTeichmullerSpace.mem_iff hΘ x

/-- Link.  The elements of the quantum Teichmüller space are the families that every
Chekhov–Fock coordinate change isomorphism carries into themselves. -/
theorem mem_iff_forall_isChekhovFockCoordinateChange
    (x : ∀ T : IdealTriangulation G p cusp ι, T.InnerFractionAlgebra R κ) :
    x ∈ quantumTeichmullerSpace G p cusp ι κ ↔
      ∀ (T T' : IdealTriangulation G p cusp ι)
        (φ : T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ),
        IsChekhovFockCoordinateChange κ T T' φ → x T = φ (x T') := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  rw [quantumTeichmullerSpace.mem_iff hΘ]
  constructor
  · rintro hx T T' φ ⟨Θ', hΘ', rfl⟩
    rw [hΘ'.unique hΘ]
    exact hx T T'
  · exact fun hx T T' => hx T T' _ ⟨Θ, hΘ, rfl⟩

/-- **Every class has exactly one representative in each fraction algebra.**  For an ideal
triangulation `T` and an element `y` of its fraction algebra, exactly one element of the
quantum Teichmüller space has the representative `y` in the fraction algebra of `T`. -/
theorem existsUnique_apply_eq (κ : Rˣ) (T : IdealTriangulation G p cusp ι)
    (y : T.InnerFractionAlgebra R κ) :
    ∃! x : quantumTeichmullerSpace G p cusp ι κ, x.1 T = y :=
  quantumTeichmullerSpace.existsUnique_apply_eq κ T y

/-- The chart of a triangulation: the map that sends an element of the fraction algebra of `T`
to the class that it represents is an isomorphism of algebras onto the quantum Teichmüller
space.  Sums, products and multiples of classes are thus computed on their representatives in
the fraction algebra of `T`, whichever triangulation `T` is chosen. -/
theorem exists_algEquiv_apply (κ : Rˣ) (T : IdealTriangulation G p cusp ι) :
    ∃ e : T.InnerFractionAlgebra R κ ≃ₐ[R] quantumTeichmullerSpace G p cusp ι κ,
      ∀ y, (e y).1 T = y :=
  quantumTeichmullerSpace.exists_algEquiv_apply κ T

/-- The quantum Teichmüller space is a division algebra: every element other than zero has an
inverse. -/
theorem exists_mul_eq_one (x : quantumTeichmullerSpace G p cusp ι κ) (hx : x ≠ 0) :
    ∃ y : quantumTeichmullerSpace G p cusp ι κ, x * y = 1 ∧ y * x = 1 := by
  by_cases hne : Nonempty (IdealTriangulation G p cusp ι)
  swap
  · exact absurd (Subtype.ext (funext fun T => (hne ⟨T⟩).elim)) hx
  obtain ⟨T⟩ := hne
  obtain ⟨e, -⟩ := exists_algEquiv_apply (R := R) κ T
  have h0 : e.symm x ≠ 0 := fun h => hx (by simpa using congrArg e h)
  refine ⟨e (e.symm x)⁻¹, ?_, ?_⟩
  · nth_rewrite 1 [← e.apply_symm_apply x]
    rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  · nth_rewrite 2 [← e.apply_symm_apply x]
    rw [← map_mul, inv_mul_cancel₀ h0, map_one]

/-- When the surface has an ideal triangulation, the quantum Teichmüller space is not the zero
algebra. -/
theorem one_ne_zero_of_triangulation (κ : Rˣ) (T : IdealTriangulation G p cusp ι) :
    (1 : quantumTeichmullerSpace G p cusp ι κ) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : quantumTeichmullerSpace G p cusp ι κ => x.1 T) h
  exact one_ne_zero h1

/-- Degenerate case.  For a surface without ideal triangulations the quantum Teichmüller space
is the zero algebra. -/
theorem subsingleton_of_isEmpty [IsEmpty (IdealTriangulation G p cusp ι)] (κ : Rˣ) :
    Subsingleton (quantumTeichmullerSpace G p cusp ι κ) :=
  ⟨fun _ _ => Subtype.ext (funext fun T => isEmptyElim T)⟩

/-! ### The quotient of the disjoint union -/

/-- The gluing relation: the class of `x T` in the fraction algebra of `T` and the class of
`x' T'` in the fraction algebra of `T'` are the same element exactly when
`x T = Θ T T' (x' T')`. -/
theorem eq_iff_apply_eq (hΘ : IsCoordinateChange κ Θ)
    (x x' : quantumTeichmullerSpace G p cusp ι κ) (T T' : IdealTriangulation G p cusp ι) :
    x = x' ↔ x.1 T = Θ T T' (x'.1 T') := by
  rw [← (mem_quantumTeichmullerSpace_iff hΘ x'.1).1 x'.2 T T']
  constructor
  · rintro rfl
    rfl
  · exact fun h => (existsUnique_apply_eq κ T _).unique h rfl

/-- The source's quotient is given back: when the surface has an ideal triangulation, the
quantum Teichmüller space is the quotient of the disjoint union of the fraction algebras of the
triangulations by the relation `(T, y) ∼ (T', y')` when `y = Θ T T' y'`.  The map `f` sends a
pair `(T, y)` to the element with representative `y` in the fraction algebra of `T`; it is onto,
and two pairs have the same image exactly when they are related. -/
theorem exists_surjective_sigma (hΘ : IsCoordinateChange κ Θ)
    (T₀ : IdealTriangulation G p cusp ι) :
    ∃ f : (Σ T : IdealTriangulation G p cusp ι, T.InnerFractionAlgebra R κ) →
        quantumTeichmullerSpace G p cusp ι κ,
      Function.Surjective f ∧ (∀ a, (f a).1 a.1 = a.2) ∧
        ∀ a b, f a = f b ↔ a.2 = Θ a.1 b.1 b.2 := by
  choose f hf using fun a : Σ T : IdealTriangulation G p cusp ι, T.InnerFractionAlgebra R κ =>
    (existsUnique_apply_eq κ a.1 a.2).exists
  refine ⟨f, fun x => ⟨⟨T₀, x.1 T₀⟩, ?_⟩, hf, fun a b => ?_⟩
  · exact (existsUnique_apply_eq κ T₀ (x.1 T₀)).unique (hf _) rfl
  · rw [eq_iff_apply_eq hΘ (f a) (f b) a.1 b.1, hf a, hf b]

/-! ### Values -/

/-- Value.  The element with representative `Y i` in the re-indexed triangulation
`T.reindex α` has representative `Y (α i)` in `T`. -/
theorem apply_eq_of_apply_reindex_eq (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (x : quantumTeichmullerSpace G p cusp ι κ) (hi : T.IsInnerEdge (α i))
    (hi' : (T.reindex α).IsInnerEdge i)
    (hx : x.1 (T.reindex α) = (T.reindex α).innerFractionGen κ i hi') :
    x.1 T = T.innerFractionGen κ (α i) hi := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  rw [quantumTeichmullerSpace.apply_eq hΘ x T (T.reindex α), hx, hΘ.2.2.1 T α i hi hi']

/-- Value.  If `T'` is the diagonal exchange of `T` in the edge `i`, the element with
representative `Y i` in the fraction algebra of `T'` has representative `(Y i)⁻¹` in that of
`T`. -/
theorem apply_eq_inv_of_isFlip (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i)
    (hi' : T'.IsInnerEdge i) (x : quantumTeichmullerSpace G p cusp ι κ)
    (hx : x.1 T' = T'.innerFractionGen κ i hi') :
    x.1 T = (T.innerFractionGen κ i hi)⁻¹ := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  rw [quantumTeichmullerSpace.apply_eq hΘ x T T', hx, (hΘ.2.2.2 T T' i hi hi' hf).1]

/-- Non-example.  The generators of the exchanged edge of a diagonal exchange are not glued to
each other: no element of the space has representative `Y i` on both sides. -/
theorem apply_ne_innerFractionGen_of_isFlip (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i)
    (hi' : T'.IsInnerEdge i) (x : quantumTeichmullerSpace G p cusp ι κ)
    (hx : x.1 T' = T'.innerFractionGen κ i hi') : x.1 T ≠ T.innerFractionGen κ i hi := by
  rw [apply_eq_inv_of_isFlip hf hi hi' x hx]
  exact inv_innerFractionGen_ne κ T i hi

/-- Value.  The elements with representatives `Y h` and `Y i` in the fraction algebra of one
triangulation satisfy the relation of the Chekhov–Fock algebra:
`x * y = κ ^ (2 * σ h i) • (y * x)`. -/
theorem mul_eq_smul_mul_of_apply_eq (T : IdealTriangulation G p cusp ι) (hh : T.IsInnerEdge h)
    (hi : T.IsInnerEdge i) (x y : quantumTeichmullerSpace G p cusp ι κ)
    (hx : x.1 T = T.innerFractionGen κ h hh) (hy : y.1 T = T.innerFractionGen κ i hi) :
    x * y = ((κ ^ (2 * T.adjacency h i) : Rˣ) : R) • (y * x) := by
  refine (existsUnique_apply_eq κ T (x.1 T * y.1 T)).unique rfl ?_
  change ((κ ^ (2 * T.adjacency h i) : Rˣ) : R) • (y.1 T * x.1 T) = x.1 T * y.1 T
  rw [hx, hy, innerFractionGen_mul_comm κ T h i hh hi]

/-! ### The torus with one puncture -/

section PuncturedTorus

open Modular

/-- Example.  The torus with one puncture, a punctured surface without boundary whose ideal
triangulations have three edges, all of them inner.  It has a diagonal exchange `T'` in the
edge `1`, and the elements of its quantum Teichmüller space with representatives `Y 1` and
`Y 2` in the fraction algebra of `T'` have the representatives `(Y 1)⁻¹` and
`(1 + κ Y 1) (1 + κ ^ 3 Y 1) Y 2` in the fraction algebra of the first triangulation. -/
theorem exists_puncturedTorus_apply (κ : Rˣ) :
    ∃ T' : ModelTriangulation torusGroup Cusp (Fin 3), puncturedTorus.IsFlip T' 1 ∧
      ∃ (h1 : puncturedTorus.IsInnerEdge 1) (h2 : puncturedTorus.IsInnerEdge 2)
        (h1' : T'.IsInnerEdge 1) (h2' : T'.IsInnerEdge 2),
        ∀ x : quantumTeichmullerSpace torusGroup (modelProj torusGroup Cusp (Fin 3))
          (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) κ,
        (x.1 T' = T'.innerFractionGen κ 1 h1' →
          x.1 puncturedTorus = (puncturedTorus.innerFractionGen κ 1 h1)⁻¹) ∧
        (x.1 T' = T'.innerFractionGen κ 2 h2' →
          x.1 puncturedTorus = (1 + (κ : R) • puncturedTorus.innerFractionGen κ 1 h1) *
            (1 + (κ : R) ^ 3 • puncturedTorus.innerFractionGen κ 1 h1) *
              puncturedTorus.innerFractionGen κ 2 h2) := by
  obtain ⟨T', hf, -⟩ := exists_isFlip_puncturedTorus
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange torusGroup
    (modelProj torusGroup Cusp (Fin 3)) (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) R κ
  have h1 := ClusterSeedSanity.puncturedTorus_isInnerEdge puncturedTorus 1
  have h2 := ClusterSeedSanity.puncturedTorus_isInnerEdge puncturedTorus 2
  have h1' := ClusterSeedSanity.puncturedTorus_isInnerEdge T' 1
  have h2' := ClusterSeedSanity.puncturedTorus_isInnerEdge T' 2
  refine ⟨T', hf, h1, h2, h1', h2', fun x => ?_⟩
  obtain ⟨e1, e2⟩ := ClusterSeedSanity.puncturedTorus_apply_innerFractionGen κ Θ hΘ hf h1 h2
    h1' h2'
  exact ⟨fun hx => by rw [quantumTeichmullerSpace.apply_eq hΘ x puncturedTorus T', hx, e1],
    fun hx => by rw [quantumTeichmullerSpace.apply_eq hΘ x puncturedTorus T', hx, e2]⟩

/-- Value.  The quantum Teichmüller space of the torus with one puncture is not commutative
when `κ ^ 4 ≠ 1`: the elements with representatives `Y 1` and `Y 0` in the fraction algebra of
the triangulation `puncturedTorus` satisfy `x * y = κ ^ 4 • (y * x)` and do not commute. -/
theorem puncturedTorus_exists_mul_ne_mul (κ : Rˣ) (hκ : (κ : R) ^ 4 ≠ 1) :
    ∃ x y : quantumTeichmullerSpace torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) κ,
      x * y = ((κ ^ 4 : Rˣ) : R) • (y * x) ∧ x * y ≠ y * x := by
  have h1 : puncturedTorus.IsInnerEdge 1 := ClusterSeedSanity.puncturedTorus_isInnerEdge _ 1
  have h0 : puncturedTorus.IsInnerEdge 0 := ClusterSeedSanity.puncturedTorus_isInnerEdge _ 0
  obtain ⟨x, hx, -⟩ := existsUnique_apply_eq κ puncturedTorus
    (puncturedTorus.innerFractionGen (R := R) κ 1 h1)
  obtain ⟨y, hy, -⟩ := existsUnique_apply_eq κ puncturedTorus
    (puncturedTorus.innerFractionGen (R := R) κ 0 h0)
  have key := mul_eq_smul_mul_of_apply_eq puncturedTorus h1 h0 x y hx hy
  have ha : puncturedTorus.adjacency 1 0 = 2 := (adjacency_puncturedTorus 1 0).trans (by decide)
  have e4 : (κ ^ (2 * 2 : ℤ) : Rˣ) = κ ^ (4 : ℕ) := by
    rw [show (2 * 2 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
  rw [ha, e4] at key
  refine ⟨x, y, key, fun hc => ?_⟩
  rw [hc] at key
  have h2 := congrArg (fun z : quantumTeichmullerSpace torusGroup
    (modelProj torusGroup Cusp (Fin 3)) (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) κ =>
    z.1 puncturedTorus) key
  refine smul_ne_self κ puncturedTorus 1 h1 (r := ((κ ^ 4 : Rˣ) : R)) ?_ ?_ h2.symm
  · rwa [Units.val_pow_eq_pow_val]
  · change y.1 puncturedTorus * x.1 puncturedTorus ≠ 0
    rw [hx, hy]
    exact mul_ne_zero (innerFractionGen_ne_zero κ _ 0 h0) (innerFractionGen_ne_zero κ _ 1 h1)

end PuncturedTorus

/-! ### The classical limit and surfaces without punctures -/

omit [DecidableEq ι] in
open Skein.QuantumTorus Skein.QuantumTorus.FractionField in
/-- When `κ ^ 2 = 1` the fraction algebra on the inner edges of a triangulation is commutative:
its generators commute, and it is generated by them as a division algebra. -/
theorem innerFractionAlgebra_mul_comm (hκ : κ ^ 2 = 1) (T : IdealTriangulation G p cusp ι)
    (x y : T.InnerFractionAlgebra R κ) : x * y = y * x := by
  have he : ∀ a b : {i : ι // T.IsInnerEdge i} → ℤ,
      toFractionField κ T.edgeFormInner (e κ T.edgeFormInner a) *
        toFractionField κ T.edgeFormInner (e κ T.edgeFormInner b) =
      toFractionField κ T.edgeFormInner (e κ T.edgeFormInner b) *
        toFractionField κ T.edgeFormInner (e κ T.edgeFormInner a) := by
    intro a b
    have hab : T.edgeFormInner b a = -T.edgeFormInner a b := T.edgeForm_antisymm _ _
    rw [← map_mul, ← map_mul, e_mul_e_comm, hab, sub_neg_eq_add, ← two_mul, zpow_mul,
      zpow_ofNat, hκ, one_zpow, Units.val_one, one_smul]
  have h1 : ∀ (z : FractionField R κ T.edgeFormInner) (a : {i : ι // T.IsInnerEdge i} → ℤ),
      toFractionField κ T.edgeFormInner (e κ T.edgeFormInner a) * z =
        z * toFractionField κ T.edgeFormInner (e κ T.edgeFormInner a) := by
    intro z a
    have hS : Subalgebra.centralizer R
        (Set.range fun a => toFractionField κ T.edgeFormInner (e κ T.edgeFormInner a)) = ⊤ :=
      eq_top_of_inv_mem _
        (fun a => (Subalgebra.mem_centralizer_iff R).2 (by
          rintro _ ⟨b, rfl⟩
          exact he b a))
        (fun z hz => (Subalgebra.mem_centralizer_iff R).2 fun g hg =>
          (show Commute g z from (Subalgebra.mem_centralizer_iff R).1 hz g hg).inv_right₀.eq)
    have hz : z ∈ Subalgebra.centralizer R
        (Set.range fun a => toFractionField κ T.edgeFormInner (e κ T.edgeFormInner a)) := by
      rw [hS]
      exact Algebra.mem_top
    exact (Subalgebra.mem_centralizer_iff R).1 hz _ ⟨a, rfl⟩
  have h2 : Subalgebra.center R (FractionField R κ T.edgeFormInner) = ⊤ :=
    eq_top_of_inv_mem _ (fun a => Subalgebra.mem_center_iff.2 fun z => (h1 z a).symm)
      (fun z hz => Subalgebra.mem_center_iff.2 fun b =>
        (show Commute b z from Subalgebra.mem_center_iff.1 hz b).inv_right₀.eq)
  have key : ∀ u v : FractionField R κ T.edgeFormInner, u * v = v * u := by
    intro u v
    have hu : u ∈ Subalgebra.center R (FractionField R κ T.edgeFormInner) := by
      rw [h2]
      exact Algebra.mem_top
    exact (Subalgebra.mem_center_iff.1 hu v).symm
  exact key x y

/-- Degenerate case `q = 1`.  When `κ ^ 2 = 1`, in particular for `κ = 1`, the quantum
Teichmüller space is commutative: it is the field of fractions of the commutative algebra of
the Laurent polynomials in the coordinates of the inner edges of any one triangulation. -/
theorem mul_comm_of_sq_eq_one (hκ : κ ^ 2 = 1) (x y : quantumTeichmullerSpace G p cusp ι κ) :
    x * y = y * x := by
  by_cases hne : Nonempty (IdealTriangulation G p cusp ι)
  swap
  · exact Subtype.ext (funext fun T => (hne ⟨T⟩).elim)
  obtain ⟨T⟩ := hne
  obtain ⟨e, -⟩ := exists_algEquiv_apply (R := R) κ T
  have h := congrArg e (innerFractionAlgebra_mul_comm hκ T (e.symm x) (e.symm y))
  rwa [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply] at h

/-- Degenerate case.  A surface without punctures, whose universal cover has no cusps, has no
ideal triangulation, and its quantum Teichmüller space is the zero algebra. -/
theorem subsingleton_of_isEmpty_cusps [IsEmpty C] (κ : Rˣ) :
    Subsingleton (quantumTeichmullerSpace G p cusp ι κ) :=
  have : IsEmpty (IdealTriangulation G p cusp ι) :=
    ⟨fun T => T.exists_three.elim fun a _ => isEmptyElim a⟩
  subsingleton_of_isEmpty κ

end QuantumTeichmullerSpaceSanity

end FareySet
