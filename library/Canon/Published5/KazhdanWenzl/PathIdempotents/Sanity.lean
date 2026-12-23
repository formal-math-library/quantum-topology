/-
Tests for systems of path idempotents.
-/
import Canon.Lemmas.Published5.HeckeCharacter
import Canon.Lemmas.Published5.PathIdempotents
import Canon.Lemmas.Published5.PathIdempotentsSum
import Canon.Lemmas.Published5.PathIdempotentsUnique
import Canon.Lemmas.Published5.VectorPowers
import Canon.Published5.KazhdanWenzl.PathIdempotents
import Canon.Published5.VectorTower
import Mathlib.Combinatorics.Quiver.SingleObj

/-!
# Tests for systems of path idempotents

The idempotents of all paths of the same length are orthogonal and add up to `1`, each of them is
minimal, and they are the diagonal elements of a basis of matrix units, as in the source. The sums
over the paths with the same end are the minimal central idempotents. In a graph without multiple
arrows the idempotents are determined by the simple summands at the vertices. For the graph of the
Young diagrams with at most `n` rows they are the path idempotents of the Hecke algebras, and there
is no other system.

Examples: the vector comodule of quantum `SL(n)`, for the graph of the Young diagrams with at most
`n` rows; a vector space with a finite basis, for the graph with one vertex and one arrow for each
basis vector. Non-examples: the plane, for the graph with one vertex and one arrow; a vector space
of infinite dimension, for every graph.
-/

namespace Published5.KazhdanWenzl

namespace PathIdempotentsSanity

open CategoryTheory Limits MonoidalCategory BraidRep FrobeniusSchur HeckeAlgebraB.Seminormal Quiver
open QuantumGroup QuantumGroup.OqSL

universe w v u v₁ u₁

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {X : C} {V : Type u₁} [Quiver.{v₁} V]
  [∀ x : V, Fintype (Star x)] {o : V}
  (P : PathIdempotents k X o) {m : ℕ}

/-- The idempotents of two different paths of the same length are orthogonal, also if the paths have
different ends. -/
theorem idem_comp_idem_of_ne {s t : Σ x, Path o x} (h : s ≠ t) (hs : s.2.length = m)
    (ht : t.2.length = m) : P.idem s.2 hs ≫ P.idem t.2 ht = 0 :=
  P.idem_comp_idem_of_ne (s := ⟨s, hs⟩) (t := ⟨t, ht⟩) fun h' => h (congrArg Subtype.val h')

/-- If only one arrow leaves the vertex `o`, then the idempotent of this arrow is `1`. -/
theorem idem_arrow [Unique (Star o)] :
    P.idem (Path.nil.cons (default : Star o).2) rfl = 𝟙 (tensorPow X 1) := by
  have h : addStrand (𝟙 (tensorPow X 0)) = ∑ e : Star o, P.idem (Path.nil.cons e.2) rfl :=
    (congrArg addStrand P.idem_nil).symm.trans (P.addStrand_idem Path.nil rfl)
  exact (addStrand_id.symm.trans (h.trans (Fintype.sum_unique _))).symm

/-- The idempotents of all paths with `m` arrows add up to `1`. -/
theorem sum_idem (m : ℕ) [Fintype (PathsOfLength o m)] :
    ∑ t : PathsOfLength o m, P.idem t.1.2 t.2 = 𝟙 (tensorPow X m) :=
  P.sum_idem m

/-- The idempotent of a path is minimal: it is not the sum of two orthogonal idempotents. -/
theorem eq_zero_or_eq_of_idem {x : V} (t : Path o x) (ht : t.length = m)
    (e : tensorPow X m ⟶ tensorPow X m) (he : e ≫ e = e) (h : P.idem t ht ≫ e = e)
    (h' : e ≫ P.idem t ht = e) : e = 0 ∨ e = P.idem t ht := by
  obtain ⟨c, hc⟩ := P.exists_eq_smul t ht e
  rw [h', h] at hc
  have h1 : (c * c - c) • P.idem t ht = 0 := by
    rw [hc, Linear.smul_comp, Linear.comp_smul, P.idem_comp_self, smul_smul] at he
    rw [sub_smul, he, sub_self]
  have h2 : c * (c - 1) = 0 := by
    rw [mul_sub, mul_one]
    exact (smul_eq_zero.1 h1).resolve_right (P.idem_ne_zero t ht)
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact Or.inl (by rw [hc, h3, zero_smul])
  · exact Or.inr (by rw [hc, sub_eq_zero.1 h3, one_smul])

/-- The idempotents of the paths with `m` arrows are the diagonal elements of a basis of matrix
units, which is indexed by the pairs of paths with the same end. -/
theorem exists_matrix_units (m : ℕ) :
    ∃ E : Module.Basis {p : PathsOfLength o m × PathsOfLength o m // p.1.1.1 = p.2.1.1} k
        (tensorPow X m ⟶ tensorPow X m),
      (∀ t : PathsOfLength o m, E ⟨(t, t), rfl⟩ = P.idem t.1.2 t.2) ∧
      (∀ (s t u : PathsOfLength o m) (h : s.1.1 = t.1.1) (h' : t.1.1 = u.1.1),
        E ⟨(s, t), h⟩ ≫ E ⟨(t, u), h'⟩ = E ⟨(s, u), h.trans h'⟩) ∧
      ∀ p q, p.1.2 ≠ q.1.1 → E p ≫ E q = 0 :=
  P.exists_matrixUnits m

include P in
/-- The dimension of the algebra of endomorphisms of the tensor power is the number of pairs of
paths with `m` arrows and the same end. -/
theorem finrank_end (m : ℕ) :
    Module.finrank k (tensorPow X m ⟶ tensorPow X m) =
      Nat.card {p : PathsOfLength o m × PathsOfLength o m // p.1.1.1 = p.2.1.1} :=
  P.finrank_end m

/-- The sum of the idempotents of the paths with a given end is central. -/
theorem sum_idem_comm [DecidableEq V] [Fintype (PathsOfLength o m)] (x : V)
    (f : tensorPow X m ⟶ tensorPow X m) :
    (∑ t : PathsOfLength o m with t.1.1 = x, P.idem t.1.2 t.2) ≫ f =
      f ≫ ∑ t : PathsOfLength o m with t.1.1 = x, P.idem t.1.2 t.2 := by
  have key : ∀ A B : Finset (PathsOfLength o m), (∀ s ∈ A, ∀ t ∈ B, s.1.1 ≠ t.1.1) →
      (∑ s ∈ A, P.idem s.1.2 s.2) ≫ f ≫ (∑ t ∈ B, P.idem t.1.2 t.2) = 0 := by
    intro A B h
    rw [Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Preadditive.comp_sum, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun t ht => P.idem_comp_comp_of_ne (h s hs t ht) _ _ _ _ f
  have h1 := key (Finset.univ.filter fun t => t.1.1 = x) (Finset.univ.filter fun t => ¬ t.1.1 = x)
    fun s hs t ht h => (Finset.mem_filter.1 ht).2 (h.symm.trans (Finset.mem_filter.1 hs).2)
  have h2 := key (Finset.univ.filter fun t => ¬ t.1.1 = x) (Finset.univ.filter fun t => t.1.1 = x)
    fun s hs t ht h => (Finset.mem_filter.1 hs).2 (h.trans (Finset.mem_filter.1 ht).2)
  have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun t : PathsOfLength o m => t.1.1 = x) fun t => P.idem t.1.2 t.2).trans (P.sum_idem m)
  generalize (∑ t : PathsOfLength o m with t.1.1 = x, P.idem t.1.2 t.2) = z at *
  generalize (∑ t : PathsOfLength o m with ¬ t.1.1 = x, P.idem t.1.2 t.2) = z' at *
  calc z ≫ f = z ≫ f ≫ (z + z') := by rw [h, Category.comp_id]
    _ = (z + z') ≫ f ≫ z := by
      rw [Preadditive.comp_add, Preadditive.comp_add, h1, Preadditive.add_comp, h2]
    _ = f ≫ z := by rw [h, Category.id_comp]

/-- The sum of the idempotents of the paths with a given end is minimal among the central
idempotents. -/
theorem sum_idem_minimal [DecidableEq V] [Fintype (PathsOfLength o m)] (x : V)
    (e : tensorPow X m ⟶ tensorPow X m) (he : e ≫ e = e) (hc : ∀ f, e ≫ f = f ≫ e) :
    (∑ t : PathsOfLength o m with t.1.1 = x, P.idem t.1.2 t.2) ≫ e = 0 ∨
      (∑ t : PathsOfLength o m with t.1.1 = x, P.idem t.1.2 t.2) ≫ e =
        ∑ t : PathsOfLength o m with t.1.1 = x, P.idem t.1.2 t.2 := by
  have h1 : ∀ t : PathsOfLength o m, P.idem t.1.2 t.2 ≫ e = 0 ∨
      P.idem t.1.2 t.2 ≫ e = P.idem t.1.2 t.2 := by
    intro t
    have h3 := P.idem_comp_self t.1.2 t.2
    have h4 := hc (P.idem t.1.2 t.2)
    refine eq_zero_or_eq_of_idem P t.1.2 t.2 _ ?_ ?_ ?_
    · rw [Category.assoc, ← Category.assoc e, h4, Category.assoc, he, ← Category.assoc, h3]
    · rw [← Category.assoc, h3]
    · rw [Category.assoc, h4, ← Category.assoc, h3]
  have h2 : ∀ s t : PathsOfLength o m, s.1.1 = t.1.1 → P.idem s.1.2 s.2 ≫ e = 0 →
      P.idem t.1.2 t.2 ≫ e = 0 := by
    intro s t h h3
    obtain ⟨a, b, h4, h5, h6, h7⟩ := P.exists_equivalent h
    rw [← h5, Category.assoc, ← hc, ← h7, Category.assoc, ← Category.assoc (P.idem s.1.2 s.2), h3,
      Limits.zero_comp, Limits.comp_zero]
  rw [Preadditive.sum_comp]
  by_cases h : ∃ s : PathsOfLength o m, s.1.1 = x ∧ P.idem s.1.2 s.2 ≫ e = 0
  · obtain ⟨s, hs, h3⟩ := h
    exact Or.inl (Finset.sum_eq_zero fun t ht =>
      h2 s t (hs.trans (Finset.mem_filter.1 ht).2.symm) h3)
  · refine Or.inr (Finset.sum_congr rfl fun t ht => (h1 t).resolve_left fun h3 => h ⟨t, ?_, h3⟩)
    exact (Finset.mem_filter.1 ht).2

/-- In a graph without multiple arrows the idempotents are determined by the simple summands at the
vertices: two systems are equal if the idempotents that they give to paths with different ends are
orthogonal. -/
theorem idem_eq [∀ x y : V, Subsingleton (x ⟶ y)] (P' : PathIdempotents k X o)
    (h : ∀ {x y : V} (_ : x ≠ y) (s : Path o x) (t : Path o y) {m : ℕ} (hs : s.length = m)
      (ht : t.length = m), P.idem s hs ≫ P'.idem t ht = 0) {x : V} (t : Path o x)
    (ht : t.length = m) : P.idem t ht = P'.idem t ht :=
  PathIdempotents.idem_eq h t ht

end General

section Strands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- With one more factor on the right, an automorphism of `X ⊗ X` acts on the same two neighbouring
factors. -/
theorem addStrand_atPair (J : X ⊗ X ≅ X ⊗ X) (m : ℕ) (i : Fin m) :
    addStrand (atPair J m i).hom = (atPair J (m + 1) i.castSucc).hom :=
  Published5.KazhdanWenzl.addStrand_atPair J m i

end Strands

section Examples

variable {k : Type u} [Field k]

/-- **The path idempotents of the Hecke algebra.** The path idempotents of a Hecke tower, one for
each standard tableau with at most `n` rows, form a system for the graph of the Young diagrams with
at most `n` rows. -/
theorem tower_system {C : Type w} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {q : k} {hq : IsGeneric q} {n : ℕ} {X : C}
    (H : HeckeTower hq n X) : ∃ P : PathIdempotents k X (YoungGraph.root n),
      ∀ {μ : YoungGraph n} (t : Path (YoungGraph.root n) μ) {m : ℕ} (ht : t.length = m),
        P.idem t ht = H.idempotent (YoungGraph.cellSeq t ht).card_shape
          (Tableau.ofCellSeq (YoungGraph.cellSeq t ht)) :=
  ⟨H.pathIdempotents, fun _ _ _ => rfl⟩

/-- For the graph of the Young diagrams with at most `n` rows there is no other system: the laws
determine the path idempotents of the Hecke algebra. -/
theorem system_eq_tower {C : Type w} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {q : k} {hq : IsGeneric q}
    {n : ℕ} {X : C} (H : HeckeTower hq n X) (P : PathIdempotents k X (YoungGraph.root n))
    {μ : YoungGraph n} (t : Path (YoungGraph.root n) μ) {m : ℕ} (ht : t.length = m) :
    P.idem t ht = H.idempotent (YoungGraph.cellSeq t ht).card_shape
      (Tableau.ofCellSeq (YoungGraph.cellSeq t ht)) :=
  P.idem_eq_idem H.pathIdempotents t ht

/-- The vector comodule of quantum `SL(n)` has a system of path idempotents for the graph of the
Young diagrams with at most `n` rows: the path idempotents of the Hecke algebras. -/
theorem vector_system {q : kˣ} (hq : IsGeneric ((q : k) ^ 2)) (n : ℕ) :
    ∃ P : PathIdempotents k (vectorComodule q n) (YoungGraph.root n),
      ∀ {μ : YoungGraph n} (t : Path (YoungGraph.root n) μ) {m : ℕ} (ht : t.length = m),
        P.idem t ht = OqSL.heckeAction q n m (pathIdempotent hq (YoungGraph.cellSeq t ht)) :=
  ⟨(OqSL.vectorTower n hq).pathIdempotents, fun t m ht => by
    rw [← OqSL.vectorTower_hom n hq]
    rfl⟩

/-- The space with one basis vector for each element `i` of a finite set has a system for the graph
with one vertex and one arrow for each `i`. The idempotent of a path is the tensor product of the
projections onto the lines of the basis vectors of its arrows. -/
theorem space_system {ι : Type} [Fintype ι] [DecidableEq ι] [∀ x : SingleObj ι, Fintype (Star x)] :
    ∃ P : PathIdempotents k (ModuleCat.of k (ι → k)) (SingleObj.star ι), ∀ {x y : SingleObj ι}
      (t : Path (SingleObj.star ι) x) (i : x ⟶ y) {m : ℕ} (ht : t.length = m),
        P.idem (t.cons i) (congrArg (· + 1) ht) = (tensorPowShift _ m).inv ≫
          (P.idem t ht ⊗ₘ ModuleCat.ofHom (LinearMap.single k (fun _ => k) i ∘ₗ LinearMap.proj i)) ≫
            (tensorPowShift _ m).hom := by
  let a : ι → (𝟙_ (ModuleCat k) ⟶ ModuleCat.of k (ι → k)) := fun i =>
    ModuleCat.ofHom (LinearMap.single k (fun _ => k) i)
  let b : ι → (ModuleCat.of k (ι → k) ⟶ 𝟙_ (ModuleCat k)) := fun i =>
    ModuleCat.ofHom (LinearMap.proj (φ := fun _ => k) i)
  refine exists_pathIdempotents_of_sum id_line_ne_zero exists_line_eq_smul a b (fun i => ?_)
    (fun i j hij => ?_) ?_
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact Pi.single_eq_same i _
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact Pi.single_eq_of_ne' hij _
  · refine ModuleCat.hom_ext ?_
    rw [ModuleCat.hom_sum, ModuleCat.hom_id]
    exact LinearMap.ext fun v => by
      rw [LinearMap.sum_apply]
      exact (LinearMap.sum_single_apply (fun _ => k) v)

/-- The objects with a system for the graph with one vertex and one arrow are those all of whose
tensor powers are not zero and have only scalar endomorphisms. -/
theorem one_arrow_iff {C : Type w} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] {X : C} [∀ x : SingleObj Unit, Fintype (Star x)] :
    Nonempty (PathIdempotents k X (SingleObj.star Unit)) ↔ ∀ m, 𝟙 (tensorPow X m) ≠ 0 ∧
      ∀ f : tensorPow X m ⟶ tensorPow X m, ∃ c : k, f = c • 𝟙 (tensorPow X m) :=
  nonempty_pathIdempotents_singleObj_iff

/-- The line has a system for the graph with one vertex and one arrow. -/
theorem line_system [∀ x : SingleObj Unit, Fintype (Star x)] :
    Nonempty (PathIdempotents k (𝟙_ (ModuleCat k)) (SingleObj.star Unit)) :=
  one_arrow_iff.2 fun m => ⟨id_tensorPow_line_ne_zero m, exists_tensorPow_line_eq_smul m⟩

/-- The plane has no system for the graph with one vertex and one arrow. -/
theorem plane_no_system [∀ x : SingleObj Unit, Fintype (Star x)] :
    IsEmpty (PathIdempotents k (ModuleCat.of k (k × k)) (SingleObj.star Unit)) := by
  refine ⟨fun P => ?_⟩
  obtain ⟨f, hf⟩ := exists_plane_ne_smul k
  obtain ⟨c, hc⟩ := exists_eq_smul_of_iso (ρ_ (ModuleCat.of k (k × k))).symm
    (one_arrow_iff.1 ⟨P⟩ 1).2 f
  exact hf c hc

/-- A vector space of infinite dimension has no system, whatever the graph. -/
theorem infinite_no_system {V : Type u₁} [Quiver.{v₁} V] [∀ x : V, Fintype (Star x)] (o : V) :
    IsEmpty (PathIdempotents k (ModuleCat.of k (ℕ →₀ k)) o) := by
  refine ⟨fun P => ?_⟩
  let X := ModuleCat.of k (ℕ →₀ k)
  have h : Module.Finite k (X ⊗ 𝟙_ (ModuleCat k) ⟶ X ⊗ 𝟙_ (ModuleCat k)) := P.finite_end 1
  have h1 : Module.Finite k ((ℕ →₀ k) →ₗ[k] (ℕ →₀ k)) :=
    Module.Finite.equiv ((Linear.homCongr k (ρ_ X) (ρ_ X)).trans ModuleCat.homLinearEquiv)
  have h2 : Module.Finite k (ℕ →₀ k) := Module.Finite.of_surjective
    (LinearMap.applyₗ (Finsupp.single 0 (1 : k)) : ((ℕ →₀ k) →ₗ[k] (ℕ →₀ k)) →ₗ[k] (ℕ →₀ k))
    fun v => ⟨(Finsupp.lapply 0).smulRight v, by simp⟩
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ))
  exact not_finite ℕ

end Examples

end PathIdempotentsSanity

end Published5.KazhdanWenzl
