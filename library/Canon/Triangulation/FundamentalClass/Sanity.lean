/-
Tests for the fundamental class of an oriented triangulation.
-/
import Canon.Triangulation.FundamentalClass
import Canon.Lemmas.FiniteGauge.Evaluation
import Canon.Lemmas.FiniteGauge.LensSpace
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.Triangulation.CycleNotBoundary
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Triangulation.FundamentalCycleClass
import Canon.Lemmas.Triangulation.LocalClass
import Canon.Lemmas.Triangulation.NegSigns
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Triangulation.SimplexBoundary

/-!
# Tests for the fundamental class of an oriented triangulation

* The singular simplex of a simplex of a triangulation sends the vertices of the standard simplex
  to the vertices of the simplex in increasing order.  Different simplices are different singular
  simplices, so the fundamental chain has coefficient `±1` on every simplex of the top dimension
  and no cancellation.
* The Kronecker pairing of a cohomology class with the fundamental class is the signed sum of the
  values of a representing cocycle on the simplices.
* The opposite orientation has the opposite fundamental chain and the opposite fundamental class.
* The fundamental class gives the local orientations.  At a point `p` in the interior of a simplex
  `s` of the top dimension, its image in the local homology group `H(X, X \ {p})` is `sign s`
  times the class of the singular simplex `s`; when `s` is a face of no other simplex, as every
  top simplex of a triangulated manifold is, this image generates the local homology group, which
  is infinite cyclic.  These local orientations characterise the fundamental class of a closed
  oriented manifold.
* The fundamental class determines the orientation when every top simplex is maximal.  Two
  simplices with a common face of codimension one, on which no other simplex lies, determine
  each other's signs; so the boundary of a simplex has exactly two orientations, with opposite
  fundamental classes.
* Modulo `2` the pairing with the fundamental class is the sum over all top simplices, whatever
  the orientation.
* The fundamental class is natural for homeomorphisms, and additive for disjoint unions: the sum
  of the images of the fundamental classes of two oriented triangulations is the fundamental class
  of an oriented triangulation of the disjoint union.
* In dimension `0` the fundamental class pairs with the constant cocycle `1` to the sum of the
  signs of the points; it is not zero when all points are counted positively.  For the two points
  of the boundary of a segment, the sphere `S⁰`, this pairing is `2`.
* On the lens space `L(3,1)`, triangulated with `12` vertices and `54` tetrahedra, the
  fundamental class is not zero: a class with circle coefficients takes the value
  `exp (2 * π * I / 3)` on it.
* On a closed oriented manifold the fundamental class is the fundamental class of the manifold.
  All oriented triangulations whose chains `∑ sign Δ • Δ` are fundamental cycles of the manifold
  have the same fundamental class, and its Kronecker pairing with a cohomology class is the
  value of a representing cocycle on any fundamental cycle.  The sphere `Sⁿ` with its standard
  orientation has such a triangulation.
-/

namespace TriangulationB

section Generic

universe u v

open CategoryTheory AlgebraicTopology Simplicial Opposite

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- The singular simplex of a simplex `s` of a triangulation sends the `i`-th vertex of the
standard simplex to the `i`-th vertex of `s` in increasing order. -/
theorem Simplex.toSSet_vertex (s : T.Simplex d) (i : Fin (d + 1)) :
    TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋d⦌) s.toSSet (stdSimplex.vertex i) =
      T.toHomeomorph (T.complex.vertex (s.vertex i)) := by
  rw [Simplex.toSSet, Equiv.apply_symm_apply]
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  rw [AbstractSimplicialComplex.coe_vertex]
  exact congrArg Subtype.val (stdSimplex.map_vertex (S := ℝ) s.vertex i)

/-- Different simplices of a triangulation are different singular simplices. -/
theorem Simplex.toSSet_injective :
    Function.Injective (Simplex.toSSet : T.Simplex d → (TopCat.toSSet.obj (TopCat.of X)) _⦋d⦌) := by
  classical
  intro s s' h
  have h2 : ∀ i, s.vertex i = s'.vertex i := by
    intro i
    have h3 : T.complex.vertex (s.vertex i) = T.complex.vertex (s'.vertex i) :=
      T.toHomeomorph.injective ((s.toSSet_vertex i).symm.trans ((congrArg (fun σ =>
        TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋d⦌) σ (stdSimplex.vertex i)) h).trans
          (s'.toSSet_vertex i)))
    have h4 := congrFun (congrArg Subtype.val h3) (s.vertex i)
    rw [AbstractSimplicialComplex.vertex_apply, AbstractSimplicialComplex.vertex_apply,
      if_pos rfl] at h4
    by_contra hne
    rw [if_neg hne] at h4
    exact one_ne_zero h4
  apply Subtype.ext
  rw [← Finset.image_orderEmbOfFin_univ s.1 s.2.2, ← Finset.image_orderEmbOfFin_univ s'.1 s'.2.2]
  exact Finset.image_congr fun i _ => h2 i

/-- The Kronecker pairing of the class of a cocycle `φ` with the fundamental class is the signed
sum of the values of `φ` on the simplices of the triangulation, each taken as a singular simplex
in its vertex order. -/
theorem kronecker_mk_fundamentalClass_eq_finsum {A : Type v} [AddCommGroup A]
    (o : T.Orientation d) (φ : singularCocyclesB ℤ X A d) :
    singularCohomologyB.kronecker ℤ X A d (Submodule.Quotient.mk φ) (T.fundamentalClass o) =
      ∑ᶠ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) • (φ : singularCochain X A d) s.toSSet := by
  rw [kronecker_mk_fundamentalClass, finsum_eq_sum_of_fintype]

/-- The chain of the opposite orientation is the negative of the chain. -/
theorem Orientation.chain_eq_neg_of_sign_eq_neg {o o' : T.Orientation d}
    (h : ∀ s, o'.sign s = -o.sign s) : o'.chain = -o.chain := by
  rw [Orientation.chain, Orientation.chain, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h s, Units.val_neg, neg_smul]

/-- The fundamental class of the opposite orientation is the negative of the fundamental
class. -/
theorem fundamentalClass_eq_neg_of_sign_eq_neg {o o' : T.Orientation d}
    (h : ∀ s, o'.sign s = -o.sign s) : T.fundamentalClass o' = -T.fundamentalClass o := by
  have hc := Orientation.chain_eq_neg_of_sign_eq_neg h
  have hl : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
        (ModuleCat.of ℤ (ULift.{u} ℤ))).liftCycles o'.chain _ rfl (o'.chain_comp_d _) =
      -((TopCat.toSSet.obj (TopCat.of X)).chainComplex
        (ModuleCat.of ℤ (ULift.{u} ℤ))).liftCycles o.chain _ rfl (o.chain_comp_d _) := by
    rw [← cancel_mono (((TopCat.toSSet.obj (TopCat.of X)).chainComplex
      (ModuleCat.of ℤ (ULift.{u} ℤ))).iCycles d), Preadditive.neg_comp,
      HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hc]
  rw [fundamentalClass, fundamentalClass, hl, Preadditive.neg_comp]
  rfl

/-- The local orientation at an interior point of a simplex.  Let `p` be a point of a simplex `s`
of an oriented triangulation none of whose barycentric coordinates vanishes.  In the relative
homology of the space modulo the complement of `p`, the fundamental class is `sign s` times the
class of the singular simplex `s`. -/
theorem fromAbsolute_fundamentalClass_eq_sign_smul_ofSimplex (o : T.Orientation (d + 1))
    (s : T.Simplex (d + 1)) (b : stdSimplex ℝ (Fin (d + 2))) (hb : ∀ i, b i ≠ 0) :
    (relativeHomology.fromAbsolute ℤ Set.univ {s.toSingular b}ᶜ (Set.subset_univ _) (d + 1)).hom
        ((HomologicalComplex.homologyMap (singularChainMap ℤ
          (corestrict (ContinuousMap.id X) Set.univ fun _ => Set.mem_univ _)) (d + 1)).hom
            (T.fundamentalClass o)) =
      ((o.sign s : ℤˣ) : ℤ) •
        relativeHomology.ofSimplex ℤ Set.univ {s.toSingular b}ᶜ (Set.subset_univ _) (d + 1)
          s.toSingular :=
  fromAbsolute_fundamentalClass o s b hb

/-- The fundamental class generates the local homology.  The standard simplex of dimension
`d + 1` has an interior point `b` such that, for every triangulation of a space `Y` oriented in
dimension `d + 1` and every `(d + 1)`-simplex `s` that is a face of no other simplex, the
relative homology of `Y` modulo the complement of the point `s b` is infinite cyclic in degree
`d + 1`, generated by the image of the fundamental class.  On a triangulated closed oriented
manifold the fundamental class thus restricts to a generator of the local homology, a local
orientation, at such a point of every top simplex. -/
theorem exists_forall_bijective_smul_fromAbsolute_fundamentalClass (d : ℕ) :
    ∃ b : stdSimplex ℝ (Fin (d + 2)), (∀ i, b i ≠ 0) ∧
      ∀ {Y : Type u} [TopologicalSpace Y] (T : TriangulationB Y) (o : T.Orientation (d + 1))
        (s : T.Simplex (d + 1)), (∀ t ∈ T.complex.faces, s.1 ⊆ t → t = s.1) →
        Function.Bijective fun r : ℤ =>
          r • (relativeHomology.fromAbsolute ℤ Set.univ {s.toSingular b}ᶜ (Set.subset_univ _)
            (d + 1)).hom ((HomologicalComplex.homologyMap (singularChainMap ℤ
              (corestrict (ContinuousMap.id Y) Set.univ fun _ => Set.mem_univ _)) (d + 1)).hom
                (T.fundamentalClass o)) := by
  obtain ⟨b, hb, h⟩ := Simplex.exists_bijective_smul_ofSimplex d
  refine ⟨b, hb, fun T o s hs => ?_⟩
  have hmul : Function.Bijective fun r : ℤ => r * ((o.sign s : ℤˣ) : ℤ) :=
    Function.Involutive.bijective fun r => by
      show r * ((o.sign s : ℤˣ) : ℤ) * ((o.sign s : ℤˣ) : ℤ) = r
      rw [mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
  convert (h T s hs).comp hmul using 1
  funext r
  rw [fromAbsolute_fundamentalClass o s b hb, Function.comp_apply, mul_smul]

/-- In dimension `0` the pairing of the fundamental class with the class of a constant cocycle
of value `1` is the sum of the signs of the points. -/
theorem kronecker_fundamentalClass_of_dim_zero (o : T.Orientation 0)
    (φ : singularCocyclesB ℤ X ℤ 0) (hφ : ∀ σ, (φ : singularCochain X ℤ 0) σ = 1) :
    singularCohomologyB.kronecker ℤ X ℤ 0 (Submodule.Quotient.mk φ) (T.fundamentalClass o) =
      ∑ᶠ s : T.Simplex 0, ((o.sign s : ℤˣ) : ℤ) := by
  rw [kronecker_mk_fundamentalClass, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hφ, smul_eq_mul, mul_one]

/-- In dimension `0` the fundamental class of the orientation that counts every point
positively is not zero, as soon as there is a point. -/
theorem fundamentalClass_ne_zero_of_dim_zero (o : T.Orientation 0) (ho : ∀ s, o.sign s = 1)
    (v : Fin T.numVertices) : T.fundamentalClass o ≠ 0 := by
  intro h0
  have hc : (fun _ => (1 : ℤ)) ∈ singularCocyclesB ℤ X ℤ 0 :=
    mem_singularCocycles_zero_iff.2 fun _ _ _ => rfl
  have h := kronecker_fundamentalClass_of_dim_zero o ⟨_, hc⟩ fun _ => rfl
  have hz : singularCohomologyB.kronecker ℤ X ℤ 0 (Submodule.Quotient.mk ⟨_, hc⟩)
      (T.fundamentalClass o) = 0 := by
    rw [h0]
    exact map_zero (singularCohomologyB.kronecker ℤ X ℤ 0 (Submodule.Quotient.mk ⟨_, hc⟩))
  rw [hz, finsum_eq_sum_of_fintype] at h
  simp only [ho, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have hne : Nonempty (T.Simplex 0) :=
    ⟨⟨{v}, T.complex.singleton_mem v, Finset.card_singleton v⟩⟩
  exact Fintype.card_ne_zero (α := T.Simplex 0) (by exact_mod_cast h.symm)

/-- The fundamental class determines the orientation: on a triangulation in which every
`(d + 1)`-simplex is maximal, as on a triangulated `(d + 1)`-manifold, two orientations with the
same fundamental class have the same sign on every simplex. -/
theorem fundamentalClass_injective
    (hT : ∀ s : T.Simplex (d + 1), ∀ t ∈ T.complex.faces, s.1 ⊆ t → t = s.1) :
    Function.Injective (fun o : T.Orientation (d + 1) => T.fundamentalClass o) := by
  intro o o' h
  obtain ⟨b, hb, hbij⟩ := Simplex.exists_bijective_smul_ofSimplex d
  obtain ⟨ε, hε⟩ := o
  obtain ⟨ε', hε'⟩ := o'
  obtain rfl : ε = ε' := funext fun s => by
    have h1 := fromAbsolute_fundamentalClass ⟨ε, hε⟩ s b hb
    dsimp only at h
    rw [h, fromAbsolute_fundamentalClass ⟨ε', hε'⟩ s b hb] at h1
    exact (Units.ext ((hbij T s (hT s)).1 h1)).symm
  rfl

/-- The cycle condition makes the sign of a simplex determine the sign of its neighbour: if `t`
is left only by removing the `i`-th vertex of `s` and the `i'`-th vertex of `s'`, then these two
simplices induce opposite orientations on `t`. -/
theorem Orientation.sign_eq_neg_of_two {o : T.Orientation d} {t : Finset (Fin T.numVertices)}
    (ht : t ∈ T.complex.faces) {s s' : T.Simplex d} {i i' : Fin (d + 1)} (hne : s ≠ s')
    (hs : s.1.erase (s.vertex i) = t) (hs' : s'.1.erase (s'.vertex i') = t)
    (huniq : ∀ (u : T.Simplex d) (j : Fin (d + 1)), u.1.erase (u.vertex j) = t →
      (u = s ∧ j = i) ∨ (u = s' ∧ j = i')) :
    (-1) ^ (i : ℕ) * ((o.sign s : ℤˣ) : ℤ) = -((-1) ^ (i' : ℕ) * ((o.sign s' : ℤˣ) : ℤ)) := by
  classical
  have h := o.boundary_eq_zero t ht
  rw [finsum_eq_sum_of_fintype, Finset.sum_eq_add s s' hne] at h
  · rw [Finset.sum_eq_single i, Finset.sum_eq_single i', if_pos hs, if_pos hs'] at h
    · exact eq_neg_of_add_eq_zero_left h
    all_goals first
      | exact fun h => absurd (Finset.mem_univ _) h
      | (intro j _ hj
         refine if_neg fun he => ?_
         rcases huniq _ j he with ⟨h1, h2⟩ | ⟨h1, h2⟩
         all_goals first
          | exact hj h2
          | exact hne h1
          | exact hne h1.symm)
  · intro u _ hu
    refine Finset.sum_eq_zero fun j _ => if_neg fun he => ?_
    rcases huniq u j he with ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [hu.1 h1, hu.2 h1]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Modulo `2` there is no sign ambiguity: a cohomology class with coefficients in `ZMod 2` pairs
with the fundamental class to the sum of the values of a cocycle on all the simplices, for either
orientation of each. -/
theorem kronecker_fundamentalClass_zmod_two (o : T.Orientation d)
    (φ : singularCocyclesB ℤ X (ZMod 2) d) :
    singularCohomologyB.kronecker ℤ X (ZMod 2) d (Submodule.Quotient.mk φ)
        (T.fundamentalClass o) =
      ∑ᶠ s : T.Simplex d, (φ : singularCochain X (ZMod 2) d) s.toSSet := by
  rw [kronecker_mk_fundamentalClass, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases Int.units_eq_one_or (o.sign s) with h | h <;> rw [h]
  · rw [Units.val_one, one_smul]
  · rw [Units.val_neg, Units.val_one, neg_smul, one_smul, ZMod.neg_eq_self_mod_two]

end Generic

section Maps

universe u

open CategoryTheory AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}

/-- The fundamental class is natural for homeomorphisms: a homeomorphism `e` carries the
fundamental class of an oriented triangulation of `X` to the fundamental class of the
triangulation of `Y` with the same complex, whose homeomorphism is that of `T` followed by `e`,
with the same signs. -/
theorem fundamentalClass_ofHomeomorph_trans (T : TriangulationB X) (o : T.Orientation d)
    (e : X ≃ₜ Y)
    (o' : (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)).Orientation d)
    (h : ∀ s, o'.sign s = o.sign s) :
    (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)).fundamentalClass o' =
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) d).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (e : C(X, Y)))).hom (T.fundamentalClass o) := by
  obtain ⟨ε, hε⟩ := o'
  obtain rfl : ε = o.sign := funext h
  exact fundamentalClass_mapHomeomorph T o e

/-- The fundamental class is additive for disjoint unions: for oriented triangulations of `X`
and of `Y` with `v₁` and `v₂` vertices, the sum of the images of the two fundamental classes in
the homology of the disjoint union is the fundamental class of an oriented triangulation of the
disjoint union with `v₁ + v₂` vertices. -/
theorem exists_fundamentalClass_eq_map_inl_add_map_inr (T₁ : TriangulationB X)
    (T₂ : TriangulationB Y) (o₁ : T₁.Orientation d) (o₂ : T₂.Orientation d) :
    ∃ (T : TriangulationB (X ⊕ Y)) (o : T.Orientation d),
      T.numVertices = T₁.numVertices + T₂.numVertices ∧
      T.fundamentalClass o =
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) d).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).hom
            (T₁.fundamentalClass o₁) +
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) d).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).hom
            (T₂.fundamentalClass o₂) :=
  ⟨T₁.sum T₂, o₁.sum o₂, rfl, fundamentalClass_sum o₁ o₂⟩

end Maps

section Sphere

open AlgebraicTopology

/-- In the boundary of a simplex, the two top simplices that omit `a` and `b`, `a < b`, induce
opposite orientations on their common face, so their signs differ by `(-1) ^ (a + b)`. -/
theorem simplexBoundaryB.neg_one_pow_mul_sign {n : ℕ}
    (o : (TriangulationB.simplexBoundaryB (n + 1)).Orientation (n + 1)) {a b : Fin (n + 3)}
    (h : a < b) :
    (-1) ^ (a : ℕ) * ((o.sign (simplexBoundaryB.facet a) : ℤˣ) : ℤ) =
      (-1) ^ (b : ℕ) * ((o.sign (simplexBoundaryB.facet b) : ℤˣ) : ℤ) := by
  classical
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (ne_of_gt h)
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (ne_of_lt h)
  have hsa : (simplexBoundaryB.facet a).1.erase ((simplexBoundaryB.facet a).vertex i) =
      (Finset.univ.erase a).erase b := by
    rw [simplexBoundaryB.facet_vertex, hi]; rfl
  have hsb : (simplexBoundaryB.facet b).1.erase ((simplexBoundaryB.facet b).vertex j) =
      (Finset.univ.erase a).erase b := by
    rw [simplexBoundaryB.facet_vertex, hj]
    exact Finset.erase_right_comm
  have key := Orientation.sign_eq_neg_of_two (o := o) (s := simplexBoundaryB.facet a)
    (s' := simplexBoundaryB.facet b)
    (hsa ▸ ((simplexBoundaryB.facet a).face i).2.1)
    (fun he => h.ne ((simplexBoundaryB.facetEquiv (n + 1)).injective he)) hsa hsb ?_
  · have hab : (a : ℕ) < (b : ℕ) := h
    have hi' : (i : ℕ) + 1 = (b : ℕ) := by
      rcases lt_or_ge i.castSucc a with hlt | hge
      · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at hi
        have h1 := congrArg Fin.val hi
        have h2 : (i : ℕ) < (a : ℕ) := hlt
        rw [Fin.val_castSucc] at h1
        omega
      · rw [Fin.succAbove_of_le_castSucc _ _ hge] at hi
        rw [← hi, Fin.val_succ]
    have hj' : (j : ℕ) = (a : ℕ) := by
      rcases lt_or_ge j.castSucc b with hlt | hge
      · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at hj
        rw [← hj, Fin.val_castSucc]
      · rw [Fin.succAbove_of_le_castSucc _ _ hge] at hj
        have h1 := congrArg Fin.val hj
        have h2 : (b : ℕ) ≤ (j : ℕ) := hge
        rw [Fin.val_succ] at h1
        omega
    rw [hj'] at key
    rw [← hi', pow_succ]
    rcases Int.units_eq_one_or (o.sign (simplexBoundaryB.facet a)) with ha | ha <;>
      rcases Int.units_eq_one_or (o.sign (simplexBoundaryB.facet b)) with hb | hb <;>
      rw [ha, hb] at key ⊢ <;>
      rcases neg_one_pow_eq_or ℤ (a : ℕ) with hp | hp <;>
      rcases neg_one_pow_eq_or ℤ (i : ℕ) with hq | hq <;>
      simp [hp, hq] at key ⊢
  · intro u k hk
    obtain ⟨c, rfl⟩ := (simplexBoundaryB.facetEquiv (n + 1)).surjective u
    rw [simplexBoundaryB.facetEquiv_apply] at hk ⊢
    rw [simplexBoundaryB.facet_vertex] at hk
    have hc : c ∉ (Finset.univ.erase a).erase b := by
      rw [← hk]
      exact fun hm => Finset.notMem_erase c Finset.univ (Finset.mem_of_mem_erase hm)
    have hd : c.succAbove k ∉ (Finset.univ.erase a).erase b := by
      rw [← hk]
      exact Finset.notMem_erase _ _
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hc hd
    by_cases hca : c = a
    · subst hca
      exact Or.inl ⟨rfl, Fin.succAbove_right_injective
        ((not_not.1 fun hne => Fin.succAbove_ne c k (hd hne)).trans hi.symm)⟩
    · obtain rfl : c = b := not_not.1 fun hne => hca (hc hne)
      refine Or.inr ⟨rfl, Fin.succAbove_right_injective (Eq.trans ?_ hj.symm)⟩
      exact hd (Fin.succAbove_ne c k)

/-- The two points of the boundary of a segment, both counted positively: the fundamental class
pairs to `2` with the class of the constant cocycle `1`. -/
theorem kronecker_fundamentalClass_simplexBoundary_zero
    (o : (TriangulationB.simplexBoundaryB 0).Orientation 0) (ho : ∀ s, o.sign s = 1)
    (φ : singularCocyclesB ℤ (AbstractSimplicialComplex.simplexBoundaryB 0).stdRealization ℤ 0)
    (hφ : ∀ σ, (φ : singularCochain (AbstractSimplicialComplex.simplexBoundaryB 0).stdRealization
      ℤ 0) σ = 1) :
    singularCohomologyB.kronecker ℤ (AbstractSimplicialComplex.simplexBoundaryB 0).stdRealization
      ℤ 0 (Submodule.Quotient.mk φ) ((TriangulationB.simplexBoundaryB 0).fundamentalClass o) =
        2 := by
  rw [kronecker_fundamentalClass_of_dim_zero o φ hφ, finsum_eq_sum_of_fintype]
  simp only [ho, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard : Fintype.card ((TriangulationB.simplexBoundaryB 0).Simplex 0) = 2 := by
    have e : (TriangulationB.simplexBoundaryB 0).Simplex 0 ≃ Fin 2 :=
      { toFun := fun s => s.vertex 0
        invFun := fun v => ⟨{v}, ⟨Finset.singleton_nonempty v, fun h => by
          have h2 : (Finset.univ : Finset (Fin 2)).card = 1 :=
            (congrArg Finset.card h).symm.trans (Finset.card_singleton v)
          exact absurd h2 (by decide)⟩, Finset.card_singleton v⟩
        left_inv := fun s => by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.1 s.2.2
          apply Subtype.ext
          have hm : s.vertex 0 ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2 0
          rw [ha, Finset.mem_singleton] at hm
          show ({s.vertex 0} : Finset _) = s.1
          rw [hm, ha]
        right_inv := fun v => by
          have hm := Finset.orderEmbOfFin_mem ({v} : Finset (Fin 2)) (Finset.card_singleton v) 0
          exact Finset.mem_singleton.1 hm }
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [hcard]
  rfl

/-- The boundary of the `(n + 2)`-simplex, a triangulated `(n + 1)`-sphere, has exactly two
orientations: every fundamental class is that of the alternating orientation or its negative, and
these two differ. -/
theorem fundamentalClass_simplexBoundary_eq_or_eq_neg (n : ℕ) :
    (∀ o : (TriangulationB.simplexBoundaryB (n + 1)).Orientation (n + 1),
      (TriangulationB.simplexBoundaryB (n + 1)).fundamentalClass o =
          (TriangulationB.simplexBoundaryB (n + 1)).fundamentalClass
            (simplexBoundaryB.orientation (n + 1)) ∨
        (TriangulationB.simplexBoundaryB (n + 1)).fundamentalClass o =
          -(TriangulationB.simplexBoundaryB (n + 1)).fundamentalClass
            (simplexBoundaryB.orientation (n + 1))) ∧
      (TriangulationB.simplexBoundaryB (n + 1)).fundamentalClass
          (simplexBoundaryB.orientation (n + 1)) ≠
        -(TriangulationB.simplexBoundaryB (n + 1)).fundamentalClass
          (simplexBoundaryB.orientation (n + 1)) := by
  classical
  refine ⟨fun o => ?_, fun heq => ?_⟩
  · have hrel : ∀ a b : Fin (n + 3),
        (-1) ^ (a : ℕ) * ((o.sign (simplexBoundaryB.facet a) : ℤˣ) : ℤ) =
          (-1) ^ (b : ℕ) * ((o.sign (simplexBoundaryB.facet b) : ℤˣ) : ℤ) := by
      intro a b
      rcases lt_trichotomy a b with h | h | h
      · exact (simplexBoundaryB.neg_one_pow_mul_sign o h)
      · rw [h]
      · exact (simplexBoundaryB.neg_one_pow_mul_sign o h).symm
    have hval : ∀ (c : ℤˣ) (a : Fin (n + 3)),
        (-1) ^ (a : ℕ) * ((o.sign (simplexBoundaryB.facet a) : ℤˣ) : ℤ) = (c : ℤ) →
        o.sign (simplexBoundaryB.facet a) = (-1) ^ (a : ℕ) * c := by
      intro c a h
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← h,
        ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have h0 : ∀ a, o.sign (simplexBoundaryB.facet a) =
        (simplexBoundaryB.orientation (n + 1)).sign (simplexBoundaryB.facet a) *
          o.sign (simplexBoundaryB.facet 0) := fun a => by
      rw [simplexBoundaryB.orientation_sign_facet]
      exact hval _ a ((hrel a 0).trans (by rw [Fin.val_zero, pow_zero, one_mul]))
    rcases Int.units_eq_one_or (o.sign (simplexBoundaryB.facet 0)) with h | h
    · refine Or.inl (congrArg _ ?_)
      obtain ⟨ε, hε⟩ := o
      obtain rfl : ε = (simplexBoundaryB.orientation (n + 1)).sign := funext fun s => by
        obtain ⟨a, rfl⟩ := (simplexBoundaryB.facetEquiv (n + 1)).surjective s
        exact (h0 a).trans (by rw [h, mul_one]; rfl)
      rfl
    · refine Or.inr (fundamentalClass_eq_neg_of_sign_eq_neg fun s => ?_)
      obtain ⟨a, rfl⟩ := (simplexBoundaryB.facetEquiv (n + 1)).surjective s
      exact (h0 a).trans (by rw [h, mul_neg, mul_one]; rfl)
  · have hinj := fundamentalClass_injective (T := TriangulationB.simplexBoundaryB (n + 1))
      (d := n) fun s t ht hst => by
        obtain ⟨a, rfl⟩ := (simplexBoundaryB.facetEquiv (n + 1)).surjective s
        exact simplexBoundaryB.eq_of_facet_subset a ht hst
    have h := (fundamentalClass_eq_neg_of_sign_eq_neg
      (o := simplexBoundaryB.orientation (n + 1))
      (o' := (simplexBoundaryB.orientation (n + 1)).negSigns) fun s => rfl).trans heq.symm
    have h1 : (simplexBoundaryB.orientation (n + 1)).sign (simplexBoundaryB.facet 0) =
        -(simplexBoundaryB.orientation (n + 1)).sign (simplexBoundaryB.facet 0) :=
      (congrArg (fun o => o.sign (simplexBoundaryB.facet 0)) (hinj h)).symm
    rw [simplexBoundaryB.orientation_sign_facet, Fin.val_zero, pow_zero] at h1
    exact absurd h1 (by decide)

end Sphere

section Lens

/-- The fundamental class of the triangulated lens space `L(3,1)` is not zero: the
characteristic class of a bundle with the cyclic group of order three takes the value
`exp (2 * π * I / 3)`, which is not `1`, on it. -/
theorem fundamentalClass_lensThreeOne_ne_zero :
    LensThreeOne.triangulation.fundamentalClass LensThreeOne.orientation ≠ 0 := by
  intro h0
  obtain ⟨P, h⟩ := LensThreeOne.exists_toMul_kronecker_charClass_eq
  rw [h0] at h
  exact LensThreeOne.toCircle_one_ne_one (h.symm.trans (congrArg Additive.toMul
    (map_zero (AlgebraicTopology.singularCohomologyB.kronecker ℤ LensThreeOne.complex.stdRealization
      (Additive Circle) 3
      (P.charClass fun g : Fin 3 → Multiplicative (ZMod 3) =>
        LensThreeOne.cocycle (g 0) (g 1) (g 2))))))

end Lens

section ClosedManifold

open AlgebraicTopology
open scoped Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M]

/-- On a closed oriented manifold the fundamental class does not depend on the triangulation:
two oriented triangulations whose chains `∑ sign Δ • Δ` are fundamental cycles of the manifold
for the same orientation, so that at every point they give the local generator of the
orientation, have the same fundamental class. -/
theorem fundamentalClass_eq_of_isFundamentalCycle (oM : Manifold.Orientation I M)
    {T T' : TriangulationB M} {d : ℕ} (o : T.Orientation d) (o' : T'.Orientation d)
    (h : Manifold.IsFundamentalCycle oM
      (∑ s : T.Simplex d, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ)))
    (h' : Manifold.IsFundamentalCycle oM
      (∑ s : T'.Simplex d, Finsupp.single s.toSSet ((o'.sign s : ℤˣ) : ℤ))) :
    T.fundamentalClass o = T'.fundamentalClass o' :=
  fundamentalClass_eq_of_isFundamentalCycle_singularChain h h'

/-- The fundamental class of a triangulated closed oriented manifold is the fundamental class of
the manifold: when the chain `∑ sign Δ • Δ` is a fundamental cycle of the manifold, the
Kronecker pairing of a cohomology class with the fundamental class of the triangulation is the
value of a representing cocycle on every fundamental cycle `z` of the manifold. -/
theorem kronecker_mk_fundamentalClass_eq_of_isFundamentalCycle (oM : Manifold.Orientation I M)
    {T : TriangulationB M} {d : ℕ} (o : T.Orientation d)
    (h : Manifold.IsFundamentalCycle oM
      (∑ s : T.Simplex d, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ)))
    {A : Type} [AddCommGroup A] (φ : singularCocyclesB ℤ M A d) (z : singularChain M d)
    (hz : Manifold.IsFundamentalCycle oM z) :
    singularCohomologyB.kronecker ℤ M A d (Submodule.Quotient.mk φ) (T.fundamentalClass o) =
      Finsupp.linearCombination ℤ (φ : singularCochain M A d) z :=
  kronecker_mk_fundamentalClass_of_isFundamentalCycle_singularChain h hz φ

/-- The sphere `Sⁿ`, the unit sphere of `ℝⁿ⁺¹` with its standard orientation, has an oriented
triangulation whose chain `∑ sign Δ • Δ` is a fundamental cycle (the boundary of the
`(n + 1)`-simplex, projected radially), and the fundamental class of this triangulation pairs
with a cohomology class as every fundamental cycle of the sphere does with a representing
cocycle. -/
theorem exists_kronecker_mk_fundamentalClass_sphere (n : ℕ) :
    ∃ (T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
      (o : T.Orientation n),
      Manifold.IsFundamentalCycle (Manifold.sphereOrientation n)
        (∑ s : T.Simplex n, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ)) ∧
      ∀ (A : Type) [AddCommGroup A]
        (φ : singularCocyclesB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) A n)
        (z : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n),
        Manifold.IsFundamentalCycle (Manifold.sphereOrientation n) z →
        singularCohomologyB.kronecker ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
            A n (Submodule.Quotient.mk φ) (T.fundamentalClass o) =
          Finsupp.linearCombination ℤ
            (φ : singularCochain (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) A n) z :=
  ⟨Manifold.sphereTriangulation n, Manifold.sphereTriangulationOrientation n,
    Manifold.isFundamentalCycle_sphereTriangulation n, fun _ _ φ _ hz =>
      kronecker_mk_fundamentalClass_of_isFundamentalCycle_singularChain
        (Manifold.isFundamentalCycle_sphereTriangulation n) hz φ⟩

end ClosedManifold

end TriangulationB
