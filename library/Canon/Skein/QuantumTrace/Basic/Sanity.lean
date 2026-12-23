/-
Tests of `CombinatorialTriangulation.disjointTriangles` and `CombinatorialTriangulation.splitTheta`.
-/
import Canon.Skein.QuantumTrace.Basic
import Canon.Skein.QuantumTrace.ChekhovFock.Sanity

/-!
# Tests of the splitting morphism of the balanced Chekhov–Fock algebra

A triangulation is obtained from the disjoint union of its faces by gluing sides in pairs.  The
splitting morphism `i^Δ` sends the monomial `Z^k` of a balanced map `k` on the edges to the
monomial of the map that reads `k` on the sides of the faces.

## The disjoint union of triangles

* `QuantumTraceBasicSanity.isBoundaryEdge_disjointTriangles`,
  `QuantumTraceBasicSanity.side_injective_disjointTriangles`,
  `QuantumTraceBasicSanity.card_edge_disjointTriangles`: no two sides are glued, and there are
  three edges for each face.
* `QuantumTraceBasicSanity.weilPetersson_disjointTriangles`,
  `QuantumTraceBasicSanity.mem_balancedMaps_disjointTriangles`: the form and the balanced maps are
  those of the triangles, taken separately.
* `QuantumTraceBasicSanity.exists_equiv_triangle`: one triangle is the case of a single face.
* `QuantumTraceBasicSanity.cornerBalanced_side`, `QuantumTraceBasicSanity.cornerBalanced_apply`,
  `QuantumTraceBasicSanity.cornerBalanced_side_of_ne`, `QuantumTraceBasicSanity.sum_cornerBalanced`,
  `QuantumTraceBasicSanity.exists_eq_sum_cornerBalanced`: the balanced maps `k_i` of a triangle,
  which span its balanced maps.
* `QuantumTraceBasicSanity.balancedMonomial_mul_of_disjoint`: monomials on different triangles
  multiply as in a tensor product.
* `QuantumTraceBasicSanity.card_edge_square_ne`: the square is not a disjoint union of triangles.

## The splitting morphism

* `QuantumTraceBasicSanity.splitTheta_balancedMonomial`: `i^Δ(Z^k) = Z^{k ∘ side}`.
* `QuantumTraceBasicSanity.splitTheta_edgeGenerator`,
  `QuantumTraceBasicSanity.splitTheta_square_edgeGenerator`,
  `QuantumTraceBasicSanity.splitTheta_square_edgeGenerator_boundary`: the generator of an edge goes
  to the product of the generators of its sides.
* `QuantumTraceBasicSanity.splitTheta_injective`: `i^Δ` is injective.
* `QuantumTraceBasicSanity.splitTheta_disjointTriangles`: on a disjoint union of triangles it is
  the identity.
* `QuantumTraceBasicSanity.splitTheta_square_not_surjective`: it is not onto when sides are glued.
-/

namespace QuantumTraceBasicSanity

open CombinatorialTriangulation LinearMap.BilinForm

section DisjointTriangles

variable (Φ : Type) [Fintype Φ] [DecidableEq Φ]

/-- In a disjoint union of triangles every edge is a side of exactly one face. -/
theorem isBoundaryEdge_disjointTriangles (e : (disjointTriangles Φ).Edge) :
    (disjointTriangles Φ).IsBoundaryEdge e :=
  (Nat.card_eq_one_iff_exists (α := {p : Φ × Fin 3 // (p.1, p.2) = e})).2
    ⟨⟨e, rfl⟩, fun x => Subtype.ext x.2⟩

/-- In a disjoint union of triangles the sides of the faces are pairwise distinct edges. -/
theorem side_injective_disjointTriangles :
    Function.Injective (Function.uncurry (disjointTriangles Φ).side) := fun _ _ h => h

/-- A disjoint union of triangles has three edges for each face. -/
theorem card_edge_disjointTriangles :
    Fintype.card (disjointTriangles Φ).Edge = 3 * Fintype.card (disjointTriangles Φ).Face := by
  change Fintype.card (Φ × Fin 3) = 3 * Fintype.card Φ
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- The Weil–Petersson form of a disjoint union of triangles is the sum of the forms of the
triangles: in each of them the side `i + 1` follows the side `i` counterclockwise. -/
theorem weilPetersson_disjointTriangles (x y : (disjointTriangles Φ).Edge → ℤ) :
    (disjointTriangles Φ).weilPetersson x y =
      ∑ f : Φ, ∑ i : Fin 3, (x (f, i) * y (f, i + 1) - x (f, i + 1) * y (f, i)) := by
  simp only [CombinatorialTriangulation.weilPetersson, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.proj_apply]
  rfl

/-- A map on the edges of a disjoint union of triangles is balanced when its three values on each
triangle have an even sum. -/
theorem mem_balancedMaps_disjointTriangles (k : Φ × Fin 3 → ℤ) :
    k ∈ (disjointTriangles Φ).balancedMaps ↔ ∀ f : Φ, Even (k (f, 0) + k (f, 1) + k (f, 2)) :=
  Iff.rfl

/-- The balanced map `k_i` of the face `f` vanishes on the side `i` of `f` and off `f`, and is `1`
on the other two sides of `f`. -/
theorem cornerBalanced_apply (f g : Φ) (i j : Fin 3) :
    (cornerBalanced f i : (disjointTriangles Φ).balancedMaps).1 (g, j) =
      if g = f ∧ j ≠ i then 1 else 0 :=
  rfl

/-- The values of the source: on the sides of its face, `k_i(e_i) = 0` and
`k_i(e_{i+1}) = k_i(e_{i+2}) = 1`. -/
theorem cornerBalanced_side (f : Φ) (i : Fin 3) :
    (cornerBalanced f i : (disjointTriangles Φ).balancedMaps).1
        ((disjointTriangles Φ).side f i) = 0 ∧
      (cornerBalanced f i : (disjointTriangles Φ).balancedMaps).1
        ((disjointTriangles Φ).side f (i + 1)) = 1 ∧
      (cornerBalanced f i : (disjointTriangles Φ).balancedMaps).1
        ((disjointTriangles Φ).side f (i + 2)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (cornerBalanced_apply Φ f f i i).trans (if_neg fun h => h.2 rfl)
  · exact (cornerBalanced_apply Φ f f i (i + 1)).trans (if_pos ⟨rfl, by revert i; decide⟩)
  · exact (cornerBalanced_apply Φ f f i (i + 2)).trans (if_pos ⟨rfl, by revert i; decide⟩)

/-- The map `k_i` of a face vanishes on the sides of the other faces. -/
theorem cornerBalanced_side_of_ne {f g : Φ} (h : g ≠ f) (i j : Fin 3) :
    (cornerBalanced f i : (disjointTriangles Φ).balancedMaps).1
      ((disjointTriangles Φ).side g j) = 0 :=
  (cornerBalanced_apply Φ f g i j).trans (if_neg fun hc => h hc.1)

/-- On its face the three values of `k_i` add up to `2`. -/
theorem sum_cornerBalanced (f : Φ) (i : Fin 3) :
    ∑ j : Fin 3, (cornerBalanced f i : (disjointTriangles Φ).balancedMaps).1 (f, j) = 2 := by
  simp only [cornerBalanced_apply, true_and]
  revert i
  decide

end DisjointTriangles

/-- The disjoint union over one index is the triangle: its three edges are the three sides of its
only face. -/
theorem exists_equiv_triangle :
    ∃ e : (disjointTriangles Unit).Edge ≃ triangle.Edge,
      ∀ i, e ((disjointTriangles Unit).side () i) = triangle.side () i :=
  ⟨Equiv.punitProd (Fin 3), fun _ => rfl⟩

/-- The balanced maps of the triangle are the integer combinations of `k_0`, `k_1`, `k_2`. -/
theorem exists_eq_sum_cornerBalanced (k : (disjointTriangles Unit).balancedMaps) :
    ∃ a b c : ℤ, k = a • (cornerBalanced () 0 : (disjointTriangles Unit).balancedMaps) +
      b • cornerBalanced () 1 + c • cornerBalanced () 2 := by
  obtain ⟨r, hr⟩ := k.2 ()
  have hr' : k.1 ((), 0) + k.1 ((), 1) + k.1 ((), 2) = r + r := hr
  refine ⟨r - k.1 ((), 0), r - k.1 ((), 1), r - k.1 ((), 2), Subtype.ext (funext ?_)⟩
  rintro ⟨⟨⟩, j⟩
  change k.1 ((), j) =
    (r - k.1 ((), 0)) * (if () = () ∧ j ≠ (0 : Fin 3) then (1 : ℤ) else 0) +
      (r - k.1 ((), 1)) * (if () = () ∧ j ≠ (1 : Fin 3) then (1 : ℤ) else 0) +
      (r - k.1 ((), 2)) * (if () = () ∧ j ≠ (2 : Fin 3) then (1 : ℤ) else 0)
  fin_cases j <;> simp <;> omega

/-- The square, two triangles glued along a side, has five edges and not six: it is not the
disjoint union of its two faces. -/
theorem card_edge_square_ne :
    Fintype.card square.Edge ≠ Fintype.card (disjointTriangles square.Face).Edge := by
  rw [card_edge_disjointTriangles]
  decide

section SplitTheta

variable (R : Type*) [CommRing R]

/-- The algebra of a disjoint union is the tensor product of the algebras of the triangles: two
monomials that live on different triangles multiply without any power of `ω`, and so commute. -/
theorem balancedMonomial_mul_of_disjoint (Φ : Type) [Fintype Φ] [DecidableEq Φ] (ω : Rˣ)
    (k l : (disjointTriangles Φ).balancedMaps)
    (h : ∀ f : Φ, (∀ i : Fin 3, k.1 (f, i) = 0) ∨ ∀ i : Fin 3, l.1 (f, i) = 0) :
    (disjointTriangles Φ).balancedMonomial R ω k * (disjointTriangles Φ).balancedMonomial R ω l =
        (disjointTriangles Φ).balancedMonomial R ω (k + l) ∧
      (disjointTriangles Φ).balancedMonomial R ω k * (disjointTriangles Φ).balancedMonomial R ω l =
        (disjointTriangles Φ).balancedMonomial R ω l *
          (disjointTriangles Φ).balancedMonomial R ω k := by
  have hz : ∀ a b : (disjointTriangles Φ).balancedMaps,
      (∀ f : Φ, (∀ i : Fin 3, a.1 (f, i) = 0) ∨ ∀ i : Fin 3, b.1 (f, i) = 0) →
      ((disjointTriangles Φ).weilPetersson.compl₁₂ (disjointTriangles Φ).balancedMaps.subtype
        (disjointTriangles Φ).balancedMaps.subtype) a b = 0 := fun a b hab => by
    rw [LinearMap.compl₁₂_apply, Submodule.subtype_apply, Submodule.subtype_apply,
      weilPetersson_disjointTriangles]
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun i _ => ?_
    rcases hab f with h0 | h0 <;> rw [h0, h0] <;> ring
  have hm : ∀ a b : (disjointTriangles Φ).balancedMaps,
      (∀ f : Φ, (∀ i : Fin 3, a.1 (f, i) = 0) ∨ ∀ i : Fin 3, b.1 (f, i) = 0) →
      (disjointTriangles Φ).balancedMonomial R ω a * (disjointTriangles Φ).balancedMonomial R ω b =
        (disjointTriangles Φ).balancedMonomial R ω (a + b) := fun a b hab => by
    simp only [CombinatorialTriangulation.balancedMonomial, QuantumTorus.monomial_mul]
    rw [hz a b hab, zpow_zero, Units.val_one, map_one, one_mul]
  refine ⟨hm k l h, ?_⟩
  rw [hm k l h, hm l k fun f => (h f).symm, add_comm]

/-- On the basis of monomials, `i^Δ(Z^k) = Z^{k ∘ side}`: the exponent of the side `i` of the face
`T` is the value of `k` on the edge carried by that side. -/
theorem splitTheta_balancedMonomial (Δ : CombinatorialTriangulation) [DecidableEq Δ.Face] (ω : Rˣ)
    (k : Δ.balancedMaps) :
    Δ.splitTheta R ω (Δ.balancedMonomial R ω k) =
      (disjointTriangles Δ.Face).balancedMonomial R ω
        ⟨fun p => k.1 (Δ.side p.1 p.2), fun T => k.2 T⟩ :=
  QuantumTorus.map_monomial _ _ k

/-- The exponent vector `2δ_e` of the generator of an edge. -/
theorem edgeBalanced_apply (Δ : CombinatorialTriangulation) (e e' : Δ.Edge) :
    (Δ.edgeBalanced e).1 e' = if e' = e then 2 else 0 := by
  simp only [CombinatorialTriangulation.edgeBalanced, Pi.single_apply]

/-- The sum of the exponent vectors of the generators of a set of edges. -/
theorem sum_edgeBalanced_apply (Δ : CombinatorialTriangulation) (s : Finset Δ.Edge)
    (e' : Δ.Edge) : (∑ q ∈ s, Δ.edgeBalanced q).1 e' = if e' ∈ s then 2 else 0 := by
  rw [Submodule.coe_sum, Finset.sum_apply]
  simp only [edgeBalanced_apply, Finset.sum_ite_eq]

/-- The generator `X_e = Z_e²` of an edge goes to the monomial with exponent `2` on each side
that carries `e`: the product of the generators of the sides of `e`. -/
theorem splitTheta_edgeGenerator (Δ : CombinatorialTriangulation) [DecidableEq Δ.Face] (ω : Rˣ)
    (e : Δ.Edge) :
    Δ.splitTheta R ω (Δ.edgeGenerator R ω e) =
      (disjointTriangles Δ.Face).balancedMonomial R ω
        (∑ p ∈ Finset.univ.filter (fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = e),
          (disjointTriangles Δ.Face).edgeBalanced p) := by
  rw [show Δ.edgeGenerator R ω e = Δ.balancedMonomial R ω (Δ.edgeBalanced e) from rfl,
    splitTheta_balancedMonomial]
  congr 1
  refine Subtype.ext (funext ?_)
  rintro ⟨T, i⟩
  refine (edgeBalanced_apply Δ e _).trans
    ((sum_edgeBalanced_apply (disjointTriangles Δ.Face)
      (Finset.univ.filter (fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = e)) (T, i)).trans ?_).symm
  by_cases h : Δ.side T i = e
  · rw [if_pos h, if_pos]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  · rw [if_neg h, if_neg]
    exact fun hm => h (Finset.mem_filter.1 hm).2

/-- In the square the glued edge has two sides, one in each face, and its generator goes to the
product of their generators. -/
theorem splitTheta_square_edgeGenerator (ω : Rˣ) :
    square.splitTheta R ω (square.edgeGenerator R ω 2) =
      (disjointTriangles (Fin 2)).edgeGenerator R ω (0, 2) *
        (disjointTriangles (Fin 2)).edgeGenerator R ω (1, 2) := by
  rw [show square.edgeGenerator R ω 2 = square.balancedMonomial R ω (square.edgeBalanced 2)
    from rfl, splitTheta_balancedMonomial]
  simp only [CombinatorialTriangulation.edgeGenerator, CombinatorialTriangulation.balancedMonomial,
    QuantumTorus.monomial_mul]
  rw [show ((disjointTriangles (Fin 2)).weilPetersson.compl₁₂
      (disjointTriangles (Fin 2)).balancedMaps.subtype
      (disjointTriangles (Fin 2)).balancedMaps.subtype)
      ((disjointTriangles (Fin 2)).edgeBalanced (0, 2))
      ((disjointTriangles (Fin 2)).edgeBalanced (1, 2)) = 0 by
    decide,
    zpow_zero, Units.val_one, map_one, one_mul]
  congr 1
  decide

/-- A boundary edge of the square has one side, and its generator goes to the generator of that
side. -/
theorem splitTheta_square_edgeGenerator_boundary (ω : Rˣ) :
    square.splitTheta R ω (square.edgeGenerator R ω 0) =
      (disjointTriangles (Fin 2)).edgeGenerator R ω (0, 0) := by
  rw [show square.edgeGenerator R ω 0 = square.balancedMonomial R ω (square.edgeBalanced 0)
    from rfl, splitTheta_balancedMonomial]
  simp only [CombinatorialTriangulation.edgeGenerator]
  congr 1
  decide

/-- The splitting morphism is injective: every edge is a side of some face. -/
theorem splitTheta_injective (Δ : CombinatorialTriangulation) [DecidableEq Δ.Face] (ω : Rˣ) :
    Function.Injective (Δ.splitTheta R ω) :=
  QuantumTorus.map_injective _ _ fun k l h => Subtype.ext (funext fun e => by
    obtain ⟨T, i, rfl⟩ := Δ.exists_side e
    exact congrFun (congrArg Subtype.val h) (T, i))

/-- On a disjoint union of triangles nothing is glued, and the splitting morphism is the
identity. -/
theorem splitTheta_disjointTriangles (Φ : Type) [Fintype Φ] [DecidableEq Φ] (ω : Rˣ)
    (x : (disjointTriangles Φ).BalancedChekhovFock R ω) :
    @splitTheta R _ (disjointTriangles Φ) ‹DecidableEq Φ› ω x = x :=
  AlgHom.congr_fun (QuantumTorus.map_id_algHom (R := R) (ω := ω)
    (B := (disjointTriangles Φ).weilPetersson.compl₁₂ (disjointTriangles Φ).balancedMaps.subtype
      (disjointTriangles Φ).balancedMaps.subtype)) x

/-- The coordinates of a monomial in the basis of monomials. -/
theorem monomialBasis_repr_monomial {E : Type*} [AddCommGroup E] (ω : Rˣ)
    (B : LinearMap.BilinForm ℤ E) (k : E) :
    (QuantumTorus.monomialBasis ω B).repr (QuantumTorus.monomial R ω B k) = Finsupp.single k 1 := by
  have h := (QuantumTorus.monomialBasis (R := R) ω B).repr_self k
  rwa [QuantumTorus.monomialBasis, Module.Basis.coe_mk] at h

/-- The splitting morphism of the square is not onto: the generator of one side of the glued edge
is no image, since the exponents of an image agree on the two sides of that edge. -/
theorem splitTheta_square_not_surjective [Nontrivial R] (ω : Rˣ) :
    (disjointTriangles (Fin 2)).edgeGenerator R ω (0, 2) ∉ Set.range (square.splitTheta R ω) := by
  rintro ⟨x, hx⟩
  have hφ : ((QuantumTorus.monomialBasis ω ((disjointTriangles (Fin 2)).weilPetersson.compl₁₂
      (disjointTriangles (Fin 2)).balancedMaps.subtype
      (disjointTriangles (Fin 2)).balancedMaps.subtype)).coord
        ((disjointTriangles (Fin 2)).edgeBalanced (0, 2))).comp
          (square.splitTheta R ω).toLinearMap = 0 := by
    refine (QuantumTorus.monomialBasis ω
      (square.weilPetersson.compl₁₂ square.balancedMaps.subtype
        square.balancedMaps.subtype)).ext fun k => ?_
    have hk : QuantumTorus.monomialBasis (R := R) ω
        (square.weilPetersson.compl₁₂ square.balancedMaps.subtype square.balancedMaps.subtype) k =
          square.balancedMonomial R ω k := by
      rw [QuantumTorus.monomialBasis, Module.Basis.coe_mk]
      rfl
    rw [hk, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.zero_apply,
      splitTheta_balancedMonomial, Module.Basis.coord_apply]
    refine (DFunLike.congr_fun (monomialBasis_repr_monomial R ω _ _) _).trans ?_
    rw [Finsupp.single_apply, if_neg]
    intro hc
    have h0 := congrFun (congrArg Subtype.val hc) ((0 : Fin 2), (2 : Fin 3))
    have h1 := congrFun (congrArg Subtype.val hc) ((1 : Fin 2), (2 : Fin 3))
    have h2 : k.1 (square.side 0 2) = k.1 (square.side 1 2) := rfl
    have e0 : ((disjointTriangles (Fin 2)).edgeBalanced ((0 : Fin 2), (2 : Fin 3))).1
        ((0 : Fin 2), (2 : Fin 3)) = 2 := by decide
    have e1 : ((disjointTriangles (Fin 2)).edgeBalanced ((0 : Fin 2), (2 : Fin 3))).1
        ((1 : Fin 2), (2 : Fin 3)) = 0 := by decide
    rw [e0] at h0
    rw [e1] at h1
    have h0' : k.1 (square.side 0 2) = 2 := h0
    have h1' : k.1 (square.side 1 2) = 0 := h1
    omega
  have h := LinearMap.congr_fun hφ x
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hx, LinearMap.zero_apply,
    Module.Basis.coord_apply] at h
  have h' := (DFunLike.congr_fun (monomialBasis_repr_monomial R ω _
    ((disjointTriangles (Fin 2)).edgeBalanced (0, 2))) _).symm.trans h
  rw [Finsupp.single_eq_same] at h'
  exact one_ne_zero h'

end SplitTheta

end QuantumTraceBasicSanity
