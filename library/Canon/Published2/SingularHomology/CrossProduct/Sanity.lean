import Canon.Lemmas.Links2.Shuffle.Cover
import Canon.Lemmas.Links2.SingularHomology.CrossProduct
import Canon.Lemmas.StatementNotions.ChainPairing.Shuffle
import Canon.Published2.Shuffle.Sanity
import Canon.Published2.SingularHomology.AffineSimplex
import Canon.Published2.SingularHomology.CrossProduct
import Canon.Published2.SingularHomology.Prism

/-!
# Tests for the cross product of singular chains

* The simplex with a given list of vertices: where it sends vertices, that it is affine, and that
  the simplices of the shuffles cover the product of two simplices.
* A simplex times a point, and the square as two triangles.
* The Leibniz rule and naturality.
* The prism operator is the cross product with the interval.
* The cross product is the Eilenberg–Zilber map of the singular chain complex of Mathlib.
-/

noncomputable section

universe v u

namespace Published2.SingularHomology.CrossProductSanity

open CategoryTheory Opposite Simplicial

section Simplices

variable {m p q : ℕ}

/-- The vertex `j` of the standard simplex goes to the vertex `tⱼ` of the product. -/
theorem productSimplex_vertex (t : Fin (m + 1) → Fin (p + 1) × Fin (q + 1)) (j : Fin (m + 1)) :
    productSimplex t (stdSimplex.vertex j) = (stdSimplex.vertex (t j).1, stdSimplex.vertex (t j).2) :=
  Prod.ext (stdSimplex.map_vertex _ _) (stdSimplex.map_vertex _ _)

/-- The map is affine in the first factor: the coordinate at `i` is the sum of the coordinates at
the vertices over `i`. -/
theorem productSimplex_fst (t : Fin (m + 1) → Fin (p + 1) × Fin (q + 1))
    (z : stdSimplex ℝ (Fin (m + 1))) (i : Fin (p + 1)) :
    (productSimplex t z).1 i = ∑ j, if (t j).1 = i then z j else 0 := by
  change (stdSimplex.map _ z) i = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  rfl

/-- The map is affine in the second factor. -/
theorem productSimplex_snd (t : Fin (m + 1) → Fin (p + 1) × Fin (q + 1))
    (z : stdSimplex ℝ (Fin (m + 1))) (k : Fin (q + 1)) :
    (productSimplex t z).2 k = ∑ j, if (t j).2 = k then z j else 0 := by
  change (stdSimplex.map _ z) k = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  rfl

/-- In the space of pairs of vectors it is the affine simplex on the vertices of the product. -/
theorem affineSimplex_vertices (t : Fin (m + 1) → Fin (p + 1) × Fin (q + 1)) :
    affineSimplex (fun j => (Pi.single (t j).1 1, Pi.single (t j).2 1) :
        Fin (m + 1) → (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ)) =
      SingularSimplex.ofMap
        (((⟨(↑), continuous_subtype_val⟩ : C(stdSimplex ℝ (Fin (p + 1)), _)).prodMap
          (⟨(↑), continuous_subtype_val⟩ : C(stdSimplex ℝ (Fin (q + 1)), _))).comp
            (productSimplex t)) := by
  refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun z => ?_)
  rw [SingularSimplex.affine_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · refine Eq.trans ?_ (productSimplex_fst t z i).symm
    rw [Prod.fst_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by simp [Pi.single_apply, eq_comm]
  · refine Eq.trans ?_ (productSimplex_snd t z k).symm
    rw [Prod.snd_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by simp [Pi.single_apply, eq_comm]

/-- For an interval as the first factor it is the simplex of the prism. -/
theorem prismSimplex_eq (t : Fin (m + 1) → Fin 2 × Fin (q + 1)) : prismSimplex t =
    (ContinuousMap.prodMap stdSimplexHomeomorphUnitInterval (ContinuousMap.id _)).comp
      (productSimplex t) :=
  rfl

/-- The simplices of the shuffles cover `Δᵖ × Δ^q`. -/
theorem iUnion_range_productSimplex (p q : ℕ) :
    ⋃ s : Shuffle p q, Set.range (productSimplex s.1) = Set.univ := by
  refine Set.eq_univ_of_forall fun ⟨x, y⟩ => Set.mem_iUnion.2 ?_
  obtain ⟨s, z, hs, hz, h1, h2⟩ := Shuffle.exists_path_weights (p + q) rfl x y x.2.1 y.2.1
    (x.2.2.trans y.2.2.symm)
  have h3 : ∑ t, z t = 1 := by
    refine Eq.trans ?_ ((Finset.sum_congr rfl fun i _ => h1 i).trans x.2.2)
    rw [Finset.sum_comm]
    simp
  refine ⟨⟨s, hs⟩, ⟨z, hz, h3⟩, Prod.ext (stdSimplex.ext (funext fun i => ?_))
    (stdSimplex.ext (funext fun k => ?_))⟩
  · exact (productSimplex_fst s _ i).trans (h1 i)
  · exact (productSimplex_snd s _ k).trans (h2 k)

end Simplices

section Chains

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {p q : ℕ}

/-- The singular `n`-simplices of a space. -/
abbrev Simplex (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌

/-- A simplex times a point is the simplex of the product over it. -/
theorem crossProduct_point (σ : Simplex X p) (y : Simplex Y 0) :
    ∃ ρ : Simplex (X × Y) p,
      crossProduct R p 0 (Finsupp.single σ 1) (Finsupp.single y 1) = Finsupp.single ρ (1 : R) ∧
      ∀ z, (TopCat.of (X × Y)).toSSetObjEquiv (op ⦋p⦌) ρ z =
        ((TopCat.of X).toSSetObjEquiv (op ⦋p⦌) σ z,
          (TopCat.of Y).toSSetObjEquiv (op ⦋0⦌) y (stdSimplex.vertex 0)) := by
  refine ⟨productFace σ y fun t => (t, 0), ?_, fun z => Prod.ext ?_ ?_⟩
  · have h : Shuffle.crossProduct (id : Fin (p + 1) → _) (id : Fin (0 + 1) → _) =
        Finsupp.single (fun t => (t, 0)) 1 := by
      rw [← ShuffleTests.crossProduct_vertex (fun t : Fin (p + 1) => t) (0 : Fin 1)]
      congr 1
      funext i
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [crossProduct_single, h, mul_one, one_smul]
    exact (readProduct_single R σ y _ 1).trans (congrArg _ Int.cast_one)
  · exact congrArg ((TopCat.of X).toSSetObjEquiv (op ⦋p⦌) σ) (stdSimplex.map_id_apply z)
  · exact congrArg ((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌) y)
      (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)

/-- The product of two edges: the square is cut into two triangles. -/
theorem crossProduct_edge_edge (σ : Simplex X 1) (τ : Simplex Y 1) :
    crossProduct R 1 1 (Finsupp.single σ 1) (Finsupp.single τ 1) =
      Finsupp.single (((TopCat.of (X × Y)).toSSetObjEquiv (op ⦋2⦌)).symm
        ((((TopCat.of X).toSSetObjEquiv (op ⦋1⦌) σ).prodMap
          ((TopCat.of Y).toSSetObjEquiv (op ⦋1⦌) τ)).comp
            (productSimplex ![(0, 0), (1, 0), (1, 1)]))) (1 : R) -
      Finsupp.single (((TopCat.of (X × Y)).toSSetObjEquiv (op ⦋2⦌)).symm
        ((((TopCat.of X).toSSetObjEquiv (op ⦋1⦌) σ).prodMap
          ((TopCat.of Y).toSSetObjEquiv (op ⦋1⦌) τ)).comp
            (productSimplex ![(0, 0), (0, 1), (1, 1)]))) (1 : R) := by
  have h := ShuffleTests.crossProduct_edge_edge (id : Fin 2 → _) (id : Fin 2 → _)
  rw [crossProduct_single, h, mul_one, one_smul, map_sub, readProduct_single, readProduct_single,
    Int.cast_one]
  rfl

/-- **The Leibniz rule** `∂(a × b) = ∂a × b + (-1)^(p+1) a × ∂b` for a chain `a` of dimension
`p + 1` and a chain `b` of dimension `q + 1`. -/
theorem boundary_crossProduct
    (a : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X (p + 1))
    (b : ((TopCat.singularChainComplexOver R).obj (TopCat.of Y)).X (q + 1)) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of (X × Y))).d (p + 1 + (q + 1))
        (p + 1 + q)).hom (crossProduct R (p + 1) (q + 1) a b) =
      (((TopCat.singularChainComplexOver R).obj (TopCat.of (X × Y))).XIsoOfEq
          (show p + (q + 1) = p + 1 + q by omega)).hom.hom
        (crossProduct R p (q + 1)
          ((((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (p + 1) p).hom a) b) +
      (-1 : R) ^ (p + 1) • crossProduct R (p + 1) q a
        ((((TopCat.singularChainComplexOver R).obj (TopCat.of Y)).d (q + 1) q).hom b) :=
  bd_crossTo R (X := X) (Y := Y) (p := p) (q := q) rfl a b

/-- **Naturality**: `(f × g)_* (a × b) = f_* a × g_* b`. -/
theorem map_crossProduct {X' Y' : Type u} [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (a : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X p)
    (b : ((TopCat.singularChainComplexOver R).obj (TopCat.of Y)).X q) :
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom (f.prodMap g))).f (p + q)).hom
        (crossProduct R p q a b) =
      crossProduct R p q (((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f p |>.hom a)
        (((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f q |>.hom b) :=
  push_crossTo R (p := p) (q := q) rfl f g a b

open Finset ChainFactorization.EilenbergZilber in
/-- An edge times an ordered simplex is the prism over it. -/
theorem cross_edge {V W : Type*} {n : ℕ} (x y : V) (b : Fin (n + 1) → W) :
    Shuffle.cross (Nat.add_comm 1 n) ![x, y] b =
      Prism.operator (fun t => Finsupp.single t 1) (fun k => (x, b k)) (fun k => (y, b k)) := by
  rw [Shuffle.cross_eq_sum, powersetCard_one, sum_map, Prism.operator, sum_range]
  refine sum_congr rfl fun i _ => ?_
  have e1 : EZ.sgn 1 {(i : ℕ)} = (-1 : ℤ) ^ (i : ℕ) := by simp [EZ.sgn]
  have e2 (t : ℕ) : EZ.lv {(i : ℕ)} t = if t ≤ i then 0 else 1 := by
    rw [EZ.lv, filter_singleton]
    split_ifs <;> simp <;> omega
  change EZ.sgn 1 {(i : ℕ)} • Finsupp.single (Shuffle.cell (n + 1) ![x, y] b (EZ.lv {(i : ℕ)})
    fun t => t - EZ.lv {(i : ℕ)} t) 1 = _
  rw [e1]
  congr 2
  funext t
  have h4 : ((i.predAbove t : Fin (n + 1)) : ℕ) = if (t : ℕ) ≤ i then (t : ℕ) else t - 1 := by
    rw [Fin.predAbove]
    split_ifs with h5 h6 h6
    · exact absurd (Fin.lt_def.1 h5) (by simpa using h6)
    · rfl
    · rfl
    · exact absurd (Fin.lt_def.2 (by simpa using h6)) h5
  have h5 : b ⟨min (t - if (t : ℕ) ≤ i then 0 else 1) n, by omega⟩ = b (i.predAbove t) :=
    congrArg b (Fin.ext (by
      rw [h4]
      change min _ n = _
      split_ifs <;> omega))
  unfold Shuffle.cell Prism.vertices
  simp only [e2, h5]
  by_cases ht : t ≤ i.castSucc
  · rw [if_pos ht]
    have h6 : (t : ℕ) ≤ i := ht
    simp [h6]
  · rw [if_neg ht]
    have h6 : ¬(t : ℕ) ≤ i := ht
    simp [h6]

/-- The unit interval as a singular simplex of itself. -/
def interval : Simplex unitInterval 1 :=
  ((TopCat.of unitInterval).toSSetObjEquiv (op ⦋1⦌)).symm
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩

/-- **The prism operator** of a homotopy `F : I × X → Y` sends a chain `c` to `F_* (I × c)`. -/
theorem prismOperator_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (F : f.Homotopy g) (n : ℕ) (c : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n) :
    prismOperator R F n c =
      ((TopCat.singularChainComplexOver R).map (TopCat.ofHom F.toContinuousMap)).f (n + 1)
        ((((TopCat.singularChainComplexOver R).obj (TopCat.of (unitInterval × X))).XIsoOfEq
          (Nat.add_comm 1 n)).hom (crossProduct R 1 n (Finsupp.single interval 1) c)) := by
  suffices h : (prismOperator R F n : (Simplex X n →₀ R) →ₗ[R] (Simplex Y (n + 1) →₀ R)) =
      push R F.toContinuousMap (n + 1) ∘ₗ
        crossTo R unitInterval X (Nat.add_comm 1 n) (Finsupp.single interval 1) from
    LinearMap.congr_fun h c
  have h1 : Shuffle.cross (Nat.add_comm 1 n) (id : Fin 2 → _) (id : Fin (n + 1) → _) =
      Prism.operator (fun t => Finsupp.single t 1) (fun k => (0, k)) (fun k => (1, k)) := by
    rw [← cross_edge (0 : Fin 2) 1 fun k : Fin (n + 1) => k]
    congr 1
    funext i
    fin_cases i <;> rfl
  refine Finsupp.lhom_ext fun s r => ?_
  have h2 : push R F.toContinuousMap (n + 1) (crossTo R unitInterval X (Nat.add_comm 1 n)
      (Finsupp.single interval 1) (Finsupp.single s r)) =
      r • push R F.toContinuousMap (n + 1) (readProduct R interval s (n + 1)
        (Prism.operator (fun t => Finsupp.single t 1) (fun k => (0, k)) fun k => (1, k))) := by
    rw [crossTo_single, one_mul, map_smul, h1]
  refine (Finsupp.linearCombination_single (M := Simplex Y (n + 1) →₀ R) R r s).trans
    (Eq.trans (congrArg (fun c : Simplex Y (n + 1) →₀ R => r • c) ?_) h2.symm)
  rw [Prism.operator, Prism.operator, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, readProduct_single, Int.cast_one]
  congr 1
  refine Eq.trans ?_ (Finsupp.mapDomain_single).symm
  rfl

end Chains

section Mathlib

open ChainFactorization.EilenbergZilber StatementNotions.ChainPairing FieldTheoryResults.BlobAction

variable (R : Type u) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {p q : ℕ}

variable (X) in
/-- A chain of `S_*(X; R)` as a chain of Mathlib's singular chain complex, which is built from
coproducts of copies of `R`. -/
def toMathlib (n : ℕ) :
    (Simplex X n →₀ R) →ₗ[R] ((TopCat.singularChainComplex R).obj (TopCat.of X)).X n :=
  Finsupp.linearCombination R fun σ => simplexChain R σ

/-- The cross product is the Eilenberg–Zilber map `S_*X ⊗ S_*Y → S_*(X × Y)` of Mathlib's singular
chain complex. -/
theorem toMathlib_crossProduct (a : Simplex X p →₀ R) (b : Simplex Y q →₀ R) :
    toMathlib R (X × Y) (p + q) (crossProduct R p q a b) =
      pairing (shuffleMap R (TopCat.of X) (TopCat.of Y)) rfl (toMathlib R X p a)
        (toMathlib R Y q b) := by
  let f : (Simplex X p →₀ R) →ₗ[R] (Simplex Y q →₀ R) →ₗ[R] (Simplex (X × Y) (p + q) →₀ R) :=
    crossProduct R p q
  suffices h : f.compr₂ (toMathlib R (X × Y) (p + q)) =
      (pairing (shuffleMap R (TopCat.of X) (TopCat.of Y)) rfl).compl₁₂ (toMathlib R X p)
        (toMathlib R Y q) from LinearMap.congr_fun₂ h a b
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (Finsupp.lhom_ext' fun τ =>
    LinearMap.ext_ring ?_)
  have h1 (τ' : Simplex Y q) : toMathlib R Y q (Finsupp.single τ' 1) = simplexChain R τ' :=
    (Finsupp.linearCombination_single R 1 τ').trans (one_smul R _)
  have h2 : toMathlib R X p (Finsupp.single σ 1) = simplexChain R σ :=
    (Finsupp.linearCombination_single R 1 σ).trans (one_smul R _)
  have h3 : f (Finsupp.single σ 1) (Finsupp.single τ 1) =
      ∑ S ∈ (Finset.range (p + q)).powersetCard p, Finsupp.single (productFace σ τ
        (Shuffle.cell (p + q) id id (EZ.lv S) fun x => x - EZ.lv S x)) (EZ.sgn p S : R) := by
    refine (crossProduct_single R σ τ 1 1).trans ?_
    rw [Shuffle.crossProduct_eq_sum, mul_one, one_smul, map_sum]
    exact Finset.sum_congr rfl fun S _ => readProduct_single R σ τ _ _
  change toMathlib R (X × Y) (p + q) (f (Finsupp.single σ 1) (Finsupp.single τ 1)) =
    pairing (shuffleMap R (TopCat.of X) (TopCat.of Y)) rfl (toMathlib R X p (Finsupp.single σ 1))
      (toMathlib R Y q (Finsupp.single τ 1))
  rw [h1, h2, h3, map_sum]
  refine Eq.trans ?_ (pairing_ezHom R _ (fun _ _ _ => rfl) rfl σ τ).symm
  refine Finset.sum_congr rfl fun S _ => ?_
  exact (Finsupp.linearCombination_single R _ _).trans (Int.cast_smul_eq_zsmul R _ _)

end Mathlib

end Published2.SingularHomology.CrossProductSanity

end
