import Canon.Lemmas.CraneYetter.Colouring
import Canon.Lemmas.CraneYetter.QuantumSl2
import Canon.Lemmas.CraneYetter.VecG
import Canon.Lemmas.Links2.CraneYetter.SuperSphere
import Canon.Published2.CraneYetter.Weight

/-!
# Tests for the weight of a colouring

* `stateSum_eq_finsum_weight`: the state sum of Crane, Kauffman and Yetter is the sum of the weights
  of all colourings.
* `weight_eq_zero`: a default value.
* `finsum_weight_labels`: for a labelling of the triangles and of the tetrahedra, the weights with
  all the basis vectors add up to the factors of the dimensions times the sum over the basis vectors
  of the product of the networks of the 4-simplices, in which the basis vectors are contracted.
* `weight_tetrahedron`: the weight on one tetrahedron, without 4-simplices, is the product of the
  dimensions of its four faces over that of the tetrahedron and `N ^ 2`.
* `finsum_weight_quantumSl2`: for quantum `sl₂` at `q = exp(2πi/8)`, whose simple objects have the
  dimensions `1`, `√2`, `1`, the weights on one tetrahedron add up to `2 + √2`.
* `weight_simplexBoundary_super`: on the boundary of the 5-simplex, a 4-sphere, a colouring by super
  vector spaces has the weight `2 ^ (-9)`; the 15j symbols contribute the factor `-1`.
-/

namespace Published2.CraneYetter.Sanity

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w v u w'

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {X : Type w'} [TopologicalSpace X] {T : TriangulationB X} (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C)
  {ι : I → I → I → Type*} (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  (oT : T.Orientation 4)

/-- **The state sum adds up the weights** of all colourings. -/
theorem stateSum_eq_finsum_weight :
    CraneYetter.IsStateSum.stateSum k θ S B oT =
      ∑ᶠ c : CraneYetter.Colouring T.complex.toPreAbstractSimplicialComplex I ι,
        weight k θ S B oT c := by
  have hv : {v : Fin T.numVertices | ({v} : Finset _) ∈ T.complex.faces} = Set.univ :=
    Set.eq_univ_of_forall T.singleton_mem
  rw [CraneYetter.IsStateSum.stateSum, hv, Set.ncard_univ, Nat.card_fin]
  rfl

/-- **A default value**: when `θ` is no ribbon structure and there is a 4-simplex, every weight is
`0`. -/
theorem weight_eq_zero (hθ : ¬ IsRibbon θ)
    (c : CraneYetter.Colouring T.complex.toPreAbstractSimplicialComplex I ι)
    (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) :
    weight k θ S B oT c = 0 := by
  have h : CraneYetter.fifteenJ k θ S B oT c ξ = 0 := if_neg fun h => hθ h.2
  rw [weight, finprod_eq_zero _ ξ h (Set.toFinite _), mul_zero]

/-- **The contraction of the networks**: for a labelling `f` of the triangles and `t` of the
tetrahedra, the weights of the colourings with these labels add up to the factors of the dimensions
times the sum, over the basis vectors of all tetrahedra, of the product of the 15j symbols. -/
theorem finsum_weight_labels
    (f : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → I) :
    ∑ᶠ p, weight k θ S B oT ⟨f, t, p⟩ =
      (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^
          ((T.numVertices : ℤ) -
            (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ)) *
        (∏ᶠ σ, ribbonScalarDim k θ (S (f σ))) * (∏ᶠ τ, (ribbonScalarDim k θ (S (t τ)))⁻¹) *
        ∑ᶠ p, ∏ᶠ ξ, CraneYetter.fifteenJ k θ S B oT ⟨f, t, p⟩ ξ := by
  refine Eq.trans ?_ (mul_finsum
    (fun p => ∏ᶠ ξ, CraneYetter.fifteenJ k θ S B oT ⟨f, t, p⟩ ξ) _).symm
  rfl

end General

section Tetrahedron

open _root_.CraneYetter

/-- **One tetrahedron**: for a space triangulated by one tetrahedron, with four vertices, six edges
and no 4-simplex, the weight of a colouring is the product of the dimensions of the objects on the
four faces over the dimension of the object on the tetrahedron and the square of `N`. -/
theorem weight_tetrahedron (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    {I : Type*} (S : I → C) {ι : I → I → I → Type*}
    (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c)) {X : Type*} [TopologicalSpace X]
    (h : (⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization ≃ₜ X)
    (oT : (TriangulationB.ofHomeomorph ⊤ h).Orientation 4)
    (c : CraneYetter.Colouring tetrahedron.complex I ι) :
    weight k θ S B oT c =
      (∏ i : Fin 4, ribbonScalarDim k θ (S (c.face (tetrahedron.tri i)))) /
        (ribbonScalarDim k θ (S (c.tet tetrahedron.tet)) *
          (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^ 2) := by
  have h1 : ∏ᶠ σ : tetrahedron.complex.OrdTriangle, ribbonScalarDim k θ (S (c.face σ)) =
      ∏ i : Fin 4, ribbonScalarDim k θ (S (c.face (tetrahedron.tri i))) := by
    rw [← finprod_comp_equiv tetrahedron.triEquiv, finprod_eq_prod_of_fintype]
    rfl
  have h2 : ∏ᶠ τ : tetrahedron.complex.OrdTetrahedron, (ribbonScalarDim k θ (S (c.tet τ)))⁻¹ =
      (ribbonScalarDim k θ (S (c.tet tetrahedron.tet)))⁻¹ := finprod_unique _
  have h3 : ∏ᶠ ξ : tetrahedron.complex.OrdFourSimplex, CraneYetter.fifteenJ k θ S B oT c ξ = 1 :=
    finprod_of_isEmpty _
  have h0 : (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^
      (((4 : ℕ) : ℤ) - (Nat.card tetrahedron.complex.OrdEdge : ℤ)) =
      ((∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^ 2)⁻¹ := by
    rw [tetrahedron.natCard_ordEdge, ← zpow_natCast, ← zpow_neg]
    norm_num
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 h1) h2) h3).trans ?_
  rw [mul_one, div_eq_mul_inv, mul_inv]
  ring

/-- **Quantum `sl₂`** at `q = exp(2πi/8)`: its simple objects have the dimensions `1`, `√2`, `1`,
and the weights of the colourings of one tetrahedron add up to `2 + √2`. -/
theorem finsum_weight_quantumSl2 {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16))
    (S : SimpleClass (QuantumSl2.FundamentalQuotient s) → QuantumSl2.FundamentalQuotient s)
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
    {ι : SimpleClass (QuantumSl2.FundamentalQuotient s) →
      SimpleClass (QuantumSl2.FundamentalQuotient s) →
      SimpleClass (QuantumSl2.FundamentalQuotient s) → Type}
    (B : ∀ a b c : SimpleClass (QuantumSl2.FundamentalQuotient s),
      Module.Basis (ι a b c) ℂ (S a ⊗ S b ⟶ S c))
    (oT : (TriangulationB.ofHomeomorph (⊤ : AbstractSimplicialComplex (Fin 4))
      (Homeomorph.refl _)).Orientation 4) :
    ∑ᶠ c : Colouring tetrahedron.complex (SimpleClass (QuantumSl2.FundamentalQuotient s)) ι,
      weight ℂ (QuantumSl2.FundamentalQuotient.twist s) S B oT c = 2 + (Real.sqrt 2 : ℂ) := by
  have hS' := SimpleClass.nonempty_iso_out_of_mk_eq hS
  refine (tetrahedron.finsum_colouring_quantumSl2_complex hs hS' B _ (fun x => x⁻¹)
    (fun c ξ => fifteenJ ℂ (QuantumSl2.FundamentalQuotient.twist s) S B oT c ξ)).trans ?_
  rw [tetrahedron.mul_sixteen_mul_eq_iff, tetrahedron.natCard_ordEdge,
    tetrahedron.finsum_comp_ribbonScalarDim_quantumSl2_complex hs hS' (fun x => x ^ 2),
    tetrahedron.ofReal_sqrt_two_sq]
  norm_num

end Tetrahedron

section FourSphere

open _root_.CraneYetter simplexBoundaryB TriangulationB.simplexBoundaryB TensorCat.Pointed

/-- **The 4-sphere**: colour the boundary of the 5-simplex by super vector spaces with the trivial
twist, so that the triangles with the vertices `0` and `2` carry the odd line, of dimension `-1`,
and the other ones the even line. There are six vertices and fifteen edges, and `N` is `2`. The
dimensions on the tetrahedra and the 15j symbols contribute a factor `-1` each, so that the weight
is `2 ^ (-9)`. -/
theorem weight_simplexBoundary_super {ι : ZMod 2 → ZMod 2 → ZMod 2 → Type*}
    (B : ∀ x y z : ZMod 2, Module.Basis (ι x y z) ℚ
      ((Pointed.mk x : Pointed (superBicharacter ℚ)) ⊗ Pointed.mk y ⟶ Pointed.mk z))
    (c : Colouring complex (ZMod 2) ι)
    (hc : ∀ σ, c.face σ = if σ.1.1 = 0 ∧ (σ.1.2.1 = 2 ∨ σ.1.2.2 = 2) then 1 else 0) :
    weight ℚ (Iso.refl _) Pointed.mk B (orientation 4) c = (2 ^ 9)⁻¹ := by
  have hN : ((6 : ℕ) : ℤ) - (Nat.card complex.OrdEdge : ℤ) = -9 := by
    rw [natCard_ordEdge]
    norm_num
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg₂ (· ^ ·) SuperSphere.finsum_dim_sq hN) (SuperSphere.finprod_dim_face hc))
    (SuperSphere.finprod_dim_tet B hc)) (SuperSphere.finprod_fifteenJ B hc)).trans ?_
  norm_num

end FourSphere

end Published2.CraneYetter.Sanity
