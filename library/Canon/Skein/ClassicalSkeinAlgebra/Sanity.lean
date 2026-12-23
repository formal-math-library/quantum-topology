/-
Tests for the Kauffman bracket skein algebra of a 3-manifold at `A = -1`.
-/
import Canon.Skein.ClassicalSkeinAlgebra
import Canon.Skein.UnionAlgebra.Sanity

/-!
# Tests for `Skein.classicalSkeinAlgebra`

* Its vector space is the skein module: sums and complex multiples are those of the skein
  module, the skein relation reads `[L₊] + [L₀] + [L∞] = 0`, and links with homotopic cores,
  such as a link and the link after a crossing change, have the same class.
* Its laws: the class of the empty link is `1`, and disjoint links multiply to their union.
* It has the universal property of an algebra under disjoint union; the count of components
  gives it a character, so it is not zero, for two copies of `ℝ³` as for any manifold.  For a
  connected manifold it is the skein algebra of the fundamental group (Bullock; Przytycki and
  Sikora).
* Values: for `ℝ³` it is `ℂ`; a trivial knot is `-2` there and its square is `4`, so that the
  square of a knot is not that knot, though the union of the knot with itself is the knot.
-/

namespace Skein.ClassicalSkeinAlgebraSanity

open scoped Manifold ContDiff

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M)
  (hE : Module.finrank ℝ E = 3)

/-- An element of the skein module, seen in the algebra. -/
noncomputable def elt (x : SkeinModule o ℂ (-1)) : classicalSkeinAlgebra o hE := x

/-- The class of a framed link, seen in the algebra. -/
noncomputable def cl (L : FramedLink I M) : classicalSkeinAlgebra o hE := elt o hE (SkeinModule.mk o ℂ (-1) L)

/-- The linear structure is that of the skein module. -/
theorem elt_linear (r : ℂ) (x y : SkeinModule o ℂ (-1)) :
    elt o hE (x + y) = elt o hE x + elt o hE y ∧ elt o hE (r • x) = r • elt o hE x :=
  ⟨rfl, rfl⟩

/-- The identity is the class of the empty link, and two disjoint links multiply to their
union. -/
theorem cl_empty_and_union :
    cl o hE ∅ = 1 ∧ ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) → cl o hE L * cl o hE L' = cl o hE L'' :=
  ⟨rfl, SkeinModule.unionMul_mk_mk o hE⟩

/-- The skein relation at `A = -1`. -/
theorem cl_skeinTriple {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    cl o hE Lp + cl o hE L0 + cl o hE Li = 0 := by
  show (SkeinModule.mk o ℂ (-1) Lp + SkeinModule.mk o ℂ (-1) L0 + SkeinModule.mk o ℂ (-1) Li :
    SkeinModule o ℂ (-1)) = 0
  rw [SkeinModule.mk_skeinTriple o ℂ (-1) h]
  simp only [Units.val_neg, Units.val_one, inv_neg, inv_one]
  module

/-- Links with homotopic core curves, such as a link and the link after a crossing change, are
equal in the algebra. -/
theorem cl_eq_of_homotopic {k : ℕ} {L L' : FramedLink I M} {c c' : Fin k → C(Circle, M)}
    (hL : L.HasCores c) (hL' : L'.HasCores c') (h : ∀ i, (c i).Homotopic (c' i)) :
    cl o hE L = cl o hE L' :=
  congrArg (elt o hE) (Homotopy.mk_eq_of_hasCores_of_homotopic o hE ℂ hL hL' h)

/-- **The link with algebras under disjoint union.**  The skein module maps isomorphically onto
the algebra, the class of a link going to itself, and makes it an algebra under disjoint
union. -/
theorem exists_isUnionAlgebra :
    ∃ f : SkeinModule o ℂ (-1) ≃ₗ[ℂ] classicalSkeinAlgebra o hE,
      SkeinModule.IsUnionAlgebra f ∧
        ∀ L, f (SkeinModule.mk o ℂ (-1) L) = cl o hE L :=
  ⟨{ toFun := elt o hE
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     invFun := fun x => x
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl },
    ⟨rfl, fun L L' L'' hd hu => ((cl_empty_and_union o hE).2 L L' L'' hd hu).symm⟩,
    fun _ => rfl⟩

/-- **Universal property.**  A linear map to a commutative algebra which respects disjoint union
is a homomorphism of algebras on `V(M)`. -/
theorem exists_algHom {W : Type*} [CommRing W] [Algebra ℂ W]
    {T : SkeinModule o ℂ (-1) →ₗ[ℂ] W} (hT : SkeinModule.IsUnionHom T) :
    ∃ φ : classicalSkeinAlgebra o hE →ₐ[ℂ] W,
      ∀ L, φ (cl o hE L) = T (SkeinModule.mk o ℂ (-1) L) := by
  obtain ⟨f, hf, hfL⟩ := exists_isUnionAlgebra o hE
  refine ⟨AlgHom.ofLinearMap (T.comp f.symm.toLinearMap) ?_ fun x y => ?_, fun L => ?_⟩
  · have h1 : f.symm 1 = SkeinModule.mk o ℂ (-1) ∅ := by
      rw [← hf.1]
      exact f.symm_apply_apply _
    simp [h1, hT.1]
  · have h := SkeinModule.map_symm_mul_of_isUnionHom hE hf hT (f.symm x) (f.symm y)
    simp only [LinearEquiv.apply_symm_apply] at h
    simpa using h
  · simp [← hfL L]

/-- The count of components is a character, of a disconnected manifold too: the algebra is not
zero. -/
theorem exists_algHom_numComponents :
    ∃ φ : classicalSkeinAlgebra o hE →ₐ[ℂ] ℂ, ∀ (k : ℕ) (L : FramedLink I M)
      (c : Fin k → C(Circle, M)), L.HasCores c → φ (cl o hE L) = (-2) ^ k := by
  obtain ⟨T, hT, hval⟩ := UnionAlgebraSanity.exists_isUnionHom_of_pow_three_eq_neg_one (o := o)
    (R := ℂ) (A := -1) (by norm_num)
  obtain ⟨φ, hφ⟩ := exists_algHom o hE hT
  refine ⟨φ, fun k L c hc => ?_⟩
  rw [hφ L, hval k L c hc]
  norm_num

open CharacterVariety in
/-- **Bullock, Przytycki and Sikora.**  For a connected manifold the algebra is the skein algebra
of the fundamental group, a link going to the product of the classes `-[γ]` of its components. -/
theorem exists_algEquiv_groupSkeinAlgebra [ConnectedSpace M] (x : M) :
    ∃ φ : classicalSkeinAlgebra o hE ≃ₐ[ℂ] GroupSkeinAlgebra ℂ (FundamentalGroup M x),
      ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        ∀ γ : Fin k → FundamentalGroup M x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
          φ (cl o hE L) = ∏ i, -GroupSkeinAlgebra.of ℂ (γ i) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_groupSkeinAlgebra o hE x
  have hu := SkeinModule.isUnionAlgebra_of_forall_eq_prod x
    (fun γ => -GroupSkeinAlgebra.of ℂ γ) he
  obtain ⟨f, hf, hfL⟩ := exists_isUnionAlgebra o hE
  obtain ⟨φ, hφ⟩ := exists_algHom o hE (T := e.toLinearMap) hu
  have hφe : φ.toLinearMap.comp f.toLinearMap = e.toLinearMap :=
    SkeinModule.hom_ext o ℂ (-1) fun L => by simp [hfL L, hφ L]
  have hφf : ∀ z, φ z = e (f.symm z) := fun z => by
    have h := LinearMap.congr_fun hφe (f.symm z)
    simpa using h
  refine ⟨AlgEquiv.ofBijective φ ?_, fun k L c hc γ hγ => ?_⟩
  · rw [show ⇑φ = e ∘ f.symm from funext hφf]
    exact e.bijective.comp f.symm.bijective
  · rw [AlgEquiv.coe_ofBijective, hφ L]
    exact he k L c hc γ hγ

section Euclidean

/-- The algebra of `ℝ³`. -/
noncomputable abbrev VEuclidean : CommAlgCat.{0} ℂ :=
  classicalSkeinAlgebra (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin

/-- **`ℝ³`.**  Its algebra is `ℂ`, every link with `k` components being `(-2) ^ k`. -/
theorem exists_algEquiv_euclidean :
    ∃ φ : VEuclidean ≃ₐ[ℂ] ℂ, ∀ (k : ℕ) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (c : Fin k → C(Circle, EuclideanSpace ℝ (Fin 3))), L.HasCores c →
      φ (cl (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin L) = (-2) ^ k := by
  obtain ⟨e, he, -, hval⟩ :=
    UnionAlgebraSanity.exists_isUnionAlgebra_euclidean (R := ℂ) (A := -1) (by norm_num)
  obtain ⟨f, -, hfL⟩ := exists_isUnionAlgebra (Manifold.Orientation.euclidean 3)
    finrank_euclideanSpace_fin
  obtain ⟨φ, hφ⟩ := exists_algHom (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin
    (T := e.toLinearMap) he
  have hφe : φ.toLinearMap.comp f.toLinearMap = e.toLinearMap :=
    SkeinModule.hom_ext _ ℂ (-1) fun L => by simp [hfL L, hφ L]
  have hφf : ∀ z, φ z = e (f.symm z) := fun z => by
    have h := LinearMap.congr_fun hφe (f.symm z)
    simpa using h
  refine ⟨AlgEquiv.ofBijective φ ?_, fun k L c hc => ?_⟩
  · rw [show ⇑φ = e ∘ f.symm from funext hφf]
    exact e.bijective.comp f.symm.bijective
  · rw [AlgEquiv.coe_ofBijective, hφ L, LinearEquiv.coe_coe, hval k L c hc]
    norm_num

/-- **A failing case.**  A trivial knot of `ℝ³` is `-2` and its square is `4`: the rule
`L₁ L₂ = L₁ ∪ L₂` does not hold for a knot and itself. -/
theorem exists_knot_mul_self :
    ∃ O : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      let x := cl (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin O
      x = (-2 : ℂ) • (1 : VEuclidean) ∧ x * x = (4 : ℂ) • (1 : VEuclidean) ∧ x * x ≠ x := by
  obtain ⟨φ, -⟩ := exists_algEquiv_euclidean
  refine ⟨Kink.roundRing, ?_⟩
  intro x
  have hx : x = (-2 : ℂ) • (1 : VEuclidean) := by
    have h := SkeinModule.mk_trivialUnion (Manifold.Orientation.euclidean 3) ℂ (-1)
      Kink.isTrivialUnion_roundRing
    refine (congrArg (elt _ finrank_euclideanSpace_fin) h).trans ?_
    show (_ : SkeinModule (Manifold.Orientation.euclidean 3) ℂ (-1)) =
      (-2 : ℂ) • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) ∅
    rw [← neg_smul]
    congr 1
    norm_num
  have h4 : x * x = (4 : ℂ) • (1 : VEuclidean) := by
    rw [hx, smul_mul_smul_comm, one_mul]
    norm_num
  refine ⟨hx, h4, fun h => ?_⟩
  rw [h4, hx] at h
  have h' := congrArg φ h
  simp at h'
  norm_num at h'

/-- **A disconnected manifold.**  Two copies of `ℝ³` have a skein algebra, which is not zero,
and in it a framed link of one copy times a framed link of the other is their union. -/
theorem nontrivial_two_copies :
    Nontrivial (classicalSkeinAlgebra
      ((Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3))
      finrank_euclideanSpace_fin) ∧
    ∀ L L' L'' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)),
      (L : Set (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))) ⊆ Set.range Sum.inl →
      (L' : Set (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))) ⊆ Set.range Sum.inr →
      (L'' : Set (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))) =
        (L : Set (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))) ∪
          (L' : Set (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))) →
      cl ((Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3))
          finrank_euclideanSpace_fin L *
        cl _ finrank_euclideanSpace_fin L' = cl _ finrank_euclideanSpace_fin L'' := by
  refine ⟨?_, fun L L' L'' hL hL' hu => ?_⟩
  · obtain ⟨φ, -⟩ := exists_algHom_numComponents
      ((Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3))
      finrank_euclideanSpace_fin
    exact φ.domain_nontrivial
  · exact (cl_empty_and_union _ _).2 L L' L''
      ((Set.isCompl_range_inl_range_inr.disjoint.mono hL hL')) hu

end Euclidean

end Skein.ClassicalSkeinAlgebraSanity
