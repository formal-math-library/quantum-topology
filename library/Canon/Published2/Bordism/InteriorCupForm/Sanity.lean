/-
Tests of the cup product form of a surface with boundary.
-/
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.TorusCohomology
import Canon.Lemmas.BordismPresentation.Signature.Wall.Half
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Published2.Bordism.Bent
import Canon.Published2.Bordism.InteriorCohomology.Sanity
import Canon.Published2.Bordism.InteriorCupForm

/-!
# Tests of the cup product form of a surface with boundary

The form is computed on every fundamental cycle and is determined by one of them. It is
skew-symmetric and nondegenerate, changes its sign with the orientation, and is not zero for the
torus. For a surface without boundary it is the intersection form on all classes of degree one.
-/

namespace Published2.Bordism.InteriorCupFormTests

open AlgebraicTopology BordismB Manifold Set
open scoped Manifold

variable {M N : ClosedOrientedManifold 1}

/-- The value on the classes of two relative cocycles is that of their cup product on any
fundamental cycle. -/
theorem interiorCupForm_apply (S : BordismB M N) {z : singularChain S.carrier (1 + 1)}
    (hz : IsFundamentalCycle S.orientation z)
    (φ ψ : relativeCocycles ℝ S.carrier ℝ ((𝓡∂ 2).boundary S.carrier) 1) :
    interiorCupForm S (interiorClass S 1 φ) (interiorClass S 1 ψ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) z :=
  (existsUnique_cupForm S).exists.choose_spec z hz φ ψ

/-- One fundamental cycle determines the form. -/
theorem eq_interiorCupForm (S : BordismB M N) {z : singularChain S.carrier (1 + 1)}
    (hz : IsFundamentalCycle S.orientation z) (ω : LinearMap.BilinForm ℝ (interiorCohomology S 1))
    (h : ∀ φ ψ : relativeCocycles ℝ S.carrier ℝ ((𝓡∂ 2).boundary S.carrier) 1,
      ω (interiorClass S 1 φ) (interiorClass S 1 ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) z) :
    ω = interiorCupForm S := by
  ext a b
  obtain ⟨φ, rfl⟩ := interiorClass_surjective S 1 a
  obtain ⟨ψ, rfl⟩ := interiorClass_surjective S 1 b
  rw [h, interiorCupForm_apply S hz]

/-- The form is skew-symmetric. -/
theorem interiorCupForm_swap (S : BordismB M N) (a b : interiorCohomology S 1) :
    interiorCupForm S a b = -interiorCupForm S b a := by
  obtain ⟨z, hz⟩ := S.exists_isFundamentalCycle
  obtain ⟨φ, rfl⟩ := interiorClass_surjective S 1 a
  obtain ⟨ψ, rfl⟩ := interiorClass_surjective S 1 b
  rw [interiorCupForm_apply S hz, interiorCupForm_apply S hz]
  have h := cochainCup_sub_mem_relativeCoboundaries (LinearMap.mul ℝ ℝ) φ.2 ψ.2
  rw [show (LinearMap.mul ℝ ℝ).flip = LinearMap.mul ℝ ℝ from
    LinearMap.ext fun a => LinearMap.ext fun b => mul_comm b a,
    show (-1 : ℤ) ^ (1 * 1) = -1 by norm_num, neg_one_zsmul, sub_neg_eq_add] at h
  obtain ⟨η, hη, e⟩ := mem_relativeCoboundaries_succ_iff.1 h
  have h1 : IntersectionForm.chainEval z (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1 +
      cochainCup (LinearMap.mul ℝ ℝ) 1 1 ψ.1 φ.1) = 0 := by
    rw [← e]
    refine (IntersectionForm.linearCombination_singularChainBoundary_real 1 η z).symm.trans ?_
    exact IntersectionForm.linearCombination_eq_zero_of_mem_singularChainsIn
      (fun σ hσ => IntersectionForm.apply_eq_zero_of_mem_relativeCochains hη σ hσ) hz.2.1
  rw [map_add] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- The form is nondegenerate. -/
theorem eq_zero_of_interiorCupForm (S : BordismB M N) (a : interiorCohomology S 1)
    (h : ∀ b, interiorCupForm S a b = 0) : a = 0 := by
  obtain ⟨z, hz⟩ := S.exists_isFundamentalCycle
  obtain ⟨φ, rfl⟩ := interiorClass_surjective S 1 a
  obtain ⟨k, hk, hk0, -, -, -, hk1⟩ := exists_interiorPush_fixing (I := 𝓡∂ 2) (S := S.carrier)
    isClosed_empty (empty_subset _) isCompact_univ
  let U : TopologicalSpace.Opens S.carrier :=
    ⟨(𝓡∂ 2).interior S.carrier, (𝓡∂ 2).isOpen_interior (n := 1) one_ne_zero⟩
  let G : C(unitInterval × (univ : Set S.carrier), (univ : Set S.carrier)) :=
    ⟨fun x => ⟨k (x.1, x.2), trivial⟩, (hk.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have key : ∀ χ ∈ compactSupportCocycles (U : Set S.carrier) 1, Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 2 φ.1 (realCochain χ)) z = 0 := by
    rintro χ ⟨⟨K, hK, hKU, hχK⟩, hχd⟩
    have hv : IsVanishingOn (realCochain χ) Kᶜ := fun σ hσ => by simp [realCochain, hχK σ hσ]
    have hS : realCochain χ ∈ relativeCocycles ℝ S.carrier ℝ ((𝓡∂ 2).boundary S.carrier) 1 :=
      ⟨mem_relativeCochains_iff_forall.2 (hv.mono fun y hy hyK =>
        disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hKU hyK) hy),
        mem_singularCocycles_iff.2
          (BordismPresentation.SignatureLayer.singularCoboundary_realCochain_eq_zero hχd)⟩
    exact (interiorCupForm_apply S hz φ ⟨_, hS⟩).symm.trans (h _)
  obtain ⟨β, hβ⟩ :=
    BordismPresentation.SignatureLayer.exists_isVanishingOn_sub_of_forall_cup_eq_zero (q := 0)
      (m := 0) hz two_ne_zero rfl U (fun x hx => hx) (mem_singularCocycles_iff.1 φ.2.2) key
      (A := univ) G (fun x => Subtype.ext (hk0 x)) fun x => hk1 x trivial
  exact Subtype.ext (singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2
    ⟨β, funext fun σ => (sub_eq_zero.1 (hβ σ fun _ => trivial)).symm⟩))

/-- With the opposite orientation the form changes its sign. -/
theorem interiorCupForm_oppositeFilling (S : BordismB (ClosedOrientedManifold.empty 1) N)
    (a b : interiorCohomology S 1) :
    interiorCupForm (oppositeFilling S) a b = -interiorCupForm S a b := by
  obtain ⟨z, hz⟩ := S.exists_isFundamentalCycle
  obtain ⟨φ, rfl⟩ := interiorClass_surjective S 1 a
  obtain ⟨ψ, rfl⟩ := interiorClass_surjective S 1 b
  rw [interiorCupForm_apply S hz, ← map_neg]
  exact interiorCupForm_apply (oppositeFilling S) hz.neg_orientation φ ψ

/-- For a surface without boundary the form is the intersection form on all classes of degree
one. -/
theorem interiorCupForm_of_isEmpty [IsEmpty M.carrier] [IsEmpty N.carrier] (S : BordismB M N)
    {z : singularChain S.carrier (1 + 1)} (hz : IsFundamentalCycle S.orientation z)
    (φ ψ : singularCocyclesB ℝ S.carrier ℝ 1) (a b : interiorCohomology S 1)
    (ha : a.1 = Submodule.Quotient.mk φ) (hb : b.1 = Submodule.Quotient.mk ψ) :
    interiorCupForm S a b =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) z := by
  have h0 : (𝓡∂ 2).boundary S.carrier = ∅ := by
    rw [← S.range_sumElim_ends, range_eq_empty]
  have h1 : ∀ φ : singularCocyclesB ℝ S.carrier ℝ 1,
      φ.1 ∈ relativeCocycles ℝ S.carrier ℝ ((𝓡∂ 2).boundary S.carrier) 1 := fun φ =>
    ⟨mem_relativeCochains_iff_forall.2 fun s hs =>
      absurd (hs (stdSimplex.vertex 0)) (by simp [h0]), φ.2⟩
  rw [show a = interiorClass S 1 ⟨φ.1, h1 φ⟩ from Subtype.ext ha,
    show b = interiorClass S 1 ⟨ψ.1, h1 ψ⟩ from Subtype.ext hb, interiorCupForm_apply S hz]

/-- The form of the torus is not zero. -/
theorem interiorCupForm_torusBordism_ne_zero : interiorCupForm CircleWitness.torusBordism ≠ 0 := by
  intro h
  have : Nontrivial (singularCohomologyB ℝ CircleWitness.torusBordism.carrier ℝ 1) :=
    nontrivial_singularCohomology_one_of_homeomorph_prod_circle
      Manifold.TorusOverHalfSpace.ofProd.symm.toHomeomorph ℝ ℝ
  obtain ⟨a, ha⟩ := exists_ne (0 : singularCohomologyB ℝ CircleWitness.torusBordism.carrier ℝ 1)
  have h1 : a ∈ interiorCohomology CircleWitness.torusBordism 1 := by
    rw [InteriorCohomologyTests.interiorCohomology_of_isEmpty]
    trivial
  exact ha (congrArg Subtype.val (eq_zero_of_interiorCupForm _ ⟨a, h1⟩ fun b => by rw [h]; rfl))

end Published2.Bordism.InteriorCupFormTests
