import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SingularChains
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains

/-!
# From integral to rational singular homology

The change of coefficients in singular homology of positive degree is natural; its kernel is
torsion and its image spans.
-/

noncomputable section

open CategoryTheory AlgebraicTopology

namespace Canon

open SingularChainsOver (repr repr_simplexChain d_simplexChain map_simplexChain)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

section Classes

variable (R : Type) [CommRing R]

variable (X) in
/-- The cycles with coefficients in a ring, in positive degree. -/
def cyclesOver (n : ℕ) : Submodule R ((singularChainsOver R X).X (n + 1)) :=
  LinearMap.ker ((singularChainsOver R X).d (n + 1) n).hom

/-- A cycle as an element of the cycles of the complex. -/
def toComplexCycleOver (z : cyclesOver X R n) : (singularChainsOver R X).cycles (n + 1) :=
  (singularChainsOver R X).cyclesMk (i := n + 1) z.1 n (ChainComplex.next_nat_succ n) z.2

variable {R}

lemma iCycles_toComplexCycleOver (z : cyclesOver X R n) :
    (singularChainsOver R X).iCycles (n + 1) (toComplexCycleOver R z) = z.1 :=
  (singularChainsOver R X).i_cyclesMk (i := n + 1) z.1 n (ChainComplex.next_nat_succ n) z.2

lemma iCyclesOver_injective :
    Function.Injective ((singularChainsOver R X).iCycles (n + 1)) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

variable (R X) in
/-- The class of a cycle with coefficients in a ring. -/
def cycleClassOver (n : ℕ) :
    cyclesOver X R n →ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj (ModuleCat.of R R)).obj
        (TopCat.of X) where
  toFun z := (singularChainsOver R X).homologyπ (n + 1) (toComplexCycleOver R z)
  map_add' z w := by
    refine (congrArg ((singularChainsOver R X).homologyπ (n + 1))
      (iCyclesOver_injective ?_)).trans (map_add _ _ _)
    rw [map_add, iCycles_toComplexCycleOver, iCycles_toComplexCycleOver, iCycles_toComplexCycleOver]
    rfl
  map_smul' r z := by
    refine (congrArg ((singularChainsOver R X).homologyπ (n + 1))
      (iCyclesOver_injective ?_)).trans (map_smul _ _ _)
    rw [map_smul, iCycles_toComplexCycleOver, iCycles_toComplexCycleOver]
    rfl

lemma cycleClassOver_surjective : Function.Surjective (cycleClassOver X R n) := fun h => by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((singularChainsOver R X).homologyπ (n + 1))).1 inferInstance h
  refine ⟨⟨(singularChainsOver R X).iCycles (n + 1) y,
    ConcreteCategory.congr_hom ((singularChainsOver R X).iCycles_d (n + 1) n) y⟩, ?_⟩
  exact congrArg ((singularChainsOver R X).homologyπ (n + 1))
    (iCyclesOver_injective (iCycles_toComplexCycleOver _))

lemma cycleClassOver_eq_zero_iff (z : cyclesOver X R n) :
    cycleClassOver X R n z = 0 ↔ ∃ w, (singularChainsOver R X).d (n + 2) (n + 1) w = z.1 := by
  constructor
  · intro h
    have h1 : (singularChainsOver R X).pOpcycles (n + 1) z.1 = 0 := by
      have h2 := congrArg ((singularChainsOver R X).homologyι (n + 1)) h
      rw [← iCycles_toComplexCycleOver z, ← ConcreteCategory.comp_apply,
        ← HomologicalComplex.homology_π_ι, ConcreteCategory.comp_apply]
      exact h2.trans (map_zero _)
    have key : ∀ j, j = n + 2 → (∃ w, (singularChainsOver R X).d j (n + 1) w = z.1) →
        ∃ w, (singularChainsOver R X).d (n + 2) (n + 1) w = z.1 := by
      rintro j rfl h
      exact h
    exact key _ (ChainComplex.prev ℕ (n + 1))
      ((ShortComplex.moduleCat_pOpcycles_eq_zero_iff
        ((singularChainsOver R X).sc (n + 1)) z.1).1 h1)
  · rintro ⟨w, hw⟩
    refine (congrArg ((singularChainsOver R X).homologyπ (n + 1))
      (iCyclesOver_injective (a₂ := (singularChainsOver R X).toCycles (n + 2) (n + 1) w) ?_)).trans ?_
    · rw [iCycles_toComplexCycleOver, ← ConcreteCategory.comp_apply,
        HomologicalComplex.toCycles_i]
      exact hw.symm
    · rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
      rfl

lemma homologyMap_cycleClassOver (f : C(X, Y)) (z : cyclesOver X R n)
    (hz : ((SingularChainsOver.map R f).f (n + 1)).hom z.1 ∈ cyclesOver Y R n) :
    (((singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj (ModuleCat.of R R)).map
      (TopCat.ofHom f)).hom (cycleClassOver X R n z) = cycleClassOver Y R n ⟨_, hz⟩ := by
  refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (SingularChainsOver.map R f) (n + 1)) (toComplexCycleOver R z)).trans
    (congrArg ((singularChainsOver R Y).homologyπ (n + 1)) (iCyclesOver_injective ?_))
  refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (SingularChainsOver.map R f) (n + 1)) (toComplexCycleOver R z)).trans ?_
  rw [iCycles_toComplexCycleOver]
  exact congrArg ((SingularChainsOver.map R f).f (n + 1)) (iCycles_toComplexCycleOver z)

end Classes

/-- An integral chain with its coefficients read in a ring. -/
def coeffChain (R : Type) [CommRing R] (n : ℕ) :
    singularChains X n →+ (singularChainsOver R X).X n :=
  evalChain fun σ => simplexChain R σ

lemma d_coeffChain (R : Type) [CommRing R] (c : singularChains X (n + 1)) :
    (singularChainsOver R X).d (n + 1) n (coeffChain R (n + 1) c) =
      coeffChain R n (singularBoundary X n c) :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := ((singularChainsOver R X).d (n + 1) n).hom.toAddMonoidHom.comp (coeffChain R (n + 1)))
    (g := (coeffChain R n).comp (singularBoundary X n)) fun σ => by
      simp only [AddMonoidHom.comp_apply, coeffChain, evalChain_toChain,
        singularBoundary_toChain, map_sum, map_zsmul]
      exact d_simplexChain σ) c

lemma map_coeffChain (f : C(X, Y)) (c : singularChains X n) :
    ((SingularChainsOver.map ℚ f).f n).hom (coeffChain ℚ n c) =
      coeffChain ℚ n (pushChain f n c) :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := ((SingularChainsOver.map ℚ f).f n).hom.toAddMonoidHom.comp (coeffChain ℚ n))
    (g := (coeffChain ℚ n).comp (pushChain f n)) fun σ => by
      simp only [AddMonoidHom.comp_apply, coeffChain, evalChain_toChain, pushChain_toChain]
      exact map_simplexChain f σ) c

lemma coeffChain_rat_injective : Function.Injective (coeffChain ℚ (X := X) n) := by
  classical
  let coord : singularChains X n →+ (SingularSimplex X n →₀ ℤ) :=
    evalChain fun σ => Finsupp.single σ 1
  have hleft : ∀ c, (Finsupp.liftAddHom fun σ : SingularSimplex X n =>
      zmultiplesHom (singularChains X n) σ.toChain) (coord c) = c :=
    DFunLike.congr_fun (singularChains_addHom_ext
      (f := (Finsupp.liftAddHom fun σ : SingularSimplex X n =>
        zmultiplesHom (singularChains X n) σ.toChain).comp coord)
      (g := AddMonoidHom.id _) fun σ => by simp [coord])
  have hrepr : ∀ c, repr ℚ X n (coeffChain ℚ n c) =
      Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ) (coord c) :=
    DFunLike.congr_fun (singularChains_addHom_ext
      (f := (repr ℚ X n).toLinearMap.toAddMonoidHom.comp (coeffChain ℚ n))
      (g := (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)).comp coord) fun σ => by
        simp [coord, coeffChain, repr_simplexChain])
  intro c c' h
  have h' := congrArg (repr ℚ X n) h
  rw [hrepr, hrepr] at h'
  rw [← hleft c, ← hleft c', Finsupp.mapRange_injective _ Int.cast_zero Int.cast_injective h']

lemma exists_coeffChain_rat_eq_smul (c : (singularChainsOver ℚ X).X n) :
    ∃ (N : ℕ) (a : singularChains X n), N ≠ 0 ∧ coeffChain ℚ n a = (N : ℚ) • c := by
  rw [← (repr ℚ X n).symm_apply_apply c]
  induction repr ℚ X n c using Finsupp.induction_linear with
  | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
  | add f g hf hg =>
    obtain ⟨N, a, hN, ha⟩ := hf
    obtain ⟨M, b, hM, hb⟩ := hg
    refine ⟨N * M, M • a + N • b, mul_ne_zero hN hM, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, ha, hb, map_add, smul_add, Nat.cast_mul,
      ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul,
      mul_comm (M : ℚ)]
  | single σ q =>
    refine ⟨q.den, q.num • SingularSimplex.toChain σ, q.den_nz, ?_⟩
    rw [SingularChainsOver.repr_symm_single, map_zsmul, coeffChain, evalChain_toChain,
      smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]

/-- The rational class of an integral cycle. -/
def rationalCycleClass (n : ℕ) : singularCycles X n →+
    ((singularHomologyFunctor (ModuleCat.{0} ℚ) (n + 1)).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of X) :=
  (cycleClassOver X ℚ n).toAddMonoidHom.comp
    (((coeffChain ℚ (n + 1)).comp (singularCycles X n).subtype).codRestrict (cyclesOver X ℚ n)
      fun z => show _ = (0 : (singularChainsOver ℚ X).X n) by
        show (singularChainsOver ℚ X).d (n + 1) n (coeffChain ℚ (n + 1) z.1) = 0
        rw [d_coeffChain ℚ, show singularBoundary X n z.1 = 0 from z.2, map_zero])

/-- The change of coefficients from `ℤ` to `ℚ` in homology. -/
def rationalHomology (n : ℕ) : singularHomology (n + 1) X →+
    ((singularHomologyFunctor (ModuleCat.{0} ℚ) (n + 1)).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of X) :=
  (cycleClass X n).liftOfSurjective cycleClass_surjective
    ⟨rationalCycleClass n, fun z hz => by
      obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff z).1 hz
      refine (cycleClassOver_eq_zero_iff _).2 ⟨coeffChain ℚ (n + 2) w, ?_⟩
      rw [d_coeffChain ℚ, hw]
      rfl⟩

lemma rationalHomology_cycleClass (z : singularCycles X n) :
    rationalHomology n (cycleClass X n z) = rationalCycleClass n z :=
  (cycleClass X n).liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv cycleClass_surjective) _ z

/-- The change of coefficients is natural. -/
lemma rationalHomology_map (f : C(X, Y)) (x : singularHomology (n + 1) X) :
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) (n + 1)).obj (ModuleCat.of ℚ ℚ)).map
      (TopCat.ofHom f)).hom (rationalHomology n x) =
      rationalHomology n (singularHomologyMap (n + 1) f x) := by
  obtain ⟨z, rfl⟩ := cycleClass_surjective x
  have hz : pushChain f (n + 1) z.1 ∈ singularCycles Y n := by
    show singularBoundary Y n (pushChain f (n + 1) z.1) = 0
    rw [← pushChain_singularBoundary, show singularBoundary X n z.1 = 0 from z.2, map_zero]
  have hzq : ((SingularChainsOver.map ℚ f).f (n + 1)).hom (coeffChain ℚ (n + 1) z.1) ∈
      cyclesOver Y ℚ n := by
    rw [map_coeffChain]
    show (singularChainsOver ℚ Y).d (n + 1) n (coeffChain ℚ (n + 1) (pushChain f (n + 1) z.1)) = 0
    rw [d_coeffChain ℚ, show singularBoundary Y n (pushChain f (n + 1) z.1) = 0 from hz, map_zero]
  rw [singularHomologyMap_cycleClass f z hz, rationalHomology_cycleClass,
    rationalHomology_cycleClass]
  refine (homologyMap_cycleClassOver f _ hzq).trans
    (congrArg (cycleClassOver Y ℚ n) (Subtype.ext ?_))
  exact map_coeffChain f z.1

/-- The kernel of the change of coefficients is torsion. -/
lemma exists_nsmul_eq_zero_of_rationalHomology_eq_zero {x : singularHomology (n + 1) X}
    (h : rationalHomology n x = 0) : ∃ N : ℕ, N ≠ 0 ∧ N • x = 0 := by
  obtain ⟨z, rfl⟩ := cycleClass_surjective x
  rw [rationalHomology_cycleClass] at h
  obtain ⟨w, hw⟩ := (cycleClassOver_eq_zero_iff _).1 h
  obtain ⟨N, a, hN, ha⟩ := exists_coeffChain_rat_eq_smul w
  refine ⟨N, hN, ?_⟩
  rw [← map_nsmul, cycleClass_eq_zero_iff]
  refine ⟨a, coeffChain_rat_injective ?_⟩
  rw [← d_coeffChain ℚ, ha, map_smul, hw, Nat.cast_smul_eq_nsmul]
  exact (map_nsmul (coeffChain ℚ (n + 1)) N z.1).symm

/-- Rational homology is spanned by the integral classes. -/
lemma span_range_rationalHomology :
    Submodule.span ℚ (Set.range (rationalHomology (X := X) n)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨c, rfl⟩ := cycleClassOver_surjective x
  obtain ⟨N, a, hN, ha⟩ := exists_coeffChain_rat_eq_smul c.1
  have hz : a ∈ singularCycles X n := coeffChain_rat_injective (by
    rw [map_zero, ← d_coeffChain ℚ, ha, map_smul,
      show (singularChainsOver ℚ X).d (n + 1) n c.1 = 0 from c.2, smul_zero])
  have e : cycleClassOver X ℚ n c =
      (N : ℚ)⁻¹ • rationalHomology n (cycleClass X n ⟨a, hz⟩) := by
    rw [rationalHomology_cycleClass, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hN), ← map_smul]
    exact congrArg (cycleClassOver X ℚ n) (Subtype.ext ha.symm)
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end Canon

end
