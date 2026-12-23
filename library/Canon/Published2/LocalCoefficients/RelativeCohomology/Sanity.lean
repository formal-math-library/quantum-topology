import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.Lemmas.Links2.LocalCoefficients.ConstantCohomology
import Canon.Lemmas.Links2.LocalCoefficients.ConstantInterval
import Canon.Published2.LocalCoefficients.RelativeCohomology

/-!
# Tests for relative cohomology with local coefficients

* a cochain is relative if its restriction to the subspace is zero;
* for the empty subspace the complex is that of the space, and for the whole space the cohomology is
  zero;
* a path connected space has no relative cohomology in degree `0` for a nonempty subspace, and a
  nonempty space has some for the empty subspace;
* the interval has relative cohomology in degree `1` for its end points;
* for constant coefficients it is the relative singular cohomology, and the relative cochains are
  those of the library, which are functions on the simplices of the singular simplicial set.
-/

namespace Published2.LocalCoefficients.RelativeCohomologyTests

universe u v w

open CategoryTheory Constant

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- A cochain is relative exactly if it vanishes on the singular simplices of the subspace, as
simplices of the space. -/
theorem mem_relativeCochains_iff {A : Set X} {n : ℕ} (c : Cochain L n) :
    c ∈ relativeCochains L A n ↔ ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), A),
      c (.comp ⟨Subtype.val, continuous_subtype_val⟩ σ) = 0 := by
  refine ⟨fun h σ => h _ ?_, fun h σ hσ => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (σ x).2
  · exact h ⟨Set.codRestrict σ A fun x => hσ ⟨x, rfl⟩, σ.continuous.codRestrict _⟩

/-- The complex relative to the empty subspace is the cochain complex of the space. -/
theorem nonempty_iso_empty : Nonempty (relativeCochainComplex L ∅ ≅ cochainComplex L) := by
  have h (n : ℕ) : relativeCochains L ∅ n = ⊤ :=
    Submodule.eq_top_iff'.2 fun c σ hσ => (hσ ⟨stdSimplex.vertex 0, rfl⟩).elim
  refine ⟨HomologicalComplex.Hom.isoOfComponents
    (fun n => (LinearEquiv.ofTop _ (h n)).toModuleIso) ?_⟩
  rintro i j rfl
  refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  have h' : (cochainComplex L).d i (i + 1) = ModuleCat.ofHom (coboundary L i) :=
    CochainComplex.of_d (fun n => ModuleCat.of R (Cochain L n))
      (fun n => ModuleCat.ofHom (coboundary L n)) i
  exact (ConcreteCategory.congr_hom h' c.1).trans
    (congrArg Subtype.val (relativeCochainComplex_d_apply L c)).symm

/-- The cohomology relative to the whole space is zero. -/
theorem isZero_univ (n : ℕ) : Limits.IsZero (relativeCohomology L (Set.univ : Set X) n) := by
  have (y : relativeCohomology L (Set.univ : Set X) n) : y = 0 := by
    obtain ⟨c, rfl⟩ := surjective_relativeCocycleClass L _ n y
    rw [show c = 0 from Subtype.ext (funext fun σ => c.2.1 σ (Set.subset_univ _)), map_zero]
  exact ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 this)

/-- A path connected space has no cohomology of degree zero relative to a nonempty subspace. -/
theorem isZero_zero [PathConnectedSpace X] (M : ModuleCat.{w} R) {A : Set X} (hA : A.Nonempty) :
    Limits.IsZero (relativeCohomology (constant X M) A 0) := by
  have (y : relativeCohomology (constant X M) A 0) : y = 0 := by
    obtain ⟨c, rfl⟩ := surjective_relativeCocycleClass (constant X M) _ 0 y
    obtain ⟨a, ha⟩ := hA
    refine (relativeCocycleClass_zero_eq_zero_iff (constant X M) A c).2 (funext fun σ => ?_)
    exact (eq_of_coboundary_eq_zero c.2.2 σ (.const _ a)).trans
      (c.2.1 _ (by rintro _ ⟨_, rfl⟩; exact ha))
  exact ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 this)

/-- The cohomology of a nonempty space in degree zero is not zero for constant coefficients other
than zero. -/
theorem not_isZero_empty [Nonempty X] (M : ModuleCat.{w} R) [Nontrivial M] :
    ¬ Limits.IsZero (relativeCohomology (constant X M) ∅ 0) := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  have hc : (fun _ => a : C(stdSimplex ℝ (Fin 1), X) → M) ∈ relativeCocycles (constant X M) ∅ 0 :=
    ⟨fun σ hσ => (hσ ⟨stdSimplex.vertex 0, rfl⟩).elim,
      funext fun σ => (coboundary_zero_apply _ σ).trans (sub_self a)⟩
  have h0 := (relativeCocycleClass_zero_eq_zero_iff (constant X M) ∅ ⟨_, hc⟩).1
    ((ModuleCat.isZero_iff_subsingleton.1 h).elim _ _)
  exact ha (congrFun h0 (.const _ (Classical.arbitrary X)))

/-- The interval has cohomology of degree one relative to its end points, for constant coefficients
other than zero. -/
theorem not_isZero_interval (M : ModuleCat.{w} R) [Nontrivial M] :
    ¬ Limits.IsZero (relativeCohomology (constant unitInterval M) {0, 1} 1) := by
  classical
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  let f (τ : C(stdSimplex ℝ (Fin 1), unitInterval)) : M :=
    if τ (stdSimplex.vertex 0) = 1 then a else 0
  have hf : coboundary (constant unitInterval M) 0 f ∈ relativeCocycles _ {0, 1} 1 := by
    refine ⟨fun σ hσ => ?_,
      LinearMap.congr_fun (coboundary_comp_coboundary (constant unitInterval M) 0) f⟩
    rw [coboundary_zero_apply, apply_one_eq_apply_zero hσ]
    exact sub_self _
  obtain ⟨e, he, hef⟩ :=
    (relativeCocycleClass_succ_eq_zero_iff (constant unitInterval M) _ ⟨_, hf⟩).1
      ((ModuleCat.isZero_iff_subsingleton.1 h).elim _ _)
  have hr {x : unitInterval} (hx : x ∈ ({0, 1} : Set unitInterval)) : e (.const _ x) = 0 :=
    he _ (by rintro _ ⟨_, rfl⟩; exact hx)
  have hc := (coboundary_zero_apply e interval).symm.trans
    ((congrFun hef interval).trans (coboundary_zero_apply f interval))
  rw [interval_zero, interval_one, hr (Or.inl rfl), hr (Or.inr rfl)] at hc
  exact ha (by simpa [f] using ((sub_self (0 : M)).symm.trans hc).symm)

/-- For constant coefficients the relative cohomology is the relative singular cohomology. -/
theorem nonempty_equiv_constant (M : ModuleCat.{w} R) (A : Set X) (n : ℕ) :
    Nonempty (AlgebraicTopology.relativeCohomology R X M A n ≃ₗ[R]
      relativeCohomology (constant X M) A n) :=
  ⟨constantCohomology X M A n⟩

open Opposite Simplicial

private theorem mem_relativeSingularCochains_iff {R : Type u} [CommRing R] {X : TopCat.{u}}
    {M : Type u} [AddCommGroup M] [Module R M] {A : Set X} {n : ℕ}
    (f : (TopCat.toSSet.obj X) _⦋n⦌ → M) :
    f ∈ AlgebraicTopology.relativeSingularCochains R M X {A} n ↔
      ∀ σ, Set.range (X.toSSetObjEquiv _ σ) ⊆ A → f σ = 0 := by
  simp [AlgebraicTopology.relativeSingularCochains]

/-- For constant coefficients a cochain is relative exactly if it is a relative cochain of the
singular simplicial set. -/
theorem comp_mem_relativeSingularCochains_iff {R : Type u} [CommRing R] (X : TopCat.{u})
    (M : ModuleCat.{u} R) (A : Set X) {n : ℕ} (c : Cochain (constant X M) n) :
    (fun σ => c (X.toSSetObjEquiv (op ⦋n⦌) σ) : (TopCat.toSSet.obj X) _⦋n⦌ → M) ∈
        AlgebraicTopology.relativeSingularCochains R M X {A} n ↔
      c ∈ relativeCochains (constant X M) A n :=
  (mem_relativeSingularCochains_iff _).trans
    ((X.toSSetObjEquiv (op ⦋n⦌)).forall_congr fun _ => Iff.rfl)

end Published2.LocalCoefficients.RelativeCohomologyTests
