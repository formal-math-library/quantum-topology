import Canon.Lemmas.Links2.Algebra.HomologyClass
import Canon.Lemmas.Links2.LocalCoefficients.Chains
import Canon.Published2.LocalCoefficients.Cochains

/-!
# The Kronecker pairing with local coefficients

Let `L` be a system of local coefficients on a space `X`.  A cochain with coefficients in the dual
system gives every singular simplex a linear form on the fibre of `L` in which the coefficients of
this simplex lie, so it has a value on every chain with coefficients in `L`.  The coboundary is dual
to the boundary, and the values of cocycles on cycles depend on the classes alone.

## Main definitions

* `Published2.LocalCoefficients.evaluation L n`: the values of `n`-cochains with coefficients in
  the dual system on `n`-chains with coefficients in `L`.
* `Published2.LocalCoefficients.kronecker L n`: the pairing of the cohomology of `X` with
  coefficients in the dual system with the homology of `X` with coefficients in `L`.
-/

universe u v w

open CategoryTheory Published2.Algebra

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

open scoped Classical in
/-- The **value of a cochain on a chain** with local coefficients: a cochain `c` with coefficients
in the dual of the system `L` has the value `∑ c(σᵢ)(aᵢ)` on the chain `∑ aᵢ σᵢ` with coefficients
in `L`.  Here `aᵢ` lies in the fibre of `L` over the vertex `0` of `σᵢ`, and `c(σᵢ)` is a linear
form on this fibre. -/
def evaluation (n : ℕ) : Cochain (dual L) n →ₗ[R] Chain L n →ₗ[R] R :=
  (DFinsupp.lsum R (M := fun σ : C(stdSimplex ℝ (Fin (n + 1)), X) =>
    L.obj ⟨σ (stdSimplex.vertex 0)⟩)).toLinearMap

open scoped Classical in
/-- The value on a single simplex with a coefficient. -/
theorem evaluation_single {n : ℕ} (c : Cochain (dual L) n) (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (a : L.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    evaluation L n c (DFinsupp.single σ a) = (show L.obj _ →ₗ[R] R from c σ) a :=
  DFinsupp.lsum_single _ _ _ _

/-- Transport in the dual system is composition with the transport backwards. -/
private theorem transport_dual {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (p q : stdSimplex ℝ (Fin (n + 1))) (φ : L.obj ⟨σ p⟩ →ₗ[R] R) :
    transport (dual L) σ p q φ = φ ∘ₗ transport L σ q p := by
  have h : (L.map (Groupoid.inv (FundamentalGroupoid.fromPath
      (.mk ((segment p q).map σ.continuous))))).hom = transport L σ q p :=
    map_eq_transport σ (segment p q).symm
  rw [← h]
  rfl

/-- The value of a coboundary on a chain is the value of the cochain on the boundary. -/
theorem evaluation_coboundary {n : ℕ} (c : Cochain (dual L) n) (z : Chain L (n + 1)) :
    evaluation L (n + 1) (coboundary (dual L) n c) z = evaluation L n c (boundary L n z) := by
  classical
  have h (α : C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2)))) :
      evaluation L (n + 1) (coalong (dual L) α c) = evaluation L n c ∘ₗ along L α :=
    DFinsupp.lhom_ext fun σ a => by
      rw [LinearMap.comp_apply, along_single, evaluation_single, evaluation_single]
      exact LinearMap.congr_fun (transport_dual L σ _ _ _) a
  simp only [coboundary, boundary, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, h,
    LinearMap.comp_apply]

/-- The two differentials are dual in all degrees. -/
theorem evaluation_d (i j : ℕ) (c : Cochain (dual L) i) (z : Chain L j) :
    evaluation L j ((cochainComplex (dual L)).d i j c) z =
      evaluation L i c ((chainComplex L).d j i z) := by
  by_cases h : i + 1 = j
  · subst h
    rw [chainComplex_d, show (cochainComplex (dual L)).d i (i + 1) =
      ModuleCat.ofHom (coboundary (dual L) i) from CochainComplex.of_d
        (fun n => ModuleCat.of R (Cochain (dual L) n))
        (fun n => ModuleCat.ofHom (coboundary (dual L) n)) i]
    exact evaluation_coboundary L c z
  · rw [HomologicalComplex.shape _ _ _ h, HomologicalComplex.shape _ _ _ h]
    exact (LinearMap.congr_fun (map_zero (evaluation L j)) z).trans
      (map_zero (evaluation L i c)).symm

/-- The values of cocycles on homology classes. -/
private def cocycleValue (n : ℕ) : (chainComplex L).homology n →ₗ[R]
    LinearMap.ker ((cochainComplex (dual L)).d n (n + 1)).hom →ₗ[R] R :=
  factor (surjective_cycleClass (chainComplex L) rfl)
    ((evaluation L n).flip.domRestrict₁₂ _ _) fun z hz => by
      obtain ⟨y, hy⟩ := (cycleClass_eq_zero_iff (chainComplex L) (k := n + 1) (by simp) rfl z).1 hz
      refine LinearMap.ext fun c => (congrArg (evaluation L n c.1) hy.symm).trans ?_
      refine (evaluation_d L n (n + 1) c.1 y).symm.trans ?_
      exact (LinearMap.congr_fun (congrArg (evaluation L (n + 1)) c.2) y).trans
        (LinearMap.congr_fun (map_zero (evaluation L (n + 1))) y)

/-- The **Kronecker pairing** `H^n(X; L*) × H_n(X; L) → R` with local coefficients in a system `L`
and its dual `L*`: the pairing of the class of a cocycle `c` with the class of a cycle
`z = ∑ aᵢ σᵢ` is the value `c(z) = ∑ c(σᵢ)(aᵢ)` of the cocycle on the cycle.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.27.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Lemma 74.6(1)
Convention: the complex of the passage is the singular complex of `X` with coefficients in `L`; its linear forms are the cochains with coefficients in the dual system. -/
def kronecker (n : ℕ) :
    (cochainComplex (dual L)).homology n →ₗ[R] (chainComplex L).homology n →ₗ[R] R :=
  factor (surjective_cycleClass (cochainComplex (dual L)) (i := n) (j := n + 1) (by simp))
    (cocycleValue L n).flip fun c hc => by
      obtain ⟨b, hb⟩ := (cycleClass_eq_zero_iff (cochainComplex (dual L))
        (k := (ComplexShape.down ℕ).next n) (by cases n <;> simp) (by simp) c).1 hc
      refine LinearMap.ext fun x => ?_
      obtain ⟨z, rfl⟩ := surjective_cycleClass (chainComplex L) rfl x
      refine (LinearMap.congr_fun (factor_apply _ _ _ z) c).trans ?_
      refine (LinearMap.congr_fun (congrArg (evaluation L n) hb.symm) z.1).trans ?_
      exact (evaluation_d L _ n b z.1).trans
        ((congrArg (evaluation L _ b) z.2).trans (map_zero (evaluation L _ b)))

end Published2.LocalCoefficients
