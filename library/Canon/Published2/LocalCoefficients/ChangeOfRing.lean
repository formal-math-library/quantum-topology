import Canon.Lemmas.Links2.LocalCoefficients.Relative
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Change of the coefficient ring in homology with local coefficients

Let `φ : R → S` be a ring homomorphism, `L` a system of local coefficients on a space `X` whose
fibres are `R`-modules, and `M` one whose fibres are `S`-modules.  A map from `L` to `M` over `φ`,
that is a map of systems from `L` to the restriction of scalars of `M`, gives maps from the singular
chains and from the relative homology with coefficients in `L` to those with coefficients in `M`.
An example of `M` is the extension of scalars of `L`.

## Main definitions

* `Published2.LocalCoefficients.changeOfRing φ f n`: the map of singular `n`-chains.
* `Published2.LocalCoefficients.relativeChangeOfRing φ f A`: the map of relative chain complexes.
* `Published2.LocalCoefficients.homologyChangeOfRing φ f A n`: the map of relative homology.
-/

universe u v v' w

open CategoryTheory

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} {S : Type v'} [CommRing R] [CommRing S] {X : Type u} [TopologicalSpace X]
  {L : LocalSystem.{u, v, w} R X} {M : LocalSystem.{u, v', w} S X} (φ : R →+* S)
  (f : L ⟶ M ⋙ ModuleCat.restrictScalars φ)

/-- The **change of coefficients** on singular chains, for a ring homomorphism `φ : R → S` and a map
`f : L → M` over `φ` of systems of local coefficients on `X`: the chain `∑ aᵢ σᵢ` goes to the chain
`∑ f(aᵢ) σᵢ`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.119.
See more: Kwasik, Sun, Local Coefficients Revisited, arXiv:1801.01148 -/
def changeOfRing (n : ℕ) : Chain L n →ₛₗ[φ] Chain M n where
  toFun := DFinsupp.mapRange (fun σ => f.app ⟨σ (stdSimplex.vertex 0)⟩) fun _ => map_zero _
  map_add' := DFinsupp.mapRange_add _ _ fun _ => map_add _
  map_smul' r c := DFinsupp.ext fun σ => (f.app _).hom.map_smul r (c σ)

open scoped Classical in
/-- The change of coefficients on a single simplex. -/
theorem changeOfRing_single {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (a : L.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    changeOfRing φ f n (DFinsupp.single σ a) = DFinsupp.single σ (f.app _ a) :=
  DFinsupp.mapRange_single (hf := fun _ => map_zero _)

/-- The change of coefficients commutes with the operators along maps of standard simplices. -/
theorem along_changeOfRing {m n : ℕ}
    (α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1)))) (c : Chain L n) :
    along M α (changeOfRing φ f n c) = changeOfRing φ f m (along L α c) := by
  classical
  induction c using DFinsupp.induction with
  | h0 => simp only [map_zero]
  | ha σ a c _ _ hc =>
    rw [map_add, map_add, map_add, map_add, hc, changeOfRing_single, along_single,
      changeOfRing_single]
    refine congrArg (· + _) ((along_single M α σ _).trans (congrArg (DFinsupp.single _) ?_))
    exact (ConcreteCategory.congr_hom (f.naturality (FundamentalGroupoid.fromPath
      (.mk ((segment (stdSimplex.vertex 0) (α (stdSimplex.vertex 0))).map σ.continuous)))) a).symm

/-- The change of coefficients commutes with the boundary. -/
theorem boundary_changeOfRing (n : ℕ) (c : Chain L (n + 1)) :
    boundary M n (changeOfRing φ f (n + 1) c) = changeOfRing φ f n (boundary L n c) := by
  simp only [boundary_apply, map_sum, map_zsmul, along_changeOfRing]

/-- The change of coefficients preserves the chains of a subspace. -/
theorem changeOfRing_mem_chainsIn {A : Set X} {n : ℕ} {c : Chain L n} (hc : c ∈ chainsIn L A n) :
    changeOfRing φ f n c ∈ chainsIn M A n := fun σ hσ =>
  hc σ fun h => hσ ((congrArg (f.app _) h).trans (map_zero _))

/-- The **change of coefficients** on relative chain complexes, `S_*(X, A; L) → S_*(X, A; M)`, for a
map `f : L → M` of systems of local coefficients over a ring homomorphism `φ`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.119.
See more: Kwasik, Sun, Local Coefficients Revisited, arXiv:1801.01148 -/
def relativeChangeOfRing (A : Set X) : relativeChainComplex L A ⟶
    ((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (relativeChainComplex M A) where
  f n := ModuleCat.semilinearMapAddEquiv φ (.of R (Chain L n ⧸ chainsIn L A n))
    (.of S (Chain M n ⧸ chainsIn M A n)) ((chainsIn L A n).mapQ (chainsIn M A n)
      (changeOfRing φ f n) fun _ => changeOfRing_mem_chainsIn φ f)
  comm' := by
    rintro _ n rfl
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_))
    refine (relativeChainComplex_d_mk (changeOfRing φ f (n + 1) c)).trans ?_
    rw [boundary_changeOfRing]
    exact congrArg ((chainsIn L A n).mapQ (chainsIn M A n) (changeOfRing φ f n)
      fun _ => changeOfRing_mem_chainsIn φ f) (relativeChainComplex_d_mk c).symm

/-- The **change of coefficients** on relative homology, `H_n(X, A; L) → H_n(X, A; M)`, for a map
`f : L → M` of systems of local coefficients over a ring homomorphism `φ`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.119.
See more: Kwasik, Sun, Local Coefficients Revisited, arXiv:1801.01148 -/
def homologyChangeOfRing (A : Set X) (n : ℕ) :
    relativeHomology L A n ⟶ (ModuleCat.restrictScalars φ).obj (relativeHomology M A n) :=
  HomologicalComplex.homologyMap (relativeChangeOfRing φ f A) n ≫
    (((relativeChainComplex M A).sc n).mapHomologyIso (ModuleCat.restrictScalars φ)).hom

end Published2.LocalCoefficients
