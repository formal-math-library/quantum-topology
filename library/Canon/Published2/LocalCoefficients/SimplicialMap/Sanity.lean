import Canon.Lemmas.Links2.LocalCoefficients.Simplicial
import Canon.Published2.LocalCoefficients.Map
import Canon.Published2.LocalCoefficients.SimplicialMap
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Tests for the change of coefficients of simplicial chains

* the map commutes with the boundary, and sends cycles to cycles;
* on singular chains it is the map induced by the identity of the space;
* the identity and the composites, and the multiplication by a scalar;
* an isomorphism of systems gives a bijection.
-/

namespace Published2.LocalCoefficients.Tests

universe u v w

open CategoryTheory TriangulatedSpace

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]
  {L M N : LocalSystem.{u, v, w} R X} {T : TriangulationB X} {n : ℕ}

open scoped Classical in
/-- The image of a single simplex with a coefficient. -/
theorem simplicialMap_single (φ : L ⟶ M) (s : T.Simplex n) (a : L.obj ⟨T.vertex (s.vertex 0)⟩) :
    simplicialMap φ T n (DFinsupp.single s a) = DFinsupp.single s (φ.app _ a) :=
  DFinsupp.mapRange_single (hf := fun s => map_zero (φ.app ⟨T.vertex (s.vertex 0)⟩).hom)

/-- The map of simplicial chains commutes with the boundary. -/
theorem simplicialBoundary_simplicialMap (φ : L ⟶ M) (c : SimplicialChain L T (n + 1)) :
    simplicialBoundary M T n (simplicialMap φ T (n + 1) c) =
      simplicialMap φ T n (simplicialBoundary L T n c) := by
  classical
  refine LinearMap.congr_fun (f := simplicialBoundary M T n ∘ₗ simplicialMap φ T (n + 1))
    (g := simplicialMap φ T n ∘ₗ simplicialBoundary L T n) (DFinsupp.lhom_ext fun s a => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, simplicialMap_single, simplicialBoundary_single,
    simplicialBoundary_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, simplicialMap_single]
  exact congrArg (fun b => (-1 : ℤ) ^ (i : ℕ) • DFinsupp.single (s.face i) b)
    (ConcreteCategory.congr_hom (φ.naturality _) a).symm

/-- The image of a cycle is a cycle. -/
theorem simplicialMap_mem_simplicialCycles (φ : L ⟶ M) {c : SimplicialChain L T n}
    (hc : c ∈ simplicialCycles L T n) : simplicialMap φ T n c ∈ simplicialCycles M T n := by
  cases n with
  | zero => trivial
  | succ n =>
    exact (simplicialBoundary_simplicialMap φ c).trans
      ((congrArg _ (LinearMap.mem_ker.1 hc)).trans (map_zero _))

/-- On the singular chains the map is the one induced by the identity of the space and by `φ`. -/
theorem ofSimplicial_simplicialMap (φ : L ⟶ M) (ψ : L ⟶ pullback (.id X) M)
    (h : ∀ x (a : L.obj x), ψ.app x a = φ.app x a) (c : SimplicialChain L T n) :
    ofSimplicial M T n (simplicialMap φ T n c) = map (.id X) ψ n (ofSimplicial L T n c) := by
  classical
  refine LinearMap.congr_fun (f := ofSimplicial M T n ∘ₗ simplicialMap φ T n)
    (g := map (.id X) ψ n ∘ₗ ofSimplicial L T n) (DFinsupp.lhom_ext fun s a => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, simplicialMap_single, ofSimplicial_single,
    ofSimplicial_single, map_single]
  exact congrArg (fun b => (DFinsupp.single s.toSingular b : Chain M n))
    ((ConcreteCategory.congr_hom (φ.naturality _) a).symm.trans (h _ _).symm)

/-- The identity gives the identity. -/
theorem simplicialMap_id (c : SimplicialChain L T n) : simplicialMap (𝟙 L) T n c = c :=
  DFinsupp.ext fun _ => rfl

/-- A composite gives the composite. -/
theorem simplicialMap_comp (φ : L ⟶ M) (ψ : M ⟶ N) (c : SimplicialChain L T n) :
    simplicialMap (φ ≫ ψ) T n c = simplicialMap ψ T n (simplicialMap φ T n c) :=
  DFinsupp.ext fun _ => rfl

/-- The multiplication by a scalar on the system is the multiplication by it on the chains. -/
theorem simplicialMap_smul (r : R) (c : SimplicialChain L T n) :
    simplicialMap (r • 𝟙 L) T n c = r • c :=
  DFinsupp.ext fun _ => rfl

/-- A linear map `f : A → B` gives a map of constant systems; a chain with coefficients in `A` is
sent to the chain whose coefficients are the images under `f`. -/
theorem simplicialMap_constant {A B : ModuleCat.{w} R} (f : A ⟶ B)
    (c : SimplicialChain (constant X A) T n) (s : T.Simplex n) :
    simplicialMap ((Functor.const (FundamentalGroupoid X)).map f) T n c s = f (c s) :=
  rfl

/-- An isomorphism of systems gives a bijection of the chains. -/
theorem bijective_simplicialMap (e : L ≅ M) : Function.Bijective (simplicialMap e.hom T n) :=
  Function.bijective_iff_has_inverse.2 ⟨simplicialMap e.inv T n,
    fun c => (simplicialMap_comp e.hom e.inv c).symm.trans
      ((congrArg (simplicialMap · T n c) e.hom_inv_id).trans (simplicialMap_id c)),
    fun c => (simplicialMap_comp e.inv e.hom c).symm.trans
      ((congrArg (simplicialMap · T n c) e.inv_hom_id).trans (simplicialMap_id c))⟩

end Published2.LocalCoefficients.Tests
