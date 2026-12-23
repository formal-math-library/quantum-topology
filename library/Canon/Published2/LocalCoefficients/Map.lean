import Canon.Lemmas.Links2.LocalCoefficients.Chains

/-!
# Maps of singular chains with local coefficients

Let `f : X → Y` be a continuous map, `L` a system of local coefficients on `X` and `M` one on `Y`.
A map `φ` from `L` to the pullback `f*M` gives a map from the singular chains of `X` with
coefficients in `L` to those of `Y` with coefficients in `M`.

## Main definitions

* `Published2.LocalCoefficients.map f φ n`: the map of singular `n`-chains.
* `Published2.LocalCoefficients.chainMap f φ`: the map of chain complexes.
-/

universe u u' v w

open CategoryTheory

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {Y : Type u'}
  [TopologicalSpace Y] {L : LocalSystem.{u, v, w} R X} {M : LocalSystem.{u', v, w} R Y}

open scoped Classical in
/-- The **induced map** of singular chains with local coefficients, for a continuous map
`f : X → Y` and a map `φ : L → f*M` of systems of local coefficients on `X`.  It sends the simplex
`σ` of `X` with the coefficient `a`, an element of the fibre of `L` over `σ(e₀)`, to the simplex
`f ∘ σ` of `Y` with the coefficient `φ a`, an element of the fibre of `M` over `f(σ(e₀))`.

See more: costello-tcft-calabi-yau p.47
See more: costello-tcft-calabi-yau p.46
See more: costello-tcft-calabi-yau p.47 -/
def map (f : C(X, Y)) (φ : L ⟶ pullback f M) (n : ℕ) : Chain L n →ₗ[R] Chain M n :=
  DFinsupp.lsum R fun σ => DFinsupp.lsingle (f.comp σ) ∘ₗ (φ.app ⟨σ (stdSimplex.vertex 0)⟩).hom

open scoped Classical in
/-- The value of the induced map on the simplex `σ` with coefficient `a`. -/
theorem map_single (f : C(X, Y)) (φ : L ⟶ pullback f M) {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (a : L.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    map f φ n (DFinsupp.single σ a) = DFinsupp.single (f.comp σ) (φ.app _ a) := by
  rw [map, DFinsupp.lsum_single]
  rfl

/-- The induced map commutes with the operators along maps of standard simplices. -/
theorem along_map (f : C(X, Y)) (φ : L ⟶ pullback f M) {m n : ℕ}
    (α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1)))) (c : Chain L n) :
    along M α (map f φ n c) = map f φ m (along L α c) := by
  classical
  refine LinearMap.congr_fun (f := along M α ∘ₗ map f φ n) (g := map f φ m ∘ₗ along L α)
    (DFinsupp.lhom_ext fun σ a => ?_) c
  refine (congrArg (along M α) (map_single f φ σ a)).trans ((along_single M α (f.comp σ) _).trans
    (.trans ?_ (congrArg (map f φ m) (along_single L α σ a)).symm))
  refine .trans (congrArg (DFinsupp.single _) ?_) (map_single f φ (σ.comp α) _).symm
  exact (ConcreteCategory.congr_hom (φ.naturality (FundamentalGroupoid.fromPath
    (.mk ((segment (stdSimplex.vertex 0) (α (stdSimplex.vertex 0))).map σ.continuous)))) a).symm

/-- The induced map commutes with the boundary. -/
theorem boundary_map (f : C(X, Y)) (φ : L ⟶ pullback f M) (n : ℕ) (c : Chain L (n + 1)) :
    boundary M n (map f φ (n + 1) c) = map f φ n (boundary L n c) := by
  simp only [boundary_apply, map_sum, map_zsmul, along_map]

/-- The **induced chain map** `S_*(X; L) → S_*(Y; M)`, for a continuous map `f : X → Y` and a map
`φ : L → f*M` of systems of local coefficients on `X`; on homology it gives the maps which make the
homology with local coefficients a functor.

See more: costello-tcft-calabi-yau p.47
See more: costello-tcft-calabi-yau p.46
See more: costello-tcft-calabi-yau p.47 -/
def chainMap {Y : Type u} [TopologicalSpace Y] {M : LocalSystem.{u, v, w} R Y} (f : C(X, Y))
    (φ : L ⟶ pullback f M) : chainComplex L ⟶ chainComplex M :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (map f φ n)) fun n => by
    rw [chainComplex_d, chainComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext (boundary_map f φ n))

end Published2.LocalCoefficients
