import Canon.Topology.Knot.Khovanov.Lee
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.LinearAlgebra.Dual.Defs

open CategoryTheory

noncomputable section

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- A finite length filtration of a cochain complex `K` of `R`-modules by subcomplexes: submodules
`F i n ⊆ Kⁿ`, decreasing in `i`, preserved by `d`, with `F a = K` and `F b = 0` for some `a`, `b`
(Rasmussen's `0 = C_b ⊂ C_{b-1} ⊂ ⋯ ⊂ C_a = C`).
See more: Rasmussen, Khovanov homology and the slice genus, §3, unnumbered, prose.
Catalogue: qt-def-filtration-of-a-chain-complex. -/
structure FiniteFiltration (K : CochainComplex (ModuleCat.{u} R) ℤ) where
  /-- The subcomplex `C_i` in degree `n`. -/
  F : ℤ → (n : ℤ) → Submodule R (K.X n)
  /-- `C_{i+1} ⊆ C_i`. -/
  antitone : ∀ n, Antitone fun i => F i n
  /-- Each `C_i` is a subcomplex. -/
  d_mem : ∀ i n m, ∀ x ∈ F i n, (K.d n m).hom x ∈ F i m
  /-- `C_a = C`. -/
  exists_eq_top : ∃ a, ∀ n, F a n = ⊤
  /-- `C_b = 0`. -/
  exists_eq_bot : ∃ b, ∀ n, F b n = ⊥

/-- The dual complex `C*` of `K`: `(C*)ⁿ = Hom_R(K^{-n}, R)`, with differential the transpose
`d*(φ) = φ ∘ d` of the differential of `K`.
See more: Rasmussen, Khovanov homology and the slice genus, §3.2, unnumbered, prose (inside the proof
of Proposition 3.9).
Catalogue: qt-con-dual-filtration. -/
def linearDual (K : CochainComplex (ModuleCat.{u} R) ℤ) : CochainComplex (ModuleCat.{u} R) ℤ where
  X n := ModuleCat.of R (Module.Dual R (K.X (-n)))
  d n m := ModuleCat.ofHom (K.d (-m) (-n)).hom.dualMap
  shape n m h := by
    rw [K.shape (-m) (-n) (by simp only [ComplexShape.up_Rel] at h ⊢; omega)]
    ext φ x
    simp only [ModuleCat.hom_zero, ConcreteCategory.hom_ofHom, LinearMap.dualMap_apply,
      LinearMap.zero_apply, map_zero]
  d_comp_d' n m l _ _ := by
    ext φ x
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.dualMap_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    rw [← LinearMap.comp_apply (K.d (-m) (-n)).hom (K.d (-l) (-m)).hom x, ← ModuleCat.hom_comp,
      K.d_comp_d]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

variable {K : CochainComplex (ModuleCat.{u} R) ℤ}


/-- The filtration of `Hⁿ(K)` induced by `F`: a class lies in `S_i` iff it has a representative
cycle in `F i n`.
See more: Rasmussen, Khovanov homology and the slice genus, Definition 3.1.
Catalogue: qt-def-minimal-and-maximal-surviving-q-gradings-in-the-lee-spectral. -/
def homologyFiltration (F : ℤ → (n : ℤ) → Submodule R (K.X n)) (i n : ℤ) :
    Submodule R (K.homology n) :=
  ((F i n).comap (K.iCycles n).hom).map (K.homologyπ n).hom

end CochainComplex


/-- A linear map `f : M → M'` between modules with families `S`, `S'` of submodules is filtered of
degree `k` if `f(S_i) ⊂ S′_{i+k}` for all `i`. The families are arbitrary. The source uses the
notion for maps of filtered chain complexes and for maps of the homology groups with the induced
filtrations: the map `f_*` induced by a filtered chain map of degree `k`, and the maps `p_*`, `∂`
of Lemma 3.8, filtered of degree `-1`. A chain map is filtered of degree `k` exactly when each of
its components is (`HomologicalComplex.Hom.IsFilteredOfDegree`).
See more: Rasmussen, Khovanov homology and the slice genus, §3, unnumbered, prose, pdf p. 6, and
Lemma 3.8.
Catalogue: qt-def-filtered-chain-map. -/
def LinearMap.IsFilteredOfDegree {R M M' : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid M'] [Module R M] [Module R M'] (S : ℤ → Submodule R M)
    (S' : ℤ → Submodule R M') (k : ℤ) (f : M →ₗ[R] M') : Prop :=
  ∀ i, (S i).map f ≤ S' (i + k)

/-- A chain map `f : K ⟶ K'` is a filtered map of degree `k` for filtrations `F` of `K` and `F'`
of `K'` if `f(C_i) ⊂ C′_{i+k}` for all `i`; it respects the filtrations when `k = 0`.
`F` and `F'` are arbitrary families of submodules `F i n ⊆ Kⁿ`, wider than the
source's finite length filtrations by subcomplexes (the constant family `C_i = C` is admitted);
for a `FiniteFiltration` pass `F.F`. It is the degreewise case of the source's notion: `f` is
filtered of degree `k` exactly when every component `f.f n` is, for the families `F · n` and
`F' · n` (`LinearMap.IsFilteredOfDegree`).
See more: Rasmussen, Khovanov homology and the slice genus, §3, unnumbered, prose.
Catalogue: qt-def-filtered-chain-map. -/
def HomologicalComplex.Hom.IsFilteredOfDegree {R : Type u} [CommRing R]
    {K K' : CochainComplex (ModuleCat.{u} R) ℤ} (F : ℤ → (n : ℤ) → Submodule R (K.X n))
    (F' : ℤ → (n : ℤ) → Submodule R (K'.X n)) (k : ℤ) (f : K ⟶ K') : Prop :=
  ∀ i n, ∀ x ∈ F i n, (f.f n).hom x ∈ F' (i + k) n

namespace Khovanov.Lee.LeeCube

variable {R : Type u} [CommRing R] {X : Type u} [Fintype X] [DecidableEq X]
  {res : (X → Bool) → Set (ℝ × ℝ)} [∀ J, Fintype (ConnectedComponents (res J))]
  {edge : ∀ J x, J x = false →
    CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}
  {C : CubeComplex R res edge} (L : LeeCube C) (crossingSign : X → ℤˣ)

/-- The q-filtration of Lee's complex `CKh′(D)`: `C_i` in homological degree `n` is spanned by the
elements of q-grading `≥ i`, the q-grading of `C(D)` transported along the identification of
states (`Khovanov.qGrading`).
See more: Rasmussen, Khovanov homology and the slice genus, §2.3, unnumbered, prose, before
Theorem 2.1.
Catalogue: qt-con-filtration-of-the-lee-complex-by-quantum-grading. -/
def qFiltration (i n : ℤ) : Submodule R ((L.orientedComplex crossingSign).X n) :=
  ⨆ (j : ℤ) (_ : i ≤ j), qGrading R res crossingSign n j

end Khovanov.Lee.LeeCube
