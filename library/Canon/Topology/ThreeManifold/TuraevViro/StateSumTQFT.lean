import Canon.CategoryTheory.Monoidal.Fusion.SixJSymbol
import Canon.AlgebraicTopology.TQFT.ThreeDim.Basic
import Canon.Topology.PiecewiseLinear.OrientedTriangulation
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic


open CategoryTheory MonoidalCategory ClosedOrientedManifold FusionRule PivotalCategory
open scoped Matrix

noncomputable section

universe u v

namespace OrderedTriangulation

variable {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M)

instance fintypeVertices : Fintype T.complex.vertices :=
  Set.Finite.fintype (by
    rw [Geometry.SimplicialComplex.vertices_eq]
    exact T.finite_faces.biUnion fun s _ => s.finite_toSet)

def card : ℕ := Fintype.card T.complex.vertices

def vertex : Fin T.card ↪ EuclideanSpace ℝ (Fin T.N) :=
  (@monoEquivOfFin T.complex.vertices _ T.vertexOrder T.card rfl).toEquiv.toEmbedding.trans
    (Function.Embedding.subtype _)

abbrev Simplex (k : ℕ) : Type :=
  {s : Fin (k + 1) → Fin T.card //
    StrictMono s ∧ (Finset.univ.image s).map T.vertex ∈ T.complex.faces}

instance (k : ℕ) : Fintype (T.Simplex k) := Fintype.ofFinite _

variable {T}

def Simplex.sub {j k : ℕ} (σ : T.Simplex k) (s : Fin (j + 1) → Fin T.card)
    (f : Fin (j + 1) → Fin (k + 1)) (hf : StrictMono f) (hs : ∀ i, σ.1 (f i) = s i) :
    T.Simplex j :=
  ⟨s, fun a b h => hs a ▸ hs b ▸ σ.2.1 (hf h),
    T.complex.down_closed σ.2.2 (Finset.map_subset_map.2 fun x hx => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨i, rfl⟩ := hx; exact ⟨f i, hs i⟩)
    (by simp only [Finset.map_nonempty, Finset.image_nonempty, Finset.univ_nonempty])⟩

def Simplex.edge {k : ℕ} (σ : T.Simplex k) (a b : Fin (k + 1)) (h : a < b) : T.Simplex 1 :=
  σ.sub ![σ.1 a, σ.1 b] ![a, b] (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; exact h)
    fun i => by fin_cases i <;> rfl

def Simplex.triangle {k : ℕ} (σ : T.Simplex k) (a b c : Fin (k + 1)) (h : a < b) (h' : b < c) :
    T.Simplex 2 :=
  σ.sub ![σ.1 a, σ.1 b, σ.1 c] ![a, b, c]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; exacts [h, h'])
    fun i => by fin_cases i <;> rfl

variable (T)

structure Orientation where
  sign : T.Simplex 3 → ℤˣ
  sign_coherent : ∀ (σ τ : T.Simplex 3) (i j : Fin 4), σ ≠ τ →
    σ.1 ∘ i.succAbove = τ.1 ∘ j.succAbove →
    sign σ * (-1) ^ (i : ℕ) = -(sign τ * (-1) ^ (j : ℕ))

variable {I K : Type*} [Fintype I] [Field K] (N : I → I → I → ℕ)

def mult (ℓ : T.Simplex 1 → I) (t : T.Simplex 2) : ℕ :=
  N (ℓ (t.edge 0 2 (by decide))) (ℓ (t.edge 0 1 (by decide))) (ℓ (t.edge 1 2 (by decide)))

def stateSum (o : T.Orientation)
    (W : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) K)
    (W' : ∀ a b c d : I, Matrix (RightLabel N a b c d) (LeftLabel N a b c d) K) (μ : I → K) :
    K :=
  ((∑ i, μ i ^ 2) ^ T.card)⁻¹ * ∑ ℓ : T.Simplex 1 → I, (∏ e, μ (ℓ e)) *
    ∑ φ : ∀ t, Fin (T.mult N ℓ t), ∏ σ : T.Simplex 3,
      let x : LeftLabel N (ℓ (σ.edge 0 1 (by decide))) (ℓ (σ.edge 1 2 (by decide)))
          (ℓ (σ.edge 2 3 (by decide))) (ℓ (σ.edge 0 3 (by decide))) :=
        ⟨ℓ (σ.edge 0 2 (by decide)), φ (σ.triangle 0 2 3 (by decide) (by decide)),
          φ (σ.triangle 0 1 2 (by decide) (by decide))⟩
      let y : RightLabel N (ℓ (σ.edge 0 1 (by decide))) (ℓ (σ.edge 1 2 (by decide)))
          (ℓ (σ.edge 2 3 (by decide))) (ℓ (σ.edge 0 3 (by decide))) :=
        ⟨ℓ (σ.edge 1 3 (by decide)), φ (σ.triangle 0 1 3 (by decide) (by decide)),
          φ (σ.triangle 1 2 3 (by decide) (by decide))⟩
      if o.sign σ = 1 then W _ _ _ _ x y else W' _ _ _ _ y x

end OrderedTriangulation

namespace SixjStateSum

section Normalized

variable {I K : Type*} [Field K] {N : I → I → I → ℕ}

def normalizedSixj (s : I → K)
    (W : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) K) (a b c d : I) :
    Matrix (LeftLabel N a b c d) (RightLabel N a b c d) K :=
  Matrix.of fun x y => W a b c d x y / (s x.1 * s y.1)

end Normalized

variable {K : Type v} [Field K] {C : OrientedBordismCategory.{u} 2}
  (S : DisjointUnionBraiding C) {I : Type*} [Fintype I]

variable (k : Type v) [Field k] {B : Type*} [Category B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] {I : Type*} [Fintype I]
  (V : I → B)

abbrev fusionRuleOf (c a b : I) : ℕ := fusionCoeff k (V a) (V b) (V c)

def IsSixjSymbolsOf
    (β : ∀ a b c : I, Module.Basis (Fin (fusionRuleOf k V c a b)) k (V c ⟶ V a ⊗ V b))
    (W : ∀ a b c d : I, Matrix (LeftLabel (fusionRuleOf k V) a b c d)
      (RightLabel (fusionRuleOf k V) a b c d) k) :
    Prop :=
  ∀ (a b c d : I) (x : LeftLabel (fusionRuleOf k V) a b c d),
    β x.1 c d x.2.1 ≫ β a b x.1 x.2.2 ▷ V c =
      ∑ y, W a b c d x y • (β a y.1 d y.2.1 ≫ V a ◁ β b c y.1 y.2.2 ≫ (α_ _ _ _).inv)

abbrev TuraevViroModule (Z : RepresentationCat K S) {Y : S.Cob} (CY : Y ⟶ Y) : Type v :=
  Z.toFunctor.obj Y ⧸ Module.End.maxGenEigenspace (Z.toFunctor.map CY).hom 0

def TuraevViroModule.action (Z : RepresentationCat K S) {Y : S.Cob} (CY : Y ⟶ Y) :
    Module.End K (TuraevViroModule S Z CY) :=
  Submodule.mapQ _ _ (Z.toFunctor.map CY).hom fun _ hx =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) 0 hx

structure SubfactorSixjData (I : Type*) [Fintype I] [DecidableEq I] where
  N : I → I → I → ℕ
  one : I
  N_one_left : ∀ b c, N c one b = if c = b then 1 else 0
  N_one_right : ∀ a c, N c a one = if c = a then 1 else 0
  dual : I → I
  dual_dual : ∀ a, dual (dual a) = a
  N_dual_right : ∀ a b c, N c a b = N a c (dual b)
  N_dual_left : ∀ a b c, N c a b = N b (dual a) c
  W : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) ℂ
  isUnitaryAssociativity : IsUnitaryAssociativity N W
  μ : I → ℝ
  μ_pos : ∀ i, 0 < μ i
  μ_mul : ∀ a b, μ a * μ b = ∑ c, (N c a b : ℝ) * μ c

def ocneanuInvariant {I : Type*} [Fintype I] [DecidableEq I] (D : SubfactorSixjData I)
    {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M) (o : T.Orientation) : ℂ :=
  T.stateSum D.N o (normalizedSixj (fun i => (Real.sqrt (D.μ i) : ℂ)) D.W)
    (fun a b c d => (normalizedSixj (fun i => (Real.sqrt (D.μ i) : ℂ)) D.W a b c d)ᴴ)
    fun i => (D.μ i : ℂ)

end SixjStateSum

namespace OrderedTriangulation

variable {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M)
  {I K : Type*} [Fintype I] [Field K] (N : I → I → I → ℕ)

/-- The state sum of Turaev–Viro type of an ordered triangulation `T` with orientation signs `o`:
`w⁻ᵛ ∑_λ (∏_E μ (λ E)) ∑_φ ∏_σ W(σ; λ, φ)`. Here `v = T.card` counts the vertices,
`w = ∑ i, μ i ^ 2` is required to be non-zero, `λ` runs over the colourings of the edges by `I`,
`φ` over the choices, for every triangle, of one of the `T.mult N λ` basis labels of its
multiplicity space, `E` over the edges and `σ` over the tetrahedra. A tetrahedron of sign `1`
weighs the entry of `Wpos` at its colours and labels, a tetrahedron of sign `-1` the entry of
`Wneg` at the same place; the two families are independent data.

See more: ohtsuki-problems-invariants p.136
See more: ohtsuki-problems-invariants p.137
Convention: the set of 6j-symbols enters as its two families of values on coloured tetrahedra; a tetrahedron 0 < 1 < 2 < 3 is read at (a, b, c, d) = colours of edges 01, 12, 23, 03, left label (colour of 02, faces 023, 012), right label (colour of 13, faces 013, 123); any triangulated space is allowed.
-/
def stateSumOfSymbols (o : T.Orientation)
    (Wpos Wneg : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) K)
    (μ : I → K) (_hw : ∑ i, μ i ^ 2 ≠ 0) : K :=
  T.stateSum N o Wpos (fun a b c d => (Wneg a b c d)ᵀ) μ

end OrderedTriangulation
