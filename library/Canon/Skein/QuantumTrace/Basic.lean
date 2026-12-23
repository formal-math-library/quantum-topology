import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Canon.Skein.QuantumTrace.ChekhovFock
import Canon.Skein.Stated.Reduced
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section

open Set unitInterval CategoryTheory
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {𝓝' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']
  {X : Type} [TopologicalSpace X] (R : Type*) [CommRing R]

/-- A double cover of the space `X` branched over `B` and cut along `Γ`, with the exchange of
its two points over each point as data: a closed surjection, a covering off `B`, whose fibres are
the orbits of an involution `inv` which fixes exactly the points over `B`, together with a locally
constant label of the points off `Γ` which `inv` changes and which takes both values arbitrarily
near every point over `Γ`.  Here `Γ` and `B` are any two sets; for the dual graph of an ideal
triangulation and its vertices the projection is a double branched cover of the triangulated
surface in the sense of `Surface.IdealTriangulation.IsDoubleBranchedCover`. -/
structure CutBranchedCover (Γ B : Set X) where
  /-- The total space `Σ̂`. -/ Cover : Type
  [topologicalSpace : TopologicalSpace Cover]
  /-- The projection `π`. -/ proj : C(Cover, X)
  /-- The covering involution `σ`. -/ inv : Cover ≃ₜ Cover
  proj_inv : ∀ y, proj (inv y) = proj y
  inv_inv : ∀ y, inv (inv y) = y
  surjective : Function.Surjective proj
  fiber : ∀ y y', proj y = proj y' → y' = y ∨ y' = inv y
  inv_eq_iff : ∀ y, inv y = y ↔ proj y ∈ B
  isCoveringMapOn : IsCoveringMapOn proj Bᶜ
  /-- Closedness fixes the topology of the cover at the points over `B`. -/
  isClosedMap : IsClosedMap proj
  /-- The sheet of a point off `π⁻¹(Γ)`. -/ sheet : proj ⁻¹' Γᶜ → ZMod 2
  isLocallyConstant : IsLocallyConstant sheet
  sheet_inv : ∀ y : proj ⁻¹' Γᶜ,
    sheet ⟨inv y.1, show proj (inv y.1) ∈ Γᶜ by rw [proj_inv]; exact y.2⟩ = sheet y + 1
  mem_closure : ∀ y, proj y ∈ Γ → ∀ i, y ∈ closure (Subtype.val '' (sheet ⁻¹' {i}))

instance {Γ B : Set X} (c : CutBranchedCover Γ B) : TopologicalSpace c.Cover := c.topologicalSpace

namespace ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))

/-- `c₁` crosses `c₂` at `(s, t)` with sign `e`: in a product chart `(x, y, z) ↦ (ψ(x, y), z)` of
`o` about the interior point `c₁ s = c₂ t = ψ(0, 0)`, near `s` the path `c₁` runs along `y = 0` in
the direction `+x`, and near `t` the path `c₂` along `x = 0` in the direction `e · y`.
See more: korinman-stated-skein-survey, Definition 3.8.
Catalogue: qt-def-relative-intersection-form. -/
def IsSignedCrossing (_S : ArcMarkedSurface 𝓝 F) (c₁ c₂ : C(I, F)) (s t : I) (e : ℤˣ) : Prop :=
  c₁ s ∉ 𝓝.boundary F ∧ ∃ T : C(SkeinCube, F × Icc (-1 : ℝ) 1),
    Topology.IsEmbedding T ∧ T.comp SkeinCube.halfBall ∈ SkeinCube.orientedCharts o ∧
    (∀ p q : SkeinCube,
      ((T p).2 : ℝ) = p.1.2.2 ∧ (p.1.1 = q.1.1 → p.1.2.1 = q.1.2.1 → (T p).1 = (T q).1)) ∧
    ∃ u v : I → ℝ, u s = 0 ∧ v t = 0 ∧ ∃ U ∈ nhds s, ∃ V ∈ nhds t, StrictMonoOn u U ∧
      StrictMonoOn v V ∧ (∀ s' ∈ U, ∃ p : SkeinCube, p.1.1 = u s' ∧ p.1.2.1 = 0 ∧ (T p).1 = c₁ s') ∧
      ∀ t' ∈ V, ∃ p : SkeinCube, p.1.1 = 0 ∧ p.1.2.1 = ((e : ℤ) : ℝ) * v t' ∧ (T p).1 = c₂ t'

open Classical in
/-- The sign `ε(v) = ±1` of a crossing `v = c₁ s = c₂ t` in `Σ̊` (`0` if `v` is not a crossing).
See more: korinman-stated-skein-survey, Definition 3.8.
Catalogue: qt-def-relative-intersection-form. -/
def crossingSign (c₁ c₂ : C(I, F)) (s t : I) : ℤ :=
  if S.IsSignedCrossing o c₁ c₂ s t 1 then 1 else if S.IsSignedCrossing o c₁ c₂ s t (-1) then -1
    else 0

/-- `ε(v₁, v₂)` for ends `v₁ = c₁(i)`, `v₂ = c₂(j)` at positions `x₁, x₂` of a positively
parametrised boundary arc: `δ_i δ_j sign(x₁ - x₂)` (`δ = 1` at a start, `-1` at an end), the sign
of the crossing made by sliding `v₁` along the arc past `v₂`.
See more: korinman-stated-skein-survey, Definition 3.8.
Catalogue: qt-def-relative-intersection-form. -/
def boundaryPairSign (i j : Bool) (x₁ x₂ : I) : ℤ :=
  (if i = j then 1 else -1) * if x₂ < x₁ then 1 else if x₁ < x₂ then -1 else 0

/-- `(c₁, c₂) = Σ_{v ∈ c₁ ∩ c₂ ⊂ Σ̊} ε(v) + ½ Σ_a Σ_{(v₁, v₂) ∈ S(a)} ε(v₁, v₂)` for relative cycles
(loops, or paths with ends on `A`) in transverse position, edges parametrised positively. Each
point `v` is counted once: parameters run over `[0, 1)`, so a loop's basepoint counts at `s = 0`
only.
See more: korinman-stated-skein-survey, Definition 3.8.
Catalogue: qt-def-relative-intersection-form. -/
def relativeIntersection (_hS : S.IsPositive o) (c₁ c₂ : C(I, F)) : ℚ :=
  (∑ᶠ (p : I × I) (_ : p.1 < 1 ∧ p.2 < 1 ∧ c₁ p.1 = c₂ p.2),
      (S.crossingSign o c₁ c₂ p.1 p.2 : ℚ)) + 1 / 2 *
    ∑ a, ∑ i : Bool, ∑ j : Bool, ∑ᶠ (x : I × I) (_ : S.edge a x.1 = c₁ (cond i 1 0) ∧
      S.edge a x.2 = c₂ (cond j 1 0)), (boundaryPairSign i j x.1 x.2 : ℚ)

end ArcMarkedSurface

namespace CutBranchedCover

variable {Γ B : Set X} (c : CutBranchedCover Γ B) (A : Set X)

/-- The pair `(Σ̂ \ B̂, Â)`, `B̂ = π⁻¹(B)`, `Â = π⁻¹(A)`, as the inclusion `Â ↪ Σ̂ \ B̂`.
See more: korinman-stated-skein-survey, §3.2, prose, unnumbered.
Catalogue: qt-def-anti-invariant-relative-homology-of-the-double-branched-cove. -/
def puncturedPair : Arrow TopCat.{0} :=
  Arrow.mk (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
    TopCat.of {y : c.proj ⁻¹' Bᶜ | c.proj y.1 ∈ A} ⟶ TopCat.of (c.proj ⁻¹' Bᶜ))

/-- The covering involution `σ` as an endomorphism of the pair `(Σ̂ \ B̂, Â)`.
See more: korinman-stated-skein-survey, §3.2, prose, unnumbered.
Catalogue: qt-def-anti-invariant-relative-homology-of-the-double-branched-cove. -/
def involutionPair : c.puncturedPair A ⟶ c.puncturedPair A :=
  Arrow.homMk (TopCat.ofHom ⟨fun y => ⟨⟨c.inv y.1.1, show c.proj (c.inv y.1.1) ∈ Bᶜ by
      rw [c.proj_inv]; exact y.1.2⟩, show c.proj (c.inv y.1.1) ∈ A by rw [c.proj_inv]; exact y.2⟩,
      ((c.inv.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
        _).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun y => ⟨c.inv y.1, show c.proj (c.inv y.1) ∈ Bᶜ by
      rw [c.proj_inv]; exact y.2⟩, (c.inv.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

/-- `H₁^σ(Σ̂ \ B̂, Â; ℤ)`: the classes `[α]` with `σ_*[α] = -[α]`, the `-1`-eigenspace of `σ_*` on
the relative singular homology `H₁(Σ̂ \ B̂, Â; ℤ)` (`TopCat.relativeSingularHomologyFunctor ℤ 1`).
See more: korinman-stated-skein-survey, §3.2, prose, unnumbered.
Catalogue: qt-def-anti-invariant-relative-homology-of-the-double-branched-cove. -/
def antiInvariantH₁ :
    Submodule ℤ ((TopCat.relativeSingularHomologyFunctor ℤ 1).obj (c.puncturedPair A)) :=
  Module.End.eigenspace
    ((TopCat.relativeSingularHomologyFunctor ℤ 1).map (c.involutionPair A)).hom (-1)

end CutBranchedCover

namespace CombinatorialTriangulation

/-- The disjoint union `⊔_{f ∈ Φ} T_f` of triangles, edges `(f, i)`, `i ∈ ℤ/3`; `Φ = Unit` is `T`.
See more: korinman-stated-skein-survey, §3.3, prose, unnumbered.
Catalogue: qt-def-balanced-maps-k-i-of-the-triangle. -/
def disjointTriangles (Φ : Type) [Fintype Φ] [DecidableEq Φ] : CombinatorialTriangulation where
  Edge := Φ × Fin 3
  Face := Φ
  side f i := (f, i)
  card_side e := by
    rw [(Nat.card_eq_one_iff_exists (α := {p : Φ × Fin 3 // (p.1, p.2) = e})).2
      ⟨⟨e, rfl⟩, fun x => Subtype.ext x.2⟩]
    simp only [List.mem_cons, OfNat.one_ne_ofNat, List.not_mem_nil, or_self, or_false]

/-- The balanced map `k_i` of the face `f`: `0` on `e_i`, `1` on `e_{i+1}` and `e_{i+2}`, `0` off
`f` (Korinman's `e_i` is our edge `(f, i)`); for `Φ = Unit`, the `k_i` of the triangle `T`.
See more: korinman-stated-skein-survey, §3.3, prose, unnumbered.
Catalogue: qt-def-balanced-maps-k-i-of-the-triangle. -/
def cornerBalanced {Φ : Type} [Fintype Φ] [DecidableEq Φ] (f : Φ) (i : Fin 3) :
    (disjointTriangles Φ).balancedMaps :=
  ⟨fun p => if p.1 = f ∧ p.2 ≠ i then 1 else 0, fun (g : Φ) => by
    have key : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
        Even ((if g = f ∧ a ≠ i then (1 : ℤ) else 0) + (if g = f ∧ b ≠ i then 1 else 0) +
          if g = f ∧ c ≠ i then 1 else 0) := by
      by_cases h : g = f
      · simp only [h, true_and]
        revert i
        decide
      · intro a b c _ _ _
        simp only [h, false_and, if_false]
        exact ⟨0, rfl⟩
    exact key _ _ _ (by simp [disjointTriangles]) (by simp [disjointTriangles])
      (by simp [disjointTriangles])⟩

variable (Δ Δ' : CombinatorialTriangulation)

/-- `e` is a boundary edge: a side of exactly one face.
See more: korinman-stated-skein-survey, §3.4, unnumbered.
Catalogue: qt-def-the-lattice-k-and-the-embedding-k-k. -/
def IsBoundaryEdge (e : Δ.Edge) : Prop :=
  Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 1

/-- `K_Δ ⊂ ℤ^{E(Δ) ⊔ A}`: `k` balanced on `E(Δ)` and `k(b_a)` even for every boundary arc `a`.
See more: korinman-stated-skein-survey, §3.4, unnumbered.
Catalogue: qt-def-the-lattice-k-and-the-embedding-k-k. -/
def boundaryLattice : Submodule ℤ (Δ.Edge ⊕ {a // Δ.IsBoundaryEdge a} → ℤ) :=
  Δ.balancedMaps.comap (LinearMap.funLeft ℤ ℤ Sum.inl) ⊓
    ⨅ a, Submodule.comap (LinearMap.proj (Sum.inr a)) (Ideal.span {(2 : ℤ)})

/-- `Δ'` is `Δ*`: a triangle `T_a` with sides `a, a', a''` glued to each boundary edge `a` along
`a`; `E(Δ*) = E(Δ) ⊔ {a' = (a, 0), a'' = (a, 1)}`, `F(Δ*) = F(Δ) ⊔ {T_a}`.
See more: korinman-stated-skein-survey, §3.4, unnumbered.
Catalogue: qt-def-the-lattice-k-and-the-embedding-k-k. -/
structure BoundaryCompletion where
  /-- The edges of `Δ*`. -/ edgeEquiv : Δ.Edge ⊕ {a // Δ.IsBoundaryEdge a} × Fin 2 ≃ Δ'.Edge
  /-- The faces of `Δ*`. -/ faceEquiv : Δ.Face ⊕ {a // Δ.IsBoundaryEdge a} ≃ Δ'.Face
  side_inl : ∀ T i, Δ'.side (faceEquiv (.inl T)) i = edgeEquiv (.inl (Δ.side T i))
  side_inr : ∀ a, Δ'.side (faceEquiv (.inr a)) =
    ![edgeEquiv (.inl a), edgeEquiv (.inr (a, 0)), edgeEquiv (.inr (a, 1))]

variable {Δ Δ'}

open Classical in
/-- `k ↦ k'`: `k'(e) = k(e)` on interior edges, `k'(a) = k(a) + k(b_a)`, `k'(a') = -k(a)`,
`k'(a'') = 0`.
See more: korinman-stated-skein-survey, §3.4, unnumbered.
Catalogue: qt-def-the-lattice-k-and-the-embedding-k-k. -/
def BoundaryCompletion.extend (c : Δ.BoundaryCompletion Δ') :
    (Δ.Edge ⊕ {a // Δ.IsBoundaryEdge a} → ℤ) →ₗ[ℤ] Δ'.Edge → ℤ :=
  LinearMap.pi fun e' => Sum.elim (fun e => LinearMap.proj (.inl e) +
      if h : Δ.IsBoundaryEdge e then LinearMap.proj (.inr ⟨e, h⟩) else 0)
    (fun p => if p.2 = 0 then -LinearMap.proj (.inl p.1.1) else 0) (c.edgeEquiv.symm e')

/-- The embedding `i : K_Δ ↪ K_{Δ*}`, `k ↦ k'`: `k'` is balanced on the old faces (it differs from
`k` by the even `k(b_a)`) and on each new face `T_a` (its sum there is `k(b_a)`).
See more: korinman-stated-skein-survey, §3.4, unnumbered.
Catalogue: qt-def-the-lattice-k-and-the-embedding-k-k. -/
def BoundaryCompletion.embed (c : Δ.BoundaryCompletion Δ') :
    Δ.boundaryLattice →ₗ[ℤ] Δ'.balancedMaps :=
  (c.extend ∘ₗ Δ.boundaryLattice.subtype).codRestrict Δ'.balancedMaps fun k => by
    obtain ⟨hf, ha⟩ := Submodule.mem_inf.1 k.2
    have hb : ∀ a, Even (k.1 (.inr a)) := fun a => by
      have h := (Submodule.mem_iInf _).1 ha a
      rw [Submodule.mem_comap, Ideal.mem_span_singleton, LinearMap.proj_apply] at h
      exact even_iff_two_dvd.2 h
    have hi : ∀ e, (c.extend k.1 (c.edgeEquiv (.inl e)) - k.1 (.inl e)) % 2 = 0 := fun e => by
      by_cases h : Δ.IsBoundaryEdge e
      · have := Int.even_iff.1 (hb ⟨e, h⟩)
        simp only [BoundaryCompletion.extend, Fin.isValue, LinearMap.pi_apply,
          Equiv.symm_apply_apply, Sum.elim_inl, h, ↓reduceDIte, LinearMap.add_apply,
          LinearMap.coe_proj, Function.eval, add_sub_cancel_left, EuclideanDomain.mod_eq_zero]
        all_goals omega
      · simp only [BoundaryCompletion.extend, Fin.isValue, LinearMap.pi_apply,
          Equiv.symm_apply_apply, Sum.elim_inl, h, ↓reduceDIte, add_zero, LinearMap.coe_proj,
          Function.eval, sub_self, EuclideanDomain.zero_mod]
    intro T'
    obtain ⟨T | a, rfl⟩ := c.faceEquiv.surjective T'
    · have h₀ := hi (Δ.side T 0)
      have h₁ := hi (Δ.side T 1)
      have h₂ := hi (Δ.side T 2)
      have h₃ : Even (k.1 (.inl (Δ.side T 0)) + k.1 (.inl (Δ.side T 1)) +
        k.1 (.inl (Δ.side T 2))) := hf T
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, c.side_inl]
      simp only [Int.even_iff] at h₃ ⊢
      omega
    · have := Int.even_iff.1 (hb a)
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, c.side_inr]
      rw [Int.even_iff]
      simp only [BoundaryCompletion.extend, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
        Matrix.cons_val_zero, LinearMap.pi_apply, Equiv.symm_apply_apply, Sum.elim_inl, a.2,
        ↓reduceDIte, Subtype.coe_eta, LinearMap.add_apply, LinearMap.coe_proj, Function.eval,
        Matrix.cons_val_one, Sum.elim_inr, ↓reduceIte, LinearMap.neg_apply, add_neg_cancel_comm,
        Matrix.cons_val, one_ne_zero, LinearMap.zero_apply, add_zero, EuclideanDomain.mod_eq_zero]
      all_goals omega

/-- The splitting morphism `i^Δ : Z_ω(Σ, Δ) → ⊗_T Z_ω(T)` of the balanced Chekhov–Fock algebra:
the morphism of algebras with `Z^k ↦ Z^{k ∘ side}`, where `k ∘ side` reads a balanced map `k` on
the sides of the faces, so that on each face `T` it is the map `k_T`.

The tensor product over the faces is taken as the balanced Chekhov–Fock algebra of their disjoint
union `disjointTriangles Δ.Face`, in which monomials on different triangles multiply without a
power of `ω`.
Catalogue: qt-con-triangular-embedding-and-comodule-maps-for-the-balanced-chek. -/
def splitTheta (Δ : CombinatorialTriangulation) [DecidableEq Δ.Face] (ω : Rˣ) :
    Δ.BalancedChekhovFock R ω →ₐ[R] (disjointTriangles Δ.Face).BalancedChekhovFock R ω :=
  LinearMap.BilinForm.QuantumTorus.map (AddMonoidHom.mk' (fun k =>
    ⟨fun p => k.1 (Δ.side p.1 p.2), fun T => k.2 T⟩) fun _ _ => rfl) fun k l => congrArg _ <| by
      simp only [weilPetersson, AddMonoidHom.mk'_apply, LinearMap.compl₁₂_apply,
        Submodule.subtype_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.sub_apply,
        LinearMap.coe_proj, Function.eval, LinearMap.mul_apply_apply]
      rfl

end CombinatorialTriangulation
