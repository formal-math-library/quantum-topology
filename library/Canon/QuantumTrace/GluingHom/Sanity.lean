/-
Tests for the maps of Chekhov–Fock algebras induced by gluings of triangulated surfaces.
-/
import Canon.QuantumTrace.GluingHom
import Canon.Lemmas.QuantumTrace.GluingHom
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for the maps of Chekhov–Fock algebras induced by gluings

The embedding `Surface.IdealTriangulation.Gluing.chekhovFockHom` is tested on the monomials and
on the generators of the glued edge and of the other edges, where it takes the values that
define the canonical embedding of Bonahon and Wong and is the only algebra map to do so, and on
the powers of the generator of the glued edge; it is injective, its image is the span of the
tensor products of monomials with the same exponent at the two glued edges, and it carries the
balanced subalgebra into the tensor product of the balanced subalgebras.  The map
`Surface.IdealTriangulation.SelfGluing.balancedHom` is tested on the monomials, on the squares
of the generators of the glued edge and of the other edges, for injectivity and for the elements
that its image misses, and it is shown to be the restriction of the embedding of the full
Chekhov–Fock algebras given by its values on the generators.  Then the maps are computed on the
square cut by a diagonal, glued from two triangles, and on the triangle with two sides glued to
each other.
-/

namespace Surface.IdealTriangulation.GluingHomSanity

open Skein

open scoped TensorProduct

universe u v w

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂] [Fintype F] {E₁ E₂ E : Type w}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E} {R : Type*} [CommRing R]

/-! ### Gluing two surfaces -/

/-- The embedding induced by a gluing sends the Weyl ordered monomial with exponent `k` to the
tensor product of the Weyl ordered monomials whose exponents are those of the images of the
edges of the two pieces. -/
theorem chekhovFockHom_monomial (G : Gluing T₁ T₂ T) (w : Rˣ) (k : E → ℤ) :
    G.chekhovFockHom w (ChekhovFock.monomial (R := R) w T.side k) =
      ChekhovFock.monomial w T₁.side (k ∘ G.edgeMap₁) ⊗ₜ[R]
        ChekhovFock.monomial w T₂.side (k ∘ G.edgeMap₂) :=
  G.chekhovFockHom_monomial w k

/-- The generator of the glued edge goes to the tensor product of the generators of the two
glued edges: `Φ Z_e = Z_{e₁} ⊗ Z_{e₂}`. -/
theorem chekhovFockHom_gen_glued [DecidableEq E₁] [DecidableEq E₂] [DecidableEq E]
    (G : Gluing T₁ T₂ T) (w : Rˣ) :
    G.chekhovFockHom w (ChekhovFock.gen w T.side (G.edgeMap₁ G.edge₁) : ChekhovFock R w T.side) =
      (ChekhovFock.gen w T₁.side G.edge₁ : ChekhovFock R w T₁.side) ⊗ₜ[R]
        (ChekhovFock.gen w T₂.side G.edge₂ : ChekhovFock R w T₂.side) :=
  G.chekhovFockHom_gen_glued w

/-- The powers of the generator of the glued edge: `Φ (Z_e ^ n) = Z_{e₁} ^ n ⊗ Z_{e₂} ^ n` for
every integer `n`, with no power of `w`, as the two factors `Z_{e₁} ⊗ 1` and `1 ⊗ Z_{e₂}`
commute. -/
theorem chekhovFockHom_gen_glued_zpow [DecidableEq E₁] [DecidableEq E₂] [DecidableEq E]
    (G : Gluing T₁ T₂ T) (w : Rˣ) (n : ℤ) :
    G.chekhovFockHom w
        ((ChekhovFock.gen w T.side (G.edgeMap₁ G.edge₁) ^ n : (ChekhovFock R w T.side)ˣ) :
          ChekhovFock R w T.side) =
      ((ChekhovFock.gen w T₁.side G.edge₁ ^ n : (ChekhovFock R w T₁.side)ˣ) :
          ChekhovFock R w T₁.side) ⊗ₜ[R]
        ((ChekhovFock.gen w T₂.side G.edge₂ ^ n : (ChekhovFock R w T₂.side)ˣ) :
          ChekhovFock R w T₂.side) := by
  rw [ChekhovFock.coe_gen_zpow_eq_e, ChekhovFock.coe_gen_zpow_eq_e,
    ChekhovFock.coe_gen_zpow_eq_e, ← ChekhovFock.monomial_eq_e, G.chekhovFockHom_monomial,
    G.single_comp_edgeMap₁, G.single_edgeMap₁_edge₁_comp_edgeMap₂, ChekhovFock.monomial_eq_e,
    ChekhovFock.monomial_eq_e]

/-- The generator of an edge coming from the first surface only goes to the generator of that
edge in the first factor: `Φ Z_e = Z_{e'} ⊗ 1`. -/
theorem chekhovFockHom_gen_edgeMap₁ [DecidableEq E₁] [DecidableEq E] (G : Gluing T₁ T₂ T)
    (w : Rˣ) (a : E₁) (ha : a ≠ G.edge₁) :
    G.chekhovFockHom w (ChekhovFock.gen w T.side (G.edgeMap₁ a) : ChekhovFock R w T.side) =
      (ChekhovFock.gen w T₁.side a : ChekhovFock R w T₁.side) ⊗ₜ[R] 1 :=
  G.chekhovFockHom_gen_edgeMap₁ w ha

/-- The generator of an edge coming from the second surface only goes to the generator of that
edge in the second factor: `Φ Z_e = 1 ⊗ Z_{e'}`. -/
theorem chekhovFockHom_gen_edgeMap₂ [DecidableEq E₂] [DecidableEq E] (G : Gluing T₁ T₂ T)
    (w : Rˣ) (b : E₂) (hb : b ≠ G.edge₂) :
    G.chekhovFockHom w (ChekhovFock.gen w T.side (G.edgeMap₂ b) : ChekhovFock R w T.side) =
      1 ⊗ₜ[R] (ChekhovFock.gen w T₂.side b : ChekhovFock R w T₂.side) :=
  G.chekhovFockHom_gen_edgeMap₂ w hb

/-- The values on the generators define the embedding: with finitely many edges, an algebra map
from the Chekhov–Fock algebra of the glued triangulation to the tensor product of the
Chekhov–Fock algebras of the two pieces that takes on every generator `Z_e` the value of the
embedding, given by the three cases above, is the embedding. -/
theorem eq_chekhovFockHom_of_gen [Finite E] [DecidableEq E₁] [DecidableEq E₂] [DecidableEq E]
    (G : Gluing T₁ T₂ T) (w : Rˣ)
    (Φ : ChekhovFock R w T.side →ₐ[R] ChekhovFock R w T₁.side ⊗[R] ChekhovFock R w T₂.side)
    (h : ∀ e, Φ (ChekhovFock.gen w T.side e : ChekhovFock R w T.side) =
      G.chekhovFockHom w (ChekhovFock.gen w T.side e : ChekhovFock R w T.side)) :
    Φ = G.chekhovFockHom w :=
  G.eq_chekhovFockHom w Φ ((h _).trans (G.chekhovFockHom_gen_glued w))
    (fun _ ha => (h _).trans (G.chekhovFockHom_gen_edgeMap₁ w ha))
    (fun _ hb => (h _).trans (G.chekhovFockHom_gen_edgeMap₂ w hb))

/-- The map induced by a gluing is an embedding: it is injective. -/
theorem chekhovFockHom_injective (G : Gluing T₁ T₂ T) (w : Rˣ) :
    Function.Injective (G.chekhovFockHom (R := R) w) :=
  G.chekhovFockHom_injective w

/-- The image of the embedding induced by a gluing, on monomials: over a nontrivial ring, the
tensor product of a monomial of the first piece and a monomial of the second piece lies in the
image exactly when the two monomials have the same exponent at the two glued edges. -/
theorem tmul_mem_range_chekhovFockHom_iff [Nontrivial R] (G : Gluing T₁ T₂ T) (w : Rˣ)
    (a : E₁ → ℤ) (b : E₂ → ℤ) :
    ChekhovFock.monomial (R := R) w T₁.side a ⊗ₜ[R] ChekhovFock.monomial (R := R) w T₂.side b ∈
        Set.range (G.chekhovFockHom (R := R) w) ↔ a G.edge₁ = b G.edge₂ :=
  G.tmul_mem_range_chekhovFockHom_iff w a b

/-- The generator of the glued edge of the first surface, with nothing in the second factor, is
not in the image: over a nontrivial ring the embedding is not onto, and the glued edge cannot
be sent to the first factor alone. -/
theorem gen_tmul_one_notMem_range_chekhovFockHom [Nontrivial R] [DecidableEq E₁]
    (G : Gluing T₁ T₂ T) (w : Rˣ) :
    (ChekhovFock.gen w T₁.side G.edge₁ : ChekhovFock R w T₁.side) ⊗ₜ[R]
        (1 : ChekhovFock R w T₂.side) ∉ Set.range (G.chekhovFockHom (R := R) w) := by
  rw [ChekhovFock.coe_gen, ← ChekhovFock.monomial_zero w T₂.side,
    G.tmul_mem_range_chekhovFockHom_iff, Pi.single_eq_same, Pi.zero_apply]
  exact one_ne_zero

/-- The image of the embedding induced by a gluing: it is spanned by the tensor products of a
monomial of the first piece and a monomial of the second piece that have the same exponent at
the two glued edges. -/
theorem range_chekhovFockHom (G : Gluing T₁ T₂ T) (w : Rˣ) :
    LinearMap.range (G.chekhovFockHom (R := R) w).toLinearMap =
      Submodule.span R {x | ∃ (a : E₁ → ℤ) (b : E₂ → ℤ), a G.edge₁ = b G.edge₂ ∧
        x = ChekhovFock.monomial (R := R) w T₁.side a ⊗ₜ[R]
          ChekhovFock.monomial (R := R) w T₂.side b} := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    have hy : y ∈ Submodule.span R (Set.range (ChekhovFock.monomial (R := R) w T.side)) := by
      rw [ChekhovFock.span_monomial]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k ∘ G.edgeMap₁, k ∘ G.edgeMap₂,
        congrArg k G.edgeMap₁_edge₁, G.chekhovFockHom_monomial w k⟩
    · rw [map_zero]
      exact zero_mem _
    · intro u v _ _ hu hv
      rw [map_add]
      exact add_mem hu hv
    · intro r u _ hu
      rw [map_smul]
      exact Submodule.smul_mem _ r hu
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, hab, rfl⟩
    obtain ⟨k, rfl, rfl⟩ := G.exists_comp_edgeMap_eq hab
    exact ⟨_, G.chekhovFockHom_monomial w k⟩

/-- The embedding induced by a gluing carries the balanced subalgebra of the glued
triangulation into the tensor product of the balanced subalgebras of the two pieces: the image
of a balanced element is the image, under the tensor product of the two inclusions, of an
element of the tensor product of the balanced subalgebras. -/
theorem chekhovFockHom_mem_range_map_val (G : Gluing T₁ T₂ T) (w : Rˣ)
    (x : ChekhovFock.balanced (R := R) w T.side) :
    ∃ y : ChekhovFock.balanced (R := R) w T₁.side ⊗[R] ChekhovFock.balanced (R := R) w T₂.side,
      Algebra.TensorProduct.map (ChekhovFock.balanced (R := R) w T₁.side).val
          (ChekhovFock.balanced (R := R) w T₂.side).val y =
        G.chekhovFockHom w (x : ChekhovFock R w T.side) :=
  G.chekhovFockHom_mem_range_map_val w x.2

omit [Fintype F₁] [Fintype F₂] [Fintype F] in
/-- A monomial of the glued triangulation is balanced exactly when the two monomials of its
image are balanced: a weight on the edges is balanced when its pull-backs to the two pieces
are. -/
theorem mem_balancedExponents_iff (G : Gluing T₁ T₂ T) (k : E → ℤ) :
    k ∈ balancedExponents T.side ↔
      k ∘ G.edgeMap₁ ∈ balancedExponents T₁.side ∧ k ∘ G.edgeMap₂ ∈ balancedExponents T₂.side :=
  G.mem_balancedExponents_iff

/-! ### Gluing a surface to itself -/

/-- The map induced by a self-gluing sends the Weyl ordered monomial with balanced exponent `k`
to the Weyl ordered monomial whose exponents are those of the images of the edges. -/
theorem selfGluing_balancedHom_monomial (G : SelfGluing T₁ T) (w : Rˣ) (k : E → ℤ)
    (hk : k ∈ balancedExponents T.side) :
    G.balancedHom w ⟨ChekhovFock.monomial w T.side k,
        ChekhovFock.monomial_mem_balanced w T.side hk⟩ =
      (⟨ChekhovFock.monomial w T₁.side (k ∘ G.edgeMap),
          ChekhovFock.monomial_mem_balanced w T₁.side (G.comp_edgeMap_mem hk)⟩ :
        ChekhovFock.balanced (R := R) w T₁.side) :=
  G.balancedHom_monomial w hk

/-- The square of the generator of an edge that is not glued goes to the square of the generator
of the edge it comes from. -/
theorem selfGluing_balancedHom_gen_sq [DecidableEq E₁] [DecidableEq E] (G : SelfGluing T₁ T)
    (w : Rˣ) (a : E₁) (ha₁ : a ≠ G.edge₁) (ha₂ : a ≠ G.edge₂) :
    G.balancedHom w ⟨(ChekhovFock.gen w T.side (G.edgeMap a) : ChekhovFock R w T.side) ^ 2,
        ChekhovFock.gen_sq_mem_balanced w T.side _⟩ =
      (⟨(ChekhovFock.gen w T₁.side a : ChekhovFock R w T₁.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced w T₁.side _⟩ :
        ChekhovFock.balanced (R := R) w T₁.side) :=
  G.balancedHom_gen_sq w ha₁ ha₂

/-- The square of the generator of the glued edge goes to the Weyl ordered product of the
squares of the generators of the two glued edges: with `X = Z ^ 2`, `q = w ^ 4` and `σ` the
value of the edge form on the two glued edges, `X_e ↦ q ^ (-σ) • (X_{e₁} * X_{e₂})`. -/
theorem selfGluing_coe_balancedHom_gen_sq_glued [DecidableEq E₁] [DecidableEq E]
    (G : SelfGluing T₁ T) (w : Rˣ) :
    (G.balancedHom w ⟨(ChekhovFock.gen w T.side (G.edgeMap G.edge₁) :
          ChekhovFock R w T.side) ^ 2, ChekhovFock.gen_sq_mem_balanced w T.side _⟩ :
        ChekhovFock R w T₁.side) =
      ((w ^ (-(4 * edgeForm T₁.side (Pi.single G.edge₁ 1) (Pi.single G.edge₂ 1))) : Rˣ) : R) •
        ((ChekhovFock.gen w T₁.side G.edge₁ : ChekhovFock R w T₁.side) ^ 2 *
          (ChekhovFock.gen w T₁.side G.edge₂ : ChekhovFock R w T₁.side) ^ 2) :=
  G.coe_balancedHom_gen_sq_glued w

/-- The map induced by a self-gluing is an embedding: the balanced algebra of the glued
triangulation is contained in the balanced algebra of the original one. -/
theorem selfGluing_balancedHom_injective (G : SelfGluing T₁ T) (w : Rˣ) :
    Function.Injective (G.balancedHom (R := R) w) :=
  G.balancedHom_injective w

/-- Over a nontrivial ring, a balanced monomial whose exponents at the two glued edges differ
is not in the image of the map induced by a self-gluing. -/
theorem selfGluing_monomial_notMem_range_balancedHom [Nontrivial R] (G : SelfGluing T₁ T)
    (w : Rˣ) (a : E₁ → ℤ) (ha : a ∈ balancedExponents T₁.side)
    (hab : a G.edge₁ ≠ a G.edge₂) :
    (⟨ChekhovFock.monomial w T₁.side a, ChekhovFock.monomial_mem_balanced w T₁.side ha⟩ :
        ChekhovFock.balanced (R := R) w T₁.side) ∉ Set.range (G.balancedHom (R := R) w) :=
  G.monomial_notMem_range_balancedHom w ha hab

/-- The image of the map induced by a self-gluing, on monomials: over a nontrivial ring, a
balanced monomial lies in the image exactly when it has the same exponent at the two glued
edges. -/
theorem selfGluing_monomial_mem_range_balancedHom_iff [Nontrivial R] (G : SelfGluing T₁ T)
    (w : Rˣ) (a : E₁ → ℤ) (ha : a ∈ balancedExponents T₁.side) :
    (⟨ChekhovFock.monomial w T₁.side a, ChekhovFock.monomial_mem_balanced w T₁.side ha⟩ :
        ChekhovFock.balanced (R := R) w T₁.side) ∈ Set.range (G.balancedHom (R := R) w) ↔
      a G.edge₁ = a G.edge₂ :=
  ⟨fun h => by_contra fun hab => G.monomial_notMem_range_balancedHom w ha hab h,
    G.monomial_mem_range_balancedHom w ha⟩

/-- The square of the generator of one of the two glued edges is not in the image: over a
nontrivial ring the embedding induced by a self-gluing is not onto. -/
theorem selfGluing_gen_sq_notMem_range_balancedHom [Nontrivial R] [DecidableEq E₁]
    (G : SelfGluing T₁ T) (w : Rˣ) :
    (⟨(ChekhovFock.gen w T₁.side G.edge₁ : ChekhovFock R w T₁.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced w T₁.side _⟩ :
        ChekhovFock.balanced (R := R) w T₁.side) ∉ Set.range (G.balancedHom (R := R) w) := by
  rw [gen_sq_eq_monomial_subtype]
  refine G.monomial_notMem_range_balancedHom w
    (single_two_mem_balancedExponents T₁.side G.edge₁) ?_
  rw [Pi.single_eq_same, Pi.single_eq_of_ne G.edge_ne.symm]
  exact two_ne_zero

/-- The map of balanced algebras induced by a self-gluing comes from an embedding of the full
Chekhov–Fock algebras: with finitely many edges there is exactly one algebra map `Φ` from the
Chekhov–Fock algebra of the glued triangulation to the Chekhov–Fock algebra of the original one
that sends the generator of the glued edge to the Weyl ordered product
`w ^ (-σ) • (Z_{e₁} * Z_{e₂})` of the generators of the two glued edges, `σ` being the value of
the edge form on the two edges, and the generator of any other edge to the generator of the edge
it comes from, which is injective and takes on every balanced element the value of the map of
balanced algebras. -/
theorem selfGluing_existsUnique_algHom_gen [Finite E] [DecidableEq E₁] [DecidableEq E]
    (G : SelfGluing T₁ T) (w : Rˣ) :
    ∃! Φ : ChekhovFock R w T.side →ₐ[R] ChekhovFock R w T₁.side,
      (Φ (ChekhovFock.gen w T.side (G.edgeMap G.edge₁) : ChekhovFock R w T.side) =
        ((w ^ (-edgeForm T₁.side (Pi.single G.edge₁ 1) (Pi.single G.edge₂ 1)) : Rˣ) : R) •
          ((ChekhovFock.gen w T₁.side G.edge₁ : ChekhovFock R w T₁.side) *
            (ChekhovFock.gen w T₁.side G.edge₂ : ChekhovFock R w T₁.side)) ∧
      ∀ a, a ≠ G.edge₁ → a ≠ G.edge₂ →
        Φ (ChekhovFock.gen w T.side (G.edgeMap a) : ChekhovFock R w T.side) =
          (ChekhovFock.gen w T₁.side a : ChekhovFock R w T₁.side)) ∧
      Function.Injective Φ ∧
      ∀ x : ChekhovFock.balanced (R := R) w T.side,
        (G.balancedHom w x : ChekhovFock R w T₁.side) = Φ (x : ChekhovFock R w T.side) :=
  ⟨G.chekhovFockHom w,
    ⟨⟨G.chekhovFockHom_gen_glued w, fun _ ha₁ ha₂ => G.chekhovFockHom_gen w ha₁ ha₂⟩,
      G.chekhovFockHom_injective w, G.coe_balancedHom w⟩,
    fun Φ hΦ => G.eq_chekhovFockHom w Φ hΦ.1.1 hΦ.1.2⟩

/-- The map of balanced algebras induced by a self-gluing is the restriction of the embedding of
the full Chekhov–Fock algebras: an algebra map `Φ` that sends the generator of the glued edge to
the Weyl ordered product of the generators of the two glued edges, and the generator of any
other edge to the generator of the edge it comes from, takes on every balanced element the value
of the map of balanced algebras. -/
theorem selfGluing_coe_balancedHom [Finite E] [DecidableEq E₁] [DecidableEq E]
    (G : SelfGluing T₁ T) (w : Rˣ) (Φ : ChekhovFock R w T.side →ₐ[R] ChekhovFock R w T₁.side)
    (h₀ : Φ (ChekhovFock.gen w T.side (G.edgeMap G.edge₁) : ChekhovFock R w T.side) =
      ((w ^ (-edgeForm T₁.side (Pi.single G.edge₁ 1) (Pi.single G.edge₂ 1)) : Rˣ) : R) •
        ((ChekhovFock.gen w T₁.side G.edge₁ : ChekhovFock R w T₁.side) *
          (ChekhovFock.gen w T₁.side G.edge₂ : ChekhovFock R w T₁.side)))
    (h₁ : ∀ a, a ≠ G.edge₁ → a ≠ G.edge₂ →
      Φ (ChekhovFock.gen w T.side (G.edgeMap a) : ChekhovFock R w T.side) =
        (ChekhovFock.gen w T₁.side a : ChekhovFock R w T₁.side))
    (x : ChekhovFock.balanced (R := R) w T.side) :
    (G.balancedHom w x : ChekhovFock R w T₁.side) = Φ (x : ChekhovFock R w T.side) := by
  rw [G.eq_chekhovFockHom w Φ h₀ h₁]
  exact G.coe_balancedHom w x

/-! ### Examples -/

/-- The labelling of a single triangle: the side `k` lies on the edge `k`. -/
def triangleSide : Fin 1 → Fin 3 → Fin 3 := fun _ k => k

/-- The ideal triangle, triangulated by itself. -/
def triangle : IdealTriangulation (IdealRealization triangleSide) (Fin 1) (Fin 3) :=
  ofSide triangleSide (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of the square cut by a diagonal: the diagonal is the edge `0`, one triangle
has the sides `0, 1, 2` and the other one the sides `0, 3, 4`. -/
def squareSide : Fin 2 → Fin 3 → Fin 5 := ![![0, 1, 2], ![0, 3, 4]]

/-- The ideal square, triangulated by a diagonal. -/
def square : IdealTriangulation (IdealRealization squareSide) (Fin 2) (Fin 5) :=
  ofSide squareSide (by decide) (by unfold SideLeTwo; decide)

/-- The square cut by a diagonal is two triangles glued along a side of each. -/
def squareGluing : Gluing triangle triangle square where
  edge₁ := 0
  edge₂ := 0
  faceMap₁ := fun _ => 0
  faceMap₂ := fun _ => 1
  edgeMap₁ := ![0, 1, 2]
  edgeMap₂ := ![0, 3, 4]
  map₁ := IdealRealization.map (fun _ => 0) (by decide) ![0, 1, 2] (by decide)
  map₂ := IdealRealization.map (fun _ => 1) (by decide) ![0, 3, 4] (by decide)
  isBoundaryEdge₁ := by unfold IsBoundaryEdge ExistsUnique; decide
  isBoundaryEdge₂ := by unfold IsBoundaryEdge ExistsUnique; decide
  faceMap_bijective := by decide
  side_faceMap₁ := by decide
  side_faceMap₂ := by decide
  edgeMap₁_injective := by decide
  edgeMap₂_injective := by decide
  edgeMap_eq_iff := by decide
  map₁_faceMap := fun _ _ => rfl
  map₂_faceMap := fun _ _ => rfl

/-- In the square cut by its diagonal `0`, the Weyl ordered monomial `[Z₁ Z₀ Z₃]`, which belongs
to an arc entering through the side `1`, crossing the diagonal and leaving through the side `3`,
goes to `[Z₁ Z₀] ⊗ [Z₀ Z₁]`: the tensor product of the monomials of the two pieces of the arc,
the side `3` of the square being the side `1` of the second triangle. -/
theorem square_chekhovFockHom_arc (w : Rˣ) :
    squareGluing.chekhovFockHom w (ChekhovFock.monomial (R := R) w square.side ![1, 1, 0, 1, 0]) =
      ChekhovFock.monomial w triangle.side ![1, 1, 0] ⊗ₜ[R]
        ChekhovFock.monomial w triangle.side ![1, 1, 0] := by
  rw [squareGluing.chekhovFockHom_monomial w]
  have e₁ : (![1, 1, 0, 1, 0] : Fin 5 → ℤ) ∘ squareGluing.edgeMap₁ = ![1, 1, 0] := by
    funext i; fin_cases i <;> rfl
  have e₂ : (![1, 1, 0, 1, 0] : Fin 5 → ℤ) ∘ squareGluing.edgeMap₂ = ![1, 1, 0] := by
    funext i; fin_cases i <;> rfl
  rw [e₁, e₂]

/-- Over the complex numbers, as in the source: in the square cut by its diagonal `0`, the
generator of the diagonal goes to the tensor product of the generators of the sides `0` of the
two triangles, the generator of the side `1` goes to the first factor and that of the side `3`
to the second factor, where it is the generator of the side `1` of the second triangle. -/
theorem square_chekhovFockHom_complex (ω : ℂˣ) :
    squareGluing.chekhovFockHom ω
        (ChekhovFock.gen ω square.side 0 : ChekhovFock ℂ ω square.side) =
        (ChekhovFock.gen ω triangle.side 0 : ChekhovFock ℂ ω triangle.side) ⊗ₜ[ℂ]
          (ChekhovFock.gen ω triangle.side 0 : ChekhovFock ℂ ω triangle.side) ∧
      squareGluing.chekhovFockHom ω
        (ChekhovFock.gen ω square.side 1 : ChekhovFock ℂ ω square.side) =
        (ChekhovFock.gen ω triangle.side 1 : ChekhovFock ℂ ω triangle.side) ⊗ₜ[ℂ] 1 ∧
      squareGluing.chekhovFockHom ω
        (ChekhovFock.gen ω square.side 3 : ChekhovFock ℂ ω square.side) =
        1 ⊗ₜ[ℂ] (ChekhovFock.gen ω triangle.side 1 : ChekhovFock ℂ ω triangle.side) :=
  ⟨squareGluing.chekhovFockHom_gen_glued ω,
    squareGluing.chekhovFockHom_gen_edgeMap₁ ω (a := 1) (by decide),
    squareGluing.chekhovFockHom_gen_edgeMap₂ ω (b := 1) (by decide)⟩

/-- The labelling of a triangle with its sides `0` and `1` glued to each other. -/
def monogonSide : Fin 1 → Fin 3 → Fin 2 := fun _ => ![0, 0, 1]

/-- The ideal triangle with two sides glued to each other: a disc with one puncture inside and
one puncture on its boundary. -/
def monogon : IdealTriangulation (IdealRealization monogonSide) (Fin 1) (Fin 2) :=
  ofSide monogonSide (by decide) (by unfold SideLeTwo; decide)

/-- The triangle with two sides glued to each other is a self-gluing of the triangle. -/
def monogonSelfGluing : SelfGluing triangle monogon where
  edge₁ := 0
  edge₂ := 1
  faceMap := id
  edgeMap := ![0, 0, 1]
  map := IdealRealization.map id (by decide) ![0, 0, 1] (by decide)
  edge_ne := by decide
  isBoundaryEdge₁ := by unfold IsBoundaryEdge ExistsUnique; decide
  isBoundaryEdge₂ := by unfold IsBoundaryEdge ExistsUnique; decide
  faceMap_bijective := by decide
  side_faceMap := by decide
  edgeMap_eq_iff := by decide
  map_faceMap := fun _ _ => rfl

/-- In the triangle with its sides `0` and `1` glued, the generator of the glued edge is
balanced: the edge is two sides of the triangle. -/
theorem monogon_gen_mem_balanced (w : Rˣ) :
    (ChekhovFock.gen w monogon.side 0 : ChekhovFock R w monogon.side) ∈
      ChekhovFock.balanced w monogon.side := by
  rw [ChekhovFock.coe_gen]
  exact ChekhovFock.monomial_mem_balanced w monogon.side (by decide : ∀ f : Fin 1, Even _)

/-- In the triangle with its sides `0` and `1` glued, the generator of the glued edge goes to
the Weyl ordered product of the generators of the two glued sides:
`Z_e ↦ w⁻¹ • (Z₁ * Z₀) = w • (Z₀ * Z₁)`, the side `1` being the one that comes first
counterclockwise at the common vertex of the two sides. -/
theorem monogon_balancedHom_gen (w : Rˣ) :
    (monogonSelfGluing.balancedHom w ⟨_, monogon_gen_mem_balanced w⟩ :
          ChekhovFock R w triangle.side) =
        ((w⁻¹ : Rˣ) : R) • ((ChekhovFock.gen w triangle.side 1 : ChekhovFock R w triangle.side) *
          ChekhovFock.gen w triangle.side 0) ∧
      (monogonSelfGluing.balancedHom w ⟨_, monogon_gen_mem_balanced w⟩ :
          ChekhovFock R w triangle.side) =
        ((w : Rˣ) : R) • ((ChekhovFock.gen w triangle.side 0 : ChekhovFock R w triangle.side) *
          ChekhovFock.gen w triangle.side 1) := by
  have hk : (Pi.single 0 1 : Fin 2 → ℤ) ∈ balancedExponents monogon.side :=
    (by decide : ∀ f : Fin 1, Even _)
  have hval : (monogonSelfGluing.balancedHom w ⟨_, monogon_gen_mem_balanced w⟩ :
        ChekhovFock R w triangle.side) =
      ChekhovFock.monomial w triangle.side (Pi.single 0 1 + Pi.single 1 1) := by
    have hgen : (⟨_, monogon_gen_mem_balanced w⟩ :
          ChekhovFock.balanced (R := R) w monogon.side) =
        ⟨ChekhovFock.monomial w monogon.side (Pi.single 0 1),
          ChekhovFock.monomial_mem_balanced w monogon.side hk⟩ :=
      Subtype.ext (ChekhovFock.coe_gen w monogon.side 0)
    have e : (Pi.single 0 1 : Fin 2 → ℤ) ∘ monogonSelfGluing.edgeMap =
        Pi.single 0 1 + Pi.single 1 1 := by
      funext i; fin_cases i <;> rfl
    rw [hgen, monogonSelfGluing.balancedHom_monomial (R := R) w hk, ← e]
  have hσ : edgeForm triangle.side (Pi.single 0 1) (Pi.single 1 1) = -1 := by
    rw [edgeForm_apply]
    decide
  have hσ' : edgeForm triangle.side (Pi.single 1 1) (Pi.single 0 1) = 1 := by
    rw [edgeForm_apply]
    decide
  constructor
  · rw [hval, add_comm, ChekhovFock.monomial_single_add_single, hσ']
    simp
  · rw [hval, ChekhovFock.monomial_single_add_single, hσ]
    simp

end Surface.IdealTriangulation.GluingHomSanity
