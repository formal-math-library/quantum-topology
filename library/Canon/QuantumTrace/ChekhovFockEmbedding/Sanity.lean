import Canon.QuantumTrace.ChekhovFockEmbedding
import Canon.QuantumTrace.GluingEmbedding
import Canon.QuantumTrace.GluingHom.Sanity
import Canon.Lemmas.QuantumTrace.GluingHom

/-!
# Tests for the gluing embeddings of Chekhov–Fock algebras

`Surface.IdealTriangulation.Gluing.chekhovFockEmbedding` and
`Surface.IdealTriangulation.SelfGluing.chekhovFockEmbedding` are tested on their values on the
generators and on the Weyl ordered monomials, which are the values that the source prescribes.
Each map is injective, it is the only algebra map with these values on the generators, and it
is not onto: the generator of one glued edge alone is not in the image.  The self-gluing
embedding restricts, on the balanced subalgebras, to the embedding of balanced Chekhov–Fock
algebras.  Two real cases are computed: two triangles glued to a square, and the triangle with
two of its sides glued to each other.
-/

namespace Surface.IdealTriangulation.ChekhovFockEmbeddingSanity

open Skein

open scoped TensorProduct

universe u v w

/-! ### Two surfaces glued along a boundary edge of each -/

section Gluing

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂] [Fintype F] {E₁ E₂ E : Type w}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E}

/-- The gluing embedding is the canonical embedding `Gluing.chekhovFockHom`, which is defined
over every commutative ring, taken over the complex numbers. -/
theorem gluing_chekhovFockEmbedding_eq (G : Gluing T₁ T₂ T) (ω : ℂˣ) :
    G.chekhovFockEmbedding ω = G.chekhovFockHom ω :=
  rfl

/-- The generator of the glued edge goes to the tensor product of the generators of the two
glued edges. -/
theorem gluing_chekhovFockEmbedding_gen_glued [DecidableEq E₁] [DecidableEq E₂] [DecidableEq E]
    (G : Gluing T₁ T₂ T) (ω : ℂˣ) :
    G.chekhovFockEmbedding ω
        (ChekhovFock.gen ω T.side (G.edgeMap₁ G.edge₁) : ChekhovFock ℂ ω T.side) =
      (ChekhovFock.gen ω T₁.side G.edge₁ : ChekhovFock ℂ ω T₁.side) ⊗ₜ[ℂ]
        (ChekhovFock.gen ω T₂.side G.edge₂ : ChekhovFock ℂ ω T₂.side) :=
  G.chekhovFockHom_gen_glued ω

/-- The generator of an edge that comes from an edge of the first surface other than the glued
one goes to the generator of that edge in the first factor. -/
theorem gluing_chekhovFockEmbedding_gen_edgeMap₁ [DecidableEq E₁] [DecidableEq E]
    (G : Gluing T₁ T₂ T) (ω : ℂˣ) {a : E₁} (ha : a ≠ G.edge₁) :
    G.chekhovFockEmbedding ω
        (ChekhovFock.gen ω T.side (G.edgeMap₁ a) : ChekhovFock ℂ ω T.side) =
      (ChekhovFock.gen ω T₁.side a : ChekhovFock ℂ ω T₁.side) ⊗ₜ[ℂ] 1 :=
  G.chekhovFockHom_gen_edgeMap₁ ω ha

/-- The generator of an edge that comes from an edge of the second surface other than the glued
one goes to the generator of that edge in the second factor. -/
theorem gluing_chekhovFockEmbedding_gen_edgeMap₂ [DecidableEq E₂] [DecidableEq E]
    (G : Gluing T₁ T₂ T) (ω : ℂˣ) {b : E₂} (hb : b ≠ G.edge₂) :
    G.chekhovFockEmbedding ω
        (ChekhovFock.gen ω T.side (G.edgeMap₂ b) : ChekhovFock ℂ ω T.side) =
      1 ⊗ₜ[ℂ] (ChekhovFock.gen ω T₂.side b : ChekhovFock ℂ ω T₂.side) :=
  G.chekhovFockHom_gen_edgeMap₂ ω hb

/-- A Weyl ordered monomial goes to the tensor product of the Weyl ordered monomials with the
exponents read on the edges of the two pieces. -/
theorem gluing_chekhovFockEmbedding_monomial (G : Gluing T₁ T₂ T) (ω : ℂˣ) (k : E → ℤ) :
    G.chekhovFockEmbedding ω (ChekhovFock.monomial (R := ℂ) ω T.side k) =
      ChekhovFock.monomial ω T₁.side (k ∘ G.edgeMap₁) ⊗ₜ[ℂ]
        ChekhovFock.monomial ω T₂.side (k ∘ G.edgeMap₂) :=
  G.chekhovFockHom_monomial ω k

/-- The gluing embedding is an embedding: it is injective. -/
theorem gluing_chekhovFockEmbedding_injective (G : Gluing T₁ T₂ T) (ω : ℂˣ) :
    Function.Injective (G.chekhovFockEmbedding ω) :=
  G.chekhovFockHom_injective ω

/-- The values on the generators determine the gluing embedding: with finitely many edges, an
algebra map that sends the generator of the glued edge to the tensor product of the generators
of the two glued edges, and the generators of the other edges to the generators they come from,
in their factors, is the gluing embedding. -/
theorem gluing_eq_chekhovFockEmbedding_of_gen [Finite E] [DecidableEq E₁] [DecidableEq E₂]
    [DecidableEq E] (G : Gluing T₁ T₂ T) (ω : ℂˣ)
    (Φ : ChekhovFock ℂ ω T.side →ₐ[ℂ] ChekhovFock ℂ ω T₁.side ⊗[ℂ] ChekhovFock ℂ ω T₂.side)
    (h₀ : Φ (ChekhovFock.gen ω T.side (G.edgeMap₁ G.edge₁) : ChekhovFock ℂ ω T.side) =
      (ChekhovFock.gen ω T₁.side G.edge₁ : ChekhovFock ℂ ω T₁.side) ⊗ₜ[ℂ]
        (ChekhovFock.gen ω T₂.side G.edge₂ : ChekhovFock ℂ ω T₂.side))
    (h₁ : ∀ a, a ≠ G.edge₁ →
      Φ (ChekhovFock.gen ω T.side (G.edgeMap₁ a) : ChekhovFock ℂ ω T.side) =
        (ChekhovFock.gen ω T₁.side a : ChekhovFock ℂ ω T₁.side) ⊗ₜ[ℂ] 1)
    (h₂ : ∀ b, b ≠ G.edge₂ →
      Φ (ChekhovFock.gen ω T.side (G.edgeMap₂ b) : ChekhovFock ℂ ω T.side) =
        1 ⊗ₜ[ℂ] (ChekhovFock.gen ω T₂.side b : ChekhovFock ℂ ω T₂.side)) :
    Φ = G.chekhovFockEmbedding ω :=
  G.eq_chekhovFockHom ω Φ h₀ h₁ h₂

/-- The image of the gluing embedding on monomials: the tensor product of a monomial of the
first piece and a monomial of the second piece lies in the image exactly when the two monomials
have the same exponent at the two glued edges. -/
theorem gluing_tmul_mem_range_chekhovFockEmbedding_iff (G : Gluing T₁ T₂ T) (ω : ℂˣ)
    (a : E₁ → ℤ) (b : E₂ → ℤ) :
    ChekhovFock.monomial (R := ℂ) ω T₁.side a ⊗ₜ[ℂ] ChekhovFock.monomial (R := ℂ) ω T₂.side b ∈
        Set.range (G.chekhovFockEmbedding ω) ↔ a G.edge₁ = b G.edge₂ :=
  G.tmul_mem_range_chekhovFockHom_iff ω a b

/-- The gluing embedding is not onto: the generator of the glued edge of the first surface, with
nothing in the second factor, is not in the image. -/
theorem gluing_gen_tmul_one_notMem_range_chekhovFockEmbedding [DecidableEq E₁]
    (G : Gluing T₁ T₂ T) (ω : ℂˣ) :
    (ChekhovFock.gen ω T₁.side G.edge₁ : ChekhovFock ℂ ω T₁.side) ⊗ₜ[ℂ]
        (1 : ChekhovFock ℂ ω T₂.side) ∉ Set.range (G.chekhovFockEmbedding ω) :=
  GluingHomSanity.gen_tmul_one_notMem_range_chekhovFockHom G ω

end Gluing

/-! ### One surface with two boundary edges glued to each other -/

section SelfGluing

variable {S₁ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S] {F₁ F : Type v}
  [Fintype F₁] [Fintype F] {E₁ E : Type w} {T₁ : IdealTriangulation S₁ F₁ E₁}
  {T : IdealTriangulation S F E}

/-- The self-gluing embedding is the embedding `SelfGluing.chekhovFockHom`, which is defined
over every commutative ring, taken over the complex numbers. -/
theorem selfGluing_chekhovFockEmbedding_eq (G : SelfGluing T₁ T) (ω : ℂˣ) :
    G.chekhovFockEmbedding ω = G.chekhovFockHom ω :=
  rfl

/-- The generator of the glued edge goes to the Weyl ordered product of the generators of the
two glued edges: `ω ^ (-σ) • (Z_{e₁} * Z_{e₂})`, with `σ` the value of the edge form of the
original triangulation on the two edges. -/
theorem selfGluing_chekhovFockEmbedding_gen_glued [DecidableEq E₁] [DecidableEq E]
    (G : SelfGluing T₁ T) (ω : ℂˣ) :
    G.chekhovFockEmbedding ω
        (ChekhovFock.gen ω T.side (G.edgeMap G.edge₁) : ChekhovFock ℂ ω T.side) =
      ((ω ^ (-edgeForm T₁.side (Pi.single G.edge₁ 1) (Pi.single G.edge₂ 1)) : ℂˣ) : ℂ) •
        ((ChekhovFock.gen ω T₁.side G.edge₁ : ChekhovFock ℂ ω T₁.side) *
          (ChekhovFock.gen ω T₁.side G.edge₂ : ChekhovFock ℂ ω T₁.side)) :=
  G.chekhovFockHom_gen_glued ω

/-- The generator of an edge that is not glued goes to the generator of the edge it comes
from. -/
theorem selfGluing_chekhovFockEmbedding_gen [DecidableEq E₁] [DecidableEq E]
    (G : SelfGluing T₁ T) (ω : ℂˣ) {a : E₁} (ha₁ : a ≠ G.edge₁) (ha₂ : a ≠ G.edge₂) :
    G.chekhovFockEmbedding ω
        (ChekhovFock.gen ω T.side (G.edgeMap a) : ChekhovFock ℂ ω T.side) =
      (ChekhovFock.gen ω T₁.side a : ChekhovFock ℂ ω T₁.side) :=
  G.chekhovFockHom_gen ω ha₁ ha₂

/-- A Weyl ordered monomial goes to the Weyl ordered monomial with the exponent read on the
edges of the original triangulation. -/
theorem selfGluing_chekhovFockEmbedding_monomial (G : SelfGluing T₁ T) (ω : ℂˣ) (k : E → ℤ) :
    G.chekhovFockEmbedding ω (ChekhovFock.monomial (R := ℂ) ω T.side k) =
      ChekhovFock.monomial ω T₁.side (k ∘ G.edgeMap) :=
  G.chekhovFockHom_monomial ω k

/-- The self-gluing embedding is an embedding: it is injective. -/
theorem selfGluing_chekhovFockEmbedding_injective (G : SelfGluing T₁ T) (ω : ℂˣ) :
    Function.Injective (G.chekhovFockEmbedding ω) :=
  G.chekhovFockHom_injective ω

/-- The values on the generators determine the self-gluing embedding: with finitely many edges,
an algebra map that sends the generator of the glued edge to the Weyl ordered product of the
generators of the two glued edges, and the generator of any other edge to the generator it
comes from, is the self-gluing embedding. -/
theorem selfGluing_eq_chekhovFockEmbedding_of_gen [Finite E] [DecidableEq E₁] [DecidableEq E]
    (G : SelfGluing T₁ T) (ω : ℂˣ)
    (Φ : ChekhovFock ℂ ω T.side →ₐ[ℂ] ChekhovFock ℂ ω T₁.side)
    (h₀ : Φ (ChekhovFock.gen ω T.side (G.edgeMap G.edge₁) : ChekhovFock ℂ ω T.side) =
      ((ω ^ (-edgeForm T₁.side (Pi.single G.edge₁ 1) (Pi.single G.edge₂ 1)) : ℂˣ) : ℂ) •
        ((ChekhovFock.gen ω T₁.side G.edge₁ : ChekhovFock ℂ ω T₁.side) *
          (ChekhovFock.gen ω T₁.side G.edge₂ : ChekhovFock ℂ ω T₁.side)))
    (h₁ : ∀ a, a ≠ G.edge₁ → a ≠ G.edge₂ →
      Φ (ChekhovFock.gen ω T.side (G.edgeMap a) : ChekhovFock ℂ ω T.side) =
        (ChekhovFock.gen ω T₁.side a : ChekhovFock ℂ ω T₁.side)) :
    Φ = G.chekhovFockEmbedding ω :=
  G.eq_chekhovFockHom ω Φ h₀ h₁

/-- The self-gluing embedding is not onto: the generator of one of the two glued edges alone is
not in the image, since every monomial of the image has the same exponent at the two glued
edges. -/
theorem selfGluing_gen_notMem_range_chekhovFockEmbedding [DecidableEq E₁] (G : SelfGluing T₁ T)
    (ω : ℂˣ) :
    (ChekhovFock.gen ω T₁.side G.edge₁ : ChekhovFock ℂ ω T₁.side) ∉
      Set.range (G.chekhovFockEmbedding ω) := by
  rw [ChekhovFock.coe_gen, ChekhovFock.monomial_eq_e]
  refine QuantumTorus.e_notMem_range_map (LinearMap.funLeft ℤ ℤ G.edgeMap).toAddMonoidHom
    (fun a b => (G.edgeForm_eq a b).symm) fun c hc => ?_
  have h₁ : c (G.edgeMap G.edge₁) = (Pi.single G.edge₁ 1 : E₁ → ℤ) G.edge₁ :=
    congrFun hc G.edge₁
  have h₂ : c (G.edgeMap G.edge₂) = (Pi.single G.edge₁ 1 : E₁ → ℤ) G.edge₂ :=
    congrFun hc G.edge₂
  rw [Pi.single_eq_same] at h₁
  rw [Pi.single_eq_of_ne G.edge_ne.symm] at h₂
  rw [G.edgeMap_edge₁, h₂] at h₁
  exact zero_ne_one h₁

/-- On the balanced subalgebras the self-gluing embedding is the embedding of balanced
Chekhov–Fock algebras `SelfGluing.balancedEmbedding`. -/
theorem selfGluing_coe_balancedEmbedding (G : SelfGluing T₁ T) (ω : ℂˣ)
    (x : ChekhovFock.balanced (R := ℂ) ω T.side) :
    (G.balancedEmbedding ω x : ChekhovFock ℂ ω T₁.side) =
      G.chekhovFockEmbedding ω (x : ChekhovFock ℂ ω T.side) :=
  G.coe_balancedHom ω x

end SelfGluing

/-! ### Examples -/

section Examples

open GluingHomSanity

/-- **Two triangles glued to a square.**  In the square cut by its diagonal `0`, the generator
of the diagonal goes to the tensor product of the generators of the sides `0` of the two
triangles, the generator of the side `1` goes to the first factor and that of the side `3` to
the second factor, where it is the generator of the side `1` of the second triangle. -/
theorem square_chekhovFockEmbedding (ω : ℂˣ) :
    squareGluing.chekhovFockEmbedding ω
        (ChekhovFock.gen ω square.side 0 : ChekhovFock ℂ ω square.side) =
        (ChekhovFock.gen ω triangle.side 0 : ChekhovFock ℂ ω triangle.side) ⊗ₜ[ℂ]
          (ChekhovFock.gen ω triangle.side 0 : ChekhovFock ℂ ω triangle.side) ∧
      squareGluing.chekhovFockEmbedding ω
        (ChekhovFock.gen ω square.side 1 : ChekhovFock ℂ ω square.side) =
        (ChekhovFock.gen ω triangle.side 1 : ChekhovFock ℂ ω triangle.side) ⊗ₜ[ℂ] 1 ∧
      squareGluing.chekhovFockEmbedding ω
        (ChekhovFock.gen ω square.side 3 : ChekhovFock ℂ ω square.side) =
        1 ⊗ₜ[ℂ] (ChekhovFock.gen ω triangle.side 1 : ChekhovFock ℂ ω triangle.side) :=
  square_chekhovFockHom_complex ω

/-- In the square, the tensor product `Z₁ ⊗ 1` of the generator of the side `1` of the first
triangle with nothing is in the image of the gluing embedding, and the tensor product `Z₀ ⊗ 1`
of the generator of its glued side with nothing is not. -/
theorem square_mem_range_chekhovFockEmbedding (ω : ℂˣ) :
    (ChekhovFock.gen ω triangle.side 1 : ChekhovFock ℂ ω triangle.side) ⊗ₜ[ℂ]
        (1 : ChekhovFock ℂ ω triangle.side) ∈ Set.range (squareGluing.chekhovFockEmbedding ω) ∧
      (ChekhovFock.gen ω triangle.side 0 : ChekhovFock ℂ ω triangle.side) ⊗ₜ[ℂ]
        (1 : ChekhovFock ℂ ω triangle.side) ∉ Set.range (squareGluing.chekhovFockEmbedding ω) :=
  ⟨⟨_, (square_chekhovFockEmbedding ω).2.1⟩,
    gluing_gen_tmul_one_notMem_range_chekhovFockEmbedding squareGluing ω⟩

/-- **The triangle with two sides glued.**  In the triangle with its sides `0` and `1` glued to
each other, the generator of the glued edge goes to the Weyl ordered product of the generators
of the two glued sides: `Z_e ↦ ω⁻¹ • (Z₁ * Z₀) = ω • (Z₀ * Z₁)`, the side `1` being the one that
comes first counterclockwise at the common vertex of the two sides; and the generator of the
free side goes to the generator of the side `2`. -/
theorem monogon_chekhovFockEmbedding (ω : ℂˣ) :
    monogonSelfGluing.chekhovFockEmbedding ω
        (ChekhovFock.gen ω monogon.side 0 : ChekhovFock ℂ ω monogon.side) =
        ((ω⁻¹ : ℂˣ) : ℂ) • ((ChekhovFock.gen ω triangle.side 1 : ChekhovFock ℂ ω triangle.side) *
          ChekhovFock.gen ω triangle.side 0) ∧
      monogonSelfGluing.chekhovFockEmbedding ω
        (ChekhovFock.gen ω monogon.side 0 : ChekhovFock ℂ ω monogon.side) =
        ((ω : ℂˣ) : ℂ) • ((ChekhovFock.gen ω triangle.side 0 : ChekhovFock ℂ ω triangle.side) *
          ChekhovFock.gen ω triangle.side 1) ∧
      monogonSelfGluing.chekhovFockEmbedding ω
        (ChekhovFock.gen ω monogon.side 1 : ChekhovFock ℂ ω monogon.side) =
        (ChekhovFock.gen ω triangle.side 2 : ChekhovFock ℂ ω triangle.side) := by
  have hval : monogonSelfGluing.chekhovFockEmbedding ω
      (ChekhovFock.gen ω monogon.side 0 : ChekhovFock ℂ ω monogon.side) =
      ChekhovFock.monomial ω triangle.side (Pi.single 0 1 + Pi.single 1 1) := by
    have e : (Pi.single 0 1 : Fin 2 → ℤ) ∘ monogonSelfGluing.edgeMap =
        Pi.single 0 1 + Pi.single 1 1 := by
      funext i; fin_cases i <;> rfl
    rw [ChekhovFock.coe_gen, selfGluing_chekhovFockEmbedding_monomial, e]
  have hσ : edgeForm triangle.side (Pi.single 0 1) (Pi.single 1 1) = -1 := by
    rw [edgeForm_apply]
    decide
  have hσ' : edgeForm triangle.side (Pi.single 1 1) (Pi.single 0 1) = 1 := by
    rw [edgeForm_apply]
    decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hval, add_comm, ChekhovFock.monomial_single_add_single, hσ']
    simp
  · rw [hval, ChekhovFock.monomial_single_add_single, hσ]
    simp
  · exact selfGluing_chekhovFockEmbedding_gen (a := 2) monogonSelfGluing ω (by decide) (by decide)

end Examples

end Surface.IdealTriangulation.ChekhovFockEmbeddingSanity
