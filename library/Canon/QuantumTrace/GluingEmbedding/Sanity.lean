import Canon.QuantumTrace.GluingEmbedding
import Canon.QuantumTrace.GluingHom.Sanity
import Canon.QuantumTrace.Gluing.Sanity

/-!
# Tests for the balanced Chekhov–Fock algebra of a glued triangulation

`Surface.IdealTriangulation.SelfGluing.balancedEmbedding` and
`Surface.IdealTriangulation.Gluing.balancedEmbedding` are tested on their values.  For a surface
glued to itself, a Weyl ordered monomial goes to the Weyl ordered monomial with the pulled back
exponent, the square of the generator of an edge which is not glued to the square of the
generator it comes from, and the square of the generator of the glued edge to the Weyl ordered
product of the squares of the generators of the two glued edges.  For two surfaces, a Weyl
ordered monomial goes to the tensor product of the Weyl ordered monomials of the two pieces,
the square of the generator of the glued edge to the tensor product of the squares of the
generators of the two glued edges, and the square of the generator of another edge to the
factor of its piece.  Both maps are injective and not onto, and both are the restrictions of
the gluing maps of the full Chekhov–Fock algebras, which determines them.  A gluing of two
surfaces is a self-gluing of their disjoint union, and the two embeddings then carry the same
exponents.  Three real cases are computed: the triangle with two sides glued, and two
triangles glued to a square, as a disjoint union glued to itself and as two surfaces.
`Surface.IdealTriangulation.gluedEmbedding`, the two cases together, is tested on the values in
either case, is injective, and is not onto in either case.  Its datum,
`Surface.IdealTriangulation.GluedFrom`, is shown to exist for any choice of pieces and boundary
edges, with a glued surface that is unique up to homeomorphism; the triangle with two sides glued
is glued from a triangle, the square both from one piece and from two, the triangle from nothing,
and the once-punctured torus only from one surface glued to itself.
-/

namespace Surface.IdealTriangulation.BalancedEmbeddingSanity

open Skein

open scoped TensorProduct

universe u v w

section General

variable {S₁ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S] {F₁ F : Type v}
  [Fintype F₁] [Fintype F] {E₁ E : Type w} {T₁ : IdealTriangulation S₁ F₁ E₁}
  {T : IdealTriangulation S F E}

/-! ### Values -/

/-- The embedding sends the Weyl ordered monomial of the glued triangulation with a balanced
exponent `k` to the Weyl ordered monomial with exponent `k ∘ G.edgeMap`. -/
theorem balancedEmbedding_monomial (G : SelfGluing T₁ T) (ω : ℂˣ) (k : E → ℤ)
    (hk : k ∈ balancedExponents T.side) :
    G.balancedEmbedding ω ⟨ChekhovFock.monomial ω T.side k,
        ChekhovFock.monomial_mem_balanced ω T.side hk⟩ =
      (⟨ChekhovFock.monomial ω T₁.side (k ∘ G.edgeMap),
          ChekhovFock.monomial_mem_balanced ω T₁.side (G.comp_edgeMap_mem hk)⟩ :
        ChekhovFock.balanced (R := ℂ) ω T₁.side) :=
  G.balancedHom_monomial ω hk

/-- The square of the generator of an edge which is not glued goes to the square of the
generator of the edge it comes from. -/
theorem balancedEmbedding_gen_sq [DecidableEq E₁] [DecidableEq E] (G : SelfGluing T₁ T)
    (ω : ℂˣ) (a : E₁) (ha₁ : a ≠ G.edge₁) (ha₂ : a ≠ G.edge₂) :
    G.balancedEmbedding ω
        ⟨(ChekhovFock.gen ω T.side (G.edgeMap a) : ChekhovFock ℂ ω T.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced ω T.side _⟩ =
      (⟨(ChekhovFock.gen ω T₁.side a : ChekhovFock ℂ ω T₁.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced ω T₁.side _⟩ :
        ChekhovFock.balanced (R := ℂ) ω T₁.side) :=
  G.balancedHom_gen_sq ω ha₁ ha₂

/-- The square `X_e` of the generator of the glued edge goes to the Weyl ordered product of the
squares of the generators of the two glued edges: `q ^ (-σ) • (X_{e₁} * X_{e₂})`, with
`q = ω ^ 4` and `σ` the value of the edge form on the two glued edges. -/
theorem coe_balancedEmbedding_gen_sq_glued [DecidableEq E₁] [DecidableEq E]
    (G : SelfGluing T₁ T) (ω : ℂˣ) :
    (G.balancedEmbedding ω ⟨(ChekhovFock.gen ω T.side (G.edgeMap G.edge₁) :
          ChekhovFock ℂ ω T.side) ^ 2, ChekhovFock.gen_sq_mem_balanced ω T.side _⟩ :
        ChekhovFock ℂ ω T₁.side) =
      ((ω ^ (-(4 * edgeForm T₁.side (Pi.single G.edge₁ 1) (Pi.single G.edge₂ 1))) : ℂˣ) : ℂ) •
        ((ChekhovFock.gen ω T₁.side G.edge₁ : ChekhovFock ℂ ω T₁.side) ^ 2 *
          (ChekhovFock.gen ω T₁.side G.edge₂ : ChekhovFock ℂ ω T₁.side) ^ 2) :=
  G.coe_balancedHom_gen_sq_glued ω

/-! ### The embedding and its image -/

/-- The embedding is the gluing map `SelfGluing.balancedHom` of the balanced Chekhov–Fock
algebras, taken over the complex numbers. -/
theorem balancedEmbedding_eq_balancedHom (G : SelfGluing T₁ T) (ω : ℂˣ) :
    G.balancedEmbedding ω = G.balancedHom ω :=
  rfl

/-- The map is an embedding: through it the balanced algebra of the glued triangulation is a
subalgebra of the balanced algebra of the original one. -/
theorem balancedEmbedding_injective (G : SelfGluing T₁ T) (ω : ℂˣ) :
    Function.Injective (G.balancedEmbedding ω) :=
  G.balancedHom_injective ω

/-- A balanced monomial of the original triangulation lies in the image exactly when it has the
same exponent at the two glued edges. -/
theorem monomial_mem_range_balancedEmbedding_iff (G : SelfGluing T₁ T) (ω : ℂˣ) (a : E₁ → ℤ)
    (ha : a ∈ balancedExponents T₁.side) :
    (⟨ChekhovFock.monomial ω T₁.side a, ChekhovFock.monomial_mem_balanced ω T₁.side ha⟩ :
        ChekhovFock.balanced (R := ℂ) ω T₁.side) ∈ Set.range (G.balancedEmbedding ω) ↔
      a G.edge₁ = a G.edge₂ :=
  GluingHomSanity.selfGluing_monomial_mem_range_balancedHom_iff G ω a ha

/-- The embedding is not onto: the square of the generator of one of the two glued edges is not
in the image. -/
theorem gen_sq_notMem_range_balancedEmbedding [DecidableEq E₁] (G : SelfGluing T₁ T)
    (ω : ℂˣ) :
    (⟨(ChekhovFock.gen ω T₁.side G.edge₁ : ChekhovFock ℂ ω T₁.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced ω T₁.side _⟩ :
        ChekhovFock.balanced (R := ℂ) ω T₁.side) ∉ Set.range (G.balancedEmbedding ω) :=
  GluingHomSanity.selfGluing_gen_sq_notMem_range_balancedHom G ω

/-- The embedding is the restriction of an embedding of the full Chekhov–Fock algebras: with
finitely many edges there is exactly one algebra map `Φ` from the Chekhov–Fock algebra of the
glued triangulation to that of the original one which sends the generator of the glued edge to
the Weyl ordered product `ω ^ (-σ) • (Z_{e₁} * Z_{e₂})` of the generators of the two glued
edges and the generator of any other edge to the generator of the edge it comes from; this map
is injective and takes on the balanced elements the values of the embedding. -/
theorem existsUnique_algHom_gen [Finite E] [DecidableEq E₁] [DecidableEq E]
    (G : SelfGluing T₁ T) (ω : ℂˣ) :
    ∃! Φ : ChekhovFock ℂ ω T.side →ₐ[ℂ] ChekhovFock ℂ ω T₁.side,
      (Φ (ChekhovFock.gen ω T.side (G.edgeMap G.edge₁) : ChekhovFock ℂ ω T.side) =
        ((ω ^ (-edgeForm T₁.side (Pi.single G.edge₁ 1) (Pi.single G.edge₂ 1)) : ℂˣ) : ℂ) •
          ((ChekhovFock.gen ω T₁.side G.edge₁ : ChekhovFock ℂ ω T₁.side) *
            (ChekhovFock.gen ω T₁.side G.edge₂ : ChekhovFock ℂ ω T₁.side)) ∧
      ∀ a, a ≠ G.edge₁ → a ≠ G.edge₂ →
        Φ (ChekhovFock.gen ω T.side (G.edgeMap a) : ChekhovFock ℂ ω T.side) =
          (ChekhovFock.gen ω T₁.side a : ChekhovFock ℂ ω T₁.side)) ∧
      Function.Injective Φ ∧
      ∀ x : ChekhovFock.balanced (R := ℂ) ω T.side,
        (G.balancedEmbedding ω x : ChekhovFock ℂ ω T₁.side) = Φ (x : ChekhovFock ℂ ω T.side) :=
  GluingHomSanity.selfGluing_existsUnique_algHom_gen G ω

end General

/-! ### Two surfaces glued along a boundary edge of each -/

section TwoSurfaces

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂] [Fintype F] {E₁ E₂ E : Type w}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E}

/-- The embedding for two surfaces sends the Weyl ordered monomial of the glued triangulation
with a balanced exponent `k` to the tensor product of the Weyl ordered monomials of the two
pieces with exponents `k ∘ G.edgeMap₁` and `k ∘ G.edgeMap₂`. -/
theorem gluing_balancedEmbedding_monomial (G : Gluing T₁ T₂ T) (ω : ℂˣ) (k : E → ℤ)
    (hk : k ∈ balancedExponents T.side) :
    G.balancedEmbedding ω ⟨ChekhovFock.monomial ω T.side k,
        ChekhovFock.monomial_mem_balanced ω T.side hk⟩ =
      (⟨ChekhovFock.monomial ω T₁.side (k ∘ G.edgeMap₁),
          ChekhovFock.monomial_mem_balanced ω T₁.side (G.comp_edgeMap₁_mem hk)⟩ :
        ChekhovFock.balanced (R := ℂ) ω T₁.side) ⊗ₜ[ℂ]
      (⟨ChekhovFock.monomial ω T₂.side (k ∘ G.edgeMap₂),
          ChekhovFock.monomial_mem_balanced ω T₂.side (G.comp_edgeMap₂_mem hk)⟩ :
        ChekhovFock.balanced (R := ℂ) ω T₂.side) := by
  have h : G.balancedEmbedding ω (QuantumTorus.latticeEquiv (R := ℂ) ω (edgeForm T.side)
        (balancedExponents T.side) (QuantumTorus.e ω _ ⟨k, hk⟩)) =
      QuantumTorus.latticeEquiv (R := ℂ) ω (edgeForm T₁.side) (balancedExponents T₁.side)
          (QuantumTorus.e ω _ (G.balancedPullback₁ ⟨k, hk⟩)) ⊗ₜ[ℂ]
        QuantumTorus.latticeEquiv (R := ℂ) ω (edgeForm T₂.side) (balancedExponents T₂.side)
          (QuantumTorus.e ω _ (G.balancedPullback₂ ⟨k, hk⟩)) := by
    change Algebra.TensorProduct.map _ _ (QuantumTorus.mapTensor _ _ _
      ((QuantumTorus.latticeEquiv ω _ _).symm (QuantumTorus.latticeEquiv ω _ _ _))) = _
    rw [AlgEquiv.symm_apply_apply, QuantumTorus.mapTensor_e, Algebra.TensorProduct.map_tmul]
    rfl
  rw [latticeEquiv_e, latticeEquiv_e, latticeEquiv_e] at h
  exact h

/-- The embedding for two surfaces is the restriction of the gluing map of the full
Chekhov–Fock algebras: read in the tensor product of the Chekhov–Fock algebras of the two
pieces, the image of a balanced element is its image under `Gluing.chekhovFockHom`. -/
theorem map_val_val_gluing_balancedEmbedding (G : Gluing T₁ T₂ T) (ω : ℂˣ)
    (x : ChekhovFock.balanced (R := ℂ) ω T.side) :
    Algebra.TensorProduct.map (ChekhovFock.balanced (R := ℂ) ω T₁.side).val
        (ChekhovFock.balanced (R := ℂ) ω T₂.side).val (G.balancedEmbedding ω x) =
      G.chekhovFockHom ω (x : ChekhovFock ℂ ω T.side) := by
  obtain ⟨x, hx⟩ := x
  refine Submodule.span_induction
    (p := fun y hy => Algebra.TensorProduct.map (ChekhovFock.balanced (R := ℂ) ω T₁.side).val
        (ChekhovFock.balanced (R := ℂ) ω T₂.side).val
        (G.balancedEmbedding ω ⟨y, (ChekhovFock.mem_balanced_iff ω T.side).2 hy⟩) =
      G.chekhovFockHom ω y) ?_ ?_ ?_ ?_ ((ChekhovFock.mem_balanced_iff ω T.side).1 hx)
  · rintro _ ⟨k, hk, rfl⟩
    rw [gluing_balancedEmbedding_monomial G ω k hk, Algebra.TensorProduct.map_tmul,
      G.chekhovFockHom_monomial]
    rfl
  · have h : (⟨0, (ChekhovFock.mem_balanced_iff ω T.side).2 (zero_mem _)⟩ :
        ChekhovFock.balanced (R := ℂ) ω T.side) = 0 := rfl
    rw [h, map_zero, map_zero, map_zero]
  · intro u v hu hv ihu ihv
    have h : (⟨u + v, (ChekhovFock.mem_balanced_iff ω T.side).2 (add_mem hu hv)⟩ :
        ChekhovFock.balanced (R := ℂ) ω T.side) =
        ⟨u, (ChekhovFock.mem_balanced_iff ω T.side).2 hu⟩ +
          ⟨v, (ChekhovFock.mem_balanced_iff ω T.side).2 hv⟩ := rfl
    rw [h, map_add, map_add, map_add, ihu, ihv]
  · intro r u hu ihu
    have h : (⟨r • u, (ChekhovFock.mem_balanced_iff ω T.side).2 (Submodule.smul_mem _ r hu)⟩ :
        ChekhovFock.balanced (R := ℂ) ω T.side) =
        r • ⟨u, (ChekhovFock.mem_balanced_iff ω T.side).2 hu⟩ := rfl
    rw [h, map_smul, map_smul, map_smul, ihu]

/-- The map is an embedding: through it the balanced algebra of the glued triangulation is a
subalgebra of the tensor product of the balanced algebras of the two pieces. -/
theorem gluing_balancedEmbedding_injective (G : Gluing T₁ T₂ T) (ω : ℂˣ) :
    Function.Injective (G.balancedEmbedding ω) := by
  intro x y hxy
  apply Subtype.ext
  apply G.chekhovFockHom_injective (R := ℂ) ω
  rw [← map_val_val_gluing_balancedEmbedding, ← map_val_val_gluing_balancedEmbedding, hxy]

/-- The square `X_e` of the generator of the glued edge goes to the tensor product of the
squares of the generators of the two glued edges. -/
theorem gluing_balancedEmbedding_gen_sq_glued [DecidableEq E₁] [DecidableEq E₂] [DecidableEq E]
    (G : Gluing T₁ T₂ T) (ω : ℂˣ) :
    G.balancedEmbedding ω
        ⟨(ChekhovFock.gen ω T.side (G.edgeMap₁ G.edge₁) : ChekhovFock ℂ ω T.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced ω T.side _⟩ =
      (⟨(ChekhovFock.gen ω T₁.side G.edge₁ : ChekhovFock ℂ ω T₁.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced ω T₁.side _⟩ :
        ChekhovFock.balanced (R := ℂ) ω T₁.side) ⊗ₜ[ℂ]
      (⟨(ChekhovFock.gen ω T₂.side G.edge₂ : ChekhovFock ℂ ω T₂.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced ω T₂.side _⟩ :
        ChekhovFock.balanced (R := ℂ) ω T₂.side) := by
  rw [gen_sq_eq_monomial_subtype, gluing_balancedEmbedding_monomial G ω _
    (single_two_mem_balancedExponents T.side _), gen_sq_eq_monomial_subtype,
    gen_sq_eq_monomial_subtype]
  exact congrArg₂ (· ⊗ₜ[ℂ] ·)
    (Subtype.ext (congrArg (ChekhovFock.monomial ω T₁.side) (G.single_comp_edgeMap₁ _ _)))
    (Subtype.ext (congrArg (ChekhovFock.monomial ω T₂.side)
      (G.single_edgeMap₁_edge₁_comp_edgeMap₂ _)))

/-- The square of the generator of an edge which comes from an edge of the first surface other
than the glued one goes to the square of the generator of that edge, in the first factor. -/
theorem gluing_balancedEmbedding_gen_sq_edgeMap₁ [DecidableEq E₁] [DecidableEq E]
    (G : Gluing T₁ T₂ T) (ω : ℂˣ) (a : E₁) (ha : a ≠ G.edge₁) :
    G.balancedEmbedding ω
        ⟨(ChekhovFock.gen ω T.side (G.edgeMap₁ a) : ChekhovFock ℂ ω T.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced ω T.side _⟩ =
      (⟨(ChekhovFock.gen ω T₁.side a : ChekhovFock ℂ ω T₁.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced ω T₁.side _⟩ :
        ChekhovFock.balanced (R := ℂ) ω T₁.side) ⊗ₜ[ℂ] 1 := by
  rw [gen_sq_eq_monomial_subtype, gluing_balancedEmbedding_monomial G ω _
    (single_two_mem_balancedExponents T.side _), gen_sq_eq_monomial_subtype]
  refine congrArg₂ (· ⊗ₜ[ℂ] ·)
    (Subtype.ext (congrArg (ChekhovFock.monomial ω T₁.side) (G.single_comp_edgeMap₁ _ _)))
    (Subtype.ext ?_)
  change ChekhovFock.monomial ω T₂.side _ = 1
  rw [G.single_edgeMap₁_comp_edgeMap₂ ha, ChekhovFock.monomial_zero]

/-- The square of the generator of an edge which comes from an edge of the second surface other
than the glued one goes to the square of the generator of that edge, in the second factor. -/
theorem gluing_balancedEmbedding_gen_sq_edgeMap₂ [DecidableEq E₂] [DecidableEq E]
    (G : Gluing T₁ T₂ T) (ω : ℂˣ) (b : E₂) (hb : b ≠ G.edge₂) :
    G.balancedEmbedding ω
        ⟨(ChekhovFock.gen ω T.side (G.edgeMap₂ b) : ChekhovFock ℂ ω T.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced ω T.side _⟩ =
      1 ⊗ₜ[ℂ] (⟨(ChekhovFock.gen ω T₂.side b : ChekhovFock ℂ ω T₂.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced ω T₂.side _⟩ :
        ChekhovFock.balanced (R := ℂ) ω T₂.side) := by
  rw [gen_sq_eq_monomial_subtype, gluing_balancedEmbedding_monomial G ω _
    (single_two_mem_balancedExponents T.side _), gen_sq_eq_monomial_subtype]
  refine congrArg₂ (· ⊗ₜ[ℂ] ·) (Subtype.ext ?_)
    (Subtype.ext (congrArg (ChekhovFock.monomial ω T₂.side) (G.single_comp_edgeMap₂ _ _)))
  change ChekhovFock.monomial ω T₁.side _ = 1
  rw [G.single_edgeMap₂_comp_edgeMap₁ hb, ChekhovFock.monomial_zero]

/-- The embedding for two surfaces is not onto: the square of the generator of the glued edge
of the first surface, with nothing in the second factor, is not in the image. -/
theorem gen_sq_tmul_one_notMem_range_gluing_balancedEmbedding [DecidableEq E₁]
    (G : Gluing T₁ T₂ T) (ω : ℂˣ) :
    (⟨(ChekhovFock.gen ω T₁.side G.edge₁ : ChekhovFock ℂ ω T₁.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced ω T₁.side _⟩ :
        ChekhovFock.balanced (R := ℂ) ω T₁.side) ⊗ₜ[ℂ]
      (1 : ChekhovFock.balanced (R := ℂ) ω T₂.side) ∉ Set.range (G.balancedEmbedding ω) := by
  rintro ⟨x, hx⟩
  have h := map_val_val_gluing_balancedEmbedding G ω x
  rw [hx, Algebra.TensorProduct.map_tmul] at h
  have h' : ChekhovFock.monomial (R := ℂ) ω T₁.side (Pi.single G.edge₁ 2) ⊗ₜ[ℂ]
      ChekhovFock.monomial (R := ℂ) ω T₂.side 0 ∈ Set.range (G.chekhovFockHom (R := ℂ) ω) := by
    refine ⟨x, h.symm.trans ?_⟩
    rw [ChekhovFock.monomial_zero, ← gen_sq_eq_monomial]
    rfl
  rw [G.tmul_mem_range_chekhovFockHom_iff, Pi.single_eq_same, Pi.zero_apply] at h'
  exact two_ne_zero h'

/-- The embedding for two surfaces is the only algebra map into the tensor product of the
balanced algebras of the pieces which, read in the tensor product of their Chekhov–Fock
algebras, is the gluing map `Gluing.chekhovFockHom` of the full Chekhov–Fock algebras. -/
theorem eq_gluing_balancedEmbedding (G : Gluing T₁ T₂ T) (ω : ℂˣ)
    (Ψ : ChekhovFock.balanced (R := ℂ) ω T.side →ₐ[ℂ]
      ChekhovFock.balanced (R := ℂ) ω T₁.side ⊗[ℂ] ChekhovFock.balanced (R := ℂ) ω T₂.side)
    (h : ∀ x : ChekhovFock.balanced (R := ℂ) ω T.side,
      Algebra.TensorProduct.map (ChekhovFock.balanced (R := ℂ) ω T₁.side).val
          (ChekhovFock.balanced (R := ℂ) ω T₂.side).val (Ψ x) =
        G.chekhovFockHom ω (x : ChekhovFock ℂ ω T.side)) :
    Ψ = G.balancedEmbedding ω := by
  ext x
  apply map_val_val_injective (R := ℂ) ω T₁.side T₂.side
  rw [h, map_val_val_gluing_balancedEmbedding]

/-- The embedding for two surfaces is the embedding for the disjoint union glued to itself,
when the balanced algebra of the disjoint union is identified with the tensor product.  A
gluing of `(S₁, T₁)` and `(S₂, T₂)` along a boundary edge of each is a self-gluing of the
disjoint union along the same two edges.  The embedding of that self-gluing sends the Weyl
ordered monomial with a balanced exponent `k` to the monomial of the disjoint union whose
exponent is `k ∘ G.edgeMap₁` on the edges of the first piece and `k ∘ G.edgeMap₂` on those of
the second; the embedding of the gluing sends it to the tensor product of the monomials of the
two pieces with these exponents. -/
theorem exists_selfGluing_sum_balancedEmbedding (G : Gluing T₁ T₂ T) (ω : ℂˣ) :
    ∃ G' : SelfGluing (T₁.sum T₂) T, G'.edge₁ = Sum.inl G.edge₁ ∧ G'.edge₂ = Sum.inr G.edge₂ ∧
      ∀ (k : E → ℤ) (hk : k ∈ balancedExponents T.side),
        (G'.balancedEmbedding ω ⟨ChekhovFock.monomial ω T.side k,
            ChekhovFock.monomial_mem_balanced ω T.side hk⟩ :
          ChekhovFock ℂ ω (T₁.sum T₂).side) =
            ChekhovFock.monomial ω (T₁.sum T₂).side
              (Sum.elim (k ∘ G.edgeMap₁) (k ∘ G.edgeMap₂)) ∧
          G.balancedEmbedding ω ⟨ChekhovFock.monomial ω T.side k,
              ChekhovFock.monomial_mem_balanced ω T.side hk⟩ =
            (⟨ChekhovFock.monomial ω T₁.side (k ∘ G.edgeMap₁),
                ChekhovFock.monomial_mem_balanced ω T₁.side (G.comp_edgeMap₁_mem hk)⟩ :
              ChekhovFock.balanced (R := ℂ) ω T₁.side) ⊗ₜ[ℂ]
            (⟨ChekhovFock.monomial ω T₂.side (k ∘ G.edgeMap₂),
                ChekhovFock.monomial_mem_balanced ω T₂.side (G.comp_edgeMap₂_mem hk)⟩ :
              ChekhovFock.balanced (R := ℂ) ω T₂.side) := by
  obtain ⟨G', h₁, h₂, -, hem, -⟩ := GluingSanity.exists_selfGluing_sum G
  refine ⟨G', h₁, h₂, fun k hk => ⟨?_, gluing_balancedEmbedding_monomial G ω k hk⟩⟩
  have h := G'.balancedHom_monomial ω hk
  change G'.balancedEmbedding ω _ = _ at h
  rw [h]
  change ChekhovFock.monomial ω (T₁.sum T₂).side (k ∘ G'.edgeMap) = _
  rw [hem, Sum.comp_elim]

end TwoSurfaces

/-! ### Real cases -/

section Examples

open GluingHomSanity (triangle square squareGluing monogon monogonSelfGluing
  monogon_gen_mem_balanced)

/-- The triangle with its sides `0` and `1` glued to each other.  The generator of the glued
edge is balanced, and the embedding sends it to the Weyl ordered product of the generators of
the two glued sides: `ω⁻¹ • (Z₁ * Z₀) = ω • (Z₀ * Z₁)`. -/
theorem monogon_balancedEmbedding_gen (ω : ℂˣ) :
    (monogonSelfGluing.balancedEmbedding ω ⟨_, monogon_gen_mem_balanced ω⟩ :
          ChekhovFock ℂ ω triangle.side) =
        ((ω⁻¹ : ℂˣ) : ℂ) • ((ChekhovFock.gen ω triangle.side 1 : ChekhovFock ℂ ω triangle.side) *
          ChekhovFock.gen ω triangle.side 0) ∧
      (monogonSelfGluing.balancedEmbedding ω ⟨_, monogon_gen_mem_balanced ω⟩ :
          ChekhovFock ℂ ω triangle.side) =
        ((ω : ℂˣ) : ℂ) • ((ChekhovFock.gen ω triangle.side 0 : ChekhovFock ℂ ω triangle.side) *
          ChekhovFock.gen ω triangle.side 1) :=
  GluingHomSanity.monogon_balancedHom_gen ω

/-- Two disjoint triangles glued to a square along a side of each.  The square `X` of the
generator of the diagonal of the square goes to the product of the squares of the generators of
the two glued sides, which lie in different triangles and commute. -/
theorem twoTriangles_balancedEmbedding_gen_sq (ω : ℂˣ) :
    (GluingSanity.twoTrianglesSelfGluing.balancedEmbedding ω
        ⟨(ChekhovFock.gen ω GluingSanity.square.side 0 :
          ChekhovFock ℂ ω GluingSanity.square.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced ω GluingSanity.square.side _⟩ :
        ChekhovFock ℂ ω GluingSanity.twoTriangles.side) =
      (ChekhovFock.gen ω GluingSanity.twoTriangles.side 0 :
          ChekhovFock ℂ ω GluingSanity.twoTriangles.side) ^ 2 *
        (ChekhovFock.gen ω GluingSanity.twoTriangles.side 3 :
          ChekhovFock ℂ ω GluingSanity.twoTriangles.side) ^ 2 := by
  have h := coe_balancedEmbedding_gen_sq_glued GluingSanity.twoTrianglesSelfGluing ω
  have hσ : edgeForm GluingSanity.twoTriangles.side (Pi.single 0 1) (Pi.single 3 1) = 0 := by
    rw [edgeForm_apply]
    decide
  have h0 : edgeForm GluingSanity.twoTriangles.side
      (Pi.single GluingSanity.twoTrianglesSelfGluing.edge₁ 1)
      (Pi.single GluingSanity.twoTrianglesSelfGluing.edge₂ 1) = 0 := hσ
  rw [h0, mul_zero, neg_zero, zpow_zero, Units.val_one, one_smul] at h
  exact h

/-- Two triangles glued to a square along the side `0` of each, which becomes the diagonal `0`
of the square.  The Weyl ordered monomial `[Z₀ Z₁ Z₃]`, which is balanced and is not a product
of squares of generators, goes to `[Z₀ Z₁] ⊗ [Z₀ Z₁]`, the side `3` of the square being the
side `1` of the second triangle; the square of the generator of the diagonal goes to the tensor
product of the squares of the generators of the two glued sides. -/
theorem square_gluing_balancedEmbedding (ω : ℂˣ) :
    squareGluing.balancedEmbedding ω
        ⟨ChekhovFock.monomial ω square.side ![1, 1, 0, 1, 0],
          ChekhovFock.monomial_mem_balanced ω square.side
            (by decide : ∀ f : Fin 2, Even _)⟩ =
        (⟨ChekhovFock.monomial ω triangle.side ![1, 1, 0],
            ChekhovFock.monomial_mem_balanced ω triangle.side
              (by decide : ∀ f : Fin 1, Even _)⟩ :
          ChekhovFock.balanced (R := ℂ) ω triangle.side) ⊗ₜ[ℂ]
        (⟨ChekhovFock.monomial ω triangle.side ![1, 1, 0],
            ChekhovFock.monomial_mem_balanced ω triangle.side
              (by decide : ∀ f : Fin 1, Even _)⟩ :
          ChekhovFock.balanced (R := ℂ) ω triangle.side) ∧
      squareGluing.balancedEmbedding ω
        ⟨(ChekhovFock.gen ω square.side 0 : ChekhovFock ℂ ω square.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced ω square.side _⟩ =
        (⟨(ChekhovFock.gen ω triangle.side 0 : ChekhovFock ℂ ω triangle.side) ^ 2,
            ChekhovFock.gen_sq_mem_balanced ω triangle.side _⟩ :
          ChekhovFock.balanced (R := ℂ) ω triangle.side) ⊗ₜ[ℂ]
        (⟨(ChekhovFock.gen ω triangle.side 0 : ChekhovFock ℂ ω triangle.side) ^ 2,
            ChekhovFock.gen_sq_mem_balanced ω triangle.side _⟩ :
          ChekhovFock.balanced (R := ℂ) ω triangle.side) := by
  refine ⟨?_, gluing_balancedEmbedding_gen_sq_glued squareGluing ω⟩
  rw [gluing_balancedEmbedding_monomial squareGluing ω _ (by decide : ∀ f : Fin 2, Even _)]
  have e₁ : (![1, 1, 0, 1, 0] : Fin 5 → ℤ) ∘ squareGluing.edgeMap₁ = ![1, 1, 0] := by
    funext i; fin_cases i <;> rfl
  have e₂ : (![1, 1, 0, 1, 0] : Fin 5 → ℤ) ∘ squareGluing.edgeMap₂ = ![1, 1, 0] := by
    funext i; fin_cases i <;> rfl
  exact congrArg₂ (· ⊗ₜ[ℂ] ·)
    (Subtype.ext (congrArg (ChekhovFock.monomial ω triangle.side) e₁))
    (Subtype.ext (congrArg (ChekhovFock.monomial ω triangle.side) e₂))

end Examples

/-! ### The glued triangulation, in both cases -/

section Glued

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂] [Fintype F] {E₁ E₂ E : Type w}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E}

/-- For two separate surfaces the monomial with exponent `k` goes to the tensor product of the
monomials with the exponents pulled back to the two pieces. -/
theorem gluedEmbedding_separate_monomial (G : Gluing T₁ T₂ T) (ω : ℂˣ) (k : E → ℤ)
    (hk : k ∈ balancedExponents T.side) :
    gluedEmbedding (GluedFrom.separate G) ω ⟨ChekhovFock.monomial ω T.side k,
        ChekhovFock.monomial_mem_balanced ω T.side hk⟩ =
      (⟨ChekhovFock.monomial ω T₁.side (k ∘ G.edgeMap₁),
          ChekhovFock.monomial_mem_balanced ω T₁.side (G.comp_edgeMap₁_mem hk)⟩ :
        ChekhovFock.balanced (R := ℂ) ω T₁.side) ⊗ₜ[ℂ]
      (⟨ChekhovFock.monomial ω T₂.side (k ∘ G.edgeMap₂),
          ChekhovFock.monomial_mem_balanced ω T₂.side (G.comp_edgeMap₂_mem hk)⟩ :
        ChekhovFock.balanced (R := ℂ) ω T₂.side) :=
  gluing_balancedEmbedding_monomial G ω k hk

/-- For a surface glued to itself the monomial with exponent `k` goes to the monomial with the
exponent pulled back. -/
theorem gluedEmbedding_single_monomial (G : SelfGluing T₁ T) (ω : ℂˣ) (k : E → ℤ)
    (hk : k ∈ balancedExponents T.side) :
    gluedEmbedding (GluedFrom.single G) ω ⟨ChekhovFock.monomial ω T.side k,
        ChekhovFock.monomial_mem_balanced ω T.side hk⟩ =
      (⟨ChekhovFock.monomial ω T₁.side (k ∘ G.edgeMap),
          ChekhovFock.monomial_mem_balanced ω T₁.side (G.comp_edgeMap_mem hk)⟩ :
        ChekhovFock.balanced (R := ℂ) ω T₁.side) :=
  balancedEmbedding_monomial G ω k hk

/-- In both cases it is an embedding. -/
theorem gluedEmbedding_injective (D : GluedFrom.{u, v, w} T) (ω : ℂˣ) :
    Function.Injective (gluedEmbedding D ω) := by
  cases D with
  | separate G => exact gluing_balancedEmbedding_injective G ω
  | single G => exact balancedEmbedding_injective G ω

/-- In neither case is it onto. -/
theorem gluedEmbedding_not_surjective (D : GluedFrom.{u, v, w} T) (ω : ℂˣ) :
    ¬ Function.Surjective (gluedEmbedding D ω) := by
  classical
  cases D with
  | separate G => exact fun h =>
      gen_sq_tmul_one_notMem_range_gluing_balancedEmbedding G ω (Set.mem_range.2 (h _))
  | single G => exact fun h =>
      gen_sq_notMem_range_balancedEmbedding G ω (Set.mem_range.2 (h _))

end Glued

/-! ### What a triangulation is glued from -/

section GluedFromData

open GluingSanity (triangle square squareGluing twoTrianglesSelfGluing)
open SelfGluingSanity (monogon monogonSelfGluing torus torusSelfGluing)

/-- A boundary edge of each of two triangulated surfaces gives a glued triangulation, glued from
the two surfaces along these edges, and the glued surface is unique up to a homeomorphism
compatible with the two inclusions. -/
theorem exists_gluedFrom_separate {S₁ S₂ F₁ F₂ : Type u} [TopologicalSpace S₁]
    [TopologicalSpace S₂] [Fintype F₁] [Fintype F₂] {E₁ E₂ : Type w}
    (T₁ : IdealTriangulation S₁ F₁ E₁) (T₂ : IdealTriangulation S₂ F₂ E₂) {e₁ : E₁} {e₂ : E₂}
    (h₁ : T₁.IsBoundaryEdge e₁) (h₂ : T₂.IsBoundaryEdge e₂) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (E : Type w)
      (T : IdealTriangulation S (F₁ ⊕ F₂) E) (G : Gluing T₁ T₂ T) (D : GluedFrom.{u, u, w} T),
      D = GluedFrom.separate G ∧ G.edge₁ = e₁ ∧ G.edge₂ = e₂ ∧
        ∀ (S' F' : Type u) [TopologicalSpace S'] [Fintype F'] (E' : Type w)
          (T' : IdealTriangulation S' F' E') (G' : Gluing T₁ T₂ T'),
          G'.edge₁ = e₁ → G'.edge₂ = e₂ →
            ∃ φ : S ≃ₜ S', (∀ x, φ (G.map₁ x) = G'.map₁ x) ∧
              ∀ y, φ (G.map₂ y) = G'.map₂ y := by
  obtain ⟨S, _, E, T, G, hG₁, hG₂⟩ := GluingSanity.exists_gluing T₁ T₂ h₁ h₂
  refine ⟨S, ‹_›, E, T, G, .separate G, rfl, hG₁, hG₂, ?_⟩
  intro S' F' _ _ E' T' G' h₁' h₂'
  exact GluingSanity.exists_homeomorph_of_edge_eq G G' (h₁'.trans hG₁.symm) (h₂'.trans hG₂.symm)

/-- Two different boundary edges of a triangulated surface give a glued triangulation, glued from
that surface along these edges, and the glued surface is unique up to a homeomorphism compatible
with the quotient maps. -/
theorem exists_gluedFrom_single {S₁ F₁ : Type u} [TopologicalSpace S₁] [Fintype F₁] {E₁ : Type w}
    (T₁ : IdealTriangulation S₁ F₁ E₁) {e₁ e₂ : E₁} (hne : e₁ ≠ e₂)
    (h₁ : T₁.IsBoundaryEdge e₁) (h₂ : T₁.IsBoundaryEdge e₂) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (E : Type w) (T : IdealTriangulation S F₁ E)
      (G : SelfGluing T₁ T) (D : GluedFrom.{u, u, w} T),
      D = GluedFrom.single G ∧ G.edge₁ = e₁ ∧ G.edge₂ = e₂ ∧
        ∀ (S' F' : Type u) [TopologicalSpace S'] [Fintype F'] (E' : Type w)
          (T' : IdealTriangulation S' F' E') (G' : SelfGluing T₁ T'),
          G'.edge₁ = e₁ → G'.edge₂ = e₂ → ∃ φ : S ≃ₜ S', ∀ x, φ (G.map x) = G'.map x := by
  obtain ⟨S, _, E, T, G, hG₁, hG₂⟩ := SelfGluingSanity.exists_selfGluing T₁ hne h₁ h₂
  refine ⟨S, ‹_›, E, T, G, .single G, rfl, hG₁, hG₂, ?_⟩
  intro S' F' _ _ E' T' G' h₁' h₂'
  exact SelfGluingSanity.exists_homeomorph_of_edge_eq G G' (h₁'.trans hG₁.symm)
    (h₂'.trans hG₂.symm)

/-- The triangle with two sides glued is glued from the triangle, along two edges of one face. -/
theorem nonempty_gluedFrom_monogon : Nonempty (GluedFrom monogon) :=
  ⟨.single monogonSelfGluing⟩

/-- The square is glued from two triangles as separate surfaces, and also from their disjoint
union as one surface; the once-punctured torus is glued from the punctured annulus. -/
theorem nonempty_gluedFrom_square_torus :
    Nonempty (GluedFrom square) ∧ Nonempty (GluedFrom torus) ∧
      ∃ D D' : GluedFrom square,
        D = .separate squareGluing ∧ D' = .single twoTrianglesSelfGluing ∧ D ≠ D' :=
  ⟨⟨.separate squareGluing⟩, ⟨.single torusSelfGluing⟩, .separate squareGluing,
    .single twoTrianglesSelfGluing, rfl, rfl, fun h => nomatch h⟩

/-- A single triangle is glued from nothing: gluing keeps the faces and removes an edge. -/
theorem isEmpty_gluedFrom_triangle : IsEmpty (GluedFrom triangle) := by
  refine ⟨fun D => ?_⟩
  cases D with
  | @separate S₁ S₂ _ _ F₁ F₂ _ _ E₁ E₂ T₁ T₂ G =>
    have : Nonempty F₁ := ⟨G.isBoundaryEdge₁.exists.choose.1⟩
    have : Nonempty F₂ := ⟨G.isBoundaryEdge₂.exists.choose.1⟩
    have h := GluingSanity.card_face G
    have h1 : 0 < Nat.card F₁ := Nat.card_pos
    have h2 : 0 < Nat.card F₂ := Nat.card_pos
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h h1 h2
    omega
  | @single S₁ _ F₁ _ E₁ T₁ G =>
    have hf := SelfGluingSanity.card_face G
    have he := SelfGluingSanity.card_edge G
    have hle : Nat.card E₁ ≤ Nat.card (F₁ × Fin 3) :=
      Nat.card_le_card_of_surjective (fun p : F₁ × Fin 3 => T₁.side p.1 p.2) fun e => by
        obtain ⟨f, k, h⟩ := T₁.side_surjective e
        exact ⟨(f, k), h⟩
    rw [Nat.card_prod, ← hf] at hle
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hle he
    omega

/-- The once-punctured torus is not glued from two separate surfaces: each of its two faces has
three different edges, so each piece would have three edges. -/
theorem torus_gluedFrom_single (D : GluedFrom torus) :
    ∃ (S₁ : Type) (_ : TopologicalSpace S₁) (F₁ : Type) (_ : Fintype F₁) (E₁ : Type)
      (T₁ : IdealTriangulation S₁ F₁ E₁) (G : SelfGluing T₁ torus), D = .single G := by
  cases D with
  | @separate S₁ S₂ _ _ F₁ F₂ _ _ E₁ E₂ T₁ T₂ G =>
    exfalso
    have h := GluingSanity.card_edge G
    have := GluingSanity.finite_edge T₁
    have := GluingSanity.finite_edge T₂
    obtain ⟨⟨f₁, -⟩, -⟩ := G.isBoundaryEdge₁.exists
    obtain ⟨⟨f₂, -⟩, -⟩ := G.isBoundaryEdge₂.exists
    have h1 : Nat.card (Fin 3) ≤ Nat.card E₁ :=
      Nat.card_le_card_of_injective (T₁.side f₁) fun k l hkl => by
        have e : torus.side (G.faceMap₁ f₁) k = torus.side (G.faceMap₁ f₁) l := by
          rw [G.side_faceMap₁, G.side_faceMap₁, hkl]
        exact e
    have h2 : Nat.card (Fin 3) ≤ Nat.card E₂ :=
      Nat.card_le_card_of_injective (T₂.side f₂) fun k l hkl => by
        have e : torus.side (G.faceMap₂ f₂) k = torus.side (G.faceMap₂ f₂) l := by
          rw [G.side_faceMap₂, G.side_faceMap₂, hkl]
        exact e
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h h1 h2
    omega
  | @single S₁ t F₁ i E₁ T₁ G => exact ⟨S₁, t, F₁, i, E₁, T₁, G, rfl⟩

end GluedFromData

end Surface.IdealTriangulation.BalancedEmbeddingSanity
