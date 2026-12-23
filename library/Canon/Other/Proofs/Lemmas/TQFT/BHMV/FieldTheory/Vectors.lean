import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Assoc
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Units
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction

/-!
# Vectors and maps of the universal construction

For an invariant of closed linked bordisms that depends only on classes and is multiplicative, a
bordism composes vectors, and the space of the empty surface is a line.

## Main definitions

* `Canon.bhmvSpace.evaluate θ y`: the value of vectors on the test `y`;
* `Canon.bhmvSpace.map`: the map of a bordism;
* `Canon.bhmvSpace.unitEquiv`: the space of the empty surface as the scalars.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.bhmvSpace

variable {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  {S T U : ExtendedSurface}

variable (θ) in
/-- The value of vectors on a bordism back to the empty surface. -/
def evaluate (y : LinkedBordism S ExtendedSurface.empty) : bhmvSpace θ S →ₗ[ℂ] ℂ :=
  universalSpace.evaluate y

@[simp]
theorem evaluate_vector (y : LinkedBordism S ExtendedSurface.empty)
    (x : LinkedBordism ExtendedSurface.empty S) : evaluate θ y (vector θ x) = θ (x.comp y) :=
  universalSpace.evaluate_vector y x

/-- Two vectors with the same value on every test are equal. -/
theorem ext_evaluate {v w : bhmvSpace θ S}
    (h : ∀ y : LinkedBordism S ExtendedSurface.empty, evaluate θ y v = evaluate θ y w) : v = w :=
  universalSpace.ext_evaluate h

/-- What holds of the vectors of bordisms and is linear holds of every vector. -/
theorem induction_vector {p : bhmvSpace θ S → Prop} (v : bhmvSpace θ S)
    (h : ∀ x, p (vector θ x)) (zero : p 0) (add : ∀ a b, p a → p b → p (a + b))
    (smul : ∀ (c : ℂ) a, p a → p (c • a)) : p v :=
  Submodule.span_induction (p := fun a _ => p a) (by rintro _ ⟨x, rfl⟩; exact h x) zero
    (fun a b _ _ => add a b) (fun c a _ => smul c a)
    (universalSpace.span_vector.ge (Submodule.mem_top (x := v)))

/-- Two linear maps that agree on the vectors of bordisms are equal. -/
theorem hom_ext {R : Type*} [Semiring R] {σ : ℂ →+* R} {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : bhmvSpace θ S →ₛₗ[σ] M} (h : ∀ x, f (vector θ x) = g (vector θ x)) : f = g :=
  LinearMap.ext_on_range universalSpace.span_vector h

variable (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
    W.IsEquivalent W' → θ W = θ W')

include hθ in
/-- Equivalent bordisms give the same vector. -/
theorem vector_congr {x x' : LinkedBordism ExtendedSurface.empty S} (h : x.IsEquivalent x') :
    vector θ x = vector θ x' :=
  ext_evaluate fun y => by simpa using hθ (h.comp (.refl y))

/-- The map of a linked bordism: it composes vectors. -/
def map (M : LinkedBordism S T) : bhmvSpace θ S →ₗ[ℂ] bhmvSpace θ T :=
  universalSpace.map (fun x => x.comp M) fun y => ⟨M.comp y, fun x => hθ (x.comp_assoc M y)⟩

@[simp]
theorem map_vector (M : LinkedBordism S T) (x : LinkedBordism ExtendedSurface.empty S) :
    map hθ M (vector θ x) = vector θ (x.comp M) :=
  universalSpace.map_vector _ _ x

/-- Equivalent bordisms have equal maps. -/
theorem map_congr {M M' : LinkedBordism S T} (h : M.IsEquivalent M') :
    map hθ M = map hθ M' :=
  hom_ext fun x => by simpa using vector_congr hθ ((LinkedBordism.IsEquivalent.refl x).comp h)

/-- The map of a composite is the composite of the maps. -/
theorem map_comp (M : LinkedBordism S T) (N : LinkedBordism T U) :
    map hθ (M.comp N) = (map hθ N).comp (map hθ M) :=
  hom_ext fun x => by simpa using (vector_congr hθ (x.comp_assoc M N)).symm

/-- The cylinder gives the identity. -/
theorem map_id (S : ExtendedSurface) :
    map hθ (LinkedBordism.cylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (isOrientationPreserving_id S.surface.orientation)) = LinearMap.id :=
  hom_ext fun x => by simpa using vector_congr hθ x.comp_cylinder_refl

variable (hmul : ∀ W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
    θ (W.comp V) = θ W * θ V)
  {E : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty} (hE : θ E = 1)

include hmul hE in
/-- A test with invariant one separates the vectors of the empty surface. -/
theorem bijective_evaluate : Function.Bijective (evaluate θ E) := by
  constructor
  · intro v w h
    refine ext_evaluate fun y => ?_
    have hy : evaluate θ y = θ y • evaluate θ E :=
      hom_ext fun x => by simp [hmul, hE, mul_comm]
    rw [hy, LinearMap.smul_apply, LinearMap.smul_apply, h]
  · intro c
    exact ⟨c • vector θ E, by simp [hmul, hE]⟩

/-- The space of the empty surface is the line: a closed bordism goes to its invariant. -/
def unitEquiv : bhmvSpace θ ExtendedSurface.empty ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (evaluate θ E) (bijective_evaluate hmul hE)

@[simp]
theorem unitEquiv_vector (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) :
    unitEquiv hmul hE (vector θ W) = θ W := by
  simp [unitEquiv, hmul, hE]

/-- The unit of the scalars is the vector of a bordism with invariant one. -/
theorem unitEquiv_symm_one : (unitEquiv hmul hE).symm 1 = vector θ E :=
  (unitEquiv hmul hE).symm_apply_eq.2 (by rw [unitEquiv_vector, hE])

end Canon.bhmvSpace

end
