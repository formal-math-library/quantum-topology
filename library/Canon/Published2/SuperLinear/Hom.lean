/-
The homogeneous linear maps between super vector spaces.
-/
import Canon.LinearAlgebra.SuperVectorSpace.Decomposition
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# Homogeneous linear maps

A linear map between super vector spaces has degree `q` when it sends the part of degree `i` into
the part of degree `i + q`.  Every linear map is the sum of an even and an odd one, so the linear
maps form a super vector space.

## Main definitions

* `Published2.SuperLinear.homPart 𝒱 𝒲 q`: the linear maps of degree `q`.
* `Published2.SuperLinear.homSpace S T`: the super vector space of linear maps.
-/

namespace Published2.SuperLinear

/-- The linear maps of degree `q` between two modules with parts `𝒱 i` and `𝒲 i`: those that send
`𝒱 i` into `𝒲 (i + q)` for every `i`.  For `q = 0` these are the even linear maps and for `q = 1`
the odd ones.

See more: cdm-vassiliev-book p.470
Convention: over any commutative ring and for maps between two modules; the endomorphisms of the source are the case of equal families. -/
def homPart {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (𝒱 : ZMod 2 → Submodule R V) (𝒲 : ZMod 2 → Submodule R W) (q : ZMod 2) :
    Submodule R (V →ₗ[R] W) where
  carrier := {f | ∀ i, ∀ x ∈ 𝒱 i, f x ∈ 𝒲 (i + q)}
  add_mem' := fun hf hg i x hx => add_mem (hf i x hx) (hg i x hx)
  zero_mem' := fun _ _ _ => zero_mem _
  smul_mem' := fun c _ hf i x hx => Submodule.smul_mem _ c (hf i x hx)

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private lemma isCompl_homPart (S : SuperVectorSpace K V) (T : SuperVectorSpace K W) :
    IsCompl (homPart S.part T.part 0) (homPart S.part T.part 1) := by
  have two : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨Submodule.disjoint_def.2 fun f h0 h1 => LinearMap.ext fun x => ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun f => ?_⟩
  · obtain ⟨x0, x1, hx0, hx1, rfl⟩ :=
      Submodule.codisjoint_iff_exists_add_eq.1 S.isCompl.codisjoint x
    have hdis := Submodule.disjoint_def.1 T.isCompl.disjoint
    rw [map_add, hdis (f x0) (h0 0 x0 hx0) (h1 0 x0 hx0),
      hdis (f x1) (by simpa [h11] using h1 1 x1 hx1) (by simpa using h0 1 x1 hx1), add_zero,
      LinearMap.zero_apply]
  · let p0 := (S.part 0).projection (S.part 1) S.isCompl
    let p1 := (S.part 1).projection (S.part 0) S.isCompl.symm
    let q0 := (T.part 0).projection (T.part 1) T.isCompl
    let q1 := (T.part 1).projection (T.part 0) T.isCompl.symm
    refine ⟨q0 ∘ₗ f ∘ₗ p0 + q1 ∘ₗ f ∘ₗ p1, q1 ∘ₗ f ∘ₗ p0 + q0 ∘ₗ f ∘ₗ p1, ?_, ?_, ?_⟩
    · intro i x hx
      rcases two i with rfl | rfl
      · simp [p0, p1, q0, Submodule.projection_apply_of_mem_left _ hx,
          Submodule.projection_apply_of_mem_right _ hx]
      · simp [p0, p1, q1, Submodule.projection_apply_of_mem_left _ hx,
          Submodule.projection_apply_of_mem_right _ hx]
    · intro i x hx
      rcases two i with rfl | rfl
      · simp [p0, p1, q1, Submodule.projection_apply_of_mem_left _ hx,
          Submodule.projection_apply_of_mem_right _ hx]
      · simp [p0, p1, q0, h11, Submodule.projection_apply_of_mem_left _ hx,
          Submodule.projection_apply_of_mem_right _ hx]
    · refine LinearMap.ext fun x => ?_
      have hq : ∀ y, q0 y + q1 y = y := Submodule.projection_add_projection_eq_self T.isCompl
      change q0 (f (p0 x)) + q1 (f (p1 x)) + (q1 (f (p0 x)) + q0 (f (p1 x))) = f x
      rw [add_add_add_comm, hq, add_comm (q1 _), hq, ← map_add,
        Submodule.projection_add_projection_eq_self S.isCompl]

/-- The **super vector space of linear maps** between two super vector spaces: its even part
consists of the maps that send even vectors to even ones and odd vectors to odd ones, its odd part
of those that exchange the two kinds.  For equal spaces this is `gl(V)`.

See more: cdm-vassiliev-book p.470
Convention: for maps between two spaces; the endomorphisms of the source are the case of equal spaces. -/
def homSpace (S : SuperVectorSpace K V) (T : SuperVectorSpace K W) :
    SuperVectorSpace K (V →ₗ[K] W) where
  part := homPart S.part T.part
  isCompl := isCompl_homPart S T

end Published2.SuperLinear
