/-
The action of extended mapping classes on the fundamental group by outer automorphisms.
-/
import Canon.Geometry.Manifold.GeometricStructure.Basic
import Canon.Lemmas.FundamentalGroup.HomeomorphAut
import Canon.Surface.ExtendedMappingClassGroup

/-!
# The outer action of mapping classes on the fundamental group

Let `X` be a path-connected space, in the applications a closed surface.  A
homeomorphism `f` and a path `γ` from a base point `x` to `f x` give an automorphism of
`π₁(X, x)`; its class modulo inner automorphisms sees neither the path nor a change of `f` by an
isotopy, and this is the Dehn–Nielsen–Baer homomorphism.

## Main definitions

* `Homeomorph.MappingClassGroup.toOuterMulAut x`: the homomorphism to `Out(π₁(X, x))`.
-/

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X]

variable [PathConnectedSpace X] (x : X)

/-- The outer class of the automorphism that a homeomorphism induces along any path from the
image of the base point back to it. -/
theorem toOuterMulAut_eq_mk (f : X ≃ₜ X) (γ : Path (f x) x) :
    f.toOuterMulAut x = QuotientGroup.mk (f.mulAutFundamentalGroup γ) := by
  have h : ∀ c : FundamentalGroup.Concat X x,
      (QuotientGroup.mk (MulAut.conj c) : OuterMulAut (FundamentalGroup.Concat X x)) = 1 :=
    fun c => (QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.2 ⟨c, rfl⟩)
  rw [Homeomorph.toOuterMulAut, f.mulAutFundamentalGroup_change_path _ γ, QuotientGroup.mk_mul,
    h, one_mul]

/-- The outer class of a composite is the product of the outer classes. -/
theorem toOuterMulAut_mul (f g : X ≃ₜ X) :
    (f * g).toOuterMulAut x = f.toOuterMulAut x * g.toOuterMulAut x := by
  rw [toOuterMulAut_eq_mk x f (PathConnectedSpace.somePath _ _),
    toOuterMulAut_eq_mk x g (PathConnectedSpace.somePath _ _), ← QuotientGroup.mk_mul,
    ← mulAutFundamentalGroup_comp]
  exact toOuterMulAut_eq_mk x _ _

/-- The outer class of the identity is trivial. -/
theorem toOuterMulAut_one : (1 : X ≃ₜ X).toOuterMulAut x = 1 :=
  mul_eq_left.1 (by rw [← toOuterMulAut_mul, one_mul])

/-- Isotopic homeomorphisms have one outer class. -/
theorem toOuterMulAut_of_isotopicThrough {f g : X ≃ₜ X} (h : IsotopicThrough ⊤ f g) :
    f.toOuterMulAut x = g.toOuterMulAut x := by
  obtain ⟨F, h0, h1, -⟩ := isotopicThrough_iff.1 h
  let H : ContinuousMap.Homotopy (f : C(X, X)) (g : C(X, X)) :=
    { toContinuousMap := F, map_zero_left := h0, map_one_left := h1 }
  rw [toOuterMulAut_eq_mk x g (PathConnectedSpace.somePath _ _),
    ← mulAutFundamentalGroup_of_homotopy H, ← toOuterMulAut_eq_mk]

/-- The Dehn–Nielsen–Baer homomorphism: a mapping class acts on the fundamental group at `x`,
the class of `f` as the automorphism `a ↦ γ · (f ∘ a) · γ⁻¹` for a path `γ` from `x` to `f x`,
taken modulo inner automorphisms.  Neither the path nor the choice of `f` in its class matters.

See more: wang-dehn-nielsen-baer p.2
Convention: stated for any path-connected space; loops of `FundamentalGroup.Concat` multiply in the order of concatenation. -/
noncomputable def MappingClassGroup.toOuterMulAut :
    MappingClassGroup X →* OuterMulAut (FundamentalGroup.Concat X x) :=
  QuotientGroup.lift _
    (MonoidHom.mk' (fun f => QuotientGroup.mk
        ((f : X ≃ₜ X).mulAutFundamentalGroup (PathConnectedSpace.somePath ((f : X ≃ₜ X) x) x)))
      fun f g => toOuterMulAut_mul x f g)
    fun _ hf => (toOuterMulAut_of_isotopicThrough x hf).trans (toOuterMulAut_one x)

end Homeomorph
