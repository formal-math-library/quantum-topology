/-
Tests for the threaded basis of the skein algebra of the torus.
-/
import Canon.Published2.TorusSkein.ThreadedBasis
import Canon.Skein.SolidTorus
import Canon.Skein.TorusGenerators

/-!
# Tests for the threaded basis

The members of the basis, the coordinates of a product of two curves and of the threaded curves that
are not listed, and the images of the members in the quantum torus.  Over the integers the threaded
curves alone, without the empty link, do not span.
-/

namespace Published2.TorusSkeinSanity

open TorusSkein

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Value. The member without a pair is the class of the empty link. -/
theorem threadedBasis_none : threadedBasis R A none = 1 :=
  Module.Basis.mk_apply ..

/-- Value. The member of a listed pair is its threaded curve. -/
theorem threadedBasis_some (v : {v : ℤ × ℤ // 0 < v.1 ∨ v.1 = 0 ∧ 0 < v.2}) :
    threadedBasis R A (some v) = Skein.torusThreaded R A v :=
  Module.Basis.mk_apply ..

/-- Value. The generators `x`, `y` and `z` of the skein algebra, the curves of slopes `(0, 1)`,
`(1, 0)` and `(1, 1)`, are members of the basis. -/
theorem threadedBasis_generators :
    threadedBasis R A (some ⟨(0, 1), Or.inr ⟨rfl, one_pos⟩⟩) = Skein.torusX R A ∧
      threadedBasis R A (some ⟨(1, 0), Or.inl one_pos⟩) = Skein.torusY R A ∧
      threadedBasis R A (some ⟨(1, 1), Or.inl one_pos⟩) = Skein.torusZ R A := by
  refine ⟨(threadedBasis_some ..).trans ?_, (threadedBasis_some ..).trans ?_,
    (threadedBasis_some ..).trans ?_⟩
  · exact Skein.torusThreaded_of_isCoprime R A isCoprime_one_right
  · exact Skein.torusThreaded_of_isCoprime R A isCoprime_one_left
  · exact Skein.torusThreaded_of_isCoprime R A isCoprime_one_left

/-- Property. Every threaded curve of a nonzero pair is a member of the basis: the pairs are listed
up to sign. -/
theorem exists_threadedBasis_eq {v : ℤ × ℤ} (hv : v ≠ 0) :
    ∃ w, threadedBasis R A (some w) = Skein.torusThreaded R A v := by
  rcases Skein.TorusProductToSum.eq_zero_or_isRep_or_isRep_neg v with h | h | h
  · exact absurd h hv
  · exact ⟨⟨v, h⟩, threadedBasis_some ..⟩
  · exact ⟨⟨-v, h⟩, (threadedBasis_some ..).trans (Skein.torusThreaded_neg R A v)⟩

/-- Value. The coordinates of the product of the curves of slopes `(1, 0)` and `(0, 1)`, which cross
once: `A` at the curve of slope `(1, 1)` and `A⁻¹` at that of slope `(1, -1)`. -/
theorem repr_torusY_mul_torusX :
    (threadedBasis R A).repr (Skein.torusY R A * Skein.torusX R A) =
      Finsupp.single (some ⟨(1, 1), Or.inl one_pos⟩) (A : R) +
        Finsupp.single (some ⟨(1, -1), Or.inl one_pos⟩) ((A⁻¹ : Rˣ) : R) := by
  have h := Skein.torusThreaded_mul_eq R A 1 0 0 1
  rw [Skein.torusThreaded_of_isCoprime R A isCoprime_one_left,
    Skein.torusThreaded_of_isCoprime R A isCoprime_one_right] at h
  norm_num at h
  have h' : Skein.torusY R A * Skein.torusX R A = _ := h
  rw [h', map_add, map_smul, map_smul,
    ← threadedBasis_some R A ⟨(1, 1), Or.inl one_pos⟩,
    ← threadedBasis_some R A ⟨(1, -1), Or.inl one_pos⟩, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one]

/-- Link. The isomorphism of Frohman and Gelca onto the symmetric part of the quantum torus sends
the member of the pair `v` to `e v + e (-v)`. -/
theorem torusIdentification_threadedBasis (v : {v : ℤ × ℤ // 0 < v.1 ∨ v.1 = 0 ∧ 0 < v.2}) :
    Skein.torusIdentification R A (threadedBasis R A (some v)) =
      Skein.QuantumTorus.threaded A Skein.detForm v :=
  (congrArg _ (threadedBasis_some R A v)).trans
    (Skein.torusIdentification_torusThreaded R A v.1.1 v.1.2)

/-- Non-example. Over the integers the threaded curves of all pairs, `(0, 0)_T = 2` included, do not
span the skein algebra: the empty link is no combination of them. -/
theorem one_notMem_span_torusThreaded (A : ℤˣ) :
    (1 : Skein.SkeinAlgebra Surface.torusOrientation ℤ A) ∉
      Submodule.span ℤ (Set.range (Skein.torusThreaded ℤ A)) := by
  intro h
  have key : ∀ x ∈ Submodule.span ℤ (Set.range (Skein.torusThreaded ℤ A)),
      (2 : ℤ) ∣ (threadedBasis ℤ A).repr x none := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      rcases eq_or_ne v 0 with rfl | hv
      · have h2 : Skein.torusThreaded ℤ A 0 = (2 : ℤ) • threadedBasis ℤ A none := by
          rw [(Skein.torusThreaded_isThreadedFamily ℤ A).1, threadedBasis_none, two_zsmul,
            one_add_one_eq_two]
        rw [h2, map_smul, Module.Basis.repr_self]
        simp
      · obtain ⟨w, hw⟩ := exists_threadedBasis_eq ℤ A hv
        rw [← hw, Module.Basis.repr_self]
        simp
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, Finsupp.add_apply]
      exact dvd_add hx hy
    | smul a x _ hx =>
      rw [map_smul, Finsupp.smul_apply]
      exact hx.mul_left a
  have h1 := key 1 h
  rw [← threadedBasis_none ℤ A, Module.Basis.repr_self, Finsupp.single_eq_same] at h1
  norm_num at h1

end Published2.TorusSkeinSanity
