/-
Lie superalgebras in associative superalgebras.
-/
import Canon.Lemmas.LieSuper.SuperBracket
import Canon.Lemmas.LieSuper.SuperCenter
import Canon.Published2.LieSuper.Subalgebra

/-!
# Lie superalgebras in associative superalgebras

An associative superalgebra is a Lie superalgebra with the supercommutator as its bracket.  So is
each of its graded subspaces that is closed under the supercommutator; the classical Lie
superalgebras are subspaces of this kind in the superalgebras of matrices.

## Main definitions

* `Published2.LieSuper.ofSuperalgebra 𝒜`: the Lie superalgebra of an associative superalgebra.
* `Published2.LieSuper.subalgebra g h`: a subalgebra of `g` as a Lie superalgebra.
-/

namespace Published2.LieSuper

section OfSuperalgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The **Lie superalgebra of an associative superalgebra** `A = 𝒜 0 ⊕ 𝒜 1`: the even and odd
elements are those of `A`, and the bracket is the supercommutator, `[x, y] = xy - (-1)^(ij) yx` for
`x` of degree `i` and `y` of degree `j`.

See more: cdm-vassiliev-book p.470; cdm-vassiliev-book p.471 -/
noncomputable def ofSuperalgebra (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] :
    LieSuperalgebraB R A where
  part := 𝒜
  isCompl := (DirectSum.isInternal_submodule_iff_isCompl 𝒜 (i := 0) (j := 1) (by decide)
    (Set.ext fun x => by rcases ZMod.two_eq_zero_or_one x with rfl | rfl <;> simp)).1
    (DirectSum.Decomposition.isInternal 𝒜)
  bracket := _root_.LieSuper.superCommutator 𝒜
  bracket_mem _ _ _ _ hx hy :=
    superBracket_mem (fun _ _ _ _ h h' => SetLike.mul_mem_graded h h')
      (fun _ _ _ _ => _root_.LieSuper.superCommutator_of_mem) hx hy
  bracket_skew _ _ _ _ hx hy :=
    superBracket_skew (fun _ _ _ _ => _root_.LieSuper.superCommutator_of_mem) hx hy
  jacobi _ _ _ _ _ _ hx hy hz :=
    superBracket_jacobi (fun _ _ _ _ h h' => SetLike.mul_mem_graded h h')
      (fun _ _ _ _ => _root_.LieSuper.superCommutator_of_mem) hx hy hz

end OfSuperalgebra

section Subalgebra

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A subalgebra `V` of a Lie superalgebra `g` as a **Lie superalgebra**: the degrees and the bracket
are those of `g`. For the Lie superalgebra of an associative superalgebra, this turns each graded
subspace that is closed under the supercommutator into a Lie superalgebra.

See more: standard notion (Kac, Lie superalgebras, Adv. Math. 26, 1977) -/
def subalgebra (g : LieSuperalgebraB R L) {V : Submodule R L} (h : IsSubalgebra g V) :
    LieSuperalgebraB R V where
  part i := (g.part i).comap V.subtype
  isCompl := by
    constructor
    · rw [Submodule.disjoint_def]
      exact fun x h0 h1 => Subtype.ext (Submodule.disjoint_def.1 g.isCompl.disjoint x h0 h1)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (h.1 x.2)
      rw [show x = (⟨u, hu.1⟩ : V) + ⟨v, hv.1⟩ from Subtype.ext huv.symm]
      exact Submodule.add_mem_sup (T := (g.part 1).comap V.subtype)
        (show (⟨u, hu.1⟩ : V) ∈ (g.part 0).comap V.subtype from hu.2) hv.2
  bracket := LinearMap.mk₂ R (fun x y => ⟨g.bracket x y, h.2 x x.2 y y.2⟩)
    (fun x x' y => Subtype.ext (by simp)) (fun c x y => Subtype.ext (by simp))
    (fun x y y' => Subtype.ext (by simp)) (fun c x y => Subtype.ext (by simp))
  bracket_mem i j x y hx hy := g.bracket_mem i j x y hx hy
  bracket_skew i j x y hx hy := Subtype.ext (g.bracket_skew i j x y hx hy)
  jacobi i j k x y z hx hy hz := Subtype.ext (g.jacobi i j k x y z hx hy hz)

end Subalgebra

end Published2.LieSuper
