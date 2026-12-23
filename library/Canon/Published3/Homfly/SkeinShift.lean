import Canon.Homfly.SkeinAlgebra
import Canon.Published3.Braid.Shift

/-!
# Inclusions of skein algebras of braids

A tangle on some neighbouring strands is extended by trivial strings on the other strands. For the
HOMFLY skein algebras `H_k` of braids this gives an inclusion `H_k → H_N` for every block of `k`
neighbouring strands among `N`.

## Main definitions

* `Published3.Homfly.skeinShift`: the inclusion of skein algebras.
-/

namespace Published3.Homfly

open _root_.Homfly

/-- For `o + k ≤ N` the inclusion `H_k → H_N` of the HOMFLY skein algebra of braids on the strands
`o + 1, …, o + k` in the one on `N` strands: the algebra homomorphism that extends a braid on these
strands by trivial strings on the other ones. It raises the index of every generator `σ i` by `o`.

See more: aiston-morton-idempotents-hecke p.16
Convention: of the inclusions for all subdiscs, those for `k` neighbouring points on a line; the skein algebra is taken in its presentation by braids, with generators numbered from 0. -/
noncomputable def skeinShift {R : Type*} [CommRing R] (t x : R) {k N : ℕ} (o : ℕ) (h : o + k ≤ N) :
    SkeinAlgebra R t x k →ₐ[R] SkeinAlgebra R t x N :=
  RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R (SkeinAlgebra R t x N) (Braid.BraidGroup k)
    ((SkeinAlgebra.ofBraid t x).comp (Braid.shift o h)), by
      rintro _ _ ⟨i, rfl, rfl⟩
      have hs : Braid.shift o h (Braid.BraidGroup.σ i) =
          Braid.BraidGroup.σ ⟨o + i.val, by omega⟩ := Braid.BraidGroup.shiftHom_σ o h i
      have e := RingQuot.mkAlgHom_rel R (s := skeinRel R t x N) ⟨⟨o + i.val, by omega⟩, rfl, rfl⟩
      simp only [map_sub, map_smul, MonoidAlgebra.lift_of, MonoidHom.comp_apply, map_inv, hs,
        map_one] at e ⊢
      exact e⟩

end Published3.Homfly
