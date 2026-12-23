import Canon.LieSuper.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Quotients of Lie superalgebras

The quotient of a Lie superalgebra by an ideal is a Lie superalgebra.  An example is `psl(n|n)`, the
quotient of `sl(n|n)` by the scalar matrices.
-/

namespace Published2.LieSuper

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L} {I : Submodule R L}

/-- The bracket of an element of an ideal with any element lies in the ideal. -/
private theorem bracket_mem_left (hI : g.IsIdeal I) {x : L} (hx : x ∈ I) (y : L) :
    g.bracket x y ∈ I := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (hI.1 hx)
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    Submodule.mem_sup.1 (g.isCompl.sup_eq_top ▸ Submodule.mem_top (x := y))
  have h : ∀ i j (x y : L), x ∈ I ⊓ g.part i → y ∈ g.part j → g.bracket x y ∈ I :=
    fun i j x y hx hy => by
      rw [g.bracket_skew i j x y hx.2 hy]
      exact I.neg_mem (I.smul_mem _ (hI.2 y x hx.1))
  simp only [map_add, LinearMap.add_apply]
  exact I.add_mem (I.add_mem (h 0 0 u a hu ha) (h 1 0 v a hv ha))
    (I.add_mem (h 0 1 u b hu hb) (h 1 1 v b hv hb))

/-- The **quotient** `g / I` of a Lie superalgebra `g` by an ideal `I`: the quotient module with the
images of the even and of the odd part of `g`, in which the bracket of the classes of `x` and `y` is
the class of `[x, y]`.

See more: standard textbooks -/
def quotient (g : LieSuperalgebraB R L) (I : Submodule R L) (hI : g.IsIdeal I) :
    LieSuperalgebraB R (L ⧸ I) where
  part i := (g.part i).map I.mkQ
  isCompl := by
    refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hI.1 ((Submodule.Quotient.eq I).1 hab))
      have h : a + u = b - v := eq_sub_of_add_eq (by rw [add_assoc, huv, add_sub_cancel])
      have h0 : a + u = 0 := Submodule.disjoint_def.1 g.isCompl.disjoint _
        ((g.part 0).add_mem ha hu.2) (h ▸ (g.part 1).sub_mem hb hv.2)
      exact (Submodule.Quotient.mk_eq_zero I).2 (eq_neg_of_add_eq_zero_left h0 ▸ I.neg_mem hu.1)
    · rw [← Submodule.map_sup, g.isCompl.sup_eq_top, Submodule.map_top, Submodule.range_mkQ]
  bracket := I.liftQ (I.liftQ (g.bracket.compr₂ I.mkQ).flip fun y hy => LinearMap.ext fun x =>
      (Submodule.Quotient.mk_eq_zero I).2 (hI.2 x y hy)).flip fun x hx =>
    Submodule.linearMap_qext _ <| LinearMap.ext fun y =>
      (Submodule.Quotient.mk_eq_zero I).2 (bracket_mem_left hI hx y)
  bracket_mem := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, g.bracket_mem i j x y hx hy, rfl⟩
  bracket_skew := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact congrArg I.mkQ (g.bracket_skew i j x y hx hy)
  jacobi := by
    rintro i j k _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact congrArg I.mkQ (g.jacobi i j k x y z hx hy hz)

end Published2.LieSuper
