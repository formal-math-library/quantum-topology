/-
Dotted curls in the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.TwoCategory

/-!
# Dotted curls

In the 2-category `U` of Khovanov and Lauda an upward strand `E_i` can cross itself and make a loop
on one of its two sides.  These curls, with dots on the loop, are the pair
`Published3.KacMoody.dottedCurls` of endomorphisms of `E_i`.
-/

universe u v w

open PresentedBicategory KacMoody

namespace Published3.KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- The **dotted curls** on an upward strand `E_i` with the region `lam` on its right, two
endomorphisms of `E_i`: the curl with its loop on the right of the strand and the curl with its loop
on the left.  A curl is made of a cup next to the strand, the crossing of the two upward strands and
a cap.  The loop carries `m` dots between the cup and the crossing and `n` dots between the crossing
and the cap.

See more: lauda-categorification-quantum-sl2 p.35
Convention: in `KacMoody.U` for any `Q` and bubble parameters `c`, with its generating cups and caps; the source has `sl₂` and all dots of the loop in one place (`m = 0` or `n = 0`). -/
def dottedCurls (i : I) (lam : X) (m n : ℕ) :
    (U.E k α h Q c i lam (lam + α i) rfl ⟶ U.E k α h Q c i lam (lam + α i) rfl) ×
      (U.E k α h Q c i lam (lam + α i) rfl ⟶ U.E k α h Q c i lam (lam + α i) rfl) :=
  (cell _ _ (gen k α lam [(1, i)] (Gen.lunit i) [] *
        gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ m * gen k α lam [] (Gen.cross i i) [(-1, i)] *
        gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ n * gen k α lam [(1, i)] (Gen.counit i) [])
      (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
        (gen_lunit_mem_cells lam [(1, i)] i [])
        (pow_mem_cells (gen_dot_mem_cells lam [(1, i)] i [(-1, i)]) m))
        (gen_cross_mem_cells lam [] i i [(-1, i)]))
        (pow_mem_cells (gen_dot_mem_cells lam [(1, i)] i [(-1, i)]) n))
        (gen_counit_mem_cells lam [(1, i)] i [])),
    cell _ _ (gen k α lam [] (Gen.unit i) [(1, i)] *
        gen k α lam [(-1, i)] (Gen.dot i) [(1, i)] ^ m * gen k α lam [(-1, i)] (Gen.cross i i) [] *
        gen k α lam [(-1, i)] (Gen.dot i) [(1, i)] ^ n * gen k α lam [] (Gen.lcounit i) [(1, i)])
      (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
        (gen_unit_mem_cells lam [] i [(1, i)])
        (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i [(1, i)]) m))
        (gen_cross_mem_cells lam [(-1, i)] i i []))
        (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i [(1, i)]) n))
        (gen_lcounit_mem_cells lam [] i [(1, i)])))

end Published3.KacMoody
