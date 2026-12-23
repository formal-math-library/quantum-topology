/-
Lusztig's braid operators as substitutions on a free algebra, and the root vectors of a word.
-/
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.BigOperators.Intervals
import Canon.QuantumGroup.Basic
import Canon.QuantumGroup.CartanDatum
import Canon.QuantumGroup.DividedPower
import Canon.QuantumGroup.Uh

/-!
# Braid operators and root vectors

Lusztig's braid group operators `T_i` on a quantized enveloping algebra are given by explicit
values on the generators `E_j`, `F_j`, `K_j`.  In this file these values are read as a
substitution on the free algebra on symbols for `E_j`, `F_j`, `K_j` and `K_j⁻¹`; nothing has to be
verified for that.  The root vectors `E_γ`, `F_γ` attached to a word `w` in the simple reflections
are the values at the generators of the quantized enveloping algebra of the iterated
substitutions applied to a symbol.

## Main definitions

* `QuantumGroup.braidSubst k v C i`: the substitution `T_i` on the free algebra.
* `QuantumGroup.rootVectorE v C e f g ginv w r`, `QuantumGroup.rootVectorF v C e f g ginv w r`:
  the values of `T_(w_0) ⋯ T_(w_(r-1)) (E_(w_r))` and of `T_(w_0) ⋯ T_(w_(r-1)) (F_(w_r))` at
  four families of elements of an algebra, which stand for `E_j`, `F_j`, `K_j`, `K_j⁻¹`.
* `QuantumGroup.Uq.posRootVector k q C w r`, `QuantumGroup.Uq.negRootVector k q C w r`: the root
  vectors `E_γ`, `F_γ` of `U_q(𝔤)`, the values at its generators.
* `QuantumGroup.UhB.posRootVector k C t w r`, `QuantumGroup.UhB.negRootVector k C t w r`: the root
  vectors `E_γ`, `F_γ` of the `h`-adic algebra `U_h(𝔤)`, the values at its generators.
* `QuantumGroup.UhB.posRootVectorInv k C t w r`, `QuantumGroup.UhB.negRootVectorInv k C t w r`:
  the root vectors of `U_h(𝔤)` for the inverse parameter, the values at `E_j`, `F_j`, `K_j⁻¹`,
  `K_j` of the substitutions at `e^{-t h}`.
-/

namespace QuantumGroup

variable {I : Type*} [DecidableEq I]

/-- The values of Lusztig's braid operator `T_i` (his `T''_{i,1}`) on the generators, read as a
substitution on the free algebra on four families of symbols indexed by `I`, standing in this
order for `E_j`, `F_j`, `K_j` and `K_j⁻¹`.  With `v_i = v ^ (d i)`, `r = -a i j` and the divided
powers `x^(n) = x^n / [n]_(v_i)!` it sends

* `E_i ↦ -F_i K_i` and `F_i ↦ -K_i⁻¹ E_i`;
* `E_j ↦ ∑_{s=0}^{r} (-1)^s v_i^(-s) E_i^(r-s) E_j E_i^(s)` for `j ≠ i`;
* `F_j ↦ ∑_{s=0}^{r} (-1)^s v_i^s F_i^(s) F_j F_i^(r-s)` for `j ≠ i`;
* `K_j ↦ K_j K_i^(-a i j)` and `K_j⁻¹ ↦ K_j⁻¹ K_i^(a i j)`, for all `j`.

No relation between the symbols is used, so this is an algebra endomorphism of the free algebra
for every Cartan datum and every unit `v` of a commutative ring `k`; the operator `T_i` of a
quantized enveloping algebra is the algebra map with these values on its generators.  The values
are those of `T_i` itself, not of its inverse nor of the other variants; divided powers are those
of `dividedPowerB`, zero when the quantum factorial is not a unit of `k`; a negative power of `K_i`
is a power of the symbol for `K_i⁻¹`. -/
noncomputable def braidSubst (k : Type*) [CommRing k] (v : kˣ) (C : CartanDatum I) (i : I) :
    FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) →ₐ[k] FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) :=
  FreeAlgebra.lift k (Sum.elim
    (fun j => if j = i then
        -(FreeAlgebra.ι k (Sum.inr (Sum.inl i)) * FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i))))
      else ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : k) ^ s * (((v ^ C.d i) ^ (-(s : ℤ)) : kˣ) : k)) •
          (dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inl i)) ((-C.cartan i j).toNat - s) *
            FreeAlgebra.ι k (Sum.inl j) *
            dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inl i)) s))
    (Sum.elim
      (fun j => if j = i then
          -(FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr i))) * FreeAlgebra.ι k (Sum.inl i))
        else ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
          ((-1 : k) ^ s * (((v ^ C.d i) ^ (s : ℤ) : kˣ) : k)) •
            (dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inr (Sum.inl i))) s *
              FreeAlgebra.ι k (Sum.inr (Sum.inl j)) *
              dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inr (Sum.inl i)))
                ((-C.cartan i j).toNat - s)))
      (Sum.elim
        (fun j => FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))) *
          FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i))) ^ (-C.cartan i j).toNat *
          FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr i))) ^ (C.cartan i j).toNat)
        (fun j => FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))) *
          FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr i))) ^ (-C.cartan i j).toNat *
          FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i))) ^ (C.cartan i j).toNat))))

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- The value at four families `e`, `f`, `g`, `ginv` of elements of an algebra `B` of the symbol
`E_(w_r)` after the substitutions `braidSubst` of the letters of the word `w` before position
`r`, the substitution of the first letter being applied last: the image of
`T_(w_0) T_(w_1) ⋯ T_(w_(r-1)) (E_(w_r))` under the algebra map from the free algebra to `B` that
sends the symbols for `E_j`, `F_j`, `K_j`, `K_j⁻¹` to `e j`, `f j`, `g j`, `ginv j`.  Only the
letters before position `r` act; at `r = 0` the value is `e w_0`.  The root vectors `E_γ` of
`U_q(𝔤)` and of `U_h(𝔤)` are its values at their generators. -/
noncomputable def rootVectorE (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B) (w : List I)
    (r : Fin w.length) : B :=
  FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
    ((w.take r).foldr (fun i x => braidSubst k v C i x) (FreeAlgebra.ι k (Sum.inl (w.get r))))

/-- The value at four families `e`, `f`, `g`, `ginv` of elements of an algebra `B` of the symbol
`F_(w_r)` after the substitutions `braidSubst` of the letters of the word `w` before position
`r`, the substitution of the first letter being applied last: the image of
`T_(w_0) T_(w_1) ⋯ T_(w_(r-1)) (F_(w_r))` under the algebra map from the free algebra to `B` that
sends the symbols for `E_j`, `F_j`, `K_j`, `K_j⁻¹` to `e j`, `f j`, `g j`, `ginv j`.  At `r = 0`
the value is `f w_0`.  The root vectors `F_γ` of `U_q(𝔤)` and of `U_h(𝔤)` are its values at
their generators. -/
noncomputable def rootVectorF (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B) (w : List I)
    (r : Fin w.length) : B :=
  FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
    ((w.take r).foldr (fun i x => braidSubst k v C i x)
      (FreeAlgebra.ι k (Sum.inr (Sum.inl (w.get r)))))

/-- The root vector `E_γ = T_(w_0) T_(w_1) ⋯ T_(w_(r-1)) (E_(w_r))` of the quantized enveloping
algebra `U_q(𝔤)` with torus part indexed by the root lattice, attached to position `r` of a word
`w` in the simple reflections, where `γ = s_(w_0) ⋯ s_(w_(r-1)) (α_(w_r))`: the value at the
generators `E_j`, `F_j`, `K_j = K_(α_j)` and `K_j⁻¹ = K_(-α_j)` of `U_q(𝔤)` of the symbol
`E_(w_r)` after the substitutions `braidSubst` at `v = q` of the letters before position `r`.
Only these letters act; at `r = 0` it is the generator `E_(w_0)`.

See more: garoufalidis-le-q-holonomic p.27
See more: habiro-le-unified-simple-lie p.41
Convention: the `T_i` are Lusztig's `T''_{i,1}`, applied by their values on generators before passing to `U_q`: the values of the automorphisms `T_i` of `U_q` where these exist; a divided power in `T_i` is `0` if its quantum factorial vanishes; any word is allowed, the sources take a longest reduced one. -/
noncomputable def Uq.posRootVector (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)
    (w : List I) (r : Fin w.length) : Uq k q (RootDatum.rootLattice C) :=
  rootVectorE q C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r

/-- The root vector `F_γ = T_(w_0) T_(w_1) ⋯ T_(w_(r-1)) (F_(w_r))` of the quantized enveloping
algebra `U_q(𝔤)` with torus part indexed by the root lattice, attached to position `r` of a word
`w` in the simple reflections, where `γ = s_(w_0) ⋯ s_(w_(r-1)) (α_(w_r))`: the value at the
generators `E_j`, `F_j`, `K_j = K_(α_j)` and `K_j⁻¹ = K_(-α_j)` of `U_q(𝔤)` of the symbol
`F_(w_r)` after the substitutions `braidSubst` at `v = q` of the letters before position `r`.
Only these letters act; at `r = 0` it is the generator `F_(w_0)`.

See more: garoufalidis-le-q-holonomic p.27
See more: habiro-le-unified-simple-lie p.41
Convention: the `T_i` are Lusztig's `T''_{i,1}`, applied by their values on generators before passing to `U_q`: the values of the automorphisms `T_i` of `U_q` where these exist; a divided power in `T_i` is `0` if its quantum factorial vanishes; any word is allowed, the sources take a longest reduced one. -/
noncomputable def Uq.negRootVector (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)
    (w : List I) (r : Fin w.length) : Uq k q (RootDatum.rootLattice C) :=
  rootVectorF q C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
    (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r

/-- The root vector `E_γ = T_(w_0) T_(w_1) ⋯ T_(w_(r-1)) (E_(w_r))` of the `h`-adic quantized
enveloping algebra `U_h(𝔤)`, attached to position `r` of a word `w` in the simple reflections,
where `γ = s_(w_0) ⋯ s_(w_(r-1)) (α_(w_r))`: the value at the generators `E_j`, `F_j` and at the
exponentials `K_j`, `K_j⁻¹` of `U_h(𝔤)` of the symbol `E_(w_r)` after the substitutions
`braidSubst`, at the parameter `q = e^{t h}` of the algebra, of the letters before position `r`.
Only these letters act; at `r = 0` it is the generator `E_(w_0)`.

See more: habiro-le-unified-simple-lie p.41
Convention: the `T_i` are Lusztig's `T''_{i,1}`, applied by their values on generators before passing to `U_h`; `v = e^{t h}` is the parameter of `UhB`, the source's for `t = 1/2`; divided powers never take their default `0`, quantum factorials being units; any word is allowed, the source takes a longest one. -/
noncomputable def UhB.posRootVector (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
    (t : PowerSeries k) (w : List I) (r : Fin w.length) : UhB k C t :=
  rootVectorE (UhB.q k t) C (UhB.E k C t) (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
    (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w r

/-- The root vector `F_γ = T_(w_0) T_(w_1) ⋯ T_(w_(r-1)) (F_(w_r))` of the `h`-adic quantized
enveloping algebra `U_h(𝔤)`, attached to position `r` of a word `w` in the simple reflections,
where `γ = s_(w_0) ⋯ s_(w_(r-1)) (α_(w_r))`: the value at the generators `E_j`, `F_j` and at the
exponentials `K_j`, `K_j⁻¹` of `U_h(𝔤)` of the symbol `F_(w_r)` after the substitutions
`braidSubst`, at the parameter `q = e^{t h}` of the algebra, of the letters before position `r`.
Only these letters act; at `r = 0` it is the generator `F_(w_0)`.

See more: habiro-le-unified-simple-lie p.41
Convention: the `T_i` are Lusztig's `T''_{i,1}`, applied by their values on generators before passing to `U_h`; `v = e^{t h}` is the parameter of `UhB`, the source's for `t = 1/2`; divided powers never take their default `0`, quantum factorials being units; any word is allowed, the source takes a longest one. -/
noncomputable def UhB.negRootVector (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
    (t : PowerSeries k) (w : List I) (r : Fin w.length) : UhB k C t :=
  rootVectorF (UhB.q k t) C (UhB.E k C t) (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
    (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w r

/-- The root vector `E_β = T_(w_0) T_(w_1) ⋯ T_(w_(r-1)) (E_(w_r))` of the `h`-adic quantized
enveloping algebra `U_h(𝔤)` for the inverse parameter, attached to position `r` of a word `w` in
the simple reflections, where `β = s_(w_0) ⋯ s_(w_(r-1)) (α_(w_r))`: the value at the generators
`E_j`, `F_j` and at the exponentials `K_j⁻¹`, `K_j` of `U_h(𝔤)`, the inverse in the place of
`K_j`, of the symbol `E_(w_r)` after the substitutions `braidSubst`, at the inverse `e^{-t h}` of
the parameter of the algebra, of the letters before position `r`.  Only these letters act; at
`r = 0` it is the generator `E_(w_0)`.  In the letters `v = e^{t h}`, `K_j` of the algebra the
operators have the values `T_i (E_i) = -F_i K_i⁻¹`, `T_i (F_i) = -K_i E_i` and
`T_i (E_j) = ∑_s (-1)^s v_i^s E_i^(-a_ij - s) E_j E_i^(s)`, those of Lusztig's `T''_{i,-1}`.

See more: lyubashenko-invariants-mcg p.4
Convention: Lyubashenko's `q`, `K_i` are `e^{-t h}`, `K_i⁻¹` at `t = -1`; his `T_i`, Lusztig's automorphisms, are read as `T''_{i,1}` in his letters, by their values on generators; no divided power takes its default `0`, quantum factorials being units; any word is allowed, he takes a longest reduced one. -/
noncomputable def UhB.posRootVectorInv (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
    (t : PowerSeries k) (w : List I) (r : Fin w.length) : UhB k C t :=
  rootVectorE (UhB.q k (-t)) C (UhB.E k C t) (UhB.F k C t)
    (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) (fun i => (UhB.K k C t i : UhB k C t)) w r

/-- The root vector `F_β = T_(w_0) T_(w_1) ⋯ T_(w_(r-1)) (F_(w_r))` of the `h`-adic quantized
enveloping algebra `U_h(𝔤)` for the inverse parameter, attached to position `r` of a word `w` in
the simple reflections, where `β = s_(w_0) ⋯ s_(w_(r-1)) (α_(w_r))`: the value at the generators
`E_j`, `F_j` and at the exponentials `K_j⁻¹`, `K_j` of `U_h(𝔤)`, the inverse in the place of
`K_j`, of the symbol `F_(w_r)` after the substitutions `braidSubst`, at the inverse `e^{-t h}` of
the parameter of the algebra, of the letters before position `r`.  Only these letters act; at
`r = 0` it is the generator `F_(w_0)`.  In the letters `v = e^{t h}`, `K_j` of the algebra the
operators have the values `T_i (E_i) = -F_i K_i⁻¹`, `T_i (F_i) = -K_i E_i` and
`T_i (F_j) = ∑_s (-1)^s v_i^(-s) F_i^(s) F_j F_i^(-a_ij - s)`, those of Lusztig's `T''_{i,-1}`.

See more: lyubashenko-invariants-mcg p.4
Convention: Lyubashenko's `q`, `K_i` are `e^{-t h}`, `K_i⁻¹` at `t = -1`; his `T_i`, Lusztig's automorphisms, are read as `T''_{i,1}` in his letters, by their values on generators; no divided power takes its default `0`, quantum factorials being units; any word is allowed, he takes a longest reduced one. -/
noncomputable def UhB.negRootVectorInv (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
    (t : PowerSeries k) (w : List I) (r : Fin w.length) : UhB k C t :=
  rootVectorF (UhB.q k (-t)) C (UhB.E k C t) (UhB.F k C t)
    (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) (fun i => (UhB.K k C t i : UhB k C t)) w r

end QuantumGroup
