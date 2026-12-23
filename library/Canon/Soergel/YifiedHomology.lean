import Canon.Lemmas.Soergel.YifiedGrading
import Canon.Soergel.Yification

/-!
# y-ified Hochschild homology

Hochschild cohomology is applied termwise to the strict y-ification of a twisted action and the
variables `y i` of one cycle of the permutation are identified. The result is a complex; its
homology, with the actions of the variables `x`, `y` and `θ` and with the tautological operators,
is the y-ified homology.

## Main definitions

* `Soergel.TwistedAction.YifiedComplex T`: the y-ified Hochschild complex, with the differential
  `yifiedDifferential` and the grading `yifiedComplexPiece`.
* `Soergel.TwistedAction.YifiedHomology T`: its homology, with `homologyPiece`, `xAct`, `yAct`,
  `thetaAct` and `tautologicalHomology`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- The y-ified Hochschild complex of a twisted action: the triply graded complex of the
Hochschild cohomology of the terms of the strict y-ification, tensored over `k[y 1, …, y n]` with
the quotient by the differences `y i - y (σ i)`, a polynomial ring with one variable `y c` of
tridegree `(-2, 0, 2)` for every cycle `c` of the permutation, with the differential
`HH(d) + ∑ i, y [i] HH(ξ i)`.

See more: ghm-tautological-classes-symmetry p.40
See more: hogancamp-mellit-torus-link-homology p.4
Convention: this is the chain complex HH(CY) ⊗ R_y/(y_i − y_{w(i)}) in the definition of HY on p.40, not the curved CY(C) over n variables, which is `yification`; the quotient ring is written as the polynomial ring of the remark there. -/
def YifiedComplex {N : ℕ∞} (T : TwistedAction M σ N) : TrigradedComplex k where
  carrier := MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k]
    M.HochschildTotal Finset.univ
  piece a j b := extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a b
  isInternal := T.isInternal_yifiedPiece
  d := T.yifiedD
  d_mem _ _ _ _ hz := T.yifiedD_mem hz
  d_mul_d := T.yifiedD_mul_self

variable {N : ℕ∞} (T : TwistedAction M σ N)

/-- The differential of the y-ified Hochschild complex: the one of Hochschild cohomology plus
`∑ i, y [i] ξ i`, where `[i]` is the cycle of `i`.

See more: ghm-tautological-classes-symmetry p.40
Convention: this is d_HH,y of the proposition on p.40, induced by `d_y = d + ∑ ξ i y i` on the quotient by y_i − y_{w(i)}, where its square is zero; d_y on C ⊗ R_y itself is `yification`. -/
def yifiedDifferential : Module.End k T.YifiedComplex :=
  T.yifiedD

/-- The part of internal degree `a`, Hochschild degree `j` and homological degree `b` of the
y-ified Hochschild complex, a variable `y` having tridegree `(-2, 0, 2)`.

See more: hogancamp-mellit-torus-link-homology p.4
Convention: tridegrees are (internal, Hochschild, homological), and no normalising shift is applied. -/
def yifiedComplexPiece (a j b : ℤ) : Submodule k T.YifiedComplex :=
  extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a b

/-- The boundaries of the y-ified Hochschild complex. -/
def yifiedBoundaries : Submodule k T.YifiedComplex :=
  LinearMap.range T.yifiedDifferential

set_option backward.inferInstanceAs.wrap false in
/-- The y-ified homology: the homology of the y-ified Hochschild complex.

See more: ghm-tautological-classes-symmetry p.40
See more: hogancamp-mellit-torus-link-homology p.4
Convention: the triply graded HY of the source as a `k`-module, the grading being given beside it by `homologyPiece`, of which it is the internal direct sum, in degrees (internal, Hochschild, homological), and the variables acting by `xAct`, `yAct`, `thetaAct`. -/
def YifiedHomology : Type :=
  ↥(LinearMap.ker T.yifiedDifferential) ⧸
    T.yifiedBoundaries.submoduleOf (LinearMap.ker T.yifiedDifferential)
deriving AddCommGroup, Module k

/-- The part of internal degree `a`, Hochschild degree `j` and homological degree `b` of the
y-ified homology: the classes of the cycles of these degrees.

See more: hogancamp-mellit-torus-link-homology p.4
Convention: tridegrees are (internal, Hochschild, homological), and no normalising shift is applied. -/
def homologyPiece (a j b : ℤ) : Submodule k T.YifiedHomology :=
  ((T.yifiedComplexPiece a j b).submoduleOf (LinearMap.ker T.yifiedDifferential)).map
    (T.yifiedBoundaries.submoduleOf (LinearMap.ker T.yifiedDifferential)).mkQ

/-- An operator that commutes with the differential preserves the cycles and the boundaries. -/
theorem mem_stabilizer_yified {f : Module.End k T.YifiedComplex}
    (h : T.yifiedDifferential * f = f * T.yifiedDifferential) :
    f ∈ stabilizer (LinearMap.ker T.yifiedDifferential) ⊓ stabilizer T.yifiedBoundaries :=
  ⟨mem_stabilizer_ker h, mem_stabilizer_range h.symm⟩

/-- The action on the y-ified homology of the operators that commute with the differential. -/
def homologyEnd :
    Subalgebra.centralizer k {T.yifiedDifferential} →ₐ[k] Module.End k T.YifiedHomology :=
  (subquotientEnd _ _).comp (Subalgebra.inclusion
    fun f (hf : f ∈ Subalgebra.centralizer k {T.yifiedDifferential}) => T.mem_stabilizer_yified
    (f := f) ((Subalgebra.mem_centralizer_iff k).mp hf T.yifiedDifferential rfl))

theorem commute_yifiedDifferential {f : Module.End k T.YifiedComplex}
    (h : Commute f T.yifiedD) : Commute f T.yifiedDifferential :=
  h

theorem mem_centralizer_of_commute {f : Module.End k T.YifiedComplex}
    (h : Commute f T.yifiedD) : f ∈ Subalgebra.centralizer k {T.yifiedDifferential} :=
  (Subalgebra.mem_centralizer_iff k).mpr fun g hg => by
    rw [Set.mem_singleton_iff.mp hg]
    exact (T.commute_yifiedDifferential h).eq.symm

/-- The action of the variable `x i` on the y-ified homology.

See more: hogancamp-mellit-torus-link-homology p.4
Convention: given for every strand `i`; the source's `x c` of a component is that of any of its strands. -/
def xAct (i : Fin n) : Module.End k T.YifiedHomology :=
  T.homologyEnd ⟨scalarEnd _ (hochschildX M Finset.univ i),
    T.mem_centralizer_of_commute (commute_scalarEnd_extensionDifferential
      (commute_X_hochschildD M Finset.univ i)
      (fun l => (show Commute (⟨M.xl i, xl_mem_biCentralizer M i⟩ : M.biCentralizer)
        ⟨T.ξ l, T.xi_mem_biCentralizer l⟩ from
          Subtype.ext (T.isTwistedAction.x_ξ i l).eq).map (M.hochschildEnd Finset.univ)) _)⟩

/-- The action of the variable `y c` of a cycle on the y-ified homology.

See more: hogancamp-mellit-torus-link-homology p.4 -/
def yAct (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) : Module.End k T.YifiedHomology :=
  T.homologyEnd ⟨coeffMulX _ c,
    T.mem_centralizer_of_commute (commute_coeffMulX_extensionDifferential c _ _ _)⟩

/-- The action of the odd variable `θ i`, the exterior generator of the strand `i` in the Koszul
complex, on the y-ified homology.

See more: hogancamp-mellit-torus-link-homology p.4
See more: hogancamp-mellit-torus-link-homology p.10
Convention: `θ` has tridegree `a = A Q⁻²`, that is `(-2, 1, 0)`, as in (2.1) and (2.4) of the source, whose p.4 prints the negative; it commutes with the differential, which is taken without a sign from the Hochschild degree. -/
def thetaAct (i : Fin n) : Module.End k T.YifiedHomology :=
  T.homologyEnd ⟨scalarEnd _ (M.hochschildWedge Finset.univ i),
    T.mem_centralizer_of_commute (commute_scalarEnd_extensionDifferential
      (M.commute_hochschildEnd_hochschildWedge Finset.univ _ i).symm
      (fun _ => (M.commute_hochschildEnd_hochschildWedge Finset.univ _ i).symm) _)⟩

/-- The tautological operator `F l = ∑ c, l x_c ^ (l - 1) ∂/∂y_c + u l` on the y-ified homology,
the sum over the cycles `c` of the permutation, the components of the closure: `x_c` is `x (R c)`
for a chosen strand `R c` of the cycle, and `u l` carries one correction
`Soergel.linkCorrection` along each cycle, which makes the operator commute with the differential.

See more: ghm-tautological-classes-symmetry p.5
See more: ghm-tautological-classes-symmetry p.33
See more: ghm-tautological-classes-symmetry p.34
See more: ghm-tautological-classes-symmetry p.41
Convention: `R` gives the representatives `j_i` of p.33; HH identifies x' with x and all x_i of one cycle act alike, so h_{k-1} becomes k x_c^{k-1}, and u_k becomes β(u_k) = u_k + correction, the one of pp.33–34 along each cycle, without which it is no chain map; `l` is this k and may be 0. -/
def tautologicalHomology (T : TwistedAction M σ)
    (R : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n) (hR : ∀ c, Quotient.mk _ (R c) = c)
    (l : ℕ) : Module.End k T.YifiedHomology :=
  T.homologyEnd ⟨T.linkClass R hR l,
    T.mem_centralizer_of_commute (T.commute_linkClass_yifiedD R hR l)⟩

end TwistedAction

end Soergel
