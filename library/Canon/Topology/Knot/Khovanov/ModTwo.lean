import Canon.Topology.Knot.Khovanov.Complex
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

open CategoryTheory

namespace Khovanov.PlaneDiagram.CubeOfResolutions

variable {D : PlaneDiagram} (Q : D.CubeOfResolutions)

/-- `Kh^{i,j}` with `F₂` coefficients of the diagram `D` on its cube of resolutions `Q`: the
degree-`j` cycles of the `F₂` complex in degree `i`, modulo the boundaries of the degree-`j`
chains in degree `i - 1`.

The `F₂` complex: `E` is extension of scalars along `ℤ[c] → ZMod 2`, `c ↦ 0`, applied to every term
and every differential of `C̄(D)`. The mod 2 reduction is applied to the complex before homology is
taken, as in L–S p. 5 (the complex is defined over `ℤ`, and the `F₂` version is its mod 2
reduction). Reducing the homology over `ℤ[c]` afterwards would lose the Tor terms. Keeping `c`
(the complex over `F₂[c]`) gives a different theory, Bar-Natan's characteristic-2 deformation,
which is not this one.
Ours, not the source's: the parameter `c` and its value `0` (L–S have no `c`), and the base change
in one step from `ℤ[c]` to `ZMod 2`.

The degree-`j` part of `E(C̄^n(D))` is the `ZMod 2`-span of the image of `C̄^n_j(D)`
(`shiftedGrading n j`) under the unit `m ↦ 1 ⊗ m` (ours: the source spans by the generators
`KG^{n,j}`). Grading dictionary (L–S p. 4): `gr_h = -n₋ + |u|` is the index `n` of `C̄^n(D)`;
`gr_q = n - 3n₋ + |u| + #x₊ - #x₋` is the `j` of `shiftedGrading n j`, with `x₊ = 1` of degree
`+1` and `x₋ = X` of degree `-1`; a generator `(D(u), x)` is the pure tensor of these labels over
the circles of `D(u)`, through `Q.vertexEquiv`. `n₋` is `D.numNeg`, entering by the shift of
`C̄(D)`.

The source's order of the crossings (L–S p. 4) is dropped: it enters only through the signs of
(2.1), which are all `1` mod 2. The library's signs come from the lexicographic order of the plane
(`crossingOrderSign`), not from a printed order. The Steenrod square takes the order as its own
binder.

`Q` is data: the smoothing discs (`resolutions`), the cube of graded modules (`toCommCube`) and the
vertex identifications (`vertexEquiv`). `mem_grading` (with the grading internal) ties the grading
of each vertex to the tensor grading; `isSaddle` ties each edge map to `m` or `Δ` through the vertex
identifications. The data are constrained by these conditions on the gradings and identifications,
and `khF2` is one value for each `Q`. Not claimed here, and proved nowhere in the library:
independence of `Q` up to isomorphism, and invariance under change of diagram. Kh of a link,
reduced Khovanov homology and the Steenrod squares are not declared here.
See more: Lipshitz–Sarkar, A Steenrod square on Khovanov homology, §2.3 (pdf p. 5), unnumbered.
Catalogue: qt-def-khovanov-homology-with-f2-coefficients. -/
noncomputable def khF2 (i j : ℤ) : Type :=
  let E := ModuleCat.extendScalars
    (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) fun _ => (0 : ZMod 2))
  let η := (ModuleCat.extendRestrictScalarsAdj
    (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) fun _ => (0 : ZMod 2))).unit
  let grading : ∀ n : ℤ, Submodule (ZMod 2) (E.obj (Q.shiftedCubeComplex.X n)) := fun n =>
    Submodule.span (ZMod 2) ((η.app (Q.shiftedCubeComplex.X n)).hom ''
      (Q.shiftedGrading n j : Set (Q.shiftedCubeComplex.X n)))
  let Z := grading i ⊓ LinearMap.ker (E.map (Q.shiftedCubeComplex.d i (i + 1))).hom
  let B := (grading (i - 1)).map (E.map (Q.shiftedCubeComplex.d (i - 1) i)).hom
  Z ⧸ B.comap Z.subtype

/-- `Kh^{i,j}` with `F₂` coefficients is an abelian group, the quotient group of the cycles.
See more: Lipshitz–Sarkar, A Steenrod square on Khovanov homology, §2.3 (pdf p. 5), unnumbered.
Catalogue: qt-def-khovanov-homology-with-f2-coefficients. -/
noncomputable instance instAddCommGroupKhF2 (i j : ℤ) : AddCommGroup (Q.khF2 i j) := by
  unfold khF2; infer_instance

/-- `Kh^{i,j}` with `F₂` coefficients is a vector space over `F₂ = ZMod 2`.
See more: Lipshitz–Sarkar, A Steenrod square on Khovanov homology, §2.3 (pdf p. 5), unnumbered.
Catalogue: qt-def-khovanov-homology-with-f2-coefficients. -/
noncomputable instance instModuleKhF2 (i j : ℤ) : Module (ZMod 2) (Q.khF2 i j) := by
  unfold khF2; infer_instance

/-- `Kh^{i,j}` with `F₂` coefficients is finite-dimensional: each `C̄^i(D)` is a finite biproduct
of finite tensor products of copies of `A` over `ℤ[c]`, hence finite, extension of scalars to
`ZMod 2` keeps it finite, and a subquotient of a finite-dimensional space is finite-dimensional.
See more: Lipshitz–Sarkar, A Steenrod square on Khovanov homology, §2.3 (pdf p. 5), unnumbered.
Catalogue: qt-def-khovanov-homology-with-f2-coefficients. -/
instance instFiniteKhF2 (i j : ℤ) : Module.Finite (ZMod 2) (Q.khF2 i j) := by
  have hV (L : Finset D.crossingFinset) :
      Module.Finite GroundRing (Q.toCommCube.obj L).carrier := by
    have := Q.resolutions.finite fun x => decide (x ∈ L)
    have := Module.Finite.of_basis (Basis.piTensorProduct (R := GroundRing)
      (M := fun _ : ConnectedComponents (Q.resolutions.res fun x => decide (x ∈ L)) =>
        DualNumber GroundRing) fun _ => Module.Basis.finTwoProd GroundRing)
    exact Module.Finite.equiv (Q.vertexEquiv L).symm
  have hX : Module.Finite GroundRing (Q.shiftedCubeComplex.X i) := by
    have (L : {L : Finset D.crossingFinset // (L.card : ℤ) = i + D.numNeg}) :
        Module.Finite GroundRing (Q.signedCube.obj L.1) := hV L.1
    exact Module.Finite.equiv (ModuleCat.biproductIsoPi
      fun L : {L : Finset D.crossingFinset // (L.card : ℤ) = i + D.numNeg} =>
        Q.signedCube.obj L.1).toLinearEquiv.symm
  have hE : Module.Finite (ZMod 2) ((ModuleCat.extendScalars
      (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) fun _ => (0 : ZMod 2))).obj
        (Q.shiftedCubeComplex.X i)) := by
    obtain ⟨s, hs⟩ := hX.fg_top
    have hη (m : Q.shiftedCubeComplex.X i) : ((ModuleCat.extendRestrictScalarsAdj
        (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) fun _ => (0 : ZMod 2))).unit.app
          (Q.shiftedCubeComplex.X i)).hom m ∈ (Submodule.span (ZMod 2)
        (((ModuleCat.extendRestrictScalarsAdj
          (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) fun _ => (0 : ZMod 2))).unit.app
            (Q.shiftedCubeComplex.X i)).hom '' (s : Set (Q.shiftedCubeComplex.X i))) :
        Submodule (ZMod 2) ((ModuleCat.extendScalars
          (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) fun _ => (0 : ZMod 2))).obj
            (Q.shiftedCubeComplex.X i))) := by
      have hm : m ∈ Submodule.span GroundRing (s : Set (Q.shiftedCubeComplex.X i)) :=
        hs ▸ Submodule.mem_top
      induction hm using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x _ hx =>
        rw [map_smul, ModuleCat.restrictScalars.smul_def]; exact Submodule.smul_mem _ _ hx
    refine ⟨Submodule.fg_def.2 ⟨_, s.finite_toSet.image ((ModuleCat.extendRestrictScalarsAdj
      (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) fun _ => (0 : ZMod 2))).unit.app
        (Q.shiftedCubeComplex.X i)).hom, Submodule.eq_top_iff'.2 fun z => ?_⟩⟩
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a m =>
      have e := ModuleCat.ExtendScalars.smul_tmul
        (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) fun _ => (0 : ZMod 2)) a 1 m
      have e2 := congrArg (fun b : (ModuleCat.restrictScalars (MvPolynomial.eval₂Hom
        (Int.castRingHom (ZMod 2)) fun _ => (0 : ZMod 2))).obj (ModuleCat.of (ZMod 2) (ZMod 2)) =>
          b ⊗ₜ[GroundRing] m) (@mul_one (ZMod 2) _ a)
      exact @Eq.subst _ (fun x : (ModuleCat.extendScalars (MvPolynomial.eval₂Hom
        (Int.castRingHom (ZMod 2)) fun _ => (0 : ZMod 2))).obj (Q.shiftedCubeComplex.X i) =>
          x ∈ (Submodule.span (ZMod 2) (((ModuleCat.extendRestrictScalarsAdj
            (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) fun _ => (0 : ZMod 2))).unit.app
              (Q.shiftedCubeComplex.X i)).hom '' (s : Set (Q.shiftedCubeComplex.X i))) :
            Submodule (ZMod 2) ((ModuleCat.extendScalars
              (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) fun _ => (0 : ZMod 2))).obj
                (Q.shiftedCubeComplex.X i)))) _ _ (e.trans e2)
        (Submodule.smul_mem (R := ZMod 2) _ a (hη m))
    | add x y hx hy => exact add_mem hx hy
  unfold khF2
  dsimp only
  infer_instance

end Khovanov.PlaneDiagram.CubeOfResolutions
