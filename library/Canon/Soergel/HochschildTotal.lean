import Canon.Lemmas.Soergel.KoszulGrading
import Canon.Soergel.TrigradedComplex

/-!
# Hochschild cohomology as one triply graded module with operators

The Hochschild cohomology of all the terms of a complex of graded bimodules, computed by the
Koszul complex of a set `S` of variables, as one module: operators of the complex that commute
with both actions act on it, and so do the exterior generators. For all variables this is
`HH` applied termwise; for all but one it is used for reduced homology.

## Main definitions

* `Soergel.BimoduleComplex.HochschildTotal M S`: the module, with `hochschildPiece`, the action
  `hochschildEnd` and the exterior generators `hochschildWedge`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (S : Finset (Fin n))

/-- The Koszul coboundaries of the variables in `S`. -/
def koszulBoundaries : Submodule k (M.KoszulCochains S) :=
  LinearMap.range (M.koszulOn S)

/-- The triply graded complex `HH(R, M)` of Hochschild cohomology, applied termwise to a complex `M`
of bimodules, over the polynomial algebra `R = k[x i | i ∈ S]`, which acts on both sides of `M` by
restriction; the differential of `M` induces the differential. As `R` is polynomial, it is computed
by the Koszul complex: the kernel of `∑ i ∈ S, (x i - x' i) ∧ e i` on the families of elements of
`M` indexed by the subsets of `S`, modulo its image; a class of `|I| = j` components has
Hochschild degree `j`. For `S` the set of all the variables it is `Ext^j_{R ⊗ R}(R, -)` of the
terms of `M` with `R` the ring of all the variables.

See more: hogancamp-mellit-torus-link-homology p.9
See more: khovanov-triply-graded p.2
Convention: `e i` has internal degree `-2`, Hochschild degree `1`; the differential has no sign from the Hochschild degree; `S` is any set of variables: R = k[x i | i ∈ S] as in Khovanov p.2, acting by restriction, all of them being Hogancamp and Mellit's case. -/
def HochschildTotal : TrigradedComplex k where
  carrier := ↥(LinearMap.ker (M.koszulOn S)) ⧸
    (M.koszulBoundaries S).submoduleOf (LinearMap.ker (M.koszulOn S))
  piece a j b := ((M.koszulPiece S a j b).submoduleOf (LinearMap.ker (M.koszulOn S))).map
    ((M.koszulBoundaries S).submoduleOf (LinearMap.ker (M.koszulOn S))).mkQ
  isInternal := Internal.isInternal_operatorHomology _ (M.isInternal_koszulPiece S) (M.koszulOn S)
    (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℤ)))
    fun _ _ hv => M.koszulOn_mem_koszulPiece S hv
  d := subquotientEnd (LinearMap.ker (M.koszulOn S)) (M.koszulBoundaries S)
    ⟨M.componentwise S M.d,
      have h := M.commute_componentwise_koszulOn S
        (f := M.d) ⟨mem_leftCentralizer.mpr M.d_xl, mem_rightCentralizer.mpr M.d_xr⟩
      ⟨mem_stabilizer_ker h.eq.symm, mem_stabilizer_range h.eq⟩⟩
  d_mem a j b := by
    rintro _ ⟨⟨φ, hφ⟩, hv, rfl⟩
    refine ⟨⟨M.componentwise S M.d φ, ?_⟩, ?_, rfl⟩
    · rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← (M.commute_componentwise_koszulOn S
        ⟨mem_leftCentralizer.mpr M.d_xl, mem_rightCentralizer.mpr M.d_xr⟩).eq,
        Module.End.mul_apply, LinearMap.mem_ker.mp hφ, map_zero]
    · have h := M.componentwise_mem_koszulPiece S (p := 0) (q := 1)
        (fun a b m hm => by rw [add_zero]; exact M.d_mem a b m hm) hv
      rwa [add_zero] at h
  d_mul_d := by
    rw [← map_mul]
    refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
    change M.componentwise S M.d * M.componentwise S M.d = 0
    rw [← map_mul, show M.d * M.d = 0 from LinearMap.ext M.d_d_apply, map_zero]

/-- The part `HH^{a,j}(R, M^b)` of internal degree `a`, Hochschild degree `j` and homological
degree `b`, for the polynomial algebra `R = k[x i | i ∈ S]`: the classes of the cocycles of these
degrees.

See more: hogancamp-mellit-torus-link-homology p.9
See more: khovanov-triply-graded p.2
Convention: the three integers are (internal, Hochschild, homological) degree; the source's case is that of all the variables, and a smaller `S` means the polynomial algebra in its variables, acting by restriction. -/
def hochschildPiece (a j b : ℤ) : Submodule k (M.HochschildTotal S) :=
  ((M.koszulPiece S a j b).submoduleOf (LinearMap.ker (M.koszulOn S))).map
    ((M.koszulBoundaries S).submoduleOf (LinearMap.ker (M.koszulOn S))).mkQ

/-- An operator that preserves the cocycles and the image of the differential acts on Hochschild
cohomology. -/
theorem mem_stabilizer_hochschild {f : Module.End k (M.KoszulCochains S)}
    (h : f ∈ stabilizer (LinearMap.ker (M.koszulOn S)) ⊓
      stabilizer (LinearMap.range (M.koszulOn S))) :
    f ∈ stabilizer (LinearMap.ker (M.koszulOn S)) ⊓ stabilizer (M.koszulBoundaries S) :=
  h

/-- The action on Hochschild cohomology of the endomorphisms of `M` that commute with both actions
of the variables. -/
def hochschildEnd : M.biCentralizer →ₐ[k] Module.End k (M.HochschildTotal S) :=
  (subquotientEnd (LinearMap.ker (M.koszulOn S)) (M.koszulBoundaries S)).comp
    ((Subalgebra.inclusion fun f (hf : f ∈ Subalgebra.centralizer k {M.koszulOn S}) =>
      M.mem_stabilizer_hochschild S
        (have h := (Subalgebra.mem_centralizer_iff k).mp hf (M.koszulOn S) rfl
        ⟨mem_stabilizer_ker h, mem_stabilizer_range h.symm⟩)).comp (M.componentwiseCentral S))

/-- The differential `HH(d)`: as Hochschild cohomology over the polynomial algebra
`R = k[x i | i ∈ S]` is functorial in the bimodule, the differential of `M` induces it.

See more: hogancamp-mellit-torus-link-homology p.10
See more: khovanov-triply-graded p.2
Convention: no sign from the Hochschild degree; the source's case is that of all the variables, and a smaller `S` means the polynomial algebra in its variables, acting by restriction. -/
def hochschildDifferential : Module.End k (M.HochschildTotal S) :=
  M.hochschildEnd S ⟨M.d, mem_leftCentralizer.mpr M.d_xl, mem_rightCentralizer.mpr M.d_xr⟩

/-- The action of the exterior generator `e i`. -/
def hochschildWedge (i : Fin n) : Module.End k (M.HochschildTotal S) :=
  subquotientEnd (LinearMap.ker (M.koszulOn S)) (M.koszulBoundaries S)
    ⟨M.exteriorMul S i, M.mem_stabilizer_hochschild S (M.wedge_mem_stabilizer S i)⟩

end BimoduleComplex

end Soergel
