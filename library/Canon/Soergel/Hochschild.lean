import Canon.Soergel.Basic

/-!
# Hochschild cohomology of complexes of graded bimodules and triply graded homology

For a complex `M` of graded bimodules over the polynomial ring `R` in `n` variables, the Hochschild
cohomology `Ext_{R ⊗ R}(R, M)` is computed from the Koszul resolution of `R`: a cochain of
Hochschild degree `j` is a family of elements of `M` indexed by the `j`-element sets of variables,
and the differential is built from the operators `x_i m - m x_i`. Applying this to every term of
the complex and taking the homology of the induced differential gives the triply graded homology.

## Main definitions

* `Soergel.BimoduleComplex.hochschildCohomology M a j b`: the part of internal degree `a` of the
  `j`-th Hochschild cohomology of the term of `M` in homological degree `b`.
* `Soergel.BimoduleComplex.hochschildMap`: the map induced on it by the differential of `M`.
* `Soergel.HHH M a j b`: the triply graded homology, in internal degree `a`, Hochschild degree `j`
  and homological degree `b`.
-/

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The operator `m ↦ x_i m - m x_i`, the difference of the left and the right multiplication by
the `i`-th variable. -/
def theta (i : Fin n) : M.carrier →ₗ[k] M.carrier :=
  M.xl i - M.xr i

/-- The sign with which the index `i` is removed from the set `I` in the Koszul differential:
minus one to the number of elements of `I` that are smaller than `i`. -/
def koszulSign (I : Finset (Fin n)) (i : Fin n) : ℤ :=
  (-1) ^ (I.filter fun i' => i' < i).card

/-- The Koszul differential on families of elements of `M` indexed by the sets of variables:
`(δ φ)(I) = ∑_{i ∈ I} ± (x_i φ(I ∖ i) - φ(I ∖ i) x_i)`, with the sign `koszulSign I i`. It is the
differential of the complex of bimodule maps from the Koszul resolution of `R` to `M`. -/
def koszulD : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n) → M.carrier) :=
  LinearMap.pi fun I =>
    ∑ i ∈ I, koszulSign I i • (M.theta i ∘ₗ LinearMap.proj (I.erase i))

/-- The Koszul cochains of Hochschild degree `j`, internal degree `a` and homological degree `b`:
the families that vanish away from the `j`-element sets and take their values in the part of `M`
of internal degree `a + 2 j` and homological degree `b`. The shift by `2 j` is the degree of the
generator of the Koszul resolution indexed by a `j`-element set. -/
def hochschildCochain (a j b : ℤ) : Submodule k (Finset (Fin n) → M.carrier) where
  carrier := {φ | ∀ I : Finset (Fin n), φ I ∈ M.piece (a + 2 * j) b ∧ ((I.card : ℤ) ≠ j → φ I = 0)}
  add_mem' := by
    intro φ ψ hφ hψ I
    refine ⟨add_mem (hφ I).1 (hψ I).1, fun hI => ?_⟩
    rw [Pi.add_apply, (hφ I).2 hI, (hψ I).2 hI, add_zero]
  zero_mem' := fun I => ⟨zero_mem _, fun _ => rfl⟩
  smul_mem' := by
    intro c φ hφ I
    refine ⟨Submodule.smul_mem _ c (hφ I).1, fun hI => ?_⟩
    rw [Pi.smul_apply, (hφ I).2 hI, smul_zero]

/-- The Koszul cocycles of Hochschild degree `j`, internal degree `a` and homological
degree `b`. -/
def hochschildCocycle (a j b : ℤ) : Submodule k (Finset (Fin n) → M.carrier) :=
  M.hochschildCochain a j b ⊓ LinearMap.ker M.koszulD

/-- The Koszul coboundaries of Hochschild degree `j`, internal degree `a` and homological
degree `b`: the images of the cochains of Hochschild degree `j - 1`. -/
def hochschildCoboundary (a j b : ℤ) : Submodule k (Finset (Fin n) → M.carrier) :=
  (M.hochschildCochain a (j - 1) b).map M.koszulD

set_option backward.inferInstanceAs.wrap false in
/-- The Hochschild cohomology `HH^{a,j}` of the term of `M` in homological degree `b`: the part of
internal degree `a` of `Ext^j_{R ⊗ R}(R, M^b)`, computed as the cocycles modulo the coboundaries
of the Koszul complex.

See more: hogancamp-mellit-torus-link-homology p.9
See more: elias-hogancamp-torus-link-homology p.25
See more: khovanov-triply-graded p.2
Convention: the internal degree is that of a bimodule map out of the Koszul resolution: the generator indexed by a `j`-element set of variables, with coefficient 1 in the regular bimodule, has internal degree `-2 j`; all indices are integers, and the groups with `j < 0` or `j > n` are zero. -/
def hochschildCohomology (a j b : ℤ) : Type :=
  ↥(M.hochschildCocycle a j b) ⧸
    (M.hochschildCoboundary a j b).submoduleOf (M.hochschildCocycle a j b)
deriving AddCommGroup, Module k

/-- Composition with the differential of `M` commutes with the Koszul differential. -/
theorem compLeft_d_koszulD (φ : Finset (Fin n) → M.carrier) :
    LinearMap.compLeft M.d (Finset (Fin n)) (M.koszulD φ) =
      M.koszulD (LinearMap.compLeft M.d (Finset (Fin n)) φ) := by
  funext I
  simp only [LinearMap.compLeft_apply, Function.comp_apply, koszulD, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_comp, LinearMap.proj_apply, map_sum,
    map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [theta, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, M.d_xl_apply, M.d_xr_apply]

/-- Composition with the differential of `M` maps cocycles of homological degree `b` to cocycles
of homological degree `b + 1`. -/
theorem compLeft_d_mem_hochschildCocycle (a j b b' : ℤ) (h : b + 1 = b')
    (φ : Finset (Fin n) → M.carrier) (hφ : φ ∈ M.hochschildCocycle a j b) :
    LinearMap.compLeft M.d (Finset (Fin n)) φ ∈ M.hochschildCocycle a j b' := by
  subst h
  have h1 := (Submodule.mem_inf.mp hφ).1
  have h2 : M.koszulD φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
  refine Submodule.mem_inf.mpr ⟨fun I => ⟨M.d_mem _ _ _ (h1 I).1, fun hI => ?_⟩, ?_⟩
  · rw [LinearMap.compLeft_apply, Function.comp_apply, (h1 I).2 hI, map_zero]
  · rw [LinearMap.mem_ker, ← M.compLeft_d_koszulD, h2, map_zero]

/-- Composition with the differential of `M` maps coboundaries to coboundaries. -/
theorem compLeft_d_mem_hochschildCoboundary (a j b b' : ℤ) (h : b + 1 = b')
    (φ : Finset (Fin n) → M.carrier) (hφ : φ ∈ M.hochschildCoboundary a j b) :
    LinearMap.compLeft M.d (Finset (Fin n)) φ ∈ M.hochschildCoboundary a j b' := by
  subst h
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  refine ⟨LinearMap.compLeft M.d (Finset (Fin n)) ψ, fun I => ⟨M.d_mem _ _ _ (hψ I).1, fun hI => ?_⟩,
    (M.compLeft_d_koszulD ψ).symm⟩
  rw [LinearMap.compLeft_apply, Function.comp_apply, (hψ I).2 hI, map_zero]

/-- The map induced on Hochschild cohomology by the differential of `M`, from homological degree
`b` to homological degree `b' = b + 1`. -/
def hochschildMap (a j b b' : ℤ) (h : b + 1 = b') :
    M.hochschildCohomology a j b →ₗ[k] M.hochschildCohomology a j b' :=
  Submodule.mapQ _ _
    ((LinearMap.compLeft M.d (Finset (Fin n))).restrict
      (p := M.hochschildCocycle a j b) (q := M.hochschildCocycle a j b')
      (M.compLeft_d_mem_hochschildCocycle a j b b' h))
    (fun φ hφ => M.compLeft_d_mem_hochschildCoboundary a j b b' h φ.1 hφ)

end BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

set_option backward.inferInstanceAs.wrap false in
/-- The triply graded homology of a complex `M` of graded bimodules over the polynomial ring, in
internal degree `a`, Hochschild degree `j` and homological degree `b`: Hochschild cohomology is
applied to every term of the complex, and the homology of the resulting complex is taken. It is
the kernel of the map induced by the differential out of homological degree `b`, modulo the
image of the map into it.

See more: hogancamp-mellit-torus-link-homology p.9
See more: hogancamp-mellit-torus-link-homology p.10
See more: elias-hogancamp-torus-link-homology p.25
Convention: the three integers are the exponents of `Q`, `A` and `T` in this order (internal, Hochschild and homological degree), and no normalising shift is applied. -/
def HHH (M : BimoduleComplex k n) (a j b : ℤ) : Type :=
  ↥(LinearMap.ker (M.hochschildMap a j b (b + 1) rfl)) ⧸
    (LinearMap.range (M.hochschildMap a j (b - 1) b (sub_add_cancel b 1))).submoduleOf
      (LinearMap.ker (M.hochschildMap a j b (b + 1) rfl))
deriving AddCommGroup, Module k

end Soergel
