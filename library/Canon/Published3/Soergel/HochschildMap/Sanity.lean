import Canon.Lemmas.Soergel.BottSamelson
import Canon.Lemmas.Soergel.HochschildOperators
import Canon.Lemmas.Soergel.Yified.Reduction
import Canon.Published3.Soergel.HochschildMap

/-!
# Tests for the functoriality of Hochschild cohomology

* identities, composites and sums of homomorphisms;
* the differential of a complex induces the differential of its Hochschild cohomology;
* the left and the right multiplication by a variable induce the same map;
* the multiplication map `B_i → R`, which is onto: the map that it induces in Hochschild degree zero
  has the multiples of `x_i - x_{i+1}` as its image;
* the map in all degrees at once restricts to the maps between the parts of given degrees.
-/

namespace Published3.HochschildMapSanity

open Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The identity is a homomorphism of bidegree `(0, 0)`. -/
theorem isBimodHom_id (M : BimoduleComplex k n) : IsBimodHom M M 0 0 LinearMap.id where
  xl _ _ := rfl
  xr _ _ := rfl
  mem p q m hm := by rwa [add_zero, add_zero]

/-- The composite of two homomorphisms, whose bidegrees add up. -/
theorem isBimodHom_comp {M N P : BimoduleComplex k n} {p q p' q' : ℤ}
    {f : M.carrier →ₗ[k] N.carrier} {g : N.carrier →ₗ[k] P.carrier} (hf : IsBimodHom M N p q f)
    (hg : IsBimodHom N P p' q' g) : IsBimodHom M P (p + p') (q + q') (g ∘ₗ f) where
  xl i m := by rw [LinearMap.comp_apply, hf.xl, hg.xl, LinearMap.comp_apply]
  xr i m := by rw [LinearMap.comp_apply, hf.xr, hg.xr, LinearMap.comp_apply]
  mem a b m hm := by
    have h := hg.mem _ _ _ (hf.mem a b m hm)
    rwa [add_assoc, add_assoc] at h

/-- The differential is a homomorphism of bidegree `(0, 1)`. -/
theorem isBimodHom_d (M : BimoduleComplex k n) : IsBimodHom M M 0 1 M.d where
  xl := M.d_xl_apply
  xr := M.d_xr_apply
  mem a b m hm := by
    rw [add_zero]
    exact M.d_mem a b m hm

/-- The left multiplication by a variable is a homomorphism of bidegree `(2, 0)`. -/
theorem isBimodHom_xl (M : BimoduleComplex k n) (i : Fin n) : IsBimodHom M M 2 0 (M.xl i) where
  xl j m := M.xl_comm_apply i j m
  xr j m := M.xl_xr_comm_apply i j m
  mem a b m hm := by
    rw [add_zero]
    exact M.xl_mem i a b m hm

/-- The right multiplication by a variable is a homomorphism of bidegree `(2, 0)`. -/
theorem isBimodHom_xr (M : BimoduleComplex k n) (i : Fin n) : IsBimodHom M M 2 0 (M.xr i) where
  xl j m := (M.xl_xr_comm_apply j i m).symm
  xr j m := M.xr_comm_apply i j m
  mem a b m hm := by
    rw [add_zero]
    exact M.xr_mem i a b m hm

/-- The identity induces the identity. -/
theorem map_id (M : BimoduleComplex k n) (a j b : ℤ) :
    hochschildCohomologyMap (isBimodHom_id M) (add_zero a) (add_zero b) j = LinearMap.id :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

/-- A composite of homomorphisms induces the composite of the induced maps. -/
theorem map_comp {M N P : BimoduleComplex k n} {p q p' q' : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    {g : N.carrier →ₗ[k] P.carrier} (hf : IsBimodHom M N p q f) (hg : IsBimodHom N P p' q' g)
    (a j b : ℤ) :
    hochschildCohomologyMap (isBimodHom_comp hf hg) (add_assoc a p p').symm (add_assoc b q q').symm
        j =
      hochschildCohomologyMap hg rfl rfl j ∘ₗ hochschildCohomologyMap hf rfl rfl j :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

/-- A sum of homomorphisms induces the sum of the induced maps. -/
theorem map_add {M N : BimoduleComplex k n} {p q : ℤ} {f g : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N p q f) (hg : IsBimodHom M N p q g) (h : IsBimodHom M N p q (f + g))
    {a a' b b' : ℤ} (ha : a + p = a') (hb : b + q = b') (j : ℤ) :
    hochschildCohomologyMap h ha hb j =
      hochschildCohomologyMap hf ha hb j + hochschildCohomologyMap hg ha hb j :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

/-- The differential of a complex induces the differential of its Hochschild cohomology. -/
theorem map_d (M : BimoduleComplex k n) (a j b b' : ℤ) (h : b + 1 = b') :
    hochschildCohomologyMap (isBimodHom_d M) (add_zero a) h j = M.hochschildMap a j b b' h :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

/-- The map in all degrees at once restricts to the maps between the parts of given degrees. -/
theorem totalMap_incl {M N : BimoduleComplex k n} {p q : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N p q f) {a a' b b' : ℤ} (ha : a + p = a') (hb : b + q = b') (j : ℤ)
    (x : M.hochschildCohomology a j b) :
    hochschildTotalMap hf Finset.univ (M.hochschildCohomologyIncl a j b x) =
      N.hochschildCohomologyIncl a' j b' (hochschildCohomologyMap hf ha hb j x) := by
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  rfl

/-- On all degrees at once, the differential of a complex induces the differential of the
complex `HH(R, M)`. -/
theorem totalMap_d (M : BimoduleComplex k n) (S : Finset (Fin n)) :
    hochschildTotalMap (isBimodHom_d M) S = (M.HochschildTotal S).d :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

/-- The left and the right multiplication by a variable of `S` induce the same map on Hochschild
cohomology over the polynomial algebra in the variables of `S`. -/
theorem totalMap_xl (M : BimoduleComplex k n) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    hochschildTotalMap (isBimodHom_xl M i) S = hochschildTotalMap (isBimodHom_xr M i) S := by
  refine sub_eq_zero.mp (Eq.trans ?_ (M.hochschildEnd_theta S hi))
  exact Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

/-- The left and the right multiplication by a variable induce the same map on Hochschild
cohomology. -/
theorem map_xl (M : BimoduleComplex k n) (i : Fin n) (a j b : ℤ) :
    hochschildCohomologyMap (isBimodHom_xl M i) (a := a) rfl (add_zero b) j =
      hochschildCohomologyMap (isBimodHom_xr M i) rfl (add_zero b) j :=
  LinearMap.ext fun x => M.hochschildCohomologyIncl_injective _ _ _ <| by
    rw [← totalMap_incl, ← totalMap_incl, totalMap_xl M (Finset.mem_univ i)]

/-- In Hochschild degree zero the induced map is the homomorphism itself, on the elements on which
both actions agree. -/
theorem map_zero_degree {M N : BimoduleComplex k n} {p q : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N p q f) {a a' b b' : ℤ} (ha : a + p = a') (hb : b + q = b')
    (x : M.hochschildCohomology a 0 b) :
    (N.hochschildCohomologyZeroEquiv a' b' (hochschildCohomologyMap hf ha hb 0 x) : N.carrier) =
      f (M.hochschildCohomologyZeroEquiv a b x) := by
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a 0 b x
  rfl

/-- The multiplication map `B_i → R` has internal degree one. -/
theorem isBimodHom_mulMap (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    IsBimodHom (soergel k n i) (regular k n) 1 0 (mulMap k n i) where
  xl j m := LinearMap.congr_fun (mulMap_comp_xl k n i j) m
  xr j m := LinearMap.congr_fun (mulMap_comp_xr k n i j) m
  mem a b m hm := by
    rw [add_zero]
    exact mulMap_mem k n i a b m hm

/-- In Hochschild degree zero the multiplication map `B_i → R`, which is onto, induces a map whose
values are multiples of `x_i - x_{i+1}`. -/
theorem map_mulMap (i : Fin (n - 1)) (a : ℤ) (x : (soergel k n i).hochschildCohomology a 0 0) :
    ∃ c : MvPolynomial (Fin n) k, ((regular k n).hochschildCohomologyZeroEquiv (a + 1) 0
        (hochschildCohomologyMap (isBimodHom_mulMap k n i) rfl (add_zero 0) 0 x)).1 =
      c * (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i)) := by
  have h := ((soergel k n i).mem_center.mp
    ((soergel k n i).hochschildCohomologyZeroEquiv a 0 x).2).2 (lo n i)
  have h' := Crossing.unitMap_nu_of_xi_mul_eq_zero k n i
    ((Crossing.soergel_theta k n i (lo n i) _).symm.trans (sub_eq_zero.mpr h))
  exact ⟨_, (map_zero_degree _ _ _ x).trans
    ((congrArg (mulMap k n i) h').symm.trans (Crossing.mulMap_unitMap k n i _))⟩

/-- The invariant element `x_i ⊗ 1 - 1 ⊗ x_{i+1}` of `B_i`, of degree one. -/
theorem unitElement_mem_center (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    unitMap k n i 1 ∈ (soergel k n i).center 1 0 := by
  refine (soergel k n i).mem_center.mpr ⟨?_, fun j => ?_⟩
  · refine unitMap_mem k n i 0 0 1 ?_
    change (1 : MvPolynomial (Fin n) k) ∈ if (0 : ℤ) = 0 then polyPiece k n 0 else ⊥
    rw [if_pos rfl]
    exact one_mem_polyPiece k n
  · exact (unitMap_X_mul k n i j 1).symm.trans (unitMap_X_mul' k n i j 1)

/-- The class of this invariant element goes to the class of `x_i - x_{i+1}`. -/
theorem map_mulMap_unitElement (i : Fin (n - 1)) :
    ((regular k n).hochschildCohomologyZeroEquiv 2 0
        (hochschildCohomologyMap (isBimodHom_mulMap k n i) (a := 1) rfl (add_zero 0) 0
          (((soergel k n i).hochschildCohomologyZeroEquiv 1 0).symm
            ⟨_, unitElement_mem_center k n i⟩))).1 =
      (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k) := by
  refine (map_zero_degree _ _ _ _).trans ?_
  rw [LinearEquiv.apply_symm_apply]
  exact (Crossing.mulMap_unitMap k n i 1).trans (one_mul _)

end Published3.HochschildMapSanity
