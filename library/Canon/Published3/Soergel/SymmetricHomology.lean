import Canon.Soergel.HochschildHomology

/-!
# The triply graded homology of a symmetric bimodule

The differential of the Koszul complex that computes Hochschild homology is made of the operators
`m ↦ x_i m - m x_i`. On a symmetric bimodule, on which every variable acts in the same way from
both sides, it is zero, and Hochschild homology is the Koszul complex itself: the bimodule tensored
with the exterior algebra on the variables. If the differential of the complex of bimodules is zero
too, so is the triply graded homology.

## Main definitions

* `Published3.Soergel.symmetricTripleHomology M hx hd i p b`: the isomorphism between the families
  of elements of `M` indexed by the sets of `i` variables and the triply graded homology of `M`.
-/

namespace Published3.Soergel

open _root_.Soergel _root_.Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The Koszul chain `∑ m_I ⊗ ⌊I⌋` of a family of elements `m_I` of `M` indexed by the sets `I` of
`i` variables. -/
noncomputable def familyChain (i p b : ℤ) :
    ({I : Finset (Fin n) // (I.card : ℤ) = i} → M.piece p b) →ₗ[k] Finset (Fin n) → M.carrier where
  toFun m I := if h : (I.card : ℤ) = i then (m ⟨I, h⟩ : M.carrier) else 0
  map_add' m m' := by
    funext I
    by_cases h : (I.card : ℤ) = i <;> simp [h]
  map_smul' c m := by
    funext I
    by_cases h : (I.card : ℤ) = i <;> simp [h]

variable {M}

/-- On a symmetric bimodule the Koszul differential is zero. -/
theorem hochschildDiff_eq_zero (hx : M.xl = M.xr) : M.hochschildDiff = 0 := by
  refine LinearMap.ext fun f => funext fun J => ?_
  simp [hochschildDiff, koszulDiff, hx]

theorem familyChain_mem_hochschildCycles (hx : M.xl = M.xr) (i p b : ℤ)
    (m : {I : Finset (Fin n) // (I.card : ℤ) = i} → M.piece p b) :
    familyChain M i p b m ∈ M.hochschildCycles i p b := by
  refine Submodule.mem_inf.mpr
    ⟨M.mem_koszulChains.mpr fun I => ⟨fun h => ?_, fun h => dif_neg h⟩, ?_⟩
  · rw [familyChain, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h]
    exact (m ⟨I, h⟩).2
  · rw [hochschildDiff_eq_zero hx]
    rfl

theorem hochschildHomologyMap_eq_zero (hd : M.d = 0) (i p b b' : ℤ) (hb : b + 1 = b') :
    hochschildHomologyMap M i p b b' hb = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := hochschildHomology.mk_surjective M i p b x
  rw [hochschildHomologyMap_mk, LinearMap.zero_apply, hochschildHomology.mk_eq_zero_iff]
  have h0 : M.d.compLeft (Finset (Fin n)) (z : Finset (Fin n) → M.carrier) = 0 := by
    funext I
    simp [hd]
  change M.d.compLeft (Finset (Fin n)) (z : Finset (Fin n) → M.carrier) ∈ _
  rw [h0]
  exact zero_mem _

/-- The class in the triply graded homology of the Koszul chain of a family of elements of a
symmetric bimodule. -/
noncomputable def familyClass (hx : M.xl = M.xr) (hd : M.d = 0) (i p b : ℤ) :
    ({I : Finset (Fin n) // (I.card : ℤ) = i} → M.piece p b) →ₗ[k] tripleHomology M i p b :=
  Submodule.mkQ _ ∘ₗ
    ((hochschildHomology.mk M i p b ∘ₗ
      (familyChain M i p b).codRestrict _ (familyChain_mem_hochschildCycles hx i p b)).codRestrict
        (LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl))
        fun _ => by rw [hochschildHomologyMap_eq_zero hd, LinearMap.ker_zero]; trivial)

theorem familyClass_injective (hx : M.xl = M.xr) (hd : M.d = 0) (i p b : ℤ) :
    Function.Injective (familyClass hx hd i p b) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro m hm
  have h1 := (Submodule.Quotient.mk_eq_zero _).mp hm
  obtain ⟨y, hy⟩ := h1
  rw [hochschildHomologyMap_eq_zero hd, LinearMap.zero_apply] at hy
  obtain ⟨f, -, hf⟩ := (hochschildHomology.mk_eq_zero_iff M i p b _).mp hy.symm
  rw [hochschildDiff_eq_zero hx, LinearMap.zero_apply] at hf
  funext I
  have h2 := congrFun hf.symm I.1
  rw [LinearMap.codRestrict_apply, familyChain, LinearMap.coe_mk, AddHom.coe_mk, dif_pos I.2] at h2
  exact Subtype.ext h2

theorem familyClass_surjective (hx : M.xl = M.xr) (hd : M.d = 0) (i p b : ℤ) :
    Function.Surjective (familyClass hx hd i p b) := by
  intro x
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨⟨z, hz⟩, rfl⟩ := hochschildHomology.mk_surjective M i p b y
  have hz1 := M.mem_koszulChains.mp (Submodule.mem_inf.mp hz).1
  refine ⟨fun I => ⟨z I.1, (hz1 I.1).1 I.2⟩, ?_⟩
  refine congrArg (Submodule.mkQ _) (Subtype.ext (congrArg (hochschildHomology.mk M i p b)
    (Subtype.ext (funext fun I => ?_))))
  rw [LinearMap.codRestrict_apply, familyChain, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · rfl
  · exact ((hz1 I).2 h).symm

variable (M)

/-- **The triply graded homology of a symmetric bimodule.** Let `M` be a complex of graded bimodules
over the polynomial ring in `n` variables on which every variable acts in the same way from the
left and from the right, with zero differential; the polynomial ring itself is one. The triply
graded homology of `M` of Hochschild degree `i` is `M` tensored with the `i`-th exterior power of
the space spanned by the variables: a class of polynomial degree `p` and cohomological degree `b` is
the same as a family of elements `m_I` of `M` of these degrees, one for every set `I` of `i`
variables. It is represented by the Koszul chain `∑ m_I ⊗ ⌊I⌋`.

See more: khovanov-triply-graded p.2
See more: khovanov-triply-graded p.7
See more: elias-hogancamp-torus-link-homology p.26 -/
noncomputable def symmetricTripleHomology (hx : M.xl = M.xr) (hd : M.d = 0) (i p b : ℤ) :
    ({I : Finset (Fin n) // (I.card : ℤ) = i} → M.piece p b) ≃ₗ[k] tripleHomology M i p b :=
  LinearEquiv.ofBijective (familyClass hx hd i p b)
    ⟨familyClass_injective hx hd i p b, familyClass_surjective hx hd i p b⟩

end Published3.Soergel
