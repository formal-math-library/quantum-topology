/-
The map induced on Hochschild homology by a map of graded bimodules, and the Hochschild homology
of a sum of shifted graded bimodules.
-/
import Canon.Soergel.HochschildHomology
import Canon.Soergel.HomotopyData

/-!
# Functoriality and additivity of Hochschild homology

Hochschild homology of graded bimodules over the polynomial ring `R` in `n` variables is a covariant
functor of the bimodule: a map of bimodules, applied to the coefficients of the Koszul cycles, gives
a map of the homology groups.  The functor is additive: if a bimodule is the direct sum of finitely
many shifted bimodules, its homology is the product of the homology groups of these, shifted in the
same way.

## Main definitions

* `Published3.hochschildHomologyMap`: the map induced by a homogeneous map of bimodules;
* `Published3.IsShiftedSum`: maps that present a bimodule as a direct sum of shifted bimodules;
* `Published3.IsShiftedSum.hochschildHomologyEquiv`: the homology of such a sum.
-/

noncomputable section

namespace Published3

open Soergel Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N P : BimoduleComplex k n}

/-! ### Functoriality -/

/-- A map of bimodules, applied to the coefficients, commutes with the Koszul differential. -/
theorem hochschildDiff_compLeft {s t : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N s t f) (φ : Finset (Fin n) → M.carrier) :
    N.hochschildDiff (f.compLeft (Finset (Fin n)) φ) =
      f.compLeft (Finset (Fin n)) (M.hochschildDiff φ) := by
  funext J
  simp only [hochschildDiff, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compLeft_apply,
    Function.comp_apply, map_sum, map_zsmul, LinearMap.sub_apply, map_sub, hf.xl, hf.xr]

/-- A homogeneous map of bimodules, applied to the coefficients, moves the degrees of Koszul chains.
-/
theorem compLeft_mem_koszulChains {s t : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N s t f) {i p b p' b' : ℤ} (hp : p + s = p') (hb : b + t = b')
    {φ : Finset (Fin n) → M.carrier} (hφ : φ ∈ M.koszulChains i p b) :
    f.compLeft (Finset (Fin n)) φ ∈ N.koszulChains i p' b' := by
  subst hp hb
  rw [mem_koszulChains] at hφ ⊢
  refine fun I => ⟨fun hI => hf.mem p b _ ((hφ I).1 hI), fun hI => ?_⟩
  rw [LinearMap.compLeft_apply, Function.comp_apply, (hφ I).2 hI, map_zero]

/-- A homogeneous map of bimodules sends Koszul cycles to Koszul cycles. -/
theorem compLeft_mem_hochschildCycles {s t : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N s t f) {i p b p' b' : ℤ} (hp : p + s = p') (hb : b + t = b')
    (φ : Finset (Fin n) → M.carrier) (hφ : φ ∈ M.hochschildCycles i p b) :
    f.compLeft (Finset (Fin n)) φ ∈ N.hochschildCycles i p' b' := by
  refine Submodule.mem_inf.2 ⟨compLeft_mem_koszulChains hf hp hb hφ.1, ?_⟩
  rw [LinearMap.mem_ker, hochschildDiff_compLeft hf, LinearMap.mem_ker.1 hφ.2, map_zero]

/-- A homogeneous map of bimodules sends Koszul boundaries to Koszul boundaries. -/
theorem compLeft_mem_hochschildBoundaries {s t : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N s t f) {i p b p' b' : ℤ} (hp : p + s = p') (hb : b + t = b')
    {φ : Finset (Fin n) → M.carrier} (hφ : φ ∈ M.hochschildBoundaries i p b) :
    f.compLeft (Finset (Fin n)) φ ∈ N.hochschildBoundaries i p' b' := by
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  exact ⟨_, compLeft_mem_koszulChains hf (by omega) hb hψ, hochschildDiff_compLeft hf ψ⟩

/-- The map `HH_i(R, f)` that a homogeneous map `f : M → N` of graded bimodules induces on
**Hochschild homology**, which is a covariant functor of the bimodule: `f` is applied to the
coefficients of the Koszul cycles.  If `f` raises the internal degree by `s` and the homological
degree by `t`, so does the induced map.

See more: khovanov-triply-graded p.2
Convention: the bimodules are the terms of complexes and `f` may change both degrees; it need not commute with the differentials of the complexes. -/
def hochschildHomologyMap {s t : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N s t f)
    (i p b p' b' : ℤ) (hp : p + s = p') (hb : b + t = b') :
    hochschildHomology M i p b →ₗ[k] hochschildHomology N i p' b' :=
  Submodule.mapQ ((M.hochschildBoundaries i p b).submoduleOf (M.hochschildCycles i p b))
    ((N.hochschildBoundaries i p' b').submoduleOf (N.hochschildCycles i p' b'))
    ((f.compLeft (Finset (Fin n))).restrict (compLeft_mem_hochschildCycles hf hp hb))
    fun _ hφ => compLeft_mem_hochschildBoundaries hf hp hb hφ

/-- The induced map on the class of a Koszul cycle. -/
theorem hochschildHomologyMap_mk {s t : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N s t f) (i p b p' b' : ℤ) (hp : p + s = p') (hb : b + t = b')
    (x : ↥(M.hochschildCycles i p b)) :
    hochschildHomologyMap hf i p b p' b' hp hb (hochschildHomology.mk M i p b x) =
      hochschildHomology.mk N i p' b'
        ⟨f.compLeft (Finset (Fin n)) x, compLeft_mem_hochschildCycles hf hp hb x x.2⟩ :=
  rfl

/-! ### Additivity -/

variable {ι : Type*} [Fintype ι] {Q : ι → BimoduleComplex k n} {s t : ι → ℤ}
  {f : ∀ r, (Q r).carrier →ₗ[k] M.carrier}

/-- The maps `f r : Q r → M` present the graded bimodule `M` as the **direct sum of the shifted
bimodules** `Q r`, finitely many: the map `f r` is a map of bimodules that raises the internal
degree by `s r` and the homological degree by `t r`, and every element of `M` is the sum of the
images `f r (x r)` for exactly one family `x`.

See more: khovanov-triply-graded p.14
See more: elias-hogancamp-torus-link-homology p.17
Convention: the differentials of the complexes play no role; the summand `Q r` is shifted up by `s r` and `t r`. -/
structure IsShiftedSum (M : BimoduleComplex k n) (Q : ι → BimoduleComplex k n) (s t : ι → ℤ)
    (f : ∀ r, (Q r).carrier →ₗ[k] M.carrier) : Prop where
  isBimodHom : ∀ r, IsBimodHom (Q r) M (s r) (t r) (f r)
  bijective : Function.Bijective fun x : ∀ r, (Q r).carrier => ∑ r, f r (x r)

namespace IsShiftedSum

/-- A homogeneous map of bimodules commutes with the projections to the parts of one bidegree. -/
theorem proj_apply {s t : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N s t f)
    {p b p' b' : ℤ} (hp : p + s = p') (hb : b + t = b') (m : M.carrier) :
    Internal.proj (fun q : ℤ × ℤ => N.piece q.1 q.2) N.isInternal (p', b') (f m) =
      f (Internal.proj (fun q : ℤ × ℤ => M.piece q.1 q.2) M.isInternal (p, b) m) := by
  subst hp hb
  refine LinearMap.congr_fun
    (f := Internal.proj (fun q : ℤ × ℤ => N.piece q.1 q.2) N.isInternal (p + s, b + t) ∘ₗ f)
    (g := f ∘ₗ Internal.proj (fun q : ℤ × ℤ => M.piece q.1 q.2) M.isInternal (p, b))
    (Internal.ext_of_isInternal (fun q : ℤ × ℤ => M.piece q.1 q.2) M.isInternal ?_) m
  rintro ⟨c, d⟩ v hv
  have hfv := hf.mem c d v hv
  simp only [LinearMap.coe_comp, Function.comp_apply]
  by_cases h : (p, b) = (c, d)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [Internal.proj_of_mem (fun q : ℤ × ℤ => M.piece q.1 q.2) _ hv,
      Internal.proj_of_mem (fun q : ℤ × ℤ => N.piece q.1 q.2) _ hfv]
  · rw [Internal.proj_of_mem_ne (fun q : ℤ × ℤ => M.piece q.1 q.2) _ h hv, map_zero,
      Internal.proj_of_mem_ne (fun q : ℤ × ℤ => N.piece q.1 q.2) _ (j := (c + s, d + t)) _ hfv]
    intro h'
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    exact h (Prod.ext (by simpa using h1) (by simpa using h2))

/-- The projections of a sum of shifted bimodules to its summands are homogeneous maps of
bimodules. -/
theorem exists_projections (h : IsShiftedSum M Q s t f) :
    ∃ g : ∀ r, M.carrier →ₗ[k] (Q r).carrier, (∀ r, IsBimodHom M (Q r) (-s r) (-t r) (g r)) ∧
      (∀ m, ∑ r, f r (g r m) = m) ∧
      ∀ (x : ∀ r, (Q r).carrier) (r : ι), g r (∑ r, f r (x r)) = x r := by
  let e : (∀ r, (Q r).carrier) ≃ₗ[k] M.carrier :=
    LinearEquiv.ofBijective (∑ r, f r ∘ₗ LinearMap.proj r) (by
      convert h.bijective using 1
      funext x
      simp)
  have he : ∀ x, e x = ∑ r, f r (x r) := fun x => by
    simp [e]
  have hinj : ∀ x y, e x = e y → x = y := fun x y => e.injective.eq_iff.1
  refine ⟨fun r => LinearMap.proj r ∘ₗ e.symm.toLinearMap, fun r => ⟨fun i m => ?_, fun i m => ?_,
    fun p b m hm => ?_⟩, fun m => ?_, fun x r => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective m
    have : e.symm (M.xl i (e x)) = fun r => (Q r).xl i (x r) := hinj _ _ (by
      rw [e.apply_symm_apply, he, he, map_sum]
      exact Finset.sum_congr rfl fun r _ => ((h.isBimodHom r).xl i (x r)).symm)
    simp [this]
  · obtain ⟨x, rfl⟩ := e.surjective m
    have : e.symm (M.xr i (e x)) = fun r => (Q r).xr i (x r) := hinj _ _ (by
      rw [e.apply_symm_apply, he, he, map_sum]
      exact Finset.sum_congr rfl fun r _ => ((h.isBimodHom r).xr i (x r)).symm)
    simp [this]
  · obtain ⟨x, rfl⟩ := e.surjective m
    have : x = fun r => Internal.proj (fun q : ℤ × ℤ => (Q r).piece q.1 q.2) (Q r).isInternal
        (p - s r, b - t r) (x r) := hinj _ _ (by
      conv_lhs => rw [← Internal.proj_of_mem (fun q : ℤ × ℤ => M.piece q.1 q.2) M.isInternal
        (i := (p, b)) hm]
      rw [he, he, map_sum]
      exact Finset.sum_congr rfl fun r _ =>
        proj_apply (h.isBimodHom r) (sub_add_cancel _ _) (sub_add_cancel _ _) (x r))
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
      LinearMap.proj_apply, ← sub_eq_add_neg]
    rw [congrFun this r]
    exact Internal.proj_mem (fun q : ℤ × ℤ => (Q r).piece q.1 q.2) (Q r).isInternal
      (p - s r, b - t r) (x r)
  · exact (he _).symm.trans (e.apply_symm_apply m)
  · rw [← he]
    simp

/-- The sum of the maps that the inclusions of the summands induce is a bijection. -/
theorem bijective_sum_hochschildHomologyMap (h : IsShiftedSum M Q s t f) (i p b : ℤ) :
    Function.Bijective (∑ r, hochschildHomologyMap (h.isBimodHom r) i (p - s r) (b - t r) p b
      (sub_add_cancel _ _) (sub_add_cancel _ _) ∘ₗ LinearMap.proj r :
        (∀ r, hochschildHomology (Q r) i (p - s r) (b - t r)) →ₗ[k]
          hochschildHomology M i p b) := by
  obtain ⟨g, hg, hfg, hgf⟩ := h.exists_projections
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · choose c hc using fun r => hochschildHomology.mk_surjective (Q r) i (p - s r) (b - t r) (x r)
    obtain rfl : (fun r => hochschildHomology.mk (Q r) i (p - s r) (b - t r) (c r)) = x := funext hc
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.proj_apply, hochschildHomologyMap_mk, ← map_sum,
      hochschildHomology.mk_eq_zero_iff] at hx
    funext r
    refine (hochschildHomology.mk_eq_zero_iff _ _ _ _ _).2 ?_
    have := compLeft_mem_hochschildBoundaries (hg r) (p' := p - s r) (b' := b - t r)
      (sub_eq_add_neg _ _).symm (sub_eq_add_neg _ _).symm hx
    convert this using 1
    funext J
    simp [← hgf (fun r => (c r : Finset (Fin n) → (Q r).carrier) J) r]
  · obtain ⟨c, rfl⟩ := hochschildHomology.mk_surjective M i p b y
    refine ⟨fun r => hochschildHomology.mk (Q r) i (p - s r) (b - t r)
      ⟨(g r).compLeft (Finset (Fin n)) c, compLeft_mem_hochschildCycles (hg r)
        (sub_eq_add_neg _ _).symm (sub_eq_add_neg _ _).symm c c.2⟩, ?_⟩
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.proj_apply, hochschildHomologyMap_mk, ← map_sum]
    congr 1
    refine Subtype.ext (funext fun J => ?_)
    simp [hfg]

/-- **Additivity of Hochschild homology.** If the graded bimodule `M` is the direct sum of the
bimodules `Q r`, shifted up by `s r` in the internal and by `t r` in the homological degree, then
the Hochschild homology of `M` is the product of the Hochschild homology groups of the `Q r`,
shifted by the same amounts: the isomorphism is the sum of the maps that the inclusions of the
summands induce.

See more: khovanov-triply-graded p.2
See more: hogancamp-mellit-torus-link-homology p.9
Convention: this is about Hochschild homology; the second source says it of the cohomology, which is the same up to the degrees. -/
def hochschildHomologyEquiv (h : IsShiftedSum M Q s t f) (i p b : ℤ) :
    (∀ r, hochschildHomology (Q r) i (p - s r) (b - t r)) ≃ₗ[k] hochschildHomology M i p b :=
  LinearEquiv.ofBijective (∑ r, hochschildHomologyMap (h.isBimodHom r) i (p - s r) (b - t r) p b
    (sub_add_cancel _ _) (sub_add_cancel _ _) ∘ₗ LinearMap.proj r)
    (h.bijective_sum_hochschildHomologyMap i p b)

end IsShiftedSum

end Published3
