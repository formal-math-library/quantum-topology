import Canon.Algebra.Homology.DerivedCategory.DGAlgebra
import Mathlib.RingTheory.PowerSeries.Basic

open CategoryTheory Limits Simplicial

namespace RT.Witnesses.Algebra.Homology.DerivedCategory.DGAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The open ideal `tⁿ ℚ[[t]]` of the abelian Lie algebra `ℚ[[t]]`, as the kernel of the
first `n` coefficients. -/
noncomputable def arcIdeal (n : ℕ) : LieIdeal ℚ (PowerSeries ℚ) :=
  { LinearMap.ker (LinearMap.pi fun i : Fin n => PowerSeries.coeff (R := ℚ) (i : ℕ)) with
    lie_mem := fun {x m} _ => by
      show ⁅x, m⁆ ∈ LinearMap.ker _
      rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
      exact Submodule.zero_mem _ }

/-- Membership in `arcIdeal n` is the vanishing of the first `n` coefficients. -/
theorem mem_arcIdeal {n : ℕ} {φ : PowerSeries ℚ} :
    φ ∈ arcIdeal n ↔ ∀ i : Fin n, PowerSeries.coeff (R := ℚ) (i : ℕ) φ = 0 := by
  show φ ∈ LinearMap.ker _ ↔ _
  rw [LinearMap.mem_ker, funext_iff]
  rfl

/-- The quotient `ℚ[[t]] / tⁿ` is finite-dimensional. -/
theorem finite_quotient_arcIdeal (n : ℕ) :
    Module.Finite ℚ (PowerSeries ℚ ⧸ (arcIdeal n).toSubmodule) :=
  Module.Finite.equiv
    (LinearMap.quotKerEquivRange (LinearMap.pi fun i : Fin n => PowerSeries.coeff (R := ℚ) i)).symm

/-- The arc algebra `ℚ[[t]] = lim ℚ[t]/tⁿ` (the Lie algebra of the arc group `𝔾_a(O)`, abelian)
as a profinite-dimensional Lie algebra: `h_n = tⁿ ℚ[[t]]`, of codimension `n`, with `⋂ h_n = 0` and
`ℚ[[t]]` complete (a compatible family of truncations is a power series).
See more: Raskin, *W-algebras and Whittaker categories*, §A.27, unnumbered (profinite `h = lim h/I`).
Catalogue: rt-con-lie-algebra-cohomology. -/
noncomputable def arcProfiniteStructure : LieAlgebra.ProfiniteStructure ℚ (PowerSeries ℚ) ℕ where
  ideal := arcIdeal
  antitone m n hmn φ hφ := by
    rw [mem_arcIdeal] at hφ ⊢
    exact fun i => hφ ⟨i, lt_of_lt_of_le i.2 hmn⟩
  finiteCodim := finite_quotient_arcIdeal
  iInf_eq_bot := by
    refine eq_bot_iff.2 fun φ hφ => ?_
    rw [LieSubmodule.mem_bot]
    ext n
    have := (LieSubmodule.mem_iInf _).1 hφ (n + 1)
    rw [mem_arcIdeal] at this
    simpa using this ⟨n, n.lt_succ_self⟩
  complete f hf := by
    refine ⟨PowerSeries.mk fun n => PowerSeries.coeff (R := ℚ) n (f (n + 1)), fun i => ?_⟩
    rw [mem_arcIdeal]
    rintro ⟨n, hn⟩
    have h := hf (n + 1) i (Nat.succ_le_of_lt hn)
    rw [mem_arcIdeal] at h
    have h' := h ⟨n, n.lt_succ_self⟩
    simp only [map_sub, PowerSeries.coeff_mk] at h' ⊢
    rw [sub_eq_zero] at h' ⊢
    exact h'.symm

/-- `ℚ[x₁, x₂]`, the functions on `X̌ = ℚ²`, as a commutative `ℚ`-algebra. -/
noncomputable abbrev planeFunctions : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (MvPolynomial (Fin 2) ℚ)

/-- `S₂` acts on `ℚ[x₁, x₂]` by permuting the variables. -/
noncomputable def swapAction : Equiv.Perm (Fin 2) →* End planeFunctions where
  toFun σ := CommAlgCat.ofHom (MvPolynomial.rename σ)
  map_one' := by
    apply CommAlgCat.hom_ext
    exact MvPolynomial.rename_id
  map_mul' σ τ := by
    rw [End.mul_def]
    apply CommAlgCat.hom_ext
    refine MvPolynomial.algHom_ext fun i => ?_
    simp

/-- `ℚ[x₁, x₂]` with the `S₂`-action, constant as a simplicial algebra. -/
noncomputable def planeO : SingleObj (Equiv.Perm (Fin 2)) ⥤ SimplicialObject (CommAlgCat.{0} ℚ) :=
  SingleObj.functor swapAction ⋙ SimplicialObject.const _

/-- The model case of the source: `S₂` acting on `X̌ = ℚ²` by swapping the coordinates, on the
ring of functions `O = ℚ[x₁, x₂]`; `O` is polynomial, so `id : O ⟶ O` is a free resolution.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §11.3(i), footnote 93.
Catalogue: rt-con-explicit-model-derived-1-coinvariants. -/
noncomputable def planeFreeResolution : SimplicialObject.FreeResolution ℚ planeO where
  P := planeO
  π := 𝟙 _
  quasiIso := by
    simp only [NatTrans.id_app, Functor.whiskerRight_id']
    infer_instance
  gen _ := Fin 2
  equiv _ := AlgEquiv.refl
  σGen _ := id
  σ_equiv _ _ := rfl

end RT.Witnesses.Algebra.Homology.DerivedCategory.DGAlgebra
