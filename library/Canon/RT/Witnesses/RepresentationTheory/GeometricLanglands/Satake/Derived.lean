import Canon.RepresentationTheory.GeometricLanglands.Satake.Derived
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Center.Linear

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Satake.Derived

/-- `ǧ` for `Ǧ = 𝔾_m`, the line `ℚ` with the adjoint action of `ℚˣ` (trivial, as `𝔾_m` is
commutative). -/
abbrev gmLie : Rep.{0} ℚ ℚˣ := Rep.trivial ℚ ℚˣ ℚ

/-- The rank of `Λ(ξ)` in degree `n` (`1` in degrees `0` and `-1`). -/
def extRank (n : ℤ) : ℕ := if n = 0 ∨ n = -1 then 1 else 0

/-- The rank of the skyscraper `ℚ₀ = Λ(ξ)/(ξ)` in degree `n` (`1` in degree `0`). -/
def skyRank (n : ℤ) : ℕ := if n = 0 then 1 else 0

/-- The trivial `ℚˣ`-representation `ℚ^m`. -/
abbrev trivRep (m : ℕ) : Rep.{0} ℚ ℚˣ := Rep.trivial ℚ ℚˣ (Fin m → ℚ)

/-- The equivariant map `ℚ^m → ℚ^n`, `v ↦ (Σₐ vₐ, …, Σₐ vₐ)`. -/
def sumMap (m n : ℕ) : trivRep m ⟶ trivRep n :=
  Rep.ofHom ⟨LinearMap.pi fun _ => ∑ a, LinearMap.proj a, fun _ => rfl⟩

/-- `sumMap 1 1` is the identity of `ℚ`, in particular nonzero. -/
theorem sumMap_one_one_ne_zero : sumMap 1 1 ≠ 0 := by
  intro h
  have := congrFun (congrArg (fun f : trivRep 1 ⟶ trivRep 1 => f.hom (fun _ => 1)) h) 0
  simp [sumMap] at this
  exact one_ne_zero (this.trans rfl)

/-- The complex underlying `Λ(ξ)`, `ξ` in degree `-1`, zero differential. -/
def extComplex : CochainComplex (Rep.{0} ℚ ℚˣ) ℤ where
  X n := trivRep (extRank n)
  d _ _ := 0

/-- The complex underlying `ℚ₀`, `ℚ` in degree `0`. -/
def skyComplex : CochainComplex (Rep.{0} ℚ ℚˣ) ℤ where
  X n := trivRep (skyRank n)
  d _ _ := 0

/-- The structure sheaf `O = Sym(ǧ^*[1]) = Λ(ξ)` of `ǧ[-1]/Ǧ` for `Ǧ = 𝔾_m`, the free
`Sym(ǧ^*[1])`-module of rank one: `ℚ·1` in degree `0`, `ℚ·ξ` in degree `-1`, coaction
`1 ↦ e ⊗ ξ` (`ξ = e^*` acting by `1 ↦ ξ`), zero otherwise.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.5, prose (p. 13). -/
def structureSheaf : ShiftedSymModule gmLie where
  complex := extComplex
  coact j i := if j = 0 ∧ i = -1 then sumMap _ _ ≫ (λ_ _).inv else 0
  shape j i h := if_neg (by rintro ⟨rfl, rfl⟩; exact h (by norm_num))
  coact_d _ _ := by simp [extComplex]; exact neg_zero.symm
  coact_coact a b c := by
    by_cases h1 : a = 0 ∧ b = -1
    · have h2 : ¬ (b = 0 ∧ c = -1) := by omega
      simp [h2]
    · simp [h1]

/-- The coaction `O^0 → ǧ ⊗ O^{-1}` of the structure sheaf is nonzero (`ξ · 1 = ξ ≠ 0`). -/
theorem structureSheaf_coact_ne_zero : structureSheaf.coact 0 (-1) ≠ 0 := by
  have e : structureSheaf.coact 0 (-1) = sumMap 1 1 ≫ (λ_ (trivRep 1)).inv := by
    dsimp only [structureSheaf]
    exact if_pos ⟨rfl, rfl⟩
  rw [e]
  intro h
  apply sumMap_one_one_ne_zero
  have h' := congrArg (· ≫ (λ_ (trivRep 1)).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  erw [zero_comp] at h'
  exact h'

/-- The skyscraper `ℚ₀ = Λ(ξ)/(ξ)` at `0 ∈ ǧ[-1]`: `ℚ` in degree `0`, zero coaction. -/
def skyscraper : ShiftedSymModule gmLie where
  complex := skyComplex
  coact _ _ := 0
  shape _ _ _ := rfl
  coact_d _ _ := by simp
  coact_coact _ _ _ := by simp

/-- The augmentation `O = Λ(ξ) → Λ(ξ)/(ξ) = ℚ₀`: the identity in degree `0`, zero in degree `-1`;
it kills `ξ`, so it commutes with the coactions.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.5, prose (p. 13). -/
def augmentation : ShiftedSymModule.Hom structureSheaf skyscraper where
  hom :=
    { f n := if n = 0 then sumMap _ _ else 0
      comm' _ _ _ := by simp [structureSheaf, skyscraper, extComplex, skyComplex] }
  comm j i := by
    by_cases h : j = 0 ∧ i = -1
    · obtain ⟨rfl, rfl⟩ := h
      simp only [structureSheaf, skyscraper]
      simp
      erw [MonoidalPreadditive.whiskerLeft_zero, comp_zero]
    · simp [structureSheaf, skyscraper, h]

/-- The augmentation is nonzero in degree `0`. -/
theorem augmentation_hom_f_zero_ne_zero : augmentation.hom.f 0 ≠ 0 := by
  exact sumMap_one_one_ne_zero

/-- `R = O(ť) = ℚ[t]` for `ť = 𝔸¹`. -/
abbrev tRing : Type := Polynomial ℚ

/-- The maximal ideal `𝔪₀ = (t)` of `0 ∈ ť`. -/
abbrev maxZero : Ideal tRing := Ideal.span {Polynomial.X}

/-- The completion `Ô = ℚ[[t]]` of `O(ť)` at `0`. -/
abbrev tCompletion : Type := AdicCompletion maxZero tRing

/-- The first-order neighbourhood `R/𝔪₀² = ℚ[t]/(t²)` of `0`. -/
abbrev tThick : Type := tRing ⧸ maxZero ^ 2

/-- `Ô → R/𝔪₀²`. -/
abbrev evalThick : tCompletion →+* tThick := (AdicCompletion.evalₐ maxZero 2).toRingHom

/-- `Ô → R/𝔪₀²` restricts to the quotient map on `R`. -/
theorem evalThick_comp_algebraMap :
    evalThick.comp (algebraMap tRing tCompletion) = Ideal.Quotient.mk (maxZero ^ 2) :=
  RingHom.ext fun r => by simp

/-- `Φ_diag` for `ť = 𝔸¹`: `𝒞 = O(ť)`-mod, `𝒞' = Ô`-mod (`res` the base change to the completion,
`a` the `Ô`-action), `𝒟 = O(ť)/𝔪₀²`-mod with the log monodromy `t` acting nilpotently (`m` the
`O(ť)`-action), `Φ` the base change to `O(ť)/𝔪₀²`. The monodromy extends to `Ô` through
`Ô → O(ť)/𝔪₀²` and `Φ_diag` is the base change along it.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §4.3 (p. 26). -/
def phiDiagAffineLine :
    Functor.AdicLift maxZero
      (ModuleCat.extendScalars.{0} (algebraMap tRing tCompletion))
      (ModuleCat.extendScalars.{0} (Ideal.Quotient.mk (maxZero ^ 2)))
      (Linear.toCatCenter tCompletion (ModuleCat.{0} tCompletion))
      ((Linear.toCatCenter tThick (ModuleCat.{0} tThick)).comp
        (Ideal.Quotient.mk (maxZero ^ 2))) where
  monodromy := (Linear.toCatCenter tThick (ModuleCat.{0} tThick)).comp evalThick
  monodromy_comp := by rw [RingHom.comp_assoc, evalThick_comp_algebraMap]
  lift := ModuleCat.extendScalars.{0} evalThick
  iso := (ModuleCat.extendScalarsComp _ _).symm ≪≫
    eqToIso (congrArg ModuleCat.extendScalars.{0} evalThick_comp_algebraMap)
  map_app r X := by
    ext x
    simp only [Linear.toCatCenter_apply_app, RingHom.comp_apply, Functor.id_obj]
    erw [ModuleCat.ExtendScalars.map_tmul]
    let _ : Module tCompletion tThick := Module.compHom _ evalThick
    exact (TensorProduct.smul_tmul r (1 : tThick) x).symm

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Satake.Derived
