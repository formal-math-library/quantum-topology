import Canon.Other.Proofs.StableHomotopy.SymmetryHom
import Canon.Other.Proofs.Lemmas.StableHomotopy.SplittingHom

/-!
# The bordism spectra of a symmetry type

The Madsen–Tillmann spectra `Σᵐ MTH(S)` and `Σᵐ MTH(S)^β` of the finite sets `S` of `m` coordinates,
their stabilisation maps, and, for a splitting at a coordinate `s`, the boundary spectrum with its
map into `Σᵐ MTH(S)^β`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

/-- The isomorphism of `{±1}` with the group of order two. -/
def signToTwo : ℤˣ →* TwoGroup where
  toFun e := if e = 1 then 1 else Multiplicative.ofAdd 1
  map_one' := if_pos rfl
  map_mul' x y := by
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
      decide

theorem signToTwo_surjective : Function.Surjective signToTwo := fun g => by
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) g.toAdd with h | h
  · exact ⟨1, Multiplicative.toAdd.injective (by simp [h])⟩
  · exact ⟨-1, Multiplicative.toAdd.injective (by simp [signToTwo, h])⟩

theorem signToTwo_injective : Function.Injective signToTwo := fun x y h => by
  revert x y
  decide

namespace StableSymmetryType

variable (P : StableSymmetryType)

/-- The group `H(S)` over `O(S)`. -/
abbrev plainDatum (S : Finset ℕ) : ThomDatum S where
  K := P.pullback S
  ρ := P.pullbackRho S
  continuous_ρ := P.continuous_pullbackRho S
  N := ⊤
  isClosed_N := isClosed_univ

/-- The Madsen–Tillmann spectrum `Σᵐ MTH(S)`, `m` the number of coordinates in `S`; for
`S = {0, …, n - 1}` this is `Σⁿ MTHₙ`.

-/
def bordismSpectrum (S : Finset ℕ) : Spectrum := (P.plainDatum S).madsenTillmann

/-- The inclusion of `H(S)` in `H(T)`. -/
abbrev plainMap {S T : Finset ℕ} (h : S ⊆ T) : (P.plainDatum S).Map (P.plainDatum T) where
  coord := coordIncl h
  hom := P.pullbackMap h
  continuous_hom := P.continuous_pullbackMap h
  mem_N _ _ := trivial
  extendsMatrix g := P.extendsMatrix_pullbackMap h g

/-- The stabilisation map `Σᵐ MTH(S) → Σᵏ MTH(T)` for `S ⊆ T`.

-/
def bordismMap {S T : Finset ℕ} (h : S ⊆ T) : P.bordismSpectrum S ⟶ P.bordismSpectrum T :=
  (P.plainMap h).spectrumMap

theorem bordismMap_refl (S : Finset ℕ) : P.bordismMap (Finset.Subset.refl S) = 𝟙 _ :=
  ThomDatum.Map.spectrumMap_id _ (fun _ => Subtype.ext rfl)
    (fun _ => Subtype.ext (P.incl_refl _ _))

theorem bordismMap_comp {S T U : Finset ℕ} (h : S ⊆ T) (h' : T ⊆ U) :
    P.bordismMap h ≫ P.bordismMap h' = P.bordismMap (h.trans h') :=
  ThomDatum.Map.spectrumMap_comp _ _ _ (fun _ => Subtype.ext rfl)
    (fun g => (P.pullbackMap_comp h h' g).symm)

/-- The extended group `Ĥ(S)` over `O(S)`, with the subgroup of sign one. -/
abbrev extendedDatum (S : Finset ℕ) (a : ℕ) (hS : Disjoint S (auxiliary a)) : ThomDatum S where
  K := P.extended S a
  ρ := P.extendedRho S a hS
  continuous_ρ := P.continuous_extendedRho S a hS
  N := (signToTwo.comp (P.sign S a)).ker
  isClosed_N := by
    exact (isClosed_discrete (signToTwo ⁻¹' {1})).preimage
      (continuous_fst.comp continuous_subtype_val)

/-- The inclusion of `Ĥ(S)` in `Ĥ(T)`. -/
abbrev extendedDatumMap {S T : Finset ℕ} (a : ℕ) (hS : Disjoint S (auxiliary a))
    (hT : Disjoint T (auxiliary a)) (h : S ⊆ T) :
    (P.extendedDatum S a hS).Map (P.extendedDatum T a hT) where
  coord := coordIncl h
  hom := P.extendedMap a h
  continuous_hom := P.continuous_extendedMap a h
  mem_N _ hn := hn
  extendsMatrix g := P.extendsMatrix_extendedMap h hS hT g

/-- The Madsen–Tillmann spectrum with its involution `β`, `Σᵐ MTH(S)^β`: the extended symmetry
group acts on the Thom spaces through its quotient by the elements of sign one.


-/
def reflectionSpectrum {S : Finset ℕ} {s a : ℕ} (hS : Disjoint S (auxiliary a)) (hsS : s ∈ S) :
    BorelSpectrum TwoGroup :=
  (P.extendedDatum S a hS).betaSpectrum (signToTwo.comp (P.sign S a))
    (signToTwo_surjective.comp (P.sign_surjective hS hsS)) rfl

theorem surjInv_sign {K : Type} [Group K] (χ : K →* ℤˣ)
    (hχ : Function.Surjective (signToTwo.comp χ)) (g : TwoGroup) :
    signToTwo (χ (Function.surjInv hχ g)) = g :=
  Function.surjInv_eq hχ g

theorem reflectionMap_comm {S T : Finset ℕ} {s a : ℕ} (hS : Disjoint S (auxiliary a))
    (hT : Disjoint T (auxiliary a)) (hsS : s ∈ S) (hsT : s ∈ T) (h : S ⊆ T)
    (g : TwoGroup) :
    (P.reflectionSpectrum hS hsS).ρ g ≫ (P.extendedDatumMap a hS hT h).spectrumMap =
      (P.extendedDatumMap a hS hT h).spectrumMap ≫ (P.reflectionSpectrum hT hsT).ρ g := by
  refine ((P.extendedDatumMap a hS hT h).smulHom_comp_spectrumMap _).trans (congrArg (_ ≫ ·) ?_)
  refine ((P.extendedDatum T a hT).smulHom_congr rfl ?_)
  exact (surjInv_sign (P.sign S a) _ g).trans (surjInv_sign (P.sign T a) _ g).symm

/-- The stabilisation `Σᵐ MTH(S)^β → Σᵏ MTH(T)^β` for `S ⊆ T`.

-/
def reflectionMap {S T : Finset ℕ} {s a : ℕ} (hS : Disjoint S (auxiliary a))
    (hT : Disjoint T (auxiliary a)) (hsS : s ∈ S) (hsT : s ∈ T) (h : S ⊆ T)
    : P.reflectionSpectrum hS hsS ⟶ P.reflectionSpectrum hT hsT where
  hom := (P.extendedDatumMap a hS hT h).spectrumMap
  comm := P.reflectionMap_comm hS hT hsS hsT h

variable {P}

namespace Splitting

variable {s a : ℕ} {hs : Disjoint {s} (auxiliary a)} (σ : P.Splitting s a hs)

variable {S T : Finset ℕ} (hS : Disjoint S (auxiliary a)) (hT : Disjoint T (auxiliary a))
  (hsS : s ∈ S) (hsT : s ∈ T)

/-- The group `H(S \ s) × {±1}` over `O(S)` through the splitting, with the subgroup
`H(S \ s)`. -/
abbrev boundaryDatum : ThomDatum S where
  K := P.pullback (S.erase s) × ℤˣ
  ρ := (P.extendedRho S a hS).comp (σ.prodHom hS hsS)
  continuous_ρ := (P.continuous_extendedRho S a hS).comp (σ.continuous_prodHom hS hsS)
  N := (signToTwo.comp (MonoidHom.snd _ _)).ker
  isClosed_N := by exact (isClosed_discrete (signToTwo ⁻¹' {1})).preimage continuous_snd

/-- The model of `Σᵐ⁻¹ MTH(S \ s) ∧ S^(1-σ)` that maps to both legs of the span. -/
def boundarySpectrum : BorelSpectrum TwoGroup :=
  (σ.boundaryDatum hS hsS).betaSpectrum (signToTwo.comp (MonoidHom.snd _ _))
    (signToTwo_surjective.comp Prod.snd_surjective) rfl

/-- The homomorphism into the extended group carries the subgroup of the boundary into the one of
the extended group. -/
theorem prodHom_mem_N (x : (σ.boundaryDatum hS hsS).K) (hx : x ∈ (σ.boundaryDatum hS hsS).N) :
    σ.prodHom hS hsS x ∈ (P.extendedDatum S a hS).N := by
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply] at hx ⊢
  rw [σ.sign_prodHom]
  exact hx

/-- The homomorphism into the extended group, as a map of data. -/
abbrev bulkDatumMap : (σ.boundaryDatum hS hsS).Map (P.extendedDatum S a hS) where
  coord := Function.Embedding.refl _
  hom := σ.prodHom hS hsS
  continuous_hom := σ.continuous_prodHom hS hsS
  mem_N := σ.prodHom_mem_N hS hsS
  extendsMatrix _ := ⟨fun _ _ => rfl, fun x y h => absurd h (by simp)⟩

theorem toBulk_comm (g : TwoGroup) :
    (σ.boundarySpectrum hS hsS).ρ g ≫ (σ.bulkDatumMap hS hsS).spectrumMap =
      (σ.bulkDatumMap hS hsS).spectrumMap ≫ (P.reflectionSpectrum hS hsS).ρ g := by
  refine ((σ.bulkDatumMap hS hsS).smulHom_comp_spectrumMap _).trans (congrArg (_ ≫ ·) ?_)
  refine ((P.extendedDatum S a hS).smulHom_congr rfl ?_)
  refine Eq.trans ?_ (surjInv_sign (P.sign S a) _ g).symm
  exact (congrArg signToTwo (σ.sign_prodHom hS hsS _)).trans
    (Function.surjInv_eq (f := signToTwo.comp (MonoidHom.snd _ _))
      (signToTwo_surjective.comp Prod.snd_surjective) g)

/-- The leg of the span into the reflection spectrum, induced by the splitting.

-/
def toBulk : σ.boundarySpectrum hS hsS ⟶ P.reflectionSpectrum hS hsS where
  hom := (σ.bulkDatumMap hS hsS).spectrumMap
  comm := σ.toBulk_comm hS hsS

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
