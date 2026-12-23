import Canon.Other.Proofs.StableHomotopy.ReflectionPositive
import Canon.Other.Proofs.StableHomotopy.SymmetrySpectra

/-!
# The span of a splitting

For a splitting at a coordinate `s` the boundary spectrum maps to `γ Σᵐ⁻¹ MTH(S \ s)` by reading
the line of the frame vector at `s` as a loop coordinate. With the map into the bulk this is the
span of restriction data, natural in the set of coordinates.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

namespace StableSymmetryType

variable {P : StableSymmetryType}

namespace Splitting

variable {s a : ℕ} {hs : Disjoint {s} (auxiliary a)} (σ : P.Splitting s a hs)
  {S T : Finset ℕ} (hS : Disjoint S (auxiliary a)) (hT : Disjoint T (auxiliary a))
  (hsS : s ∈ S) (hsT : s ∈ T)

theorem coord_cases (i : S) : (i : ℕ) = s ∨ ∃ j : S.erase s, coordIncl (S.erase_subset s) j = i :=
  (em ((i : ℕ) = s)).imp id fun h => ⟨⟨i, Finset.mem_erase.2 ⟨h, i.2⟩⟩, Subtype.ext rfl⟩

theorem extendsMatrix_boundary (x : P.pullback (S.erase s) × ℤˣ) (hx : x.2 = 1) :
    ExtendsMatrix (coordIncl (S.erase_subset s)) (P.pullbackRho (S.erase s) x.1).1
      (P.extendedRho S a hS (σ.prodHom hS hsS x)).1 := by
  have h := P.extendsMatrix_pullbackMap (S.erase_subset s) x.1
  refine ⟨fun i j => ?_, fun i j hij => ?_⟩ <;>
    rw [extendedRho_prodHom_apply, hx] <;>
    simp only [Units.val_one, Int.cast_one, ite_self, mul_one]
  · exact h.1 i j
  · exact h.2 i j hij

/-- The contraction of the coordinate `s`. -/
abbrev contraction : (σ.boundaryDatum hS hsS).Contraction (P.plainDatum (S.erase s)) where
  coord := coordIncl (S.erase_subset s)
  special := ⟨s, hsS⟩
  coord_ne i h := (Finset.mem_erase.1 i.2).1 (congrArg Subtype.val h)
  exists_coord i h := (coord_cases i).resolve_left fun e => h (Subtype.ext e)
  hom := MonoidHom.fst _ _
  continuous_hom := continuous_fst
  mem_N _ _ := trivial
  extendsMatrix x hx := σ.extendsMatrix_boundary hS hsS x (signToTwo_injective (by simpa using hx))

theorem scales (x : P.pullback (S.erase s) × ℤˣ) : (σ.contraction hS hsS).Scales x x.2 := by
  obtain ⟨h1, h2⟩ := P.extendsMatrix_pullbackMap (S.erase_subset s) x.1
  have hr : (⟨s, hsS⟩ : S) ∉ Set.range (coordIncl (S.erase_subset s)) := fun ⟨i, hi⟩ =>
    (Finset.mem_erase.1 i.2).1 (congrArg Subtype.val hi)
  refine ⟨fun i j => ?_, fun b => ⟨?_, ?_⟩⟩
  · change (P.extendedRho S a hS (σ.prodHom hS hsS x)).1 _ _ = _
    rw [extendedRho_prodHom_apply, h1, coe_coordIncl, if_neg (Finset.mem_erase.1 j.2).1, mul_one]
    rfl
  · change (P.extendedRho S a hS (σ.prodHom hS hsS x)).1 _ _ = _
    rw [extendedRho_prodHom_apply, h2 _ b (Or.inl hr)]
    by_cases hb : (⟨s, hsS⟩ : S) = b
    · subst hb; simp
    · simp [hb]
  · change (P.extendedRho S a hS (σ.prodHom hS hsS x)).1 _ _ = _
    rw [extendedRho_prodHom_apply, h2 b _ (Or.inr hr)]
    by_cases hb : (⟨s, hsS⟩ : S) = b
    · subst hb; simp
    · simp [hb, Ne.symm hb]

/-- The leg of the span to the twist of the spectrum in one dimension less: the line of the frame
vector at `s` becomes the loop coordinate, which the reflection reverses. -/
def toPositive :
    σ.boundarySpectrum hS hsS ⟶ gammaTwistFunctor.obj (P.bordismSpectrum (S.erase s)) where
  hom := (σ.contraction hS hsS).spectrumMap
  comm g := by
    refine ((σ.contraction hS hsS).smulHom_comp_spectrumMap (σ.scales hS hsS _) trivial).trans
      (congrArg (_ ≫ ·) ?_)
    have h : signToTwo (Function.surjInv
      (f := signToTwo.comp (MonoidHom.snd (P.pullback (S.erase s)) ℤˣ))
      (signToTwo_surjective.comp Prod.snd_surjective) g).2 = g :=
      Function.surjInv_eq (f := signToTwo.comp (MonoidHom.snd (P.pullback (S.erase s)) ℤˣ))
        (signToTwo_surjective.comp Prod.snd_surjective) g
    rcases Int.units_eq_one_or (Function.surjInv
      (f := signToTwo.comp (MonoidHom.snd (P.pullback (S.erase s)) ℤˣ))
      (signToTwo_surjective.comp Prod.snd_surjective) g).2 with he | he
    · rw [if_pos he]
      rw [he, map_one] at h
      subst h
      exact (map_one (gammaTwistFunctor.obj (P.bordismSpectrum (S.erase s))).ρ).symm
    · rw [if_neg (by rw [he]; decide)]
      rw [he] at h
      subst h
      symm
      change (if (signToTwo (-1)).toAdd = 0 then 𝟙 _ else _) = _
      exact if_neg (by decide)

/-- The restriction data of reflection positivity on the coordinates `S`: the span
`Σᵐ MTH(S)^β ⟵ boundary ⟶ γ Σᵐ⁻¹ MTH(S \ s)`. -/
def span : RestrictionData where
  bulk := P.reflectionSpectrum hS hsS
  boundary := σ.boundarySpectrum hS hsS
  positive := P.bordismSpectrum (S.erase s)
  incl := σ.toBulk hS hsS
  proj := σ.toPositive hS hsS

/-- The map of boundary data for `S ⊆ T`. -/
abbrev boundaryDatumMap (h : S ⊆ T) :
    (σ.boundaryDatum hS hsS).Map (σ.boundaryDatum hT hsT) where
  coord := coordIncl h
  hom := (P.pullbackMap (Finset.erase_subset_erase s h)).prodMap (MonoidHom.id _)
  continuous_hom :=
    ((P.continuous_pullbackMap (Finset.erase_subset_erase s h)).comp continuous_fst).prodMk
      continuous_snd
  mem_N _ hn := hn
  extendsMatrix x := by
    have e := σ.prodHom_extendedMap hS hsS hT h x
    have h' := P.extendsMatrix_extendedMap h hS hT (σ.prodHom hS hsS x)
    rw [e] at h'
    exact h'

/-- The map of the boundary spectra for `S ⊆ T`. -/
def boundaryMap (h : S ⊆ T) : σ.boundarySpectrum hS hsS ⟶ σ.boundarySpectrum hT hsT where
  hom := (σ.boundaryDatumMap hS hT hsS hsT h).spectrumMap
  comm g := by
    refine ((σ.boundaryDatumMap hS hT hsS hsT h).smulHom_comp_spectrumMap _).trans
      (congrArg (_ ≫ ·) ((σ.boundaryDatum hT hsT).smulHom_congr rfl ?_))
    exact (Function.surjInv_eq
          (f := signToTwo.comp (MonoidHom.snd (P.pullback (S.erase s)) ℤˣ))
          (signToTwo_surjective.comp Prod.snd_surjective) g).trans
        (Function.surjInv_eq (f := signToTwo.comp (MonoidHom.snd (P.pullback (T.erase s)) ℤˣ))
          (signToTwo_surjective.comp Prod.snd_surjective) g).symm

/-- The map of restriction data for `S ⊆ T`. -/
def spanMap (h : S ⊆ T) : σ.span hS hsS ⟶ σ.span hT hsT where
  bulk := P.reflectionMap hS hT hsS hsT h
  boundary := σ.boundaryMap hS hT hsS hsT h
  positive := P.bordismMap (Finset.erase_subset_erase s h)
  incl_comm := by
    refine Action.Hom.ext ?_
    exact ((ThomDatum.Map.spectrumMap_comp _ _
      { coord := coordIncl h
        hom := (P.extendedMap a h).comp (σ.prodHom hS hsS)
        continuous_hom := (P.continuous_extendedMap a h).comp (σ.continuous_prodHom hS hsS)
        mem_N := fun x hx => (σ.bulkDatumMap hS hsS).mem_N x hx
        extendsMatrix := fun x => P.extendsMatrix_extendedMap h hS hT (σ.prodHom hS hsS x) }
      (fun _ => rfl) fun _ => rfl).trans
      (ThomDatum.Map.spectrumMap_comp (σ.boundaryDatumMap hS hT hsS hsT h) (σ.bulkDatumMap hT hsT) _
        (fun _ => rfl) fun x => σ.prodHom_extendedMap hS hsS hT h x).symm)
  proj_comm := by
    refine Action.Hom.ext ?_
    exact ((σ.contraction hS hsS).spectrumMap_natural (σ.contraction hT hsT)
      (σ.boundaryDatumMap hS hT hsS hsT h) (P.plainMap (Finset.erase_subset_erase s h))
      (Subtype.ext rfl) (fun _ => Subtype.ext rfl) fun _ => rfl).symm

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
