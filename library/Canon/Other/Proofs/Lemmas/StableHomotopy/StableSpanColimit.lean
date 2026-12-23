import Canon.Other.Proofs.StableHomotopy.StableSpan
import Canon.Other.Proofs.Lemmas.StableHomotopy.AvoidCoordinates
import Canon.Other.Proofs.Lemmas.StableHomotopy.ColimitHomotopy
import Canon.Other.Proofs.Lemmas.StableHomotopy.StabilisationEquiv
import Canon.Other.Proofs.Lemmas.StableHomotopy.ThomClosed

/-!
# The stages of the stable span

The stabilisations of the bordism spectra are closed embeddings in each level, so classes of `MTH`
are classes of its stages; by moving coordinates they are classes of stages that avoid any given
finite set. In a boundary spectrum `Σᵐ⁻¹ MTH(S \ s)` sits by a stable equivalence.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Topology

namespace StableSymmetryType

variable (P : StableSymmetryType) {l : ℕ}

/-- An orthogonal matrix is supported on `S` when its rows outside `S` are those of the identity. -/
theorem supportedOn_of_rows {S : Set ℕ} {A : Matrix (Fin l) (Fin l) ℝ} (hA : A * A.transpose = 1)
    (h : ∀ k : Fin l, (k : ℕ) ∉ S → ∀ j, A k j = if k = j then 1 else 0) : SupportedOn S A := by
  intro i j hij
  rcases hij with hi | hj
  · exact h i hi j
  · simpa using column_eq hA (ε := 1) (fun j' => by simpa using h j hj j') i

/-- An element of `H(T)` whose rows outside `S` are those of the identity comes from `H(S)`. -/
theorem exists_pullbackMap_eq_of_rows {S T : Finset ℕ} (h : S ⊆ T) (g : P.pullback T)
    (hg : ∀ a b : T, (a : ℕ) ∉ S → (P.pullbackRho T g).1 a b = if a = b then 1 else 0) :
    ∃ m, P.pullbackMap h m = g := by
  refine P.exists_pullbackMap_eq h g (supportedOn_of_rows (P.ρ_mul_transpose _) fun k hk j => ?_)
  by_cases hkj : (k : ℕ) ∈ T ∧ (j : ℕ) ∈ T
  · exact (hg ⟨k, hkj.1⟩ ⟨j, hkj.2⟩ hk).trans
      (if_congr ⟨fun e => Fin.ext (congrArg Subtype.val e :),
        fun e => Subtype.ext (congrArg Fin.val e)⟩ rfl rfl)
  · exact P.supportedOn_of_mem_pullback g.2 k j
      ((not_and_or.1 hkj).imp (fun h => by exact_mod_cast h) fun h => by exact_mod_cast h)

/-- The stabilisation of bordism spectra is a closed embedding in each level. -/
theorem isClosedEmbedding_bordismMap_app {S T : Finset ℕ} (h : S ⊆ T) (q : ℕ) :
    IsClosedEmbedding ((P.bordismMap h).app q) :=
  (P.plainMap h).isClosedEmbedding_spectrumMap_app (P.pullbackMap_injective h)
    (fun g _ hg => by
      obtain ⟨m, hm⟩ := P.exists_pullbackMap_eq_of_rows h g fun a b ha =>
        hg a b fun ha' => ha ((mem_range_coordIncl h).1 ha')
      exact ⟨m, trivial, hm⟩) q

/-- The stabilisation of the spectra with involution is a closed embedding in each level. -/
theorem isClosedEmbedding_reflectionMap_app {S T : Finset ℕ} {s a : ℕ}
    (hS : Disjoint S (auxiliary a)) (hT : Disjoint T (auxiliary a)) (hsS : s ∈ S) (hsT : s ∈ T)
    (h : S ⊆ T) (q : ℕ) :
    IsClosedEmbedding ((P.reflectionMap hS hT hsS hsT h).hom.app q) := by
  refine (P.extendedDatumMap a hS hT h).isClosedEmbedding_spectrumMap_app (fun x y e => ?_)
    (fun z hz hrow => ?_) q
  · exact Subtype.ext (Prod.ext (congrArg (fun w => w.1.1) e)
      (P.incl_injective _ (congrArg (fun w => w.1.2) e)))
  have hε : z.1.1 = 1 := signToTwo_injective ((MonoidHom.mem_ker.1 hz).trans (map_one _).symm)
  have hcol := fun (j : Fin (bound (T ∪ auxiliary a))) (hj : (j : ℕ) ∈ auxiliary a) i =>
    column_eq (P.ρ_mul_transpose z.1.2) (z.2.2 j hj) i
  simp only [hε, Units.val_one, Int.cast_one] at hcol
  have hsupp : SupportedOn ((S ∪ auxiliary a : Finset ℕ) : Set ℕ) (P.matrix _ z.1.2) := by
    refine supportedOn_of_rows (P.ρ_mul_transpose _) fun k hk j => ?_
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at hk
    by_cases hj : (j : ℕ) ∈ auxiliary a
    · exact hcol j hj k
    by_cases hkj : (k : ℕ) ∈ T ∧ (j : ℕ) ∈ T
    · exact (hrow ⟨k, hkj.1⟩ ⟨j, hkj.2⟩ fun h' => hk.1 ((mem_range_coordIncl h).1 h')).trans
        (if_congr ⟨fun e => Fin.ext (congrArg Subtype.val e :),
          fun e => Subtype.ext (congrArg Fin.val e)⟩ rfl rfl)
    · refine P.supportedOn_of_mem_pullback z.2.1 k j ((not_and_or.1 hkj).imp ?_ ?_) <;>
        intro h' <;> simp_all
  obtain ⟨y, hy⟩ := P.exists_pullbackMap_eq (Finset.union_subset_union_left h) ⟨z.1.2, z.2.1⟩ hsupp
  refine ⟨⟨(z.1.1, y.1), y.2, fun k hk j => ?_⟩, ?_, Subtype.ext (Prod.ext rfl
    (congrArg Subtype.val hy))⟩
  · have hle := bound_mono
      (show S ∪ auxiliary a ⊆ T ∪ auxiliary a from Finset.union_subset_union_left h)
    have e := z.2.2 (Fin.castLE hle k) hk (Fin.castLE hle j)
    rw [← show P.incl hle y.1 = z.1.2 from congrArg Subtype.val hy,
      P.matrix_incl_apply_of_lt hle y.1 k.2 j.2] at e
    simpa [Fin.ext_iff] using e
  · exact MonoidHom.mem_ker.2 ((congrArg signToTwo hε).trans (map_one _))

theorem isClosedEmbedding_bordismSequence (i q : ℕ) :
    IsClosedEmbedding (Spectrum.transition P.bordismSequence (Nat.le_succ i) q) :=
  P.isClosedEmbedding_bordismMap_app _ q

instance (i q : ℕ) : T1Space ((P.bordismSequence.obj i).space q) :=
  inferInstanceAs (T1Space ((P.plainDatum (Finset.range i)).ThomSpace q))

variable {k : ℤ}

theorem stableHomotopyMap_toStable {S T : Finset ℕ} (h : S ⊆ T)
    (a : (P.bordismSpectrum S).StableHomotopyGroup k) :
    Spectrum.stableHomotopyMap (P.toStable T) k (Spectrum.stableHomotopyMap (P.bordismMap h) k a) =
      Spectrum.stableHomotopyMap (P.toStable S) k a := by
  rw [← P.bordismMap_toStable h, Spectrum.stableHomotopyMap_comp]
  rfl

/-- A class of `MTH` comes from a set of coordinates outside any given finite set. -/
theorem exists_toStable_eq (B : Finset ℕ) (d : P.stableBordismSpectrum.StableHomotopyGroup k) :
    ∃ S, Disjoint S B ∧ ∃ a, Spectrum.stableHomotopyMap (P.toStable S) k a = d := by
  obtain ⟨m, a, rfl⟩ := Spectrum.exists_stableHomotopyMap_colimitInclusion
    P.isClosedEmbedding_bordismSequence d
  obtain ⟨T', U, h, h', a', hd, e⟩ := P.exists_class_avoiding B a
  refine ⟨T', hd, a', ?_⟩
  refine (P.stableHomotopyMap_toStable h' a').symm.trans
    ((congrArg _ e).trans ((P.stableHomotopyMap_toStable h a).trans ?_))
  have hm : m ≤ bound (Finset.range m) := Finset.range_subset_range.1 (subset_range_bound _)
  rw [toStable, ← Spectrum.map_comp_colimitInclusion (E := P.bordismSequence) hm]
  rfl

/-- Classes of stages that agree in `MTH` agree in some set of coordinates. -/
theorem exists_bordismMap_eq {S S' : Finset ℕ} {a : (P.bordismSpectrum S).StableHomotopyGroup k}
    {a' : (P.bordismSpectrum S').StableHomotopyGroup k}
    (e : Spectrum.stableHomotopyMap (P.toStable S) k a =
      Spectrum.stableHomotopyMap (P.toStable S') k a') :
    ∃ (U : Finset ℕ) (h : S ⊆ U) (h' : S' ⊆ U),
      Spectrum.stableHomotopyMap (P.bordismMap h) k a =
        Spectrum.stableHomotopyMap (P.bordismMap h') k a' := by
  have e' : Spectrum.stableHomotopyMap (Spectrum.colimitInclusion P.bordismSequence (bound S)) k
      (Spectrum.stableHomotopyMap (P.bordismMap (subset_range_bound S)) k a) =
      Spectrum.stableHomotopyMap (Spectrum.colimitInclusion P.bordismSequence (bound S')) k
        (Spectrum.stableHomotopyMap (P.bordismMap (subset_range_bound S')) k a') :=
    (congrFun (Spectrum.stableHomotopyMap_comp (P.bordismMap _) _ k) a).symm.trans
      (e.trans (congrFun (Spectrum.stableHomotopyMap_comp (P.bordismMap _) _ k) a'))
  obtain ⟨j, h, h', e⟩ := (Spectrum.stableHomotopyMap_colimitInclusion_eq_iff
    P.isClosedEmbedding_bordismSequence _ _).1 e'
  refine ⟨Finset.range j, (subset_range_bound S).trans (Finset.range_mono h),
    (subset_range_bound S').trans (Finset.range_mono h'), ?_⟩
  rw [← P.bordismMap_comp (subset_range_bound S) (Finset.range_mono h),
    ← P.bordismMap_comp (subset_range_bound S') (Finset.range_mono h'),
    Spectrum.stableHomotopyMap_comp, Spectrum.stableHomotopyMap_comp]
  exact e

/-- Coordinates other than the auxiliary ones lie in some stage. -/
theorem exists_subset_stageCoords {n : ℕ} {T : Finset ℕ} (hT : Disjoint T (auxiliary n)) :
    ∃ j, T ⊆ stageCoords n j := by
  refine ⟨bound T, fun i hi => ?_⟩
  have := lt_bound hi
  have ha := Finset.disjoint_left.1 hT hi
  simp only [auxiliary, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  simp only [stageCoords, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
  omega

variable {P}

namespace Splitting

variable {s a : ℕ} {hs : Disjoint {s} (auxiliary a)} (σ : P.Splitting s a hs)
  {S T : Finset ℕ} (hS : Disjoint S (auxiliary a)) (hT : Disjoint T (auxiliary a))
  (hsS : s ∈ S) (hsT : s ∈ T)

/-- The stabilisation of the boundary spectra is a closed embedding in each level. -/
theorem isClosedEmbedding_boundaryMap_app (h : S ⊆ T) (q : ℕ) :
    IsClosedEmbedding ((σ.boundaryMap hS hT hsS hsT h).hom.app q) := by
  refine (σ.boundaryDatumMap hS hT hsS hsT h).isClosedEmbedding_spectrumMap_app (fun x y e => ?_)
    (fun z hz hrow => ?_) q
  · exact Prod.ext (P.pullbackMap_injective (Finset.erase_subset_erase s h) (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  have hε : z.2 = 1 := signToTwo_injective ((MonoidHom.mem_ker.1 hz).trans (map_one _).symm)
  obtain ⟨m, hm⟩ := P.exists_pullbackMap_eq_of_rows (Finset.erase_subset_erase s h) z.1
    fun x y hx => by
      have e := hrow (coordIncl (T.erase_subset s) x) (coordIncl (T.erase_subset s) y) fun h' =>
        hx (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 x.2).1, (mem_range_coordIncl h).1 h'⟩)
      change (P.extendedRho T a hT (σ.prodHom hT hsT z)).1 _ _ = _ at e
      rw [σ.extendedRho_prodHom_apply, (P.extendsMatrix_pullbackMap (T.erase_subset s) z.1).1,
        coe_coordIncl, if_neg (Finset.mem_erase.1 y.2).1, mul_one] at e
      exact e.trans (if_congr (coordIncl _).injective.eq_iff rfl rfl)
  refine ⟨(m, 1), ?_, Prod.ext hm hε.symm⟩
  simp

/-- The inclusion of `H(S \ s)` in the group of the boundary spectrum. -/
abbrev plainBoundary : (P.plainDatum (S.erase s)).Map (σ.boundaryDatum hS hsS) where
  coord := coordIncl (S.erase_subset s)
  hom := MonoidHom.inl _ _
  continuous_hom := continuous_id.prodMk continuous_const
  mem_N _ _ := by simp
  extendsMatrix g := σ.extendsMatrix_boundary hS hsS (g, 1) rfl

/-- `Σᵐ⁻¹ MTH(S \ s)` is the boundary spectrum up to stable equivalence. -/
theorem stableEquivalences_plainBoundary :
    stableEquivalences (σ.plainBoundary hS hsS).spectrumMap :=
  (σ.plainBoundary hS hsS).stableEquivalences_spectrumMap_of_section
    (C := σ.contraction hS hsS)
    (fun _ => rfl) (fun _ => rfl)
    { hom := MonoidHom.inl _ _
      continuous_hom := continuous_id.prodMk continuous_const
      hom_hom := fun _ => rfl
      mem_N := fun _ _ => by simp
      hom_hom_of_mem := fun x hx =>
        Prod.ext rfl (signToTwo_injective (by simpa using hx)).symm }

/-- The inclusion of `Σᵐ⁻¹ MTH(S \ s)` in the boundary spectra commutes with stabilisation. -/
theorem plainBoundary_boundaryMap (h : S ⊆ T) :
    (σ.plainBoundary hS hsS).spectrumMap ≫ (σ.boundaryMap hS hT hsS hsT h).hom =
      P.bordismMap (Finset.erase_subset_erase s h) ≫ (σ.plainBoundary hT hsT).spectrumMap := by
  let H : (P.plainDatum (S.erase s)).Map (σ.boundaryDatum hT hsT) :=
    { coord := coordIncl ((Finset.erase_subset_erase s h).trans (T.erase_subset s))
      hom := (MonoidHom.inl _ _).comp (P.pullbackMap (Finset.erase_subset_erase s h))
      continuous_hom := (continuous_id.prodMk continuous_const).comp (P.continuous_pullbackMap _)
      mem_N := fun _ _ => by simp
      extendsMatrix := fun g => by
        have h₁ := P.extendsMatrix_pullbackMap ((Finset.erase_subset_erase s h).trans
          (T.erase_subset s)) g
        convert h₁ using 1
        ext i j
        change (P.extendedRho T a hT
          (σ.prodHom hT hsT (P.pullbackMap (Finset.erase_subset_erase s h) g, 1))).1 i j = _
        simp [σ.extendedRho_prodHom_apply, P.pullbackMap_comp] }
  exact (ThomDatum.Map.spectrumMap_comp _ (σ.boundaryDatumMap hS hT hsS hsT h) H
    (fun _ => Subtype.ext rfl) fun _ => rfl).trans
    (ThomDatum.Map.spectrumMap_comp (P.plainMap _) (σ.plainBoundary hT hsT) H
      (fun _ => Subtype.ext rfl) fun _ => rfl).symm

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
