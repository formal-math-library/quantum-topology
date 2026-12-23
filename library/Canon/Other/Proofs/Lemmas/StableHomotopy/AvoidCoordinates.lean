import Canon.Other.Proofs.StableHomotopy.SymmetrySpectra
import Canon.Other.Proofs.Lemmas.StableHomotopy.ConjugateMaps
import Canon.Other.Proofs.Lemmas.StableHomotopy.PlaneLift

/-!
# Moving classes of bordism spectra off given coordinates

A lift of a quarter turn conjugates `H(T)` onto the group of `T` with one coordinate exchanged for a
new one, and commutes with the groups of the coordinates left alone. So for a finite set `B` every
class of `Σᵐ MTH(T)` agrees in a larger set with one from coordinates outside `B`, and classes from
outside `B` that agree somewhere agree outside `B`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace StableSymmetryType

open Matrix CategoryTheory
open scoped unitInterval

variable (P : StableSymmetryType) {l : ℕ}

/-- An orthogonal matrix that fixes the coordinate vectors outside a set is supported on it. -/
theorem supportedOn_of_mulVec {S : Set ℕ} {A : Matrix (Fin l) (Fin l) ℝ} (hA : Aᵀ * A = 1)
    (h : ∀ k : Fin l, (k : ℕ) ∉ S → A *ᵥ basisVector k = basisVector k) : SupportedOn S A := by
  intro i j hij
  rcases hij with hi | hj
  · have e : Aᵀ *ᵥ basisVector i = basisVector i := by
      conv_lhs => rw [← h i hi, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
    have := congrFun e j
    simpa [Matrix.mulVec_single, Matrix.transpose_apply, Pi.single_apply, eq_comm] using this
  · simpa [Matrix.mulVec_single, Pi.single_apply] using congrFun (h j hj) i

/-- An element supported on `S` fixes the coordinate vectors outside `S`. -/
theorem mulVec_of_supportedOn {S : Set ℕ} {A : Matrix (Fin l) (Fin l) ℝ} (hA : SupportedOn S A)
    {k : Fin l} (hk : (k : ℕ) ∉ S) : A *ᵥ basisVector k = basisVector k := by
  ext i
  simp [Matrix.mulVec_single, hA i k (Or.inr hk), Pi.single_apply]

/-- An element of `H(U)` that acts only on the coordinates of `S ⊆ U` comes from `H(S)`. -/
theorem exists_pullbackMap_eq {S U : Finset ℕ} (h : S ⊆ U) (z : P.pullback U)
    (hz : SupportedOn (S : Set ℕ) (P.matrix _ z.1)) : ∃ y, P.pullbackMap h y = z := by
  obtain ⟨g, hg⟩ := P.exists_incl_eq (bound_mono h) z.1 fun i j hij =>
    hz i j (hij.imp (fun h' h'' => h' (lt_bound h'')) fun h' h'' => h' (lt_bound h''))
  refine ⟨⟨g, fun i j hij => ?_⟩, Subtype.ext hg⟩
  have e := hz (Fin.castLE (bound_mono h) i) (Fin.castLE (bound_mono h) j) hij
  rw [← hg, P.matrix_incl] at e
  simpa [extendMatrix, Fin.ext_iff] using e

theorem pullbackMap_injective {S U : Finset ℕ} (h : S ⊆ U) :
    Function.Injective (P.pullbackMap h) := fun _ _ e =>
  Subtype.ext (P.incl_injective _ (congrArg Subtype.val e))

/-- Exchanging one coordinate `b` for a new one `c`. -/
theorem exists_moveOne {T : Finset ℕ} {b c : ℕ} (hb : b ∈ T) (hc : c ∉ T) :
    ∃ Φ : P.bordismSpectrum T ⟶ P.bordismSpectrum (insert c (T.erase b)),
      (∀ k, Spectrum.stableHomotopyMap
          (Φ ≫ P.bordismMap (Finset.insert_subset_insert c (T.erase_subset b))) k =
        Spectrum.stableHomotopyMap (P.bordismMap (Finset.subset_insert c T)) k) ∧
      ∀ A (hA : A ⊆ T.erase b), P.bordismMap (hA.trans (T.erase_subset b)) ≫ Φ =
        P.bordismMap (hA.trans (Finset.subset_insert c _)) := by
  have hbc : b ≠ c := fun e => hc (e ▸ hb)
  let U := insert c T
  let hTU : T ⊆ U := Finset.subset_insert c T
  let T' := insert c (T.erase b)
  let hT'U : T' ⊆ U := Finset.insert_subset_insert c (T.erase_subset b)
  let i : Fin (bound U) := ⟨b, lt_bound (hTU hb)⟩
  let j : Fin (bound U) := ⟨c, lt_bound (Finset.mem_insert_self c T)⟩
  have hij : i ≠ j := fun e => hbc (congrArg Fin.val e)
  obtain ⟨N, φ, hφ, hφi⟩ := (P.isCompactLie (bound U)).exists_faithful
  obtain ⟨F, hF, hρ, -, hconj⟩ := exists_planeLifts hφ (P.continuous_ρ _) hφi
    (P.specialOrthogonal_le_range _)
  have hturn : ∀ (θ : ℝ) (k : Fin (bound U)), k ≠ i → k ≠ j →
      P.matrix _ (F i j θ) *ᵥ basisVector k = basisVector k := fun θ k hi hj => by
    rw [show P.matrix _ (F i j θ) = planeTurn i j θ from hρ i j θ hij]
    exact planeTurn_mulVec_of_ne hi hj θ
  have hmem : ∀ θ, F i j θ ∈ P.pullback U := fun θ =>
    supportedOn_of_mulVec ((Matrix.mem_orthogonalGroup_iff' _ ℝ).1 (P.ρ _ _).2) fun k hk =>
      hturn θ k (fun e => hk (e ▸ hTU hb)) fun e => hk (e ▸ Finset.mem_insert_self c T)
  let X : P.pullback U := ⟨F i j (Real.pi / 2), hmem _⟩
  have hquarter : P.matrix _ X.1 = planeTurn i j (Real.pi / 2) := hρ i j _ hij
  have hXi : P.matrix _ X.1 *ᵥ basisVector i = basisVector j := by
    rw [hquarter, planeTurn_mulVec_left hij]; simp
  have hXj : P.matrix _ X.1 *ᵥ basisVector j = -basisVector i := by
    rw [hquarter, planeTurn_mulVec_right hij]; simp
  -- the conjugates act only on the exchanged coordinates
  have hsupp : ∀ g : P.pullback T,
      SupportedOn (T' : Set ℕ) (P.matrix _ (X * P.pullbackMap hTU g * X⁻¹).1) := fun g => by
    refine supportedOn_of_mulVec ((Matrix.mem_orthogonalGroup_iff' _ ℝ).1 (P.ρ _ _).2) fun k hk => ?_
    have hback : ∀ {u v : Fin (bound U) → ℝ}, P.matrix _ X.1 *ᵥ u = v →
        (P.matrix _ X.1)ᵀ *ᵥ v = u := fun e => by
      rw [← e, Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ ℝ).1 (P.ρ _ _).2,
        Matrix.one_mulVec]
    have hfix : ∀ v : Fin (bound U), (v : ℕ) ∉ T →
        P.matrix _ (P.pullbackMap hTU g).1 *ᵥ basisVector v = basisVector v := fun v hv =>
      mulVec_of_supportedOn (P.supportedOn_incl (Set.Subset.refl _) _ g.2) hv
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, matrix_mul, coe_ρ_inv, ← Matrix.mulVec_mulVec]
    have hkc : k ≠ j := fun e => hk (e ▸ Finset.mem_insert_self c _)
    by_cases hki : k = i
    · subst hki
      rw [hback (show P.matrix _ X.1 *ᵥ (-basisVector j) = basisVector i by
        rw [Matrix.mulVec_neg, hXj, neg_neg]), Matrix.mulVec_neg, hfix j hc, Matrix.mulVec_neg,
        hXj, neg_neg]
    · have hkT : (k : ℕ) ∉ T := fun h => hk <| Finset.mem_insert_of_mem <|
        Finset.mem_erase.2 ⟨fun e => hki (Fin.ext e), h⟩
      rw [hback (hturn _ k hki hkc), hfix k hkT, hturn _ k hki hkc]
  choose h hh using fun g => P.exists_pullbackMap_eq hT'U _ (hsupp g)
  let hom : P.pullback T →* P.pullback T' :=
    { toFun := h
      map_one' := P.pullbackMap_injective hT'U (by rw [hh, map_one, map_one]; group)
      map_mul' := fun g g' => P.pullbackMap_injective hT'U (by
        rw [map_mul, hh, hh, hh, map_mul]; group) }
  have hhom : Continuous hom :=
    ((P.continuous_pullbackMap hT'U).isClosedEmbedding (P.pullbackMap_injective hT'U)
      ).isEmbedding.continuous_iff.2 (((continuous_const.mul (P.continuous_pullbackMap hTU)).mul
        continuous_const).congr fun g => (hh g).symm)
  let e : T ↪ T' :=
    ⟨fun a => if ha : (a : ℕ) = b then ⟨c, Finset.mem_insert_self c _⟩
      else ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨ha, a.2⟩)⟩, fun a a' h => by
      dsimp only at h
      have hac : ∀ x : T, (x : ℕ) ≠ c := fun x e => hc (e ▸ x.2)
      refine Subtype.ext ?_
      split_ifs at h with h1 h2 h2 <;> simp only [Subtype.mk.injEq] at h
      · rw [h1, h2]
      · exact absurd h.symm (hac a')
      · exact absurd h (hac a)
      · exact h⟩
  have hcoe : ∀ a : T, ((e a : T') : ℕ) = if (a : ℕ) = b then c else a := fun a => by
    by_cases ha : (a : ℕ) = b
    · rw [if_pos ha]; exact congrArg Subtype.val (dif_pos ha)
    · rw [if_neg ha]; exact congrArg Subtype.val (dif_neg ha)
  have he : Function.Surjective e := fun a' => by
    rcases Finset.mem_insert.1 a'.2 with h | h
    · exact ⟨⟨b, hb⟩, Subtype.ext ((hcoe _).trans (by simpa using h.symm))⟩
    · exact ⟨⟨a', Finset.mem_of_mem_erase h⟩,
        Subtype.ext ((hcoe _).trans (by simp [(Finset.mem_erase.1 h).1]))⟩
  let e' : T ↪ U := e.trans (coordIncl hT'U)
  have hrange : Set.range e' = Set.range (coordIncl hT'U) := he.range_comp (coordIncl hT'U)
  have hcol : ∀ a k, (P.pullbackRho U X).1 k (coordIncl hTU a) = if k = e' a then 1 else 0 := by
    intro a k
    let a₀ : Fin (bound U) := ⟨a, lt_bound (hTU a.2)⟩
    let k₀ : Fin (bound U) := ⟨k, lt_bound k.2⟩
    have hiff : k = e' a ↔ (k : ℕ) = if (a : ℕ) = b then c else a := by
      rw [Subtype.ext_iff, ← hcoe a]; rfl
    have hkey : (P.matrix _ X.1 *ᵥ basisVector a₀) k₀ = if k = e' a then 1 else 0 := by
      simp only [hiff]
      by_cases ha : (a : ℕ) = b
      · rw [show a₀ = i from Fin.ext ha, hXi]
        simp [k₀, j, ha, Pi.single_apply, Fin.ext_iff]
      · rw [hturn _ a₀ (fun e => ha (congrArg Fin.val e))
          fun e => hc (by have e : (a : ℕ) = c := congrArg Fin.val e; exact e ▸ a.2)]
        simp [k₀, a₀, ha, Pi.single_apply, Fin.ext_iff]
    rw [← hkey, Matrix.mulVec_single_one]
    rfl
  have hext' : ∀ g : P.pullback T, ExtendsMatrix e' (P.pullbackRho T g).1
      (P.pullbackRho U (P.pullbackMap hT'U (hom g))).1 := fun g => by
    refine ⟨fun a a' => ?_, fun p p' hp =>
      (P.extendsMatrix_pullbackMap hT'U (hom g)).2 p p' (by rwa [← hrange])⟩
    rw [show P.pullbackMap hT'U (hom g) = _ from hh g, map_mul, map_mul, map_inv]
    exact (conj_apply_of_column ((Matrix.mem_orthogonalGroup_iff' _ ℝ).1 (P.pullbackRho U X).2)
      hcol _ a a').trans ((P.extendsMatrix_pullbackMap hTU g).1 a a')
  let M : (P.plainDatum T).Map (P.plainDatum T') :=
    { coord := e
      hom := hom
      continuous_hom := hhom
      mem_N := fun _ _ => trivial
      extendsMatrix := fun g => ⟨fun a a' =>
          ((P.extendsMatrix_pullbackMap hT'U (hom g)).1 (e a) (e a')).symm.trans ((hext' g).1 a a'),
        fun p p' hp => absurd hp (by simp [he.range_eq])⟩ }
  let M' : (P.plainDatum T).Map (P.plainDatum U) :=
    { coord := e'
      hom := (P.pullbackMap hT'U).comp hom
      continuous_hom := (P.continuous_pullbackMap hT'U).comp hhom
      mem_N := fun _ _ => trivial
      extendsMatrix := fun g => hext' g }
  refine ⟨M.spectrumMap, fun k => ?_, fun A hA => ?_⟩
  · refine (congrArg (fun φ => Spectrum.stableHomotopyMap φ k)
      (ThomDatum.Map.spectrumMap_comp M (P.plainMap hT'U) M' (fun _ => rfl) fun _ => rfl)).trans ?_
    refine ThomDatum.Map.stableHomotopyMap_eq_of_conj (P.plainMap hTU) M' X trivial hh hcol
      (P := fun r : I => (P.pullbackRho U ⟨F i j ((r : ℝ) * (Real.pi / 2)), hmem _⟩).1)
      (continuous_subtype_val.comp ((P.continuous_pullbackRho U).comp (((hF i j).comp
        (continuous_subtype_val.mul continuous_const)).subtype_mk _)))
      (fun r => (Matrix.mem_orthogonalGroup_iff' _ ℝ).1 (P.pullbackRho U _).2) ?_ ?_ k
    · change restrictMatrix U le_rfl (P.matrix _ (F i j _)) = 1
      rw [show P.matrix _ (F i j _) = _ from hρ i j _ hij, Set.Icc.coe_zero, zero_mul,
        planeTurn_zero, restrictMatrix_one]
    · simp only [Set.Icc.coe_one, one_mul]
      rfl
  · refine ThomDatum.Map.spectrumMap_comp (P.plainMap _) M (P.plainMap _) (fun a => ?_) fun g => ?_
    · exact Subtype.ext (((hcoe _).trans (if_neg (Finset.mem_erase.1 (hA a.2)).1)).symm)
    · refine P.pullbackMap_injective hT'U ?_
      rw [P.pullbackMap_comp]
      refine Eq.trans ?_ (hh _).symm
      have hfix : ∀ v : Fin (bound U), (v : ℕ) ∉ A →
          P.matrix _ (P.pullbackMap (hA.trans ((T.erase_subset b).trans hTU)) g).1 *ᵥ
            basisVector v = (1 : ℝ) • basisVector v := fun v hv => by
        rw [one_smul]
        exact mulVec_of_supportedOn (P.supportedOn_incl (Set.Subset.refl _) _ g.2) hv
      have hcomm := hconj _ i j i j (Real.pi / 2) (by
        rw [conj_planeGenerator (hfix i fun h => (Finset.mem_erase.1 (hA h)).1 rfl)
          (hfix j fun h => hc (Finset.mem_of_mem_erase (hA h))), one_mul, one_smul])
      rw [P.pullbackMap_comp]
      exact eq_mul_inv_of_mul_eq (Subtype.ext (mul_inv_eq_iff_eq_mul.1 hcomm))

/-- Exchanging all coordinates in `B` for new ones. -/
theorem exists_avoiding (B T : Finset ℕ) :
    ∃ (T' U : Finset ℕ) (hT : T ⊆ U) (hT' : T' ⊆ U) (Φ : P.bordismSpectrum T ⟶ P.bordismSpectrum T'),
      Disjoint T' B ∧
      (∀ k, Spectrum.stableHomotopyMap (Φ ≫ P.bordismMap hT') k =
        Spectrum.stableHomotopyMap (P.bordismMap hT) k) ∧
      ∀ A (hA : A ⊆ T), Disjoint A B → ∃ hA' : A ⊆ T', P.bordismMap hA ≫ Φ = P.bordismMap hA' := by
  induction hn : (T ∩ B).card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    rcases (T ∩ B).eq_empty_or_nonempty with h | ⟨b, hb⟩
    · exact ⟨T, T, subset_rfl, subset_rfl, 𝟙 _, Finset.disjoint_iff_inter_eq_empty.2 h,
        fun k => by rw [Category.id_comp], fun A hA _ => ⟨hA, Category.comp_id _⟩⟩
    · obtain ⟨hbT, hbB⟩ := Finset.mem_inter.1 hb
      let c := bound (T ∪ B)
      have hc : c ∉ T ∪ B := fun h => (lt_bound h).false
      simp only [Finset.mem_union, not_or] at hc
      obtain ⟨Φ₁, h₁, h₁'⟩ := P.exists_moveOne hbT hc.1
      obtain ⟨T', U, hT, hT', Φ₂, hd, h₂, h₂'⟩ := ih ((insert c (T.erase b)) ∩ B).card (by
        rw [← hn, Finset.insert_inter_of_notMem hc.2, Finset.erase_inter]
        exact Finset.card_erase_lt_of_mem hb) _ rfl
      refine ⟨T', insert c T ∪ U, (Finset.subset_insert c T).trans Finset.subset_union_left,
        hT'.trans Finset.subset_union_right, Φ₁ ≫ Φ₂, hd, fun k => ?_, fun A hA hAB => ?_⟩
      · rw [← P.bordismMap_comp hT' Finset.subset_union_right, Category.assoc,
          ← Category.assoc Φ₂, Spectrum.stableHomotopyMap_comp, Spectrum.stableHomotopyMap_comp,
          h₂, ← Spectrum.stableHomotopyMap_comp (P.bordismMap hT), P.bordismMap_comp,
          ← P.bordismMap_comp (Finset.insert_subset_insert c (T.erase_subset b))
            Finset.subset_union_left, ← Spectrum.stableHomotopyMap_comp, ← Category.assoc,
          Spectrum.stableHomotopyMap_comp, h₁, ← Spectrum.stableHomotopyMap_comp,
          P.bordismMap_comp]
      · have hAe : A ⊆ T.erase b := fun a ha => Finset.mem_erase.2
          ⟨fun e => Finset.disjoint_left.1 hAB ha (e ▸ hbB), hA ha⟩
        obtain ⟨hA', e⟩ := h₂' A (hAe.trans (Finset.subset_insert c _)) hAB
        exact ⟨hA', by rw [← Category.assoc, h₁' A hAe, e]⟩

variable (B : Finset ℕ) {k : ℤ}

/-- Every class agrees in a larger set with a class from coordinates outside `B`. -/
theorem exists_class_avoiding {S : Finset ℕ} (a : (P.bordismSpectrum S).StableHomotopyGroup k) :
    ∃ (T' U : Finset ℕ) (h : S ⊆ U) (h' : T' ⊆ U) (a' : (P.bordismSpectrum T').StableHomotopyGroup k),
      Disjoint T' B ∧ Spectrum.stableHomotopyMap (P.bordismMap h') k a' =
        Spectrum.stableHomotopyMap (P.bordismMap h) k a := by
  obtain ⟨T', U, hT, hT', Φ, hd, hΦ, -⟩ := P.exists_avoiding B S
  refine ⟨T', U, hT, hT', Spectrum.stableHomotopyMap Φ k a, hd, ?_⟩
  rw [← hΦ, Spectrum.stableHomotopyMap_comp]
  rfl

/-- Classes from outside `B` that agree in some set agree in one outside `B`. -/
theorem exists_eq_avoiding {A A' T : Finset ℕ} (hA : Disjoint A B) (hA' : Disjoint A' B)
    (h : A ⊆ T) (h' : A' ⊆ T) {a : (P.bordismSpectrum A).StableHomotopyGroup k}
    {a' : (P.bordismSpectrum A').StableHomotopyGroup k}
    (e : Spectrum.stableHomotopyMap (P.bordismMap h) k a =
      Spectrum.stableHomotopyMap (P.bordismMap h') k a') :
    ∃ (T' : Finset ℕ) (g : A ⊆ T') (g' : A' ⊆ T'), Disjoint T' B ∧
      Spectrum.stableHomotopyMap (P.bordismMap g) k a =
        Spectrum.stableHomotopyMap (P.bordismMap g') k a' := by
  obtain ⟨T', U, hT, hT', Φ, hd, -, hΦ⟩ := P.exists_avoiding B T
  obtain ⟨g, hg⟩ := hΦ A h hA
  obtain ⟨g', hg'⟩ := hΦ A' h' hA'
  refine ⟨T', g, g', hd, ?_⟩
  rw [← hg, ← hg', Spectrum.stableHomotopyMap_comp, Spectrum.stableHomotopyMap_comp,
    Function.comp_apply, Function.comp_apply, e]

end StableSymmetryType

end StableHomotopy

end Canon

end
