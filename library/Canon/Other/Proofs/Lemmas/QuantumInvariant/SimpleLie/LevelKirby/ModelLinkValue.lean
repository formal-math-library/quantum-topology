import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Functor
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.RibbonSpherical
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelModularity
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuotientMultiplicity
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeA.Normalised
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Functor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkColourValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertModel.ColourSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveSimples
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ModelSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LineTrace

/-!
# The value of the model link of a Seifert manifold in the colour of the level

The number of the model braid in weights of the alcove is the closed trace of its letters in the
modular quotient of tilting modules, and the framings multiply it by powers of the twists. Summed
in the colour of the level this is the sum over the weight of the centre that `suModelValue` names.

## Main results

* `Canon.CartanDatum.isLinkColourValue_suModelValue`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

namespace CartanDatum

open LusztigSpecialisation BraidLine CableFormula BraidGroup StateSum

variable {I : Type} [Fintype I] {D : CartanDatum I}

section Quotient

variable {k : Type} [Field k] [CharZero k] {ζ s : kˣ} {word : List I}
  {P : ObjectProperty (FinDimModule k (LusztigSpecialisation D ζ))} [P.IsMonoidal]
  [BraidedCategory P.FullSubcategory] [IsClosedUnderRightDuals P]

attribute [local instance] DualClosed.rightRigidCategory
attribute [local instance 2000] RibbonCategory.pivotalCategory

variable [RibbonCategory P.FullSubcategory] [MonoidalPreadditive P.FullSubcategory]
  [MonoidalLinear k P.FullSubcategory] [HasScalarEnd_o k (𝟙_ P.FullSubcategory)]
  [IsFiniteSemisimpleSpherical k (NegligibleQuotient P.FullSubcategory)]

/-- A coloured number as the closed trace of the word in the quotient by negligible morphisms. -/
theorem eq_lineTrace_quotient (hD : D.IsFiniteType)
    (hβ : ∀ A B : P.FullSubcategory,
      IsRMatrixCommutor D ζ s word A.obj B.obj (β_ A B).hom.hom.hom.hom.hom)
    (hθ : ∀ A : P.FullSubcategory,
      IsInverseRibbonAction D ζ s word A.obj (RibbonCategory.twist A).hom.hom.hom.hom.hom)
    {n : ℕ} {w : BraidWord n} {κ : Type} {f : Fin n → κ} {A : Type} (g : κ → A)
    (T : A → P.FullSubcategory) {x : k}
    (hv : top (List.ofFn f) (natLetters w.reverse) = List.ofFn f)
    (hx : IsColouredInvariant D ζ s (fun j => (T (g j)).obj) (ofWord w) f x) :
    x = lineTrace k (fun a => (NegligibleQuotient.functor P.FullSubcategory).obj (T a))
      (List.ofFn (g ∘ f)) (natLetters w.reverse) := by
  have := NegligibleQuotient.functor_linear (T := P.FullSubcategory) k
  have h' : top ((List.ofFn f).map g) (natLetters w.reverse) = (List.ofFn f).map g := by
    rw [top_map, hv]
  rw [← List.map_ofFn, lineTrace_eq h', closedTrace_map _ g hv h',
    hx.eq_endScalar_catTrace (X := fun j => T (g j)) hD hβ hθ hv]
  exact (endScalar_catTrace_act_map NegligibleQuotient.isRibbonFunctor_functor
    (fun j => T (g j)) hv).symm.trans (traceScalar_apply _).symm

end Quotient

/-- **The value of the model link in the colour of the level of `SU(n)`.** -/
theorem isLinkColourValue_suModelValue {n k : ℕ} (hn : 2 ≤ n) {L : SpatialFramedLink}
    {cs : List (List ℤ)} {h : ℕ} {e : Fin (seifertStrands cs h) ≃ Fin L.numComponents}
    (hL : L.IsSeifertModel cs h e) :
    (typeA (n - 1)).IsLinkColourValue (suLevelRoot n k) L (fun _ => levelColour n k)
      (suModelValue n k cs h) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  show (typeA m).IsLinkColourValue (suLevelRoot (m + 1) k) L (fun _ => levelColour (m + 1) k) _
  have hD : (typeA m).IsNormalisedSimple := TypeA.isNormalisedSimple
  have hfin := hD.1.1
  set ℓ := k + (m + 1) with hℓdef
  have hℓd : (typeA m).lacingNumber ∣ ℓ := by rw [TypeA.lacingNumber_eq]; exact one_dvd _
  have hℓ : (typeA m).lacingNumber * (typeA m).dualCoxeterNumber ≤ ℓ := by
    rw [TypeA.lacingNumber_eq, TypeA.dualCoxeterNumber_eq]; omega
  have hℓ0 : ℓ ≠ 0 := by omega
  have hκ : (typeA m).dualCoxeterNumber ≤ ℓ := by rw [TypeA.dualCoxeterNumber_eq]; omega
  set ζ := (typeA m).levelRoot ℓ ^ (typeA m).weightDenominator with hζdef
  set s := (typeA m).levelRoot ℓ with hsdef
  have hζ' : (typeA m).quantumParameter (suLevelRoot (m + 1) k) = ζ := by
    rw [hζdef, TypeA.weightDenominator_eq_connectionIndex]
    rfl
  have hq' : (typeA m).rMatrixRoot (suLevelRoot (m + 1) k) = s := by
    show (typeA m).levelRoot ℓ ^ _ = _
    rw [TypeA.weightDenominator_eq_connectionIndex, Nat.div_self hfin.connectionIndex_pos,
      pow_one]
  -- the modular quotient and its family of the weights of the alcove
  obtain ⟨word, hword⟩ := hfin.exists_isLongestWord
  obtain ⟨_, _, _, _, hβ', hθ'⟩ := exists_ribbonCategory_forall_word (ζ := ζ) (s := s) hfin rfl
  have hβ := hβ' word hword
  have hθ := hθ' word hword
  let := DualClosed.rightRigidCategory (tiltingModules (typeA m) ζ)
  obtain ⟨_, _, _, _, _, R, hmod, _⟩ :=
    exists_isModularCategory_levelQuotient (D := typeA m) hD hκ
      (s := s) (ζ := ζ) (by rw [hsdef, TypeA.lacingNumber_eq, one_mul]) rfl hword hβ hθ
  let : Abelian (NegligibleQuotient (tiltingModules (typeA m) ζ).FullSubcategory) := {}
  let : RigidCategory (NegligibleQuotient (tiltingModules (typeA m) ζ).FullSubcategory) :=
    { R with }
  set A := {a : Fin m → ℕ // (fun i => (a i : ℤ)) ∈ (typeA m).fundamentalAlcove ℓ}
  let instA : Fintype A := (hD.1.finite_natCast_mem_fundamentalAlcove _).fintype
  have hA := fun a : A => isSimpleModule_weylModule_levelRoot hD hℓ0 a.2
  let T : A → (tiltingModules (typeA m) ζ).FullSubcategory := fun a =>
    ⟨weylModuleObject (typeA m) ζ hfin a.1, isTypeOne_weylModule (typeA m) ζ a.1, (hA a).2.1⟩
  have hJ := isSplittingFamily_levelRoot hD hℓd hℓ hword hβ hθ T fun a => (hA a).2
  have hsph : IsAdditiveSpherical ℂ (tiltingModules (typeA m) ζ).FullSubcategory := by
    rw [show (RibbonCategory.pivotalCategory :
        PivotalCategory (tiltingModules (typeA m) ζ).FullSubcategory) = _ from
      pivotalCategory_eq_of_isInverseRibbonAction hfin hword rfl hβ hθ]
    exact tiltingModules_isAdditiveSpherical (k := ℂ) (ζ := ζ) hfin
  have : HasScalarEnd_o ℂ (𝟙_ (tiltingModules (typeA m) ζ).FullSubcategory) :=
    ⟨hsph.unit_bijective⟩
  let Q := NegligibleQuotient (tiltingModules (typeA m) ζ).FullSubcategory
  let : PivotalCategory Q := RibbonCategory.pivotalCategory
  have : IsFiniteSemisimpleSpherical ℂ Q :=
    NegligibleQuotient.isFiniteSemisimpleSpherical_of_isSplittingFamily hJ
  let F := NegligibleQuotient.functor (tiltingModules (typeA m) ζ).FullSubcategory
  set J : A → Q := fun a => F.obj (T a)
  have : F.Linear ℂ := NegligibleQuotient.functor_linear _
  let τ : A → ℂ := fun a => ((s ^ weylTwistExponent (typeA m) a.1 : ℂˣ) : ℂ)
  have hqd : ∀ a : A, suQuantumDimension (m + 1) k a.1 = qdim ℂ (J a) := fun a => by
    have step : ∀ z : ℂˣ, z = ζ → (typeA m).weylQuantumDimension z a.1 = qdim ℂ (J a) := by
      rintro _ rfl
      exact ((NegligibleQuotient.qdim_functor_obj (k := ℂ) (T a)).trans
        (qdim_eq_trace_pivotalElement (tiltingModules (typeA m) ζ) hfin (hβ _ _) (hθ (T a)))).symm
    exact step _ hζ'
  have hhopf : ∀ a b : A, hopfLinkScalar ℂ (J b) (J a) = suHopfValue (m + 1) k a.1 b.1 :=
    fun a b => by
    have step : ∀ z w : ℂˣ, z = ζ → w = s →
        weightedCharacterSum (typeA m) z (WeylModule (typeA m) z a.1) w
          ((fun i => (b.1 i : ℤ)) + (typeA m).weylVector) * qdim ℂ (J b) =
        hopfLinkScalar ℂ (J b) (J a) := by
      rintro _ _ rfl rfl
      refine Eq.symm ((NegligibleQuotient.hopfLinkScalar_functor_obj (T b) (T a)).trans ?_)
      rw [hopfLinkScalar_eq_weightedCharacterSum (tiltingModules (typeA m) ζ) hfin
        (X := T b) (Y := T a) (n := b.1) (LinearEquiv.refl _ _) hβ hθ,
        ← NegligibleQuotient.qdim_functor_obj (k := ℂ) (T b)]
      rfl
    rw [suHopfValue, hqd b]
    exact (step _ _ (hfin.quantumParameter_kirbyLevelRoot ℓ)
      (hfin.rMatrixRoot_kirbyLevelRoot ℓ)).symm
  have htw : ∀ a : A, suTwistValue (m + 1) k a.1 = τ a := fun a => by
    show (((typeA m).rMatrixRoot (suLevelRoot (m + 1) k) ^ _ : ℂˣ) : ℂ) = _
    rw [hq']
    rfl
  set W := piecesWord 0 (seifertPieces cs h) with hWdef
  obtain ⟨w, hw, hwl⟩ := exists_word_seifertBraid cs h
  have hmem : ∀ a : Fin m → ℕ, a ∈ levelWeights (m + 1) k ↔
      (fun i => (a i : ℤ)) ∈ (typeA m).fundamentalAlcove ℓ := fun a => by
    rw [hℓdef, TypeA.mem_fundamentalAlcove_iff_sum_le]
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2
      ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans h)), h⟩⟩
  have hsub : ∀ f : (Fin m → ℕ) → ℂ, ∑ a ∈ levelWeights (m + 1) k, f a = ∑ a : A, f a.1 :=
    fun f => Finset.sum_subtype (F := instA) (levelWeights (m + 1) k) hmem f
  -- the number of the braid in weights of the alcove
  let value : (Fin (seifertStrands cs h) → Fin m → ℕ) → ℂ := fun g =>
    if hg : ∀ p, (fun i => (g p i : ℤ)) ∈ (typeA m).fundamentalAlcove ℓ then
      lineTrace ℂ J (List.ofFn fun p => (⟨g p, hg p⟩ : A)) W else 0
  have hnum : ∀ g : Fin (seifertStrands cs h) → A,
      IsColouredInvariant (typeA m) ζ s (fun p => WeylModule (typeA m) ζ (g p).1)
        (seifertBraid cs h) id (lineTrace ℂ J (List.ofFn g) W) := fun g => by
    obtain ⟨y, hy⟩ := exists_isColouredInvariant_weylModule (k := ℂ) (fun p => (g p).1) hfin
      (ζ := ζ) (s := s) rfl (seifertBraid cs h) id fun p => by
        obtain ⟨φ, hφ, hcl⟩ := hL.1
        exact e.injective ((hcl.apply_eq_iff _ p).2
          (Equiv.Perm.SameCycle.refl _ _).apply_left)
    have htop : top (List.ofFn (id : Fin (seifertStrands cs h) → _)) (natLetters w.reverse) =
        List.ofFn id := by
      rw [hwl]
      exact top_piecesWord_seifertPieces cs h id
    have hy' : y = lineTrace ℂ J (List.ofFn g) W := by
      rw [hWdef, ← hwl]
      exact eq_lineTrace_quotient (k := ℂ) hfin hβ hθ g T htop (hw.symm ▸ hy)
    exact hy' ▸ hy
  have hgen : ∀ z t : ℂˣ, z = ζ → t = s → ∀ g : Fin (seifertStrands cs h) → A,
      IsColouredInvariant (typeA m) z t (fun p => WeylModule (typeA m) z (g p).1)
        (seifertBraid cs h) id (lineTrace ℂ J (List.ofFn g) W) := by
    rintro _ _ rfl rfl g
    exact hnum g
  have hval : ∀ g : Fin (seifertStrands cs h) → A,
      value (fun p => (g p).1) = lineTrace ℂ J (List.ofFn g) W := fun g =>
    dif_pos fun p => (g p).2
  obtain ⟨x, hx⟩ := exists_isLinkColourValue hfin (suLevelRoot (m + 1) k) L
    fun _ => levelColour (m + 1) k
  suffices hxv : x = suModelValue (m + 1) k cs h from hxv ▸ hx
  rw [IsLinkColourValue.eq_sum_levelWeights_of_isSeifertModel (n := m + 1) hfin hL hx
    (value := value) fun g hg => by
      have hg' : ∀ p, (fun i => (g p i : ℤ)) ∈ (typeA m).fundamentalAlcove ℓ :=
        fun p => (hmem _).1 (Fintype.mem_piFinset.1 hg p)
      exact (hval fun p => ⟨g p, hg' p⟩).symm ▸ hgen _ _ hζ' hq' fun p => ⟨g p, hg' p⟩]
  have hG := sum_lineTrace_piecesWord_seifertPieces (k := ℂ) hJ τ
    (fun c b => suChainValue (m + 1) k c b.1) (fun b => hqd b)
    (fun c cs b => by
      rw [suChainValue]
      refine (hsub _).trans ?_
      exact Finset.sum_congr rfl fun a _ => by rw [htw a, hhopf a b]) cs h
  refine Eq.trans ?_ (hG.trans ?_)
  · refine Finset.sum_bij' (fun g hg p => (⟨g p, (hmem _).1 (Fintype.mem_piFinset.1 hg p)⟩ : A))
      (fun g _ p => (g p).1) (fun _ _ => Finset.mem_univ _)
      (fun g _ => Fintype.mem_piFinset.2 fun p => (hmem _).2 (g p).2)
      (fun _ _ => rfl) (fun _ _ => rfl) fun g hg => ?_
    rw [← hval fun p => (⟨g p, (hmem _).1 (Fintype.mem_piFinset.1 hg p)⟩ : A)]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p _ => ?_) rfl
    rw [← hqd, ← htw]
  · rw [suModelValue]
    refine Eq.symm ((hsub _).trans (Finset.sum_congr rfl fun b _ => ?_))
    have hD2 : ∑ a ∈ levelWeights (m + 1) k, suQuantumDimension (m + 1) k a ^ 2 =
        ∑ a : A, qdim ℂ (J a) ^ 2 :=
      (hsub _).trans (Finset.sum_congr rfl fun a _ => by rw [hqd])
    rw [hD2, hqd b]

end CartanDatum

end Canon

end
