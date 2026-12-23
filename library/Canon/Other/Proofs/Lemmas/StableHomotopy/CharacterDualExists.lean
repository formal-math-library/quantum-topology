import Canon.Other.Proofs.Lemmas.StableHomotopy.CharacterCompletion
import Canon.Other.Proofs.Lemmas.StableHomotopy.InducedMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.ProductClasses
import Canon.Other.Proofs.StableHomotopy.AndersonDual
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Data.DFinsupp.BigOperators

/-!
# Spectra that represent the characters of zeroth stable homotopy

For a divisible group `D` there is a spectrum `K` with a character `θ` of its zeroth stable
homotopy such that the homotopy classes of maps from any spectrum `B` to `K` correspond to the
homomorphisms from `π₀ B` to `D`. The spectrum is completed from a wedge of spheres with one cell
for every character of a sphere, so that loops realise every test and the tests detect the classes.
A map with a given character is found by completing `B × K`, and two maps with one character agree
because after completing `B × K` with the cones on their graphs both graphs become trivial.

## Main results

* `Canon.StableHomotopy.exists_characterDual`: the spectrum and its character.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

namespace Spectrum

variable {D : Type} [AddCommGroup D] {A B C K : Spectrum}

/-- A map out of the trivial map is trivial. -/
theorem trivialMap_comp (φ : B ⟶ C) : trivialMap A B ≫ φ = trivialMap A C :=
  Hom.ext (funext fun n => ContinuousMap.ext fun _ => φ.map_base n)

/-- The character of a composite is the composite of the characters. -/
theorem comp_stableHomotopyHom_comp (θ : C.StableHomotopyGroup 0 →+ D) (φ : A ⟶ B) (ψ : B ⟶ C) :
    θ.comp (stableHomotopyHom (φ ≫ ψ) 0) =
      (θ.comp (stableHomotopyHom ψ 0)).comp (stableHomotopyHom φ 0) :=
  AddMonoidHom.ext fun c => congrArg θ (congrFun (stableHomotopyMap_comp φ ψ 0) c)

/-- The inclusion of a factor of a product takes a sum of characters to that of the factor. -/
theorem comp_prodLift (χ : B.StableHomotopyGroup 0 →+ D) (θ : K.StableHomotopyGroup 0 →+ D)
    (φ : A ⟶ B) (ψ : A ⟶ K) :
    (χ.comp (stableHomotopyHom (prodFst B K) 0) + θ.comp (stableHomotopyHom (prodSnd B K) 0)).comp
        (stableHomotopyHom (prodLift φ ψ) 0) =
      χ.comp (stableHomotopyHom φ 0) + θ.comp (stableHomotopyHom ψ 0) := by
  rw [AddMonoidHom.add_comp, ← comp_stableHomotopyHom_comp, ← comp_stableHomotopyHom_comp,
    prodLift_fst, prodLift_snd]

theorem comp_stableHomotopyHom_id (χ : B.StableHomotopyGroup 0 →+ D) :
    χ.comp (stableHomotopyHom (𝟙 B) 0) = χ :=
  AddMonoidHom.ext fun c => congrArg χ (congrFun (stableHomotopyMap_id B 0) c)

theorem comp_stableHomotopyHom_trivialMap (χ : B.StableHomotopyGroup 0 →+ D) :
    χ.comp (stableHomotopyHom (trivialMap A B) 0) = 0 :=
  AddMonoidHom.ext fun c => (congrArg χ (stableHomotopyMap_trivialMap 0 c)).trans χ.map_zero

variable [DivisibleBy D ℕ]

/-- The wedge of a cell for every character of a sphere has a character with all tests. -/
theorem exists_hasAllTests (D : Type) [AddCommGroup D] [DivisibleBy D ℕ] :
    ∃ (W : Spectrum) (Φ : W.StableHomotopyGroup 0 →+ D), HasAllTests Φ := by
  classical
  let R : Type := Σ n m : ℕ, (oneCell n m).StableHomotopyGroup 0 →+ D
  let level : R → ℕ := fun r => r.1
  let dim : R → ℕ := fun r => r.2.1
  let G : R → Type := fun r => (oneCell (level r) (dim r)).StableHomotopyGroup 0
  let ι : (Π₀ r, G r) →+ (cellWedge level dim).StableHomotopyGroup 0 :=
    DFinsupp.sumAddHom fun r => stableHomotopyHom (CellWedge.cellInclusion level dim r) 0
  let ψ : (Π₀ r, G r) →+ D := DFinsupp.sumAddHom fun r => r.2.2
  have hι : Function.Injective ι := fun x y hxy => DFinsupp.ext fun s => by
    have e : (stableHomotopyHom (CellWedge.cellProjection level dim s) 0).comp ι =
        DFinsupp.evalAddMonoidHom s := DFinsupp.addHom_ext fun r a => by
      show stableHomotopyMap (CellWedge.cellProjection level dim s) 0 (ι (DFinsupp.single r a)) =
        DFinsupp.single r a s
      rw [show ι (DFinsupp.single r a) = stableHomotopyMap (CellWedge.cellInclusion level dim r) 0 a
        from DFinsupp.sumAddHom_single _ r a]
      refine (congrFun (stableHomotopyMap_comp (CellWedge.cellInclusion level dim r)
        (CellWedge.cellProjection level dim s) 0) a).symm.trans ?_
      by_cases h : r = s
      · subst h
        rw [DFinsupp.single_eq_same, show CellWedge.cellInclusion level dim r ≫
          CellWedge.cellProjection level dim r = 𝟙 _ from CellWedge.hom_ext fun _ => by
            change mapLoop (CellWedge.cellProjection level dim r)
              (CellWedge.cellLoop level dim r) =
                CellWedge.cellLoop (fun _ : Unit => level r) (fun _ => dim r) ()
            rw [CellWedge.cellProjection, CellWedge.mapLoop_cellDesc, dif_pos rfl],
          stableHomotopyMap_id]
        rfl
      · rw [DFinsupp.single_eq_of_ne (Ne.symm h), show CellWedge.cellInclusion level dim r ≫
          CellWedge.cellProjection level dim s = trivialMap _ _ from CellWedge.hom_ext fun _ => by
            change mapLoop (CellWedge.cellProjection level dim s)
              (CellWedge.cellLoop level dim r) = GenLoop.const
            rw [CellWedge.cellProjection, CellWedge.mapLoop_cellDesc, dif_neg h],
          stableHomotopyMap_trivialMap]
    exact (DFunLike.congr_fun e x).symm.trans
      ((congrArg _ hxy).trans (DFunLike.congr_fun e y))
  let : DivisibleBy D ℤ := AddGroup.divisibleByIntOfDivisibleByNat D
  obtain ⟨Φ, hΦ⟩ := (Module.Baer.of_divisible D).extension_property_addMonoidHom ι hι ψ
  refine ⟨_, Φ, fun n m χ => ⟨CellWedge.cellLoop level dim ⟨n, m, χ⟩, AddMonoidHom.ext fun c => ?_⟩⟩
  refine Eq.trans (congrArg Φ ?_) ((DFunLike.congr_fun hΦ
    (DFinsupp.single (⟨n, m, χ⟩ : R) c)).trans
    (DFinsupp.sumAddHom_single (fun r : R => r.2.2) (⟨n, m, χ⟩ : R) c))
  exact (DFinsupp.sumAddHom_single
    (fun r => stableHomotopyHom (CellWedge.cellInclusion level dim r) 0) (⟨n, m, χ⟩ : R) c).symm

/-- For a spectrum with a character whose tests realise everything and detect the classes, every
character of another spectrum comes from a map to one that is equivalent to it. -/
theorem exists_characterSpan {θ : K.StableHomotopyGroup 0 →+ D} (ha : HasAllTests θ)
    (hd : TestsDetect θ) (χ : B.StableHomotopyGroup 0 →+ D) :
    ∃ (Z : Spectrum) (i : B ⟶ Z) (j : K ⟶ Z) (θ' : Z.StableHomotopyGroup 0 →+ D),
      θ'.comp (stableHomotopyHom i 0) = χ ∧ θ'.comp (stableHomotopyHom j 0) = θ ∧
        TestsDetect θ' ∧ stableEquivalences j := by
  obtain ⟨Z, c, θ', hc, hd'⟩ := exists_testsDetect_completion
    (χ.comp (stableHomotopyHom (prodFst B K) 0) + θ.comp (stableHomotopyHom (prodSnd B K) 0))
  have hj : θ'.comp (stableHomotopyHom (prodLift (trivialMap K B) (𝟙 K) ≫ c) 0) = θ := by
    rw [comp_stableHomotopyHom_comp, hc, comp_prodLift, comp_stableHomotopyHom_id,
      comp_stableHomotopyHom_trivialMap, zero_add]
  refine ⟨Z, prodLift (𝟙 B) (trivialMap B K) ≫ c, _, θ', ?_, hj, hd',
    stableEquivalences_of_tests _ hj ha hd hd'⟩
  rw [comp_stableHomotopyHom_comp, hc, comp_prodLift, comp_stableHomotopyHom_id,
    comp_stableHomotopyHom_trivialMap, add_zero]

/-- Two maps with one character to a spectrum whose tests realise everything and detect the
classes are one morphism of the stable homotopy category. -/
theorem Q_map_eq_of_character {θ : K.StableHomotopyGroup 0 →+ D} (ha : HasAllTests θ)
    (hd : TestsDetect θ) {f g : B ⟶ K}
    (h : θ.comp (stableHomotopyHom f 0) = θ.comp (stableHomotopyHom g 0)) :
    stableEquivalences.Q.map f = stableEquivalences.Q.map g := by
  let θ₀ : (B.prod K).StableHomotopyGroup 0 →+ D :=
    (-θ.comp (stableHomotopyHom f 0)).comp (stableHomotopyHom (prodFst B K) 0) +
      θ.comp (stableHomotopyHom (prodSnd B K) 0)
  have hf : θ₀.comp (stableHomotopyHom (prodLift (𝟙 B) f) 0) = 0 := by
    rw [comp_prodLift, comp_stableHomotopyHom_id, neg_add_cancel]
  obtain ⟨θ₁, h₁⟩ := exists_extend_cofibre (prodLift (𝟙 B) f) θ₀ hf
  have hg : θ₁.comp
      (stableHomotopyHom (prodLift (𝟙 B) g ≫ cofibreInclusion (prodLift (𝟙 B) f)) 0) = 0 := by
    rw [comp_stableHomotopyHom_comp, h₁, comp_prodLift, comp_stableHomotopyHom_id, ← h,
      neg_add_cancel]
  obtain ⟨θ₂, h₂⟩ :=
    exists_extend_cofibre (prodLift (𝟙 B) g ≫ cofibreInclusion (prodLift (𝟙 B) f)) θ₁ hg
  obtain ⟨Z, c, θ₃, h₃, hd₃⟩ := exists_testsDetect_completion θ₂
  let e : B.prod K ⟶ Z := cofibreInclusion (prodLift (𝟙 B) f) ≫
    cofibreInclusion (prodLift (𝟙 B) g ≫ cofibreInclusion (prodLift (𝟙 B) f)) ≫ c
  have hj : stableEquivalences (prodLift (trivialMap K B) (𝟙 K) ≫ e) := by
    refine stableEquivalences_of_tests (θ' := θ₃) _ ?_ ha hd hd₃
    rw [comp_stableHomotopyHom_comp, comp_stableHomotopyHom_comp, comp_stableHomotopyHom_comp, h₃,
      h₂, h₁, comp_prodLift, comp_stableHomotopyHom_trivialMap, comp_stableHomotopyHom_id, zero_add]
  -- in the completed cones both graphs are trivial
  have hf0 : stableEquivalences.Q.map (prodLift (𝟙 B) f ≫ e) =
      stableEquivalences.Q.map (trivialMap B Z) := by
    rw [← Category.assoc, Functor.map_comp, Q_comp_cofibreInclusion, ← Functor.map_comp,
      trivialMap_comp]
  have hg0 : stableEquivalences.Q.map (prodLift (𝟙 B) g ≫ e) =
      stableEquivalences.Q.map (trivialMap B Z) := by
    rw [← Category.assoc, ← Category.assoc, Functor.map_comp, Q_comp_cofibreInclusion,
      ← Functor.map_comp, trivialMap_comp]
  -- the graph followed by the shear is determined by its second component
  have hshear : stableEquivalences (prodLift (prodFst B K) e) := fun k => by
    have hfst : ∀ a, stableHomotopyMap (prodFst B Z) k
        (stableHomotopyMap (prodLift (prodFst B K) e) k a) = stableHomotopyMap (prodFst B K) k a :=
      fun a => (congrFun (stableHomotopyMap_comp _ _ k) a).symm
    have hsnd : ∀ a, stableHomotopyMap (prodSnd B Z) k
        (stableHomotopyMap (prodLift (prodFst B K) e) k a) =
          stableHomotopyMap (prodLift (𝟙 B) (trivialMap B K) ≫ e) k
              (stableHomotopyMap (prodFst B K) k a) +
            stableHomotopyMap (prodLift (trivialMap K B) (𝟙 K) ≫ e) k
              (stableHomotopyMap (prodSnd B K) k a) := fun a => by
      refine (congrFun (stableHomotopyMap_comp _ _ k) a).symm.trans ?_
      rw [stableHomotopyMap_comp (prodLift (𝟙 B) (trivialMap B K)) e,
        stableHomotopyMap_comp (prodLift (trivialMap K B) (𝟙 K)) e]
      exact (congrArg (stableHomotopyMap e k) (inclusion_add_inclusion a).symm).trans
        (stableHomotopyMap_add e _ _)
    refine ⟨fun a b hab => ?_, fun z => ?_⟩
    · have h₁ := congrArg (stableHomotopyMap (prodFst B Z) k) hab
      have h₂ := congrArg (stableHomotopyMap (prodSnd B Z) k) hab
      rw [hfst, hfst] at h₁
      rw [hsnd, hsnd, h₁] at h₂
      exact ext_projections h₁ ((hj k).1 (add_left_cancel h₂))
    · obtain ⟨w, hw⟩ := (hj k).2 (stableHomotopyMap (prodSnd B Z) k z -
        stableHomotopyMap (prodLift (𝟙 B) (trivialMap B K) ≫ e) k
          (stableHomotopyMap (prodFst B Z) k z))
      obtain ⟨a, ha⟩ := (bijective_prod B K k).2 (stableHomotopyMap (prodFst B Z) k z, w)
      obtain ⟨ha₁, ha₂⟩ := Prod.ext_iff.1 ha
      refine ⟨a, ext_projections ((hfst a).trans ha₁) ?_⟩
      rw [hsnd, show stableHomotopyMap (prodFst B K) k a = _ from ha₁,
        show stableHomotopyMap (prodSnd B K) k a = w from ha₂, hw, add_sub_cancel]
  have : IsIso (stableEquivalences.Q.map (prodLift (prodFst B K) e)) :=
    MorphismProperty.Q_inverts _ _ hshear
  have key : stableEquivalences.Q.map (prodLift (𝟙 B) f) =
      stableEquivalences.Q.map (prodLift (𝟙 B) g) := by
    refine (cancel_mono (stableEquivalences.Q.map (prodLift (prodFst B K) e))).1 ?_
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact Q_prodLift_id_eq (hf0.trans hg0.symm)
  have := congrArg (· ≫ stableEquivalences.Q.map (prodSnd B K)) key
  simpa only [← Functor.map_comp, prodLift_snd] using this

/-- Two spans from a spectrum to the completed spectrum with one character give one morphism. -/
theorem span_eq_of_character {θ : K.StableHomotopyGroup 0 →+ D} (ha : HasAllTests θ)
    (hd : TestsDetect θ) {Z Z' : Spectrum} (i : B ⟶ Z) (j : K ⟶ Z) (i' : B ⟶ Z') (j' : K ⟶ Z')
    (θZ : Z.StableHomotopyGroup 0 →+ D) (θZ' : Z'.StableHomotopyGroup 0 →+ D)
    (hj : θZ.comp (stableHomotopyHom j 0) = θ) (hj' : θZ'.comp (stableHomotopyHom j' 0) = θ)
    (hi : θZ.comp (stableHomotopyHom i 0) = θZ'.comp (stableHomotopyHom i' 0))
    (sj : stableEquivalences j) (sj' : stableEquivalences j') :
    stableEquivalences.Q.map i ≫ (Localization.Construction.wIso j sj).inv =
      stableEquivalences.Q.map i' ≫ (Localization.Construction.wIso j' sj').inv := by
  obtain ⟨W, c, θW, hc, hdW⟩ := exists_testsDetect_completion
    (θZ.comp (stableHomotopyHom (prodFst Z Z') 0) + θZ'.comp (stableHomotopyHom (prodSnd Z Z') 0))
  let e₁ : Z ⟶ W := prodLift (𝟙 Z) (trivialMap Z Z') ≫ c
  let e₂ : Z' ⟶ W := prodLift (trivialMap Z' Z) (𝟙 Z') ≫ c
  have he₁ : θW.comp (stableHomotopyHom e₁ 0) = θZ := by
    rw [comp_stableHomotopyHom_comp, hc, comp_prodLift, comp_stableHomotopyHom_id,
      comp_stableHomotopyHom_trivialMap, add_zero]
  have he₂ : θW.comp (stableHomotopyHom e₂ 0) = θZ' := by
    rw [comp_stableHomotopyHom_comp, hc, comp_prodLift, comp_stableHomotopyHom_id,
      comp_stableHomotopyHom_trivialMap, zero_add]
  have hw₁ : θW.comp (stableHomotopyHom (j ≫ e₁) 0) = θ := by
    rw [comp_stableHomotopyHom_comp, he₁, hj]
  have hw₂ : θW.comp (stableHomotopyHom (j' ≫ e₂) 0) = θ := by
    rw [comp_stableHomotopyHom_comp, he₂, hj']
  have haW : HasAllTests θW := ha.map _ hw₁
  have hK := Q_map_eq_of_character haW hdW (hw₁.trans hw₂.symm)
  have hB : stableEquivalences.Q.map (i ≫ e₁) = stableEquivalences.Q.map (i' ≫ e₂) :=
    Q_map_eq_of_character haW hdW (by
      rw [comp_stableHomotopyHom_comp, he₁, comp_stableHomotopyHom_comp, he₂, hi])
  have : IsIso (stableEquivalences.Q.map (j ≫ e₁)) :=
    MorphismProperty.Q_inverts _ _ (stableEquivalences_of_tests _ hw₁ ha hd hdW)
  refine (cancel_mono (stableEquivalences.Q.map (j ≫ e₁))).1 ?_
  conv_rhs => rw [hK]
  rw [Functor.map_comp _ j e₁, Functor.map_comp _ j' e₂, Category.assoc, Category.assoc]
  show stableEquivalences.Q.map i ≫ (Localization.Construction.wIso j sj).inv ≫
      (Localization.Construction.wIso j sj).hom ≫ stableEquivalences.Q.map e₁ =
    stableEquivalences.Q.map i' ≫ (Localization.Construction.wIso j' sj').inv ≫
      (Localization.Construction.wIso j' sj').hom ≫ stableEquivalences.Q.map e₂
  rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_comp, hB]

omit [DivisibleBy D ℕ] in
/-- A homomorphism on stable homotopy is additive on loops. -/
theorem isAdditive_addMonoidHom {k : ℤ} (χ : B.StableHomotopyGroup k →+ D) : B.IsAdditive k χ :=
  fun _ _ h f g => (congrArg χ (mk_add_mk h f g).symm).trans (χ.map_add _ _)

end Spectrum

open Spectrum

/-- For every divisible group `D` there is a spectrum with a character of its zeroth stable
homotopy that represents the characters of zeroth stable homotopy with values in `D`. -/
theorem exists_characterDual (D : Type) [AddCommGroup D] [DivisibleBy D ℕ] :
    ∃ (K : Spectrum) (θ : K.StableHomotopyGroup 0 → D), K.IsAdditive 0 θ ∧
      ∀ B : Spectrum, Set.BijOn (fun u : HomotopyClasses B K => θ ∘ inducedMap u 0) Set.univ
        {χ | B.IsAdditive 0 χ} := by
  obtain ⟨W, Φ, hW⟩ := exists_hasAllTests D
  obtain ⟨K, c, θ, hc, hd⟩ := exists_testsDetect_completion Φ
  have ha : HasAllTests θ := hW.map c hc
  choose Z i j θZ hi hj _ sj using fun (B : Spectrum) (χ : B.StableHomotopyGroup 0 →+ D) =>
    exists_characterSpan ha hd χ
  -- the morphism of a character and its property
  let cls (B : Spectrum) (χ : B.StableHomotopyGroup 0 →+ D) : HomotopyClasses B K :=
    stableEquivalences.Q.map (i B χ) ≫ (Localization.Construction.wIso (j B χ) (sj B χ)).inv
  have hcls : ∀ (B : Spectrum) (χ : B.StableHomotopyGroup 0 →+ D),
      θ ∘ inducedMap (cls B χ) 0 = χ := fun B χ => by
    funext x
    let J := Localization.Construction.wIso (j B χ) (sj B χ)
    let y := inducedMap (E := Z B χ) (F := K) J.inv 0 (stableHomotopyMap (i B χ) 0 x)
    have e : inducedMap (cls B χ) 0 x = y :=
      (inducedMap_comp _ _ 0 x).trans (congrArg (inducedMap J.inv 0) (inducedMap_Q (i B χ) 0 x))
    have e' : stableHomotopyMap (j B χ) 0 y = stableHomotopyMap (i B χ) 0 x := by
      rw [← inducedMap_Q]
      exact ConcreteCategory.congr_hom ((stableHomotopyFunctor 0).mapIso J).inv_hom_id
        (stableHomotopyMap (i B χ) 0 x)
    show θ (inducedMap (cls B χ) 0 x) = χ x
    rw [e]
    exact (DFunLike.congr_fun (hj B χ) y).symm.trans
      ((congrArg (θZ B χ) e').trans (DFunLike.congr_fun (hi B χ) x))
  -- composition with any morphism takes the morphism of a character to that of the composite
  let P : MorphismProperty stableEquivalences.Localization := fun X Y f =>
    ∀ χ : Y.as.obj.StableHomotopyGroup 0 →+ D,
      cls X.as.obj (χ.comp (inducedHom (A := X.as.obj) (B := Y.as.obj) f 0)) =
        (f ≫ cls Y.as.obj χ : _)
  have : P.IsStableUnderComposition := ⟨fun {X Y Z} f g hf hg χ => by
    refine Eq.trans ?_ ((hf _).trans ((congrArg (f ≫ ·) (hg χ)).trans
      (Category.assoc f g _).symm))
    exact congrArg (cls X.as.obj) (AddMonoidHom.ext fun x => congrArg χ
      (inducedMap_comp (A := X.as.obj) (B := Y.as.obj) (C := Z.as.obj) f g 0 x))⟩
  have hP : P = ⊤ := by
    refine Localization.Construction.morphismProperty_eq_top P (fun A B φ χ => ?_)
      fun A B w hw χ => ?_
    · refine Eq.trans ?_ ((congrArg (· ≫ _) (stableEquivalences.Q.map_comp φ (i B χ))).trans
        (Category.assoc _ _ _))
      refine span_eq_of_character ha hd _ _ _ _ _ _ (hj _ _) (hj B χ) ?_ _ _
      refine (hi A _).trans (Eq.trans ?_ ((comp_stableHomotopyHom_comp _ φ (i B χ)).trans
        (congrArg (AddMonoidHom.comp · (stableHomotopyHom φ 0)) (hi B χ))).symm)
      exact AddMonoidHom.ext fun x => congrArg χ (inducedMap_Q φ 0 x)
    · let J := Localization.Construction.wIso w hw
      show cls B (χ.comp (inducedHom (A := B) (B := A) J.inv 0)) = J.inv ≫ cls A χ
      rw [Iso.eq_inv_comp]
      refine Eq.trans ?_ (congrArg (cls A) (?_ :
        (χ.comp (inducedHom (A := B) (B := A) J.inv 0)).comp
        (stableHomotopyHom w 0) = χ))
      · let χ' := χ.comp (inducedHom (A := B) (B := A) J.inv 0)
        refine Eq.trans ?_ (span_eq_of_character ha hd (w ≫ i B χ') (j B χ') _ _ (θZ B χ') _
          (hj B χ') (hj A _) ?_ (sj B χ') _)
        · exact (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (stableEquivalences.Q.map_comp w (i B χ')).symm)
        · rw [comp_stableHomotopyHom_comp, hi, hi]
      · refine AddMonoidHom.ext fun x => congrArg χ ?_
        show inducedMap (E := B) (F := A) J.inv 0 (stableHomotopyMap w 0 x) = x
        rw [← inducedMap_Q]
        exact ConcreteCategory.congr_hom ((stableHomotopyFunctor 0).mapIso J).hom_inv_id x
  have hid : cls K θ = 𝟙 _ := by
    refine (span_eq_of_character ha hd (i K θ) (j K θ) (𝟙 K) (𝟙 K) _ θ (hj K θ)
      (comp_stableHomotopyHom_id θ) ((hi K θ).trans (comp_stableHomotopyHom_id θ).symm) _
      (fun k => by rw [stableHomotopyMap_id]; exact Function.bijective_id)).trans ?_
    exact (Localization.Construction.wIso (𝟙 K) _).hom_inv_id
  refine ⟨K, θ, isAdditive_addMonoidHom θ, fun B =>
    ⟨fun u _ => isAdditive_addMonoidHom (θ.comp (inducedHom u 0)), fun u _ v _ huv => ?_,
      fun χ hχ => ⟨cls B hχ.toAddMonoidHom, trivial, hcls B _⟩⟩⟩
  have key : ∀ w : HomotopyClasses B K, cls B (θ.comp (inducedHom w 0)) = w := fun w =>
    ((hP.symm ▸ trivial : P w) θ).trans ((congrArg (w ≫ ·) hid).trans (Category.comp_id w))
  exact (key u).symm.trans ((congrArg (cls B)
    (AddMonoidHom.ext fun x => congrFun huv x)).trans (key v))

end StableHomotopy

end Canon

end
