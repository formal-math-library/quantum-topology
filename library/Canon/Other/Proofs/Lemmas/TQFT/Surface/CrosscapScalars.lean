import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapSeparation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ClosedNormalForm
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnorientedShapes

/-!
# The closed states of the circle without orientations

In unoriented bordisms of one-manifolds a closed connected state of the circle, made of handles or
of Möbius bands, is a connected surface whose Euler characteristic and number of sheets determine
its type. So a product of such scalars determines the types of its factors.

## Main definitions

* `unorientedCircle`.

## Main results

* `exists_connected_state_comp_counit`, `exists_scalarState`;
* `isSeparating_mobiusHom`.
-/

open CategoryTheory MonoidalCategory Set Function Topology
open scoped Manifold ContDiff Real MonObj ComonObj

noncomputable section

namespace Canon.TQFT

open FrobeniusWord

/-- A bordism whose components all reach the outgoing end, glued to a connected one, is
connected. -/
theorem connectedSpace_comp_of_meets {X Y Z : ClosedOrientedManifold 1} (W : Bordism X Y)
    (V : Bordism Y Z) [ConnectedSpace V.carrier]
    (h : ∀ w, ∃ y, W.outCollar (y, 0) ∈ connectedComponent w) :
    ConnectedSpace (W.comp V).carrier :=
  haveI : ConnectedSpace V.forget.carrier := ‹_›
  UnorientedBordism.connectedSpace_comp_of_meets W.forget V.forget h

/-- Handles on the disc make connected surfaces. -/
theorem exists_connected_handlesHom (n : ℕ) :
    ∃ W : Bordism (ClosedOrientedManifold.empty 1) circle,
      Bord.homMk (X := 𝟙_ (Bord 1)) (Y := Bord.circle) W = handlesHom n ∧
        ConnectedSpace W.carrier ∧ HasEulerChar W.carrier (1 - 2 * (n : ℤ)) := by
  induction n with
  | zero =>
    exact ⟨discFrom, rfl, UnknotTube.connectedSpace_collaredDisc, by
      rw [show 1 - 2 * ((0 : ℕ) : ℤ) = 1 by simp]; exact hasEulerChar_disc⟩
  | succ n ih =>
    obtain ⟨W, hW, hc, hχ⟩ := ih
    have : ConnectedSpace pantsMul.carrier := Manifold.PantsDomain.connectedSpace_surface
    have : ConnectedSpace pantsComul.carrier := Manifold.PantsDomain.connectedSpace_surface
    have : ConnectedSpace (pantsComul.comp pantsMul).carrier :=
      connectedSpace_comp_of_meets _ _ fun w ↦ ⟨.inl 1, by simp⟩
    refine ⟨W.comp (pantsComul.comp pantsMul), by rw [handlesHom, ← hW]; rfl,
      connectedSpace_comp_of_meets _ _ fun w ↦ ⟨(1 : Circle), by simp⟩, ?_⟩
    rw [show 1 - 2 * ((n + 1 : ℕ) : ℤ) = 1 - 2 * (n : ℤ) + (-1 + -1) by push_cast; ring]
    exact hasEulerChar_comp _ _ hχ
      (hasEulerChar_comp _ _ hasEulerChar_pantsComul hasEulerChar_pantsMul)

/-- The circle as an object of unoriented bordisms. -/
abbrev unorientedCircle : UnorientedBord 1 := Bord.forget.obj Bord.circle

variable [MonObj unorientedCircle] [ComonObj unorientedCircle]
  (hη : η[unorientedCircle] = (Bord.forget.map discFromHom : (𝟙_ _) ⟶ unorientedCircle))
  (hμ : μ[unorientedCircle] =
    (Bord.forget.map pantsMulHom : unorientedCircle ⊗ unorientedCircle ⟶ unorientedCircle))
  (hΔ : Δ[unorientedCircle] =
    (Bord.forget.map pantsComulHom : unorientedCircle ⟶ unorientedCircle ⊗ unorientedCircle))
  (hε : ε[unorientedCircle] = (Bord.forget.map discToHom : unorientedCircle ⟶ (𝟙_ _)))

omit [ComonObj unorientedCircle] in
include hμ in
/-- Möbius bands multiplied are folded circles glued to one connected oriented surface. -/
theorem exists_crosscaps (j : ℕ) :
    ∃ (X : Bord 1) (ν : X.manifold.forget.FreeInvolution) (e : Circle → X.manifold.carrier)
      (V : Bordism X.manifold circle), IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ e ∧
        (∀ z, e (Circle.exp π * z) = ν.toDiffeomorph (e z)) ∧ HasEulerChar ν.Space 0 ∧
        ConnectedSpace V.carrier ∧ HasEulerChar V.carrier (-(j : ℤ)) ∧
        UnorientedBord.homMk (X := 𝟙_ _) (Y := Bord.forget.obj X) ν.foldBordism ≫
          Bord.forget.map (Bord.homMk (X := X) (Y := Bord.circle) V) =
            CrosscapLabel.crosscaps mobiusHom j := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  let cyl := Bordism.cylinder (X := circle) (Y := circle)
    (Diffeomorph.refl (𝓡 1) circle.carrier ∞) (isOrientationPreserving_id _)
  have hcyl : HasEulerChar cyl.carrier 0 :=
    (hasEulerChar_cylinder_clopen (X := circle) isClopen_univ).of_homeomorph
      (Homeomorph.Set.univ _)
  have : ConnectedSpace (Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have : ConnectedSpace cyl.carrier :=
    inferInstanceAs (ConnectedSpace (Circle × Icc (0 : ℝ) 1))
  induction j with
  | zero =>
    refine ⟨Bord.circle, circleHalfTurn, id, cyl,
      (Diffeomorph.refl (𝓡 1) circle.carrier ∞).isLocalDiffeomorph, fun _ ↦ rfl,
      hasEulerChar_mobius, inferInstance, by simpa using hcyl, ?_⟩
    exact (congrArg (mobiusHom ≫ ·) (Bord.forget.map_id Bord.circle)).trans (Category.comp_id _)
  | succ j ih =>
    obtain ⟨X, ν, e, V, he, heν, hν, hVc, hVχ, hV⟩ := ih
    have : ConnectedSpace pantsMul.carrier := Manifold.PantsDomain.connectedSpace_surface
    refine ⟨Bord.circle ⊗ X, circleHalfTurn.sum ν, Sum.inl, (cyl.sum V).comp pantsMul,
      isLocalDiffeomorph_inl, fun _ ↦ rfl, ?_, connectedSpace_comp_of_meets _ _ ?_, ?_, ?_⟩
    · simpa using hasEulerChar_fold_sum circleHalfTurn ν hasEulerChar_mobius hν
    · rintro (w | w)
      · exact ⟨.inl 1, (isPreconnected_range continuous_inl).subset_connectedComponent
          ⟨w, rfl⟩ ⟨cyl.outCollar ((1 : Circle), 0), rfl⟩⟩
      · exact ⟨.inr 1, (isPreconnected_range continuous_inr).subset_connectedComponent
          ⟨w, rfl⟩ ⟨V.outCollar ((1 : Circle), 0), rfl⟩⟩
    · rw [show -((j + 1 : ℕ) : ℤ) = 0 + -(j : ℤ) + -1 by push_cast; ring]
      exact hasEulerChar_comp _ _ (hcyl.sum hVχ) hasEulerChar_pantsMul
    · rw [CrosscapLabel.crosscaps, ← hV, mulBy, hμ]
      have hsum : UnorientedBord.homMk (X := 𝟙_ _) (Y := unorientedCircle ⊗ Bord.forget.obj X)
          (circleHalfTurn.sum ν).foldBordism = (λ_ (𝟙_ _)).inv ≫
            (mobiusHom ⊗ₘ UnorientedBord.homMk (X := 𝟙_ _) (Y := Bord.forget.obj X)
              ν.foldBordism) := by
        let e₀ : (ClosedManifold.empty 1).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
            ((ClosedManifold.empty 1).disjointUnion (ClosedManifold.empty 1)).carrier :=
          (Diffeomorph.sumEmpty (𝓡 1) (ClosedManifold.empty 1).carrier ∞).symm
        refine (UnorientedBord.homMk_sound (X := 𝟙_ _) (Y := unorientedCircle ⊗ Bord.forget.obj X)
          (circleHalfTurn.isEquivalent_foldBordism_sum ν e₀)).trans ?_
        refine (UnorientedBord.ofDiffeomorph_comp_homMk (X := 𝟙_ _)
          (Y := (𝟙_ _) ⊗ (𝟙_ _)) _ _).symm.trans ?_
        have h₀ : UnorientedBord.ofDiffeomorph (X := 𝟙_ _) (Y := (𝟙_ _) ⊗ (𝟙_ _)) e₀ =
            (λ_ (𝟙_ _)).inv :=
          UnorientedBord.ofDiffeomorph_congr fun x ↦
            isEmptyElim (α := (ClosedManifold.empty 1).carrier) x
        rw [h₀]
        rfl
      have hmap : Bord.forget.map (Bord.homMk (X := Bord.circle ⊗ X) (Y := Bord.circle)
          ((cyl.sum V).comp pantsMul)) = (unorientedCircle ◁ Bord.forget.map (Bord.homMk (X := X)
            (Y := Bord.circle) V)) ≫ Bord.forget.map pantsMulHom := rfl
      refine (congrArg₂ CategoryStruct.comp hsum hmap).trans ?_
      simp only [Category.assoc, leftUnitor_inv_naturality_assoc, tensorHom_def,
        MonoidalCategory.whiskerLeft_comp]
      have key {P Q R : UnorientedBord 1} (a : (𝟙_ _) ⟶ unorientedCircle) (f : (𝟙_ _) ⟶ P)
          (g : P ⟶ Q)
          (m : unorientedCircle ⊗ Q ⟶ R) :
          ((a ▷ (𝟙_ _)) ≫ (unorientedCircle ◁ f) ≫ (unorientedCircle ◁ g) ≫ m) =
            (((𝟙_ _) ◁ f) ≫ ((𝟙_ _) ◁ g) ≫ (a ▷ Q) ≫ m) := by
        rw [whisker_exchange_assoc, whisker_exchange_assoc]
      exact congrArg _ (key _ _ _ _)

include hη hμ hΔ in
omit hε in
/-- Handles on the unit are handles on the disc. -/
theorem genusState_circle (g : ℕ) :
    genusState unorientedCircle g =
      (Bord.forget.map (handlesHom g) : (𝟙_ _) ⟶ unorientedCircle) := by
  induction g with
  | zero => exact hη
  | succ g ih =>
    rw [genusState, ih, handlesHom, Functor.map_comp, handle, hΔ, hμ]
    exact congrArg _ (Bord.forget.map_comp _ _).symm

include hη hμ hΔ hε in
/-- The scalar of a type is a connected surface with its Euler characteristic, with one sheet
exactly if it is non-orientable. -/
theorem exists_connected_state_comp_counit (a : CrosscapLabel) :
    ∃ W : UnorientedBordism (ClosedManifold.empty 1) (ClosedManifold.empty 1),
      UnorientedBord.homMk (X := 𝟙_ _) (Y := 𝟙_ _) W =
          CrosscapLabel.state mobiusHom a ≫ ε[unorientedCircle] ∧
        ConnectedSpace W.carrier ∧ HasEulerChar W.carrier (2 - (a.defect : ℤ)) ∧
        ∀ c, (W.sheetBase ⁻¹' {c}).Subsingleton ↔ a.IsNonorientable := by
  have : ConnectedSpace discTo.carrier := UnknotTube.connectedSpace_collaredDisc
  cases a with
  | orientable g =>
    obtain ⟨W, hW, hc, hχ⟩ := exists_connected_handlesHom g
    have hcc : ConnectedSpace (W.comp discTo).carrier :=
      connectedSpace_comp_of_meets _ _ fun w ↦ ⟨(1 : Circle), by simp⟩
    refine ⟨(W.comp discTo).forget, ?_, hcc, ?_, fun c ↦ iff_of_false (fun hs ↦ ?_) _root_.id⟩
    · rw [CrosscapLabel.state, genusState_circle hη hμ hΔ, ← hW, hε]
      rfl
    · rw [show (2 : ℤ) - ((CrosscapLabel.orientable g).defect : ℤ) = 1 - 2 * (g : ℤ) + 1 by
        simp only [CrosscapLabel.defect]; push_cast; ring]
      exact hasEulerChar_comp _ _ hχ hasEulerChar_disc
    · obtain ⟨s, hs₁, -, hs₂, -⟩ := UnorientedBordism.exists_sheet_forget (W.comp discTo)
      obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
      exact hs₂ w w (hs (congrArg ConnectedComponents.mk (hs₁ w))
        (congrArg ConnectedComponents.mk (hs₁ w)))
  | nonorientable j =>
    obtain ⟨X, ν, e, V, he, heν, hν, hVc, hVχ, hV⟩ := exists_crosscaps hμ j
    have : ConnectedSpace (V.comp discTo).forget.carrier :=
      connectedSpace_comp_of_meets _ _ fun w ↦ ⟨(1 : Circle), by simp⟩
    refine ⟨ν.foldBordism.comp (V.comp discTo).forget, ?_, connectedSpace_fold_comp ν _, ?_,
      fun c ↦ iff_of_true (subsingleton_sheetFibre_fold_comp ν _ he heν c) trivial⟩
    · rw [CrosscapLabel.state, ← hV, hε]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      rfl
    · rw [show (2 : ℤ) - ((CrosscapLabel.nonorientable j).defect : ℤ) = 0 + (-(j : ℤ) + 1) by
        simp only [CrosscapLabel.defect]; push_cast; ring]
      exact hasEulerChar_fold_comp ν _ hν (hasEulerChar_comp _ _ hVχ hasEulerChar_disc)

omit [MonObj unorientedCircle] [ComonObj unorientedCircle] hη hμ hΔ hε in
/-- Glued along the empty manifold, a bordism keeps its components. -/
theorem exists_componentsEquiv_comp_empty {W V : UnorientedBordism (ClosedManifold.empty 1)
    (ClosedManifold.empty 1)} :
    ∃ e : ConnectedComponents W.carrier ⊕ ConnectedComponents V.carrier ≃
        ConnectedComponents (W.comp V).carrier,
      (∀ c, ∀ χ, HasEulerChar ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) χ →
        HasEulerChar ↥(ConnectedComponents.mk ⁻¹' {e (.inl c)} : Set (W.comp V).carrier) χ) ∧
      (∀ c, ∀ χ, HasEulerChar ↥(ConnectedComponents.mk ⁻¹' {c} : Set V.carrier) χ →
        HasEulerChar ↥(ConnectedComponents.mk ⁻¹' {e (.inr c)} : Set (W.comp V).carrier) χ) ∧
      (∀ c, ((W.comp V).sheetBase ⁻¹' {e (.inl c)}).Subsingleton ↔
        (W.sheetBase ⁻¹' {c}).Subsingleton) ∧
      ∀ c, ((W.comp V).sheetBase ⁻¹' {e (.inr c)}).Subsingleton ↔
        (V.sheetBase ⁻¹' {c}).Subsingleton := by
  let G := W.gluing V
  have h₁ : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ G.inl := fun w ↦
    G.isLocalDiffeomorphAt_inl fun ⟨y, _⟩ ↦ isEmptyElim (α := (ClosedManifold.empty 1).carrier) y
  have h₂ : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ G.inr := fun w ↦
    G.isLocalDiffeomorphAt_inr fun ⟨y, _⟩ ↦ isEmptyElim (α := (ClosedManifold.empty 1).carrier) y
  have hid := (Diffeomorph.refl (𝓡 1) (ClosedManifold.empty 1).carrier ∞).isLocalDiffeomorph
  obtain ⟨e₁, d₁, he₁, hd₁, hmk₁, -, -, hb₁, hf₁, hχ₁⟩ :=
    UnorientedBordism.exists_componentsMap (W₁ := W) (W₂ := W.comp V) h₁ G.inl_injective hid
      fun y ↦ isEmptyElim (α := (ClosedManifold.empty 1).carrier) y
  obtain ⟨e₂, d₂, he₂, hd₂, hmk₂, -, -, hb₂, hf₂, hχ₂⟩ :=
    UnorientedBordism.exists_componentsMap (W₁ := V) (W₂ := W.comp V) h₂ G.inr_injective hid
      fun y ↦ isEmptyElim (α := (ClosedManifold.empty 1).carrier) y
  have : T2Space G.Space := inferInstanceAs (T2Space (W.comp V).carrier)
  have hcl : IsClopen (range G.inl) :=
    ⟨(isCompact_range G.continuous_inl).isClosed, h₁.isOpenMap.isOpen_range⟩
  have hne : ∀ c c', e₁ c ≠ e₂ c' := fun c c' h ↦ by
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe c'
    rw [hmk₁, hmk₂] at h
    obtain ⟨w', hw'⟩ := hcl.connectedComponent_subset (mem_range_self w)
      (ConnectedComponents.coe_eq_coe'.1 h.symm)
    exact isEmptyElim (α := (ClosedManifold.empty 1).carrier) (G.inl_eq_inr_iff.1 hw').choose
  have hsheet : ∀ {A B : Type} {S T : Type} {b : A → S} {b' : B → T} {e : S → T} {d : A → B},
      Injective e → Injective d → (∀ a, b' (d a) = e (b a)) →
      (∀ x c, b' x = e c → x ∈ range d) →
      ∀ c, ((b' ⁻¹' {e c}).Subsingleton ↔ (b ⁻¹' {c}).Subsingleton) :=
    fun {A B S T b b' e d} he hd hb hf c ↦ by
      refine ⟨fun h a ha a' ha' ↦ hd (h ((hb a).trans (congrArg e ha))
        ((hb a').trans (congrArg e ha'))), fun h x hx x' hx' ↦ ?_⟩
      obtain ⟨a, rfl⟩ := hf x c hx
      obtain ⟨a', rfl⟩ := hf x' c hx'
      exact congrArg d (h (he ((hb a).symm.trans hx)) (he ((hb a').symm.trans hx')))
  refine ⟨.ofBijective (Sum.elim e₁ e₂) ⟨he₁.sumElim he₂ hne, fun c ↦ ?_⟩, hχ₁, hχ₂,
    fun c ↦ hsheet he₁ hd₁ hb₁ hf₁ c, fun c ↦ hsheet he₂ hd₂ hb₂ hf₂ c⟩
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨v, rfl⟩
  exacts [⟨.inl w, hmk₁ w⟩, ⟨.inr v, hmk₂ v⟩]

include hη hμ hΔ hε in
/-- A product of scalars of types has one component for each, of that type. -/
theorem exists_scalarState : ∀ {r : ℕ} (m : Fin r → CrosscapLabel),
    ∃ (W : UnorientedBordism (ClosedManifold.empty 1) (ClosedManifold.empty 1))
      (c : Fin r ≃ ConnectedComponents W.carrier),
      UnorientedBord.homMk (X := 𝟙_ _) (Y := 𝟙_ _) W = scalarState mobiusHom m ∧
        (∀ j, HasEulerChar ↥(ConnectedComponents.mk ⁻¹' {c j} : Set W.carrier)
          (2 - ((m j).defect : ℤ))) ∧
        ∀ j, (W.sheetBase ⁻¹' {c j}).Subsingleton ↔ (m j).IsNonorientable := by
  intro r
  induction r with
  | zero =>
    intro m
    let W := UnorientedBord.emptyCylinder 1
    have : IsEmpty (ConnectedComponents W.carrier) :=
      ⟨fun c ↦ c.rec (fun w ↦ isEmptyElim w) fun _ _ _ ↦ rfl⟩
    exact ⟨W, Equiv.equivOfIsEmpty _ _, (Category.comp_id _).symm, fun j ↦ j.elim0,
      fun j ↦ j.elim0⟩
  | succ r ih =>
    intro m
    obtain ⟨V, c, hV, hVχ, hVs⟩ := ih (m ∘ Fin.succ)
    obtain ⟨N, hN, hNc, hNχ, hNs⟩ := exists_connected_state_comp_counit hη hμ hΔ hε (m 0)
    obtain ⟨e, eχ₁, eχ₂, es₁, es₂⟩ := exists_componentsEquiv_comp_empty (W := V) (V := N)
    have hsub : Subsingleton (ConnectedComponents N.carrier) :=
      ⟨fun a b ↦ by
        obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
        obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
        exact ConnectedComponents.coe_eq_coe'.2 (PreconnectedSpace.isPreconnected_univ
          |>.subset_connectedComponent (mem_univ b) (mem_univ a))⟩
    obtain ⟨n₀⟩ : Nonempty (ConnectedComponents N.carrier) :=
      ⟨ConnectedComponents.mk (Classical.arbitrary N.carrier)⟩
    let c' : Fin (r + 1) ≃ ConnectedComponents (V.comp N).carrier :=
      (finSuccEquiv r).trans ((Equiv.optionEquivSumPUnit.{0, 0} (Fin r)).trans
        ((c.sumCongr ⟨fun _ ↦ n₀, fun _ ↦ PUnit.unit, fun _ ↦ rfl,
          fun _ ↦ Subsingleton.elim _ _⟩).trans e))
    have h0 : c' 0 = e (.inr n₀) := by simp [c']
    have hs : ∀ j, c' j.succ = e (.inl (c j)) := fun j ↦ by simp [c']
    refine ⟨V.comp N, c', ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · refine ((congrArg₂ CategoryStruct.comp hV hN).trans ?_)
      have key {P : UnorientedBord 1} (d : P ⟶ (𝟙_ _)) (x : (𝟙_ _) ⟶ unorientedCircle) :
          (((λ_ P).inv ≫ (x ▷ P)) ≫ ((ε[unorientedCircle] ▷ P) ≫ (λ_ P).hom) ≫ d) =
            (d ≫ (x ≫ ε[unorientedCircle])) := by
        simp only [Category.assoc, ← comp_whiskerRight_assoc]
        rw [← leftUnitor_naturality, ← whisker_exchange_assoc,
          ← leftUnitor_inv_naturality_assoc, unitors_equal, rightUnitor_naturality,
          ← unitors_equal, Iso.inv_hom_id_assoc]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact (Category.assoc _ _ _).trans (congrArg _ (key _ _).symm)
    · cases j using Fin.cases with
      | zero =>
        rw [h0]
        refine eχ₂ _ _ ((hNχ.of_homeomorph (Homeomorph.Set.univ _).symm).of_homeomorph
          (Homeomorph.setCongr (eq_univ_of_forall fun x ↦ hsub.elim _ _).symm))
      | succ j => rw [hs]; exact eχ₁ _ _ (hVχ j)
    · cases j using Fin.cases with
      | zero => rw [h0]; exact (es₂ _).trans (hNs _)
      | succ j => rw [hs]; exact (es₁ _).trans (hVs j)

include hη hμ hΔ hε in
/-- The closed connected states of the circle tell the types of surfaces apart. -/
theorem isSeparating_mobiusHom : IsSeparating (A := unorientedCircle) mobiusHom := by
  intro r r' m m' h
  obtain ⟨W, c, hW, hχ, hs⟩ := exists_scalarState hη hμ hΔ hε m
  obtain ⟨W', c', hW', hχ', hs'⟩ := exists_scalarState hη hμ hΔ hε m'
  obtain ⟨e, d, -, -, hb, heχ⟩ := UnorientedBordism.IsEquivalent.exists_componentsEquiv
    (UnorientedBord.homMk_eq_iff.1 ((hW.trans h).trans hW'.symm))
  refine ⟨c.trans (e.trans c'.symm), funext fun j ↦ ?_⟩
  have hcj : c' (c.trans (e.trans c'.symm) j) = e (c j) := c'.apply_symm_apply _
  have h₁ := (hcj ▸ hχ' (c.trans (e.trans c'.symm) j)).unique (heχ _ _ (hχ j))
  have h₂ := hs' (c.trans (e.trans c'.symm) j)
  rw [hcj] at h₂
  refine CrosscapLabel.ext_defect (a := m' _) (b := m j) ?_ (h₂.symm.trans (Iff.trans ?_ (hs j)))
  · omega
  refine ⟨fun hsub a ha a' ha' ↦ d.injective (hsub ((hb a).trans (congrArg e ha))
    ((hb a').trans (congrArg e ha'))), fun hsub x hx x' hx' ↦ ?_⟩
  obtain ⟨a, rfl⟩ := d.surjective x
  obtain ⟨a', rfl⟩ := d.surjective x'
  exact congrArg d (hsub (e.injective ((hb a).symm.trans hx))
    (e.injective ((hb a').symm.trans hx')))

end Canon.TQFT
