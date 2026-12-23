import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.Boundary
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.GridLift
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.GridTransport
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridString

/-!
# Grids on one colour with prescribed sides

Between grids on one colour with canonical units a morphism of the planes at the colour is that
of a morphism of grids, and an isomorphism of these that of exactly one isomorphism. So
equivalences given on sides of a Morita grid, equal at the corners, extend to an equivalence onto
a Morita grid with exactly the prescribed sides.

## Main results

* `BraidedDualizability.BrTensModel.GridData.exists_pushforward_sides`: prescribed sides.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

/-- Restrictions along the two preorders commute on grids. -/
theorem GridData.pullback_comm {P' Q' : Type} [Preorder P'] [Preorder Q'] {m : ℕ}
    (L : GridData k m P Q) (f : P' →o P) (e : Q' →o Q) :
    (L.pullback (ColourMap.id m) OrderHom.id e).pullback (ColourMap.id m) f OrderHom.id =
      (L.pullback (ColourMap.id m) f OrderHom.id).pullback (ColourMap.id m) OrderHom.id e :=
  have h : L.pullback ((ColourMap.id m).comp (ColourMap.id m)) (OrderHom.id.comp f)
        (e.comp OrderHom.id) =
      L.pullback ((ColourMap.id m).comp (ColourMap.id m)) (f.comp OrderHom.id)
        (OrderHom.id.comp e) := rfl
  ((L.pullback_pullback _ _ _ _ _ _).trans h).trans (L.pullback_pullback _ _ _ _ _ _).symm

namespace GridHom

/-- An isomorphism at the colour is that of an isomorphism of morphisms of grids. -/
theorem exists_iso_fullColour {L L' : GridData k 1 P Q} (hL : L.HasCanonicalUnits)
    (hL' : L'.HasCanonicalUnits) {F G : GridHom L L'}
    (η : F.hom (fullColour 1) ≅ G.hom (fullColour 1)) :
    ∃ φ : F ≅ G, φ.hom.app (fullColour 1) = η.hom := by
  obtain ⟨A, rfl⟩ : ∃ A, L = GridData.ofPlane A := ⟨_, hL.eq_ofPlane⟩
  obtain ⟨B, rfl⟩ : ∃ B, L' = GridData.ofPlane B := ⟨_, hL'.eq_ofPlane⟩
  exact ⟨(atPoint A B).preimageIso η, (atPoint A B).map_preimage η.hom⟩

/-- Isomorphisms of morphisms of grids on one colour are equal when they are at the colour. -/
theorem iso_ext_fullColour {L L' : GridData k 1 P Q} (hL : L.HasCanonicalUnits)
    (hL' : L'.HasCanonicalUnits) {F G : GridHom L L'} {φ ψ : F ≅ G}
    (h : φ.hom.app (fullColour 1) = ψ.hom.app (fullColour 1)) : φ = ψ := by
  obtain ⟨A, rfl⟩ : ∃ A, L = GridData.ofPlane A := ⟨_, hL.eq_ofPlane⟩
  obtain ⟨B, rfl⟩ : ∃ B, L' = GridData.ofPlane B := ⟨_, hL'.eq_ofPlane⟩
  exact Iso.ext ((atPoint A B).map_injective h)

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {m m' : ℕ}

/-- Equal morphisms have equal morphisms of planes. -/
theorem heq_hom {L L' M M' : GridData k m P Q} (hL : L = M) (hL' : L' = M') {F : GridHom L L'}
    {G : GridHom M M'} (hF : HEq F G) (S : Fin m → Bool) : HEq (F.hom S) (G.hom S) := by
  subst hL hL'
  cases hF
  rfl

/-- Restrictions of equal morphisms are equal. -/
theorem heq_pullback {L L' M M' : GridData k m P Q} (hL : L = M) (hL' : L' = M')
    {F : GridHom L L'} {G : GridHom M M'} (hF : HEq F G) (φ : ColourMap m' m) (f : P' →o P)
    (e : Q' →o Q) : HEq (F.pullback φ f e) (G.pullback φ f e) := by
  subst hL hL'
  cases hF
  rfl

/-- Restrictions along the two preorders commute on morphisms of grids. -/
theorem heq_pullback_comm {L L' : GridData k m P Q} (F : GridHom L L') (f : P' →o P)
    (e : Q' →o Q) :
    HEq ((F.pullback (ColourMap.id m) OrderHom.id e).pullback (ColourMap.id m) f OrderHom.id)
      ((F.pullback (ColourMap.id m) f OrderHom.id).pullback (ColourMap.id m) OrderHom.id e) :=
  have h : HEq (F.pullback ((ColourMap.id m).comp (ColourMap.id m)) (OrderHom.id.comp f)
        (e.comp OrderHom.id))
      (F.pullback ((ColourMap.id m).comp (ColourMap.id m)) (f.comp OrderHom.id)
        (OrderHom.id.comp e)) := HEq.rfl
  ((F.heq_pullback_pullback _ _ _ _ _ _).trans h).trans (F.heq_pullback_pullback _ _ _ _ _ _).symm

/-- A morphism with the component of a prescribed one at the colour is isomorphic to it, up to
equal targets, by an identity at the colour. -/
theorem exists_iso_of_heq {M L U : GridData k 1 P Q} (hM : M.HasCanonicalUnits)
    (hU : U.HasCanonicalUnits) (hL : L = U) (F : GridHom M L) (G : GridHom M U)
    (h : HEq (F.hom (fullColour 1)) (G.hom (fullColour 1))) :
    ∃ K : GridHom M L, HEq K G ∧
      ∃ φ : F ≅ K, HEq (φ.hom.app (fullColour 1)) (𝟙 (F.hom (fullColour 1))) := by
  subst hL
  obtain ⟨φ, hφ⟩ := exists_iso_fullColour hM hU (F := F) (G := G) (eqToIso (eq_of_heq h))
  refine ⟨G, HEq.rfl, φ, ?_⟩
  rw [hφ]
  have : ∀ {X : PlaneHom (M.plane (fullColour 1)) (L.plane (fullColour 1))}
      (e : F.hom (fullColour 1) = X), HEq (eqToHom e) (𝟙 (F.hom (fullColour 1))) := by
    rintro _ rfl
    rfl
  exact this (eq_of_heq h)

/-- An icon equal to an identity restricts to one. -/
theorem heq_restrict_id {A B : Plane k P Q} {K K' : PlaneHom A B} (hK : K = K') {η : K ⟶ K'}
    (h : HEq η (𝟙 K)) (f : P' →o P) (e : Q' →o Q) :
    HEq ((PlaneHom.restrictFunctor f e).map η) (𝟙 (K.restrict f e)) := by
  subst hK
  cases h
  exact heq_of_eq ((PlaneHom.restrictFunctor f e).map_id K)

/-- Isomorphisms to equal morphisms, equal at the colour, are equal. -/
theorem iso_heq_fullColour {L L' M M' : GridData k 1 P Q} (hc : L.HasCanonicalUnits)
    (hc' : L'.HasCanonicalUnits) (hL : L = M) (hL' : L' = M') {F G : GridHom L L'}
    {F₂ G₂ : GridHom M M'} (hF : HEq F F₂) (hG : HEq G G₂) {φ : F ≅ G} {ψ : F₂ ≅ G₂}
    (h : HEq (φ.hom.app (fullColour 1)) (ψ.hom.app (fullColour 1))) : HEq φ ψ := by
  subst hL hL'
  cases hF
  cases hG
  exact heq_of_eq (iso_ext_fullColour hc hc' (eq_of_heq h))

/-- Isomorphisms to equal morphisms, equal as isomorphisms, are equal on every box. -/
theorem heq_boxIso {L L' M M' : GridData k m P Q} (hL : L = M) (hL' : L' = M')
    {F G : GridHom L L'} {F₂ G₂ : GridHom M M'} (hF : HEq F F₂) (hG : HEq G G₂) {φ : F ≅ G}
    {ψ : F₂ ≅ G₂} (h : HEq φ ψ) (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (a : i ≤ j) :
    HEq ((G.hom S).box g a) ((G₂.hom S).box g a) ∧
      HEq (PlaneHom.boxIso (colourIso φ S) g a) (PlaneHom.boxIso (colourIso ψ S) g a) := by
  subst hL hL'
  cases hF
  cases hG
  cases h
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- Isomorphisms of the restrictions of a morphism of grids to sides, equal at the corners, lift
to the morphism. -/
theorem exists_lift_sides {ι κ : Type} {L L' : GridData k m P Q} (F : GridHom L L')
    {f : ι → (Fin 1 →o P)} {e : κ → (Fin 1 →o Q)} (hf : Function.Injective fun j ↦ f j 0)
    (he : Function.Injective fun i ↦ e i 0)
    (G : ∀ i, GridHom (L.pullback (ColourMap.id m) OrderHom.id (e i))
      (L'.pullback (ColourMap.id m) OrderHom.id (e i)))
    (φ : ∀ i, F.pullback (ColourMap.id m) OrderHom.id (e i) ≅ G i)
    (H : ∀ j, GridHom (L.pullback (ColourMap.id m) (f j) OrderHom.id)
      (L'.pullback (ColourMap.id m) (f j) OrderHom.id))
    (ψ : ∀ j, F.pullback (ColourMap.id m) (f j) OrderHom.id ≅ H j)
    (w : ∀ i j, HEq ((G i).pullback (ColourMap.id m) (f j) OrderHom.id)
        ((H j).pullback (ColourMap.id m) OrderHom.id (e i)) ∧
      HEq ((pullbackFunctor (ColourMap.id m) (f j) OrderHom.id).mapIso (φ i))
        ((pullbackFunctor (ColourMap.id m) OrderHom.id (e i)).mapIso (ψ j))) :
    ∃ (F' : GridHom L L') (v : F ≅ F'),
      (∀ i, F'.pullback (ColourMap.id m) OrderHom.id (e i) = G i ∧
        HEq ((pullbackFunctor (ColourMap.id m) OrderHom.id (e i)).map v.hom) (φ i).hom) ∧
      ∀ j, F'.pullback (ColourMap.id m) (f j) OrderHom.id = H j ∧
        HEq ((pullbackFunctor (ColourMap.id m) (f j) OrderHom.id).map v.hom) (ψ j).hom := by
  have const_eq : ∀ {R : Type} [Preorder R] (g : Fin 1 →o R) (c : Fin 1), g c = g 0 :=
    fun g c ↦ congrArg g (Subsingleton.elim c 0)
  let fm : ∀ t, SideP P ι κ t →o P
    | .inl _ => OrderHom.id
    | .inr j => f j
  let em : ∀ t, SideQ Q ι κ t →o Q
    | .inl i => e i
    | .inr _ => OrderHom.id
  let T : ∀ t, GridHom (L.pullback (ColourMap.id m) (fm t) (em t))
      (L'.pullback (ColourMap.id m) (fm t) (em t))
    | .inl i => G i
    | .inr j => H j
  let χ : ∀ t, F.pullback (ColourMap.id m) (fm t) (em t) ≅ T t
    | .inl i => φ i
    | .inr j => ψ j
  -- at a corner the two restrictions and the two isomorphisms agree on every box
  have hbox := fun i j S {p q : Fin 1} (g : p ≤ q) {x y : Fin 1} (a : x ≤ y) ↦
    GridHom.heq_boxIso (L.pullback_comm (f j) (e i)) (L'.pullback_comm (f j) (e i))
      (F.heq_pullback_comm (f j) (e i)) (w i j).1 (w i j).2 S g a
  have hT : F.AgreeOnBoxes fm em T χ := by
    intro S
    rintro (i | j) (i' | j') x y h p q g x' y' h' p' q' g' e₁ e₂ e₃ e₄
    · obtain rfl : i = i' := he ((const_eq (e i) p).symm.trans (e₃.trans (const_eq (e i') p')))
      obtain rfl : x = x' := e₁
      obtain rfl : y = y' := e₂
      obtain rfl : p = p' := Subsingleton.elim _ _
      obtain rfl : q = q' := Subsingleton.elim _ _
      exact ⟨HEq.rfl, HEq.rfl⟩
    · obtain rfl : x = f j' x' := e₁
      obtain rfl : y = f j' y' := e₂
      obtain rfl : p' = e i p := e₃.symm
      obtain rfl : q' = e i q := e₄.symm
      exact hbox i j' S g h'
    · obtain rfl : x' = f j x := e₁.symm
      obtain rfl : y' = f j y := e₂.symm
      obtain rfl : p = e i' p' := e₃
      obtain rfl : q = e i' q' := e₄
      exact ⟨(hbox i' j S g' h).1.symm, (hbox i' j S g' h).2.symm⟩
    · obtain rfl : j = j' := hf ((const_eq (f j) x).symm.trans (e₁.trans (const_eq (f j') x')))
      obtain rfl : x = x' := Subsingleton.elim _ _
      obtain rfl : y = y' := Subsingleton.elim _ _
      obtain rfl : p = p' := e₃
      obtain rfl : q = q' := e₄
      exact ⟨HEq.rfl, HEq.rfl⟩
  obtain ⟨F', v, hv⟩ := F.exists_lift_boxes fm em T χ hT
  exact ⟨F', v, fun i ↦ hv (.inl i), fun j ↦ hv (.inr j)⟩

end GridHom

namespace GridData

variable {ι κ : Type} {a : ι → P} {b : κ → Q}

/-- Equivalences given on sides of a Morita grid on one colour with canonical units, equal at
the corners, extend to an equivalence onto such a grid with exactly the prescribed sides. -/
theorem exists_pushforward_sides {L : GridData k 1 P Q} (hL : L.IsMorita)
    (hLc : L.HasCanonicalUnits) {f : ι → (Fin 1 →o P)} {e : κ → (Fin 1 →o Q)}
    (hf : Function.Injective fun j ↦ f j 0) (he : Function.Injective fun i ↦ e i 0)
    (U : κ → GridData k 1 P (Fin 1)) (hU : ∀ i, (U i).HasCanonicalUnits)
    (V : ι → GridData k 1 (Fin 1) Q) (hV : ∀ j, (V j).HasCanonicalUnits)
    (G : ∀ i, GridHom (L.pullback (ColourMap.id 1) OrderHom.id (e i)) (U i))
    (H : ∀ j, GridHom (L.pullback (ColourMap.id 1) (f j) OrderHom.id) (V j))
    [∀ j p q g i₁ i₂ h, ((((H j).hom (fullColour 1)).row p q g).app i₁ i₂ h).IsEquivalence]
    (w : ∀ i j, (U i).pullback (ColourMap.id 1) (f j) OrderHom.id =
        (V j).pullback (ColourMap.id 1) OrderHom.id (e i) ∧
      HEq ((G i).pullback (ColourMap.id 1) (f j) OrderHom.id)
        ((H j).pullback (ColourMap.id 1) OrderHom.id (e i))) :
    ∃ (L' : GridData k 1 P Q) (F : GridHom L L'), L'.IsMorita ∧ L'.HasCanonicalUnits ∧
      (∀ S p q g i j h, (((F.hom S).row p q g).app i j h).IsEquivalence) ∧
      (∀ i, L'.pullback (ColourMap.id 1) OrderHom.id (e i) = U i ∧
        HEq (F.pullback (ColourMap.id 1) OrderHom.id (e i)) (G i)) ∧
      ∀ j, L'.pullback (ColourMap.id 1) (f j) OrderHom.id = V j ∧
        HEq (F.pullback (ColourMap.id 1) (f j) OrderHom.id) (H j) := by
  obtain ⟨Y, K, hY, hK, hKU, hKV⟩ := @Plane.exists_pushforward_ends _ _ _ _ _ _ _ _
    (L.plane (fullColour 1)) (hL.plane (fullColour 1)) f e hf he
    (fun i ↦ (U i).plane (fullColour 1)) (fun j ↦ (V j).plane (fullColour 1))
    (fun i ↦ (G i).hom (fullColour 1)) (fun j ↦ (H j).hom (fullColour 1))
    (fun j p q g i₁ i₂ h ↦
      (inferInstance : ((((H j).hom (fullColour 1)).row p q g).app i₁ i₂ h).IsEquivalence))
    fun i j ↦ ⟨congrArg (fun T ↦ T.plane (fullColour 1)) (w i j).1,
      GridHom.heq_hom (L.pullback_comm (f j) (e i)) (w i j).1 (w i j).2 (fullColour 1)⟩
  have hc := hasCanonicalUnits_ofPlane (A := Y)
  obtain ⟨F, hF⟩ := GridHom.exists_hom_fullColour hLc hc (L' := ofPlane Y) K
  have hUi : ∀ i, (ofPlane Y).pullback (ColourMap.id 1) OrderHom.id (e i) = U i :=
    fun i ↦ (hc.pullback _ _ _).ext_plane (hU i) (hKU i).1
  have hVj : ∀ j, (ofPlane Y).pullback (ColourMap.id 1) (f j) OrderHom.id = V j :=
    fun j ↦ (hc.pullback _ _ _).ext_plane (hV j) (hKV j).1
  choose G' hG' φ hφ using fun i ↦ GridHom.exists_iso_of_heq (hLc.pullback _ _ _) (hU i) (hUi i)
    (F.pullback (ColourMap.id 1) OrderHom.id (e i)) (G i)
    ((heq_of_eq (congrArg (PlaneHom.restrict · OrderHom.id (e i)) hF)).trans (hKU i).2)
  choose H' hH' ψ hψ using fun j ↦ GridHom.exists_iso_of_heq (hLc.pullback _ _ _) (hV j) (hVj j)
    (F.pullback (ColourMap.id 1) (f j) OrderHom.id) (H j)
    ((heq_of_eq (congrArg (PlaneHom.restrict · (f j) OrderHom.id) hF)).trans (hKV j).2)
  -- at a corner the two prescribed morphisms and the two isomorphisms agree
  have hcorner : ∀ i j, HEq ((G' i).pullback (ColourMap.id 1) (f j) OrderHom.id)
        ((H' j).pullback (ColourMap.id 1) OrderHom.id (e i)) ∧
      HEq ((GridHom.pullbackFunctor (ColourMap.id 1) (f j) OrderHom.id).mapIso (φ i))
        ((GridHom.pullbackFunctor (ColourMap.id 1) OrderHom.id (e i)).mapIso (ψ j)) := fun i j ↦ by
    have hh : HEq ((G' i).pullback (ColourMap.id 1) (f j) OrderHom.id)
        ((H' j).pullback (ColourMap.id 1) OrderHom.id (e i)) :=
      ((GridHom.heq_pullback rfl (hUi i) (hG' i) _ _ _).trans (w i j).2).trans
        (GridHom.heq_pullback rfl (hVj j) (hH' j) _ _ _).symm
    refine ⟨hh, GridHom.iso_heq_fullColour ((hLc.pullback _ _ _).pullback _ _ _)
      ((hc.pullback _ _ _).pullback _ _ _) (L.pullback_comm (f j) (e i))
      ((ofPlane Y).pullback_comm (f j) (e i)) (F.heq_pullback_comm (f j) (e i)) hh ?_⟩
    refine (GridHom.heq_restrict_id ((eq_of_heq ((GridHom.heq_hom rfl (hUi i) (hG' i) _).trans
        ((heq_of_eq (congrArg (PlaneHom.restrict · OrderHom.id (e i)) hF)).trans
          (hKU i).2).symm)).symm) (hφ i) (f j) OrderHom.id).trans (HEq.trans ?_
      (GridHom.heq_restrict_id ((eq_of_heq ((GridHom.heq_hom rfl (hVj j) (hH' j) _).trans
        ((heq_of_eq (congrArg (PlaneHom.restrict · (f j) OrderHom.id) hF)).trans
          (hKV j).2).symm)).symm) (hψ j) OrderHom.id (e i)).symm)
    -- the two identities are those of equal morphisms of planes
    have hid : ∀ {A B A' B' : Plane k (Fin 1) (Fin 1)} {K : PlaneHom A B} {K' : PlaneHom A' B'},
        A = A' → B = B' → HEq K K' → HEq (𝟙 K) (𝟙 K') := by
      rintro A B _ _ K _ rfl rfl ⟨⟩
      rfl
    exact hid (congrArg (fun M : GridData k 1 (Fin 1) (Fin 1) ↦ M.plane (fullColour 1))
        (L.pullback_comm (f j) (e i)))
      (congrArg (fun M : GridData k 1 (Fin 1) (Fin 1) ↦ M.plane (fullColour 1))
        ((ofPlane Y).pullback_comm (f j) (e i)))
      (GridHom.heq_hom (L.pullback_comm (f j) (e i)) ((ofPlane Y).pullback_comm (f j) (e i))
        (F.heq_pullback_comm (f j) (e i)) (fullColour 1))
  obtain ⟨F', v, hvU, hvV⟩ := F.exists_lift_sides hf he G' φ H' ψ hcorner
  refine ⟨ofPlane Y, F', isMorita_ofPlane hY, hc,
    F'.isEquivalence_box_of_fullColour hLc hc fun p q g i j h ↦ ?_,
    fun i ↦ ⟨hUi i, (heq_of_eq (hvU i).1).trans (hG' i)⟩,
    fun j ↦ ⟨hVj j, (heq_of_eq (hvV j).1).trans (hH' j)⟩⟩
  have := hK p q g i j h
  have e₀ : ((F.hom (fullColour 1)).row p q g).app i j h = (K.row p q g).app i j h := by rw [hF]
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (eqToIso e₀.symm ≪≫ PlaneHom.boxIso (GridHom.colourIso v (fullColour 1)) g h) this

end GridData

end BraidedDualizability.BrTensModel

end
