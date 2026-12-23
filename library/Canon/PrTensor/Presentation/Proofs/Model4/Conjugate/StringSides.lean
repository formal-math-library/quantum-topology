import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.GridBoundary
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringCells

/-!
# Strings of length one with prescribed sides

A string is known by its edges and its comparisons of identities as soon as of two composable
edges one is from a point to itself, and those comparisons can be prescribed. So strings of
length one given on the sides of a Morita grid on one colour, which start at its sides and agree
at the corners, are the sides of a string of length one starting at the grid.

## Main results

* `BraidedDualizability.BrTensModel.GridString.heq_of_idIso`: short strings from their edges.
* `BraidedDualizability.BrTensModel.GridData.exists_string_sides`: prescribed sides.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m m' : ℕ} {P Q P' Q' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q'] {R R' : Type} [Preorder R] [Preorder R']

namespace GridHom

variable {L L' M M' : GridData k m P Q}

/-- A morphism moves along an equality of sources, keeping its boxes. -/
theorem exists_heq_source (h : L = M) (F : GridHom M L') :
    ∃ G : GridHom L L', HEq G F ∧ ∀ S p q g i j a,
      (((F.hom S).row p q g).app i j a).IsEquivalence →
        (((G.hom S).row p q g).app i j a).IsEquivalence := by
  subst h
  exact ⟨F, HEq.rfl, fun _ _ _ _ _ _ _ e ↦ e⟩

/-- An endomorphism isomorphic to the identity moves onto a restriction equal to its grid, as one
isomorphic to the restricted identity. -/
theorem exists_heq_idIso {c : ColourMap m' m} {f : P' →o P} {e : Q' →o Q}
    {N : GridData k m' P' Q'} (h : L.pullback c f e = N) (F : GridHom N N)
    (φ : GridHom.id N ≅ F) :
    ∃ (G : GridHom (L.pullback c f e) (L.pullback c f e))
      (ψ : (GridHom.id L).pullback c f e ≅ G),
      HEq ((GridHom.id L).pullback c f e) (GridHom.id N) ∧ HEq G F ∧ HEq ψ φ := by
  subst h
  have key : ∀ {E : GridHom (L.pullback c f e) (L.pullback c f e)},
      E = GridHom.id (L.pullback c f e) → ∃ ψ : E ≅ F, HEq ψ φ := by
    rintro _ rfl
    exact ⟨φ, HEq.rfl⟩
  obtain ⟨ψ, hψ⟩ := key (id_pullback L c f e)
  exact ⟨F, ψ, heq_of_eq (id_pullback L c f e), HEq.rfl, hψ⟩

/-- Isomorphisms of endomorphisms of equal grids have equal restrictions. -/
theorem heq_mapIso (hL : L = M) {E F : GridHom L L} {E' G : GridHom M M} (hE : HEq E E')
    (hF : HEq F G) {φ : E ≅ F} {ψ : E' ≅ G} (h : HEq φ ψ) (c : ColourMap m' m)
    (f : P' →o P) (e : Q' →o Q) :
    HEq ((pullbackFunctor c f e).mapIso φ) ((pullbackFunctor c f e).mapIso ψ) := by
  subst hL
  cases hE
  cases hF
  cases h
  rfl

/-- Restriction of an isomorphism along identities changes nothing. -/
theorem heq_mapIso_id {F G : GridHom L L'} (φ : F ≅ G) :
    HEq ((pullbackFunctor (ColourMap.id m) OrderHom.id OrderHom.id).mapIso φ) φ :=
  iso_heq L.pullback_id L'.pullback_id F.heq_pullback_id G.heq_pullback_id
    fun S p q g i j h X X' hX ↦ by
      cases eq_of_heq hX
      exact HEq.rfl

/-- Isomorphisms to equal morphisms with equal directions forward are equal. -/
theorem iso_heq_of_hom {F G G' : GridHom L L'} (hG : G = G') {φ : F ≅ G} {ψ : F ≅ G'}
    (h : HEq φ.hom ψ.hom) : HEq φ ψ := by
  subst hG
  exact heq_of_eq (Iso.ext (eq_of_heq h))

end GridHom

namespace GridString

variable {V V' : R → GridData k m P Q}

/-- Equal strings have equal edges and comparisons of identities. -/
theorem components_of_heq (hV : V = V') {x : GridString V} {y : GridString V'} (h : HEq x y) :
    (∀ {β γ : R} (a : β ≤ γ), HEq (x.map a) (y.map a)) ∧ ∀ β, HEq (x.idIso β) (y.idIso β) := by
  subst hV
  cases h
  exact ⟨fun _ ↦ HEq.rfl, fun _ ↦ HEq.rfl⟩

/-- The comparisons of identities of a restricted string are the restricted comparisons. -/
theorem heq_pullback_idIso (x : GridString V) (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q)
    (r : R' →o R) (β : R') :
    HEq ((x.pullback φ f e r).idIso β) ((GridHom.pullbackFunctor φ f e).mapIso (x.idIso (r β))) :=
  HEq.rfl

/-- When of two composable edges one is from a point to itself, strings are equal if their edges
and their comparisons of identities are. -/
theorem heq_of_idIso (hR : ∀ {β γ δ : R}, β ≤ γ → γ ≤ δ → β = γ ∨ γ = δ) (hV : V = V')
    {x : GridString V} {y : GridString V'}
    (hmap : ∀ {β γ : R} (a : β ≤ γ), HEq (x.map a) (y.map a))
    (hid : ∀ β, HEq (x.idIso β) (y.idIso β)) : HEq x y := by
  subst hV
  have key : ∀ {L : GridData k m P Q} {A B : GridHom L L} (e : A = B) (φ : GridHom.id L ≅ A)
      (ψ : GridHom.id L ≅ B), HEq φ ψ → φ.inv ≫ ψ.hom = eqToHom e := by
    intro L A B e φ ψ h
    subst e
    cases h
    exact φ.inv_hom_id
  have w : ∀ {β γ : R} (a : β ≤ γ), x.map a = y.map a := fun a ↦ eq_of_heq (hmap a)
  refine heq_of_eq (eq_of_app w
    { app := fun a ↦ eqToHom (w a)
      isIso_diag := fun a ↦ GridHom.isIsoDiag_of_isIso _
      idIso_comm := fun β ↦ by
        rw [← key (w (le_refl β)) _ _ (hid β), Iso.hom_inv_id_assoc]
      compIso_comm := fun {β γ δ} a a' ↦ by
        rcases hR a a' with rfl | rfl
        · rw [← key (w (le_refl β)) _ _ (hid β)]
          exact comm_refl_left a' _
        · rw [← key (w (le_refl γ)) _ _ (hid γ)]
          exact comm_refl_right a _ } fun _ ↦ rfl)

/-- The comparisons of identities of a string can be prescribed, keeping the other edges. -/
theorem exists_idIso (x : GridString V) (a : ∀ β, GridHom (V β) (V β))
    (α : ∀ β, GridHom.id (V β) ≅ a β) :
    ∃ y : GridString V, (∀ β, y.map (le_refl β) = a β ∧ HEq (y.idIso β) (α β)) ∧
      ∀ {β γ : R} (h : β ≤ γ), β ≠ γ → y.map h = x.map h := by
  classical
  have : ∀ {β γ : R} (h : β ≤ γ), ∃ (A : GridHom (V β) (V γ)) (e : x.map h ≅ A),
      (β = γ → HEq A (a β) ∧ HEq e ((x.idIso β).symm ≪≫ α β)) ∧ (β ≠ γ → A = x.map h) := by
    intro β γ h
    by_cases e : β = γ
    · subst e
      exact ⟨a β, (x.idIso β).symm ≪≫ α β, fun _ ↦ ⟨HEq.rfl, HEq.rfl⟩, fun hne ↦ absurd rfl hne⟩
    · exact ⟨x.map h, Iso.refl _, fun h' ↦ absurd h' e, fun _ ↦ rfl⟩
  choose M e hrefl hne using @this
  refine ⟨x.transport @M @e, fun β ↦ ⟨eq_of_heq (hrefl (le_refl β) rfl).1, ?_⟩, fun h ↦ hne h⟩
  have key : ∀ {A : GridHom (V β) (V β)} (φ : x.map (le_refl β) ≅ A), A = a β →
      HEq φ ((x.idIso β).symm ≪≫ α β) → HEq (x.idIso β ≪≫ φ) (α β) := by
    rintro _ φ rfl h
    cases h
    simp
  exact key (e (le_refl β)) (eq_of_heq (hrefl (le_refl β) rfl).1) (hrefl (le_refl β) rfl).2

end GridString

namespace GridData

variable {ι κ : Type}

/-- Strings of length one given on sides of a Morita grid on one colour, starting at its sides
and equal at the corners, are the sides of one starting at the grid whose edge is an
equivalence. -/
theorem exists_string_sides {L : GridData k 1 P Q} (hL : L.IsMorita) (hLc : L.HasCanonicalUnits)
    {f : ι → (Fin 1 →o P)} {e : κ → (Fin 1 →o Q)} (hf : Function.Injective fun j ↦ f j 0)
    (he : Function.Injective fun i ↦ e i 0) (a₀ : GridHom L L) (α₀ : GridHom.id L ≅ a₀)
    {W : κ → Fin 2 → GridData k 1 P (Fin 1)} (hW : ∀ i β, (W i β).HasCanonicalUnits)
    (t : ∀ i, GridString (W i))
    {U : ι → Fin 2 → GridData k 1 (Fin 1) Q} (hU : ∀ j β, (U j β).HasCanonicalUnits)
    (u : ∀ j, GridString (U j))
    (hu : ∀ j p q g i₁ i₂ h, (((((u j).map (Fin.zero_le (1 : Fin 2))).hom
      (fullColour 1)).row p q g).app i₁ i₂ h).IsEquivalence)
    (hWL : ∀ i, L.pullback (ColourMap.id 1) OrderHom.id (e i) = W i 0 ∧
      HEq (a₀.pullback (ColourMap.id 1) OrderHom.id (e i)) ((t i).map (le_refl (0 : Fin 2))) ∧
      HEq ((GridHom.pullbackFunctor (ColourMap.id 1) OrderHom.id (e i)).mapIso α₀)
        ((t i).idIso 0))
    (hUL : ∀ j, L.pullback (ColourMap.id 1) (f j) OrderHom.id = U j 0 ∧
      HEq (a₀.pullback (ColourMap.id 1) (f j) OrderHom.id) ((u j).map (le_refl (0 : Fin 2))) ∧
      HEq ((GridHom.pullbackFunctor (ColourMap.id 1) (f j) OrderHom.id).mapIso α₀)
        ((u j).idIso 0))
    (w : ∀ i j, (∀ β, (W i β).pullback (ColourMap.id 1) (f j) OrderHom.id =
        (U j β).pullback (ColourMap.id 1) OrderHom.id (e i)) ∧
      HEq ((t i).pullback (ColourMap.id 1) (f j) OrderHom.id OrderHom.id)
        ((u j).pullback (ColourMap.id 1) OrderHom.id (e i) OrderHom.id)) :
    ∃ (V : Fin 2 → GridData k 1 P Q) (s : GridString V),
      (∀ β, (V β).IsMorita ∧ (V β).HasCanonicalUnits) ∧
      (∀ S p q g i j h,
        ((((s.map (Fin.zero_le (1 : Fin 2))).hom S).row p q g).app i j h).IsEquivalence) ∧
      (V 0 = L ∧ HEq (s.map (le_refl (0 : Fin 2))) a₀ ∧ HEq (s.idIso 0) α₀) ∧
      (∀ i, (∀ β, (V β).pullback (ColourMap.id 1) OrderHom.id (e i) = W i β) ∧
        HEq (s.pullback (ColourMap.id 1) OrderHom.id (e i) OrderHom.id) (t i)) ∧
      ∀ j, (∀ β, (V β).pullback (ColourMap.id 1) (f j) OrderHom.id = U j β) ∧
        HEq (s.pullback (ColourMap.id 1) (f j) OrderHom.id OrderHom.id) (u j) := by
  have hc := fun i j ↦ GridString.components_of_heq (funext (w i j).1) (w i j).2
  choose G hG _ using fun i ↦
    GridHom.exists_heq_source (hWL i).1 ((t i).map (Fin.zero_le (1 : Fin 2)))
  choose H hH hHe using fun j ↦
    GridHom.exists_heq_source (hUL j).1 ((u j).map (Fin.zero_le (1 : Fin 2)))
  obtain ⟨L', F, hL', hL'c, hF, hFG, hFH⟩ := @exists_pushforward_sides k _ P Q _ _ ι κ L hL hLc f e
    hf he (fun i ↦ W i 1) (fun i ↦ hW i 1) (fun j ↦ U j 1) (fun j ↦ hU j 1) G H
    (fun j p q g i₁ i₂ h ↦ hHe j _ p q g i₁ i₂ h (hu j p q g i₁ i₂ h))
    fun i j ↦ ⟨(w i j).1 1,
      ((GridHom.heq_pullback (hWL i).1 rfl (hG i) _ _ _).trans
        ((hc i j).1 (Fin.zero_le (1 : Fin 2)))).trans
        (GridHom.heq_pullback (hUL j).1 rfl (hH j) _ _ _).symm⟩
  choose A φ hφ₀ hA hφ using fun i ↦
    GridHom.exists_heq_idIso (hFG i).1 ((t i).map (le_refl (1 : Fin 2))) ((t i).idIso 1)
  choose B ψ hψ₀ hB hψ using fun j ↦
    GridHom.exists_heq_idIso (hFH j).1 ((u j).map (le_refl (1 : Fin 2))) ((u j).idIso 1)
  obtain ⟨a₁, α₁, hA₁, hB₁⟩ := (GridHom.id L').exists_lift_sides hf he A φ B ψ fun i j ↦
    ⟨((GridHom.heq_pullback (hFG i).1 (hFG i).1 (hA i) _ _ _).trans
        ((hc i j).1 (le_refl (1 : Fin 2)))).trans
        (GridHom.heq_pullback (hFH j).1 (hFH j).1 (hB j) _ _ _).symm,
      ((GridHom.heq_mapIso (hFG i).1 (hφ₀ i) (hA i) (hφ i) _ _ _).trans ((hc i j).2 1)).trans
        (GridHom.heq_mapIso (hFH j).1 (hψ₀ j) (hB j) (hψ j) _ _ _).symm⟩
  let V : Fin 2 → GridData k 1 P Q := Fin.cases L fun _ ↦ L'
  obtain ⟨s, hs, hs'⟩ := (GridString.ofHom (W := V) F).exists_idIso
    (Fin.cases (motive := fun β ↦ GridHom (V β) (V β)) a₀
      (Fin.cases (motive := fun β ↦ GridHom (V β.succ) (V β.succ)) a₁ fun c ↦ c.elim0))
    (Fin.cases α₀ (Fin.cases α₁ fun c ↦ c.elim0))
  have h₀ : s.map (le_refl (0 : Fin 2)) = a₀ ∧ HEq (s.idIso 0) α₀ := hs 0
  have h₁ : s.map (le_refl (1 : Fin 2)) = a₁ ∧ HEq (s.idIso 1) α₁ := hs 1
  have h₀₁ : s.map (Fin.zero_le (1 : Fin 2)) = F :=
    hs' (Fin.zero_le (1 : Fin 2)) (by decide)
  have hR : ∀ {β γ δ : Fin 2}, β ≤ γ → γ ≤ δ → β = γ ∨ γ = δ := by decide
  refine ⟨V, s, Fin.forall_fin_two.2 ⟨⟨hL, hLc⟩, ⟨hL', hL'c⟩⟩, ?_,
    ⟨rfl, heq_of_eq h₀.1, h₀.2⟩, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [h₀₁]
    exact hF
  · refine ⟨Fin.forall_fin_two.2 ⟨(hWL i).1, (hFG i).1⟩, GridString.heq_of_idIso hR
      (funext (Fin.forall_fin_two.2 ⟨(hWL i).1, (hFG i).1⟩)) ?_ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
    · intro β γ h
      match β, γ, h with
      | 0, 0, _ => exact (GridHom.heq_pullback rfl rfl (heq_of_eq h₀.1) _ _ _).trans (hWL i).2.1
      | 0, 1, _ => exact ((GridHom.heq_pullback rfl rfl (heq_of_eq h₀₁) _ _ _).trans
          (hFG i).2).trans (hG i)
      | 1, 0, h => exact absurd h (by decide)
      | 1, 1, _ => exact ((GridHom.heq_pullback rfl rfl (heq_of_eq h₁.1) _ _ _).trans
          (heq_of_eq (hA₁ i).1)).trans (hA i)
    · exact (GridString.heq_pullback_idIso s _ _ _ OrderHom.id 0).trans <|
        (GridHom.heq_mapIso rfl HEq.rfl (heq_of_eq h₀.1) h₀.2 _ _ _).trans (hWL i).2.2
    · exact (GridString.heq_pullback_idIso s _ _ _ OrderHom.id 1).trans <|
        (GridHom.heq_mapIso rfl HEq.rfl (heq_of_eq h₁.1) h₁.2 _ _ _).trans
          ((GridHom.iso_heq_of_hom (hA₁ i).1 (hA₁ i).2).trans (hφ i))
  · refine ⟨Fin.forall_fin_two.2 ⟨(hUL j).1, (hFH j).1⟩, GridString.heq_of_idIso hR
      (funext (Fin.forall_fin_two.2 ⟨(hUL j).1, (hFH j).1⟩)) ?_ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
    · intro β γ h
      match β, γ, h with
      | 0, 0, _ => exact (GridHom.heq_pullback rfl rfl (heq_of_eq h₀.1) _ _ _).trans (hUL j).2.1
      | 0, 1, _ => exact ((GridHom.heq_pullback rfl rfl (heq_of_eq h₀₁) _ _ _).trans
          (hFH j).2).trans (hH j)
      | 1, 0, h => exact absurd h (by decide)
      | 1, 1, _ => exact ((GridHom.heq_pullback rfl rfl (heq_of_eq h₁.1) _ _ _).trans
          (heq_of_eq (hB₁ j).1)).trans (hB j)
    · exact (GridString.heq_pullback_idIso s _ _ _ OrderHom.id 0).trans <|
        (GridHom.heq_mapIso rfl HEq.rfl (heq_of_eq h₀.1) h₀.2 _ _ _).trans (hUL j).2.2
    · exact (GridString.heq_pullback_idIso s _ _ _ OrderHom.id 1).trans <|
        (GridHom.heq_mapIso rfl HEq.rfl (heq_of_eq h₁.1) h₁.2 _ _ _).trans
          ((GridHom.iso_heq_of_hom (hB₁ j).1 (hB₁ j).2).trans (hψ j))

end GridData

end BraidedDualizability.BrTensModel

end
