import Canon.PrTensor.Presentation.Proofs.Model.LevelStringExtend
import Canon.PrTensor.Presentation.Proofs.Model.StringDiagram
import Canon.PrTensor.Presentation.Proofs.Model.StringExtension

/-!
# Strings with up to three vertices

Strings from one morphism of level diagrams and from a composable pair with a composite, both
with strict identities and stable under restriction.

## Main definitions

* `BraidedDualizability.TensModel.LevelString.ofHom`: the string of one morphism.
* `BraidedDualizability.TensModel.LevelString.ofTriangle`: the string of a triangle.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k] {m m' : ℕ} {P Q R R' : Type} [Preorder P] [Preorder Q] [Preorder R]
  [Preorder R']

namespace LevelString

/-- The string of length `0`, with the identity as its edge. -/
def single {V : Fin 1 → LevelData k m P} : LevelString V where
  map {β γ} _ := Eq.rec (motive := fun γ _ ↦ LevelHom (V β) (V γ)) (LevelHom.id (V β))
    (Subsingleton.elim β γ)
  idIso _ := Iso.refl _
  compIso {β γ δ} _ _ := by
    obtain rfl := Subsingleton.elim β γ
    obtain rfl := Subsingleton.elim β δ
    exact LevelHom.idCompIso _
  assoc {β γ δ ε} _ _ _ _ _ _ _ _ := by
    obtain rfl := Subsingleton.elim β γ
    obtain rfl := Subsingleton.elim β δ
    obtain rfl := Subsingleton.elim β ε
    rfl
  id_comp {β γ} _ _ _ _ _ _ := by
    obtain rfl := Subsingleton.elim β γ
    exact Category.comp_id _
  comp_id {β γ} _ _ _ _ _ _ := by
    obtain rfl := Subsingleton.elim β γ
    exact Category.comp_id _

/-- Restrictions of a string of length `0` are of length `0`. -/
theorem single_pullback {V : Fin 1 → LevelData k m P} (φ : ColourMap m' m) (f : Q →o P) :
    (single (V := V)).pullback φ f OrderHom.id = single := by
  refine eq_of_heq_components (fun β γ _ ↦ ?_) (fun β ↦ ?_) fun β γ δ _ _ ↦ ?_
  · obtain rfl := Subsingleton.elim β γ
    exact LevelHom.id_pullback (V β) φ f
  · exact LevelHom.iso_heq_of_app rfl rfl HEq.rfl (heq_of_eq (LevelHom.id_pullback (V β) φ f))
      fun _ ↦ HEq.rfl
  · obtain rfl := Subsingleton.elim β γ
    obtain rfl := Subsingleton.elim β δ
    exact LevelHom.iso_heq_of_app rfl rfl (heq_of_eq (congrArg₂ LevelHom.comp
        (LevelHom.id_pullback (V β) φ f) (LevelHom.id_pullback (V β) φ f)))
      (heq_of_eq (LevelHom.id_pullback (V β) φ f)) fun _ ↦ HEq.rfl

/-- Strings of length `0` at equal vertices are equal. -/
theorem heq_single {V V' : Fin 1 → LevelData k m P} (h : ∀ β, V β = V' β) :
    HEq (single (V := V)) (single (V := V')) := by
  obtain rfl : V = V' := funext h
  rfl

/-- The constant string of length `0`. -/
theorem const_eq_single (L : LevelData k m P) : const (R := Fin 1) L = single :=
  eq_of_heq_components (Fin.cases (Fin.cases (fun _ ↦ rfl) fun i ↦ i.elim0) fun i ↦ i.elim0)
    (Fin.cases HEq.rfl fun i ↦ i.elim0)
    (Fin.cases (Fin.cases (Fin.cases (fun _ _ ↦ HEq.rfl) fun i ↦ i.elim0) fun i ↦ i.elim0)
      fun i ↦ i.elim0)

/-- The first vertex of an extended string is a string of length `0`. -/
theorem cons_pullback_head {n : ℕ} {W : Fin (n + 2) → LevelData k m P}
    {x : LevelString fun β : Fin (n + 1) ↦ W β.succ}
    {G : ∀ β : Fin (n + 1), LevelHom (W 0) (W β.succ)}
    {e : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G β).comp (x.map h) ≅ G γ}
    (he : IsExtension x G e) (φ : ColourMap m' m) (f : Q →o P) :
    (cons e he).pullback φ f (OrderHom.const (Fin 1) (0 : Fin (n + 2))) = single := by
  refine eq_of_heq_components (fun β γ _ ↦ ?_) (fun β ↦ ?_) fun β γ δ _ _ ↦ ?_
  · obtain rfl := Subsingleton.elim β γ
    exact LevelHom.id_pullback (W 0) φ f
  · exact LevelHom.iso_heq_of_app rfl rfl HEq.rfl (heq_of_eq (LevelHom.id_pullback (W 0) φ f))
      fun _ ↦ HEq.rfl
  · obtain rfl := Subsingleton.elim β γ
    obtain rfl := Subsingleton.elim β δ
    exact LevelHom.iso_heq_of_app rfl rfl (heq_of_eq (congrArg₂ LevelHom.comp
        (LevelHom.id_pullback (W 0) φ f) (LevelHom.id_pullback (W 0) φ f)))
      (heq_of_eq (LevelHom.id_pullback (W 0) φ f)) fun _ ↦ HEq.rfl

/-- Restriction takes the right unit comparison to the right unit comparison. -/
theorem compIdIso_pullback {L L' : LevelData k m P} (F : LevelHom L L') (φ : ColourMap m' m)
    (f : Q →o P) :
    HEq ((LevelHom.pullbackFunctor φ f).mapIso (LevelHom.compIdIso F))
      (LevelHom.compIdIso (F.pullback φ f)) :=
  LevelHom.iso_heq_of_app rfl rfl (heq_of_eq ((LevelHom.comp_pullback F (LevelHom.id L') φ f).trans
      (congrArg ((F.pullback φ f).comp ·) (LevelHom.id_pullback L' φ f)))) HEq.rfl
    fun _ ↦ HEq.rfl

/-- The right unit comparison at an identity is the identity. -/
theorem compIdIso_id (L : LevelData k m P) :
    LevelHom.compIdIso (LevelHom.id L) = LevelHom.idCompIso (LevelHom.id L) :=
  Iso.ext (LevelHom.hom_ext_cell fun _ _ _ _ _ ↦ rfl)

section Hom

variable {W : Fin 2 → LevelData k m P}

/-- The edge from the first vertex of a string of length `1`. -/
def homEdges (F : LevelHom (W 0) (W 1)) : ∀ β : Fin 1, LevelHom (W 0) (W β.succ)
  | ⟨0, _⟩ => F

/-- The comparison at the first vertex of a string of length `1`. -/
def homIso (F : LevelHom (W 0) (W 1)) : ∀ β γ : Fin 1, ∀ h : β ≤ γ,
    (homEdges F β).comp ((single (V := fun β : Fin 1 ↦ W β.succ)).map h) ≅ homEdges F γ
  | ⟨0, _⟩, ⟨0, _⟩, _ => LevelHom.compIdIso F

/-- The edge of one morphism satisfies the conditions of an extension. -/
theorem isExtension_homIso (F : LevelHom (W 0) (W 1)) :
    IsExtension single (homEdges F) fun {β γ} h ↦ homIso F β γ h where
  comp_id β _ _ _ _ _ := by fin_cases β; exact Category.comp_id _
  assoc {β γ δ} _ _ _ _ _ _ _ := by fin_cases β, γ, δ; rfl

/-- The string of length `1` of a morphism. -/
def ofHom (F : LevelHom (W 0) (W 1)) : LevelString W :=
  cons _ (isExtension_homIso F)

/-- Morphisms of strings of length `1` from icons. -/
def ofHomMap {F F' : LevelHom (W 0) (W 1)} (η : F ⟶ F') (hη : LevelHom.IsIsoDiag η) :
    ofHom F ⟶ ofHom F' :=
  consHom (𝟙 single)
    (Fin.cases (motive := fun β ↦ homEdges F β ⟶ homEdges F' β) η fun i ↦ i.elim0)
    (fun {β γ} _ ↦ by
      fin_cases β
      fin_cases γ
      exact (LevelHom.compIdIso_naturality η).symm)
    (Fin.cases hη fun i ↦ i.elim0)

/-- Equal morphisms give equal strings of length `1`. -/
theorem heq_ofHom {W' : Fin 2 → LevelData k m P} (eW : W = W')
    {F : LevelHom (W 0) (W 1)} {F' : LevelHom (W' 0) (W' 1)} (h : HEq F F') :
    HEq (ofHom F) (ofHom F') := by
  subst eW
  rw [eq_of_heq h]

/-- Restriction in the first two variables commutes with strings of length `1`. -/
theorem ofHom_pullback (F : LevelHom (W 0) (W 1)) (φ : ColourMap m' m) (f : Q →o P) :
    (ofHom F).pullback φ f OrderHom.id =
      ofHom (W := fun β ↦ (W β).pullback φ f) (F.pullback φ f) :=
  eq_of_heq (cons_pullback_eq (isExtension_homIso F) φ f (fun _ ↦ rfl)
    (heq_of_eq (single_pullback φ f)) (Fin.cases HEq.rfl fun i ↦ i.elim0)
    (Fin.cases (Fin.cases (fun _ ↦ compIdIso_pullback F φ f) fun i ↦ i.elim0) fun i ↦ i.elim0))

/-- The constant string of length `1` is that of the identity. -/
theorem const_eq_ofHom (L : LevelData k m P) :
    const (R := Fin 2) L = ofHom (W := fun _ ↦ L) (LevelHom.id L) :=
  (const_eq_cons L).trans
    (eq_of_heq (cons_heq _ (fun _ ↦ rfl) (heq_of_eq (const_eq_single L))
      (Fin.cases HEq.rfl fun i ↦ i.elim0)
      (Fin.cases (Fin.cases (fun _ ↦ heq_of_eq (compIdIso_id L).symm) fun i ↦ i.elim0)
        fun i ↦ i.elim0)))

end Hom

section Triangle

variable {W : Fin 3 → LevelData k m P} {F : LevelHom (W 0) (W 1)} {G : LevelHom (W 1) (W 2)}
  {H : LevelHom (W 0) (W 2)}

/-- The edges from the first vertex of a triangle. -/
def triangleEdges (F : LevelHom (W 0) (W 1)) (H : LevelHom (W 0) (W 2)) :
    ∀ β : Fin 2, LevelHom (W 0) (W β.succ)
  | ⟨0, _⟩ => F
  | ⟨1, _⟩ => H

/-- The comparisons at the first vertex of a triangle. -/
def triangleIso (τ : F.comp G ≅ H) : ∀ β γ : Fin 2, ∀ h : β ≤ γ,
    (triangleEdges F H β).comp ((ofHom (W := fun β : Fin 2 ↦ W β.succ) G).map h) ≅
      triangleEdges F H γ
  | ⟨0, _⟩, ⟨0, _⟩, _ => LevelHom.compIdIso F
  | ⟨0, _⟩, ⟨1, _⟩, _ => τ
  | ⟨1, _⟩, ⟨0, _⟩, h => absurd h (Nat.not_succ_le_zero 0)
  | ⟨1, _⟩, ⟨1, _⟩, _ => LevelHom.compIdIso H

/-- The edges of a triangle satisfy the conditions of an extension. -/
theorem isExtension_triangleIso (τ : F.comp G ≅ H) :
    IsExtension (ofHom (W := fun β : Fin 2 ↦ W β.succ) G) (triangleEdges F H)
      fun {β γ} h ↦ triangleIso τ β γ h where
  comp_id β _ _ _ _ _ := by fin_cases β <;> exact Category.comp_id _
  assoc {β γ δ} h h' S i j hij X := by
    fin_cases β <;> fin_cases γ <;> fin_cases δ <;>
      first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans rfl
        | exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The string of length `2` of a pair of morphisms with a composite. -/
def ofTriangle (τ : F.comp G ≅ H) : LevelString W :=
  cons _ (isExtension_triangleIso τ)

/-- Morphisms of strings of length `2` from three compatible icons. -/
def ofTriangleMap {F' : LevelHom (W 0) (W 1)} {G' : LevelHom (W 1) (W 2)}
    {H' : LevelHom (W 0) (W 2)} {τ : F.comp G ≅ H} {τ' : F'.comp G' ≅ H'} (η : F ⟶ F')
    (θ : G ⟶ G') (ζ : H ⟶ H') (w : τ.hom ≫ ζ = LevelHom.hcomp η θ ≫ τ'.hom)
    (hη : LevelHom.IsIsoDiag η) (hθ : LevelHom.IsIsoDiag θ) : ofTriangle τ ⟶ ofTriangle τ' :=
  have hζ : LevelHom.IsIsoDiag ζ := by
    rw [← Iso.inv_hom_id_assoc τ ζ, w]
    exact (LevelHom.isIsoDiag_of_isIso _).comp
      ((hη.hcomp hθ).comp (LevelHom.isIsoDiag_of_isIso _))
  consHom (ofHomMap θ hθ)
    (Fin.cases (motive := fun β ↦ triangleEdges F H β ⟶ triangleEdges F' H' β) η
      (Fin.cases ζ fun i ↦ i.elim0))
    (fun {β γ} h ↦ by
      fin_cases β <;> fin_cases γ
      · exact (LevelHom.compIdIso_naturality η).symm
      · exact w
      · exact absurd h (by decide)
      · exact (LevelHom.compIdIso_naturality ζ).symm)
    (Fin.cases hη (Fin.cases hζ fun i ↦ i.elim0))

/-- Equal triangles give equal strings of length `2`. -/
theorem heq_ofTriangle {W' : Fin 3 → LevelData k m P} (eW : W = W')
    {F' : LevelHom (W' 0) (W' 1)} {G' : LevelHom (W' 1) (W' 2)} {H' : LevelHom (W' 0) (W' 2)}
    (hF : HEq F F') (hG : HEq G G') (hH : HEq H H') {τ : F.comp G ≅ H}
    {τ' : F'.comp G' ≅ H'} (hτ : HEq τ τ') : HEq (ofTriangle τ) (ofTriangle τ') := by
  subst eW
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hG
  obtain rfl := eq_of_heq hH
  rw [eq_of_heq hτ]

/-- Restriction in the first two variables commutes with strings of length `2`. -/
theorem ofTriangle_pullback (τ : F.comp G ≅ H) (φ : ColourMap m' m) (f : Q →o P)
    {τ' : (F.pullback φ f).comp (G.pullback φ f) ≅ H.pullback φ f}
    (hτ : HEq ((LevelHom.pullbackFunctor φ f).mapIso τ) τ') :
    (ofTriangle τ).pullback φ f OrderHom.id =
      ofTriangle (W := fun β ↦ (W β).pullback φ f) τ' := by
  refine eq_of_heq (cons_pullback_eq (isExtension_triangleIso τ) φ f (fun _ ↦ rfl) ?_ ?_ ?_)
  · exact heq_of_eq (ofHom_pullback (W := fun β : Fin 2 ↦ W β.succ) G φ f)
  · refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0) <;> exact HEq.rfl
  · exact Fin.cases
      (Fin.cases (fun _ ↦ compIdIso_pullback F φ f) (Fin.cases (fun _ ↦ hτ) fun i ↦ i.elim0))
      (Fin.cases (Fin.cases (fun h ↦ absurd h (Fin.succ_pos 0).not_ge)
        (Fin.cases (fun _ ↦ compIdIso_pullback H φ f) fun i ↦ i.elim0)) fun i ↦ i.elim0)

/-- The constant string of length `2` is that of the identities. -/
theorem const_eq_ofTriangle (L : LevelData k m P) :
    const (R := Fin 3) L =
      ofTriangle (W := fun _ ↦ L) (F := LevelHom.id L) (G := LevelHom.id L) (H := LevelHom.id L)
        (LevelHom.idCompIso (LevelHom.id L)) :=
  (const_eq_cons L).trans
    (eq_of_heq (cons_heq _ (fun _ ↦ rfl) (heq_of_eq (const_eq_ofHom L))
      (Fin.cases HEq.rfl (Fin.cases HEq.rfl fun i ↦ i.elim0))
      (Fin.cases (Fin.cases (fun _ ↦ heq_of_eq (compIdIso_id L).symm)
          (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0))
        (Fin.cases (Fin.cases (fun h ↦ absurd h (Fin.succ_pos 0).not_ge)
          (Fin.cases (fun _ ↦ heq_of_eq (compIdIso_id L).symm) fun i ↦ i.elim0))
          fun i ↦ i.elim0))))

/-- The face of a string of length `2` opposite to its first vertex. -/
theorem ofTriangle_pullback_succ (τ : F.comp G ≅ H) :
    HEq ((ofTriangle τ).pullback (ColourMap.id m) OrderHom.id (Fin.succOrderEmb 2).toOrderHom)
      (ofHom (W := fun β : Fin 2 ↦ W β.succ) G) :=
  cons_pullback_succ _ (isExtension_triangleIso τ)

/-- The face of a string of length `2` opposite to its last vertex. -/
theorem ofTriangle_pullback_front (τ : F.comp G ≅ H) :
    HEq ((ofTriangle τ).pullback (ColourMap.id m) OrderHom.id
        (succMap (OrderHom.const (Fin 1) (0 : Fin 2))))
      (ofHom (W := fun β ↦ W (succMap (OrderHom.const (Fin 1) (0 : Fin 2)) β)) F) := by
  refine cons_pullback_succMap_heq _ (isExtension_triangleIso τ) (fun _ ↦ rfl) ?_ ?_ ?_
  · exact (heq_of_eq (cons_pullback_head
      (isExtension_homIso (W := fun β : Fin 2 ↦ W β.succ) G) _ _)).trans
        (heq_single fun _ ↦ LevelData.pullback_self _)
  · exact Fin.cases HEq.rfl fun i ↦ i.elim0
  · exact Fin.cases (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0) fun i ↦ i.elim0

/-- The face of a string of length `2` opposite to its middle vertex. -/
theorem ofTriangle_pullback_middle (τ : F.comp G ≅ H) :
    HEq ((ofTriangle τ).pullback (ColourMap.id m) OrderHom.id
        (succMap (Fin.succOrderEmb 1).toOrderHom))
      (ofHom (W := fun β ↦ W (succMap (Fin.succOrderEmb 1).toOrderHom β)) H) := by
  refine cons_pullback_succMap_heq _ (isExtension_triangleIso τ) (fun _ ↦ rfl) ?_ ?_ ?_
  · exact (cons_pullback_succ _
      (isExtension_homIso (W := fun β : Fin 2 ↦ W β.succ) G))
  · exact Fin.cases HEq.rfl fun i ↦ i.elim0
  · exact Fin.cases (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0) fun i ↦ i.elim0

end Triangle

end LevelString

end BraidedDualizability.TensModel

end
